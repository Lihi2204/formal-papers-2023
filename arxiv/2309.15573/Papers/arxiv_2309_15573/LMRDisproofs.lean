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

public import Papers.arxiv_2309_15573.LMRPartition

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Disproofs of Literal LMR Relation, Remark 1, and Corollaries 2--3 (`arXiv:2309.15573v1`)

Concrete strictly positively convex pentagon counterexamples refuting the literal relation
`def:LMR_Famillies`, its middle-set equality `remark:M_equal`, its transitivity claim
`lemma:LMR_Families_eq`, and Corollaries 2--3 (`Q ≤ 2n`) of Section 4 (`archive.tex:1413-1449`).

## Main declarations

* `lmrRelated`, `lmrRelatedLe`, `lmrRelated.to_le`, `lmrRelated.symm`, `lmrRelatedLe.symm`.
* `pentagon`, `pentagon_isStrictlyPosConvex`, `zero_notMem_pentagon_hull`.
* `lmrRelated_not_transitive`, `lmrRelated_closed_not_transitive`,
  `lmrRelated_infinite_unrelated_in_section`, `remark_M_equal_false_under_lmrRelated`,
  `remark_M_equal_false_under_lmrRelated_open`.

## Source correspondence

* `archive.tex` (`arXiv:2309.15573v1`):
  - Section 4 (`def:LMR_Famillies`, L1413-1420): `lmrRelated`, `lmrRelatedLe`.
  - Section 4 (`remark:M_equal`, L1422-1431): `remark_M_equal_false_under_lmrRelated`,
    `remark_M_equal_false_under_lmrRelated_open`.
  - Section 4 (`lemma:LMR_Families_eq`, L1433-1440): `lmrRelated_not_transitive`,
    `lmrRelated_closed_not_transitive`.
  - Section 4 (Corollaries 2--3, L1443-1449): `lmrRelated_infinite_unrelated_in_section`.

## Formalization Notes

* `def:LMR_Famillies` (`archive.tex:1413-1420`) defines `K₁ ~ K₂` via nested left/right sets
  `L₁ ⊆ L₂ ⊆ S_i` or `L₂ ⊆ L₁ ⊆ S_i` (with `j < i`). On `pentagon` (`C = 0`), both the
  non-transitivity witnesses (`lmrRelated_not_transitive`, `lmrRelated_closed_not_transitive`), the
  middle-set mismatch (`remark_M_equal_false_under_lmrRelated`), and the continuum-many pairwise
  unrelated full intersections (`lmrRelated_infinite_unrelated_in_section`) refute `remark:M_equal`,
  `lemma:LMR_Families_eq`, and Corollaries 2--3 for literal `lmrRelated` (repaired in
  `LMRPartition.lean` via `sortedLMRBreakpoints`).
-/

public section

namespace Papers.arxiv_2309_15573

open EuclideanGeometry MeasureTheory Polygon Set
open scoped Real EuclideanGeometry

/-! ### Section 1: Disproofs of `def:LMR_Famillies`, `lemma:LMR_Families_eq`, Corollaries 2--3 -/

section PentagonDisproofs

/-- The relation `ℒℳℛ` (`def:LMR_Famillies`, `archive.tex:1413-1420`) with `j < i`. -/
def lmrRelated {α : Type*} {m : ℕ} (S : Fin m → Set α) (K₁ K₂ : Set α) : Prop :=
  ∃ i j : Fin m, j < i ∧
    (lmrLeft S K₁ ⊆ lmrLeft S K₂ ∧ lmrLeft S K₂ ⊆ S i ∨
      lmrLeft S K₂ ⊆ lmrLeft S K₁ ∧ lmrLeft S K₁ ⊆ S i ∨ lmrLeft S K₁ = ∅ ∧ lmrLeft S K₂ = ∅) ∧
    (lmrRight S K₁ ⊆ lmrRight S K₂ ∧ lmrRight S K₂ ⊆ S j ∨
      lmrRight S K₂ ⊆ lmrRight S K₁ ∧ lmrRight S K₁ ⊆ S j ∨ lmrRight S K₁ = ∅ ∧ lmrRight S K₂ = ∅)

/-- Definitional unfolding of `lmrRelated`. -/
theorem lmrRelated_def {α : Type*} {m : ℕ} (S : Fin m → Set α) (K₁ K₂ : Set α) :
    lmrRelated S K₁ K₂ ↔ ∃ i j : Fin m, j < i ∧
      (lmrLeft S K₁ ⊆ lmrLeft S K₂ ∧ lmrLeft S K₂ ⊆ S i ∨
        lmrLeft S K₂ ⊆ lmrLeft S K₁ ∧ lmrLeft S K₁ ⊆ S i ∨
        lmrLeft S K₁ = ∅ ∧ lmrLeft S K₂ = ∅) ∧
      (lmrRight S K₁ ⊆ lmrRight S K₂ ∧ lmrRight S K₂ ⊆ S j ∨
        lmrRight S K₂ ⊆ lmrRight S K₁ ∧ lmrRight S K₁ ⊆ S j ∨
        lmrRight S K₁ = ∅ ∧ lmrRight S K₂ = ∅) := by rfl

/-- Characterization of `lmrRelated`. -/
@[simp, grind =] theorem lmrRelated_iff {α : Type*} {m : ℕ} {S : Fin m → Set α} {K₁ K₂ : Set α} :
    lmrRelated S K₁ K₂ ↔ ∃ i j : Fin m, j < i ∧
      (lmrLeft S K₁ ⊆ lmrLeft S K₂ ∧ lmrLeft S K₂ ⊆ S i ∨
        lmrLeft S K₂ ⊆ lmrLeft S K₁ ∧ lmrLeft S K₁ ⊆ S i ∨
        lmrLeft S K₁ = ∅ ∧ lmrLeft S K₂ = ∅) ∧
      (lmrRight S K₁ ⊆ lmrRight S K₂ ∧ lmrRight S K₂ ⊆ S j ∨
        lmrRight S K₂ ⊆ lmrRight S K₁ ∧ lmrRight S K₁ ⊆ S j ∨
        lmrRight S K₁ = ∅ ∧ lmrRight S K₂ = ∅) := by exact Iff.rfl

/-- Relaxed variant of `lmrRelated` allowing `j ≤ i` (`|H| = 1` single-section case). -/
def lmrRelatedLe {α : Type*} {m : ℕ} (S : Fin m → Set α) (K₁ K₂ : Set α) : Prop :=
  ∃ i j : Fin m, j ≤ i ∧
    (lmrLeft S K₁ ⊆ lmrLeft S K₂ ∧ lmrLeft S K₂ ⊆ S i ∨
      lmrLeft S K₂ ⊆ lmrLeft S K₁ ∧ lmrLeft S K₁ ⊆ S i ∨ lmrLeft S K₁ = ∅ ∧ lmrLeft S K₂ = ∅) ∧
    (lmrRight S K₁ ⊆ lmrRight S K₂ ∧ lmrRight S K₂ ⊆ S j ∨
      lmrRight S K₂ ⊆ lmrRight S K₁ ∧ lmrRight S K₁ ⊆ S j ∨ lmrRight S K₁ = ∅ ∧ lmrRight S K₂ = ∅)

/-- Definitional unfolding of `lmrRelatedLe`. -/
theorem lmrRelatedLe_def {α : Type*} {m : ℕ} (S : Fin m → Set α) (K₁ K₂ : Set α) :
    lmrRelatedLe S K₁ K₂ ↔ ∃ i j : Fin m, j ≤ i ∧
      (lmrLeft S K₁ ⊆ lmrLeft S K₂ ∧ lmrLeft S K₂ ⊆ S i ∨
        lmrLeft S K₂ ⊆ lmrLeft S K₁ ∧ lmrLeft S K₁ ⊆ S i ∨
        lmrLeft S K₁ = ∅ ∧ lmrLeft S K₂ = ∅) ∧
      (lmrRight S K₁ ⊆ lmrRight S K₂ ∧ lmrRight S K₂ ⊆ S j ∨
        lmrRight S K₂ ⊆ lmrRight S K₁ ∧ lmrRight S K₁ ⊆ S j ∨
        lmrRight S K₁ = ∅ ∧ lmrRight S K₂ = ∅) := by rfl

/-- Characterization of `lmrRelatedLe`. -/
@[simp, grind =] theorem lmrRelatedLe_iff {α : Type*} {m : ℕ}
    {S : Fin m → Set α} {K₁ K₂ : Set α} : lmrRelatedLe S K₁ K₂ ↔ ∃ i j : Fin m, j ≤ i ∧
      (lmrLeft S K₁ ⊆ lmrLeft S K₂ ∧ lmrLeft S K₂ ⊆ S i ∨
        lmrLeft S K₂ ⊆ lmrLeft S K₁ ∧ lmrLeft S K₁ ⊆ S i ∨
        lmrLeft S K₁ = ∅ ∧ lmrLeft S K₂ = ∅) ∧
      (lmrRight S K₁ ⊆ lmrRight S K₂ ∧ lmrRight S K₂ ⊆ S j ∨
        lmrRight S K₂ ⊆ lmrRight S K₁ ∧ lmrRight S K₁ ⊆ S j ∨
        lmrRight S K₁ = ∅ ∧ lmrRight S K₂ = ∅) := by exact Iff.rfl

private lemma lmrPart_symm {α : Type*} {A B C : Set α}
    (h : A ⊆ B ∧ B ⊆ C ∨ B ⊆ A ∧ A ⊆ C ∨ A = ∅ ∧ B = ∅) :
    B ⊆ A ∧ A ⊆ C ∨ A ⊆ B ∧ B ⊆ C ∨ B = ∅ ∧ A = ∅ :=
  h.elim (Or.inr ∘ Or.inl) (·.elim Or.inl fun ⟨h1, h2⟩ ↦ Or.inr (Or.inr ⟨h2, h1⟩))

/-- `lmrRelated` implies `lmrRelatedLe`. -/
theorem lmrRelated.to_le {α : Type*} {m : ℕ} {S : Fin m → Set α} {K₁ K₂ : Set α}
    (h : lmrRelated S K₁ K₂) : lmrRelatedLe S K₁ K₂ := let ⟨i, j, hlt, h'⟩ := h; ⟨i, j, hlt.le, h'⟩

/-- Symmetry of `lmrRelated`. -/
theorem lmrRelated.symm {α : Type*} {m : ℕ} {S : Fin m → Set α} {K₁ K₂ : Set α}
    (h : lmrRelated S K₁ K₂) : lmrRelated S K₂ K₁ :=
  let ⟨i, j, hji, hL, hR⟩ := h; ⟨i, j, hji, lmrPart_symm hL, lmrPart_symm hR⟩

/-- Symmetry of `lmrRelatedLe`. -/
theorem lmrRelatedLe.symm {α : Type*} {m : ℕ} {S : Fin m → Set α} {K₁ K₂ : Set α}
    (h : lmrRelatedLe S K₁ K₂) : lmrRelatedLe S K₂ K₁ :=
  let ⟨i, j, hji, hL, hR⟩ := h; ⟨i, j, hji, lmrPart_symm hL, lmrPart_symm hR⟩

/-- Strictly positively convex pentagon `((10,0), (10,5), (8,8), (2,8), (1,5))` with vertex slopes
`(0, 1/2, 1, 4, 5)` from `0`. -/
noncomputable def pentagon : Polygon (EuclideanSpace ℝ (Fin 2)) 5 :=
  ⟨![!₂[10, 0], !₂[10, 5], !₂[8, 8], !₂[2, 8], !₂[1, 5]]⟩

/-- Definitional unfolding of `pentagon`. -/
theorem pentagon_def :
    pentagon = ⟨![!₂[10, 0], !₂[10, 5], !₂[8, 8], !₂[2, 8], !₂[1, 5]]⟩ := by rfl

/-- Vertex `0` of `pentagon`. -/
@[simp, grind =] theorem pentagon_zero : pentagon 0 = !₂[10, 0] := by rfl
/-- Vertex `1` of `pentagon`. -/
@[simp, grind =] theorem pentagon_one : pentagon 1 = !₂[10, 5] := by rfl
/-- Vertex `2` of `pentagon`. -/
@[simp, grind =] theorem pentagon_two : pentagon 2 = !₂[8, 8] := by rfl
/-- Vertex `3` of `pentagon`. -/
@[simp, grind =] theorem pentagon_three : pentagon 3 = !₂[2, 8] := by rfl
/-- Vertex `4` of `pentagon`. -/
@[simp, grind =] theorem pentagon_four : pentagon 4 = !₂[1, 5] := by rfl

/-- `pentagon` is strictly positively convex with respect to `stdPlaneOrientation`. -/
theorem pentagon_isStrictlyPosConvex : pentagon.IsStrictlyPosConvex stdPlaneOrientation :=
  ⟨by decide, fun i k hki hkr ↦ by
    rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub,
      stdPlaneOrientation_areaForm_apply]
    fin_cases i <;> fin_cases k <;> simp [finRotate_apply] at hki hkr ⊢ <;> norm_num⟩

/-- Coordinate invariants satisfied by every point of `pentagon.hull ℝ`. -/
theorem pentagon_hull_bounds {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ pentagon.hull ℝ) :
    1 ≤ x 0 ∧ x 0 ≤ 10 ∧ 0 ≤ x 1 ∧ x 1 ≤ 8 ∧ x 1 ≤ 5 * x 0 := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | 1 ≤ y 0 ∧ y 0 ≤ 10 ∧ 0 ≤ y 1 ∧ y 1 ≤ 8 ∧ y 1 ≤ 5 * y 0}
  rw [Polygon.hull_def] at hx
  refine convexHull_min (s := pentagon.vertexSet) (t := B)
    (fun _ ⟨k, hk⟩ ↦ by subst hk; fin_cases k <;> simp [B] <;> norm_num)
    (fun a ha b hb u v hu hv _ ↦ ?_) hx
  simp only [B, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha hb ⊢
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The origin `0` lies strictly outside `pentagon.hull ℝ`. -/
theorem zero_notMem_pentagon_hull : (0 : EuclideanSpace ℝ (Fin 2)) ∉ pentagon.hull ℝ :=
  fun h ↦ by have := (pentagon_hull_bounds h).1; simp at this; linarith

private noncomputable abbrev pentθ₀ : ℝ :=
  exteriorRefAngle pentagon 0 pentagon_isStrictlyPosConvex zero_notMem_pentagon_hull
private noncomputable abbrev pentAng : List ℝ :=
  sortedVertexAngles pentagon 0 pentagon_isStrictlyPosConvex zero_notMem_pentagon_hull
private noncomputable abbrev pentCl :=
  closedVertexSection pentagon 0 pentagon_isStrictlyPosConvex zero_notMem_pentagon_hull
private noncomputable abbrev pentOp :=
  openVertexSection pentagon 0 pentagon_isStrictlyPosConvex zero_notMem_pentagon_hull
private noncomputable abbrev pentψ₀ : ℝ :=
  ccwAngle (planeToComplexL2 (unitDir pentθ₀)) (planeToComplexL2 (pentagon 0 - 0))

private lemma mem_openSector_arctan_iff {s₁ s₂ : ℝ} (hs1 : 0 ≤ s₁) (hs12 : s₁ < s₂)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ openSector 0 (Real.arctan s₁) (Real.arctan s₂ - Real.arctan s₁) ↔
      s₁ * x 0 < x 1 ∧ x 1 < s₂ * x 0 := by
  rw [mem_openSector_iff_areaForm (sub_pos.mpr (Real.arctan_strictMono hs12))
      (by linarith [Real.arctan_nonneg.mpr hs1, Real.arctan_lt_pi_div_two s₂, Real.pi_pos]),
    sub_zero, add_sub_cancel, stdPlaneOrientation.areaForm_swap x, areaForm_unitDir_arctan,
    areaForm_unitDir_arctan, mul_pos_iff_of_pos_left (Real.cos_arctan_pos s₁),
    neg_mul_eq_mul_neg, mul_pos_iff_of_pos_left (Real.cos_arctan_pos s₂), sub_pos]; simp [sub_pos]

private lemma mem_openSector_arctan_pi_div_two_iff {s : ℝ} (hs : 0 < s)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ pentagon.hull ℝ) :
    x ∈ openSector 0 (Real.arctan s) (π / 2) ↔ s * x 0 < x 1 := by
  have hb := pentagon_hull_bounds hx; have hc := Real.cos_arctan_pos s
  rw [mem_openSector_iff_areaForm (by positivity) (by linarith [Real.pi_pos]), sub_zero,
    areaForm_unitDir_arctan, mul_pos_iff_of_pos_left hc, sub_pos]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rw [stdPlaneOrientation_areaForm_apply, unitDir_apply_zero, unitDir_apply_one,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, sin_arctan_eq]
  nlinarith [hb.1, hc, mul_nonneg hs.le hb.2.2.1]

private lemma ccwAngle_pentagon_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ pentagon.hull ℝ) :
    ccwAngle (planeToComplexL2 (unitDir pentθ₀)) (planeToComplexL2 (x - 0)) =
      pentψ₀ + Real.arctan (x 1 / x 0) := by
  set u₀ := planeToComplexL2 (unitDir pentθ₀)
  set v₀ := planeToComplexL2 (pentagon 0 - 0); set vx := planeToComplexL2 (x - 0)
  have hb := pentagon_hull_bounds hx; have hx0 : 0 < x 0 := by linarith
  set σ := Real.arctan (x 1 / x 0); have hcσ := Real.cos_arctan_pos (x 1 / x 0)
  have hx_exp : vx = (x 0 / Real.cos σ) • ((1 : ℂ) * Complex.exp ((σ : ℂ) * Complex.I)) := by
    rw [Complex.real_smul, one_mul]; refine Complex.ext ?_ ?_ <;>
      simp only [vx, sub_zero, planeToComplexL2_apply, Fin.isValue, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
    · exact (div_mul_cancel₀ _ hcσ.ne').symm
    · rw [show σ = Real.arctan (x 1 / x 0) from rfl, sin_arctan_eq]; field_simp
  have hv₀_eq : v₀ = (10 : ℝ) • (1 : ℂ) := Complex.ext (by simp [v₀]) (by simp [v₀])
  have hv₀_ne : v₀ ≠ 0 := by intro h; simp [v₀] at h
  have hvx_ne : vx ≠ 0 := fun h ↦ zero_notMem_pentagon_hull <|
    (norm_eq_zero.mp <| by simpa [vx] using congrArg norm h) ▸ hx
  have hccw0x : ccwAngle v₀ vx = σ := by
    rw [hv₀_eq, ← one_smul ℝ vx, ccwAngle_smul (by norm_num) zero_lt_one, hx_exp]
    exact ccwAngle_smul_mul_exp one_ne_zero (div_pos hx0 hcσ)
      (Real.arctan_nonneg.mpr (div_nonneg hb.2.2.1 hx0.le))
      (by dsimp [σ]; linarith [Real.arctan_lt_pi_div_two (x 1 / x 0), Real.pi_pos])
  rcases eq_or_lt_of_le hb.2.2.1 with hx1_0 | hx1_pos
  · have hsmul : vx = (x 0 / 10) • v₀ :=
      Complex.ext (by simp [vx, v₀]) (by simp [vx, v₀, ← hx1_0])
    rw [show σ = 0 by simp [σ, ← hx1_0], add_zero, hsmul, ← one_smul ℝ u₀]
    exact ccwAngle_smul zero_lt_one (div_pos hx0 (by norm_num)) u₀ v₀
  · have hle : ccwAngle u₀ v₀ ≤ ccwAngle u₀ vx := le_of_not_gt fun hgt ↦ by
      have := ccwAngle_add_ccwAngle (planeToComplexL2_unitDir_ne_zero pentθ₀) hv₀_ne hvx_ne hgt.le
      have := ccwAngle_add_symm hv₀_ne hvx_ne
        (by linarith [hccw0x, Real.arctan_pos.mpr (div_pos hx1_pos hx0)])
      have h0m := ccwAngle_exteriorRefAngle_mem_Ioo pentagon 0 pentagon_isStrictlyPosConvex
        zero_notMem_pentagon_hull (pentagon.apply_mem_hull ℝ 0)
      linarith [ccwAngle_nonneg u₀ vx, Real.arctan_lt_pi_div_two (x 1 / x 0), h0m.2]
    rw [← ccwAngle_add_ccwAngle (planeToComplexL2_unitDir_ne_zero pentθ₀) hvx_ne hv₀_ne hle,
      hccw0x]

private noncomputable def pentSlope : ℕ → ℝ
  | 0 => 0 | 1 => 1 / 2 | 2 => 1 | 3 => 4 | _ => 5

private lemma pentSlope_mono : Monotone pentSlope :=
  monotone_nat_of_le_succ fun k ↦ by rcases k with _ | _ | _ | _ | _ <;> norm_num [pentSlope]

private lemma sortedVertexAngles_pentagon :
    pentAng = [pentψ₀ + Real.arctan 0, pentψ₀ + Real.arctan (1 / 2), pentψ₀ + Real.arctan 1,
      pentψ₀ + Real.arctan 4, pentψ₀ + Real.arctan 5] := by
  refine (sortedLT_sortedVertexAngles pentagon 0 pentagon_isStrictlyPosConvex
    zero_notMem_pentagon_hull).eq_of_mem_iff (List.sortedLT_iff_pairwise.mpr ?_) fun a ↦ ?_
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, false_imp_iff,
      forall_eq_or_imp, List.Pairwise.nil, and_true, add_lt_add_iff_left,
      Real.arctan_strictMono.lt_iff_lt]; norm_num
  · rw [mem_sortedVertexAngles_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [← hk, ccwAngle_pentagon_eq (pentagon.apply_mem_hull ℝ k)]
      fin_cases k <;> simp <;> norm_num
    · rcases h with rfl | rfl | rfl | rfl | rfl <;>
        [refine ⟨0, ?_⟩; refine ⟨1, ?_⟩; refine ⟨2, ?_⟩; refine ⟨3, ?_⟩; refine ⟨4, ?_⟩] <;>
        (rw [ccwAngle_pentagon_eq (pentagon.apply_mem_hull ℝ _)]; simp) <;> norm_num

private lemma pentAng_len : pentAng.length = 5 := by simp [sortedVertexAngles_pentagon]

private noncomputable def pentIdx (k : Fin 4) : Fin (pentAng.length - 1) :=
  ⟨k.1, by have := pentAng_len; omega⟩

private lemma pentIdx_ne {a b : Fin 4} (h : a ≠ b) : pentIdx a ≠ pentIdx b :=
  fun he ↦ h (Fin.ext (congrArg (Fin.val : Fin (pentAng.length - 1) → ℕ) he))

private lemma pentagon_section_slope_iff {i : Fin (pentAng.length - 1)}
    {x : EuclideanSpace ℝ (Fin 2)} :
    (x ∈ pentCl i ↔ x ∈ pentagon.hull ℝ ∧ pentSlope i.1 * x 0 ≤ x 1 ∧
      x 1 ≤ pentSlope (i.1 + 1) * x 0) ∧
    (x ∈ pentOp i ↔ x ∈ pentagon.hull ℝ ∧ pentSlope i.1 * x 0 < x 1 ∧
      x 1 < pentSlope (i.1 + 1) * x 0) := by
  have hi4 : i.1 < 4 := lt_of_lt_of_eq i.isLt (by rw [pentAng_len])
  have hget : ∀ k (hk : k ≤ 4), pentAng[k]'(by have := pentAng_len; omega) =
      pentψ₀ + Real.arctan (pentSlope k) := fun k _ ↦ by
    interval_cases k <;> simp [sortedVertexAngles_pentagon, pentSlope]
  have hb := sortedVertexAngles_section_bounds pentagon 0 pentagon_isStrictlyPosConvex
    zero_notMem_pentagon_hull i
  by_cases hxH : x ∈ pentagon.hull ℝ
  · have hx0 : 0 < x 0 := by linarith [(pentagon_hull_bounds hxH).1]
    have hs := mem_sector_rel_iff_ccwAngle (ne_of_mem_hull zero_notMem_pentagon_hull hxH)
      hb.1 hb.2.1 hb.2.2.1 (ccwAngle_exteriorRefAngle_mem_Ioo pentagon 0
        pentagon_isStrictlyPosConvex zero_notMem_pentagon_hull hxH)
    rw [mem_closedVertexSection_iff, mem_openVertexSection_iff, hs.1, hs.2,
      ccwAngle_pentagon_eq hxH]
    simp [hget i.1 (by omega), hget (i.1 + 1) (by omega), Real.arctan_strictMono.le_iff_le,
      Real.arctan_strictMono.lt_iff_lt, le_div_iff₀ hx0, div_le_iff₀ hx0, lt_div_iff₀ hx0,
      div_lt_iff₀ hx0, hxH]
  · simp [mem_closedVertexSection_iff, mem_openVertexSection_iff, hxH]

private lemma pent_seg_mem (i j : Fin 5) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p = (1 - t) • pentagon i + t • pentagon j) :
    p ∈ pentagon.hull ℝ :=
  hp ▸ Polygon.hull_def ℝ pentagon ▸ (convex_convexHull ℝ pentagon.vertexSet).segment_subset
    (subset_convexHull ℝ _ ⟨i, rfl⟩) (subset_convexHull ℝ _ ⟨j, rfl⟩)
    ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩

private lemma pent_seg23_mem {s : ℝ} (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    !₂[8 / s, 8] ∈ pentagon.hull ℝ :=
  have hs0 : 0 < s := by linarith
  pent_seg_mem 2 3 (t := (8 - 8 / s) / 6)
    (by have := (div_le_iff₀ hs0).mpr (by linarith : (8 : ℝ) ≤ 8 * s); linarith)
    (by have := (le_div_iff₀ hs0).mpr (by linarith : 2 * s ≤ 8); linarith)
    (by ext k; fin_cases k <;> simp <;> ring)

private lemma pent_p25_mem : !₂[25 / 3, 15 / 2] ∈ pentagon.hull ℝ :=
  pent_seg_mem 1 2 (t := 5 / 6) (by norm_num) (by norm_num)
    (by ext j; fin_cases j <;> simp <;> norm_num)

private lemma pent_ray {x₀ s : ℝ} (hx0 : 0 ≤ x₀) (hx : !₂[x₀, s * x₀] ∈ pentagon.hull ℝ) :
    ∃ x ∈ pentagon.hull ℝ, x ∈ closedRay 0 (Real.arctan s) :=
  ⟨!₂[x₀, s * x₀], hx, mem_closedRay_iff.mpr ⟨x₀ / Real.cos (Real.arctan s),
    div_nonneg hx0 (Real.cos_arctan_pos s).le, by
      ext j; fin_cases j <;> simp [unitDir_apply_zero, unitDir_apply_one, sin_arctan_eq] <;>
        field_simp [(Real.cos_arctan_pos s).ne']⟩⟩

private lemma pent_seg23_ray {s : ℝ} (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    ∃ x ∈ pentagon.hull ℝ, x ∈ closedRay 0 (Real.arctan s) :=
  pent_ray (x₀ := 8 / s) (div_nonneg (by norm_num) (by linarith)) <| by
    rw [show s * (8 / s) = 8 by field_simp [(by linarith : (0 : ℝ) < s).ne']]
    exact pent_seg23_mem hs1 hs4

private lemma pent_fullyIntersects_arctan {s₁ s₂ φ : ℝ}
    (hφ : Real.arctan s₁ + φ = Real.arctan s₂)
    (h1 : ∃ x ∈ pentagon.hull ℝ, x ∈ closedRay 0 (Real.arctan s₁))
    (h2 : ∃ y ∈ pentagon.hull ℝ, y ∈ closedRay 0 (Real.arctan s₂)) :
    sectorFullyIntersectsPolygon pentagon 0 (Real.arctan s₁) φ :=
  sectorFullyIntersectsPolygon_iff.mpr
    ⟨nonempty_closedRay_inter_boundary_of_hull pentagon_isStrictlyPosConvex
        zero_notMem_pentagon_hull _ (let ⟨x, hx, hxr⟩ := h1; ⟨x, hxr, hx⟩),
     nonempty_closedRay_inter_boundary_of_hull pentagon_isStrictlyPosConvex
        zero_notMem_pentagon_hull _ (let ⟨y, hy, hyr⟩ := h2; hφ ▸ ⟨y, hyr, hy⟩)⟩

private lemma pent_partiallyIntersects_arctan {s : ℝ} (hs : 0 < s)
    (h : ∃ x ∈ pentagon.hull ℝ, x ∈ closedRay 0 (Real.arctan s)) :
    sectorPartiallyIntersectsPolygon pentagon 0 (Real.arctan s) (π / 2) :=
  sectorPartiallyIntersectsPolygon_iff.mpr
    (Or.inl ⟨nonempty_closedRay_inter_boundary_of_hull pentagon_isStrictlyPosConvex
        zero_notMem_pentagon_hull _ (let ⟨x, hx, hxr⟩ := h; ⟨x, hxr, hx⟩), fun ⟨y, hyr, hyB⟩ ↦ by
      obtain ⟨t, _, rfl⟩ := mem_closedRay_iff.mp hyr
      have hy0 := (pentagon_hull_bounds (Polygon.boundary_subset_hull ℝ pentagon hyB)).1
      simp only [zero_add, PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero,
        Real.cos_add_pi_div_two] at hy0
      have := Real.sin_pos_of_pos_of_lt_pi (Real.arctan_pos.mpr hs)
        ((Real.arctan_lt_pi_div_two _).trans (by linarith [Real.pi_pos]))
      nlinarith⟩)

private lemma pent_hit_minmax {S : Fin (pentAng.length - 1) → Set (EuclideanSpace ℝ (Fin 2))}
    {K : Set (EuclideanSpace ℝ (Fin 2))} {s₁ : ℝ}
    (hSb : ∀ q x, x ∈ S q → x ∈ pentagon.hull ℝ ∧ pentSlope q.1 * x 0 ≤ x 1 ∧
      x 1 ≤ pentSlope (q.1 + 1) * x 0)
    (hK1 : ∀ x ∈ K, x ∈ pentagon.hull ℝ ∧ s₁ * x 0 < x 1)
    {a b : Fin 4} {xa xb : EuclideanSpace ℝ (Fin 2)}
    (hxa : xa ∈ S (pentIdx a) ∧ xa ∈ K) (hxb : xb ∈ S (pentIdx b) ∧ xb ∈ K)
    (ha_s : pentSlope a.1 ≤ s₁)
    (hb_u : b.1 = 3 ∨ ∃ s₂, (∀ x ∈ K, x 1 < s₂ * x 0) ∧ s₂ ≤ pentSlope (b.1 + 1)) :
    ∃ h : (hitIndices S K).Nonempty,
      (hitIndices S K).min' h = pentIdx a ∧ (hitIndices S K).max' h = pentIdx b := by
  have ha : pentIdx a ∈ hitIndices S K := mem_hitIndices_iff.mpr ⟨xa, hxa⟩
  have hb : pentIdx b ∈ hitIndices S K := mem_hitIndices_iff.mpr ⟨xb, hxb⟩
  refine ⟨⟨pentIdx a, ha⟩, le_antisymm ((hitIndices S K).min'_le _ ha)
      ((hitIndices S K).le_min' _ _ fun q hq ↦ ?_),
    le_antisymm ((hitIndices S K).max'_le _ _ fun q hq ↦ ?_) ((hitIndices S K).le_max' _ hb)⟩
  · obtain ⟨x, hxS, hxK⟩ := mem_hitIndices_iff.mp hq; obtain ⟨hxH, _, hr⟩ := hSb q x hxS
    have hx0 : 0 < x 0 := by linarith [(pentagon_hull_bounds hxH).1]
    have hs1 : s₁ < pentSlope (q.1 + 1) :=
      (mul_lt_mul_iff_right₀ hx0).mp (by linarith [(hK1 x hxK).2])
    exact Fin.le_def.mpr <| not_lt.mp fun hlt ↦
      by linarith [pentSlope_mono (show q.1 + 1 ≤ a.1 from hlt)]
  · rcases hb_u with hb3 | ⟨s₂, hK2, hb_s⟩
    · have := pentAng_len; have := q.isLt; exact Fin.le_def.mpr (by dsimp [pentIdx]; omega)
    · obtain ⟨x, hxS, hxK⟩ := mem_hitIndices_iff.mp hq; obtain ⟨hxH, hl, _⟩ := hSb q x hxS
      have hx0 : 0 < x 0 := by linarith [(pentagon_hull_bounds hxH).1]
      have hs2 : pentSlope q.1 < s₂ := (mul_lt_mul_iff_right₀ hx0).mp (by linarith [hK2 x hxK])
      exact Fin.le_def.mpr <| not_lt.mp fun hlt ↦
        by linarith [pentSlope_mono (show b.1 + 1 ≤ q.1 from hlt)]

private lemma pent_seg23_lt {s₁ p s₂ : ℝ} (hp : 0 < p) (h1 : s₁ < p) (h2 : p < s₂) :
    s₁ * (!₂[8 / p, 8] : EuclideanSpace ℝ (Fin 2)) 0 < !₂[8 / p, 8] 1 ∧
      (!₂[8 / p, 8] : EuclideanSpace ℝ (Fin 2)) 1 < s₂ * !₂[8 / p, 8] 0 := by
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by rw [mul_div_assoc', div_lt_iff₀ hp]; nlinarith,
    by rw [mul_div_assoc', lt_div_iff₀ hp]; nlinarith⟩

private lemma lmrRelated_of_single {α : Type*} {m : ℕ} {S : Fin m → Set α} {K₁ K₂ : Set α}
    {i j : Fin m} (hji : j < i) (h1 : (hitIndices S K₁).Nonempty) (h2 : (hitIndices S K₂).Nonempty)
    (hmin1 : (hitIndices S K₁).min' h1 = j) (hmax1 : (hitIndices S K₁).max' h1 = i)
    (hmin2 : (hitIndices S K₂).min' h2 = i) (hmax2 : (hitIndices S K₂).max' h2 = i)
    (hdir : (∀ x ∈ K₁, x ∈ S i → x ∈ K₂) ∨ (∀ x ∈ K₂, x ∈ S i → x ∈ K₁)) :
    lmrRelated S K₁ K₂ :=
  ⟨i, j, hji, hdir.elim
    (fun hs ↦ Or.inl ⟨fun _ hx ↦ let ⟨_, hK, hS⟩ := mem_lmrLeft_iff.mp hx
        mem_lmrLeft_iff.mpr ⟨h2, hs _ hK (hmax1 ▸ hS), hmax2 ▸ hmax1 ▸ hS⟩,
      fun _ hx ↦ hmax2 ▸ (mem_lmrLeft_iff.mp hx).2.2⟩)
    (fun hs ↦ Or.inr (Or.inl ⟨fun _ hx ↦ let ⟨_, hK, hS⟩ := mem_lmrLeft_iff.mp hx
        mem_lmrLeft_iff.mpr ⟨h1, hs _ hK (hmax2 ▸ hS), hmax1 ▸ hmax2 ▸ hS⟩,
      fun _ hx ↦ hmax1 ▸ (mem_lmrLeft_iff.mp hx).2.2⟩)),
    Or.inr (Or.inl ⟨fun _ hx ↦ absurd (hmin2.trans hmax2.symm) (mem_lmrRight_iff.mp hx).2.1,
      fun _ hx ↦ hmin1 ▸ (mem_lmrRight_iff.mp hx).2.2.2⟩)⟩

private lemma pent_not_lmrRelatedLe_of_min {m : ℕ}
    {S : Fin m → Set (EuclideanSpace ℝ (Fin 2))} {K₁ K₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {q₁ r₁ q₂ r₂ : Fin m} (hne1 : q₁ ≠ r₁) (hne2 : q₂ ≠ r₂)
    {h1 : (hitIndices S K₁).Nonempty} {h2 : (hitIndices S K₂).Nonempty}
    (hmin1 : (hitIndices S K₁).min' h1 = q₁) (hmax1 : (hitIndices S K₁).max' h1 = r₁)
    (hmin2 : (hitIndices S K₂).min' h2 = q₂) (hmax2 : (hitIndices S K₂).max' h2 = r₂)
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (h1p : p₁ ∈ S q₁ ∧ p₁ ∈ K₁) (h2p : p₂ ∈ S q₂ ∧ p₂ ∈ K₂)
    (hn1 : p₁ ∈ K₂ → p₁ ∈ S q₂ → False) (hn2 : p₂ ∈ K₁ → p₂ ∈ S q₁ → False) :
    ¬ lmrRelatedLe S K₁ K₂ := by
  rintro ⟨_, _, _, _, hR⟩
  have h1r : p₁ ∈ lmrRight S K₁ :=
    mem_lmrRight_iff.mpr ⟨h1, by rwa [hmin1, hmax1], h1p.2, hmin1 ▸ h1p.1⟩
  have h2r : p₂ ∈ lmrRight S K₂ :=
    mem_lmrRight_iff.mpr ⟨h2, by rwa [hmin2, hmax2], h2p.2, hmin2 ▸ h2p.1⟩
  rcases hR with ⟨h12, _⟩ | ⟨h21, _⟩ | ⟨he, _⟩
  · obtain ⟨_, _, hk, hs⟩ := mem_lmrRight_iff.mp (h12 h1r); exact hn1 hk (hmin2 ▸ hs)
  · obtain ⟨_, _, hk, hs⟩ := mem_lmrRight_iff.mp (h21 h2r); exact hn2 hk (hmin1 ▸ hs)
  · rw [he] at h1r; exact h1r

private lemma pent_lmrLeft_eq_of_K14 {K : Set (EuclideanSpace ℝ (Fin 2))}
    {xm : EuclideanSpace ℝ (Fin 2)} (hxmOp : xm ∈ pentOp (pentIdx 2)) (hxmK : xm ∈ K)
    (hK14 : ∀ x ∈ K, x ∈ pentagon.hull ℝ ∧ 1 * x 0 < x 1 ∧ x 1 < 4 * x 0) :
    lmrLeft pentCl K = K ∧ lmrLeft pentOp K = K := by
  have hsingle : ∀ (S : Fin (pentAng.length - 1) → Set (EuclideanSpace ℝ (Fin 2))),
      (∀ q x, x ∈ S q → x ∈ pentagon.hull ℝ ∧ pentSlope q.1 * x 0 ≤ x 1 ∧
        x 1 ≤ pentSlope (q.1 + 1) * x 0) →
      xm ∈ S (pentIdx 2) → (∀ x ∈ K, x ∈ S (pentIdx 2)) → lmrLeft S K = K :=
    fun S hSb hxmS hKi2 ↦ by
      have hHit : hitIndices S K = {pentIdx 2} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨mem_hitIndices_iff.mpr ⟨xm, hxmS, hxmK⟩, fun q hq ↦ by
          obtain ⟨x, hxS, hxK⟩ := mem_hitIndices_iff.mp hq
          obtain ⟨hxH, hl, hr⟩ := hSb q x hxS; have hx0 := (pentagon_hull_bounds hxH).1
          obtain ⟨_, h1, h2⟩ := hK14 x hxK
          have hq4 : q.1 < 4 := lt_of_lt_of_eq q.isLt (by rw [pentAng_len])
          exact Fin.ext (by interval_cases hq : q.1 <;> simp [pentSlope] at hl hr <;>
            first | rfl | nlinarith)⟩
      have hne : (hitIndices S K).Nonempty := ⟨pentIdx 2, by simp [hHit]⟩
      rw [lmrLeft_def, dite_eq_left hne, show (hitIndices S K).max' hne = pentIdx 2 by
        simp [hHit], inter_eq_left]; exact hKi2
  exact ⟨hsingle _ (fun _ _ h ↦ pentagon_section_slope_iff.1.mp h) (mem_closedVertexSection_iff.mpr
      ⟨openSector_subset_closedSector _ _ _ (mem_openVertexSection_iff.mp hxmOp).1,
        (mem_openVertexSection_iff.mp hxmOp).2⟩) fun x hx ↦ pentagon_section_slope_iff.1.mpr
      ⟨(hK14 x hx).1, by simpa [pentSlope, pentIdx] using (hK14 x hx).2.1.le,
        by simpa [pentSlope, pentIdx] using (hK14 x hx).2.2.le⟩,
    hsingle _ (fun _ _ h ↦ let ⟨a, b, c⟩ := pentagon_section_slope_iff.2.mp h; ⟨a, b.le, c.le⟩)
      hxmOp fun x hx ↦ pentagon_section_slope_iff.2.mpr ⟨(hK14 x hx).1,
        by simpa [pentSlope, pentIdx] using (hK14 x hx).2.1,
        by simpa [pentSlope, pentIdx] using (hK14 x hx).2.2⟩⟩

/-- **Disproof of `lemma:LMR_Families_eq` on open sections (`archive.tex:1433-1440`)**:
on `pentagon` (`C = 0`, `φ = arctan (1 / 2)`) with `θ₁ = arctan (2 / 5)`, `θ₂ = π / 4`,
`θ₃ = arctan (4 / 5)`, all three satisfy `sectorFullyIntersectsPolygon`, `K₁ ~ K₂` and `K₂ ~ K₃`
under `lmrRelated`, yet neither `lmrRelatedLe` nor `lmrRelated` holds for `(K₁, K₃)`. -/
theorem lmrRelated_not_transitive :
    let S := openVertexSection pentagon 0 pentagon_isStrictlyPosConvex zero_notMem_pentagon_hull
    let φ : ℝ := Real.arctan (1 / 2)
    let θ₁ : ℝ := Real.arctan (2 / 5)
    let θ₂ : ℝ := π / 4
    let θ₃ : ℝ := Real.arctan (4 / 5)
    let K : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun θ ↦ pentagon.hull ℝ ∩ openSector 0 θ φ
    0 < φ ∧ φ < π ∧ sectorFullyIntersectsPolygon pentagon 0 θ₁ φ ∧
      sectorFullyIntersectsPolygon pentagon 0 θ₂ φ ∧
      sectorFullyIntersectsPolygon pentagon 0 θ₃ φ ∧
      lmrRelated S (K θ₁) (K θ₂) ∧ lmrRelated S (K θ₂) (K θ₃) ∧
      ¬ lmrRelatedLe S (K θ₁) (K θ₃) ∧ ¬ lmrRelated S (K θ₁) (K θ₃) := by
  intro S φ θ₁ θ₂ θ₃ K
  have hφ0 : 0 < φ := Real.arctan_pos.mpr (by norm_num)
  have hφπ : φ < π := (Real.arctan_lt_pi_div_two _).trans (by linarith [Real.pi_pos])
  have hθ2 : θ₂ = Real.arctan 1 := Real.arctan_one.symm
  have hs1 : θ₁ + φ = Real.arctan (9 / 8) := by
    dsimp [θ₁, φ]; rw [Real.arctan_add (by norm_num)]; norm_num
  have hs2 : θ₂ + φ = Real.arctan 3 := by
    rw [hθ2]; dsimp [φ]; rw [Real.arctan_add (by norm_num)]; norm_num
  have hs3 : θ₃ + φ = Real.arctan (13 / 6) := by
    dsimp [θ₃, φ]; rw [Real.arctan_add (by norm_num)]; norm_num
  have hK : ∀ {θ s₁ s₂ : ℝ}, θ = Real.arctan s₁ → 0 ≤ s₁ → s₁ < s₂ → θ + φ = Real.arctan s₂ →
      ∀ x, x ∈ K θ ↔ x ∈ pentagon.hull ℝ ∧ s₁ * x 0 < x 1 ∧ x 1 < s₂ * x 0 :=
    fun {θ s₁ s₂} hθ h1 h12 hφ x ↦ by dsimp [K]; rw [hθ, show φ = Real.arctan s₂ -
      Real.arctan s₁ by linarith, mem_inter_iff, mem_openSector_arctan_iff h1 h12]
  have hK1 := hK rfl (by norm_num) (by norm_num) hs1
  have hK2 := hK hθ2 (by norm_num) (by norm_num) hs2
  have hK3 := hK rfl (by norm_num) (by norm_num) hs3
  have hp10 : !₂[10, 9 / 2] ∈ pentagon.hull ℝ := pent_seg_mem 0 1 (t := 9 / 10)
    (by norm_num) (by norm_num) (by ext j; fin_cases j <;> simp <;> norm_num)
  have hp48 := pent_seg23_mem (s := 2) (by norm_num) (by norm_num)
  have hp128 := pent_seg23_mem (s := 17 / 16) (by norm_num) (by norm_num)
  have hop : ∀ q x, x ∈ pentOp q → x ∈ pentagon.hull ℝ ∧ pentSlope q.1 * x 0 ≤ x 1 ∧
      x 1 ≤ pentSlope (q.1 + 1) * x 0 := fun _ _ h ↦
    let ⟨a, b, c⟩ := pentagon_section_slope_iff.2.mp h; ⟨a, b.le, c.le⟩
  have hx10 : !₂[10, 9 / 2] ∈ pentOp (pentIdx 0) ∧ !₂[10, 9 / 2] ∈ K θ₁ :=
    ⟨pentagon_section_slope_iff.2.mpr
        ⟨hp10, by norm_num [pentSlope, pentIdx], by norm_num [pentSlope, pentIdx]⟩,
      (hK1 _).mpr ⟨hp10, by norm_num, by norm_num⟩⟩
  have hx128 : !₂[8 / (17 / 16), 8] ∈ pentOp (pentIdx 2) ∧ !₂[8 / (17 / 16), 8] ∈ K θ₁ :=
    ⟨pentagon_section_slope_iff.2.mpr
        ⟨hp128, by norm_num [pentSlope, pentIdx], by norm_num [pentSlope, pentIdx]⟩,
      (hK1 _).mpr ⟨hp128, by norm_num, by norm_num⟩⟩
  have hx48_2 : !₂[8 / 2, 8] ∈ pentOp (pentIdx 2) ∧ !₂[8 / 2, 8] ∈ K θ₂ :=
    ⟨pentagon_section_slope_iff.2.mpr
        ⟨hp48, by norm_num [pentSlope, pentIdx], by norm_num [pentSlope, pentIdx]⟩,
      (hK2 _).mpr ⟨hp48, by norm_num, by norm_num⟩⟩
  have hx25 : !₂[25 / 3, 15 / 2] ∈ pentOp (pentIdx 1) ∧ !₂[25 / 3, 15 / 2] ∈ K θ₃ :=
    ⟨pentagon_section_slope_iff.2.mpr
        ⟨pent_p25_mem, by norm_num [pentSlope, pentIdx], by norm_num [pentSlope, pentIdx]⟩,
      (hK3 _).mpr ⟨pent_p25_mem, by norm_num, by norm_num⟩⟩
  have hx48_3 : !₂[8 / 2, 8] ∈ pentOp (pentIdx 2) ∧ !₂[8 / 2, 8] ∈ K θ₃ :=
    ⟨hx48_2.1, (hK3 _).mpr ⟨hp48, by norm_num, by norm_num⟩⟩
  obtain ⟨h1, hmin1, hmax1⟩ := pent_hit_minmax hop
    (fun x h ↦ ⟨((hK1 x).mp h).1, ((hK1 x).mp h).2.1⟩) (a := 0) (b := 2) hx10 hx128
    (by norm_num [pentSlope])
    (Or.inr ⟨9 / 8, fun x h ↦ ((hK1 x).mp h).2.2, by norm_num [pentSlope]⟩)
  obtain ⟨h2, hmin2, hmax2⟩ := pent_hit_minmax hop
    (fun x h ↦ ⟨((hK2 x).mp h).1, ((hK2 x).mp h).2.1⟩) (a := 2) (b := 2) hx48_2 hx48_2
    (by norm_num [pentSlope]) (Or.inr ⟨3, fun x h ↦ ((hK2 x).mp h).2.2, by norm_num [pentSlope]⟩)
  obtain ⟨h3, hmin3, hmax3⟩ := pent_hit_minmax hop
    (fun x h ↦ ⟨((hK3 x).mp h).1, ((hK3 x).mp h).2.1⟩) (a := 1) (b := 2) hx25 hx48_3
    (by norm_num [pentSlope])
    (Or.inr ⟨13 / 6, fun x h ↦ ((hK3 x).mp h).2.2, by norm_num [pentSlope]⟩)
  have hsub2 : ∀ {s : ℝ}, s ≤ 3 → ∀ x ∈ pentagon.hull ℝ, x 1 < s * x 0 →
      x ∈ S (pentIdx 2) → x ∈ K θ₂ := fun _ x hxH _ hxS ↦ (hK2 x).mpr ⟨hxH,
    by simpa [pentSlope, pentIdx] using (pentagon_section_slope_iff.2.mp hxS).2.1,
    by nlinarith [(pentagon_hull_bounds hxH).1]⟩
  have hnot13 : ¬ lmrRelatedLe S (K θ₁) (K θ₃) := pent_not_lmrRelatedLe_of_min
    (pentIdx_ne (by decide)) (pentIdx_ne (by decide)) hmin1 hmax1 hmin3 hmax3 hx10 hx25
    (fun hk _ ↦ by have := ((hK3 _).mp hk).2.1; norm_num at this)
    (fun _ hs ↦ by
      have := (pentagon_section_slope_iff.2.mp hs).2.2; norm_num [pentSlope, pentIdx] at this)
  refine ⟨hφ0, hφπ, pent_fullyIntersects_arctan hs1 (pent_ray (x₀ := 10) (s := 2 / 5)
      (by norm_num) (pent_seg_mem 0 1 (t := 4 / 5) (by norm_num) (by norm_num)
        (by ext j; fin_cases j <;> simp <;> norm_num)))
      (pent_seg23_ray (by norm_num) (by norm_num)),
    hθ2 ▸ pent_fullyIntersects_arctan (hθ2 ▸ hs2) (pent_seg23_ray (by norm_num)
      (by norm_num)) (pent_seg23_ray (by norm_num) (by norm_num)),
    pent_fullyIntersects_arctan hs3 (pent_ray (x₀ := 200 / 23) (s := 4 / 5) (by norm_num)
      (pent_seg_mem 1 2 (t := 15 / 23) (by norm_num) (by norm_num)
        (by ext j; fin_cases j <;> simp <;> norm_num)))
      (pent_seg23_ray (by norm_num) (by norm_num)),
    lmrRelated_of_single (by simp [Fin.lt_def, pentIdx]) h1 h2 hmin1 hmax1 hmin2 hmax2
      (Or.inl fun x hxK ↦ hsub2 (by norm_num) x ((hK1 x).mp hxK).1 ((hK1 x).mp hxK).2.2),
    (lmrRelated_of_single (by simp [Fin.lt_def, pentIdx]) h3 h2 hmin3 hmax3 hmin2 hmax2
      (Or.inl fun x hxK ↦ hsub2 (by norm_num) x ((hK3 x).mp hxK).1 ((hK3 x).mp hxK).2.2)).symm,
    hnot13, (hnot13 ·.to_le)⟩

/-- **Disproof of `remark:M_equal` (`archive.tex:1422-1431`) on `closedVertexSection`**: on
`pentagon` (`C = 0`, `φ = π / 2`) with `θ₁ = arctan (3 / 4)` and `θ₂ = arctan (9 / 2)`, both
sectors partially intersect `pentagon`, `lmrRelated S (K θ₁) (K θ₂)` holds, yet
`lmrMiddle S (K θ₂) = ∅` while `lmrMiddle S (K θ₁)` contains `openVertexSection ... 2` (of strictly
positive area), so `lmrMiddle S (K θ₁) ≠ lmrMiddle S (K θ₂)` and their areas differ. -/
theorem remark_M_equal_false_under_lmrRelated :
    let S := closedVertexSection pentagon 0 pentagon_isStrictlyPosConvex zero_notMem_pentagon_hull
    let φ : ℝ := π / 2
    let θ₁ : ℝ := Real.arctan (3 / 4)
    let θ₂ : ℝ := Real.arctan (9 / 2)
    let K : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun θ ↦ pentagon.hull ℝ ∩ openSector 0 θ φ
    sectorPartiallyIntersectsPolygon pentagon 0 θ₁ φ ∧
      sectorPartiallyIntersectsPolygon pentagon 0 θ₂ φ ∧
      lmrRelated S (K θ₁) (K θ₂) ∧
      lmrMiddle S (K θ₁) ≠ lmrMiddle S (K θ₂) ∧
      volume.real (lmrMiddle S (K θ₁)) ≠ volume.real (lmrMiddle S (K θ₂)) := by
  intro S φ θ₁ θ₂ K
  have hK : ∀ (s : ℝ), 0 < s → ∀ {x : EuclideanSpace ℝ (Fin 2)},
      x ∈ K (Real.arctan s) ↔ x ∈ pentagon.hull ℝ ∧ s * x 0 < x 1 := fun s hs _ ↦
    ⟨fun ⟨hxH, hxO⟩ ↦ ⟨hxH, (mem_openSector_arctan_pi_div_two_iff hs hxH).mp hxO⟩,
      fun ⟨hxH, h⟩ ↦ ⟨hxH, (mem_openSector_arctan_pi_div_two_iff hs hxH).mpr h⟩⟩
  have hcl : ∀ q x, x ∈ pentCl q → x ∈ pentagon.hull ℝ ∧ pentSlope q.1 * x 0 ≤ x 1 ∧
      x 1 ≤ pentSlope (q.1 + 1) * x 0 := fun _ _ h ↦ pentagon_section_slope_iff.1.mp h
  have hx25 : !₂[25 / 3, 15 / 2] ∈ pentCl (pentIdx 1) ∧ !₂[25 / 3, 15 / 2] ∈ K θ₁ :=
    ⟨pentagon_section_slope_iff.1.mpr
        ⟨pent_p25_mem, by norm_num [pentSlope, pentIdx], by norm_num [pentSlope, pentIdx]⟩,
      (hK (3 / 4) (by norm_num)).mpr ⟨pent_p25_mem, by norm_num⟩⟩
  have hxp4_1 : pentagon 4 ∈ pentCl (pentIdx 3) ∧ pentagon 4 ∈ K θ₁ :=
    ⟨pentagon_section_slope_iff.1.mpr
        ⟨pentagon.apply_mem_hull ℝ 4, by norm_num [pentSlope, pentIdx],
          by norm_num [pentSlope, pentIdx]⟩,
      (hK (3 / 4) (by norm_num)).mpr ⟨pentagon.apply_mem_hull ℝ 4, by norm_num⟩⟩
  have hxp4_2 : pentagon 4 ∈ pentCl (pentIdx 3) ∧ pentagon 4 ∈ K θ₂ :=
    ⟨hxp4_1.1, (hK (9 / 2) (by norm_num)).mpr ⟨pentagon.apply_mem_hull ℝ 4, by norm_num⟩⟩
  obtain ⟨h1, hmin1, hmax1⟩ := pent_hit_minmax hcl (fun _ ↦ (hK (3 / 4) (by norm_num)).mp)
    (a := 1) (b := 3) hx25 hxp4_1 (by norm_num [pentSlope]) (Or.inl rfl)
  obtain ⟨h2, hmin2, hmax2⟩ := pent_hit_minmax hcl (fun _ ↦ (hK (9 / 2) (by norm_num)).mp)
    (a := 3) (b := 3) hxp4_2 hxp4_2 (by norm_num [pentSlope]) (Or.inl rfl)
  have hrel : lmrRelated S (K θ₁) (K θ₂) :=
    lmrRelated_of_single (by simp [Fin.lt_def, pentIdx]) h1 h2 hmin1 hmax1 hmin2 hmax2
      (Or.inr fun x hxK _ ↦ (hK (3 / 4) (by norm_num)).mpr
        ⟨((hK (9 / 2) (by norm_num)).mp hxK).1,
         by nlinarith [((hK (9 / 2) (by norm_num)).mp hxK).2,
           (pentagon_hull_bounds ((hK (9 / 2) (by norm_num)).mp hxK).1).1]⟩)
  have hM2 : lmrMiddle S (K θ₂) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    obtain ⟨_, hxK, hm, _⟩ := mem_lmrMiddle_iff.mp hx
    obtain ⟨hxH, hxlt⟩ := (hK (9 / 2) (by norm_num)).mp hxK
    have hxS3 : x ∈ S (pentIdx 3) := (pentagon_section_slope_iff (i := pentIdx 3)).1.mpr ⟨hxH,
      by norm_num [pentSlope, pentIdx]; linarith [hxlt, (pentagon_hull_bounds hxH).1],
      by norm_num [pentSlope, pentIdx]; exact (pentagon_hull_bounds hxH).2.2.2.2⟩
    exact hm (by rw [hmax2]; exact hxS3)
  have hlt1 : (hitIndices S (K θ₁)).min' h1 < (hitIndices S (K θ₁)).max' h1 := by
    rw [hmin1, hmax1]; simp [Fin.lt_def, pentIdx]
  have hrm := remark_M_equal_on_open_cell pentagon 0 pentagon_isStrictlyPosConvex
    zero_notMem_pentagon_hull h1 hlt1
  have hpos1 : 0 < volume.real (lmrMiddle S (K θ₁)) := by
    rw [hrm.2]
    have hmem2 : pentIdx 2 ∈ Finset.Ioo ((hitIndices S (K θ₁)).min' h1)
        ((hitIndices S (K θ₁)).max' h1) := by
      rw [Finset.mem_Ioo, hmin1, hmax1]; simp [Fin.lt_def, pentIdx]
    exact (volume_real_closedVertexSection_pos pentagon 0 pentagon_isStrictlyPosConvex
      zero_notMem_pentagon_hull (pentIdx 2)).trans_le (Finset.single_le_sum
      (fun _ _ ↦ measureReal_nonneg) hmem2)
  have hne_vol : volume.real (lmrMiddle S (K θ₁)) ≠ volume.real (lmrMiddle S (K θ₂)) := by
    rw [hM2, measureReal_empty]; exact hpos1.ne'
  exact ⟨pent_partiallyIntersects_arctan (by norm_num)
      (pent_ray (x₀ := 80 / 9) (s := 3 / 4) (by norm_num)
        (pent_seg_mem 1 2 (t := 5 / 9) (by norm_num) (by norm_num)
          (by ext j; fin_cases j <;> simp <;> norm_num))),
    pent_partiallyIntersects_arctan (by norm_num)
      (pent_ray (x₀ := 4 / 3) (s := 9 / 2) (by norm_num)
        (pent_seg_mem 3 4 (t := 2 / 3) (by norm_num) (by norm_num)
          (by ext j; fin_cases j <;> simp <;> norm_num))),
    hrel, fun heq ↦ hne_vol (congrArg volume.real heq), hne_vol⟩

/-- **Disproof of `remark:M_equal` (`archive.tex:1422-1431`) on `openVertexSection`**: for the
fully intersecting pair `K₁, K₂` from `lmrRelated_not_transitive`, `lmrRelated S (K θ₁) (K θ₂)`
holds, yet `lmrMiddle S (K θ₂) = ∅` while `lmrMiddle S (K θ₁)` contains `pentOp (pentIdx 1)` (of
positive measure), so `lmrMiddle S (K θ₁) ≠ lmrMiddle S (K θ₂)` and their areas differ. -/
theorem remark_M_equal_false_under_lmrRelated_open :
    let S := openVertexSection pentagon 0 pentagon_isStrictlyPosConvex zero_notMem_pentagon_hull
    let φ : ℝ := Real.arctan (1 / 2)
    let θ₁ : ℝ := Real.arctan (2 / 5)
    let θ₂ : ℝ := π / 4
    let K : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun θ ↦ pentagon.hull ℝ ∩ openSector 0 θ φ
    sectorFullyIntersectsPolygon pentagon 0 θ₁ φ ∧
      sectorFullyIntersectsPolygon pentagon 0 θ₂ φ ∧
      lmrRelated S (K θ₁) (K θ₂) ∧
      lmrMiddle S (K θ₁) ≠ lmrMiddle S (K θ₂) ∧
      volume.real (lmrMiddle S (K θ₁)) ≠ volume.real (lmrMiddle S (K θ₂)) := by
  intro S φ θ₁ θ₂ K
  have hnt := lmrRelated_not_transitive
  have hθ2 : θ₂ = Real.arctan 1 := Real.arctan_one.symm
  have hs2 : θ₂ + φ = Real.arctan 3 := by
    rw [hθ2]; dsimp [φ]; rw [Real.arctan_add (by norm_num)]; norm_num
  have hK : ∀ {θ s₁ s₂ : ℝ}, θ = Real.arctan s₁ → 0 ≤ s₁ → s₁ < s₂ → θ + φ = Real.arctan s₂ →
      ∀ x, x ∈ K θ ↔ x ∈ pentagon.hull ℝ ∧ s₁ * x 0 < x 1 ∧ x 1 < s₂ * x 0 :=
    fun {θ s₁ s₂} hθ h1 h12 hφ x ↦ by dsimp [K]; rw [hθ, show φ = Real.arctan s₂ -
      Real.arctan s₁ by linarith, mem_inter_iff, mem_openSector_arctan_iff h1 h12]
  have hK2 := hK hθ2 (by norm_num) (by norm_num) hs2
  have hp48 := pent_seg23_mem (s := 2) (by norm_num) (by norm_num)
  have hx48_2 : !₂[8 / 2, 8] ∈ pentOp (pentIdx 2) ∧ !₂[8 / 2, 8] ∈ K θ₂ :=
    ⟨pentagon_section_slope_iff.2.mpr
        ⟨hp48, by norm_num [pentSlope, pentIdx], by norm_num [pentSlope, pentIdx]⟩,
      (hK2 _).mpr ⟨hp48, by norm_num, by norm_num⟩⟩
  have hM2 : lmrMiddle S (K θ₂) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    obtain ⟨_, hxK, hm, _⟩ := mem_lmrMiddle_iff.mp hx
    obtain ⟨hxH, hx1, hx2⟩ := (hK2 x).mp hxK
    have hop : ∀ q y, y ∈ S q → y ∈ pentagon.hull ℝ ∧ pentSlope q.1 * y 0 ≤ y 1 ∧
        y 1 ≤ pentSlope (q.1 + 1) * y 0 := fun _ _ h ↦
      let ⟨a, b, c⟩ := pentagon_section_slope_iff.2.mp h; ⟨a, b.le, c.le⟩
    obtain ⟨_, _, hmax2⟩ := pent_hit_minmax hop
      (fun y h ↦ ⟨((hK2 y).mp h).1, ((hK2 y).mp h).2.1⟩) (a := 2) (b := 2) hx48_2 hx48_2
      (by norm_num [pentSlope]) (Or.inr ⟨3, fun y h ↦ ((hK2 y).mp h).2.2, by norm_num [pentSlope]⟩)
    exact hm (hmax2 ▸ (pentagon_section_slope_iff (i := pentIdx 2)).2.mpr ⟨hxH,
      by norm_num [pentSlope, pentIdx]; linarith,
      by norm_num [pentSlope, pentIdx]; nlinarith [(pentagon_hull_bounds hxH).1]⟩)
  have hsub1 : pentOp (pentIdx 1) ⊆ lmrMiddle S (K θ₁) := fun x hxOp ↦ by
    obtain ⟨hxH, hx1, hx2⟩ := pentagon_section_slope_iff.2.mp hxOp
    have hx0 := (pentagon_hull_bounds hxH).1
    have hs1 : θ₁ + φ = Real.arctan (9 / 8) := by
      dsimp [θ₁, φ]; rw [Real.arctan_add (by norm_num)]; norm_num
    have hK1 := hK rfl (by norm_num) (by norm_num) hs1
    have hp10 : !₂[10, 9 / 2] ∈ pentagon.hull ℝ := pent_seg_mem 0 1 (t := 9 / 10)
      (by norm_num) (by norm_num) (by ext j; fin_cases j <;> simp <;> norm_num)
    have hp128 := pent_seg23_mem (s := 17 / 16) (by norm_num) (by norm_num)
    have hop : ∀ q y, y ∈ S q → y ∈ pentagon.hull ℝ ∧ pentSlope q.1 * y 0 ≤ y 1 ∧
        y 1 ≤ pentSlope (q.1 + 1) * y 0 := fun _ _ h ↦
      let ⟨a, b, c⟩ := pentagon_section_slope_iff.2.mp h; ⟨a, b.le, c.le⟩
    have hx10 : !₂[10, 9 / 2] ∈ pentOp (pentIdx 0) ∧ !₂[10, 9 / 2] ∈ K θ₁ :=
      ⟨pentagon_section_slope_iff.2.mpr
          ⟨hp10, by norm_num [pentSlope, pentIdx], by norm_num [pentSlope, pentIdx]⟩,
        (hK1 _).mpr ⟨hp10, by norm_num, by norm_num⟩⟩
    have hx128 : !₂[8 / (17 / 16), 8] ∈ pentOp (pentIdx 2) ∧ !₂[8 / (17 / 16), 8] ∈ K θ₁ :=
      ⟨pentagon_section_slope_iff.2.mpr
          ⟨hp128, by norm_num [pentSlope, pentIdx], by norm_num [pentSlope, pentIdx]⟩,
        (hK1 _).mpr ⟨hp128, by norm_num, by norm_num⟩⟩
    obtain ⟨h1, hmin1, hmax1⟩ := pent_hit_minmax hop
      (fun y h ↦ ⟨((hK1 y).mp h).1, ((hK1 y).mp h).2.1⟩) (a := 0) (b := 2) hx10 hx128
      (by norm_num [pentSlope])
      (Or.inr ⟨9 / 8, fun y h ↦ ((hK1 y).mp h).2.2, by norm_num [pentSlope]⟩)
    norm_num [pentSlope, pentIdx] at hx1 hx2
    refine mem_lmrMiddle_iff.mpr ⟨h1, (hK1 x).mpr ⟨hxH, by nlinarith, by nlinarith⟩,
      fun hxi ↦ by
        rw [hmax1] at hxi
        have := (pentagon_section_slope_iff.2.mp hxi).2.1
        norm_num [pentSlope, pentIdx] at this; linarith,
      Or.inr fun hxj ↦ by
        rw [hmin1] at hxj
        have := (pentagon_section_slope_iff.2.mp hxj).2.2
        norm_num [pentSlope, pentIdx] at this; linarith⟩
  have hpos1 : 0 < volume.real (lmrMiddle S (K θ₁)) := by
    have hvol_pos : 0 < volume (pentOp (pentIdx 1)) :=
      volume_openVertexSection_pos pentagon 0 pentagon_isStrictlyPosConvex
        zero_notMem_pentagon_hull (pentIdx 1)
    have hfin : volume (lmrMiddle S (K θ₁)) ≠ ⊤ :=
      ((measure_mono fun _ hx ↦ (mem_lmrMiddle_iff (S := S) (K := K θ₁)).mp hx |>.2.1.1).trans_lt
        pentagon.isCompact_hull.measure_lt_top).ne
    have hfin_op : volume (pentOp (pentIdx 1)) ≠ ⊤ :=
      ((measure_mono fun _ hx ↦ (mem_openVertexSection_iff (i := pentIdx 1)).mp hx |>.2).trans_lt
        pentagon.isCompact_hull.measure_lt_top).ne
    have hm_le := measureReal_mono hsub1 hfin
    have hop_pos : 0 < volume.real (pentOp (pentIdx 1)) := by
      rw [measureReal_def]; exact ENNReal.toReal_pos hvol_pos.ne' hfin_op
    linarith
  have hne_vol : volume.real (lmrMiddle S (K θ₁)) ≠ volume.real (lmrMiddle S (K θ₂)) := by
    rw [hM2, measureReal_empty]; exact hpos1.ne'
  exact ⟨hnt.2.2.1, hnt.2.2.2.1, hnt.2.2.2.2.2.1, fun heq ↦ hne_vol (congrArg volume.real heq),
    hne_vol⟩

/-- **Disproof of `lemma:LMR_Families_eq` on `closedVertexSection`**: on `pentagon`
(`C = 0`, `φ = π / 2`) with `θ₁ = arctan 2`, `θ₂ = arctan (9 / 2)`, `θ₃ = arctan (3 / 4)`,
all three satisfy `sectorPartiallyIntersectsPolygon`, `lmrRelated` holds for `(K₁, K₂)` and
`(K₂, K₃)`, yet `¬ lmrRelatedLe S (K θ₁) (K θ₃)` and `¬ lmrRelated S (K θ₁) (K θ₃)`. -/
theorem lmrRelated_closed_not_transitive :
    let S := closedVertexSection pentagon 0 pentagon_isStrictlyPosConvex zero_notMem_pentagon_hull
    let φ : ℝ := π / 2
    let θ₁ : ℝ := Real.arctan 2
    let θ₂ : ℝ := Real.arctan (9 / 2)
    let θ₃ : ℝ := Real.arctan (3 / 4)
    let K : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun θ ↦ pentagon.hull ℝ ∩ openSector 0 θ φ
    sectorPartiallyIntersectsPolygon pentagon 0 θ₁ φ ∧
      sectorPartiallyIntersectsPolygon pentagon 0 θ₂ φ ∧
      sectorPartiallyIntersectsPolygon pentagon 0 θ₃ φ ∧
      lmrRelated S (K θ₁) (K θ₂) ∧ lmrRelated S (K θ₂) (K θ₃) ∧
      ¬ lmrRelatedLe S (K θ₁) (K θ₃) ∧ ¬ lmrRelated S (K θ₁) (K θ₃) := by
  intro S φ θ₁ θ₂ θ₃ K
  have hK : ∀ (s : ℝ), 0 < s → ∀ {x : EuclideanSpace ℝ (Fin 2)},
      x ∈ K (Real.arctan s) ↔ x ∈ pentagon.hull ℝ ∧ s * x 0 < x 1 := fun s hs _ ↦
    ⟨fun ⟨hxH, hxO⟩ ↦ ⟨hxH, (mem_openSector_arctan_pi_div_two_iff hs hxH).mp hxO⟩,
      fun ⟨hxH, h⟩ ↦ ⟨hxH, (mem_openSector_arctan_pi_div_two_iff hs hxH).mpr h⟩⟩
  have hp83 := pent_seg23_mem (s := 3) (by norm_num) (by norm_num)
  have hcl : ∀ q x, x ∈ pentCl q → x ∈ pentagon.hull ℝ ∧ pentSlope q.1 * x 0 ≤ x 1 ∧
      x 1 ≤ pentSlope (q.1 + 1) * x 0 := fun _ _ h ↦ pentagon_section_slope_iff.1.mp h
  have hx83 : !₂[8 / 3, 8] ∈ pentCl (pentIdx 2) ∧ !₂[8 / 3, 8] ∈ K θ₁ :=
    ⟨pentagon_section_slope_iff.1.mpr
        ⟨hp83, by norm_num [pentSlope, pentIdx], by norm_num [pentSlope, pentIdx]⟩,
      (hK 2 (by norm_num)).mpr ⟨hp83, by norm_num⟩⟩
  have hxp3 : pentagon 3 ∈ pentCl (pentIdx 3) ∧ pentagon 3 ∈ K θ₁ :=
    ⟨pentagon_section_slope_iff.1.mpr
        ⟨pentagon.apply_mem_hull ℝ 3, by norm_num [pentSlope, pentIdx],
          by norm_num [pentSlope, pentIdx]⟩,
      (hK 2 (by norm_num)).mpr ⟨pentagon.apply_mem_hull ℝ 3, by norm_num⟩⟩
  have hxp4_2 : pentagon 4 ∈ pentCl (pentIdx 3) ∧ pentagon 4 ∈ K θ₂ :=
    ⟨pentagon_section_slope_iff.1.mpr
        ⟨pentagon.apply_mem_hull ℝ 4, by norm_num [pentSlope, pentIdx],
          by norm_num [pentSlope, pentIdx]⟩,
      (hK (9 / 2) (by norm_num)).mpr ⟨pentagon.apply_mem_hull ℝ 4, by norm_num⟩⟩
  have hx25 : !₂[25 / 3, 15 / 2] ∈ pentCl (pentIdx 1) ∧ !₂[25 / 3, 15 / 2] ∈ K θ₃ :=
    ⟨pentagon_section_slope_iff.1.mpr
        ⟨pent_p25_mem, by norm_num [pentSlope, pentIdx], by norm_num [pentSlope, pentIdx]⟩,
      (hK (3 / 4) (by norm_num)).mpr ⟨pent_p25_mem, by norm_num⟩⟩
  have hxp4_3 : pentagon 4 ∈ pentCl (pentIdx 3) ∧ pentagon 4 ∈ K θ₃ :=
    ⟨hxp4_2.1, (hK (3 / 4) (by norm_num)).mpr ⟨pentagon.apply_mem_hull ℝ 4, by norm_num⟩⟩
  obtain ⟨h1, hmin1, hmax1⟩ := pent_hit_minmax hcl (fun _ ↦ (hK 2 (by norm_num)).mp)
    (a := 2) (b := 3) hx83 hxp3 (by norm_num [pentSlope]) (Or.inl rfl)
  obtain ⟨h2, hmin2, hmax2⟩ := pent_hit_minmax hcl (fun _ ↦ (hK (9 / 2) (by norm_num)).mp)
    (a := 3) (b := 3) hxp4_2 hxp4_2 (by norm_num [pentSlope]) (Or.inl rfl)
  obtain ⟨h3, hmin3, hmax3⟩ := pent_hit_minmax hcl (fun _ ↦ (hK (3 / 4) (by norm_num)).mp)
    (a := 1) (b := 3) hx25 hxp4_3 (by norm_num [pentSlope]) (Or.inl rfl)
  have hsub2 : ∀ {s : ℝ}, 0 < s → s ≤ 4 → ∀ x ∈ K θ₂, x ∈ S (pentIdx 3) →
      x ∈ K (Real.arctan s) := fun {s} hs _ x hxK _ ↦ (hK s hs).mpr
    ⟨((hK (9 / 2) (by norm_num)).mp hxK).1, by nlinarith [((hK (9 / 2) (by norm_num)).mp hxK).2,
      (pentagon_hull_bounds ((hK (9 / 2) (by norm_num)).mp hxK).1).1]⟩
  have hnot13 : ¬ lmrRelatedLe S (K θ₁) (K θ₃) := pent_not_lmrRelatedLe_of_min
    (pentIdx_ne (by decide)) (pentIdx_ne (by decide)) hmin1 hmax1 hmin3 hmax3 hx83 hx25
    (fun _ hs ↦ by
      have := (pentagon_section_slope_iff.1.mp hs).2.2; norm_num [pentSlope, pentIdx] at this)
    (fun hk _ ↦ by have := ((hK 2 (by norm_num)).mp hk).2; norm_num at this)
  refine ⟨pent_partiallyIntersects_arctan (by norm_num)
      (pent_seg23_ray (by norm_num) (by norm_num)),
    pent_partiallyIntersects_arctan (by norm_num) (pent_ray (x₀ := 4 / 3) (s := 9 / 2) (by norm_num)
      (pent_seg_mem 3 4 (t := 2 / 3) (by norm_num) (by norm_num)
        (by ext j; fin_cases j <;> simp <;> norm_num))),
    pent_partiallyIntersects_arctan (by norm_num)
      (pent_ray (x₀ := 80 / 9) (s := 3 / 4) (by norm_num)
        (pent_seg_mem 1 2 (t := 5 / 9) (by norm_num) (by norm_num)
          (by ext j; fin_cases j <;> simp <;> norm_num))),
    lmrRelated_of_single (by simp [Fin.lt_def, pentIdx]) h1 h2 hmin1 hmax1 hmin2 hmax2
      (Or.inr (hsub2 (by norm_num) (by norm_num))),
    (lmrRelated_of_single (by simp [Fin.lt_def, pentIdx]) h3 h2 hmin3 hmax3 hmin2 hmax2
      (Or.inr (hsub2 (by norm_num) (by norm_num)))).symm,
    hnot13, (hnot13 ·.to_le)⟩

/-- **Disproof of Corollaries 2 and 3 (`archive.tex:1443-1449`, `Q ≤ 2n`)**: on `pentagon`
(`C = 0`, `φ = arctan (1 / 2)`), `T = Ioo (π / 4) (arctan 4 - φ)` is an infinite family of fully
intersecting directions in `S 2`, yet any `θ ≠ θ' ∈ T` are unrelated under `lmrRelatedLe` and
`lmrRelated` (for both `closedVertexSection` and `openVertexSection`). -/
theorem lmrRelated_infinite_unrelated_in_section :
    let φ : ℝ := Real.arctan (1 / 2)
    let T : Set ℝ := Ioo (π / 4) (Real.arctan 4 - φ)
    let K : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun θ ↦ pentagon.hull ℝ ∩ openSector 0 θ φ
    let S_cl := closedVertexSection pentagon 0
      pentagon_isStrictlyPosConvex zero_notMem_pentagon_hull
    let S_op := openVertexSection pentagon 0 pentagon_isStrictlyPosConvex zero_notMem_pentagon_hull
    0 < φ ∧ φ < π ∧ T.Infinite ∧ (∀ θ ∈ T, sectorFullyIntersectsPolygon pentagon 0 θ φ) ∧
      (∀ θ ∈ T, ∀ θ' ∈ T, θ ≠ θ' →
        ¬ lmrRelatedLe S_cl (K θ) (K θ') ∧ ¬ lmrRelated S_cl (K θ) (K θ') ∧
        ¬ lmrRelatedLe S_op (K θ) (K θ') ∧ ¬ lmrRelated S_op (K θ) (K θ')) := by
  intro φ T K S_cl S_op
  have hφ0 : 0 < φ := Real.arctan_pos.mpr (by norm_num)
  have hφπ : φ < π := (Real.arctan_lt_pi_div_two _).trans (by linarith [Real.pi_pos])
  have h4pi := Real.arctan_lt_pi_div_two 4
  have hlt_T : π / 4 < Real.arctan 4 - φ := by
    have hadd : π / 4 + φ = Real.arctan 3 := by
      rw [← Real.arctan_one]; dsimp [φ]; rw [Real.arctan_add (by norm_num)]; norm_num
    linarith [Real.arctan_strictMono (by norm_num : (3 : ℝ) < 4)]
  have h_angles : ∀ θ ∈ T, θ ∈ Ioo (-(π / 2)) (π / 2) ∧ θ + φ ∈ Ioo (-(π / 2)) (π / 2) ∧
      θ = Real.arctan (Real.tan θ) ∧ θ + φ = Real.arctan (Real.tan (θ + φ)) ∧
      1 < Real.tan θ ∧ Real.tan θ < Real.tan (θ + φ) ∧ Real.tan (θ + φ) < 4 := fun θ hθ ↦ by
    have h1 : θ ∈ Ioo (-(π / 2)) (π / 2) :=
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, h4pi]⟩
    have h2 : θ + φ ∈ Ioo (-(π / 2)) (π / 2) :=
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, h4pi]⟩
    exact ⟨h1, h2, (Real.arctan_tan h1.1 h1.2).symm, (Real.arctan_tan h2.1 h2.2).symm,
      Real.tan_pi_div_four ▸ Real.strictMonoOn_tan
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h1 hθ.1,
      Real.strictMonoOn_tan h1 h2 (by linarith), Real.tan_arctan 4 ▸ Real.strictMonoOn_tan h2
        ⟨Real.neg_pi_div_two_lt_arctan 4, h4pi⟩ (by linarith [hθ.2])⟩
  have hK_slope : ∀ {θ : ℝ}, θ ∈ T → ∀ x, x ∈ K θ ↔
      x ∈ pentagon.hull ℝ ∧ Real.tan θ * x 0 < x 1 ∧ x 1 < Real.tan (θ + φ) * x 0 :=
    fun {θ} hθ x ↦ by
      obtain ⟨_, _, ha1, ha2, ht1, ht12, _⟩ := h_angles θ hθ
      have hsec : openSector 0 θ φ = openSector 0 (Real.arctan (Real.tan θ))
          (Real.arctan (Real.tan (θ + φ)) - Real.arctan (Real.tan θ)) := by
        conv_lhs => rw [ha1, show φ = Real.arctan (Real.tan (θ + φ)) -
          Real.arctan (Real.tan θ) by linarith]
      rw [show K θ = pentagon.hull ℝ ∩ openSector 0 θ φ from rfl, hsec, mem_inter_iff,
        mem_openSector_arctan_iff (by linarith) ht12]
  have hleft_eq : ∀ {θ : ℝ}, θ ∈ T → lmrLeft S_cl (K θ) = K θ ∧ lmrLeft S_op (K θ) = K θ :=
    fun {θ} hθ ↦ by
      obtain ⟨_, _, _, _, ht1, ht12, ht2⟩ := h_angles θ hθ
      let sm := (Real.tan θ + Real.tan (θ + φ)) / 2
      have hsm : 0 < sm := by dsimp [sm]; linarith
      have hxm := pent_seg23_mem (s := sm) (by dsimp [sm]; linarith) (by dsimp [sm]; linarith)
      have hltS := pent_seg23_lt hsm (by dsimp [sm]; linarith : 1 < sm)
        (by dsimp [sm]; linarith : sm < 4)
      have hltK := pent_seg23_lt hsm (by dsimp [sm]; linarith : Real.tan θ < sm)
        (by dsimp [sm]; linarith : sm < Real.tan (θ + φ))
      refine pent_lmrLeft_eq_of_K14 (pentagon_section_slope_iff.2.mpr ⟨hxm,
          by dsimp [pentSlope, pentIdx]; exact hltS.1, by dsimp [pentSlope, pentIdx]; exact hltS.2⟩)
        ((hK_slope hθ _).mpr ⟨hxm, hltK⟩) fun x hx ↦ by
          have hx' := (hK_slope hθ x).mp hx; have hx0 := (pentagon_hull_bounds hx'.1).1
          exact ⟨hx'.1, by nlinarith, by nlinarith⟩
  refine ⟨hφ0, hφπ, Set.Ioo_infinite hlt_T, fun θ hθ ↦ ?_, fun θ hθ θ' hθ' hne ↦ ?_⟩
  · obtain ⟨_, _, ha1, ha2, ht1, _, ht2⟩ := h_angles θ hθ
    rw [show θ = Real.arctan (Real.tan θ) from ha1]
    exact pent_fullyIntersects_arctan (ha1 ▸ ha2) (pent_seg23_ray ht1.le (by linarith))
      (pent_seg23_ray (by linarith) ht2.le)
  · suffices hmain : ∀ a ∈ T, ∀ b ∈ T, a < b →
        ¬ lmrRelatedLe S_cl (K a) (K b) ∧ ¬ lmrRelatedLe S_op (K a) (K b) by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨h1, h2⟩ := hmain θ hθ θ' hθ' hlt; exact ⟨h1, (h1 ·.to_le), h2, (h2 ·.to_le)⟩
      · obtain ⟨h1, h2⟩ := hmain θ' hθ' θ hθ hgt
        exact ⟨(h1 ·.symm), (h1 ·.to_le.symm), (h2 ·.symm), (h2 ·.to_le.symm)⟩
    intro a ha b hb hab
    obtain ⟨haI1, haI2, _, _, ha1, ha12, ha2⟩ := h_angles a ha
    obtain ⟨hbI1, hbI2, _, _, hb1, hb12, hb2⟩ := h_angles b hb
    have hab1 := Real.strictMonoOn_tan haI1 hbI1 hab
    have hab2 := Real.strictMonoOn_tan haI2 hbI2 (by linarith)
    let p₁ := (Real.tan a + min (Real.tan b) (Real.tan (a + φ))) / 2
    let p₂ := (max (Real.tan (a + φ)) (Real.tan b) + Real.tan (b + φ)) / 2
    have hpt : ∀ {θ p}, θ ∈ T → 1 < p → p < 4 →
        (Real.tan θ < p ∧ p < Real.tan (θ + φ) ↔ !₂[8 / p, 8] ∈ K θ) := fun {θ p} hθ hp1 hp4 ↦ by
      have hp : 0 < p := by linarith
      refine ⟨fun ⟨hlo, hhi⟩ ↦ (hK_slope hθ _).mpr ⟨pent_seg23_mem hp1.le hp4.le,
        pent_seg23_lt hp hlo hhi⟩, fun h ↦ ?_⟩
      obtain ⟨_, a0, b0⟩ := (hK_slope hθ _).mp h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_div_assoc', div_lt_iff₀ hp,
        lt_div_iff₀ hp] at a0 b0; exact ⟨by nlinarith, by nlinarith⟩
    have hmin_lt := lt_min hab1 ha12; have hmin_l := min_le_left (Real.tan b) (Real.tan (a + φ))
    have hmin_r := min_le_right (Real.tan b) (Real.tan (a + φ))
    have hmax_lt := max_lt hab2 hb12; have hmax_l := le_max_left (Real.tan (a + φ)) (Real.tan b)
    have hmax_r := le_max_right (Real.tan (a + φ)) (Real.tan b)
    have hp1 : 1 < p₁ ∧ p₁ < 4 ∧ Real.tan a < p₁ ∧ p₁ < Real.tan (a + φ) ∧ p₁ < Real.tan b := by
      dsimp [p₁]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    have hp2 : 1 < p₂ ∧ p₂ < 4 ∧ Real.tan b < p₂ ∧ p₂ < Real.tan (b + φ) ∧
        Real.tan (a + φ) < p₂ := by dsimp [p₂]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    have hx1_in := (hpt ha hp1.1 hp1.2.1).mp ⟨hp1.2.2.1, hp1.2.2.2.1⟩
    have hx1_out : !₂[8 / p₁, 8] ∉ K b := fun h ↦ by
      linarith [((hpt hb hp1.1 hp1.2.1).mpr h).1, hp1.2.2.2.2]
    have hx2_in := (hpt hb hp2.1 hp2.2.1).mp ⟨hp2.2.2.1, hp2.2.2.2.1⟩
    have hx2_out : !₂[8 / p₂, 8] ∉ K a := fun h ↦ by
      linarith [((hpt ha hp2.1 hp2.2.1).mpr h).2, hp2.2.2.2.2]
    have hcontra : ∀ {m : ℕ} (S : Fin m → Set (EuclideanSpace ℝ (Fin 2))),
        lmrLeft S (K a) = K a → lmrLeft S (K b) = K b → ¬ lmrRelatedLe S (K a) (K b) :=
      fun _ hLa hLb ⟨_, _, _, hL, _⟩ ↦ by
        rw [hLa, hLb] at hL; rcases hL with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨he, _⟩
        exacts [hx1_out (hs hx1_in), hx2_out (hs hx2_in), by rw [he] at hx1_in; exact hx1_in]
    exact ⟨hcontra S_cl (hleft_eq ha).1 (hleft_eq hb).1,
      hcontra S_op (hleft_eq ha).2 (hleft_eq hb).2⟩

end PentagonDisproofs

end Papers.arxiv_2309_15573
