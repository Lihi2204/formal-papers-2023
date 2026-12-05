module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil A. Ilyukhin,
   "The Fermat-Torricelli problem in normed spaces", arXiv:2304.00550 (v1),
   https://arxiv.org/abs/2304.00550. Original paper copyright (c) 2023 Daniil A. Ilyukhin,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2304_00550.PlaneCriteria
public import Papers.arxiv_2304_00550.SpaceCriteria

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Joint-Hypothesis Non-Vacuity Witnesses

Unconditional, non-degenerate joint-hypothesis witnesses inhabiting the consistent unit-sphere
face hypotheses of the planar and three-dimensional Fermat--Torricelli criteria
(`arXiv:2304.00550v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_00550.witness_consistent_segmentFaces_plane_four`:
  four consistent maximal segment faces of the unit square in `ℓ_∞²`.
* `Papers.arxiv_2304_00550.witness_consistent_collinear_pointFaces_plane_four`:
  four consistent faces of the unit square in `ℓ_∞²` with two segment faces and two antipodal
  collinear point faces.
* `Papers.arxiv_2304_00550.witness_consistent_one_pointFace_plane_three`:
  three consistent faces in a two-dimensional polyhedral normed plane consisting of one point face
  and two segment faces.
* `Papers.arxiv_2304_00550.witness_threeDim_criterion_cube_three`:
  three consistent faces of the unit cube in `ℓ_∞³` satisfying all three hypotheses of the
  three-dimensional odd-count non-uniqueness criterion.

## Source correspondence

Source paper: `main.tex` (`arXiv:2304.00550v1`).

* `\label{thm:1cond}` & Remark 3.4:
  `Papers.arxiv_2304_00550.witness_consistent_segmentFaces_plane_four`.
* `\label{thm:3cond}`:
  `Papers.arxiv_2304_00550.witness_consistent_collinear_pointFaces_plane_four`.
* `\label{thm:2cond}` & `\label{thm:lemma1}`:
  `Papers.arxiv_2304_00550.witness_consistent_one_pointFace_plane_three`.
* `\label{thm:criterianx3}` & `\label{thm:lemma1}`:
  `Papers.arxiv_2304_00550.witness_threeDim_criterion_cube_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_00550

open NormedSpace

/-! ### 1. Shared Finite-Dimensional `ℓ_∞` Face Helpers -/

section Helpers

private abbrev InfSpace (d : ℕ) : Type := PiLp ⊤ (fun _ : Fin d ↦ ℝ)

private noncomputable def coordCLM {d : ℕ} (i : Fin d) : StrongDual ℝ (InfSpace d) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.ofLp i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by change ‖x.ofLp i‖ ≤ 1 * ‖x‖; simpa only [one_mul] using PiLp.norm_apply_le x i)

private lemma coordCLM_apply {d : ℕ} (i : Fin d) (x : InfSpace d) :
    coordCLM i x = x.ofLp i := rfl

private lemma abs_coordCLM_le {d : ℕ} (i : Fin d) (x : InfSpace d) :
    |coordCLM i x| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs, coordCLM_apply] using PiLp.norm_apply_le x i

private lemma finrank_infSpace (d : ℕ) : Module.finrank ℝ (InfSpace d) = d := by
  simpa using (WithLp.linearEquiv ⊤ ℝ (Fin d → ℝ)).finrank_eq

private lemma norm_eq_one_and_face_of_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : StrongDual ℝ X} {u : X} (hle : ∀ x, ‖φ x‖ ≤ ‖x‖) (hu_norm : ‖u‖ = 1) (hu_val : φ u = 1) :
    ‖φ‖ = 1 ∧ IsUnitSphereFace X (Metric.sphere (0 : X) 1 ∩ {x | φ x = 1}) := by
  have hnorm : ‖φ‖ = 1 := le_antisymm
    (φ.opNorm_le_bound zero_le_one fun x ↦ by simpa only [one_mul] using hle x)
    (by
      have h := φ.le_opNorm u
      rw [hu_val, hu_norm, mul_one, Real.norm_eq_abs, abs_one] at h; exact h)
  exact ⟨hnorm, isUnitSphereFace_iff.mpr
    ⟨⟨u, mem_sphere_zero_iff_norm.mpr hu_norm, hu_val⟩, φ, hnorm, rfl⟩⟩

private lemma isSegmentFace_and_maximal_of_two_mem {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] (hdim : Module.finrank ℝ X = 2)
    {F : Set X} (hF : IsUnitSphereFace X F) {a b : X} (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b) :
    IsSegmentFace F ∧ IsMaximalUnitSphereFace F := by
  have hnot_pt : ¬ IsPointFace F := fun hpt ↦ by
    obtain ⟨-, u, -, hFu⟩ := isPointFace_iff_exists_singleton.mp hpt
    rw [hFu, Set.mem_singleton_iff] at ha hb; exact hab (ha.trans hb.symm)
  have hle : Module.finrank ℝ (Submodule.span ℝ F) ≤ 2 := (Submodule.finrank_le _).trans_eq hdim
  have hge : 1 ≤ Module.finrank ℝ (Submodule.span ℝ F) := hF.one_le_finrank_span
  have hne1 : Module.finrank ℝ (Submodule.span ℝ F) ≠ 1 :=
    fun h1 ↦ hnot_pt (isPointFace_iff.mpr ⟨hF, h1⟩)
  have hfin2 : Module.finrank ℝ (Submodule.span ℝ F) = 2 := by omega
  exact ⟨isSegmentFace_iff.mpr ⟨hF, hfin2⟩,
    isMaximalUnitSphereFace_iff_finrank_eq.mpr ⟨hF, hfin2.trans hdim.symm⟩⟩

private lemma norm_toLp_eq_one_of_le_one {d : ℕ} {f : Fin d → ℝ}
    (hle : ∀ i, |f i| ≤ 1) {i₀ : Fin d} (hi₀ : |f i₀| = 1) :
    ‖(WithLp.toLp ⊤ f : InfSpace d)‖ = 1 := by
  let _ : Nonempty (Fin d) := ⟨i₀⟩
  refine le_antisymm ?_ ?_
  · rw [PiLp.norm_eq_ciSup]
    exact ciSup_le fun i ↦ by simpa [Real.norm_eq_abs] using hle i
  · simpa [Real.norm_eq_abs, hi₀] using PiLp.norm_apply_le (WithLp.toLp ⊤ f : InfSpace d) i₀

private lemma norm_half_sum_le {a b c : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ c) :
    |(1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b| ≤ c := by
  calc |(1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b|
      ≤ |(1 / 2 : ℝ) * a| + |(1 / 2 : ℝ) * b| := abs_add_le _ _
    _ = (1 / 2 : ℝ) * |a| + (1 / 2 : ℝ) * |b| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ (1 / 2 : ℝ) * c + (1 / 2 : ℝ) * c := by linarith
    _ = c := by ring

private lemma norm_toLp3_eq_one {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (heq : |a| = 1 ∨ |b| = 1) : ‖(WithLp.toLp ⊤ ![a, b, c] : InfSpace 3)‖ = 1 := by
  rcases heq with h | h
  · exact norm_toLp_eq_one_of_le_one (i₀ := 0) (fun i ↦ by fin_cases i <;> simpa) h
  · exact norm_toLp_eq_one_of_le_one (i₀ := 1) (fun i ↦ by fin_cases i <;> simpa) h

private lemma axis_face_inf2 (i : Fin 2) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let φ : StrongDual ℝ (InfSpace 2) := s • coordCLM i
    let F : Set (InfSpace 2) := Metric.sphere (0 : InfSpace 2) 1 ∩ {x | φ x = 1}
    ‖φ‖ = 1 ∧ IsUnitSphereFace (InfSpace 2) F ∧ IsSegmentFace F ∧ IsMaximalUnitSphereFace F := by
  intro φ F
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  let u : InfSpace 2 := WithLp.toLp ⊤ (fun j ↦ if j = i then s else 0)
  let v : InfSpace 2 := WithLp.toLp ⊤ (fun j ↦ if j = i then s else 1)
  have hu_norm : ‖u‖ = 1 :=
    norm_toLp_eq_one_of_le_one (i₀ := i) (fun j ↦ by split_ifs <;> simp [hs_abs]) (by simp [hs_abs])
  have hv_norm : ‖v‖ = 1 :=
    norm_toLp_eq_one_of_le_one (i₀ := i) (fun j ↦ by split_ifs <;> simp [hs_abs]) (by simp [hs_abs])
  have hu_val : φ u = 1 := by simp [φ, u, coordCLM_apply, hss]
  have hv_val : φ v = 1 := by simp [φ, v, coordCLM_apply, hss]
  have hle : ∀ x : InfSpace 2, ‖φ x‖ ≤ ‖x‖ := fun x ↦ by
    simpa [φ, Real.norm_eq_abs, abs_mul, hs_abs, coordCLM_apply] using PiLp.norm_apply_le x i
  have hnf := norm_eq_one_and_face_of_bound hle hu_norm hu_val
  have huv : u ≠ v := fun h ↦ by
    have hneq : (1 - i : Fin 2) ≠ i := by fin_cases i <;> decide
    have hval := congrArg (fun z : InfSpace 2 ↦ z.ofLp (1 - i)) h
    simp [u, v, hneq] at hval
  have hsm := isSegmentFace_and_maximal_of_two_mem (finrank_infSpace 2) hnf.2
    ⟨mem_sphere_zero_iff_norm.mpr hu_norm, hu_val⟩
    ⟨mem_sphere_zero_iff_norm.mpr hv_norm, hv_val⟩ huv
  exact ⟨hnf.1, hnf.2, hsm.1, hsm.2⟩

end Helpers

/-! ### 2. Planar Four-Segment-Face Witness -/

/-- The four edges of the unit square in `ℓ_∞²` form a consistent family of four maximal segment
faces. -/
theorem witness_consistent_segmentFaces_plane_four :
    ∃ F : Fin 4 → Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)),
      IsConsistentFaceFamily F ∧ (∀ i, IsSegmentFace (F i)) ∧
        ∀ i, IsMaximalUnitSphereFace (F i) := by
  let φ : Fin 4 → StrongDual ℝ (InfSpace 2) :=
    ![(1 : ℝ) • coordCLM 0, (-1 : ℝ) • coordCLM 0, (1 : ℝ) • coordCLM 1, (-1 : ℝ) • coordCLM 1]
  let F : Fin 4 → Set (InfSpace 2) := fun i ↦ Metric.sphere (0 : InfSpace 2) 1 ∩ {x | φ i x = 1}
  have h0 := axis_face_inf2 0 1 (Or.inl rfl)
  have h1 := axis_face_inf2 0 (-1) (Or.inr rfl)
  have h2 := axis_face_inf2 1 1 (Or.inl rfl)
  have h3 := axis_face_inf2 1 (-1) (Or.inr rfl)
  have hsum : ∑ i : Fin 4, φ i = 0 := by rw [Fin.sum_univ_four]; ext x; simp [φ]
  refine ⟨F, isConsistentFaceFamily_iff.mpr
    ⟨fun i ↦ by fin_cases i; exacts [h0.2.1, h1.2.1, h2.2.1, h3.2.1],
      φ, fun i ↦ by fin_cases i; exacts [⟨h0.1, rfl⟩, ⟨h1.1, rfl⟩, ⟨h2.1, rfl⟩, ⟨h3.1, rfl⟩],
      hsum⟩,
    fun i ↦ by fin_cases i; exacts [h0.2.2.1, h1.2.2.1, h2.2.2.1, h3.2.2.1],
    fun i ↦ by fin_cases i; exacts [h0.2.2.2, h1.2.2.2, h2.2.2.2, h3.2.2.2]⟩

/-! ### 3. Planar Two-Segment, Two-Collinear-Point Witness -/

/-- In `ℓ_∞²`, the right and left edges together with the antipodal vertices `(1, 1)` and
`(-1, -1)` form a consistent four-face family with two segment faces and two point faces spanning a
line. -/
theorem witness_consistent_collinear_pointFaces_plane_four :
    ∃ F : Fin 4 → Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)),
      IsConsistentFaceFamily F ∧
      (@Finset.filter _ (fun i ↦ IsSegmentFace (F i)) (Classical.decPred _) Finset.univ).card = 2 ∧
      Module.finrank ℝ (Submodule.span ℝ (⋃ (i) (_ : IsPointFace (F i)), F i)) = 1 := by
  let ψ : StrongDual ℝ (InfSpace 2) := (1 / 2 : ℝ) • coordCLM 0 + (1 / 2 : ℝ) • coordCLM 1
  let φ : Fin 4 → StrongDual ℝ (InfSpace 2) := ![(1 : ℝ) • coordCLM 0, (-1 : ℝ) • coordCLM 0, ψ, -ψ]
  let F : Fin 4 → Set (InfSpace 2) := fun i ↦ Metric.sphere (0 : InfSpace 2) 1 ∩ {x | φ i x = 1}
  let u₂ : InfSpace 2 := WithLp.toLp ⊤ ![1, 1]
  let u₃ : InfSpace 2 := WithLp.toLp ⊤ ![-1, -1]
  have hu₂_norm : ‖u₂‖ = 1 :=
    norm_toLp_eq_one_of_le_one (i₀ := 0) (fun j ↦ by fin_cases j <;> norm_num) (by norm_num)
  have hu₃_norm : ‖u₃‖ = 1 :=
    norm_toLp_eq_one_of_le_one (i₀ := 0) (fun j ↦ by fin_cases j <;> norm_num) (by norm_num)
  have h0 := axis_face_inf2 0 1 (Or.inl rfl)
  have h1 := axis_face_inf2 0 (-1) (Or.inr rfl)
  have hψ_le : ∀ x : InfSpace 2, ‖ψ x‖ ≤ ‖x‖ := fun x ↦
    norm_half_sum_le (abs_coordCLM_le 0 x) (abs_coordCLM_le 1 x)
  have h2 : ‖φ 2‖ = 1 ∧ IsUnitSphereFace (InfSpace 2) (F 2) :=
    norm_eq_one_and_face_of_bound (u := u₂) hψ_le hu₂_norm
      (by simp [φ, ψ, u₂, coordCLM_apply]; norm_num)
  have h3 : ‖φ 3‖ = 1 ∧ IsUnitSphereFace (InfSpace 2) (F 3) :=
    norm_eq_one_and_face_of_bound (u := u₃) (fun x ↦ by simpa [φ] using hψ_le x) hu₃_norm
      (by simp [φ, ψ, u₃, coordCLM_apply]; norm_num)
  have hsum : ∑ i : Fin 4, φ i = 0 := by rw [Fin.sum_univ_four]; ext x; simp [φ, ψ]
  have hcons : IsConsistentFaceFamily F := isConsistentFaceFamily_iff.mpr
    ⟨fun i ↦ by fin_cases i; exacts [h0.2.1, h1.2.1, h2.2, h3.2],
      φ, fun i ↦ by fin_cases i; exacts [⟨h0.1, rfl⟩, ⟨h1.1, rfl⟩, ⟨h2.1, rfl⟩, ⟨h3.1, rfl⟩], hsum⟩
  have hF2_eq : F 2 = {u₂} := by
    ext x; refine ⟨fun ⟨hx_s, hx_φ⟩ ↦ ?_, fun hx ↦ ?_⟩
    · have hxn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx_s
      have hle0 : |x.ofLp 0| ≤ 1 := by simpa [Real.norm_eq_abs, hxn] using PiLp.norm_apply_le x 0
      have hle1 : |x.ofLp 1| ≤ 1 := by simpa [Real.norm_eq_abs, hxn] using PiLp.norm_apply_le x 1
      have hval : (1 / 2 : ℝ) * x.ofLp 0 + (1 / 2 : ℝ) * x.ofLp 1 = 1 := hx_φ
      rw [Set.mem_singleton_iff]; apply WithLp.ofLp_injective ⊤; ext j
      fin_cases j <;> simp [u₂] <;> linarith [(abs_le.mp hle0).2, (abs_le.mp hle1).2]
    · rw [Set.mem_singleton_iff.mp hx]
      exact ⟨mem_sphere_zero_iff_norm.mpr hu₂_norm, by simp [φ, ψ, u₂, coordCLM_apply]; norm_num⟩
  have hF3_eq : F 3 = {u₃} := by
    ext x; refine ⟨fun ⟨hx_s, hx_φ⟩ ↦ ?_, fun hx ↦ ?_⟩
    · have hxn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx_s
      have hle0 : |x.ofLp 0| ≤ 1 := by simpa [Real.norm_eq_abs, hxn] using PiLp.norm_apply_le x 0
      have hle1 : |x.ofLp 1| ≤ 1 := by simpa [Real.norm_eq_abs, hxn] using PiLp.norm_apply_le x 1
      have hval : -((1 / 2 : ℝ) * x.ofLp 0 + (1 / 2 : ℝ) * x.ofLp 1) = 1 := hx_φ
      rw [Set.mem_singleton_iff]; apply WithLp.ofLp_injective ⊤; ext j
      fin_cases j <;> simp [u₃] <;> linarith [(abs_le.mp hle0).1, (abs_le.mp hle1).1]
    · rw [Set.mem_singleton_iff.mp hx]
      exact ⟨mem_sphere_zero_iff_norm.mpr hu₃_norm, by simp [φ, ψ, u₃, coordCLM_apply]; norm_num⟩
  have hpt2 : IsPointFace (F 2) :=
    isPointFace_iff_exists_singleton.mpr ⟨h2.2, u₂, mem_sphere_zero_iff_norm.mpr hu₂_norm, hF2_eq⟩
  have hpt3 : IsPointFace (F 3) :=
    isPointFace_iff_exists_singleton.mpr ⟨h3.2, u₃, mem_sphere_zero_iff_norm.mpr hu₃_norm, hF3_eq⟩
  have hfilter :
      @Finset.filter _ (fun i ↦ IsSegmentFace (F i)) (Classical.decPred _) Finset.univ =
        ({0, 1} : Finset (Fin 4)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases i
    · exact iff_of_true h0.2.2.1 (Or.inl rfl)
    · exact iff_of_true h1.2.2.1 (Or.inr rfl)
    · exact iff_of_false hpt2.not_isSegmentFace (by decide)
    · exact iff_of_false hpt3.not_isSegmentFace (by decide)
  have hu₃_eq : u₃ = -u₂ := by
    apply WithLp.ofLp_injective ⊤; ext j; fin_cases j <;> simp [u₂, u₃]
  have hspan_eq : Submodule.span ℝ (⋃ (i) (_ : IsPointFace (F i)), F i) = ℝ ∙ u₂ := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro x hx
      obtain ⟨i, hpti, hxi⟩ := Set.mem_iUnion₂.mp hx
      fin_cases i
      · exact absurd hpti (fun h ↦ h.not_isSegmentFace h0.2.2.1)
      · exact absurd hpti (fun h ↦ h.not_isSegmentFace h1.2.2.1)
      · change x ∈ F 2 at hxi; rw [hF2_eq, Set.mem_singleton_iff] at hxi
        rw [hxi]; exact Submodule.mem_span_singleton_self u₂
      · change x ∈ F 3 at hxi; rw [hF3_eq, Set.mem_singleton_iff, hu₃_eq] at hxi
        rw [hxi]; exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self u₂)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨2, hpt2, hF2_eq ▸ Set.mem_singleton u₂⟩)
  have hu₂_ne : u₂ ≠ 0 := fun h ↦ by
    have := congrArg (fun z : InfSpace 2 ↦ z.ofLp 0) h; norm_num [u₂] at this
  exact ⟨F, hcons, by rw [hfilter]; decide, by rw [hspan_eq, finrank_span_singleton hu₂_ne]⟩

/-! ### 4. Planar One-Point, Two-Segment Witness -/

/-- There exists a two-dimensional real normed space admitting a consistent three-face family
consisting of one point face and two segment faces. -/
theorem witness_consistent_one_pointFace_plane_three :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : FiniteDimensional ℝ X),
      Module.finrank ℝ X = 2 ∧
      ∃ F : Fin 3 → Set X,
        IsConsistentFaceFamily F ∧
        ∃ i₀, IsPointFace (F i₀) ∧ ∀ i ≠ i₀, IsSegmentFace (F i) := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] InfSpace 4 :=
    { toFun := fun v ↦ WithLp.toLp ⊤
        ![v 0, v 1, (5 / 4 : ℝ) * v 0 + (3 / 4 : ℝ) * v 1,
          (3 / 4 : ℝ) * v 0 + (5 / 4 : ℝ) * v 1]
      map_add' := fun u v ↦ by apply WithLp.ofLp_injective ⊤; ext j; fin_cases j <;> simp <;> ring
      map_smul' := fun c v ↦ by
        apply WithLp.ofLp_injective ⊤; ext j; fin_cases j <;> simp <;> ring }
  have hT_inj : Function.Injective T := fun u v huv ↦ by
    ext j; fin_cases j
    · exact congrArg (fun z : InfSpace 4 ↦ z.ofLp 0) huv
    · exact congrArg (fun z : InfSpace 4 ↦ z.ofLp 1) huv
  let W : Submodule ℝ (InfSpace 4) := LinearMap.range T
  have hdimW : Module.finrank ℝ W = 2 := by
    simpa [W] using (LinearEquiv.ofInjective T hT_inj).finrank_eq.symm
  let φ₀ : StrongDual ℝ W := (coordCLM 0).comp W.subtypeL
  let φ₁ : StrongDual ℝ W := (coordCLM 1).comp W.subtypeL
  let φ₂ : StrongDual ℝ W :=
    (-((1 / 2 : ℝ) • coordCLM 2 + (1 / 2 : ℝ) • coordCLM 3)).comp W.subtypeL
  let φ : Fin 3 → StrongDual ℝ W := ![φ₀, φ₁, φ₂]
  let F : Fin 3 → Set W := fun i ↦ Metric.sphere (0 : W) 1 ∩ {x | φ i x = 1}
  have hsum : ∑ i : Fin 3, φ i = 0 := by
    rw [Fin.sum_univ_three]; ext ⟨z, ⟨v, rfl⟩⟩
    change v 0 + v 1 + -((1 / 2 : ℝ) * ((5 / 4 : ℝ) * v 0 + (3 / 4 : ℝ) * v 1) +
      (1 / 2 : ℝ) * ((3 / 4 : ℝ) * v 0 + (5 / 4 : ℝ) * v 1)) = 0
    ring
  let pt (a b : ℝ) : W := ⟨T ![a, b], ⟨![a, b], rfl⟩⟩
  have hpt_norm : ∀ {a b : ℝ} (i₀ : Fin 4),
      (∀ j : Fin 4, |(T ![a, b]).ofLp j| ≤ 1) → |(T ![a, b]).ofLp i₀| = 1 → ‖pt a b‖ = 1 :=
    fun i₀ hle hi₀ ↦ norm_toLp_eq_one_of_le_one (i₀ := i₀) hle hi₀
  have hn1 : ‖pt 1 (-1)‖ = 1 :=
    hpt_norm 0 (fun j ↦ by fin_cases j <;> simp [T] <;> norm_num) (by simp [T])
  have hn2 : ‖pt 1 (-1 / 3)‖ = 1 :=
    hpt_norm 0 (fun j ↦ by fin_cases j <;> simp [T] <;> norm_num) (by simp [T])
  have hn3 : ‖pt (-1) 1‖ = 1 :=
    hpt_norm 1 (fun j ↦ by fin_cases j <;> simp [T] <;> norm_num) (by simp [T])
  have hn4 : ‖pt (-1 / 3) 1‖ = 1 :=
    hpt_norm 1 (fun j ↦ by fin_cases j <;> simp [T] <;> norm_num) (by simp [T])
  have hn5 : ‖pt (-1 / 2) (-1 / 2)‖ = 1 :=
    hpt_norm 2 (fun j ↦ by fin_cases j <;> simp [T] <;> norm_num) (by simp [T]; norm_num)
  have h0 : ‖φ 0‖ = 1 ∧ IsUnitSphereFace W (F 0) :=
    norm_eq_one_and_face_of_bound (u := pt 1 (-1))
      (fun w ↦ PiLp.norm_apply_le (w : InfSpace 4) 0) hn1 (by simp [φ, φ₀, pt, T, coordCLM_apply])
  have h1 : ‖φ 1‖ = 1 ∧ IsUnitSphereFace W (F 1) :=
    norm_eq_one_and_face_of_bound (u := pt (-1) 1)
      (fun w ↦ PiLp.norm_apply_le (w : InfSpace 4) 1) hn3 (by simp [φ, φ₁, pt, T, coordCLM_apply])
  have h2_le : ∀ w : W, ‖φ 2 w‖ ≤ ‖w‖ := fun w ↦ by
    change |-((1 / 2 : ℝ) * (w : InfSpace 4).ofLp 2 +
      (1 / 2 : ℝ) * (w : InfSpace 4).ofLp 3)| ≤ ‖(w : InfSpace 4)‖
    rw [abs_neg]
    exact norm_half_sum_le
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w : InfSpace 4) 2)
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w : InfSpace 4) 3)
  have h2 : ‖φ 2‖ = 1 ∧ IsUnitSphereFace W (F 2) :=
    norm_eq_one_and_face_of_bound (u := pt (-1 / 2) (-1 / 2)) h2_le hn5
      (by simp [φ, φ₂, pt, T, coordCLM_apply]; norm_num)
  have hcons : IsConsistentFaceFamily F := isConsistentFaceFamily_iff.mpr
    ⟨fun i ↦ by fin_cases i; exacts [h0.2, h1.2, h2.2],
      φ, fun i ↦ by fin_cases i; exacts [⟨h0.1, rfl⟩, ⟨h1.1, rfl⟩, ⟨h2.1, rfl⟩], hsum⟩
  have hseg0 : IsSegmentFace (F 0) :=
    (isSegmentFace_and_maximal_of_two_mem hdimW h0.2 (a := pt 1 (-1)) (b := pt 1 (-1 / 3))
      ⟨mem_sphere_zero_iff_norm.mpr hn1, by simp [φ, φ₀, pt, T, coordCLM_apply]⟩
      ⟨mem_sphere_zero_iff_norm.mpr hn2, by simp [φ, φ₀, pt, T, coordCLM_apply]⟩
      (fun h ↦ by
        have := congrArg (fun w : W ↦ (w : InfSpace 4).ofLp 1) h; norm_num [pt, T] at this)).1
  have hseg1 : IsSegmentFace (F 1) :=
    (isSegmentFace_and_maximal_of_two_mem hdimW h1.2 (a := pt (-1) 1) (b := pt (-1 / 3) 1)
      ⟨mem_sphere_zero_iff_norm.mpr hn3, by simp [φ, φ₁, pt, T, coordCLM_apply]⟩
      ⟨mem_sphere_zero_iff_norm.mpr hn4, by simp [φ, φ₁, pt, T, coordCLM_apply]⟩
      (fun h ↦ by
        have := congrArg (fun w : W ↦ (w : InfSpace 4).ofLp 0) h; norm_num [pt, T] at this)).1
  have hF2_eq : F 2 = {pt (-1 / 2) (-1 / 2)} := by
    ext w; refine ⟨fun ⟨hw_s, hw_φ⟩ ↦ ?_, fun hw ↦ ?_⟩
    · have hwn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw_s
      rcases w with ⟨z, ⟨v, rfl⟩⟩
      have hTn : ‖T v‖ = 1 := hwn
      have hle2 : |(5 / 4 : ℝ) * v 0 + (3 / 4 : ℝ) * v 1| ≤ 1 := by
        simpa [Real.norm_eq_abs, T] using (PiLp.norm_apply_le (T v) 2).trans_eq hTn
      have hle3 : |(3 / 4 : ℝ) * v 0 + (5 / 4 : ℝ) * v 1| ≤ 1 := by
        simpa [Real.norm_eq_abs, T] using (PiLp.norm_apply_le (T v) 3).trans_eq hTn
      have hval : -((1 / 2 : ℝ) * ((5 / 4 : ℝ) * v 0 + (3 / 4 : ℝ) * v 1) +
          (1 / 2 : ℝ) * ((3 / 4 : ℝ) * v 0 + (5 / 4 : ℝ) * v 1)) = 1 := hw_φ
      rw [Set.mem_singleton_iff]; apply Subtype.ext; apply congrArg T; ext j
      fin_cases j <;> simp <;> linarith [(abs_le.mp hle2).1, (abs_le.mp hle3).1]
    · rw [Set.mem_singleton_iff.mp hw]
      exact ⟨mem_sphere_zero_iff_norm.mpr hn5, by simp [φ, φ₂, pt, T, coordCLM_apply]; norm_num⟩
  have hpt2 : IsPointFace (F 2) :=
    isPointFace_iff_exists_singleton.mpr
      ⟨h2.2, pt (-1 / 2) (-1 / 2), mem_sphere_zero_iff_norm.mpr hn5, hF2_eq⟩
  refine ⟨W, inferInstance, inferInstance, inferInstance, hdimW, F, hcons, 2, hpt2, fun i hi ↦ ?_⟩
  fin_cases i
  · exact hseg0
  · exact hseg1
  · exact absurd rfl hi

/-! ### 5. Three-Dimensional Cube Criterion Witness -/

/-- The unit cube in `ℓ_∞³` admits a consistent three-face family satisfying all three span and
line-intersection conditions of the three-dimensional odd-count non-uniqueness criterion. -/
theorem witness_threeDim_criterion_cube_three :
    ∃ F : Fin 3 → Set (PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)),
      IsConsistentFaceFamily F ∧
      (∃ L : Submodule ℝ (PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)), Module.finrank ℝ L = 1 ∧
        ∀ i, IsPointFace (F i) → L ≤ Submodule.span ℝ (F i)) ∧
      (∀ i j, IsPointFace (F i) → IsSegmentFace (F j) →
        Module.finrank ℝ (Submodule.span ℝ (F i ∪ F j)) = 2) ∧
      (∃ L : Submodule ℝ (PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)), Module.finrank ℝ L = 1 ∧
        ∀ j, IsSegmentFace (F j) → L ≤ Submodule.span ℝ (F j)) := by
  let φ₀ : StrongDual ℝ (InfSpace 3) := (1 / 2 : ℝ) • coordCLM 0 + (1 / 2 : ℝ) • coordCLM 1
  let φ₁ : StrongDual ℝ (InfSpace 3) := (-(1 / 2 : ℝ)) • coordCLM 0 + (1 / 2 : ℝ) • coordCLM 1
  let φ₂ : StrongDual ℝ (InfSpace 3) := -coordCLM 1
  let φ : Fin 3 → StrongDual ℝ (InfSpace 3) := ![φ₀, φ₁, φ₂]
  let F : Fin 3 → Set (InfSpace 3) := fun i ↦ Metric.sphere (0 : InfSpace 3) 1 ∩ {x | φ i x = 1}
  have hsum : ∑ i : Fin 3, φ i = 0 := by
    rw [Fin.sum_univ_three]; ext x; simp [φ, φ₀, φ₁, φ₂, coordCLM_apply]; ring
  have h0 : ‖φ 0‖ = 1 ∧ IsUnitSphereFace (InfSpace 3) (F 0) :=
    norm_eq_one_and_face_of_bound (u := WithLp.toLp ⊤ ![1, 1, 0])
      (fun x ↦ norm_half_sum_le (abs_coordCLM_le 0 x) (abs_coordCLM_le 1 x))
      (norm_toLp3_eq_one (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)))
      (by simp [φ, φ₀, coordCLM_apply]; norm_num)
  have h1 : ‖φ 1‖ = 1 ∧ IsUnitSphereFace (InfSpace 3) (F 1) :=
    norm_eq_one_and_face_of_bound (u := WithLp.toLp ⊤ ![-1, 1, 0])
      (fun x ↦ by
        have h := norm_half_sum_le
          (by simpa [abs_neg] using abs_coordCLM_le 0 x : |-coordCLM 0 x| ≤ ‖x‖)
          (abs_coordCLM_le 1 x)
        simpa [φ, φ₁, Real.norm_eq_abs, mul_neg, neg_mul] using h)
      (norm_toLp3_eq_one (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)))
      (by simp [φ, φ₁, coordCLM_apply]; norm_num)
  have h2 : ‖φ 2‖ = 1 ∧ IsUnitSphereFace (InfSpace 3) (F 2) :=
    norm_eq_one_and_face_of_bound (u := WithLp.toLp ⊤ ![0, -1, 0])
      (fun x ↦ by simpa [φ, φ₂, coordCLM_apply] using PiLp.norm_apply_le x 1)
      (norm_toLp3_eq_one (by norm_num) (by norm_num) (by norm_num) (Or.inr (by norm_num)))
      (by simp [φ, φ₂, coordCLM_apply])
  have hcons : IsConsistentFaceFamily F := isConsistentFaceFamily_iff.mpr
    ⟨fun i ↦ by fin_cases i; exacts [h0.2, h1.2, h2.2],
      φ, fun i ↦ by fin_cases i; exacts [⟨h0.1, rfl⟩, ⟨h1.1, rfl⟩, ⟨h2.1, rfl⟩], hsum⟩
  let e₂ : InfSpace 3 := WithLp.toLp ⊤ ![0, 0, 1]
  have he₂_ne : e₂ ≠ 0 := fun h ↦ by
    have := congrArg (fun z : InfSpace 3 ↦ z.ofLp 2) h; norm_num [e₂] at this
  have hpair : ∀ (i : Fin 3) (a b : ℝ), |a| ≤ 1 → |b| ≤ 1 → (|a| = 1 ∨ |b| = 1) →
      φ i (WithLp.toLp ⊤ ![a, b, 0]) = 1 → φ i (WithLp.toLp ⊤ ![a, b, 1]) = 1 →
      e₂ ∈ Submodule.span ℝ (F i) := fun i a b ha hb hab hfa hfb ↦ by
    have h0' : WithLp.toLp ⊤ ![a, b, 0] ∈ F i :=
      ⟨mem_sphere_zero_iff_norm.mpr (norm_toLp3_eq_one ha hb (by norm_num) hab), hfa⟩
    have h1' : WithLp.toLp ⊤ ![a, b, 1] ∈ F i :=
      ⟨mem_sphere_zero_iff_norm.mpr (norm_toLp3_eq_one ha hb (by norm_num) hab), hfb⟩
    have heq : e₂ = WithLp.toLp ⊤ ![a, b, 1] - WithLp.toLp ⊤ ![a, b, 0] := by
      apply WithLp.ofLp_injective ⊤; ext j; fin_cases j <;> simp [e₂]
    exact heq ▸ Submodule.sub_mem _ (Submodule.subset_span h1') (Submodule.subset_span h0')
  have hsub : ∀ i : Fin 3, (ℝ ∙ e₂) ≤ Submodule.span ℝ (F i) := fun i ↦ by
    rw [Submodule.span_singleton_le_iff_mem]
    fin_cases i
    · exact hpair 0 1 1 (by norm_num) (by norm_num) (Or.inl (by norm_num))
        (by simp [φ, φ₀, coordCLM_apply]; norm_num) (by simp [φ, φ₀, coordCLM_apply]; norm_num)
    · exact hpair 1 (-1) 1 (by norm_num) (by norm_num) (Or.inl (by norm_num))
        (by simp [φ, φ₁, coordCLM_apply]; norm_num) (by simp [φ, φ₁, coordCLM_apply]; norm_num)
    · exact hpair 2 0 (-1) (by norm_num) (by norm_num) (Or.inr (by norm_num))
        (by simp [φ, φ₂, coordCLM_apply]) (by simp [φ, φ₂, coordCLM_apply])
  exact ⟨F, hcons, (exists_line_le_span_threeDim_iff (finrank_infSpace 3) hcons).mp
    ⟨ℝ ∙ e₂, finrank_span_singleton he₂_ne, hsub⟩⟩

end Papers.arxiv_2304_00550
