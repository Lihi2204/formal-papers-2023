module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Barnhill, Ruriko Yoshida, Keiji
   Miura, "Maximum Inscribed and Minimum Enclosing Tropical Balls of Tropical Polytopes and
   Applications to Volume Estimation and Uniform Sampling", arXiv:2303.02539,
   https://arxiv.org/abs/2303.02539. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02539.UniformSamplingAndHAR

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases

/-!
# Worked Section 5 Uniform Sampling Decomposition

This module formalizes the worked 3D tropical simplex trunk decomposition and exact Euclidean
volume proportions for `\label{ex:uni_samp1}` of
`main.tex` under standard Lean axioms, instantiating
`IsSimplexTrunkDecomposition` and `simplexMixtureMeasure_eq_uniformOnTopTrunk` from
`Papers.arxiv_2303_02539.UniformSamplingAndHAR`.

## Main declarations

* `Papers.arxiv_2303_02539.ex51Vertices`, `Papers.arxiv_2303_02539.ex51Simplex1`,
  `Papers.arxiv_2303_02539.ex51Simplex2`, `Papers.arxiv_2303_02539.ex51Decomp`
* `Papers.arxiv_2303_02539.ex51Decomp_isSimplexTrunkDecomposition`
* `Papers.arxiv_2303_02539.ex51_simplex_tropVol`,
  `Papers.arxiv_2303_02539.ex51_proportions`,
  `Papers.arxiv_2303_02539.ex51_simplexMixtureMeasure_eq`

## Source correspondence

* Section 5, `\label{alg:unisample}`: `ex51Vertices`, `ex51Simplex1`,
  `ex51Simplex2`, `ex51Decomp`, `ex51Decomp_isSimplexTrunkDecomposition`, `ex51_simplex_tropVol`,
  `ex51_proportions`, `ex51_simplexMixtureMeasure_eq`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2303_02539

open MeasureTheory Set
open scoped Function

/-- Vertex set of `\label{ex:uni_samp1}`:
`{(0,-2,3), (0,-2,5), (0,2,2), (0,1,0)}` in `TropProjTorus 3` (matching `ex310Vertices`). -/
noncomputable def ex51Vertices : Finset (TropProjTorus 3) := by
  classical
  exact {mkProj ![0, -2, 3], mkProj ![0, -2, 5], mkProj ![0, 2, 2], mkProj ![0, 1, 0]}

theorem ex51Vertices_eq_ex310Vertices : ex51Vertices = ex310Vertices := by
  ext v
  rw [mem_ex310Vertices_iff]
  dsimp only [ex51Vertices]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- First simplex `{(0,-2,5), (0,-2,3), (0,1,0)}` of `\label{ex:uni_samp1}` in `TropProjTorus 3`. -/
noncomputable def ex51Simplex1 : Finset (TropProjTorus 3) := by
  classical exact {mkProj ![0, -2, 5], mkProj ![0, -2, 3], mkProj ![0, 1, 0]}

/-- Second simplex `{(0,-2,5), (0,1,0), (0,2,2)}` of `\label{ex:uni_samp1}` in `TropProjTorus 3`. -/
noncomputable def ex51Simplex2 : Finset (TropProjTorus 3) := by
  classical exact {mkProj ![0, -2, 5], mkProj ![0, 1, 0], mkProj ![0, 2, 2]}

/-- Simplex trunk decomposition `Δ_P' = {P_Δ^1, P_Δ^2}` of `\label{ex:uni_samp1}`. -/
noncomputable def ex51Decomp : Finset (Finset (TropProjTorus 3)) := by
  classical exact {ex51Simplex1, ex51Simplex2}

private def ex51Mat1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 0], ![-2, -2, 1], ![5, 3, 0]]

private def ex51Mat2 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 0], ![-2, 1, 2], ![5, 0, 2]]

private lemma ex51Simplex1_eq_image [DecidableEq (TropProjTorus 3)] :
    ex51Simplex1 = Finset.univ.image (fun i : Fin 3 ↦ mkProj (fun j ↦ ex51Mat1 j i)) := by
  ext y
  simp only [ex51Simplex1, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by congr 1; ext j; fin_cases j <;> rfl⟩
    · exact ⟨1, by congr 1; ext j; fin_cases j <;> rfl⟩
    · exact ⟨2, by congr 1; ext j; fin_cases j <;> rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · left; congr 1; ext j; fin_cases j <;> rfl
    · right; left; congr 1; ext j; fin_cases j <;> rfl
    · right; right; congr 1; ext j; fin_cases j <;> rfl

private lemma ex51Simplex2_eq_image [DecidableEq (TropProjTorus 3)] :
    ex51Simplex2 = Finset.univ.image (fun i : Fin 3 ↦ mkProj (fun j ↦ ex51Mat2 j i)) := by
  ext y
  simp only [ex51Simplex2, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by congr 1; ext j; fin_cases j <;> rfl⟩
    · exact ⟨1, by congr 1; ext j; fin_cases j <;> rfl⟩
    · exact ⟨2, by congr 1; ext j; fin_cases j <;> rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · left; congr 1; ext j; fin_cases j <;> rfl
    · right; left; congr 1; ext j; fin_cases j <;> rfl
    · right; right; congr 1; ext j; fin_cases j <;> rfl

private def ex51Perm : Equiv.Perm (Fin 3) :=
  ⟨![2, 0, 1], ![1, 2, 0], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩

private lemma ex51Mat1_hasUniqueTropDetPerm :
    HasUniqueTropDetPerm ex51Mat1 ex51Perm :=
  hasUniqueTropDetPerm_of_potential ![0, 0, 4] fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [ex51Mat1, ex51Perm] <;> norm_num

private lemma ex51Mat2_hasUniqueTropDetPerm :
    HasUniqueTropDetPerm ex51Mat2 ex51Perm :=
  hasUniqueTropDetPerm_of_potential ![0, 3 / 2, 4] fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [ex51Mat2, ex51Perm] <;> norm_num

private lemma chart_topTrunk_ex51Simplex1_eq :
    chartLinearEquiv 2 '' topTrunk (tconv ex51Simplex1) =
      {y : Fin 2 → ℝ | y 0 ∈ Set.Icc (-2) 1 ∧ y 1 ∈ Set.Icc 3 5} := by
  classical
  have hσ := ex51Mat1_hasUniqueTropDetPerm
  rw [ex51Simplex1_eq_image, topTrunk_def, ← hStarTorusSet_eq_closure_interior_simplex hσ]
  ext y
  simp only [Set.mem_image, mem_hStarTorusSet_iff, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h10 := hx 1 0 (by decide)
    have h01 := hx 0 1 (by decide)
    have h20 := hx 2 0 (by decide)
    have h02 := hx 0 2 (by decide)
    simp only [simplexWeightMatrix_apply, reorderedMatrix_apply, ex51Mat1, ex51Perm,
      Equiv.symm_mk, Equiv.coe_fn_mk, Matrix.of_apply, Matrix.cons_val,
      normVec_zero_apply] at h10 h01 h20 h02
    simp only [chartLinearEquiv_apply]
    change (-2 ≤ normVec x 1 ∧ normVec x 1 ≤ 1) ∧ (3 ≤ normVec x 2 ∧ normVec x 2 ≤ 5)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hy0a, hy0b⟩, ⟨hy1a, hy1b⟩⟩
    refine ⟨(chartLinearEquiv 2).symm y, fun i j hij ↦ ?_, (chartLinearEquiv 2).apply_symm_apply y⟩
    rw [chartLinearEquiv_symm_apply]
    have hc0 : (Fin.cons 0 y : Fin 3 → ℝ) 0 = 0 := rfl
    have hc1 : (Fin.cons 0 y : Fin 3 → ℝ) 1 = y 0 := rfl
    have hc2 : (Fin.cons 0 y : Fin 3 → ℝ) 2 = y 1 := rfl
    fin_cases i <;> fin_cases j <;>
      simp [simplexWeightMatrix_apply, reorderedMatrix_apply, ex51Mat1, ex51Perm,
        normVec_mkProj_apply, hc0, hc1, hc2] at * <;>
      linarith

private lemma chart_topTrunk_ex51Simplex2_eq :
    chartLinearEquiv 2 '' topTrunk (tconv ex51Simplex2) =
      {y : Fin 2 → ℝ | y 0 ∈ Set.Icc 1 2 ∧ y 1 ∈ Set.Icc (y 0) 5} := by
  classical
  have hσ := ex51Mat2_hasUniqueTropDetPerm
  rw [ex51Simplex2_eq_image, topTrunk_def, ← hStarTorusSet_eq_closure_interior_simplex hσ]
  ext y
  simp only [Set.mem_image, mem_hStarTorusSet_iff, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h10 := hx 1 0 (by decide)
    have h01 := hx 0 1 (by decide)
    have h21 := hx 2 1 (by decide)
    have h02 := hx 0 2 (by decide)
    simp only [simplexWeightMatrix_apply, reorderedMatrix_apply, ex51Mat2, ex51Perm,
      Equiv.symm_mk, Equiv.coe_fn_mk, Matrix.of_apply, Matrix.cons_val,
      normVec_zero_apply] at h10 h01 h21 h02
    simp only [chartLinearEquiv_apply]
    change (1 ≤ normVec x 1 ∧ normVec x 1 ≤ 2) ∧
      (normVec x 1 ≤ normVec x 2 ∧ normVec x 2 ≤ 5)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hy0a, hy0b⟩, ⟨hy1a, hy1b⟩⟩
    refine ⟨(chartLinearEquiv 2).symm y, fun i j hij ↦ ?_, (chartLinearEquiv 2).apply_symm_apply y⟩
    rw [chartLinearEquiv_symm_apply]
    have hc0 : (Fin.cons 0 y : Fin 3 → ℝ) 0 = 0 := rfl
    have hc1 : (Fin.cons 0 y : Fin 3 → ℝ) 1 = y 0 := rfl
    have hc2 : (Fin.cons 0 y : Fin 3 → ℝ) 2 = y 1 := rfl
    fin_cases i <;> fin_cases j <;>
      simp [simplexWeightMatrix_apply, reorderedMatrix_apply, ex51Mat2, ex51Perm,
        normVec_mkProj_apply, hc0, hc1, hc2] at * <;>
      linarith

private lemma mem_tconv_ex51Vertices_coords {x : TropProjTorus 3} (hx : x ∈ tconv ex51Vertices) :
    -2 ≤ normVec x 1 ∧ normVec x 1 ≤ 2 ∧ 0 ≤ normVec x 2 ∧ normVec x 2 ≤ 5 ∧
      (normVec x 1 < 1 → 3 ≤ normVec x 2) ∧ (1 < normVec x 1 → normVec x 1 ≤ normVec x 2) := by
  classical
  have hVne : ex51Vertices.Nonempty := by simp [ex51Vertices]
  obtain ⟨a, rfl⟩ := (mem_tconv_iff_exists_tropLinComb hVne).mp hx
  let c := tropLinComb ex51Vertices hVne a normVec
  let u0 : TropProjTorus 3 := mkProj ![0, -2, 5]
  let u1 : TropProjTorus 3 := mkProj ![0, -2, 3]
  let u2 : TropProjTorus 3 := mkProj ![0, 2, 2]
  let u3 : TropProjTorus 3 := mkProj ![0, 1, 0]
  have hmem : ∀ v ∈ ex51Vertices, v = u0 ∨ v = u1 ∨ v = u2 ∨ v = u3 := by
    intro v hv
    simp only [ex51Vertices, Finset.mem_insert, Finset.mem_singleton] at hv
    tauto
  have hu0 : u0 ∈ ex51Vertices := by simp [ex51Vertices, u0]
  have hu1 : u1 ∈ ex51Vertices := by simp [ex51Vertices, u1]
  have hu2 : u2 ∈ ex51Vertices := by simp [ex51Vertices, u2]
  have hu3 : u3 ∈ ex51Vertices := by simp [ex51Vertices, u3]
  obtain ⟨w, hw, hmax0⟩ := Finset.exists_mem_eq_sup' hVne (fun q ↦ a q + normVec q 0)
  have hc0 : c 0 = a w := by
    change ex51Vertices.sup' hVne (fun q ↦ a q + normVec q 0) = a w; simpa using hmax0
  have ha_le : ∀ v ∈ ex51Vertices, a v ≤ c 0 := fun v hv ↦ by
    have h := Finset.le_sup' (fun q ↦ a q + normVec q 0) hv
    rw [normVec_zero_apply, add_zero] at h; exact h
  have hc1_ge : ∀ v ∈ ex51Vertices, a v + normVec v 1 ≤ c 1 := fun v hv ↦
    Finset.le_sup' (fun q ↦ a q + normVec q 1) hv
  have hc2_ge : ∀ v ∈ ex51Vertices, a v + normVec v 2 ≤ c 2 := fun v hv ↦
    Finset.le_sup' (fun q ↦ a q + normVec q 2) hv
  have hc1_le : c 1 ≤ c 0 + 2 := (Finset.sup'_le_iff hVne _).mpr fun v hv ↦ by
    have hav := ha_le v hv
    rcases hmem v hv with rfl | rfl | rfl | rfl <;>
      (simp only [u0, u1, u2, u3, normVec_mkProj_apply, Matrix.cons_val]; norm_num; linarith)
  have hc2_le : c 2 ≤ c 0 + 5 := (Finset.sup'_le_iff hVne _).mpr fun v hv ↦ by
    have hav := ha_le v hv
    rcases hmem v hv with rfl | rfl | rfl | rfl <;>
      (simp only [u0, u1, u2, u3, normVec_mkProj_apply, Matrix.cons_val]; norm_num; linarith)
  change -2 ≤ c 1 - c 0 ∧ c 1 - c 0 ≤ 2 ∧ 0 ≤ c 2 - c 0 ∧ c 2 - c 0 ≤ 5 ∧
    (c 1 - c 0 < 1 → 3 ≤ c 2 - c 0) ∧ (1 < c 1 - c 0 → c 1 - c 0 ≤ c 2 - c 0)
  rcases hmem w hw with rfl | rfl | rfl | rfl
  · have h1 := hc1_ge u0 hu0; have h2 := hc2_ge u0 hu0
    simp only [u0, normVec_mkProj_apply, Matrix.cons_val] at h1 h2
    refine ⟨by linarith, by linarith, by linarith, by linarith, fun _ ↦ by linarith,
      fun _ ↦ by linarith⟩
  · have h1 := hc1_ge u1 hu1; have h2 := hc2_ge u1 hu1
    simp only [u1, normVec_mkProj_apply, Matrix.cons_val] at h1 h2
    refine ⟨by linarith, by linarith, by linarith, by linarith, fun _ ↦ by linarith,
      fun hgt ↦ by
        obtain ⟨w₁, hw₁, hmax1⟩ := Finset.exists_mem_eq_sup' hVne (fun q ↦ a q + normVec q 1)
        have hc1_eq : c 1 = a w₁ + normVec w₁ 1 := hmax1
        rcases hmem w₁ hw₁ with rfl | rfl | rfl | rfl
        · have := ha_le u0 hu0
          simp only [u0, normVec_mkProj_apply, Matrix.cons_val] at hc1_eq; linarith
        · have := ha_le u1 hu1
          simp only [u1, normVec_mkProj_apply, Matrix.cons_val] at hc1_eq; linarith
        · have h2' := hc2_ge u2 hu2
          simp only [u2, normVec_mkProj_apply, Matrix.cons_val] at hc1_eq h2'; linarith
        · have := ha_le u3 hu3
          simp only [u3, normVec_mkProj_apply, Matrix.cons_val] at hc1_eq; linarith⟩
  · have h1 := hc1_ge u2 hu2; have h2 := hc2_ge u2 hu2
    simp only [u2, normVec_mkProj_apply, Matrix.cons_val] at h1 h2
    refine ⟨by linarith, by linarith, by linarith, by linarith, fun hlt ↦ by linarith,
      fun _ ↦ by linarith⟩
  · have h1 := hc1_ge u3 hu3; have h2 := hc2_ge u3 hu3
    simp only [u3, normVec_mkProj_apply, Matrix.cons_val] at h1 h2
    refine ⟨by linarith, by linarith, by linarith, by linarith, fun hlt ↦ by linarith,
      fun hgt ↦ by
        obtain ⟨w₁, hw₁, hmax1⟩ := Finset.exists_mem_eq_sup' hVne (fun q ↦ a q + normVec q 1)
        have hc1_eq : c 1 = a w₁ + normVec w₁ 1 := hmax1
        rcases hmem w₁ hw₁ with rfl | rfl | rfl | rfl
        · have := ha_le u0 hu0
          simp only [u0, normVec_mkProj_apply, Matrix.cons_val] at hc1_eq; linarith
        · have := ha_le u1 hu1
          simp only [u1, normVec_mkProj_apply, Matrix.cons_val] at hc1_eq; linarith
        · have h2' := hc2_ge u2 hu2
          simp only [u2, normVec_mkProj_apply, Matrix.cons_val] at hc1_eq h2'; linarith
        · have := ha_le u3 hu3
          simp only [u3, normVec_mkProj_apply, Matrix.cons_val] at hc1_eq; linarith⟩

/-- `ex51Decomp` is a genuine simplex trunk decomposition of `tconv ex51Vertices`. -/
theorem ex51Decomp_isSimplexTrunkDecomposition :
    IsSimplexTrunkDecomposition ex51Vertices ex51Decomp := by
  classical
  have hc1 : ex51Simplex1.card = 3 := by
    have hinj : Function.Injective (fun i : Fin 3 ↦ mkProj (fun j ↦ ex51Mat1 j i)) := by
      intro a b hab
      have h1 := congr_arg (fun z ↦ normVec z 1) hab
      have h2 := congr_arg (fun z ↦ normVec z 2) hab
      fin_cases a <;> fin_cases b
      · rfl
      · simp only [ex51Mat1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val,
          normVec_mkProj_apply] at h2; norm_num at h2
      · simp only [ex51Mat1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          normVec_mkProj_apply] at h1; norm_num at h1
      · simp only [ex51Mat1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val,
          normVec_mkProj_apply] at h2; norm_num at h2
      · rfl
      · simp only [ex51Mat1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          normVec_mkProj_apply] at h1; norm_num at h1
      · simp only [ex51Mat1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          normVec_mkProj_apply] at h1; norm_num at h1
      · simp only [ex51Mat1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          normVec_mkProj_apply] at h1; norm_num at h1
      · rfl
    rw [ex51Simplex1_eq_image, Finset.card_image_of_injective _ hinj]; simp
  have hc2 : ex51Simplex2.card = 3 := by
    have hinj : Function.Injective (fun i : Fin 3 ↦ mkProj (fun j ↦ ex51Mat2 j i)) := by
      intro a b hab
      have h1 := congr_arg (fun z ↦ normVec z 1) hab
      have h2 := congr_arg (fun z ↦ normVec z 2) hab
      fin_cases a <;> fin_cases b
      · rfl
      · simp only [ex51Mat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          normVec_mkProj_apply] at h1; norm_num at h1
      · simp only [ex51Mat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          normVec_mkProj_apply] at h1; norm_num at h1
      · simp only [ex51Mat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          normVec_mkProj_apply] at h1; norm_num at h1
      · rfl
      · simp only [ex51Mat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val,
          normVec_mkProj_apply] at h2; norm_num at h2
      · simp only [ex51Mat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          normVec_mkProj_apply] at h1; norm_num at h1
      · simp only [ex51Mat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val,
          normVec_mkProj_apply] at h2; norm_num at h2
      · rfl
    rw [ex51Simplex2_eq_image, Finset.card_image_of_injective _ hinj]; simp
  have hsub1 : ex51Simplex1 ⊆ ex51Vertices := by
    intro v hv; simp only [ex51Simplex1, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [ex51Vertices]
  have hsub2 : ex51Simplex2 ⊆ ex51Vertices := by
    intro v hv; simp only [ex51Simplex2, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [ex51Vertices]
  have hS1_top : topTrunk (tconv ex51Simplex1) ⊆ tconv ex51Simplex1 :=
    closure_minimal interior_subset (isClosed_tconv _)
  have hS2_top : topTrunk (tconv ex51Simplex2) ⊆ tconv ex51Simplex2 :=
    closure_minimal interior_subset (isClosed_tconv _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S hS
    simp only [ex51Decomp, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · exact Finset.mem_powersetCard.mpr ⟨hsub1, hc1⟩
    · exact Finset.mem_powersetCard.mpr ⟨hsub2, hc2⟩
  · let φ := chartContinuousLinearEquiv 2
    let H1 : Set (TropProjTorus 3) := {x | normVec x 1 = 1}
    have hH1_nd : IsNowhereDense (φ '' H1) := by
      have hcl : IsClosed H1 := isClosed_eq ((continuous_apply 1).comp continuous_normVec)
        continuous_const
      refine isNowhereDense_of_finrank_lt hcl ?_
      let L : TropProjTorus 3 →ₗ[ℝ] ℝ := (LinearMap.proj 0).comp (chartLinearEquiv 2).toLinearMap
      have hdir : vectorSpan ℝ H1 ≤ LinearMap.ker L := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        have hvsub : (fun x1 x2 : TropProjTorus 3 ↦ x1 -ᵥ x2) a b = a - b := rfl
        rw [hvsub, map_sub]
        have ha' : normVec a 1 = 1 := ha
        have hb' : normVec b 1 = 1 := hb
        simp [L, ha', hb']
      have hfin : FiniteDimensional ℝ (TropProjTorus 3) := finiteDimensional_tropProjTorus
      have hrk := LinearMap.finrank_range_add_finrank_ker L
      have hr : 1 ≤ Module.finrank ℝ (LinearMap.range L) := by
        rw [Nat.succ_le_iff, Module.finrank_pos_iff]
        have h1_mem : (1 : ℝ) ∈ LinearMap.range L :=
          ⟨(chartLinearEquiv 2).symm (Pi.single 0 1), by simp [L]⟩
        exact ⟨⟨1, h1_mem⟩, 0, fun heq ↦ one_ne_zero (congrArg Subtype.val heq)⟩
      rw [finrank_tropProjTorus 3] at hrk
      exact (Submodule.finrank_mono hdir).trans_lt (by omega)
    have hH1_int : interior H1 = ∅ := by
      have him : φ '' interior H1 = interior (φ '' H1) := by
        change φ.toHomeomorph '' interior H1 = interior (φ.toHomeomorph '' H1)
        exact φ.toHomeomorph.image_interior H1
      have hcl_im : IsClosed (φ '' H1) := by
        change IsClosed (φ.toHomeomorph '' H1)
        exact (φ.toHomeomorph.isClosed_image).mpr
          (isClosed_eq ((continuous_apply 1).comp continuous_normVec) continuous_const)
      rw [hcl_im.isNowhereDense_iff.mp hH1_nd] at him
      exact Set.image_eq_empty.mp him
    have hdiff_sub : interior (tconv ex51Vertices) \ H1 ⊆
        topTrunk (tconv ex51Simplex1) ∪ topTrunk (tconv ex51Simplex2) := by
      rintro x ⟨hx_int, hx_nH1⟩
      obtain ⟨hx1a, hx1b, _, hx2b, hcase1, hcase2⟩ :=
        mem_tconv_ex51Vertices_coords (interior_subset hx_int)
      let y : Fin 2 → ℝ := chartLinearEquiv 2 x
      by_cases hlt1 : normVec x 1 < 1
      · left
        have him : y ∈ chartLinearEquiv 2 '' topTrunk (tconv ex51Simplex1) := by
          rw [chart_topTrunk_ex51Simplex1_eq]
          exact ⟨⟨by simp [y]; linarith, by simp [y]; linarith⟩,
            ⟨by simp [y]; linarith [hcase1 hlt1], by simp [y]; linarith⟩⟩
        obtain ⟨x', hx', hxx'⟩ := him
        rwa [← (chartLinearEquiv 2).injective hxx']
      · right
        have hne1 : normVec x 1 ≠ 1 := fun h ↦ hx_nH1 h
        have hgt1 : 1 < normVec x 1 := lt_of_le_of_ne (le_of_not_gt hlt1) hne1.symm
        have him : y ∈ chartLinearEquiv 2 '' topTrunk (tconv ex51Simplex2) := by
          rw [chart_topTrunk_ex51Simplex2_eq]
          exact ⟨⟨by simp [y]; linarith, by simp [y]; linarith⟩,
            ⟨by simp [y]; linarith [hcase2 hgt1], by simp [y]; linarith⟩⟩
        obtain ⟨x', hx', hxx'⟩ := him
        rwa [← (chartLinearEquiv 2).injective hxx']
    have hcl_u : IsClosed (topTrunk (tconv ex51Simplex1) ∪ topTrunk (tconv ex51Simplex2)) :=
      (isClosed_closure : IsClosed _).union isClosed_closure
    have htr_sub : interior (tconv ex51Vertices) ⊆
        topTrunk (tconv ex51Simplex1) ∪ topTrunk (tconv ex51Simplex2) := by
      intro x hx
      have hx_cl : x ∈ closure (interior (tconv ex51Vertices) \ H1) := by
        rw [mem_closure_iff]
        intro U hU hxU
        by_contra hem
        have hsubH1 : U ∩ interior (tconv ex51Vertices) ⊆ H1 := by
          intro z hz; by_contra hzn; exact hem ⟨z, hz.1, hz.2, hzn⟩
        have hsub_int : U ∩ interior (tconv ex51Vertices) ⊆ interior H1 :=
          interior_maximal hsubH1 (hU.inter isOpen_interior)
        rw [hH1_int, Set.subset_empty_iff, Set.eq_empty_iff_forall_notMem] at hsub_int
        exact hsub_int x ⟨hxU, hx⟩
      exact (closure_minimal hdiff_sub hcl_u) hx_cl
    intro x hx
    rcases closure_minimal htr_sub hcl_u hx with hx1 | hx2
    · exact Set.mem_iUnion₂.mpr ⟨ex51Simplex1, by simp [ex51Decomp], hS1_top hx1⟩
    · exact Set.mem_iUnion₂.mpr ⟨ex51Simplex2, by simp [ex51Decomp], hS2_top hx2⟩
  · refine Set.iUnion₂_subset fun S hS ↦ ?_
    simp only [ex51Decomp, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · exact tconv_mono hsub1
    · exact tconv_mono hsub2
  · intro S₁ hS₁ S₂ hS₂ hne
    have h12 : tropDim (tconv ex51Simplex1 ∩ tconv ex51Simplex2) ≤ 1 := by
      let f : Fin 2 → TropProjTorus 3 →ₗ[ℝ] ℝ := fun i ↦
        (LinearMap.proj i).comp (chartLinearEquiv 2).toLinearMap
      let c : Fin 2 → ℝ := ![1, 5]
      have hf_ne : ∀ i ∈ (Finset.univ : Finset (Fin 2)), f i ≠ 0 := fun i _ h0 ↦ by
        have hv := LinearMap.congr_fun h0 ((chartLinearEquiv 2).symm (Pi.single i 1))
        simp [f] at hv
      have hsub_union : tconv ex51Simplex1 ∩ tconv ex51Simplex2 ⊆
          ⋃ i ∈ (Finset.univ : Finset (Fin 2)), {x : TropProjTorus 3 | f i x = c i} := by
        intro x ⟨hx1, hx2⟩
        have hV1 : ex51Simplex1.Nonempty := by simp [ex51Simplex1]
        have hV2 : ex51Simplex2.Nonempty := by simp [ex51Simplex2]
        have h1_le : normVec x 1 ≤ 1 := by
          obtain ⟨a, rfl⟩ := (mem_tconv_iff_exists_tropLinComb hV1).mp hx1
          let ca := tropLinComb ex51Simplex1 hV1 a normVec
          have ha_le : ∀ v ∈ ex51Simplex1, a v ≤ ca 0 := fun v hv ↦ by
            have h := Finset.le_sup' (fun q ↦ a q + normVec q 0) hv
            rw [normVec_zero_apply, add_zero] at h; exact h
          have hc1_le : ca 1 ≤ ca 0 + 1 := (Finset.sup'_le_iff hV1 _).mpr fun v hv ↦ by
            have hav := ha_le v hv
            simp only [ex51Simplex1, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl <;>
              (simp only [normVec_mkProj_apply, Matrix.cons_val]; norm_num; linarith)
          change ca 1 - ca 0 ≤ 1; linarith
        obtain ⟨b, hb_eq⟩ := (mem_tconv_iff_exists_tropLinComb hV2).mp hx2
        let cb := tropLinComb ex51Simplex2 hV2 b normVec
        have hb_le : ∀ v ∈ ex51Simplex2, b v ≤ cb 0 := fun v hv ↦ by
          have h := Finset.le_sup' (fun q ↦ b q + normVec q 0) hv
          rw [normVec_zero_apply, add_zero] at h; exact h
        have hc2_le : cb 2 ≤ cb 0 + 5 := (Finset.sup'_le_iff hV2 _).mpr fun v hv ↦ by
          have hbv := hb_le v hv
          simp only [ex51Simplex2, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;>
            (simp only [normVec_mkProj_apply, Matrix.cons_val]; norm_num; linarith)
        obtain ⟨w, hw, hmax0⟩ := Finset.exists_mem_eq_sup' hV2 (fun q ↦ b q + normVec q 0)
        have h0_eq : cb 0 = b w := by
          change ex51Simplex2.sup' hV2 (fun q ↦ b q + normVec q 0) = b w; simpa using hmax0
        have h1_ge_w : b w + normVec w 1 ≤ cb 1 :=
          Finset.le_sup' (fun q ↦ b q + normVec q 1) hw
        have h2_ge_w : b w + normVec w 2 ≤ cb 2 :=
          Finset.le_sup' (fun q ↦ b q + normVec q 2) hw
        have hx1_eq : normVec x 1 = cb 1 - cb 0 := by rw [hb_eq]; rfl
        have hx2_eq : normVec x 2 = cb 2 - cb 0 := by rw [hb_eq]; rfl
        have hf0_eq : f 0 x = normVec x 1 := by simp [f]
        have hf1_eq : f 1 x = normVec x 2 := by simp [f]
        simp only [ex51Simplex2, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · refine Set.mem_iUnion₂.mpr ⟨1, Finset.mem_univ 1, ?_⟩
          simp only [normVec_mkProj_apply, Matrix.cons_val] at h2_ge_w
          change f 1 x = 5; linarith
        · refine Set.mem_iUnion₂.mpr ⟨0, Finset.mem_univ 0, ?_⟩
          simp only [normVec_mkProj_apply, Matrix.cons_val] at h1_ge_w
          change f 0 x = 1; linarith
        · refine Set.mem_iUnion₂.mpr ⟨0, Finset.mem_univ 0, ?_⟩
          simp only [normVec_mkProj_apply, Matrix.cons_val] at h1_ge_w
          change f 0 x = 1; linarith
      exact tropDim_le_of_subset_biUnion_hyperplane Finset.univ f c hf_ne hsub_union
    simp only [ex51Decomp, Finset.mem_insert, Finset.mem_singleton] at hS₁ hS₂
    rcases hS₁ with rfl | rfl <;> rcases hS₂ with rfl | rfl
    · exact absurd rfl hne
    · exact h12
    · rw [Set.inter_comm]; exact h12
    · exact absurd rfl hne

private lemma volume_real_fin2_set_eq_integral {S : Set (Fin 2 → ℝ)}
    (hS_meas : MeasurableSet S) {a b C : ℝ} (hab : a ≤ b)
    (hS_sub : S ⊆ {y | y 0 ∈ Set.Icc a b ∧ |y 1| ≤ C})
    {lo hi : ℝ → ℝ} (hlo_le_hi : ∀ x ∈ Set.Icc a b, lo x ≤ hi x)
    (hsec : ∀ x ∈ Set.Icc a b, ∀ y : ℝ, ![x, y] ∈ S ↔ y ∈ Set.Icc (lo x) (hi x))
    (hout : ∀ x ∉ Set.Icc a b, ∀ y : ℝ, ![x, y] ∉ S) :
    (volume.real S) = ∫ x in a..b, (hi x - lo x) := by
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  let T : Set (ℝ × ℝ) := e '' S
  have hpres := volume_preserving_finTwoArrow ℝ
  have hT_eq : T = e.symm ⁻¹' S := by
    ext p; simp only [T, Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨z, hz, hzp⟩ ↦ by rw [← hzp, e.symm_apply_apply]; exact hz,
      fun hp ↦ ⟨e.symm p, hp, e.apply_symm_apply p⟩⟩
  have hvol_eq : volume S = volume T := by
    rw [hT_eq, ← hpres.symm.map_eq, Measure.map_apply e.symm.measurable hS_meas]
  have hT_meas : MeasurableSet T := hT_eq ▸ hS_meas.preimage e.symm.measurable
  have hT_sub : T ⊆ Set.Icc a b ×ˢ Set.Icc (-C) C := by
    rintro ⟨x, y⟩ hp
    rw [hT_eq, Set.mem_preimage] at hp
    have hxy := hS_sub hp
    exact ⟨hxy.1, abs_le.mp hxy.2⟩
  have hT_fin : volume T < ⊤ :=
    (measure_mono hT_sub).trans_lt ((isCompact_Icc.prod isCompact_Icc).measure_lt_top)
  have hInt_ind : Integrable (T.indicator (1 : ℝ × ℝ → ℝ)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrableOn_const hT_fin.ne).integrable_indicator hT_meas
  rw [Measure.real_def, hvol_eq, ← Measure.real_def, ← integral_indicator_one hT_meas,
    Measure.volume_eq_prod ℝ ℝ, integral_prod _ hInt_ind]
  have hinner : ∀ x : ℝ, (∫ y : ℝ, T.indicator (1 : ℝ × ℝ → ℝ) (x, y)) =
      (Set.Icc a b).indicator (fun x ↦ hi x - lo x) x := fun x ↦ by
    by_cases hx : x ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hx]
      have hsec_eq : {y : ℝ | (x, y) ∈ T} = Set.Icc (lo x) (hi x) := by
        ext y
        have heq_vec : e.symm (x, y) = ![x, y] := by ext i; fin_cases i <;> rfl
        rw [Set.mem_ofPred_eq, hT_eq, Set.mem_preimage, heq_vec]
        exact hsec x hx y
      have hind_eq : (fun y : ℝ ↦ T.indicator (1 : ℝ × ℝ → ℝ) (x, y)) =
          (Set.Icc (lo x) (hi x)).indicator (1 : ℝ → ℝ) := by
        ext y
        by_cases hy : y ∈ Set.Icc (lo x) (hi x)
        · have hy' : (x, y) ∈ T := by change y ∈ {y : ℝ | (x, y) ∈ T}; rwa [hsec_eq]
          simp [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
        · have hy' : (x, y) ∉ T := fun h ↦ hy (hsec_eq ▸ h)
          simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
      rw [hind_eq, integral_indicator_one measurableSet_Icc, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (hlo_le_hi x hx))]
    · rw [Set.indicator_of_notMem hx]
      have hind_0 : (fun y : ℝ ↦ T.indicator (1 : ℝ × ℝ → ℝ) (x, y)) = 0 := by
        ext y
        have heq_vec : e.symm (x, y) = ![x, y] := by ext i; fin_cases i <;> rfl
        have hnot : (x, y) ∉ T := by rw [hT_eq, Set.mem_preimage, heq_vec]; exact hout x hx y
        simp [Set.indicator_of_notMem hnot]
      simp [hind_0]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

/-- Exact Euclidean volumes of the two simplices in `ex51Decomp`:
`tropVol (tconv ex51Simplex1) = 6`, `tropVol (tconv ex51Simplex2) = 7 / 2`, and
`tropVol (topTrunk (tconv ex51Vertices)) = 19 / 2`. -/
theorem ex51_simplex_tropVol :
    tropVol (tconv ex51Simplex1) = 6 ∧
      tropVol (tconv ex51Simplex2) = 7 / 2 ∧
      tropVol (topTrunk (tconv ex51Vertices)) = 19 / 2 := by
  classical
  have h1 : tropVol (tconv ex51Simplex1) = 6 := by
    rw [← tropVol_topTrunk_eq_tconv, tropVol_def, chart_topTrunk_ex51Simplex1_eq]
    have hS_meas : MeasurableSet {y : Fin 2 → ℝ | y 0 ∈ Set.Icc (-2) 1 ∧ y 1 ∈ Set.Icc 3 5} :=
      ((measurable_pi_apply 0) measurableSet_Icc).inter ((measurable_pi_apply 1) measurableSet_Icc)
    rw [volume_real_fin2_set_eq_integral hS_meas (by norm_num : (-2 : ℝ) ≤ 1) (C := 5)
      (lo := fun _ ↦ 3) (hi := fun _ ↦ 5)
      (fun y hy ↦ ⟨hy.1, abs_le.mpr ⟨by linarith [hy.2.1], hy.2.2⟩⟩)
      (fun _ _ ↦ by norm_num)
      (fun x hx y ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩)
      (fun x hx y h ↦ hx h.1)]
    simp; norm_num
  have h2 : tropVol (tconv ex51Simplex2) = 7 / 2 := by
    rw [← tropVol_topTrunk_eq_tconv, tropVol_def, chart_topTrunk_ex51Simplex2_eq]
    have hS_meas : MeasurableSet {y : Fin 2 → ℝ | y 0 ∈ Set.Icc 1 2 ∧ y 1 ∈ Set.Icc (y 0) 5} := by
      have heq : {y : Fin 2 → ℝ | y 0 ∈ Set.Icc 1 2 ∧ y 1 ∈ Set.Icc (y 0) 5} =
          ((fun y : Fin 2 → ℝ ↦ y 0) ⁻¹' Set.Icc 1 2) ∩
            {y : Fin 2 → ℝ | y 0 ≤ y 1} ∩ {y : Fin 2 → ℝ | y 1 ≤ 5} := by
        ext y; simp [Set.mem_Icc, and_assoc]
      rw [heq]
      exact (isClosed_Icc.preimage (continuous_apply 0)).measurableSet.inter
        (isClosed_le (continuous_apply 0) (continuous_apply 1)).measurableSet |>.inter
        (isClosed_le (continuous_apply 1) continuous_const).measurableSet
    rw [volume_real_fin2_set_eq_integral hS_meas (by norm_num : (1 : ℝ) ≤ 2) (C := 5)
      (lo := fun x ↦ x) (hi := fun _ ↦ 5)
      (fun y hy ↦ ⟨hy.1, abs_le.mpr ⟨by linarith [hy.1.1, hy.2.1], hy.2.2⟩⟩)
      (fun x hx ↦ hx.2.trans (by norm_num))
      (fun x hx y ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩)
      (fun x hx y h ↦ hx h.1)]
    have hsub : (∫ x in (1 : ℝ)..2, (5 - x)) =
        (∫ _ in (1 : ℝ)..2, (5 : ℝ)) - ∫ x in (1 : ℝ)..2, x :=
      intervalIntegral.integral_sub intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
    rw [hsub, intervalIntegral.integral_const, integral_id]
    norm_num
  have hsum := tropVol_topTrunk_eq_sum (d := 2) (by decide) ex51Decomp_isSimplexTrunkDecomposition
  have hne : ex51Simplex1 ≠ ex51Simplex2 := by
    intro heq
    have hmem : mkProj (![0, -2, 3] : Fin 3 → ℝ) ∈ ex51Simplex1 := by simp [ex51Simplex1]
    rw [heq] at hmem
    simp only [ex51Simplex2, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · have := congr_arg (fun z ↦ normVec z 2) h; simp at this
    · have := congr_arg (fun z ↦ normVec z 1) h; simp at this; norm_num at this
    · have := congr_arg (fun z ↦ normVec z 1) h; simp at this; norm_num at this
  rw [ex51Decomp, Finset.sum_pair hne, h1, h2] at hsum
  exact ⟨h1, h2, by linarith⟩

/-- Exact Euclidean volume proportions of `\label{ex:uni_samp1}`:
`12 / 19` and `7 / 19` (compare empirical sampling proportions `0.62` and `0.38`). -/
theorem ex51_proportions :
    tropVol (tconv ex51Simplex1) / tropVol (topTrunk (tconv ex51Vertices)) = 12 / 19 ∧
      tropVol (tconv ex51Simplex2) / tropVol (topTrunk (tconv ex51Vertices)) = 7 / 19 := by
  obtain ⟨h1, h2, htot⟩ := ex51_simplex_tropVol
  rw [h1, h2, htot]; constructor <;> norm_num

/-- Instantiation of `simplexMixtureMeasure_eq_uniformOnTopTrunk` on
`\label{ex:uni_samp1}`. -/
theorem ex51_simplexMixtureMeasure_eq :
    simplexMixtureMeasure ex51Vertices ex51Decomp =
      uniformMeasureOn 2 (topTrunk (tconv ex51Vertices)) :=
  simplexMixtureMeasure_eq_uniformOnTopTrunk (by decide) ex51Decomp_isSimplexTrunkDecomposition
    (by linarith [ex51_simplex_tropVol.2.2])

end Papers.arxiv_2303_02539
