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

This module formalizes the worked 4D tropical simplex trunk decomposition and exact Euclidean
volume proportions for `\label{ex:uni_samp2}` of
`main.tex` under standard Lean axioms, instantiating
`IsSimplexTrunkDecomposition` and `simplexMixtureMeasure_eq_uniformOnTopTrunk` from
`Papers.arxiv_2303_02539.UniformSamplingAndHAR`.

## Main declarations

* `Papers.arxiv_2303_02539.ex52Vertices`, `Papers.arxiv_2303_02539.ex52Simplex1`,
  `Papers.arxiv_2303_02539.ex52Simplex2`, `Papers.arxiv_2303_02539.ex52Decomp`
* `Papers.arxiv_2303_02539.ex52Decomp_isSimplexTrunkDecomposition`
* `Papers.arxiv_2303_02539.ex52_simplex_tropVol`,
  `Papers.arxiv_2303_02539.ex52_proportions`,
  `Papers.arxiv_2303_02539.ex52_simplexMixtureMeasure_eq`

## Source correspondence

* Section 5, `\label{alg:unisample}`: `ex52Vertices`, `ex52Simplex1`,
  `ex52Simplex2`, `ex52Decomp`, `ex52Decomp_isSimplexTrunkDecomposition`, `ex52_simplex_tropVol`,
  `ex52_proportions`, `ex52_simplexMixtureMeasure_eq`.

## Formalization Notes

None in this module. (The paper reports Monte Carlo sampling estimates `p_1 = 0.97` and
`p_2 = 0.03`, while `ex52_proportions` computes the exact Euclidean volume proportions
`376 / 403 ≈ 0.9330` and `27 / 403 ≈ 0.0670`.)
-/

@[expose] public section

namespace Papers.arxiv_2303_02539

open MeasureTheory Set
open scoped Function

/-- Vertex set of `\label{ex:uni_samp2}`:
`{(0,0,2,0), (0,0,0,0), (0,4,-10,0), (0,3,-3,5), (0,4,2,10)}` in `TropProjTorus 4`. -/
noncomputable def ex52Vertices : Finset (TropProjTorus 4) := by
  classical
  exact {mkProj ![0, 0, 2, 0], mkProj ![0, 0, 0, 0], mkProj ![0, 4, -10, 0],
    mkProj ![0, 3, -3, 5], mkProj ![0, 4, 2, 10]}

/-- First simplex `{(0,0,2,0), (0,0,0,0), (0,4,-10,0), (0,4,2,10)}` of `\label{ex:uni_samp2}`. -/
noncomputable def ex52Simplex1 : Finset (TropProjTorus 4) := by
  classical
  exact {mkProj ![0, 0, 2, 0], mkProj ![0, 0, 0, 0], mkProj ![0, 4, -10, 0],
    mkProj ![0, 4, 2, 10]}

/-- Second simplex `{(0,0,0,0), (0,4,-10,0), (0,3,-3,5), (0,4,2,10)}` of `\label{ex:uni_samp2}`. -/
noncomputable def ex52Simplex2 : Finset (TropProjTorus 4) := by
  classical
  exact {mkProj ![0, 0, 0, 0], mkProj ![0, 4, -10, 0], mkProj ![0, 3, -3, 5],
    mkProj ![0, 4, 2, 10]}

/-- Simplex trunk decomposition `Δ_P' = {P_Δ^1, P_Δ^2}` of `\label{ex:uni_samp2}`. -/
noncomputable def ex52Decomp : Finset (Finset (TropProjTorus 4)) := by
  classical exact {ex52Simplex1, ex52Simplex2}

private def ex52Mat1 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 0, 0], ![0, 0, 4, 4], ![2, 0, -10, 2], ![0, 0, 0, 10]]

private def ex52Mat2 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 0, 0], ![0, 4, 3, 4], ![0, -10, -3, 2], ![0, 0, 5, 10]]

private lemma ex52Simplex1_eq_image [DecidableEq (TropProjTorus 4)] :
    ex52Simplex1 = Finset.univ.image (fun i : Fin 4 ↦ mkProj (fun j ↦ ex52Mat1 j i)) := by
  ext y
  simp only [ex52Simplex1, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by congr 1; ext j; fin_cases j <;> rfl⟩
    · exact ⟨1, by congr 1; ext j; fin_cases j <;> rfl⟩
    · exact ⟨2, by congr 1; ext j; fin_cases j <;> rfl⟩
    · exact ⟨3, by congr 1; ext j; fin_cases j <;> rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · left; congr 1; ext j; fin_cases j <;> rfl
    · right; left; congr 1; ext j; fin_cases j <;> rfl
    · right; right; left; congr 1; ext j; fin_cases j <;> rfl
    · right; right; right; congr 1; ext j; fin_cases j <;> rfl

private lemma ex52Simplex2_eq_image [DecidableEq (TropProjTorus 4)] :
    ex52Simplex2 = Finset.univ.image (fun i : Fin 4 ↦ mkProj (fun j ↦ ex52Mat2 j i)) := by
  ext y
  simp only [ex52Simplex2, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by congr 1; ext j; fin_cases j <;> rfl⟩
    · exact ⟨1, by congr 1; ext j; fin_cases j <;> rfl⟩
    · exact ⟨2, by congr 1; ext j; fin_cases j <;> rfl⟩
    · exact ⟨3, by congr 1; ext j; fin_cases j <;> rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · left; congr 1; ext j; fin_cases j <;> rfl
    · right; left; congr 1; ext j; fin_cases j <;> rfl
    · right; right; left; congr 1; ext j; fin_cases j <;> rfl
    · right; right; right; congr 1; ext j; fin_cases j <;> rfl

private def ex52Perm1 : Equiv.Perm (Fin 4) :=
  ⟨![2, 0, 1, 3], ![1, 2, 0, 3], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩

private def ex52Perm2 : Equiv.Perm (Fin 4) :=
  ⟨![2, 1, 0, 3], ![2, 1, 0, 3], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩

private lemma ex52Mat1_hasUniqueTropDetPerm :
    HasUniqueTropDetPerm ex52Mat1 ex52Perm1 :=
  hasUniqueTropDetPerm_of_potential ![0, 1 / 2, 1 / 2, 1 / 2] fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [ex52Mat1, ex52Perm1] <;> norm_num

private lemma ex52Mat2_hasUniqueTropDetPerm :
    HasUniqueTropDetPerm ex52Mat2 ex52Perm2 :=
  hasUniqueTropDetPerm_of_potential ![0, 7 / 2, -1 / 2, 11 / 2] fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [ex52Mat2, ex52Perm2] <;> norm_num

private lemma chart_topTrunk_ex52Simplex1_eq :
    chartLinearEquiv 3 '' topTrunk (tconv ex52Simplex1) =
      {y : Fin 3 → ℝ | y 0 ∈ Set.Icc 0 4 ∧ y 1 ∈ Set.Icc 0 2 ∧
        y 2 ∈ Set.Icc 0 (min (y 0 + 6) (y 1 + 8))} := by
  classical
  have hσ := ex52Mat1_hasUniqueTropDetPerm
  rw [ex52Simplex1_eq_image, topTrunk_def, ← hStarTorusSet_eq_closure_interior_simplex hσ]
  ext y
  simp only [Set.mem_image, mem_hStarTorusSet_iff, Set.mem_ofPred_eq, Set.mem_Icc, le_min_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h10 := hx 1 0 (by decide); have h01 := hx 0 1 (by decide)
    have h20 := hx 2 0 (by decide); have h02 := hx 0 2 (by decide)
    have h30 := hx 3 0 (by decide); have h13 := hx 1 3 (by decide); have h23 := hx 2 3 (by decide)
    simp only [simplexWeightMatrix_apply, reorderedMatrix_apply, ex52Mat1, ex52Perm1,
      Equiv.symm_mk, Equiv.coe_fn_mk, Matrix.of_apply, Matrix.cons_val,
      normVec_zero_apply] at h10 h01 h20 h02 h30 h13 h23
    simp only [chartLinearEquiv_apply]
    change (0 ≤ normVec x 1 ∧ normVec x 1 ≤ 4) ∧
      (0 ≤ normVec x 2 ∧ normVec x 2 ≤ 2) ∧
      (0 ≤ normVec x 3 ∧ normVec x 3 ≤ normVec x 1 + 6 ∧ normVec x 3 ≤ normVec x 2 + 8)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith, by linarith⟩⟩
  · rintro ⟨⟨hy0a, hy0b⟩, ⟨hy1a, hy1b⟩, ⟨hy2a, hy2b1, hy2b2⟩⟩
    refine ⟨(chartLinearEquiv 3).symm y, fun i j hij ↦ ?_, (chartLinearEquiv 3).apply_symm_apply y⟩
    rw [chartLinearEquiv_symm_apply]
    have hc0 : (Fin.cons 0 y : Fin 4 → ℝ) 0 = 0 := rfl
    have hc1 : (Fin.cons 0 y : Fin 4 → ℝ) 1 = y 0 := rfl
    have hc2 : (Fin.cons 0 y : Fin 4 → ℝ) 2 = y 1 := rfl
    have hc3 : (Fin.cons 0 y : Fin 4 → ℝ) 3 = y 2 := rfl
    fin_cases i <;> fin_cases j <;>
      simp [simplexWeightMatrix_apply, reorderedMatrix_apply, ex52Mat1, ex52Perm1,
        normVec_mkProj_apply, hc0, hc1, hc2, hc3] at * <;>
      linarith

private lemma chart_topTrunk_ex52Simplex2_eq :
    chartLinearEquiv 3 '' topTrunk (tconv ex52Simplex2) =
      {y : Fin 3 → ℝ | y 0 ∈ Set.Icc 3 4 ∧ y 1 ∈ Set.Icc (-3) 0 ∧
        y 2 ∈ Set.Icc 5 (y 1 + 8)} := by
  classical
  have hσ := ex52Mat2_hasUniqueTropDetPerm
  rw [ex52Simplex2_eq_image, topTrunk_def, ← hStarTorusSet_eq_closure_interior_simplex hσ]
  ext y
  simp only [Set.mem_image, mem_hStarTorusSet_iff, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h10 := hx 1 0 (by decide); have h01 := hx 0 1 (by decide)
    have h20 := hx 2 0 (by decide); have h02 := hx 0 2 (by decide)
    have h30 := hx 3 0 (by decide); have h23 := hx 2 3 (by decide)
    simp only [simplexWeightMatrix_apply, reorderedMatrix_apply, ex52Mat2, ex52Perm2,
      Equiv.symm_mk, Equiv.coe_fn_mk, Matrix.of_apply, Matrix.cons_val,
      normVec_zero_apply] at h10 h01 h20 h02 h30 h23
    simp only [chartLinearEquiv_apply]
    change (3 ≤ normVec x 1 ∧ normVec x 1 ≤ 4) ∧
      (-3 ≤ normVec x 2 ∧ normVec x 2 ≤ 0) ∧
      (5 ≤ normVec x 3 ∧ normVec x 3 ≤ normVec x 2 + 8)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hy0a, hy0b⟩, ⟨hy1a, hy1b⟩, ⟨hy2a, hy2b⟩⟩
    refine ⟨(chartLinearEquiv 3).symm y, fun i j hij ↦ ?_, (chartLinearEquiv 3).apply_symm_apply y⟩
    rw [chartLinearEquiv_symm_apply]
    have hc0 : (Fin.cons 0 y : Fin 4 → ℝ) 0 = 0 := rfl
    have hc1 : (Fin.cons 0 y : Fin 4 → ℝ) 1 = y 0 := rfl
    have hc2 : (Fin.cons 0 y : Fin 4 → ℝ) 2 = y 1 := rfl
    have hc3 : (Fin.cons 0 y : Fin 4 → ℝ) 3 = y 2 := rfl
    fin_cases i <;> fin_cases j <;>
      simp [simplexWeightMatrix_apply, reorderedMatrix_apply, ex52Mat2, ex52Perm2,
        normVec_mkProj_apply, hc0, hc1, hc2, hc3] at * <;>
      linarith

private lemma mem_tconv_ex52Vertices_coords {x : TropProjTorus 4} (hx : x ∈ tconv ex52Vertices) :
    0 ≤ normVec x 1 ∧ normVec x 1 ≤ 4 ∧ normVec x 2 ≤ 2 ∧
      0 ≤ normVec x 3 ∧ normVec x 3 ≤ normVec x 1 + 6 ∧
      (normVec x 1 < 4 → -3 ≤ normVec x 2 ∧ normVec x 3 ≤ normVec x 2 + 8 ∧
        (normVec x 2 < 0 → 3 ≤ normVec x 1 ∧ 5 ≤ normVec x 3)) := by
  classical
  have hVne : ex52Vertices.Nonempty := by simp [ex52Vertices]
  obtain ⟨a, rfl⟩ := (mem_tconv_iff_exists_tropLinComb hVne).mp hx
  let c := tropLinComb ex52Vertices hVne a normVec
  let v0 : TropProjTorus 4 := mkProj ![0, 0, 2, 0]
  let v1 : TropProjTorus 4 := mkProj ![0, 0, 0, 0]
  let v2 : TropProjTorus 4 := mkProj ![0, 4, -10, 0]
  let v3 : TropProjTorus 4 := mkProj ![0, 3, -3, 5]
  let v4 : TropProjTorus 4 := mkProj ![0, 4, 2, 10]
  have hmem : ∀ v ∈ ex52Vertices, v = v0 ∨ v = v1 ∨ v = v2 ∨ v = v3 ∨ v = v4 := by
    intro v hv; simpa [ex52Vertices, v0, v1, v2, v3, v4] using hv
  have hv0 : v0 ∈ ex52Vertices := by simp [ex52Vertices, v0]
  have hv1 : v1 ∈ ex52Vertices := by simp [ex52Vertices, v1]
  have hv2 : v2 ∈ ex52Vertices := by simp [ex52Vertices, v2]
  have hv3 : v3 ∈ ex52Vertices := by simp [ex52Vertices, v3]
  have hv4 : v4 ∈ ex52Vertices := by simp [ex52Vertices, v4]
  have hc0_ge : ∀ v ∈ ex52Vertices, a v ≤ c 0 := fun v hv ↦ by
    have h := Finset.le_sup' (fun q ↦ a q + normVec q 0) hv
    rw [normVec_zero_apply, add_zero] at h; exact h
  have hc1_ge : ∀ v ∈ ex52Vertices, a v + normVec v 1 ≤ c 1 := fun v hv ↦
    Finset.le_sup' (fun q ↦ a q + normVec q 1) hv
  have hc2_ge : ∀ v ∈ ex52Vertices, a v + normVec v 2 ≤ c 2 := fun v hv ↦
    Finset.le_sup' (fun q ↦ a q + normVec q 2) hv
  have hc3_ge : ∀ v ∈ ex52Vertices, a v + normVec v 3 ≤ c 3 := fun v hv ↦
    Finset.le_sup' (fun q ↦ a q + normVec q 3) hv
  have hc1_le : c 1 ≤ c 0 + 4 := (Finset.sup'_le_iff hVne _).mpr fun v hv ↦ by
    have hav := hc0_ge v hv
    rcases hmem v hv with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [v0, v1, v2, v3, v4, normVec_mkProj_apply, Matrix.cons_val]; norm_num; linarith)
  have hc2_le : c 2 ≤ c 0 + 2 := (Finset.sup'_le_iff hVne _).mpr fun v hv ↦ by
    have hav := hc0_ge v hv
    rcases hmem v hv with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [v0, v1, v2, v3, v4, normVec_mkProj_apply, Matrix.cons_val]; norm_num; linarith)
  have hc3_le1 : c 3 ≤ c 1 + 6 := (Finset.sup'_le_iff hVne _).mpr fun v hv ↦ by
    have hav := hc1_ge v hv
    rcases hmem v hv with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [v0, v1, v2, v3, v4, normVec_mkProj_apply, Matrix.cons_val] at hav ⊢;
        norm_num at hav ⊢; linarith)
  obtain ⟨w, hw, hmax0⟩ := Finset.exists_mem_eq_sup' hVne (fun q ↦ a q + normVec q 0)
  have hc0 : c 0 = a w := by
    change ex52Vertices.sup' hVne (fun q ↦ a q + normVec q 0) = a w; simpa using hmax0
  have h1w := hc1_ge w hw
  have h2w := hc2_ge w hw
  have h3w := hc3_ge w hw
  have h_lt4_c2 : c 1 - c 0 < 4 → -3 ≤ c 2 - c 0 := fun hlt ↦ by
    rcases hmem w hw with rfl | rfl | rfl | rfl | rfl
    · simp only [v0, normVec_mkProj_apply, Matrix.cons_val] at h2w; linarith
    · simp only [v1, normVec_mkProj_apply, Matrix.cons_val] at h2w; linarith
    · have := hc1_ge v2 hv2; simp only [v2, normVec_mkProj_apply, Matrix.cons_val] at this; linarith
    · simp only [v3, normVec_mkProj_apply, Matrix.cons_val] at h2w; linarith
    · simp only [v4, normVec_mkProj_apply, Matrix.cons_val] at h2w; linarith
  have h_lt4_c3 : c 1 - c 0 < 4 → c 3 ≤ c 2 + 8 := fun hlt ↦ by
    have ha2 := hc0_ge v2 hv2
    have hm3 := h_lt4_c2 hlt
    exact (Finset.sup'_le_iff hVne _).mpr fun v hv ↦ by
      have hav2 := hc2_ge v hv
      rcases hmem v hv with rfl | rfl | rfl | rfl | rfl
      · simp only [v0, normVec_mkProj_apply, Matrix.cons_val] at hav2 ⊢; linarith
      · simp only [v1, normVec_mkProj_apply, Matrix.cons_val] at hav2 ⊢; linarith
      · simp only [v2, normVec_mkProj_apply, Matrix.cons_val]; linarith
      · simp only [v3, normVec_mkProj_apply, Matrix.cons_val] at hav2 ⊢; linarith
      · simp only [v4, normVec_mkProj_apply, Matrix.cons_val] at hav2 ⊢; linarith
  change 0 ≤ c 1 - c 0 ∧ c 1 - c 0 ≤ 4 ∧ c 2 - c 0 ≤ 2 ∧
    0 ≤ c 3 - c 0 ∧ c 3 - c 0 ≤ (c 1 - c 0) + 6 ∧
    (c 1 - c 0 < 4 → -3 ≤ c 2 - c 0 ∧ c 3 - c 0 ≤ (c 2 - c 0) + 8 ∧
      (c 2 - c 0 < 0 → 3 ≤ c 1 - c 0 ∧ 5 ≤ c 3 - c 0))
  refine ⟨?_, by linarith, by linarith, ?_, by linarith, fun hlt4 ↦
    ⟨h_lt4_c2 hlt4, by linarith [h_lt4_c3 hlt4], fun hneg ↦ ?_⟩⟩
  · rcases hmem w hw with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [v0, v1, v2, v3, v4, normVec_mkProj_apply, Matrix.cons_val] at h1w; linarith)
  · rcases hmem w hw with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [v0, v1, v2, v3, v4, normVec_mkProj_apply, Matrix.cons_val] at h3w; linarith)
  · rcases hmem w hw with rfl | rfl | rfl | rfl | rfl
    · simp only [v0, normVec_mkProj_apply, Matrix.cons_val] at h2w; linarith
    · simp only [v1, normVec_mkProj_apply, Matrix.cons_val] at h2w; linarith
    · simp only [v2, normVec_mkProj_apply, Matrix.cons_val] at h1w; linarith
    · simp only [v3, normVec_mkProj_apply, Matrix.cons_val] at h1w h3w
      exact ⟨by linarith, by linarith⟩
    · simp only [v4, normVec_mkProj_apply, Matrix.cons_val] at h2w; linarith

/-- `ex52Decomp` is a genuine simplex trunk decomposition of `tconv ex52Vertices`. -/
theorem ex52Decomp_isSimplexTrunkDecomposition :
    IsSimplexTrunkDecomposition ex52Vertices ex52Decomp := by
  classical
  have hc1 : ex52Simplex1.card = 4 := by
    have hinj : Function.Injective (fun i : Fin 4 ↦ mkProj (fun j ↦ ex52Mat1 j i)) := by
      intro a b hab
      have h1 := congr_arg (fun z ↦ normVec z 1) hab
      have h2 := congr_arg (fun z ↦ normVec z 2) hab
      have h3 := congr_arg (fun z ↦ normVec z 3) hab
      fin_cases a <;> fin_cases b <;>
        simp only [ex52Mat1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, normVec_mkProj_apply] at h1 h2 h3
      · rfl
      · norm_num at h2
      · norm_num at h1
      · norm_num at h1
      · norm_num at h2
      · rfl
      · norm_num at h1
      · norm_num at h1
      · norm_num at h1
      · norm_num at h1
      · rfl
      · norm_num at h2
      · norm_num at h1
      · norm_num at h1
      · norm_num at h2
      · rfl
    rw [ex52Simplex1_eq_image, Finset.card_image_of_injective _ hinj]; simp
  have hc2 : ex52Simplex2.card = 4 := by
    have hinj : Function.Injective (fun i : Fin 4 ↦ mkProj (fun j ↦ ex52Mat2 j i)) := by
      intro a b hab
      have h1 := congr_arg (fun z ↦ normVec z 1) hab
      have h2 := congr_arg (fun z ↦ normVec z 2) hab
      have h3 := congr_arg (fun z ↦ normVec z 3) hab
      fin_cases a <;> fin_cases b <;>
        simp only [ex52Mat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, normVec_mkProj_apply] at h1 h2 h3
      · rfl
      · norm_num at h1
      · norm_num at h1
      · norm_num at h1
      · norm_num at h1
      · rfl
      · norm_num at h1
      · norm_num at h2
      · norm_num at h1
      · norm_num at h1
      · rfl
      · norm_num at h1
      · norm_num at h1
      · norm_num at h2
      · norm_num at h1
      · rfl
    rw [ex52Simplex2_eq_image, Finset.card_image_of_injective _ hinj]; simp
  have hsub1 : ex52Simplex1 ⊆ ex52Vertices := by
    intro v hv; simp only [ex52Simplex1, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [ex52Vertices]
  have hsub2 : ex52Simplex2 ⊆ ex52Vertices := by
    intro v hv; simp only [ex52Simplex2, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [ex52Vertices]
  have hT1_top : topTrunk (tconv ex52Simplex1) ⊆ tconv ex52Simplex1 :=
    closure_minimal interior_subset (isClosed_tconv _)
  have hT2_top : topTrunk (tconv ex52Simplex2) ⊆ tconv ex52Simplex2 :=
    closure_minimal interior_subset (isClosed_tconv _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S hS
    simp only [ex52Decomp, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · exact Finset.mem_powersetCard.mpr ⟨hsub1, hc1⟩
    · exact Finset.mem_powersetCard.mpr ⟨hsub2, hc2⟩
  · let φ := chartContinuousLinearEquiv 3
    let H4 : Set (TropProjTorus 4) := {x | normVec x 1 = 4}
    have hH4_nd : IsNowhereDense (φ '' H4) := by
      have hcl : IsClosed H4 := isClosed_eq ((continuous_apply 1).comp continuous_normVec)
        continuous_const
      refine isNowhereDense_of_finrank_lt hcl ?_
      let L : TropProjTorus 4 →ₗ[ℝ] ℝ := (LinearMap.proj 0).comp (chartLinearEquiv 3).toLinearMap
      have hdir : vectorSpan ℝ H4 ≤ LinearMap.ker L := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        have hvsub : (fun x1 x2 : TropProjTorus 4 ↦ x1 -ᵥ x2) a b = a - b := rfl
        rw [hvsub, map_sub]
        have ha' : normVec a 1 = 4 := ha
        have hb' : normVec b 1 = 4 := hb
        simp [L, ha', hb']
      have hfin : FiniteDimensional ℝ (TropProjTorus 4) := finiteDimensional_tropProjTorus
      have hrk := LinearMap.finrank_range_add_finrank_ker L
      have hr : 1 ≤ Module.finrank ℝ (LinearMap.range L) := by
        rw [Nat.succ_le_iff, Module.finrank_pos_iff]
        have h1_mem : (1 : ℝ) ∈ LinearMap.range L :=
          ⟨(chartLinearEquiv 3).symm (Pi.single 0 1), by simp [L]⟩
        exact ⟨⟨1, h1_mem⟩, 0, fun heq ↦ one_ne_zero (congrArg Subtype.val heq)⟩
      rw [finrank_tropProjTorus 4] at hrk
      have hker : Module.finrank ℝ (LinearMap.ker L) < 3 := by omega
      exact (Submodule.finrank_mono hdir).trans_lt hker
    have hH4_int : interior H4 = ∅ := by
      have him : φ '' interior H4 = interior (φ '' H4) := by
        change φ.toHomeomorph '' interior H4 = interior (φ.toHomeomorph '' H4)
        exact φ.toHomeomorph.image_interior H4
      have hcl_im : IsClosed (φ '' H4) := by
        change IsClosed (φ.toHomeomorph '' H4)
        exact (φ.toHomeomorph.isClosed_image).mpr
          (isClosed_eq ((continuous_apply 1).comp continuous_normVec) continuous_const)
      rw [hcl_im.isNowhereDense_iff.mp hH4_nd] at him
      exact Set.image_eq_empty.mp him
    have hdiff_sub : interior (tconv ex52Vertices) \ H4 ⊆
        topTrunk (tconv ex52Simplex1) ∪ topTrunk (tconv ex52Simplex2) := by
      rintro x ⟨hx_int, hx_nH4⟩
      obtain ⟨hx1a, hx1b, hx2b, hx3a, hx3b1, hlt4⟩ :=
        mem_tconv_ex52Vertices_coords (interior_subset hx_int)
      have hne4 : normVec x 1 ≠ 4 := fun h ↦ hx_nH4 h
      obtain ⟨hx2a, hx3b2, hneg⟩ := hlt4 (lt_of_le_of_ne hx1b hne4)
      let y : Fin 3 → ℝ := chartLinearEquiv 3 x
      by_cases hnonneg : 0 ≤ normVec x 2
      · left
        have him : y ∈ chartLinearEquiv 3 '' topTrunk (tconv ex52Simplex1) := by
          rw [chart_topTrunk_ex52Simplex1_eq]
          exact ⟨⟨by simp [y]; linarith, by simp [y]; linarith⟩,
            ⟨by simp [y]; linarith, by simp [y]; linarith⟩,
            ⟨by simp [y]; linarith, le_min (by simp [y]; linarith) (by simp [y]; linarith)⟩⟩
        obtain ⟨x', hx', hxx'⟩ := him
        rwa [← (chartLinearEquiv 3).injective hxx']
      · right
        obtain ⟨hy1, hy3⟩ := hneg (lt_of_not_ge hnonneg)
        have him : y ∈ chartLinearEquiv 3 '' topTrunk (tconv ex52Simplex2) := by
          rw [chart_topTrunk_ex52Simplex2_eq]
          exact ⟨⟨by simp [y]; linarith, by simp [y]; linarith⟩,
            ⟨by simp [y]; linarith, by simp [y]; linarith⟩,
            ⟨by simp [y]; linarith, by simp [y]; linarith⟩⟩
        obtain ⟨x', hx', hxx'⟩ := him
        rwa [← (chartLinearEquiv 3).injective hxx']
    have hcl_u : IsClosed (topTrunk (tconv ex52Simplex1) ∪ topTrunk (tconv ex52Simplex2)) :=
      (isClosed_closure : IsClosed _).union isClosed_closure
    have hint_sub : interior (tconv ex52Vertices) ⊆
        topTrunk (tconv ex52Simplex1) ∪ topTrunk (tconv ex52Simplex2) := by
      intro x hx
      have hx_cl : x ∈ closure (interior (tconv ex52Vertices) \ H4) := by
        rw [mem_closure_iff]
        intro U hU hxU
        by_contra hem
        have hsubH4 : U ∩ interior (tconv ex52Vertices) ⊆ H4 := by
          intro z hz; by_contra hzn; exact hem ⟨z, hz.1, hz.2, hzn⟩
        have hsub_int : U ∩ interior (tconv ex52Vertices) ⊆ interior H4 :=
          interior_maximal hsubH4 (hU.inter isOpen_interior)
        rw [hH4_int, Set.subset_empty_iff, Set.eq_empty_iff_forall_notMem] at hsub_int
        exact hsub_int x ⟨hxU, hx⟩
      exact (closure_minimal hdiff_sub hcl_u) hx_cl
    intro x hx
    rcases closure_minimal hint_sub hcl_u hx with hx1 | hx2
    · exact Set.mem_iUnion₂.mpr ⟨ex52Simplex1, by simp [ex52Decomp], hT1_top hx1⟩
    · exact Set.mem_iUnion₂.mpr ⟨ex52Simplex2, by simp [ex52Decomp], hT2_top hx2⟩
  · refine Set.iUnion₂_subset fun S hS ↦ ?_
    simp only [ex52Decomp, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · exact tconv_mono hsub1
    · exact tconv_mono hsub2
  · intro S₁ hS₁ S₂ hS₂ hne
    have h12 : tropDim (tconv ex52Simplex1 ∩ tconv ex52Simplex2) ≤ 2 := by
      let proj : Fin 3 → TropProjTorus 4 →ₗ[ℝ] ℝ := fun i ↦
        (LinearMap.proj i).comp (chartLinearEquiv 3).toLinearMap
      let f : Fin 3 → TropProjTorus 4 →ₗ[ℝ] ℝ :=
        ![proj 1, proj 0, proj 2 - proj 1]
      let c : Fin 3 → ℝ := ![0, 4, 8]
      have hf_ne : ∀ i ∈ (Finset.univ : Finset (Fin 3)), f i ≠ 0 := by
        intro i _ h0
        fin_cases i
        · have hv := LinearMap.congr_fun h0 ((chartLinearEquiv 3).symm (Pi.single 1 1))
          have hs0 : (Fin.cons 0 (Pi.single 1 1) : Fin 4 → ℝ) 2 = 1 := rfl
          simp [f, proj, normVec_mkProj_apply, hs0] at hv
        · have hv := LinearMap.congr_fun h0 ((chartLinearEquiv 3).symm (Pi.single 0 1))
          have hs0 : (Fin.cons 0 (Pi.single 0 1) : Fin 4 → ℝ) 1 = 1 := rfl
          simp [f, proj, normVec_mkProj_apply, hs0] at hv
        · have hv := LinearMap.congr_fun h0 ((chartLinearEquiv 3).symm (Pi.single 2 1))
          have hs2 : (Fin.cons 0 (Pi.single 2 1) : Fin 4 → ℝ) 2 = 0 := rfl
          have hs3 : (Fin.cons 0 (Pi.single 2 1) : Fin 4 → ℝ) 3 = 1 := rfl
          simp [f, proj, normVec_mkProj_apply, hs2, hs3] at hv
      have hsub_union : tconv ex52Simplex1 ∩ tconv ex52Simplex2 ⊆
          ⋃ i ∈ (Finset.univ : Finset (Fin 3)), {x : TropProjTorus 4 | f i x = c i} := by
        intro x ⟨hx1, hx2⟩
        rcases lt_trichotomy (normVec x 2) 0 with hneg | hzero | hpos
        · refine Set.mem_iUnion₂.mpr ⟨1, Finset.mem_univ 1, ?_⟩
          have hV1 : ex52Simplex1.Nonempty := by simp [ex52Simplex1]
          obtain ⟨a, ha_eq⟩ := (mem_tconv_iff_exists_tropLinComb hV1).mp hx1
          let ca := tropLinComb ex52Simplex1 hV1 a normVec
          have ha_le : ∀ v ∈ ex52Simplex1, a v ≤ ca 0 := fun v hv ↦ by
            have h := Finset.le_sup' (fun q ↦ a q + normVec q 0) hv
            rw [normVec_zero_apply, add_zero] at h; exact h
          have hc1_le : ca 1 ≤ ca 0 + 4 := (Finset.sup'_le_iff hV1 _).mpr fun v hv ↦ by
            have hav := ha_le v hv
            simp only [ex52Simplex1, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl <;>
              (simp only [normVec_mkProj_apply, Matrix.cons_val]; norm_num; linarith)
          obtain ⟨w, hw, hmax0⟩ := Finset.exists_mem_eq_sup' hV1 (fun q ↦ a q + normVec q 0)
          have h0_eq : ca 0 = a w := by
            change ex52Simplex1.sup' hV1 (fun q ↦ a q + normVec q 0) = a w; simpa using hmax0
          have h1w : a w + normVec w 1 ≤ ca 1 := Finset.le_sup' (fun q ↦ a q + normVec q 1) hw
          have h2w : a w + normVec w 2 ≤ ca 2 := Finset.le_sup' (fun q ↦ a q + normVec q 2) hw
          have hx1_eq : normVec x 1 = ca 1 - ca 0 := by rw [ha_eq]; rfl
          have hx2_eq : normVec x 2 = ca 2 - ca 0 := by rw [ha_eq]; rfl
          change f 1 x = 4
          have hf1 : f 1 x = normVec x 1 := by simp [f, proj]
          simp only [ex52Simplex1, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl
          · simp only [normVec_mkProj_apply, Matrix.cons_val] at h2w; norm_num at h2w; linarith
          · simp only [normVec_mkProj_apply, Matrix.cons_val] at h2w; norm_num at h2w; linarith
          · simp only [normVec_mkProj_apply, Matrix.cons_val] at h1w; norm_num at h1w; linarith
          · simp only [normVec_mkProj_apply, Matrix.cons_val] at h2w; norm_num at h2w; linarith
        · refine Set.mem_iUnion₂.mpr ⟨0, Finset.mem_univ 0, ?_⟩
          simpa [f, proj, c] using hzero
        · have hV2 : ex52Simplex2.Nonempty := by simp [ex52Simplex2]
          obtain ⟨b, hb_eq⟩ := (mem_tconv_iff_exists_tropLinComb hV2).mp hx2
          let cb := tropLinComb ex52Simplex2 hV2 b normVec
          have hb_le : ∀ v ∈ ex52Simplex2, b v ≤ cb 0 := fun v hv ↦ by
            have h := Finset.le_sup' (fun q ↦ b q + normVec q 0) hv
            rw [normVec_zero_apply, add_zero] at h; exact h
          have hc1_le : cb 1 ≤ cb 0 + 4 := (Finset.sup'_le_iff hV2 _).mpr fun v hv ↦ by
            have hbv := hb_le v hv
            simp only [ex52Simplex2, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl <;>
              (simp only [normVec_mkProj_apply, Matrix.cons_val]; norm_num; linarith)
          obtain ⟨w, hw, hmax2⟩ := Finset.exists_mem_eq_sup' hV2 (fun q ↦ b q + normVec q 2)
          have h2_eq : cb 2 = b w + normVec w 2 := hmax2
          have h3w : b w + normVec w 3 ≤ cb 3 := Finset.le_sup' (fun q ↦ b q + normVec q 3) hw
          have hc3_le : cb 3 ≤ cb 2 + 8 := by
            have hV1 : ex52Simplex1.Nonempty := by simp [ex52Simplex1]
            obtain ⟨a, ha_eq⟩ := (mem_tconv_iff_exists_tropLinComb hV1).mp hx1
            let ca := tropLinComb ex52Simplex1 hV1 a normVec
            have hca2_ge : ∀ v ∈ ex52Simplex1, a v + normVec v 2 ≤ ca 2 := fun v hv ↦
              Finset.le_sup' (fun q ↦ a q + normVec q 2) hv
            have hc3_le' : ca 3 ≤ ca 2 + 8 := (Finset.sup'_le_iff hV1 _).mpr fun v hv ↦ by
              have hav := hca2_ge v hv
              simp only [ex52Simplex1, Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl | rfl
              · simp only [normVec_mkProj_apply, Matrix.cons_val] at hav ⊢; linarith
              · simp only [normVec_mkProj_apply, Matrix.cons_val] at hav ⊢; linarith
              · have ha0 :
                    a (mkProj ![0, 4, -10, 0]) + normVec (mkProj ![0, 4, -10, 0]) 0 ≤ ca 0 :=
                  Finset.le_sup' (fun q ↦ a q + normVec q 0)
                    (show mkProj ![0, 4, -10, 0] ∈ ex52Simplex1 by simp [ex52Simplex1])
                have ha2_eq : normVec x 2 = ca 2 - ca 0 := by rw [ha_eq]; rfl
                have hpos' : 0 < ca 2 - ca 0 := by rwa [← ha2_eq]
                simp only [normVec_mkProj_apply, Matrix.cons_val] at ha0 ⊢; linarith
              · simp only [normVec_mkProj_apply, Matrix.cons_val] at hav ⊢; linarith
            have hdiff_eq : normVec x 3 - normVec x 2 = ca 3 - ca 2 := by
              have h3 : normVec x 3 = ca 3 - ca 0 := by rw [ha_eq]; rfl
              have h2 : normVec x 2 = ca 2 - ca 0 := by rw [ha_eq]; rfl
              linarith
            have hdiff_eq' : normVec x 3 - normVec x 2 = cb 3 - cb 2 := by
              have h3 : normVec x 3 = cb 3 - cb 0 := by rw [hb_eq]; rfl
              have h2 : normVec x 2 = cb 2 - cb 0 := by rw [hb_eq]; rfl
              linarith
            linarith
          have hx2_eq : normVec x 2 = cb 2 - cb 0 := by rw [hb_eq]; rfl
          have hx3_eq : normVec x 3 = cb 3 - cb 0 := by rw [hb_eq]; rfl
          have hf2 : f 2 x = normVec x 3 - normVec x 2 := by simp [f, proj]
          have hv1_mem : mkProj (![0, 0, 0, 0] : Fin 4 → ℝ) ∈ ex52Simplex2 := by
            simp [ex52Simplex2]
          have hv2_mem : mkProj (![0, 4, -10, 0] : Fin 4 → ℝ) ∈ ex52Simplex2 := by
            simp [ex52Simplex2]
          have hv3_mem : mkProj (![0, 3, -3, 5] : Fin 4 → ℝ) ∈ ex52Simplex2 := by
            simp [ex52Simplex2]
          simp only [ex52Simplex2, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl
          · exfalso
            have hbw := hb_le _ hv1_mem
            simp only [normVec_mkProj_apply, Matrix.cons_val] at h2_eq
            linarith
          · exfalso
            have hbw := hb_le _ hv2_mem
            simp only [normVec_mkProj_apply, Matrix.cons_val] at h2_eq
            linarith
          · exfalso
            have hbw := hb_le _ hv3_mem
            simp only [normVec_mkProj_apply, Matrix.cons_val] at h2_eq
            linarith
          · refine Set.mem_iUnion₂.mpr ⟨2, Finset.mem_univ 2, ?_⟩
            simp only [normVec_mkProj_apply, Matrix.cons_val] at h2_eq h3w
            change f 2 x = 8; linarith
      exact tropDim_le_of_subset_biUnion_hyperplane Finset.univ f c hf_ne hsub_union
    simp only [ex52Decomp, Finset.mem_insert, Finset.mem_singleton] at hS₁ hS₂
    rcases hS₁ with rfl | rfl <;> rcases hS₂ with rfl | rfl
    · exact absurd rfl hne
    · exact h12
    · rw [Set.inter_comm]; exact h12
    · exact absurd rfl hne

private lemma volume_real_fin3_set_eq_integral {S : Set (Fin 3 → ℝ)}
    (hS_meas : MeasurableSet S) {a b c d M : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hS_sub : S ⊆ {y | y 0 ∈ Set.Icc a b ∧ y 1 ∈ Set.Icc c d ∧ |y 2| ≤ M})
    {lo hi : ℝ → ℝ → ℝ} (hlo_le_hi : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, lo x y ≤ hi x y)
    (hsec : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, ∀ z : ℝ,
      ![x, y, z] ∈ S ↔ z ∈ Set.Icc (lo x y) (hi x y))
    (hout : ∀ x y z : ℝ, (x ∉ Set.Icc a b ∨ y ∉ Set.Icc c d) → ![x, y, z] ∉ S) :
    (volume.real S) = ∫ y in c..d, ∫ x in a..b, (hi x y - lo x y) := by
  let p0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
    p0.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) p1)
  have he_apply : ∀ v : Fin 3 → ℝ, e v = (v 0, v 1, v 2) := fun _ ↦ rfl
  have hpres0 : MeasurePreserving p0 volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have hpres1 : MeasurePreserving p1 volume volume := volume_preserving_finTwoArrow ℝ
  have hpres_id_p1 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) p1) volume volume :=
    (MeasurePreserving.id volume).prod hpres1
  have hpres : MeasurePreserving e volume volume := hpres_id_p1.comp hpres0
  let T : Set (ℝ × ℝ × ℝ) := e '' S
  have hT_eq : T = e.symm ⁻¹' S := by
    ext q; simp only [T, Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨z, hz, hzq⟩ ↦ by rw [← hzq, e.symm_apply_apply]; exact hz,
      fun hq ↦ ⟨e.symm q, hq, e.apply_symm_apply q⟩⟩
  have hvol_eq : volume S = volume T := by
    rw [hT_eq, ← hpres.symm.map_eq, Measure.map_apply e.symm.measurable hS_meas]
  have hT_meas : MeasurableSet T := hT_eq ▸ hS_meas.preimage e.symm.measurable
  have hT_sub : T ⊆ Set.Icc a b ×ˢ (Set.Icc c d ×ˢ Set.Icc (-M) M) := by
    rintro ⟨x, y, z⟩ ⟨v, hv, hve⟩
    have hv' := hS_sub hv
    rw [he_apply v] at hve
    obtain ⟨rfl, h2⟩ := Prod.mk.inj hve
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    exact ⟨hv'.1, hv'.2.1, abs_le.mp hv'.2.2⟩
  have hT_fin : volume T < ⊤ :=
    (measure_mono hT_sub).trans_lt
      ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).measure_lt_top)
  have hInt_ind : Integrable (T.indicator (1 : ℝ × ℝ × ℝ → ℝ)) volume :=
    (integrableOn_const hT_fin.ne).integrable_indicator hT_meas
  let f2 : ℝ × ℝ → ℝ := fun p ↦ ∫ z : ℝ, T.indicator (1 : ℝ × ℝ × ℝ → ℝ) (p.1, p.2, z)
  have hesymm' : ∀ x y z : ℝ, e.symm (x, y, z) = ![x, y, z] := fun x y z ↦ by
    apply e.injective
    rw [e.apply_symm_apply, he_apply]
    rfl
  have hf2_eq : ∀ p : ℝ × ℝ,
      f2 p = if p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc c d then hi p.1 p.2 - lo p.1 p.2 else 0 := by
    rintro ⟨x, y⟩
    dsimp [f2]
    by_cases hxy : x ∈ Set.Icc a b ∧ y ∈ Set.Icc c d
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxy h)]
      have hsec_eq : {z : ℝ | (x, y, z) ∈ T} = Set.Icc (lo x y) (hi x y) := by
        ext z; rw [Set.mem_ofPred_eq, hT_eq, Set.mem_preimage, hesymm' x y z]
        exact hsec x hxy.1 y hxy.2 z
      have hind_eq : (fun z : ℝ ↦ T.indicator (1 : ℝ × ℝ × ℝ → ℝ) (x, y, z)) =
          (Set.Icc (lo x y) (hi x y)).indicator (1 : ℝ → ℝ) := by
        ext z
        by_cases hz : z ∈ Set.Icc (lo x y) (hi x y)
        · have hz' : (x, y, z) ∈ T := by change z ∈ {z : ℝ | (x, y, z) ∈ T}; rwa [hsec_eq]
          simp [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
        · have hz' : (x, y, z) ∉ T := fun h ↦ hz (hsec_eq ▸ h)
          simp [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']
      rw [hind_eq, integral_indicator_one measurableSet_Icc, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (hlo_le_hi x hxy.1 y hxy.2))]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxy)]
      have hnot : ∀ z : ℝ, (x, y, z) ∉ T := fun z hz ↦ by
        rw [hT_eq, Set.mem_preimage, hesymm' x y z] at hz
        exact hout x y z (not_and_or.mp hxy) hz
      have hind_0 : (fun z : ℝ ↦ T.indicator (1 : ℝ × ℝ × ℝ → ℝ) (x, y, z)) = 0 := by
        ext z; simp [Set.indicator_of_notMem (hnot z)]
      simp [hind_0]
  have hpres_assoc : MeasurePreserving (MeasurableEquiv.prodAssoc :
      ((ℝ × ℝ) × ℝ) ≃ᵐ (ℝ × ℝ × ℝ)) volume volume :=
    volume_preserving_prodAssoc
  let T' : Set ((ℝ × ℝ) × ℝ) := MeasurableEquiv.prodAssoc ⁻¹' T
  have hT'_meas : MeasurableSet T' := hT_meas.preimage MeasurableEquiv.prodAssoc.measurable
  have hvol_T' : volume T = volume T' :=
    (hpres_assoc.measure_preimage hT_meas.nullMeasurableSet).symm
  have hInt_ind' : Integrable (T'.indicator (1 : (ℝ × ℝ) × ℝ → ℝ))
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    have heq : T'.indicator (1 : (ℝ × ℝ) × ℝ → ℝ) =
        (T.indicator (1 : ℝ × ℝ × ℝ → ℝ)) ∘ MeasurableEquiv.prodAssoc := by
      ext ⟨⟨x, y⟩, z⟩
      rfl
    rw [heq]
    exact (hpres_assoc.integrable_comp_emb
      MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hInt_ind
  have hInt_f2 : Integrable f2 (volume.prod volume) := by
    have hf2_eq' : f2 = fun p : ℝ × ℝ ↦ ∫ z : ℝ, T'.indicator (1 : (ℝ × ℝ) × ℝ → ℝ) (p, z) := by
      ext ⟨x, y⟩; rfl
    rw [hf2_eq', ← Measure.volume_eq_prod ℝ ℝ]
    exact hInt_ind'.integral_prod_left
  rw [Measure.real_def, hvol_eq, hvol_T', ← Measure.real_def, ← integral_indicator_one hT'_meas,
    Measure.volume_eq_prod (ℝ × ℝ) ℝ, integral_prod _ hInt_ind']
  have hprod_eq : (∫ p : ℝ × ℝ,
      (∫ z : ℝ, T'.indicator (1 : (ℝ × ℝ) × ℝ → ℝ) (p, z)) ∂(volume : Measure (ℝ × ℝ))) =
      ∫ p : ℝ × ℝ, f2 p ∂(volume.prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ]; rfl
  rw [hprod_eq, integral_prod_symm _ hInt_f2]
  have houter : (fun y : ℝ ↦ ∫ x : ℝ, f2 (x, y)) =
      (Set.Icc c d).indicator (fun y ↦ ∫ x in a..b, (hi x y - lo x y)) := by
    ext y
    by_cases hy : y ∈ Set.Icc c d
    · rw [Set.indicator_of_mem hy]
      have hrow : (fun x : ℝ ↦ f2 (x, y)) = (Set.Icc a b).indicator (fun x ↦ hi x y - lo x y) := by
        ext x; rw [hf2_eq (x, y)]
        by_cases hx : x ∈ Set.Icc a b
        · simp [hx, hy]
        · simp [hx]
      rw [hrow, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab]
    · rw [Set.indicator_of_notMem hy]
      have hrow : (fun x : ℝ ↦ f2 (x, y)) = 0 := by
        ext x; rw [hf2_eq (x, y)]; simp [hy]
      simp [hrow]
  rw [houter, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hcd]

/-- Exact Euclidean volumes of the two simplices in `ex52Decomp`:
`tropVol (tconv ex52Simplex1) = 188 / 3`, `tropVol (tconv ex52Simplex2) = 9 / 2`, and
`tropVol (topTrunk (tconv ex52Vertices)) = 403 / 6`. -/
theorem ex52_simplex_tropVol :
    tropVol (tconv ex52Simplex1) = 188 / 3 ∧
      tropVol (tconv ex52Simplex2) = 9 / 2 ∧
      tropVol (topTrunk (tconv ex52Vertices)) = 403 / 6 := by
  classical
  have h1 : tropVol (tconv ex52Simplex1) = 188 / 3 := by
    rw [← tropVol_topTrunk_eq_tconv, tropVol_def, chart_topTrunk_ex52Simplex1_eq]
    have hS_meas : MeasurableSet
        {y : Fin 3 → ℝ | y 0 ∈ Set.Icc 0 4 ∧ y 1 ∈ Set.Icc 0 2 ∧
          y 2 ∈ Set.Icc 0 (min (y 0 + 6) (y 1 + 8))} := by
      have heq : {y : Fin 3 → ℝ | y 0 ∈ Set.Icc 0 4 ∧ y 1 ∈ Set.Icc 0 2 ∧
            y 2 ∈ Set.Icc 0 (min (y 0 + 6) (y 1 + 8))} =
          ((fun y : Fin 3 → ℝ ↦ y 0) ⁻¹' Set.Icc 0 4) ∩
            ((fun y : Fin 3 → ℝ ↦ y 1) ⁻¹' Set.Icc 0 2) ∩
            {y : Fin 3 → ℝ | 0 ≤ y 2} ∩
            {y : Fin 3 → ℝ | y 2 ≤ y 0 + 6} ∩
            {y : Fin 3 → ℝ | y 2 ≤ y 1 + 8} := by
        ext y; simp [Set.mem_Icc, le_min_iff, and_assoc]
      rw [heq]
      have h0 : MeasurableSet ((fun y : Fin 3 → ℝ ↦ y 0) ⁻¹' Set.Icc 0 4) :=
        (isClosed_Icc.preimage (continuous_apply 0)).measurableSet
      have h1' : MeasurableSet ((fun y : Fin 3 → ℝ ↦ y 1) ⁻¹' Set.Icc 0 2) :=
        (isClosed_Icc.preimage (continuous_apply 1)).measurableSet
      have h2 : MeasurableSet {y : Fin 3 → ℝ | (0 : ℝ) ≤ y 2} :=
        (isClosed_le continuous_const (continuous_apply 2)).measurableSet
      have h3 : MeasurableSet {y : Fin 3 → ℝ | y 2 ≤ y 0 + 6} :=
        (isClosed_le (continuous_apply 2) ((continuous_apply 0).add continuous_const)).measurableSet
      have h4 : MeasurableSet {y : Fin 3 → ℝ | y 2 ≤ y 1 + 8} :=
        (isClosed_le (continuous_apply 2) ((continuous_apply 1).add continuous_const)).measurableSet
      exact (((h0.inter h1').inter h2).inter h3).inter h4
    rw [volume_real_fin3_set_eq_integral hS_meas (by norm_num : (0 : ℝ) ≤ 4)
      (by norm_num : (0 : ℝ) ≤ 2) (M := 10)
      (lo := fun _ _ ↦ 0) (hi := fun x y ↦ min (x + 6) (y + 8))
      (fun y hy ↦ ⟨hy.1, hy.2.1, abs_le.mpr ⟨by linarith [hy.2.2.1],
        hy.2.2.2.trans ((min_le_left _ _).trans (by linarith [hy.1.2]))⟩⟩)
      (fun x hx y hy ↦ by simp; constructor <;> linarith [hx.1, hy.1])
      (fun x hx y hy z ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_Icc, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, le_min_iff]
        exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hx, hy, h⟩⟩)
      (fun x y z hxy hmem ↦ hxy.elim (fun h ↦ h hmem.1) (fun h ↦ h hmem.2.1))]
    have hinner : ∀ y ∈ Set.Icc (0 : ℝ) 2,
        (∫ x in (0 : ℝ)..4, (min (x + 6) (y + 8) - 0)) =
          -(y ^ 2 / 2) + 2 * y + 30 := fun y hy ↦ by
      have h1_int : IntervalIntegrable (fun x : ℝ ↦ min (x + 6) (y + 8) - 0) volume 0 (y + 2) :=
        (((continuous_id.add continuous_const).min continuous_const).sub
          continuous_const).intervalIntegrable _ _
      have h2_int : IntervalIntegrable (fun x : ℝ ↦ min (x + 6) (y + 8) - 0) volume (y + 2) 4 :=
        (((continuous_id.add continuous_const).min continuous_const).sub
          continuous_const).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add_adjacent_intervals h1_int h2_int]
      have heq1 : (∫ x in (0 : ℝ)..(y + 2), (min (x + 6) (y + 8) - 0)) =
          ∫ x in (0 : ℝ)..(y + 2), (x + 6) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by linarith [hy.1])] at hx
        simp [min_eq_left (by linarith [hx.2] : x + 6 ≤ y + 8)]
      have heq2 : (∫ x in (y + 2)..4, (min (x + 6) (y + 8) - 0)) =
          ∫ _ in (y + 2)..4, (y + 8) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by linarith [hy.2])] at hx
        simp [min_eq_right (by linarith [hx.1] : y + 8 ≤ x + 6)]
      have hadd1 : (∫ x in (0 : ℝ)..(y + 2), (x + 6)) =
          (∫ x in (0 : ℝ)..(y + 2), x) + ∫ _ in (0 : ℝ)..(y + 2), (6 : ℝ) :=
        intervalIntegral.integral_add
          (continuous_id.intervalIntegrable _ _) intervalIntegrable_const
      rw [heq1, heq2, hadd1, integral_id, intervalIntegral.integral_const,
        intervalIntegral.integral_const]
      simp; ring
    have hcongr : (∫ y in (0 : ℝ)..2, ∫ x in (0 : ℝ)..4, (min (x + 6) (y + 8) - 0)) =
        ∫ y in (0 : ℝ)..2, (-(y ^ 2 / 2) + 2 * y + 30) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hy
      exact hinner y hy
    rw [hcongr]
    have ha : IntervalIntegrable (fun y : ℝ ↦ -(y ^ 2 / 2)) volume 0 2 :=
      (((continuous_pow 2).div_const 2).neg).intervalIntegrable _ _
    have hb : IntervalIntegrable (fun y : ℝ ↦ 2 * y) volume 0 2 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have hc : IntervalIntegrable (fun _ : ℝ ↦ (30 : ℝ)) volume 0 2 := intervalIntegrable_const
    have hadd_f : (∫ y in (0 : ℝ)..2, (-(y ^ 2 / 2) + 2 * y + 30)) =
        ((∫ y in (0 : ℝ)..2, -(y ^ 2 / 2)) + ∫ y in (0 : ℝ)..2, 2 * y) +
          ∫ _ in (0 : ℝ)..2, (30 : ℝ) := by
      rw [← intervalIntegral.integral_add ha hb,
        ← intervalIntegral.integral_add (ha.add hb) hc]
    have hpow2 : (∫ y in (0 : ℝ)..2, y ^ (2 : ℕ)) = (2 ^ 3 - 0 ^ 3) / 3 := by simp; norm_num
    have hid2 : (∫ y in (0 : ℝ)..2, y) = (2 ^ 2 - 0 ^ 2) / 2 := by simp
    rw [hadd_f, intervalIntegral.integral_neg, intervalIntegral.integral_div,
      hpow2, intervalIntegral.integral_const_mul, hid2, intervalIntegral.integral_const]
    norm_num
  have h2 : tropVol (tconv ex52Simplex2) = 9 / 2 := by
    rw [← tropVol_topTrunk_eq_tconv, tropVol_def, chart_topTrunk_ex52Simplex2_eq]
    have hS_meas : MeasurableSet
        {y : Fin 3 → ℝ | y 0 ∈ Set.Icc 3 4 ∧ y 1 ∈ Set.Icc (-3) 0 ∧
          y 2 ∈ Set.Icc 5 (y 1 + 8)} := by
      have heq : {y : Fin 3 → ℝ | y 0 ∈ Set.Icc 3 4 ∧ y 1 ∈ Set.Icc (-3) 0 ∧
            y 2 ∈ Set.Icc 5 (y 1 + 8)} =
          ((fun y : Fin 3 → ℝ ↦ y 0) ⁻¹' Set.Icc 3 4) ∩
            ((fun y : Fin 3 → ℝ ↦ y 1) ⁻¹' Set.Icc (-3) 0) ∩
            {y : Fin 3 → ℝ | 5 ≤ y 2} ∩
            {y : Fin 3 → ℝ | y 2 ≤ y 1 + 8} := by
        ext y; simp [Set.mem_Icc, and_assoc]
      rw [heq]
      have h0 : MeasurableSet ((fun y : Fin 3 → ℝ ↦ y 0) ⁻¹' Set.Icc 3 4) :=
        (isClosed_Icc.preimage (continuous_apply 0)).measurableSet
      have h1' : MeasurableSet ((fun y : Fin 3 → ℝ ↦ y 1) ⁻¹' Set.Icc (-3) 0) :=
        (isClosed_Icc.preimage (continuous_apply 1)).measurableSet
      have h2' : MeasurableSet {y : Fin 3 → ℝ | (5 : ℝ) ≤ y 2} :=
        (isClosed_le continuous_const (continuous_apply 2)).measurableSet
      have h3' : MeasurableSet {y : Fin 3 → ℝ | y 2 ≤ y 1 + 8} :=
        (isClosed_le (continuous_apply 2) ((continuous_apply 1).add continuous_const)).measurableSet
      exact ((h0.inter h1').inter h2').inter h3'
    rw [volume_real_fin3_set_eq_integral hS_meas (by norm_num : (3 : ℝ) ≤ 4)
      (by norm_num : (-3 : ℝ) ≤ 0) (M := 8)
      (lo := fun _ _ ↦ 5) (hi := fun _ y ↦ y + 8)
      (fun y hy ↦ ⟨hy.1, hy.2.1, abs_le.mpr
        ⟨by linarith [hy.2.2.1], by linarith [hy.2.2.2, hy.2.1.2]⟩⟩)
      (fun _ _ y hy ↦ by linarith [hy.1])
      (fun x hx y hy z ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_Icc, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hx, hy, h⟩⟩)
      (fun x y z hxy hmem ↦ hxy.elim (fun h ↦ h hmem.1) (fun h ↦ h hmem.2.1))]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    have hadd_sub : ∀ y : ℝ, (4 - 3) * (y + 8 - 5) = y + 3 := fun y ↦ by ring
    simp_rw [hadd_sub]
    have hadd2 : (∫ y in (-3 : ℝ)..0, (y + 3)) =
        (∫ y in (-3 : ℝ)..0, y) + ∫ _ in (-3 : ℝ)..0, (3 : ℝ) :=
      intervalIntegral.integral_add (continuous_id.intervalIntegrable _ _) intervalIntegrable_const
    have hid3 : (∫ y in (-3 : ℝ)..0, y) = (0 ^ 2 - (-3) ^ 2) / 2 := by simp
    rw [hadd2, hid3, intervalIntegral.integral_const]
    norm_num
  have hsum := tropVol_topTrunk_eq_sum (d := 3) (by decide) ex52Decomp_isSimplexTrunkDecomposition
  have hne : ex52Simplex1 ≠ ex52Simplex2 := by
    intro heq
    have hmem : mkProj (![0, 0, 2, 0] : Fin 4 → ℝ) ∈ ex52Simplex1 := by simp [ex52Simplex1]
    rw [heq] at hmem
    simp only [ex52Simplex2, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · have := congr_arg (fun z ↦ normVec z 2) h; simp at this
    · have := congr_arg (fun z ↦ normVec z 1) h; simp at this
    · have := congr_arg (fun z ↦ normVec z 1) h; simp at this
    · have := congr_arg (fun z ↦ normVec z 1) h; simp at this
  rw [ex52Decomp, Finset.sum_pair hne, h1, h2] at hsum
  exact ⟨h1, h2, by linarith⟩

/-- Exact Euclidean volume proportions of `\label{ex:uni_samp2}`:
`376 / 403` and `27 / 403` (compare empirical sampling proportions `0.97` and `0.03`). -/
theorem ex52_proportions :
    tropVol (tconv ex52Simplex1) / tropVol (topTrunk (tconv ex52Vertices)) = 376 / 403 ∧
      tropVol (tconv ex52Simplex2) / tropVol (topTrunk (tconv ex52Vertices)) = 27 / 403 := by
  obtain ⟨h1, h2, htot⟩ := ex52_simplex_tropVol
  rw [h1, h2, htot]; constructor <;> norm_num

/-- Instantiation of `simplexMixtureMeasure_eq_uniformOnTopTrunk` on
`\label{ex:uni_samp2}`. -/
theorem ex52_simplexMixtureMeasure_eq :
    simplexMixtureMeasure ex52Vertices ex52Decomp =
      uniformMeasureOn 3 (topTrunk (tconv ex52Vertices)) :=
  simplexMixtureMeasure_eq_uniformOnTopTrunk (by decide) ex52Decomp_isSimplexTrunkDecomposition
    (by linarith [ex52_simplex_tropVol.2.2])

end Papers.arxiv_2303_02539
