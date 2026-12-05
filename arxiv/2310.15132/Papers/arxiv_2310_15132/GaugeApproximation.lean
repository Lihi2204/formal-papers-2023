module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hamza El-Kebir, Richard Berlin, Joseph Bentsman, and Melkior Ornik, "Viability under Degraded
Control Authority", arXiv:2310.15132 (v1), https://arxiv.org/abs/2310.15132v1. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2310_15132.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Affine Image Regularity, Radial Envelope Bounds, and Hausdorff Convergence

This module formalizes the geometric approximation theory for star-shaped sets with Lipschitz
Minkowski gauge functions from `arXiv:2310.15132v1` under standard Lean axioms:

- **Affine image preservation**: `affineImageMGF` and `affine_image_starShaped_lipMGF` prove that
  for any invertible continuous linear map `P : E ≃L[ℝ] E` and translation `p : E`, the affine
  image `p + P(U)` of a compact star-shaped set `U` at `ς` with `L`-Lipschitz MGF `ϱ` is compact,
  star-shaped at `p + P ς`, and has a Lipschitz MGF on `Metric.sphere 0 1`, while
  `lemma1_singular_not_lipMGF` shows that non-invertible linear maps can destroy Lipschitz
  continuity of the MGF.
- **Outer and inner sample MGF bounds**: `mgf_outer_bound` and `mgf_inner_bound` establish both
  exact unit-sphere bounds and repaired `2 * (1 - μ)` / `2 * μ` chord-distance bounds from samples
  outside and inside `U`, proving `outerApproxSet_superset` and `innerApproxSet_subset`.
  Counterexamples `prop1_outer_mem_false`, `prop1_inner_notMem_false`, and
  `prop1_chord_factor_false` demonstrate why inverted set memberships and the un-doubled chord
  factor fail.
- **Monotonicity and Hausdorff convergence**: `innerApproxSet_mono`, `outerApproxSet_anti`,
  `hausdorffDist_inner_outer_approx_le`, and `hausdorffDist_inner_outer_approx_tendsto_zero`
  establish nestedness and `O(ε)` Hausdorff convergence of inner and outer approximations to `U`
  as `ε → 0⁺`.

## Main declarations

- `Papers.arxiv_2310_15132.affineImageMGF`,
  `Papers.arxiv_2310_15132.affine_image_starShaped_lipMGF`,
  `Papers.arxiv_2310_15132.lemma1_singular_not_lipMGF`
- `Papers.arxiv_2310_15132.sphere_normalize_sub_norm_le`,
  `Papers.arxiv_2310_15132.mgf_outer_bound`,
  `Papers.arxiv_2310_15132.mgf_inner_bound`,
  `Papers.arxiv_2310_15132.outerApproxSet_superset`,
  `Papers.arxiv_2310_15132.innerApproxSet_subset`
- `Papers.arxiv_2310_15132.prop1_outer_mem_false`,
  `Papers.arxiv_2310_15132.prop1_inner_notMem_false`,
  `Papers.arxiv_2310_15132.prop1_chord_factor_false`
- `Papers.arxiv_2310_15132.innerApproxSet_mono`,
  `Papers.arxiv_2310_15132.outerApproxSet_anti`,
  `Papers.arxiv_2310_15132.hausdorffDist_inner_outer_approx_le`,
  `Papers.arxiv_2310_15132.hausdorffDist_inner_outer_approx_tendsto_zero`

## Source correspondence

- Lemma 1 (`root.tex:627-629` in `arXiv:2310.15132v1`): `affineImageMGF`,
  `affine_image_starShaped_lipMGF`, `lemma1_singular_not_lipMGF`
- Proposition 1 (`prop:approx MGF`, `root.tex:645-665`, equations `eq:MGF outer` and
  `eq:MGF inner`, and Figure 2 `fig:mgf comp`): `sphere_normalize_sub_norm_le`, `mgf_outer_bound`,
  `mgf_inner_bound`, `outerApproxSet_superset`, `innerApproxSet_subset`, `prop1_outer_mem_false`,
  `prop1_inner_notMem_false`, `prop1_chord_factor_false`
- Lemma 2 (`lm:convergence of approximations of U`, `root.tex:756-765`, Remark 3
  `root.tex:775-777`, and Figure 3 `fig:mgf approx comp`): `innerApproxSet_mono`,
  `outerApproxSet_anti`, `hausdorffDist_inner_outer_approx_le`,
  `hausdorffDist_inner_outer_approx_tendsto_zero`

## Formalization Notes

- Lemma 1 (`root.tex:627-629`) omits invertibility of the linear part `P`; when `P` is singular,
  `P(U)` can collapse in dimension and admit no Lipschitz MGF (`lemma1_singular_not_lipMGF`).
- Proposition 1 (`root.tex:645-661`) swaps interior and exterior sample memberships (`\check{u} \in
  \check{U}` vs. `\hat{u} \notin \hat{U}`) and omits the spherical chord-projection factor `2`
  (`prop1_outer_mem_false`, `prop1_inner_notMem_false`, `prop1_chord_factor_false`).
- Lemma 2 (`root.tex:756-761`) omits a positive inner-radius lower bound on `\varrho` and boundary
  `\epsilon`-dispersion of both interior and exterior sample sets. See
  `README.md#formalization-notes`.
-/

public section

open Metric Set Filter
open scoped Pointwise Topology

namespace Papers.arxiv_2310_15132

/-! ### Private vector normalization helpers -/

private lemma sphere_mem_unit_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma norm_smul_inv_smul_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖x‖ • (‖x‖⁻¹ • x) = x := by
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

private lemma unitVector_sub_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖a‖ := by
  have ha0 : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hb0 : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hde : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by
    rw [smul_sub, sub_smul, sub_add_sub_cancel]
  have hinv : |‖a‖⁻¹ - ‖b‖⁻¹| ≤ ‖a - b‖ / (‖a‖ * ‖b‖) := by
    rw [inv_sub_inv ha0 hb0, abs_div, abs_sub_comm,
      abs_of_pos (mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb))]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le a b)
      (mul_nonneg (norm_nonneg a) (norm_nonneg b))
  calc
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖
      ≤ ‖‖a‖⁻¹ • (a - b)‖ + ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ := hde ▸ norm_add_le _ _
    _ = ‖a‖⁻¹ * ‖a - b‖ + |‖a‖⁻¹ - ‖b‖⁻¹| * ‖b‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg a))]
    _ ≤ ‖a‖⁻¹ * ‖a - b‖ + (‖a - b‖ / (‖a‖ * ‖b‖)) * ‖b‖ := by gcongr
    _ = 2 * ‖a - b‖ / ‖a‖ := by
      field_simp [ha0, hb0]
      ring

/-! ### Affine images of star-shaped sets with Lipschitz MGFs -/

section AffineImage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Transformed unit-sphere Minkowski gauge function of `(fun u ↦ p + P u) '' U` centered at
`p + P ς` for an invertible continuous linear map `P : E ≃L[ℝ] E`. -/
noncomputable def affineImageMGF (P : E ≃L[ℝ] E) (ϱ : E → ℝ) (l : E) : ℝ :=
  ϱ (‖P.symm l‖⁻¹ • P.symm l) / ‖P.symm l‖

/-- Definitional unfolding of `affineImageMGF`. -/
theorem affineImageMGF_def (P : E ≃L[ℝ] E) (ϱ : E → ℝ) (l : E) :
    affineImageMGF P ϱ l = ϱ (‖P.symm l‖⁻¹ • P.symm l) / ‖P.symm l‖ := by
  rfl

/-- Repaired Lemma 1: if `U` is a compact star-shaped set at `ς` with `L`-Lipschitz MGF `ϱ` on
`Metric.sphere 0 1`, `p : E`, and `P : E ≃L[ℝ] E` is an invertible continuous linear map, then
`(fun u ↦ p + P u) '' U` is compact, star-shaped at `p + P ς` with MGF `affineImageMGF P ϱ`,
and `HasLipRadialMGF (affineImageMGF P ϱ) C` with explicit constant
`C = ‖(P : E →L[ℝ] E)‖ ^ 2 * ‖(P.symm : E →L[ℝ] E)‖ * (2 * L + sSup (ϱ '' sphere 0 1))`. -/
theorem affine_image_starShaped_lipMGF [Nontrivial E] {U : Set E} {ς : E} {ϱ : E → ℝ} {L : ℝ}
    (hU : IsStarShapedWithMGF U ς ϱ) (hLip : HasLipRadialMGF ϱ L)
    (p : E) (P : E ≃L[ℝ] E) :
    let Q : E → E := fun u ↦ p + P u
    let C : ℝ :=
      ‖(P : E →L[ℝ] E)‖ ^ 2 * ‖(P.symm : E →L[ℝ] E)‖ * (2 * L + sSup (ϱ '' sphere (0 : E) 1))
    IsStarShapedWithMGF (Q '' U) (p + P ς) (affineImageMGF P ϱ) ∧
      HasLipRadialMGF (affineImageMGF P ϱ) C := by
  intro Q C
  have hU_star : StarConvex ℝ ς U := hU.starConvex
  have hQ_cont : Continuous Q := continuous_const.add P.continuous
  have hQ_comp : IsCompact (Q '' U) := hU.isCompact.image hQ_cont
  have hQ_mem : p + P ς ∈ Q '' U := ⟨ς, hU.center_mem, rfl⟩
  have hQ_star : StarConvex ℝ (p + P ς) (Q '' U) := by
    rintro _ ⟨u, hu, rfl⟩ a b ha hb hab
    refine ⟨a • ς + b • u, hU_star hu ha hb hab, ?_⟩
    simp only [Q, map_add, map_smul]
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  obtain ⟨_, huniq⟩ := existsUnique_starMGF hU.isCompact hU_star hU.center_mem
  have hϱ_eq : ∀ l ∈ sphere (0 : E) 1, starMGF U ς l = ϱ l :=
    fun l hl ↦ (huniq ϱ hU l hl).symm
  have h_mgf_eq : ∀ l ∈ sphere (0 : E) 1, starMGF (Q '' U) (p + P ς) l = affineImageMGF P ϱ l := by
    intro l hl
    have hl0 : l ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨l, hl⟩
    have hPl0 : P.symm l ≠ 0 := fun h ↦ hl0 (by simpa using congrArg P h)
    have hnorm_pos : 0 < ‖P.symm l‖ := norm_pos_iff.mpr hPl0
    set u_dir : E := ‖P.symm l‖⁻¹ • P.symm l
    have hu_dir_sph : u_dir ∈ sphere (0 : E) 1 := sphere_mem_unit_smul hPl0
    have hu_dir0 : u_dir ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨u_dir, hu_dir_sph⟩
    have h_iff : ∀ c : ℝ, 0 ≤ c →
        (c ≤ starMGF (Q '' U) (p + P ς) l ↔ c ≤ affineImageMGF P ϱ l) := by
      intro c hc
      rw [← smul_mem_iff_le_starMGF hQ_comp hQ_star hQ_mem hl0 hc]
      have h_eq : (p + P ς) + c • l = Q (ς + (c * ‖P.symm l‖) • u_dir) := by
        simp only [Q, map_add, map_smul, u_dir, smul_smul,
          mul_assoc c ‖P.symm l‖ ‖P.symm l‖⁻¹, mul_inv_cancel₀ hnorm_pos.ne', mul_one,
          ContinuousLinearEquiv.apply_symm_apply, add_assoc]
      rw [h_eq]
      have hQ_inj : Function.Injective Q := fun a b hab ↦ P.injective (add_left_cancel hab)
      rw [hQ_inj.mem_set_image, smul_mem_iff_le_starMGF hU.isCompact hU_star hU.center_mem hu_dir0
        (mul_nonneg hc hnorm_pos.le), hϱ_eq u_dir hu_dir_sph, affineImageMGF_def,
        le_div_iff₀ hnorm_pos]
    exact le_antisymm
      ((h_iff _ (starMGF_nonneg _ _ _)).mp le_rfl)
      ((h_iff _ (div_nonneg (hU.nonneg hu_dir_sph) hnorm_pos.le)).mpr le_rfl)
  obtain ⟨hStarQ, _⟩ := existsUnique_starMGF hQ_comp hQ_star hQ_mem
  have hStarAffine : IsStarShapedWithMGF (Q '' U) (p + P ς) (affineImageMGF P ϱ) := by
    refine ⟨hStarQ.1, hStarQ.2.1, hStarQ.2.2.1, fun l hl ↦ ?_, ?_⟩
    · rw [← h_mgf_eq l hl]
      exact hStarQ.nonneg hl
    · rw [hStarQ.2.2.2.2]
      ext x
      simp only [mem_starSegmentUnion_iff]
      exact exists_congr fun l ↦ and_congr_right fun hl ↦ by rw [h_mgf_eq l hl]
  refine ⟨hStarAffine, ?_⟩
  have hS_nonneg : 0 ≤ sSup (ϱ '' sphere (0 : E) 1) := by
    by_cases hne : (ϱ '' sphere (0 : E) 1).Nonempty
    · exact Real.sSup_nonneg (by rintro _ ⟨l, hl, rfl⟩; exact hU.nonneg hl)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  have hC_nonneg : 0 ≤ C :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _))
      (add_nonneg (mul_nonneg zero_le_two hLip.1) hS_nonneg)
  refine ⟨hC_nonneg, fun l hl l' hl' ↦ ?_⟩
  have hl0 : l ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨l, hl⟩
  have hl'0 : l' ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨l', hl'⟩
  have hPl0 : P.symm l ≠ 0 := fun h ↦ hl0 (by simpa using congrArg P h)
  have hPl'0 : P.symm l' ≠ 0 := fun h ↦ hl'0 (by simpa using congrArg P h)
  have hP_pos : 0 < ‖(P : E →L[ℝ] E)‖ := by
    by_contra hle
    have hP0 : (P : E →L[ℝ] E) = 0 := norm_le_zero_iff.mp (not_lt.mp hle)
    have hl_eq : l = 0 := by
      have h0 : P (P.symm l) = 0 := DFunLike.congr_fun hP0 (P.symm l)
      rwa [ContinuousLinearEquiv.apply_symm_apply] at h0
    exact hl0 hl_eq
  have h_inv_le_l : ‖(P : E →L[ℝ] E)‖⁻¹ ≤ ‖P.symm l‖ := by
    rw [inv_le_iff_one_le_mul₀ hP_pos]
    calc
      (1 : ℝ) = ‖l‖ := (mem_sphere_zero_iff_norm.mp hl).symm
      _ = ‖(P : E →L[ℝ] E) (P.symm l)‖ := by simp
      _ ≤ ‖(P : E →L[ℝ] E)‖ * ‖P.symm l‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖P.symm l‖ * ‖(P : E →L[ℝ] E)‖ := mul_comm _ _
  have h_inv_le_l' : ‖(P : E →L[ℝ] E)‖⁻¹ ≤ ‖P.symm l'‖ := by
    rw [inv_le_iff_one_le_mul₀ hP_pos]
    calc
      (1 : ℝ) = ‖l'‖ := (mem_sphere_zero_iff_norm.mp hl').symm
      _ = ‖(P : E →L[ℝ] E) (P.symm l')‖ := by simp
      _ ≤ ‖(P : E →L[ℝ] E)‖ * ‖P.symm l'‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖P.symm l'‖ * ‖(P : E →L[ℝ] E)‖ := mul_comm _ _
  have hPl_pos : 0 < ‖P.symm l‖ := lt_of_lt_of_le (inv_pos.mpr hP_pos) h_inv_le_l
  have hPl'_pos : 0 < ‖P.symm l'‖ := lt_of_lt_of_le (inv_pos.mpr hP_pos) h_inv_le_l'
  have h_l_inv : ‖P.symm l‖⁻¹ ≤ ‖(P : E →L[ℝ] E)‖ := inv_le_of_inv_le₀ hP_pos h_inv_le_l
  set u : E := ‖P.symm l‖⁻¹ • P.symm l
  set u' : E := ‖P.symm l'‖⁻¹ • P.symm l'
  have hu : u ∈ sphere (0 : E) 1 := sphere_mem_unit_smul hPl0
  have hu' : u' ∈ sphere (0 : E) 1 := sphere_mem_unit_smul hPl'0
  have hBdd : BddAbove (ϱ '' sphere (0 : E) 1) := by
    refine ⟨ϱ u + L * 2, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hdiff := (abs_sub_le_iff.mp (hLip.2 w hw u hu)).1
    have hnorm : ‖w - u‖ ≤ 2 := by
      calc
        ‖w - u‖ ≤ ‖w‖ + ‖u‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [mem_sphere_zero_iff_norm.mp hw, mem_sphere_zero_iff_norm.mp hu]
        _ = 2 := one_add_one_eq_two
    linarith [mul_le_mul_of_nonneg_left hnorm hLip.1]
  have hϱ_le : ϱ u' ≤ sSup (ϱ '' sphere (0 : E) 1) := le_csSup hBdd ⟨u', hu', rfl⟩
  have hu_diff : ‖u - u'‖ ≤ 2 * ‖(P : E →L[ℝ] E)‖ * ‖(P.symm : E →L[ℝ] E)‖ * ‖l - l'‖ := by
    calc
      ‖u - u'‖ ≤ 2 * ‖P.symm l - P.symm l'‖ / ‖P.symm l‖ := unitVector_sub_norm_le hPl0 hPl'0
      _ = 2 * ‖(P.symm : E →L[ℝ] E) (l - l')‖ * ‖P.symm l‖⁻¹ := by
        rw [map_sub, div_eq_mul_inv]
        rfl
      _ ≤ 2 * (‖(P.symm : E →L[ℝ] E)‖ * ‖l - l'‖) * ‖(P : E →L[ℝ] E)‖ := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
      _ = 2 * ‖(P : E →L[ℝ] E)‖ * ‖(P.symm : E →L[ℝ] E)‖ * ‖l - l'‖ := by ring
  have hnorm_diff : |‖P.symm l'‖ - ‖P.symm l‖| ≤ ‖(P.symm : E →L[ℝ] E)‖ * ‖l - l'‖ := by
    calc
      |‖P.symm l'‖ - ‖P.symm l‖| ≤ ‖P.symm l' - P.symm l‖ := abs_norm_sub_norm_le _ _
      _ = ‖(P.symm : E →L[ℝ] E) (l' - l)‖ := by rw [map_sub]; rfl
      _ ≤ ‖(P.symm : E →L[ℝ] E)‖ * ‖l' - l‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖(P.symm : E →L[ℝ] E)‖ * ‖l - l'‖ := by rw [norm_sub_rev]
  have hdecomp : affineImageMGF P ϱ l - affineImageMGF P ϱ l' =
      (ϱ u - ϱ u') / ‖P.symm l‖ +
        ϱ u' * (‖P.symm l'‖ - ‖P.symm l‖) / (‖P.symm l‖ * ‖P.symm l'‖) := by
    change ϱ u / ‖P.symm l‖ - ϱ u' / ‖P.symm l'‖ =
      (ϱ u - ϱ u') / ‖P.symm l‖ +
        ϱ u' * (‖P.symm l'‖ - ‖P.symm l‖) / (‖P.symm l‖ * ‖P.symm l'‖)
    field_simp [hPl_pos.ne', hPl'_pos.ne']
    ring
  rw [hdecomp]
  have h1 : |(ϱ u - ϱ u') / ‖P.symm l‖| ≤
      2 * L * ‖(P : E →L[ℝ] E)‖ ^ 2 * ‖(P.symm : E →L[ℝ] E)‖ * ‖l - l'‖ := by
    rw [abs_div, abs_of_pos hPl_pos, div_eq_mul_inv]
    calc
      |ϱ u - ϱ u'| * ‖P.symm l‖⁻¹
        ≤ (L * ‖u - u'‖) * ‖(P : E →L[ℝ] E)‖ :=
          mul_le_mul (hLip.2 u hu u' hu') h_l_inv (inv_nonneg.mpr hPl_pos.le)
            (mul_nonneg hLip.1 (norm_nonneg _))
      _ ≤ (L * (2 * ‖(P : E →L[ℝ] E)‖ * ‖(P.symm : E →L[ℝ] E)‖ * ‖l - l'‖)) *
            ‖(P : E →L[ℝ] E)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_diff hLip.1)
            (norm_nonneg _)
      _ = 2 * L * ‖(P : E →L[ℝ] E)‖ ^ 2 * ‖(P.symm : E →L[ℝ] E)‖ * ‖l - l'‖ := by ring
  have h2 : |ϱ u' * (‖P.symm l'‖ - ‖P.symm l‖) / (‖P.symm l‖ * ‖P.symm l'‖)| ≤
      ‖(P : E →L[ℝ] E)‖ ^ 2 * ‖(P.symm : E →L[ℝ] E)‖ *
        sSup (ϱ '' sphere (0 : E) 1) * ‖l - l'‖ := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hPl_pos hPl'_pos),
      abs_of_nonneg (hU.nonneg hu'), div_eq_mul_inv]
    have hinv_prod : (‖P.symm l‖ * ‖P.symm l'‖)⁻¹ ≤ ‖(P : E →L[ℝ] E)‖ ^ 2 := by
      have h1l : 1 ≤ ‖(P : E →L[ℝ] E)‖ * ‖P.symm l‖ :=
        mul_comm ‖P.symm l‖ _ ▸ (inv_le_iff_one_le_mul₀ hP_pos).mp h_inv_le_l
      have h1l' : 1 ≤ ‖(P : E →L[ℝ] E)‖ * ‖P.symm l'‖ :=
        mul_comm ‖P.symm l'‖ _ ▸ (inv_le_iff_one_le_mul₀ hP_pos).mp h_inv_le_l'
      rw [inv_le_iff_one_le_mul₀ (mul_pos hPl_pos hPl'_pos)]
      calc
        (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ (‖(P : E →L[ℝ] E)‖ * ‖P.symm l‖) * (‖(P : E →L[ℝ] E)‖ * ‖P.symm l'‖) :=
          mul_le_mul h1l h1l' zero_le_one (by positivity)
        _ = ‖(P : E →L[ℝ] E)‖ ^ 2 * (‖P.symm l‖ * ‖P.symm l'‖) := by ring
    calc
      ϱ u' * |‖P.symm l'‖ - ‖P.symm l‖| * (‖P.symm l‖ * ‖P.symm l'‖)⁻¹
        ≤ sSup (ϱ '' sphere (0 : E) 1) * (‖(P.symm : E →L[ℝ] E)‖ * ‖l - l'‖) *
            ‖(P : E →L[ℝ] E)‖ ^ 2 := by
          gcongr
      _ = ‖(P : E →L[ℝ] E)‖ ^ 2 * ‖(P.symm : E →L[ℝ] E)‖ *
            sSup (ϱ '' sphere (0 : E) 1) * ‖l - l'‖ := by ring
  calc
    |(ϱ u - ϱ u') / ‖P.symm l‖ +
        ϱ u' * (‖P.symm l'‖ - ‖P.symm l‖) / (‖P.symm l‖ * ‖P.symm l'‖)|
      ≤ |(ϱ u - ϱ u') / ‖P.symm l‖| +
          |ϱ u' * (‖P.symm l'‖ - ‖P.symm l‖) / (‖P.symm l‖ * ‖P.symm l'‖)| :=
        abs_add_le _ _
    _ ≤ 2 * L * ‖(P : E →L[ℝ] E)‖ ^ 2 * ‖(P.symm : E →L[ℝ] E)‖ * ‖l - l'‖ +
          ‖(P : E →L[ℝ] E)‖ ^ 2 * ‖(P.symm : E →L[ℝ] E)‖ *
            sSup (ϱ '' sphere (0 : E) 1) * ‖l - l'‖ := add_le_add h1 h2
    _ = C * ‖l - l'‖ := by dsimp [C]; ring

/-- Counterexample showing invertibility of `P` is necessary in Lemma 1: for the rank-1
projection `P(x₀, x₁) = (x₀, 0)` on `EuclideanSpace ℝ (Fin 2)` and the unit ball
`U = closedBall 0 1` (which has `0`-Lipschitz constant MGF `ϱ ≡ 1`), `P '' U` admits no
Lipschitz MGF around any star center `ς' ∈ P '' U`. -/
theorem lemma1_singular_not_lipMGF :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
    let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 else 0)
        map_add' := fun x y ↦ by
          ext i
          change (if i = 0 then x 0 + y 0 else (0 : ℝ)) =
            (if i = 0 then x 0 else 0) + (if i = 0 then y 0 else 0)
          split_ifs <;> simp
        map_smul' := fun c x ↦ by
          ext i
          change (if i = 0 then c * x 0 else (0 : ℝ)) = c * (if i = 0 then x 0 else 0)
          split_ifs <;> simp
        cont := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
          (continuous_pi fun i ↦ by
            fin_cases i
            · exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
            · exact continuous_const) }
    IsStarShapedWithMGF U 0 (fun _ ↦ 1) ∧
      HasLipRadialMGF (fun _ : EuclideanSpace ℝ (Fin 2) ↦ 1) 0 ∧
      ∀ ς' ∈ P '' U, ∀ ϱ' : EuclideanSpace ℝ (Fin 2) → ℝ, ∀ L : ℝ,
        IsStarShapedWithMGF (P '' U) ς' ϱ' → ¬ HasLipRadialMGF ϱ' L := by
  intro U P
  let E := EuclideanSpace ℝ (Fin 2)
  have hBallStar : IsStarShapedWithMGF U 0 (fun _ ↦ 1) := by
    have hcomp : IsCompact U := isCompact_closedBall 0 1
    have hsc : StarConvex ℝ (0 : E) U :=
      (convex_closedBall (0 : E) 1).starConvex (mem_closedBall_self zero_le_one)
    obtain ⟨h1, huniq⟩ := existsUnique_starMGF hcomp hsc (mem_closedBall_self zero_le_one)
    have h_eq : ∀ l ∈ sphere (0 : E) 1, starMGF U 0 l = 1 := by
      intro l hl
      rw [starMGF_def]
      simpa using Convex.radialFun_closedBall (E := E) zero_le_one (mem_sphere_zero_iff_norm.mp hl)
    refine ⟨h1.1, h1.2.1, h1.2.2.1, fun _ _ ↦ zero_le_one, ?_⟩
    rw [h1.2.2.2.2]
    ext x
    simp only [mem_starSegmentUnion_iff]
    exact exists_congr fun l ↦ and_congr_right fun hl ↦ by rw [h_eq l hl]
  refine ⟨hBallStar, ⟨le_rfl, fun _ _ _ _ ↦ by simp⟩, ?_⟩
  rintro ς' ⟨u₀, hu₀, rfl⟩ ϱ' L hStar' hLip'
  have hu₀_norm : ‖u₀‖ ≤ 1 := mem_closedBall_zero_iff.mp hu₀
  have hu₀_coord : |u₀ 0| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u₀ 0).trans hu₀_norm
  have h_mem_P : ∀ t : ℝ, |t| ≤ 1 →
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then t else 0) ∈ P '' U := by
    intro t ht
    refine ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then t else 0), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin 2, ‖if i = 0 then t else (0 : ℝ)‖ ^ 2 ≤ 1 := by
        simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.norm_eq_abs, sq_abs]
        nlinarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
      exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hsq⟩
    · ext i; fin_cases i <;> rfl
  have h_snd_zero : ∀ y ∈ P '' U, y 1 = 0 := by
    rintro _ ⟨u, -, rfl⟩
    rfl
  obtain ⟨l₀, hl₀_sph, hpos_l₀⟩ :
      ∃ l₀ ∈ sphere (0 : E) 1, 0 < ϱ' l₀ := by
    by_cases hlt : u₀ 0 < 1
    · set e₀ : E := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
      have he₀_sph : e₀ ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
        simp [e₀]
      have h_end : P u₀ + (1 - u₀ 0) • e₀ ∈ P '' U := by
        have h_eq : P u₀ + (1 - u₀ 0) • e₀ =
            WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) := by
          have hp0 : P u₀ 0 = u₀ 0 := rfl
          have hp1 : P u₀ 1 = 0 := rfl
          ext i
          fin_cases i
          · change P u₀ 0 + (1 - u₀ 0) * 1 = 1
            rw [hp0]
            ring
          · change P u₀ 1 + (1 - u₀ 0) * 0 = 0
            rw [hp1]
            ring
        rw [h_eq]
        exact h_mem_P 1 (by norm_num)
      have hle : 1 - u₀ 0 ≤ ϱ' e₀ := by
        have h1 : 1 - u₀ 0 ≤ starMGF (P '' U) (P u₀) e₀ :=
          (smul_mem_iff_le_starMGF hStar'.isCompact hStar'.starConvex hStar'.center_mem
            (ne_zero_of_mem_sphere one_ne_zero ⟨e₀, he₀_sph⟩) (sub_nonneg.mpr hlt.le)).mp h_end
        obtain ⟨_, huniq'⟩ :=
          existsUnique_starMGF hStar'.isCompact hStar'.starConvex hStar'.center_mem
        rwa [huniq' ϱ' hStar' e₀ he₀_sph]
      exact ⟨e₀, he₀_sph, lt_of_lt_of_le (sub_pos.mpr hlt) hle⟩
    · have hu₀_eq : u₀ 0 = 1 := le_antisymm (abs_le.mp hu₀_coord).2 (not_lt.mp hlt)
      set neg_e₀ : E := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -1 else 0)
      have hneg_sph : neg_e₀ ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
        simp [neg_e₀]
      have h_end : P u₀ + (2 : ℝ) • neg_e₀ ∈ P '' U := by
        have h_eq : P u₀ + (2 : ℝ) • neg_e₀ =
            WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else 0) := by
          have hp0 : P u₀ 0 = u₀ 0 := rfl
          have hp1 : P u₀ 1 = 0 := rfl
          ext i
          fin_cases i
          · change P u₀ 0 + 2 * (-1) = -1
            rw [hp0, hu₀_eq]
            ring
          · change P u₀ 1 + 2 * 0 = 0
            rw [hp1]
            ring
        rw [h_eq]
        exact h_mem_P (-1) (by norm_num)
      have hle : (2 : ℝ) ≤ ϱ' neg_e₀ := by
        have h1 : (2 : ℝ) ≤ starMGF (P '' U) (P u₀) neg_e₀ :=
          (smul_mem_iff_le_starMGF hStar'.isCompact hStar'.starConvex hStar'.center_mem
            (ne_zero_of_mem_sphere one_ne_zero ⟨neg_e₀, hneg_sph⟩) zero_le_two).mp h_end
        obtain ⟨_, huniq'⟩ :=
          existsUnique_starMGF hStar'.isCompact hStar'.starConvex hStar'.center_mem
        rwa [huniq' ϱ' hStar' neg_e₀ hneg_sph]
      exact ⟨neg_e₀, hneg_sph, lt_of_lt_of_le zero_lt_two hle⟩
  have h_vanish : ∀ l ∈ sphere (0 : E) 1, l 1 ≠ 0 → ϱ' l = 0 := by
    intro l hl hl1
    refine le_antisymm ?_ (hStar'.nonneg hl)
    by_contra! hpos
    have hmem : P u₀ + ϱ' l • l ∈ P '' U := by
      rw [hStar'.2.2.2.2, mem_starSegmentUnion_iff]
      exact ⟨l, hl, right_mem_segment ℝ (P u₀) _⟩
    have hsnd := h_snd_zero _ hmem
    have hp1 : P u₀ 1 = 0 := rfl
    have hadd1 : (P u₀ + ϱ' l • l) 1 = P u₀ 1 + ϱ' l * l 1 := rfl
    rw [hadd1, hp1, zero_add, mul_eq_zero] at hsnd
    rcases hsnd with h0 | h0
    · linarith
    · exact hl1 h0
  set seq : ℕ → E := fun n ↦
    let θ : ℝ := 1 / ((n : ℝ) + 2)
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (l₀ 0) * Real.cos θ else Real.sin θ)
  have hl₀_coord_sq : (l₀ 0) ^ 2 + (l₀ 1) ^ 2 = 1 := by
    have hn : ‖l₀‖ = 1 := mem_sphere_zero_iff_norm.mp hl₀_sph
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at hn
    have hsq : Real.sqrt (‖l₀ 0‖ ^ 2 + ‖l₀ 1‖ ^ 2) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) hn
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), one_pow] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hl₀_snd : l₀ 1 = 0 := by
    by_contra h1
    linarith [h_vanish l₀ hl₀_sph h1]
  have hl₀_fst_sq : (l₀ 0) ^ 2 = 1 := by
    rw [hl₀_snd] at hl₀_coord_sq
    linarith
  have hseq_sph : ∀ n : ℕ, seq n ∈ sphere (0 : E) 1 := by
    intro n
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp only [seq, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, Real.norm_eq_abs,
      sq_abs]
    have hsc : (l₀ 0 * Real.cos (1 / ((n : ℝ) + 2))) ^ 2 +
        Real.sin (1 / ((n : ℝ) + 2)) ^ 2 = 1 := by
      calc
        (l₀ 0 * Real.cos (1 / ((n : ℝ) + 2))) ^ 2 + Real.sin (1 / ((n : ℝ) + 2)) ^ 2
          = (l₀ 0) ^ 2 * Real.cos (1 / ((n : ℝ) + 2)) ^ 2 +
              Real.sin (1 / ((n : ℝ) + 2)) ^ 2 := by ring
        _ = 1 * Real.cos (1 / ((n : ℝ) + 2)) ^ 2 + Real.sin (1 / ((n : ℝ) + 2)) ^ 2 := by
          rw [hl₀_fst_sq]
        _ = Real.cos (1 / ((n : ℝ) + 2)) ^ 2 + Real.sin (1 / ((n : ℝ) + 2)) ^ 2 := by ring
        _ = 1 := Real.cos_sq_add_sin_sq _
    rw [hsc, Real.sqrt_one]
  have hseq_snd_ne : ∀ n : ℕ, seq n 1 ≠ 0 := by
    intro n
    simp only [seq, Fin.isValue, one_ne_zero, ↓reduceIte]
    have hpos_θ : 0 < (1 : ℝ) / ((n : ℝ) + 2) :=
      one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_two)
    have hlt_pi : (1 : ℝ) / ((n : ℝ) + 2) < Real.pi := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      calc
        (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hn2
        _ < 2 := by norm_num
        _ ≤ Real.pi := Real.two_le_pi
    exact (Real.sin_pos_of_pos_of_lt_pi hpos_θ hlt_pi).ne'
  have htend : Tendsto seq atTop (𝓝 l₀) := by
    have hl₀_eq : l₀ = (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 ↦ l₀ i) := by
      ext i; rfl
    rw [hl₀_eq]
    refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.tendsto _).comp
      (tendsto_pi_nhds.mpr fun i ↦ ?_)
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    fin_cases i
    · have hcos1 : Tendsto (fun n : ℕ ↦ Real.cos (1 / ((n : ℝ) + 2))) atTop (𝓝 1) := by
        simpa [Function.comp_def] using (Real.continuous_cos.tendsto 0).comp h0
      have hcos : Tendsto (fun n : ℕ ↦ l₀ 0 * Real.cos (1 / ((n : ℝ) + 2))) atTop (𝓝 (l₀ 0 * 1)) :=
        tendsto_const_nhds.mul hcos1
      simpa [seq] using hcos
    · have hsin1 : Tendsto (fun n : ℕ ↦ Real.sin (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sin.tendsto 0).comp h0
      simpa [seq, hl₀_snd] using hsin1
  have h_le : ∀ n : ℕ, ϱ' l₀ ≤ L * ‖l₀ - seq n‖ := by
    intro n
    have h0 : ϱ' (seq n) = 0 := h_vanish (seq n) (hseq_sph n) (hseq_snd_ne n)
    have hlip := hLip'.2 l₀ hl₀_sph (seq n) (hseq_sph n)
    rw [h0, sub_zero, abs_of_pos hpos_l₀] at hlip
    exact hlip
  have h_lim_zero : Tendsto (fun n : ℕ ↦ L * ‖l₀ - seq n‖) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ ↦ l₀ - seq n) atTop (𝓝 (l₀ - l₀)) :=
      tendsto_const_nhds.sub htend
    rw [sub_self] at hsub
    simpa using tendsto_const_nhds.mul hsub.norm
  have hle0 : ϱ' l₀ ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds h_lim_zero h_le
  linarith

end AffineImage

/-! ### Proposition 1: Inner and outer MGF approximation bounds -/

section ApproxBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Chord-to-arc distance bound on the unit sphere: for unit vectors `l, l' ∈ Metric.sphere 0 1`
and `μ ∈ [0, 1]` with nonzero convex combination `w = μ • l + (1 - μ) • l'`, the normalized
direction `l_μ = ‖w‖⁻¹ • w` satisfies `‖l_μ - l‖ ≤ 2 * (1 - μ) * ‖l - l'‖` and
`‖l_μ - l'‖ ≤ 2 * μ * ‖l - l'‖`. -/
theorem sphere_normalize_sub_norm_le {l l' : E} (hl : l ∈ sphere (0 : E) 1)
    (hl' : l' ∈ sphere (0 : E) 1) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hw : μ • l + (1 - μ) • l' ≠ 0) :
    let l_μ : E := ‖μ • l + (1 - μ) • l'‖⁻¹ • (μ • l + (1 - μ) • l')
    ‖l_μ - l‖ ≤ 2 * (1 - μ) * ‖l - l'‖ ∧ ‖l_μ - l'‖ ≤ 2 * μ * ‖l - l'‖ := by
  intro l_μ
  set w : E := μ • l + (1 - μ) • l'
  have hl_norm : ‖l‖ = 1 := mem_sphere_zero_iff_norm.mp hl
  have hl'_norm : ‖l'‖ = 1 := mem_sphere_zero_iff_norm.mp hl'
  have hw_le : ‖w‖ ≤ 1 := by
    calc
      ‖w‖ ≤ ‖μ • l‖ + ‖(1 - μ) • l'‖ := norm_add_le _ _
      _ = μ * ‖l‖ + (1 - μ) * ‖l'‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hμ0, Real.norm_of_nonneg (sub_nonneg.mpr hμ1)]
      _ = 1 := by rw [hl_norm, hl'_norm]; ring
  have h_lμ_w : ‖l_μ - w‖ = 1 - ‖w‖ := by
    have hsub : l_μ - w = (‖w‖⁻¹ - 1) • w := by rw [sub_smul, one_smul]
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    rw [hsub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ((one_le_inv₀ hw_pos).mpr hw_le)), sub_mul,
      inv_mul_cancel₀ hw_pos.ne', one_mul]
  have hw_l : ‖w - l‖ = (1 - μ) * ‖l - l'‖ := by
    have hsub : w - l = (1 - μ) • (l' - l) := by dsimp [w]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hμ1), norm_sub_rev]
  have hw_l' : ‖w - l'‖ = μ * ‖l - l'‖ := by
    have hsub : w - l' = μ • (l - l') := by dsimp [w]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg hμ0]
  have h1_w_l : 1 - ‖w‖ ≤ (1 - μ) * ‖l - l'‖ := by
    have htri : 1 ≤ ‖w‖ + ‖l - w‖ := by
      calc
        (1 : ℝ) = ‖l‖ := hl_norm.symm
        _ = ‖w + (l - w)‖ := by rw [add_sub_cancel]
        _ ≤ ‖w‖ + ‖l - w‖ := norm_add_le _ _
    rw [norm_sub_rev, hw_l] at htri
    linarith
  have h1_w_l' : 1 - ‖w‖ ≤ μ * ‖l - l'‖ := by
    have htri : 1 ≤ ‖w‖ + ‖l' - w‖ := by
      calc
        (1 : ℝ) = ‖l'‖ := hl'_norm.symm
        _ = ‖w + (l' - w)‖ := by rw [add_sub_cancel]
        _ ≤ ‖w‖ + ‖l' - w‖ := norm_add_le _ _
    rw [norm_sub_rev, hw_l'] at htri
    linarith
  refine ⟨?_, ?_⟩
  · calc
      ‖l_μ - l‖ ≤ ‖l_μ - w‖ + ‖w - l‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = (1 - ‖w‖) + (1 - μ) * ‖l - l'‖ := by rw [h_lμ_w, hw_l]
      _ ≤ (1 - μ) * ‖l - l'‖ + (1 - μ) * ‖l - l'‖ := add_le_add_left h1_w_l _
      _ = 2 * (1 - μ) * ‖l - l'‖ := by ring
  · calc
      ‖l_μ - l'‖ ≤ ‖l_μ - w‖ + ‖w - l'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = (1 - ‖w‖) + μ * ‖l - l'‖ := by rw [h_lμ_w, hw_l']
      _ ≤ μ * ‖l - l'‖ + μ * ‖l - l'‖ := add_le_add_left h1_w_l' _
      _ = 2 * μ * ‖l - l'‖ := by ring

/-- Repaired Proposition 1 (outer bound): for a compact star-shaped set `U` at `0` with
`L`-Lipschitz MGF `ϱ` and two exterior samples `u, u' ∉ U`, let `l = ‖u‖⁻¹ • u` and
`l' = ‖u'‖⁻¹ • u'`. For any `μ ∈ [0, 1]` with `μ • l + (1 - μ) • l' ≠ 0`, setting
`l_μ = ‖μ • l + (1 - μ) • l'‖⁻¹ • (μ • l + (1 - μ) • l')`, `ϱ l_μ` satisfies both the exact
unit-sphere bound and the repaired chord bound with factor `2`. -/
theorem mgf_outer_bound [Nontrivial E] {U : Set E} {ϱ : E → ℝ} {L : ℝ}
    (hU : IsStarShapedWithMGF U 0 ϱ) (hLip : HasLipRadialMGF ϱ L)
    {u u' : E} (hu : u ∉ U) (hu' : u' ∉ U) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hw : μ • (‖u‖⁻¹ • u) + (1 - μ) • (‖u'‖⁻¹ • u') ≠ 0) :
    let l : E := ‖u‖⁻¹ • u
    let l' : E := ‖u'‖⁻¹ • u'
    let l_μ : E := ‖μ • l + (1 - μ) • l'‖⁻¹ • (μ • l + (1 - μ) • l')
    ϱ l_μ ≤ min (outerRadialBound L u l_μ) (outerRadialBound L u' l_μ) ∧
      ϱ l_μ ≤ min (‖u‖ + 2 * (1 - μ) * L * ‖l - l'‖) (‖u'‖ + 2 * μ * L * ‖l - l'‖) := by
  intro l l' l_μ
  have hu0 : u ≠ 0 := fun h ↦ hu (h ▸ hU.center_mem)
  have hu'0 : u' ≠ 0 := fun h ↦ hu' (h ▸ hU.center_mem)
  have hl_sph : l ∈ sphere (0 : E) 1 := sphere_mem_unit_smul hu0
  have hl'_sph : l' ∈ sphere (0 : E) 1 := sphere_mem_unit_smul hu'0
  have hlμ_sph : l_μ ∈ sphere (0 : E) 1 := sphere_mem_unit_smul hw
  obtain ⟨_, huniq⟩ := existsUnique_starMGF hU.isCompact hU.starConvex hU.center_mem
  have hϱ_u : ϱ l < ‖u‖ := by
    rw [huniq ϱ hU l hl_sph]
    by_contra! hle
    exact hu ((mem_iff_norm_sub_le_starMGF hU.isCompact hU.starConvex hu0).mpr
      (by simpa [sub_zero] using hle))
  have hϱ_u' : ϱ l' < ‖u'‖ := by
    rw [huniq ϱ hU l' hl'_sph]
    by_contra! hle
    exact hu' ((mem_iff_norm_sub_le_starMGF hU.isCompact hU.starConvex hu'0).mpr
      (by simpa [sub_zero] using hle))
  have hs1 : ϱ l_μ ≤ outerRadialBound L u l_μ := by
    rw [outerRadialBound_def]
    have hdiff := (abs_sub_le_iff.mp (hLip.2 l_μ hlμ_sph l hl_sph)).1
    linarith
  have hs2 : ϱ l_μ ≤ outerRadialBound L u' l_μ := by
    rw [outerRadialBound_def]
    have hdiff := (abs_sub_le_iff.mp (hLip.2 l_μ hlμ_sph l' hl'_sph)).1
    linarith
  obtain ⟨hc1, hc2⟩ := sphere_normalize_sub_norm_le hl_sph hl'_sph hμ0 hμ1 hw
  refine ⟨le_min hs1 hs2, le_min ?_ ?_⟩
  · have hmul : L * ‖l_μ - l‖ ≤ 2 * (1 - μ) * L * ‖l - l'‖ := by
      calc
        L * ‖l_μ - l‖ ≤ L * (2 * (1 - μ) * ‖l - l'‖) :=
          mul_le_mul_of_nonneg_left hc1 hLip.1
        _ = 2 * (1 - μ) * L * ‖l - l'‖ := by ring
    rw [outerRadialBound_def] at hs1
    linarith
  · have hmul : L * ‖l_μ - l'‖ ≤ 2 * μ * L * ‖l - l'‖ := by
      calc
        L * ‖l_μ - l'‖ ≤ L * (2 * μ * ‖l - l'‖) :=
          mul_le_mul_of_nonneg_left hc2 hLip.1
        _ = 2 * μ * L * ‖l - l'‖ := by ring
    rw [outerRadialBound_def] at hs2
    linarith

/-- Repaired Proposition 1 (inner bound): for a compact star-shaped set `U` at `0` with
`L`-Lipschitz MGF `ϱ` and two nonzero interior samples `u, u' ∈ U`, let `l = ‖u‖⁻¹ • u` and
`l' = ‖u'‖⁻¹ • u'`. For any `μ ∈ [0, 1]` with `μ • l + (1 - μ) • l' ≠ 0`, setting
`l_μ = ‖μ • l + (1 - μ) • l'‖⁻¹ • (μ • l + (1 - μ) • l')`, `ϱ l_μ` satisfies both the exact
unit-sphere lower bound and the repaired chord lower bound with factor `2`. -/
theorem mgf_inner_bound [Nontrivial E] {U : Set E} {ϱ : E → ℝ} {L : ℝ}
    (hU : IsStarShapedWithMGF U 0 ϱ) (hLip : HasLipRadialMGF ϱ L)
    {u u' : E} (hu : u ∈ U) (hu0 : u ≠ 0) (hu' : u' ∈ U) (hu'0 : u' ≠ 0)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hw : μ • (‖u‖⁻¹ • u) + (1 - μ) • (‖u'‖⁻¹ • u') ≠ 0) :
    let l : E := ‖u‖⁻¹ • u
    let l' : E := ‖u'‖⁻¹ • u'
    let l_μ : E := ‖μ • l + (1 - μ) • l'‖⁻¹ • (μ • l + (1 - μ) • l')
    max 0 (max (‖u‖ - L * ‖l_μ - l‖) (‖u'‖ - L * ‖l_μ - l'‖)) ≤ ϱ l_μ ∧
      max 0 (max (‖u‖ - 2 * (1 - μ) * L * ‖l - l'‖) (‖u'‖ - 2 * μ * L * ‖l - l'‖)) ≤ ϱ l_μ := by
  intro l l' l_μ
  have hl_sph : l ∈ sphere (0 : E) 1 := sphere_mem_unit_smul hu0
  have hl'_sph : l' ∈ sphere (0 : E) 1 := sphere_mem_unit_smul hu'0
  have hlμ_sph : l_μ ∈ sphere (0 : E) 1 := sphere_mem_unit_smul hw
  obtain ⟨_, huniq⟩ := existsUnique_starMGF hU.isCompact hU.starConvex hU.center_mem
  have hϱ_u : ‖u‖ ≤ ϱ l := by
    rw [huniq ϱ hU l hl_sph]
    simpa [sub_zero] using (mem_iff_norm_sub_le_starMGF hU.isCompact hU.starConvex hu0).mp hu
  have hϱ_u' : ‖u'‖ ≤ ϱ l' := by
    rw [huniq ϱ hU l' hl'_sph]
    simpa [sub_zero] using (mem_iff_norm_sub_le_starMGF hU.isCompact hU.starConvex hu'0).mp hu'
  have hs1 : ‖u‖ - L * ‖l_μ - l‖ ≤ ϱ l_μ := by
    have hdiff := (abs_sub_le_iff.mp (hLip.2 l hl_sph l_μ hlμ_sph)).1
    rw [norm_sub_rev] at hdiff
    linarith
  have hs2 : ‖u'‖ - L * ‖l_μ - l'‖ ≤ ϱ l_μ := by
    have hdiff := (abs_sub_le_iff.mp (hLip.2 l' hl'_sph l_μ hlμ_sph)).1
    rw [norm_sub_rev] at hdiff
    linarith
  obtain ⟨hc1, hc2⟩ := sphere_normalize_sub_norm_le hl_sph hl'_sph hμ0 hμ1 hw
  refine ⟨max_le (hU.nonneg hlμ_sph) (max_le hs1 hs2),
    max_le (hU.nonneg hlμ_sph) (max_le ?_ ?_)⟩
  · have hmul : L * ‖l_μ - l‖ ≤ 2 * (1 - μ) * L * ‖l - l'‖ := by
      calc
        L * ‖l_μ - l‖ ≤ L * (2 * (1 - μ) * ‖l - l'‖) :=
          mul_le_mul_of_nonneg_left hc1 hLip.1
        _ = 2 * (1 - μ) * L * ‖l - l'‖ := by ring
    linarith
  · have hmul : L * ‖l_μ - l'‖ ≤ 2 * μ * L * ‖l - l'‖ := by
      calc
        L * ‖l_μ - l'‖ ≤ L * (2 * μ * ‖l - l'‖) :=
          mul_le_mul_of_nonneg_left hc2 hLip.1
        _ = 2 * μ * L * ‖l - l'‖ := by ring
    linarith

/-- Whenever `S_out ⊆ Uᶜ`, the outer sample approximation `outerApproxSet L S_out` contains `U`. -/
theorem outerApproxSet_superset [Nontrivial E] {U : Set E} {ϱ : E → ℝ} {L : ℝ}
    (hU : IsStarShapedWithMGF U 0 ϱ) (hLip : HasLipRadialMGF ϱ L)
    {S_out : Finset E} (hS : ∀ u ∈ S_out, u ∉ U) :
    U ⊆ outerApproxSet L S_out := by
  intro x hx
  by_cases hx0 : x = 0
  · rw [hx0]
    exact zero_mem_outerApproxSet L S_out
  · rw [mem_outerApproxSet_iff]
    refine Or.inr fun u hu ↦ ?_
    have hu_out : u ∉ U := hS u hu
    have hu0 : u ≠ 0 := fun h ↦ hu_out (h ▸ hU.center_mem)
    set l_x : E := ‖x‖⁻¹ • x
    set l_u : E := ‖u‖⁻¹ • u
    have hlx_sph : l_x ∈ sphere (0 : E) 1 := sphere_mem_unit_smul hx0
    have hlu_sph : l_u ∈ sphere (0 : E) 1 := sphere_mem_unit_smul hu0
    obtain ⟨_, huniq⟩ := existsUnique_starMGF hU.isCompact hU.starConvex hU.center_mem
    have hx_le : ‖x‖ ≤ ϱ l_x := by
      rw [huniq ϱ hU l_x hlx_sph]
      simpa [sub_zero] using (mem_iff_norm_sub_le_starMGF hU.isCompact hU.starConvex hx0).mp hx
    have hu_gt : ϱ l_u < ‖u‖ := by
      rw [huniq ϱ hU l_u hlu_sph]
      by_contra! hle
      exact hu_out ((mem_iff_norm_sub_le_starMGF hU.isCompact hU.starConvex hu0).mpr
        (by simpa [sub_zero] using hle))
    have hdiff := (abs_sub_le_iff.mp (hLip.2 l_x hlx_sph l_u hlu_sph)).1
    rw [outerRadialBound_def]
    linarith

/-- Whenever `S_in ⊆ U \ {0}`, the inner sample approximation `innerApproxSet L S_in` is
contained in `U`. -/
theorem innerApproxSet_subset [Nontrivial E] {U : Set E} {ϱ : E → ℝ} {L : ℝ}
    (hU : IsStarShapedWithMGF U 0 ϱ) (hLip : HasLipRadialMGF ϱ L)
    {S_in : Finset E} (hS : ∀ u ∈ S_in, u ∈ U ∧ u ≠ 0) :
    innerApproxSet L S_in ⊆ U := by
  intro x hx
  rw [mem_innerApproxSet_iff] at hx
  rcases hx with rfl | ⟨u, hu, hle⟩
  · exact hU.center_mem
  · by_cases hx0 : x = 0
    · exact hx0 ▸ hU.center_mem
    · obtain ⟨hu_in, hu0⟩ := hS u hu
      set l_x : E := ‖x‖⁻¹ • x
      set l_u : E := ‖u‖⁻¹ • u
      have hlx_sph : l_x ∈ sphere (0 : E) 1 := sphere_mem_unit_smul hx0
      have hlu_sph : l_u ∈ sphere (0 : E) 1 := sphere_mem_unit_smul hu0
      obtain ⟨_, huniq⟩ := existsUnique_starMGF hU.isCompact hU.starConvex hU.center_mem
      have hu_le : ‖u‖ ≤ ϱ l_u := by
        rw [huniq ϱ hU l_u hlu_sph]
        simpa [sub_zero] using
          (mem_iff_norm_sub_le_starMGF hU.isCompact hU.starConvex hu0).mp hu_in
      have hdiff := (abs_sub_le_iff.mp (hLip.2 l_u hlu_sph l_x hlx_sph)).1
      rw [norm_sub_rev] at hdiff
      rw [innerRadialBound_def] at hle
      have hx_le_sub : ‖x‖ ≤ ‖u‖ - L * ‖l_x - l_u‖ := by
        rcases le_max_iff.mp hle with h0 | hsub
        · linarith [norm_pos_iff.mpr hx0]
        · exact hsub
      have hx_le : ‖x‖ ≤ starMGF U 0 l_x := by
        rw [← huniq ϱ hU l_x hlx_sph]
        linarith
      exact (mem_iff_norm_sub_le_starMGF hU.isCompact hU.starConvex hx0).mpr
        (by simpa [sub_zero] using hx_le)

/-- Counterexample showing interior samples `u ∈ U` cannot yield outer bounds in Proposition 1:
for `U = closedBall (0 : ℝ) 2` (`ϱ ≡ 2`, `L = 0`) and `u = u' = 1 ∈ U`, the outer bound formula
evaluates to `1 < 2 = ϱ l_μ`. -/
theorem prop1_outer_mem_false :
    ∃ U : Set ℝ, ∃ ϱ : ℝ → ℝ, ∃ u u' : ℝ,
      IsStarShapedWithMGF U 0 ϱ ∧ HasLipRadialMGF ϱ 0 ∧ u ∈ U ∧ u' ∈ U ∧ u ≠ 0 ∧ u' ≠ 0 ∧
        ¬ (ϱ 1 ≤ min (‖u‖ + (1 - (1 / 2 : ℝ)) * 0 * ‖(1 : ℝ) - 1‖)
          (‖u'‖ + (1 / 2 : ℝ) * 0 * ‖(1 : ℝ) - 1‖)) := by
  refine ⟨closedBall (0 : ℝ) 2, fun _ ↦ 2, 1, 1, ?_, ⟨le_rfl, fun _ _ _ _ ↦ by simp⟩,
    by simp, by simp, one_ne_zero, one_ne_zero, ?_⟩
  · obtain ⟨h1, _⟩ := existsUnique_starMGF (isCompact_closedBall (0 : ℝ) 2)
      ((convex_closedBall (0 : ℝ) 2).starConvex (mem_closedBall_self (by norm_num)))
      (mem_closedBall_self (by norm_num))
    have h_eq : ∀ l ∈ sphere (0 : ℝ) 1, starMGF (closedBall (0 : ℝ) 2) 0 l = 2 := fun l hl ↦ by
      rw [starMGF_def]
      simpa using
        Convex.radialFun_closedBall (E := ℝ) (by norm_num) (mem_sphere_zero_iff_norm.mp hl)
    refine ⟨h1.1, h1.2.1, h1.2.2.1, fun _ _ ↦ by norm_num, ?_⟩
    rw [h1.2.2.2.2]
    ext x
    simp only [mem_starSegmentUnion_iff]
    exact exists_congr fun l ↦ and_congr_right fun hl ↦ by rw [h_eq l hl]
  · norm_num

/-- Counterexample showing exterior samples `u ∉ U` cannot yield inner bounds in Proposition 1:
for `U = closedBall (0 : ℝ) 1` (`ϱ ≡ 1`, `L = 0`) and `u = u' = 2 ∉ U`, the inner bound formula
evaluates to `2 > 1 = ϱ 1`. -/
theorem prop1_inner_notMem_false :
    ∃ U : Set ℝ, ∃ ϱ : ℝ → ℝ, ∃ u u' : ℝ,
      IsStarShapedWithMGF U 0 ϱ ∧ HasLipRadialMGF ϱ 0 ∧ u ∉ U ∧ u' ∉ U ∧
        ¬ (max 0 (max (‖u‖ - (1 - (1 / 2 : ℝ)) * 0 * ‖(1 : ℝ) - 1‖)
          (‖u'‖ - (1 / 2 : ℝ) * 0 * ‖(1 : ℝ) - 1‖)) ≤ ϱ 1) := by
  refine ⟨closedBall (0 : ℝ) 1, fun _ ↦ 1, 2, 2, ?_, ⟨le_rfl, fun _ _ _ _ ↦ by simp⟩,
    by simp, by simp, ?_⟩
  · obtain ⟨h1, _⟩ := existsUnique_starMGF (isCompact_closedBall (0 : ℝ) 1)
      ((convex_closedBall (0 : ℝ) 1).starConvex (mem_closedBall_self (by norm_num)))
      (mem_closedBall_self (by norm_num))
    have h_eq : ∀ l ∈ sphere (0 : ℝ) 1, starMGF (closedBall (0 : ℝ) 1) 0 l = 1 := fun l hl ↦ by
      rw [starMGF_def]
      simpa using Convex.radialFun_closedBall (E := ℝ) zero_le_one (mem_sphere_zero_iff_norm.mp hl)
    refine ⟨h1.1, h1.2.1, h1.2.2.1, fun _ _ ↦ zero_le_one, ?_⟩
    rw [h1.2.2.2.2]
    ext x
    simp only [mem_starSegmentUnion_iff]
    exact exists_congr fun l ↦ and_congr_right fun hl ↦ by rw [h_eq l hl]
  · norm_num

/-- Counterexample showing the un-doubled chord factor `(1 - μ) * L * ‖l - l'‖` in Proposition 1
fails on `EuclideanSpace ℝ (Fin 2)`: for the `1`-Lipschitz star body `ϱ(l) = 1 + ‖l - e₀‖`
(with `e₀ = (1, 0)`, `e₁ = (0, 1)`), exterior samples `u = (101/100) • e₀` and
`u' = (1 + √2 + 1/100) • e₁`, and `μ = 1/2`, `ϱ(l_{1/2}) = 1 + √(2 - √2) > 101/100 + √2 / 2`. -/
theorem prop1_chord_factor_false :
    let E := EuclideanSpace ℝ (Fin 2)
    let e₀ : E := WithLp.toLp 2 ![1, 0]
    let e₁ : E := WithLp.toLp 2 ![0, 1]
    let ϱ : E → ℝ := fun l ↦ 1 + ‖l - e₀‖
    let U : Set E := Convex.starSetOfSphereFun (fun u : sphere (0 : E) 1 ↦ ϱ u.1)
    let u : E := (101 / 100 : ℝ) • e₀
    let u' : E := (1 + Real.sqrt 2 + 1 / 100 : ℝ) • e₁
    let l : E := ‖u‖⁻¹ • u
    let l' : E := ‖u'‖⁻¹ • u'
    let l_half : E := ‖(1 / 2 : ℝ) • l + (1 - 1 / 2 : ℝ) • l'‖⁻¹ •
      ((1 / 2 : ℝ) • l + (1 - 1 / 2 : ℝ) • l')
    IsStarShapedWithMGF U 0 ϱ ∧ HasLipRadialMGF ϱ 1 ∧ u ∉ U ∧ u' ∉ U ∧
      ¬ (ϱ l_half ≤ min (‖u‖ + (1 - (1 / 2 : ℝ)) * 1 * ‖l - l'‖)
        (‖u'‖ + (1 / 2 : ℝ) * 1 * ‖l - l'‖)) := by
  intro E e₀ e₁ ϱ U u u' l l' l_half
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₁]
  have he₀_sph : e₀ ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr he₀_norm
  have he₁_sph : e₁ ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr he₁_norm
  have hϱ_nonneg : ∀ x : E, 0 ≤ ϱ x := fun x ↦ by dsimp [ϱ]; positivity
  have hϱ_pos : ∀ x : sphere (0 : E) 1, 0 < ϱ x.1 := fun x ↦ by dsimp [ϱ]; positivity
  have hϱ_cont : Continuous (fun x : sphere (0 : E) 1 ↦ ϱ x.1) :=
    continuous_const.add (continuous_subtype_val.sub continuous_const).norm
  have hSB : Convex.IsStarBody U := Convex.isStarBody_starSetOfSphereFun hϱ_cont hϱ_pos
  have hStar : IsStarShapedWithMGF U 0 ϱ := by
    obtain ⟨h1, _⟩ := existsUnique_starMGF hSB.isCompact hSB.starConvex hSB.zero_mem
    have h_eq : ∀ x ∈ sphere (0 : E) 1, starMGF U 0 x = ϱ x := fun x hx ↦ by
      rw [starMGF_def]
      simpa using Convex.radialFun_starSetOfSphereFun (fun y : sphere (0 : E) 1 ↦ hϱ_nonneg y.1)
        ⟨x, hx⟩
    refine ⟨h1.1, h1.2.1, h1.2.2.1, fun x _ ↦ hϱ_nonneg x, ?_⟩
    rw [h1.2.2.2.2]
    ext y
    simp only [mem_starSegmentUnion_iff]
    exact exists_congr fun x ↦ and_congr_right fun hx ↦ by rw [h_eq x hx]
  have hLip : HasLipRadialMGF ϱ 1 := by
    refine ⟨zero_le_one, fun x _ y _ ↦ ?_⟩
    dsimp [ϱ]
    rw [one_mul, add_sub_add_left_eq_sub]
    have hsub : (x - e₀) - (y - e₀) = x - y := by abel
    rw [← hsub]
    exact abs_norm_sub_norm_le (x - e₀) (y - e₀)
  have hu_norm : ‖u‖ = 101 / 100 := by
    dsimp [u]
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hu'_pos : 0 < (1 + Real.sqrt 2 + 1 / 100 : ℝ) := by positivity
  have hu'_norm : ‖u'‖ = 1 + Real.sqrt 2 + 1 / 100 := by
    dsimp [u']
    rw [norm_smul, he₁_norm, mul_one, Real.norm_of_nonneg hu'_pos.le]
  have hl_eq : l = e₀ := by
    dsimp [l, u]
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by norm_num), smul_smul]
    norm_num
  have hl'_eq : l' = e₁ := by
    dsimp [l', u']
    rw [norm_smul, he₁_norm, mul_one, Real.norm_of_nonneg hu'_pos.le, smul_smul,
      inv_mul_cancel₀ hu'_pos.ne', one_smul]
  have hu_out : u ∉ U := by
    intro hu_mem
    have hle := hu_mem ⟨e₀, he₀_sph⟩ (by simp [u, hu_norm])
    dsimp [ϱ] at hle
    rw [sub_self, norm_zero, add_zero, hu_norm] at hle
    norm_num at hle
  have hdiff_e : ‖e₁ - e₀‖ = Real.sqrt 2 := by
    have h0 : (e₁ - e₀) 0 = -1 := by
      change (0 : ℝ) - 1 = -1
      norm_num
    have h1 : (e₁ - e₀) 1 = 1 := by
      change (1 : ℝ) - 0 = 1
      norm_num
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    change Real.sqrt (‖(e₁ - e₀) 0‖ ^ 2 + ‖(e₁ - e₀) 1‖ ^ 2) = Real.sqrt 2
    rw [h0, h1]
    norm_num
  have hu'_out : u' ∉ U := by
    intro hu'_mem
    have hu'_mem_val : u' ∈ U := hu'_mem
    have hle := hu'_mem_val ⟨e₁, he₁_sph⟩ (by rw [hu'_norm])
    dsimp [ϱ] at hle
    rw [hdiff_e, hu'_norm] at hle
    linarith
  refine ⟨hStar, hLip, hu_out, hu'_out, ?_⟩
  have hsum_norm : ‖(1 / 2 : ℝ) • e₀ + (1 - 1 / 2 : ℝ) • e₁‖ = Real.sqrt 2 / 2 := by
    have h0 : ((1 / 2 : ℝ) • e₀ + (1 - 1 / 2 : ℝ) • e₁) 0 = 1 / 2 := by
      change (1 / 2 : ℝ) * 1 + (1 - 1 / 2 : ℝ) * 0 = 1 / 2
      norm_num
    have h1 : ((1 / 2 : ℝ) • e₀ + (1 - 1 / 2 : ℝ) • e₁) 1 = 1 / 2 := by
      change (1 / 2 : ℝ) * 0 + (1 - 1 / 2 : ℝ) * 1 = 1 / 2
      norm_num
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    change Real.sqrt (‖((1 / 2 : ℝ) • e₀ + (1 - 1 / 2 : ℝ) • e₁) 0‖ ^ 2 +
      ‖((1 / 2 : ℝ) • e₀ + (1 - 1 / 2 : ℝ) • e₁) 1‖ ^ 2) = Real.sqrt 2 / 2
    rw [h0, h1]
    have h12 : ‖(1 / 2 : ℝ)‖ ^ 2 + ‖(1 / 2 : ℝ)‖ ^ 2 = (1 / 2 : ℝ) := by norm_num
    rw [h12, Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hpos_s : 0 < Real.sqrt 2 := by positivity
    field_simp [hpos_s.ne']
    rw [Real.sq_sqrt (by norm_num)]
  have h_lhalf_diff : ‖l_half - e₀‖ = Real.sqrt (2 - Real.sqrt 2) := by
    have hpos_s : 0 < Real.sqrt 2 := by positivity
    have hsub_eq : l_half - e₀ =
        WithLp.toLp 2 ![Real.sqrt 2 / 2 - 1, Real.sqrt 2 / 2] := by
      have h_lhs : l_half = (Real.sqrt 2 / 2)⁻¹ • ((1 / 2 : ℝ) • e₀ + (1 - 1 / 2 : ℝ) • e₁) := by
        dsimp [l_half]
        rw [hl_eq, hl'_eq, hsum_norm]
      rw [h_lhs]
      ext i
      fin_cases i
      · change (Real.sqrt 2 / 2)⁻¹ * ((1 / 2 : ℝ) * 1 + (1 - 1 / 2 : ℝ) * 0) - 1 =
          Real.sqrt 2 / 2 - 1
        field_simp [hpos_s.ne']
        ring_nf
        rw [Real.sq_sqrt (by norm_num)]
        ring
      · change (Real.sqrt 2 / 2)⁻¹ * ((1 / 2 : ℝ) * 0 + (1 - 1 / 2 : ℝ) * 1) - 0 =
          Real.sqrt 2 / 2
        field_simp [hpos_s.ne']
        ring_nf
        rw [Real.sq_sqrt (by norm_num)]
    rw [hsub_eq, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    have hsq_id : (Real.sqrt 2 / 2 - 1) ^ 2 + (Real.sqrt 2 / 2) ^ 2 = 2 - Real.sqrt 2 := by
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      ring
    rw [hsq_id]
  intro hle
  have h1 : ϱ l_half ≤ ‖u‖ + (1 - (1 / 2 : ℝ)) * 1 * ‖l - l'‖ := hle.trans (min_le_left _ _)
  rw [show ϱ l_half = 1 + Real.sqrt (2 - Real.sqrt 2) from by dsimp [ϱ]; rw [h_lhalf_diff],
    hu_norm, hl_eq, hl'_eq, norm_sub_rev e₀ e₁, hdiff_e] at h1
  have hlt : 101 / 100 + (1 - 1 / 2 : ℝ) * 1 * Real.sqrt 2 < 1 + Real.sqrt (2 - Real.sqrt 2) := by
    have hs1 : Real.sqrt 2 < 141422 / 100000 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hs2 : (765 / 1000 : ℝ) < Real.sqrt (2 - Real.sqrt 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    linarith
  linarith

end ApproxBounds

/-! ### Lemma 2: Monotonicity and Hausdorff convergence of radial approximations -/

section HausdorffConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Inner approximations `innerApproxSet L S_in` are monotone in the interior sample set `S_in`. -/
theorem innerApproxSet_mono {L : ℝ} {S₁ S₂ : Finset E} (hsub : S₁ ⊆ S₂) :
    innerApproxSet L S₁ ⊆ innerApproxSet L S₂ := by
  intro x hx
  rw [mem_innerApproxSet_iff] at hx ⊢
  rcases hx with rfl | ⟨u, hu, hle⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨u, hsub hu, hle⟩

/-- Outer approximations `outerApproxSet L S_out` are antitone in the exterior sample set
`S_out`. -/
theorem outerApproxSet_anti {L : ℝ} {S₁ S₂ : Finset E} (hsub : S₁ ⊆ S₂) :
    outerApproxSet L S₂ ⊆ outerApproxSet L S₁ := by
  intro x hx
  rw [mem_outerApproxSet_iff] at hx ⊢
  rcases hx with rfl | hall
  · exact Or.inl rfl
  · exact Or.inr fun u hu ↦ hall u (hsub hu)

/-- Quantitative Hausdorff error bound (Lemma 2): if `U` is a compact star-shaped set at `0` with
`L`-Lipschitz MGF `ϱ` bounded below by `r_min > 0` on `Metric.sphere 0 1`, and finite sample
sets `S_in ⊆ U \ {0}` and `S_out ⊆ Uᶜ` are `ε`-nets of the boundary `{ϱ l • l | l ∈ sphere 0 1}`
with `0 < ε`, then both `innerApproxSet L S_in` and `outerApproxSet L S_out` have
Hausdorff distance at most `(1 + 2 * L / r_min) * ε` to `U`. -/
theorem hausdorffDist_inner_outer_approx_le [Nontrivial E] {U : Set E} {ϱ : E → ℝ} {L r_min ε : ℝ}
    (hU : IsStarShapedWithMGF U 0 ϱ) (hLip : HasLipRadialMGF ϱ L)
    (hr_pos : 0 < r_min) (hr_min : ∀ l ∈ sphere (0 : E) 1, r_min ≤ ϱ l)
    (hε_pos : 0 < ε)
    {S_in S_out : Finset E}
    (hS_in_sub : ∀ u ∈ S_in, u ∈ U ∧ u ≠ 0)
    (hS_out_sub : ∀ u ∈ S_out, u ∉ U)
    (hS_in_cov : ∀ l ∈ sphere (0 : E) 1, ∃ u ∈ S_in, ‖u - ϱ l • l‖ ≤ ε)
    (hS_out_cov : ∀ l ∈ sphere (0 : E) 1, ∃ u ∈ S_out, ‖u - ϱ l • l‖ ≤ ε) :
    Metric.hausdorffDist (innerApproxSet L S_in) U ≤ (1 + 2 * L / r_min) * ε ∧
      Metric.hausdorffDist U (outerApproxSet L S_out) ≤ (1 + 2 * L / r_min) * ε := by
  set η : ℝ := (1 + 2 * L / r_min) * ε
  have hη_nonneg : 0 ≤ η :=
    mul_nonneg (add_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_two hLip.1) hr_pos.le))
      hε_pos.le
  obtain ⟨_, huniq⟩ := existsUnique_starMGF hU.isCompact hU.starConvex hU.center_mem
  have h_in_sub : innerApproxSet L S_in ⊆ U := innerApproxSet_subset hU hLip hS_in_sub
  have h_out_sup : U ⊆ outerApproxSet L S_out := outerApproxSet_superset hU hLip hS_out_sub
  refine ⟨?_, ?_⟩
  · refine Metric.hausdorffDist_le_of_mem_dist hη_nonneg
      (fun x hx ↦ ⟨x, h_in_sub hx, by simp [hη_nonneg]⟩) fun y hy ↦ ?_
    by_cases hy0 : y = 0
    · exact ⟨0, zero_mem_innerApproxSet L S_in, by simp [hy0, hη_nonneg]⟩
    · set l : E := ‖y‖⁻¹ • y
      have hl_sph : l ∈ sphere (0 : E) 1 := sphere_mem_unit_smul hy0
      have hl_norm : ‖l‖ = 1 := mem_sphere_zero_iff_norm.mp hl_sph
      have hy_le : ‖y‖ ≤ ϱ l := by
        rw [huniq ϱ hU l hl_sph]
        simpa [sub_zero] using
          (mem_iff_norm_sub_le_starMGF hU.isCompact hU.starConvex hy0).mp hy
      obtain ⟨u, hu_mem, hu_close⟩ := hS_in_cov l hl_sph
      obtain ⟨_, hu0⟩ := hS_in_sub u hu_mem
      have hrl_ge : r_min ≤ ϱ l := hr_min l hl_sph
      have hrl_pos : 0 < ϱ l := lt_of_lt_of_le hr_pos hrl_ge
      have hrl_smul0 : ϱ l • l ≠ 0 :=
        smul_ne_zero hrl_pos.ne' (ne_zero_of_mem_sphere one_ne_zero ⟨l, hl_sph⟩)
      have hrl_norm : ‖ϱ l • l‖ = ϱ l := by
        rw [norm_smul, hl_norm, mul_one, Real.norm_of_nonneg hrl_pos.le]
      have hu_norm_ge : ϱ l - ε ≤ ‖u‖ := by
        have htri := norm_sub_norm_le (ϱ l • l) u
        rw [hrl_norm, norm_sub_rev] at htri
        linarith
      have hl_lu_diff : ‖l - ‖u‖⁻¹ • u‖ ≤ 2 * ε / r_min := by
        have hl_eq : l = ‖ϱ l • l‖⁻¹ • (ϱ l • l) := by
          rw [hrl_norm, smul_smul, inv_mul_cancel₀ hrl_pos.ne', one_smul]
        calc
          ‖l - ‖u‖⁻¹ • u‖
            = ‖‖ϱ l • l‖⁻¹ • (ϱ l • l) - ‖u‖⁻¹ • u‖ := by rw [← hl_eq]
          _ ≤ 2 * ‖ϱ l • l - u‖ / ‖ϱ l • l‖ := unitVector_sub_norm_le hrl_smul0 hu0
          _ ≤ 2 * ε / r_min := by
            rw [hrl_norm, norm_sub_rev]
            exact div_le_div₀ (by positivity) (by gcongr) hr_pos hrl_ge
      have h_ib : ϱ l - η ≤ innerRadialBound L u l := by
        rw [innerRadialBound_def]
        have h1 : ϱ l - η ≤ ‖u‖ - L * ‖l - ‖u‖⁻¹ • u‖ := by
          have hmul : L * ‖l - ‖u‖⁻¹ • u‖ ≤ L * (2 * ε / r_min) :=
            mul_le_mul_of_nonneg_left hl_lu_diff hLip.1
          have heq : L * (2 * ε / r_min) = (2 * L / r_min) * ε := by ring
          have heta : η = ε + (2 * L / r_min) * ε := by dsimp [η]; ring
          linarith
        exact h1.trans (le_max_right _ _)
      set t : ℝ := max 0 (‖y‖ - η)
      have ht_nonneg : 0 ≤ t := le_max_left 0 _
      set x : E := t • l
      have hx_mem : x ∈ innerApproxSet L S_in := by
        rw [mem_innerApproxSet_iff]
        rcases eq_or_lt_of_le ht_nonneg with ht0 | ht_pos
        · exact Or.inl (by simp [x, ← ht0])
        · refine Or.inr ⟨u, hu_mem, ?_⟩
          have hx_norm : ‖x‖ = t := by
            rw [norm_smul, hl_norm, mul_one, Real.norm_of_nonneg ht_nonneg]
          have hx_dir : ‖x‖⁻¹ • x = l := by
            rw [hx_norm, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
          rw [hx_dir, hx_norm]
          have ht_eq : t = ‖y‖ - η := by
            rcases max_choice (0 : ℝ) (‖y‖ - η) with ht0 | hteq
            · exact absurd ht0 ht_pos.ne'
            · exact hteq
          linarith
      refine ⟨x, hx_mem, ?_⟩
      rw [dist_eq_norm]
      have hy_eq : y = ‖y‖ • l := (norm_smul_inv_smul_self hy0).symm
      have habs : |‖y‖ - t| ≤ η := by
        change |‖y‖ - max 0 (‖y‖ - η)| ≤ η
        rcases max_choice (0 : ℝ) (‖y‖ - η) with ht0 | hteq
        · rw [ht0, sub_zero, abs_of_nonneg (norm_nonneg y)]
          have hle_sub : ‖y‖ - η ≤ 0 := ht0 ▸ le_max_right 0 (‖y‖ - η)
          linarith
        · rw [hteq, show ‖y‖ - (‖y‖ - η) = η from by ring, abs_of_nonneg hη_nonneg]
      calc
        ‖y - x‖ = ‖(‖y‖ - t) • l‖ := by
          conv_lhs => rw [hy_eq]
          rw [sub_smul]
        _ = |‖y‖ - t| := by rw [norm_smul, hl_norm, mul_one, Real.norm_eq_abs]
        _ ≤ η := habs
  · refine Metric.hausdorffDist_le_of_mem_dist hη_nonneg
      (fun y hy ↦ ⟨y, h_out_sup hy, by simp [hη_nonneg]⟩) fun x hx ↦ ?_
    by_cases hx0 : x = 0
    · exact ⟨0, hU.center_mem, by simp [hx0, hη_nonneg]⟩
    · set l : E := ‖x‖⁻¹ • x
      have hl_sph : l ∈ sphere (0 : E) 1 := sphere_mem_unit_smul hx0
      have hl_norm : ‖l‖ = 1 := mem_sphere_zero_iff_norm.mp hl_sph
      have hl0 : l ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨l, hl_sph⟩
      obtain ⟨u, hu_mem, hu_close⟩ := hS_out_cov l hl_sph
      have hu_out : u ∉ U := hS_out_sub u hu_mem
      have hu0 : u ≠ 0 := fun h ↦ hu_out (h ▸ hU.center_mem)
      have hrl_ge : r_min ≤ ϱ l := hr_min l hl_sph
      have hrl_pos : 0 < ϱ l := lt_of_lt_of_le hr_pos hrl_ge
      have hrl_smul0 : ϱ l • l ≠ 0 := smul_ne_zero hrl_pos.ne' hl0
      have hrl_norm : ‖ϱ l • l‖ = ϱ l := by
        rw [norm_smul, hl_norm, mul_one, Real.norm_of_nonneg hrl_pos.le]
      have hu_norm_le : ‖u‖ ≤ ϱ l + ε := by
        have htri := norm_add_le (ϱ l • l) (u - ϱ l • l)
        rw [add_sub_cancel, hrl_norm] at htri
        linarith
      have hl_lu_diff : ‖l - ‖u‖⁻¹ • u‖ ≤ 2 * ε / r_min := by
        have hl_eq : l = ‖ϱ l • l‖⁻¹ • (ϱ l • l) := by
          rw [hrl_norm, smul_smul, inv_mul_cancel₀ hrl_pos.ne', one_smul]
        calc
          ‖l - ‖u‖⁻¹ • u‖
            = ‖‖ϱ l • l‖⁻¹ • (ϱ l • l) - ‖u‖⁻¹ • u‖ := by rw [← hl_eq]
          _ ≤ 2 * ‖ϱ l • l - u‖ / ‖ϱ l • l‖ := unitVector_sub_norm_le hrl_smul0 hu0
          _ ≤ 2 * ε / r_min := by
            rw [hrl_norm, norm_sub_rev]
            exact div_le_div₀ (by positivity) (by gcongr) hr_pos hrl_ge
      have hx_ob : ‖x‖ ≤ outerRadialBound L u l := by
        rw [mem_outerApproxSet_iff] at hx
        exact hx.resolve_left hx0 u hu_mem
      have hx_le : ‖x‖ ≤ ϱ l + η := by
        rw [outerRadialBound_def] at hx_ob
        have hmul : L * ‖l - ‖u‖⁻¹ • u‖ ≤ L * (2 * ε / r_min) :=
          mul_le_mul_of_nonneg_left hl_lu_diff hLip.1
        have heq : L * (2 * ε / r_min) = (2 * L / r_min) * ε := by ring
        have heta : η = ε + (2 * L / r_min) * ε := by dsimp [η]; ring
        linarith
      set t : ℝ := min ‖x‖ (ϱ l)
      have ht_nonneg : 0 ≤ t := le_min (norm_nonneg x) hrl_pos.le
      set y : E := t • l
      have hy_mem : y ∈ U := by
        have hy_smul : (0 : E) + t • l ∈ U :=
          (smul_mem_iff_le_starMGF hU.isCompact hU.starConvex hU.center_mem hl0 ht_nonneg).mpr
            ((min_le_right ‖x‖ (ϱ l)).trans (huniq ϱ hU l hl_sph).le)
        rwa [zero_add] at hy_smul
      refine ⟨y, hy_mem, ?_⟩
      rw [dist_eq_norm]
      have hx_eq : x = ‖x‖ • l := (norm_smul_inv_smul_self hx0).symm
      have habs : |‖x‖ - t| ≤ η := by
        change |‖x‖ - min ‖x‖ (ϱ l)| ≤ η
        rcases min_choice ‖x‖ (ϱ l) with hteq | hteq
        · rw [hteq, sub_self, abs_zero]
          exact hη_nonneg
        · have hle_x : ϱ l ≤ ‖x‖ := hteq ▸ min_le_left ‖x‖ (ϱ l)
          rw [hteq, abs_of_nonneg (sub_nonneg.mpr hle_x)]
          linarith
      calc
        ‖x - y‖ = ‖(‖x‖ - t) • l‖ := by
          conv_lhs => rw [hx_eq]
          rw [sub_smul]
        _ = |‖x‖ - t| := by rw [norm_smul, hl_norm, mul_one, Real.norm_eq_abs]
        _ ≤ η := habs

/-- Convergence to `0` in Hausdorff distance (Lemma 2): as `ε n → 0` through positive radii,
both `Metric.hausdorffDist (innerApproxSet L (S_in n)) U` and
`Metric.hausdorffDist U (outerApproxSet L (S_out n))` converge to `0`. -/
theorem hausdorffDist_inner_outer_approx_tendsto_zero [Nontrivial E] {U : Set E} {ϱ : E → ℝ}
    {L r_min : ℝ} (hU : IsStarShapedWithMGF U 0 ϱ) (hLip : HasLipRadialMGF ϱ L)
    (hr_pos : 0 < r_min) (hr_min : ∀ l ∈ sphere (0 : E) 1, r_min ≤ ϱ l)
    {ι : Type*} {F : Filter ι} {ε : ι → ℝ}
    (hε_pos : ∀ᶠ i in F, 0 < ε i) (hε_tend : Tendsto ε F (𝓝 0))
    {S_in S_out : ι → Finset E}
    (hS_in_sub : ∀ᶠ i in F, ∀ u ∈ S_in i, u ∈ U ∧ u ≠ 0)
    (hS_out_sub : ∀ᶠ i in F, ∀ u ∈ S_out i, u ∉ U)
    (hS_in_cov : ∀ᶠ i in F, ∀ l ∈ sphere (0 : E) 1, ∃ u ∈ S_in i, ‖u - ϱ l • l‖ ≤ ε i)
    (hS_out_cov : ∀ᶠ i in F, ∀ l ∈ sphere (0 : E) 1, ∃ u ∈ S_out i, ‖u - ϱ l • l‖ ≤ ε i) :
    Tendsto (fun i ↦ Metric.hausdorffDist (innerApproxSet L (S_in i)) U) F (𝓝 0) ∧
      Tendsto (fun i ↦ Metric.hausdorffDist U (outerApproxSet L (S_out i))) F (𝓝 0) := by
  have h_upper : ∀ᶠ i in F,
      Metric.hausdorffDist (innerApproxSet L (S_in i)) U ≤ (1 + 2 * L / r_min) * ε i ∧
      Metric.hausdorffDist U (outerApproxSet L (S_out i)) ≤ (1 + 2 * L / r_min) * ε i := by
    filter_upwards [hε_pos, hS_in_sub, hS_out_sub, hS_in_cov, hS_out_cov] with
      i hpos hin hout hinc houtc
    exact hausdorffDist_inner_outer_approx_le hU hLip hr_pos hr_min hpos hin hout hinc houtc
  have h_lim : Tendsto (fun i ↦ (1 + 2 * L / r_min) * ε i) F (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hε_tend
  refine ⟨squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.hausdorffDist_nonneg)
      (h_upper.mono fun _ h ↦ h.1) h_lim,
    squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.hausdorffDist_nonneg)
      (h_upper.mono fun _ h ↦ h.2) h_lim⟩

end HausdorffConvergence

end Papers.arxiv_2310_15132
