module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Antal Joós,
"Covering the Crosspolytope with Crosspolytopes", arXiv:2305.00569 (v1),
https://arxiv.org/abs/2305.00569v1. Original paper copyright (c) 2023 Antal Joós,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2305_00569/README.md.
-/

public import PaperLib.Geometry.Convex.HomotheticCovering.Basic
public import PaperLib.Geometry.Convex.HomotheticCovering.ChordDistance
public import PaperLib.Geometry.Convex.HomotheticCovering.CrossPolytope
public import PaperLib.Geometry.Convex.HomotheticCovering.CrossPolytopeFacets

/-!
# Coverings of the Crosspolytope for $m \le 2d + 2$ and Hadwiger's Problem

Formalization of the small-cardinality covering functional theorems, facet-projection inclusion,
interior covering number, and Hadwiger's covering conjecture for the $d$-dimensional unit
crosspolytope $K^d = \{x \in \mathbb{R}^d : \|x\|_1 \le 1\}$ from Antal Joós,
"Covering the Crosspolytope with Crosspolytopes" (`arXiv:2305.00569v1`).

## Main declarations

- **Parallel-chord distance bounds**:
  `Papers.arxiv_2305_00569.half_minkowskiChordDist_unitCrossPolytope_le_of_segment_subset`,
  `Papers.arxiv_2305_00569.minkowskiChordDist_center_le_of_mem_homotheticTranslate`.
- **Covering functional for $m < 2d$**:
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_eq_one_of_lt_two_mul`.
- **Geometric facet-projection inclusion**:
  `Papers.arxiv_2305_00569.homotheticTranslate_one_sub_smul_eq_vadd`,
  `Papers.arxiv_2305_00569.homotheticTranslate_one_sub_smul_subset_self`,
  `Papers.arxiv_2305_00569.isCrossPolytopeFacet_inter_homotheticTranslate_subset`.
- **Covering functional for $m = 2d$ and the $d = 1$ boundary case**:
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul`,
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_of_four_le`,
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_one_two`,
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_one_two_ne`.
- **Interior covering number, parallelepiped classification, and Hadwiger's problem**:
  `Papers.arxiv_2305_00569.interiorCoveringNumber_unitCrossPolytope_eq_two_mul`,
  `Papers.arxiv_2305_00569.interiorCoveringNumber_unitCrossPolytope_le_two_mul`,
  `Papers.arxiv_2305_00569.isParallelepiped_unitCrossPolytope_iff`,
  `Papers.arxiv_2305_00569.hadwigerCoveringProblem_unitCrossPolytope_of_four_le`,
  `Papers.arxiv_2305_00569.hadwigerCoveringProblem_unitCrossPolytope`.
- **Covering functional for $m = 2d + 1, 2d + 2$ and $(2d + 2)$-point subset witness**:
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_add_two_of_two_le`,
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_add_one_of_two_le`,
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_add_one_or_two`,
  `Papers.arxiv_2305_00569.verticesAndAntipodalCenters`,
  `Papers.arxiv_2305_00569.card_verticesAndAntipodalCenters`,
  `Papers.arxiv_2305_00569.two_mul_sub_one_div_le_l1Norm_of_mem_verticesAndAntipodalCenters`,
  `Papers.arxiv_2305_00569.verticesAndAntipodalCenters_subset_biUnion_self`,
  `Papers.arxiv_2305_00569.verticesAndAntipodalCenters_covered_at_quarter`.

## Source correspondence (`arXiv:2305.00569v1`)

- Remarks 1 and 2 (`main.tex`, lines 198–204):
  `Papers.arxiv_2305_00569.half_minkowskiChordDist_unitCrossPolytope_le_of_segment_subset`,
  `Papers.arxiv_2305_00569.minkowskiChordDist_center_le_of_mem_homotheticTranslate`.
- `\label{thm:<2d}` (`main.tex`, lines 207–216):
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_eq_one_of_lt_two_mul`.
- `\label{lem:center is not covered}` (`main.tex`, lines 218–248):
  `Papers.arxiv_2305_00569.homotheticTranslate_one_sub_smul_eq_vadd`,
  `Papers.arxiv_2305_00569.homotheticTranslate_one_sub_smul_subset_self`,
  `Papers.arxiv_2305_00569.isCrossPolytopeFacet_inter_homotheticTranslate_subset`.
- `\label{thm:2d}` (`main.tex`, lines 250–261; abstract line 115):
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul`,
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_of_four_le`,
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_one_two`,
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_one_two_ne`.
- Corollary 1 (`main.tex`, lines 263–266):
  `Papers.arxiv_2305_00569.interiorCoveringNumber_unitCrossPolytope_le_two_mul`,
  `Papers.arxiv_2305_00569.interiorCoveringNumber_unitCrossPolytope_eq_two_mul`,
  `Papers.arxiv_2305_00569.isParallelepiped_unitCrossPolytope_iff`,
  `Papers.arxiv_2305_00569.hadwigerCoveringProblem_unitCrossPolytope_of_four_le`,
  `Papers.arxiv_2305_00569.hadwigerCoveringProblem_unitCrossPolytope`.
- `\label{thm:2d+2}` (`main.tex`, lines 268–278):
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_add_two_of_two_le`,
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_add_one_of_two_le`,
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_add_one_or_two`,
  `Papers.arxiv_2305_00569.verticesAndAntipodalCenters`,
  `Papers.arxiv_2305_00569.card_verticesAndAntipodalCenters`,
  `Papers.arxiv_2305_00569.two_mul_sub_one_div_le_l1Norm_of_mem_verticesAndAntipodalCenters`,
  `Papers.arxiv_2305_00569.verticesAndAntipodalCenters_subset_biUnion_self`,
  `Papers.arxiv_2305_00569.verticesAndAntipodalCenters_covered_at_quarter`.

## Formalization Notes

- **Statement discrepancy (`\label{thm:2d}`, `main.tex`, line 251)**: the body statement omits the
  dimension hypothesis $d \ge 2$ (stated as $d \ge 4$ in the abstract, line 115). At $d = 1$,
  $K^1 = [-1, 1]$ satisfies $\gamma_2^1(K^1) = 1/2 \ne 0 = (1 - 1)/1$, as formalized in
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_one_two` and
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_one_two_ne`. The formula
  $(d - 1)/d$ holds for all $d \ge 2$
  (`Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul`).
- **Proof discrepancy (`\label{thm:2d+2}`, `main.tex`, line 277)**: the proof restricts to the
  $(2d + 2)$-point subset $S$ consisting of the $2d$ vertices and the two antipodal facet centres
  $\pm (1/d, \ldots, 1/d)$. Although any two distinct points of $S$ have $\ell_1$-distance at least
  $2(d - 1)/d$
  (`Papers.arxiv_2305_00569.two_mul_sub_one_div_le_l1Norm_of_mem_verticesAndAntipodalCenters`),
  $2d + 2$ homothetic copies of $K^d$ at any positive ratio $\mu > 0$ (in particular
  $\mu = 1/4 < (d - 1)/d$) cover $S$ by placing one copy at each point of $S$
  (`Papers.arxiv_2305_00569.verticesAndAntipodalCenters_subset_biUnion_self`,
  `Papers.arxiv_2305_00569.verticesAndAntipodalCenters_covered_at_quarter`). The formal proof of
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_add_two_of_two_le`
  establishes the stated theorem for all $d \ge 2$ by prefix-sign induction over all $2^d$ facet
  centres.
- **Formalization note (`\label{lem:center is not covered}`, `main.tex`, line 219)**: the inclusion
  $F \cap (\lambda K^d + u) \subseteq \lambda F + (1 - \lambda) v$ holds for every $\lambda > 0$
  without needing $\lambda < 1$
  (`Papers.arxiv_2305_00569.isCrossPolytopeFacet_inter_homotheticTranslate_subset`);
  the upper bound $\lambda \le 1$ additionally ensures $\lambda F + (1 - \lambda) v \subseteq F$
  (`Papers.arxiv_2305_00569.homotheticTranslate_one_sub_smul_subset_self`).
-/

@[expose] public section

namespace Papers.arxiv_2305_00569

open Convex Set
open scoped Pointwise

/-! ### 1. Parallel-chord distance bounds for the unit crosspolytope -/

section ChordDistanceBounds

/-- If `p ≠ q` and `segment ℝ p q` lies in a positive-ratio homothetic translate
`homotheticTranslate (unitCrossPolytope d) lam u`, then `lam` is at least half the parallel-chord
distance `minkowskiChordDist (unitCrossPolytope d) p q`, which equals `l1Norm (p - q)`. -/
theorem half_minkowskiChordDist_unitCrossPolytope_le_of_segment_subset {d : ℕ}
    {p q u : EuclideanSpace ℝ (Fin d)} {lam : ℝ} (hpq : p ≠ q) (hlam : 0 < lam)
    (hseg : segment ℝ p q ⊆ homotheticTranslate (unitCrossPolytope d) lam u) :
    (1 / 2 : ℝ) * minkowskiChordDist (unitCrossPolytope d) p q ≤ lam ∧
      minkowskiChordDist (unitCrossPolytope d) p q = l1Norm (p - q) := by
  have hdist_ne : dist p q ≠ 0 := dist_ne_zero.mpr hpq
  have hl1_ne : l1Norm (p - q) ≠ 0 := l1Norm_eq_zero_iff.not.mpr (sub_ne_zero.mpr hpq)
  refine ⟨half_minkowskiChordDist_le_of_segment_subset (isConvexBody_unitCrossPolytope d) hlam hseg,
    ?_⟩
  rw [minkowskiChordDist_eq_of_ne hpq, maxParallelChordLength_unitCrossPolytope hpq]
  field_simp [hdist_ne, hl1_ne]

/-- If `p` lies in `homotheticTranslate (unitCrossPolytope d) lam c` with `0 < lam`, then
`minkowskiChordDist (unitCrossPolytope d) c p = l1Norm (c - p)` and `l1Norm (c - p) ≤ lam`. -/
theorem minkowskiChordDist_center_le_of_mem_homotheticTranslate {d : ℕ}
    {p c : EuclideanSpace ℝ (Fin d)} {lam : ℝ} (hlam : 0 < lam)
    (hp : p ∈ homotheticTranslate (unitCrossPolytope d) lam c) :
    minkowskiChordDist (unitCrossPolytope d) c p = l1Norm (c - p) ∧ l1Norm (c - p) ≤ lam := by
  rw [homotheticTranslate_unitCrossPolytope_eq hlam, mem_homotheticCrossPolytope_iff] at hp
  exact ⟨minkowskiChordDist_unitCrossPolytope_eq_l1Norm d c p, by rwa [l1Norm_sub_comm]⟩

end ChordDistanceBounds

/-! ### 2. Covering functional for $1 \le m < 2d$ -/

section LessThanTwoMul

/-- Whenever `1 ≤ m` and `m < 2 * d`, the `m`-covering functional of `unitCrossPolytope d` equals
`1`. -/
theorem coveringFunctional_unitCrossPolytope_eq_one_of_lt_two_mul {d m : ℕ}
    (hm₁ : 1 ≤ m) (hmd : m < 2 * d) :
    coveringFunctional (unitCrossPolytope d) m = 1 := by
  refine le_antisymm (coveringFunctional_le_one (unitCrossPolytope d) hm₁)
    (le_coveringFunctional_of_forall_isHomotheticCover hm₁ fun lam X hcov ↦ ?_)
  obtain ⟨hcard, hsub⟩ := (isHomotheticCover_unitCrossPolytope_iff hcov.lam_pos).mp hcov
  choose u huX hmem using fun p : Fin d × Bool ↦
    mem_iUnion₂.mp (hsub (crossVertex_mem_unitCrossPolytope p.1 p.2))
  have hcard_lt : Fintype.card X < Fintype.card (Fin d × Bool) := by
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  obtain ⟨p, q, hpq, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin d × Bool ↦ (⟨u r, huX r⟩ : X)) hcard_lt
  have hu_eq : u p = u q := congr_arg Subtype.val heq
  exact one_le_of_two_crossVertices_mem hpq (hmem p) (hu_eq ▸ hmem q)

end LessThanTwoMul

/-! ### 3. Geometric facet-projection inclusion -/

section FacetProjection

/-- The homothetic translate `homotheticTranslate F lam ((1 - lam) • v)` coincides with the
homothetic image `v +ᵥ (lam • (-v +ᵥ F))` of `F` with ratio `lam` and centre `v`. -/
theorem homotheticTranslate_one_sub_smul_eq_vadd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : Set E) (lam : ℝ) (v : E) :
    homotheticTranslate F lam ((1 - lam) • v) = v +ᵥ (lam • (-v +ᵥ F)) := by
  ext y
  simp only [mem_homotheticTranslate_iff, mem_vadd_set, mem_smul_set, vadd_eq_add]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨lam • (-v + x), ⟨-v + x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩, ?_⟩
  · rw [← hxy]; module
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x, hx, by module⟩

/-- If `F` is convex, `v ∈ F`, and `0 ≤ lam ≤ 1`, then the homothetic image
`homotheticTranslate F lam ((1 - lam) • v)` is contained in `F`. -/
theorem homotheticTranslate_one_sub_smul_subset_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : Set E} (hF : Convex ℝ F) {v : E} (hv : v ∈ F) {lam : ℝ}
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    homotheticTranslate F lam ((1 - lam) • v) ⊆ F := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_homotheticTranslate_iff.mp hy
  exact hF hv hx (sub_nonneg.mpr hlam₁) hlam₀ (sub_add_cancel 1 lam)

/-- For `1 ≤ d`, any geometric facet `F` of `unitCrossPolytope d`, any extreme point `v` of `F`,
and any positive-ratio homothetic translate `homotheticTranslate (unitCrossPolytope d) lam u`
containing `v`, the intersection `F ∩ homotheticTranslate (unitCrossPolytope d) lam u` is contained
in the homothetic image `homotheticTranslate F lam ((1 - lam) • v)` of `F` with ratio `lam` and
centre `v`. -/
theorem isCrossPolytopeFacet_inter_homotheticTranslate_subset {d : ℕ} (hd : 1 ≤ d)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : IsCrossPolytopeFacet F)
    {v u : EuclideanSpace ℝ (Fin d)} (hv : v ∈ F.extremePoints ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hv_mem : v ∈ homotheticTranslate (unitCrossPolytope d) lam u) :
    F ∩ homotheticTranslate (unitCrossPolytope d) lam u ⊆
      homotheticTranslate F lam ((1 - lam) • v) := by
  obtain ⟨σ, rfl⟩ := (isCrossPolytopeFacet_iff_exists_crossFacet hd).mp hF
  rw [extremePoints_crossFacet_eq σ] at hv
  obtain ⟨k, rfl⟩ := hv
  rw [homotheticTranslate_unitCrossPolytope_eq hlam] at hv_mem ⊢
  exact crossFacet_inter_homotheticCrossPolytope_subset hlam hv_mem

end FacetProjection

/-! ### 4. Exact covering functional for $m = 2d$ and the $d = 1$ boundary case -/

section TwoMulCover

private lemma l1Norm_le_two_mul_of_mem_homotheticCrossPolytope {d : ℕ} {lam : ℝ}
    {u x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ homotheticCrossPolytope lam u) (hy : y ∈ homotheticCrossPolytope lam u) :
    l1Norm (x - y) ≤ 2 * lam := by
  rw [mem_homotheticCrossPolytope_iff] at hx hy
  calc l1Norm (x - y) ≤ l1Norm (x - u) + l1Norm (u - y) := l1Norm_triangle x u y
    _ = l1Norm (x - u) + l1Norm (y - u) := by rw [l1Norm_sub_comm u y]
    _ ≤ lam + lam := add_le_add hx hy
    _ = 2 * lam := by ring

/-- For `2 ≤ d` and `m = 2 * d`, the covering functional of `unitCrossPolytope d` equals
`(d - 1) / d`. -/
theorem coveringFunctional_unitCrossPolytope_two_mul {d m : ℕ} (hd : 2 ≤ d) (hm : m = 2 * d) :
    coveringFunctional (unitCrossPolytope d) m = ((d : ℝ) - 1) / d := by
  classical
  subst hm
  refine coveringFunctional_eq_of_isHomotheticCover (isHomotheticCover_unitCrossPolytope_two_mul hd)
    fun lam X hcov ↦ ?_
  by_contra hlt; push Not at hlt
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hlam_lt_one : lam < 1 :=
    hlt.trans ((div_lt_one hd_pos).mpr (by linarith))
  obtain ⟨hcard, hsub⟩ := (isHomotheticCover_unitCrossPolytope_iff hcov.lam_pos).mp hcov
  choose g hgX hg_mem using fun p : Fin d × Bool ↦
    mem_iUnion₂.mp (hsub (crossVertex_mem_unitCrossPolytope p.1 p.2))
  have hg_inj : Function.Injective g := fun p q hpq ↦ by
    by_contra hne
    exact absurd (one_le_of_two_crossVertices_mem hne (hg_mem p) (hpq ▸ hg_mem q))
      (not_le.mpr hlam_lt_one)
  let V : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image g
  have hV_sub : V ⊆ X := Finset.image_subset_iff.mpr fun p _ ↦ hgX p
  have hV_card : V.card = 2 * d := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    omega
  have hVX : V = X := Finset.eq_of_subset_of_card_le hV_sub (by omega)
  have hc_mem : crossFacetCenter (fun _ : Fin d ↦ true) ∈ unitCrossPolytope d :=
    crossFacet_subset_unitCrossPolytope _ (crossFacetCenter_mem_crossFacet hd1 _)
  obtain ⟨u, huX, hcu⟩ := mem_iUnion₂.mp (hsub hc_mem)
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp (hVX.symm ▸ huX)
  exact crossFacetCenter_not_mem_of_crossVertex_mem hd1 hlt (hg_mem p) hcu

/-- For `4 ≤ d` and `m = 2 * d`, the covering functional of `unitCrossPolytope d` equals
`(d - 1) / d`. -/
theorem coveringFunctional_unitCrossPolytope_two_mul_of_four_le {d m : ℕ}
    (hd : 4 ≤ d) (hm : m = 2 * d) :
    coveringFunctional (unitCrossPolytope d) m = ((d : ℝ) - 1) / d :=
  coveringFunctional_unitCrossPolytope_two_mul (Nat.le_trans (by decide) hd) hm

/-- Boundary case `d = 1`: covering `unitCrossPolytope 1` (`[-1, 1]`) by `2` homothetic copies has
exact covering functional `1 / 2`. -/
theorem coveringFunctional_unitCrossPolytope_one_two :
    coveringFunctional (unitCrossPolytope 1) (2 * 1) = 1 / 2 := by
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hcov_half :
      IsHomotheticCover (unitCrossPolytope 1) (2 * 1) (1 / 2) (vertexShiftCenters 1 (1 / 2)) := by
    refine (isHomotheticCover_unitCrossPolytope_iff hhalf_pos).mpr
      ⟨card_vertexShiftCenters_le 1 (1 / 2), fun x hx ↦ ?_⟩
    rw [mem_unitCrossPolytope_iff, l1Norm_def, Fin.sum_univ_one] at hx
    have hx_bounds := abs_le.mp hx
    by_cases hx0 : 0 ≤ x 0
    · refine mem_iUnion₂.mpr ⟨(1 / 2 : ℝ) • crossVertex (0 : Fin 1) true,
        mem_vertexShiftCenters_iff.mpr ⟨0, true, rfl⟩, ?_⟩
      rw [mem_homotheticCrossPolytope_iff, l1Norm_def, Fin.sum_univ_one]
      simp only [PiLp.sub_apply, PiLp.smul_apply, crossVertex_apply, ↓reduceIte, signVal_true,
        smul_eq_mul, mul_one, abs_le]
      exact ⟨by linarith, by linarith⟩
    · refine mem_iUnion₂.mpr ⟨(1 / 2 : ℝ) • crossVertex (0 : Fin 1) false,
        mem_vertexShiftCenters_iff.mpr ⟨0, false, rfl⟩, ?_⟩
      rw [mem_homotheticCrossPolytope_iff, l1Norm_def, Fin.sum_univ_one]
      simp only [PiLp.sub_apply, PiLp.smul_apply, crossVertex_apply, ↓reduceIte, signVal_false,
        smul_eq_mul, mul_neg, mul_one, sub_neg_eq_add, abs_le]
      exact ⟨by linarith, by linarith⟩
  refine coveringFunctional_eq_of_isHomotheticCover hcov_half fun lam X hcov ↦ ?_
  obtain ⟨hcard, hsub⟩ := (isHomotheticCover_unitCrossPolytope_iff hcov.lam_pos).mp hcov
  let pts : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
    ![crossVertex (0 : Fin 1) false, 0, crossVertex (0 : Fin 1) true]
  have hpts_mem : ∀ i : Fin 3, pts i ∈ unitCrossPolytope 1 := fun i ↦ by
    fin_cases i
    · exact crossVertex_mem_unitCrossPolytope 0 false
    · exact zero_mem_unitCrossPolytope 1
    · exact crossVertex_mem_unitCrossPolytope 0 true
  choose u huX hmem using fun i : Fin 3 ↦ mem_iUnion₂.mp (hsub (hpts_mem i))
  have hcard_lt : Fintype.card X < Fintype.card (Fin 3) := by
    simp only [Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin 3 ↦ (⟨u k, huX k⟩ : X)) hcard_lt
  have hu_eq : u i = u j := congr_arg Subtype.val heq
  have hsep : (1 : ℝ) ≤ l1Norm (pts i - pts j) := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [pts]
    · dsimp [pts]; rw [l1Norm_crossVertex_sub_eq_two (by decide)]; norm_num
    · simp [pts]
    · exact absurd rfl hij
    · simp [pts]
    · dsimp [pts]; rw [l1Norm_crossVertex_sub_eq_two (by decide)]; norm_num
    · simp [pts]
    · exact absurd rfl hij
  have hbd := l1Norm_le_two_mul_of_mem_homotheticCrossPolytope (hmem i) (hu_eq ▸ hmem j)
  linarith

/-- Boundary witness at `d = 1`: `coveringFunctional (unitCrossPolytope 1) (2 * 1) ≠ (1 - 1) / 1`,
showing that the `(d - 1) / d` formula at `m = 2 * d` requires `2 ≤ d`. -/
theorem coveringFunctional_unitCrossPolytope_one_two_ne :
    coveringFunctional (unitCrossPolytope 1) (2 * 1) ≠ ((1 : ℝ) - 1) / 1 := by
  rw [coveringFunctional_unitCrossPolytope_one_two]
  norm_num

end TwoMulCover

/-! ### 5. Exact interior covering number, parallelepiped classification, and Hadwiger's problem -/

section HadwigerCrossPolytope

private lemma two_mul_lt_two_pow {d : ℕ} (hd : 3 ≤ d) : 2 * d < 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h2 : 2 ≤ 2 ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [Nat.pow_succ]
    omega

/-- For every `1 ≤ d`, the exact interior covering number of `unitCrossPolytope d` is `2 * d`. -/
theorem interiorCoveringNumber_unitCrossPolytope_eq_two_mul {d : ℕ} (hd : 1 ≤ d) :
    interiorCoveringNumber (unitCrossPolytope d) = 2 * d := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨⟨0, crossVertex ⟨0, hd⟩ true, fun h0 ↦ by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h0
    simp at this⟩⟩
  refine le_antisymm ?_ ?_
  · rw [interiorCoveringNumber_le_iff_coveringFunctional_lt_one (isConvexBody_unitCrossPolytope d)
      (by omega : 1 ≤ 2 * d)]
    rcases eq_or_lt_of_le hd with rfl | hd2
    · rw [coveringFunctional_unitCrossPolytope_one_two]; norm_num
    · rw [coveringFunctional_unitCrossPolytope_two_mul hd2 rfl]
      exact (div_lt_one (Nat.cast_pos.mpr hd)).mpr (by linarith)
  · by_contra hlt
    push Not at hlt
    set m : ℕ := interiorCoveringNumber (unitCrossPolytope d)
    have hm₁ : 1 ≤ m := interiorCoveringNumber_pos (isConvexBody_unitCrossPolytope d)
    have hlt1 :=
      (interiorCoveringNumber_le_iff_coveringFunctional_lt_one
        (isConvexBody_unitCrossPolytope d) hm₁).mp le_rfl
    rw [coveringFunctional_unitCrossPolytope_eq_one_of_lt_two_mul hm₁ hlt] at hlt1
    exact lt_irrefl (1 : ℝ) hlt1

/-- For `4 ≤ d`, the interior covering number of `unitCrossPolytope d` is at most `2 * d`. -/
theorem interiorCoveringNumber_unitCrossPolytope_le_two_mul {d : ℕ} (hd : 4 ≤ d) :
    interiorCoveringNumber (unitCrossPolytope d) ≤ 2 * d :=
  (interiorCoveringNumber_unitCrossPolytope_eq_two_mul (Nat.le_trans (by decide) hd)).le

/-- `unitCrossPolytope d` is an affine parallelepiped if and only if `d ≤ 2`. -/
theorem isParallelepiped_unitCrossPolytope_iff {d : ℕ} :
    IsParallelepiped (unitCrossPolytope d) ↔ d ≤ 2 := by
  refine ⟨fun hP ↦ ?_, fun hd ↦ ?_⟩
  · by_contra hgt
    have hd3 : 3 ≤ d := by omega
    have h1 := interiorCoveringNumber_eq_two_pow_of_isParallelepiped hP
    have h2 := interiorCoveringNumber_unitCrossPolytope_eq_two_mul (by omega : 1 ≤ d)
    have hlt := two_mul_lt_two_pow hd3
    omega
  · match d, hd with
    | 0, _ =>
      refine ⟨AffineEquiv.refl ℝ _, ?_⟩
      ext x
      simp [mem_unitCrossPolytope_iff, mem_symmUnitCube_iff, l1Norm_def]
    | 1, _ =>
      refine ⟨AffineEquiv.refl ℝ _, ?_⟩
      ext x
      simp only [AffineEquiv.coe_refl, image_id, mem_unitCrossPolytope_iff, mem_symmUnitCube_iff,
        l1Norm_def, Fin.sum_univ_one]
      exact ⟨fun h i ↦ by rwa [Subsingleton.elim i 0], fun h ↦ h 0⟩
    | 2, _ =>
      let eL : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        { toFun := fun u ↦ WithLp.toLp 2 ![(u 0 + u 1) / 2, (u 0 - u 1) / 2]
          invFun := fun x ↦ WithLp.toLp 2 ![x 0 + x 1, x 0 - x 1]
          map_add' := fun u v ↦ by
            ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun c u ↦ by
            ext i; fin_cases i <;> simp <;> ring
          left_inv := fun u ↦ by
            ext i; fin_cases i <;> simp <;> ring
          right_inv := fun x ↦ by
            ext i; fin_cases i <;> simp }
      refine ⟨eL.toAffineEquiv, ?_⟩
      ext x
      simp only [mem_image, mem_unitCrossPolytope_iff, mem_symmUnitCube_iff, l1Norm_def,
        Fin.sum_univ_two]
      refine ⟨fun hx ↦ ⟨eL.symm x, fun i ↦ ?_, eL.apply_symm_apply x⟩, ?_⟩
      · fin_cases i
        · change |x 0 + x 1| ≤ 1
          exact (abs_add_le (x 0) (x 1)).trans hx
        · change |x 0 - x 1| ≤ 1
          exact (abs_sub (x 0) (x 1)).trans hx
      · rintro ⟨u, hu, rfl⟩
        have h0 := abs_le.mp (hu 0)
        have h1 := abs_le.mp (hu 1)
        change |(u 0 + u 1) / 2| + |(u 0 - u 1) / 2| ≤ 1
        rcases abs_cases ((u 0 + u 1) / 2) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
          rcases abs_cases ((u 0 - u 1) / 2) with ⟨hb, _⟩ | ⟨hb, _⟩ <;> linarith
    | _ + 3, hd => omega

/-- Hadwiger's covering conjecture holds for `unitCrossPolytope d` in every dimension `4 ≤ d`:
`interiorCoveringNumber (unitCrossPolytope d) ≤ 2 ^ d`, and equality holds if and only if
`unitCrossPolytope d` is a parallelepiped (both sides are false for `4 ≤ d`). -/
theorem hadwigerCoveringProblem_unitCrossPolytope_of_four_le {d : ℕ} (hd : 4 ≤ d) :
    interiorCoveringNumber (unitCrossPolytope d) ≤ 2 ^ d ∧
      (interiorCoveringNumber (unitCrossPolytope d) = 2 ^ d ↔
        IsParallelepiped (unitCrossPolytope d)) := by
  have hle := interiorCoveringNumber_unitCrossPolytope_le_two_mul hd
  have hlt := two_mul_lt_two_pow (Nat.le_trans (by decide : 3 ≤ 4) hd)
  have hcov_lt : interiorCoveringNumber (unitCrossPolytope d) < 2 ^ d := lt_of_le_of_lt hle hlt
  exact ⟨hcov_lt.le,
    ⟨fun heq ↦ absurd heq hcov_lt.ne,
      fun hP ↦ absurd (interiorCoveringNumber_eq_two_pow_of_isParallelepiped hP) hcov_lt.ne⟩⟩

/-- Hadwiger's covering conjecture holds unconditionally for `unitCrossPolytope d` in every
dimension `d : ℕ`. -/
theorem hadwigerCoveringProblem_unitCrossPolytope (d : ℕ) :
    interiorCoveringNumber (unitCrossPolytope d) ≤ 2 ^ d ∧
      (interiorCoveringNumber (unitCrossPolytope d) = 2 ^ d ↔
        IsParallelepiped (unitCrossPolytope d)) := by
  by_cases hd2 : d ≤ 2
  · have hP : IsParallelepiped (unitCrossPolytope d) :=
      isParallelepiped_unitCrossPolytope_iff.mpr hd2
    have hcov : interiorCoveringNumber (unitCrossPolytope d) = 2 ^ d :=
      interiorCoveringNumber_eq_two_pow_of_isParallelepiped hP
    exact ⟨hcov.le, ⟨fun _ ↦ hP, fun _ ↦ hcov⟩⟩
  · have hd3 : 3 ≤ d := by omega
    have hcov : interiorCoveringNumber (unitCrossPolytope d) = 2 * d :=
      interiorCoveringNumber_unitCrossPolytope_eq_two_mul (by omega : 1 ≤ d)
    have hcov_lt : interiorCoveringNumber (unitCrossPolytope d) < 2 ^ d :=
      hcov.symm ▸ two_mul_lt_two_pow hd3
    exact ⟨hcov_lt.le,
      ⟨fun heq ↦ absurd heq hcov_lt.ne,
        fun hP ↦ absurd (interiorCoveringNumber_eq_two_pow_of_isParallelepiped hP) hcov_lt.ne⟩⟩

end HadwigerCrossPolytope

/-! ### 6. Exact covering functional for $m = 2d + 1, 2d + 2$ and the $(2d + 2)$-point witness -/

section TwoMulAddTwo

private def prefixSign (d k : ℕ) : Fin d → Bool := fun i ↦ decide (k ≤ i.val)

private lemma l1Norm_crossFacetCenter_sub_antipodal {d : ℕ} (hd : 1 ≤ d) (σ : Fin d → Bool) :
    l1Norm (crossFacetCenter σ - crossFacetCenter (fun i ↦ !σ i)) = 2 := by
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  rw [l1Norm_crossFacetCenter_sub_eq hd]
  have hfilt : (Finset.univ.filter fun i : Fin d ↦ σ i ≠ !σ i) = Finset.univ :=
    Finset.filter_eq_self.mpr fun i _ ↦ by cases σ i <;> decide
  rw [hfilt, Finset.card_univ, Fintype.card_fin]
  field_simp [hd_ne]

private lemma l1Norm_crossFacetCenter_sub_of_unique_eq {d : ℕ} (hd : 1 ≤ d)
    {σ₁ σ₂ : Fin d → Bool} {k : Fin d} (huniq : ∀ i : Fin d, σ₁ i = σ₂ i ↔ i = k) :
    l1Norm (crossFacetCenter σ₁ - crossFacetCenter σ₂) = 2 * ((d : ℝ) - 1) / d := by
  rw [l1Norm_crossFacetCenter_sub_eq hd]
  have hfilt : (Finset.univ.filter fun i : Fin d ↦ σ₁ i ≠ σ₂ i) = Finset.univ.erase k := by
    ext i
    simp [huniq i]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hd, Nat.cast_one]
  ring

/-- For every `2 ≤ d`, the `(2 * d + 2)`-covering functional of `unitCrossPolytope d` equals
`(d - 1) / d`. -/
theorem coveringFunctional_unitCrossPolytope_two_mul_add_two_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    coveringFunctional (unitCrossPolytope d) (2 * d + 2) = ((d : ℝ) - 1) / d := by
  classical
  have hle : coveringFunctional (unitCrossPolytope d) (2 * d + 2) ≤ ((d : ℝ) - 1) / d :=
    (coveringFunctional_anti (unitCrossPolytope d) (by omega : 1 ≤ 2 * d) (by omega)).trans
      (coveringFunctional_le_of_isHomotheticCover (isHomotheticCover_unitCrossPolytope_two_mul hd))
  refine le_antisymm hle
    (le_coveringFunctional_of_forall_isHomotheticCover (by omega : 1 ≤ 2 * d + 2) fun μ X hcov ↦ ?_)
  by_contra hμ
  push Not at hμ
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hμ_lt_one : μ < 1 := hμ.trans ((div_lt_one hd_pos).mpr (by linarith))
  obtain ⟨hcard, hsub⟩ := (isHomotheticCover_unitCrossPolytope_iff hcov.lam_pos).mp hcov
  choose g hgX hg_mem using fun p : Fin d × Bool ↦
    mem_iUnion₂.mp (hsub (crossVertex_mem_unitCrossPolytope p.1 p.2))
  have hg_inj : Function.Injective g := fun p q hpq ↦ by
    by_contra hne
    exact absurd (one_le_of_two_crossVertices_mem hne (hg_mem p) (hpq ▸ hg_mem q))
      (not_le.mpr hμ_lt_one)
  let V : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image g
  have hV_sub : V ⊆ X := Finset.image_subset_iff.mpr fun p _ ↦ hgX p
  have hV_card : V.card = 2 * d := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    omega
  set R : Finset (EuclideanSpace ℝ (Fin d)) := X \ V with hR_def
  have hR_card : R.card ≤ 2 := by
    have := Finset.card_sdiff_add_card_eq_card hV_sub
    rw [← hR_def] at this
    omega
  have hcov_center : ∀ σ : Fin d → Bool,
      ∃ u ∈ R, crossFacetCenter σ ∈ homotheticCrossPolytope μ u := fun σ ↦ by
    obtain ⟨u, huX, hcu⟩ := mem_iUnion₂.mp
      (hsub (crossFacet_subset_unitCrossPolytope σ (crossFacetCenter_mem_crossFacet hd1 σ)))
    refine ⟨u, Finset.mem_sdiff.mpr ⟨huX, fun huV ↦ ?_⟩, hcu⟩
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp huV
    exact crossFacetCenter_not_mem_of_crossVertex_mem hd1 hμ (hg_mem p) hcu
  have hantipodal : ∀ (σ : Fin d → Bool) (u : EuclideanSpace ℝ (Fin d)),
      crossFacetCenter σ ∈ homotheticCrossPolytope μ u →
      crossFacetCenter (fun i ↦ !σ i) ∉ homotheticCrossPolytope μ u := fun σ u h1 h2 ↦ by
    have hbd := l1Norm_le_two_mul_of_mem_homotheticCrossPolytope h1 h2
    rw [l1Norm_crossFacetCenter_sub_antipodal hd1 σ] at hbd
    linarith
  obtain ⟨u₁, hu₁R, h_true⟩ := hcov_center (fun _ ↦ true)
  obtain ⟨u₂, hu₂R, h_false⟩ := hcov_center (fun _ ↦ false)
  have hu₁₂ : u₁ ≠ u₂ := fun heq ↦
    hantipodal (fun _ ↦ true) u₁ h_true (by simpa [heq] using h_false)
  have hpair_sub : ({u₁, u₂} : Finset (EuclideanSpace ℝ (Fin d))) ⊆ R := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hu₁R
    · exact (Finset.mem_singleton.mp hu') ▸ hu₂R
  have hpair_card : ({u₁, u₂} : Finset (EuclideanSpace ℝ (Fin d))).card = 2 :=
    Finset.card_pair hu₁₂
  have hR_eq : ({u₁, u₂} : Finset (EuclideanSpace ℝ (Fin d))) = R :=
    Finset.eq_of_subset_of_card_le hpair_sub (by omega)
  have hcov_two : ∀ σ : Fin d → Bool,
      crossFacetCenter σ ∈ homotheticCrossPolytope μ u₁ ∨
        crossFacetCenter σ ∈ homotheticCrossPolytope μ u₂ := fun σ ↦ by
    obtain ⟨u, huR, hcu⟩ := hcov_center σ
    rw [← hR_eq] at huR
    rcases Finset.mem_insert.mp huR with rfl | hu'
    · exact Or.inl hcu
    · exact Or.inr ((Finset.mem_singleton.mp hu') ▸ hcu)
  have hprefix : ∀ k : ℕ, k ≤ d →
      crossFacetCenter (prefixSign d k) ∈ homotheticCrossPolytope μ u₁ := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : prefixSign d 0 = fun _ ↦ true := funext fun i ↦ by simp [prefixSign]
      rwa [h0]
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.le_of_succ_le hk)
      let τ : Fin d → Bool := fun i ↦ !(prefixSign d (k + 1) i)
      have huniq : ∀ i : Fin d, prefixSign d k i = τ i ↔ i = ⟨k, hk⟩ := fun i ↦ by
        simp only [prefixSign, τ, Fin.ext_iff]
        by_cases hlt : i.val < k
        · have h1 : ¬ k ≤ i.val := by omega
          have h2 : ¬ k + 1 ≤ i.val := by omega
          have hne : i.val ≠ k := by omega
          simp [h1, h2, hne]
        · by_cases heq : i.val = k
          · simp [heq]
          · have h1 : k ≤ i.val := by omega
            have h2 : k + 1 ≤ i.val := by omega
            simp [h1, h2, heq]
      have hτ_not_u₁ : crossFacetCenter τ ∉ homotheticCrossPolytope μ u₁ := fun hτu₁ ↦ by
        have hbd := l1Norm_le_two_mul_of_mem_homotheticCrossPolytope hprev hτu₁
        rw [l1Norm_crossFacetCenter_sub_of_unique_eq hd1 huniq, mul_div_assoc] at hbd
        linarith
      have hτ_u₂ : crossFacetCenter τ ∈ homotheticCrossPolytope μ u₂ :=
        (hcov_two τ).resolve_left hτ_not_u₁
      have hnext_not_u₂ : crossFacetCenter (prefixSign d (k + 1)) ∉
          homotheticCrossPolytope μ u₂ := by
        have hflip : prefixSign d (k + 1) = fun i ↦ !τ i := funext fun i ↦ by simp [τ]
        rw [hflip]
        exact hantipodal τ u₂ hτ_u₂
      exact (hcov_two (prefixSign d (k + 1))).resolve_right hnext_not_u₂
  have hd_sign : prefixSign d d = fun _ ↦ false := funext fun i ↦ by
    simp [prefixSign, not_le.mpr i.isLt]
  have hfalse_u₁ : crossFacetCenter (fun _ ↦ false) ∈ homotheticCrossPolytope μ u₁ :=
    hd_sign ▸ hprefix d le_rfl
  exact hantipodal (fun _ ↦ true) u₁ h_true (by simpa using hfalse_u₁)

/-- For every `2 ≤ d`, the `(2 * d + 1)`-covering functional of `unitCrossPolytope d` equals
`(d - 1) / d`. -/
theorem coveringFunctional_unitCrossPolytope_two_mul_add_one_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    coveringFunctional (unitCrossPolytope d) (2 * d + 1) = ((d : ℝ) - 1) / d :=
  le_antisymm
    ((coveringFunctional_anti (unitCrossPolytope d) (by omega : 1 ≤ 2 * d) (by omega)).trans_eq
      (coveringFunctional_unitCrossPolytope_two_mul hd rfl))
    ((coveringFunctional_unitCrossPolytope_two_mul_add_two_of_two_le hd).symm.trans_le
      (coveringFunctional_anti (unitCrossPolytope d) (by omega : 1 ≤ 2 * d + 1) (by omega)))

/-- For `4 ≤ d` and `m = 2 * d + 1` or `m = 2 * d + 2`, the covering functional of
`unitCrossPolytope d` equals `(d - 1) / d`. -/
theorem coveringFunctional_unitCrossPolytope_two_mul_add_one_or_two {d m : ℕ} (hd : 4 ≤ d)
    (hm : m = 2 * d + 1 ∨ m = 2 * d + 2) :
    coveringFunctional (unitCrossPolytope d) m = ((d : ℝ) - 1) / d := by
  rcases hm with rfl | rfl
  · exact coveringFunctional_unitCrossPolytope_two_mul_add_one_of_two_le
      (Nat.le_trans (by decide) hd)
  · exact coveringFunctional_unitCrossPolytope_two_mul_add_two_of_two_le
      (Nat.le_trans (by decide) hd)

/-- The finite subset of `unitCrossPolytope d` consisting of all `2 * d` vertices together with the
two antipodal facet centres `crossFacetCenter (fun _ ↦ true)` and
`crossFacetCenter (fun _ ↦ false)`. -/
noncomputable def verticesAndAntipodalCenters (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  @Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _))
    (crossFacetCenter (fun _ ↦ true))
    (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _))
      (crossFacetCenter (fun _ ↦ false))
      (@Finset.image _ _ (Classical.decEq _)
        (fun p : Fin d × Bool ↦ crossVertex p.1 p.2) Finset.univ))

theorem verticesAndAntipodalCenters_def (d : ℕ) :
    verticesAndAntipodalCenters d =
      @Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _))
        (crossFacetCenter (fun _ ↦ true))
        (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _))
          (crossFacetCenter (fun _ ↦ false))
          (@Finset.image _ _ (Classical.decEq _)
            (fun p : Fin d × Bool ↦ crossVertex p.1 p.2) Finset.univ)) := rfl

@[simp, grind =] theorem mem_verticesAndAntipodalCenters_iff {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ verticesAndAntipodalCenters d ↔
      (∃ i : Fin d, ∃ b : Bool, crossVertex i b = x) ∨
        x = crossFacetCenter (fun _ ↦ true) ∨ x = crossFacetCenter (fun _ ↦ false) := by
  have : DecidableEq (EuclideanSpace ℝ (Fin d)) := Classical.decEq _
  rw [verticesAndAntipodalCenters_def]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  exact ⟨fun h ↦ h.elim (Or.inr ∘ Or.inl) (fun h' ↦ h'.elim (Or.inr ∘ Or.inr) Or.inl),
    fun h ↦ h.elim (Or.inr ∘ Or.inr) (fun h' ↦ h'.elim Or.inl (Or.inr ∘ Or.inl))⟩

/-- For `2 ≤ d`, `verticesAndAntipodalCenters d` has exact cardinality `2 * d + 2`. -/
theorem card_verticesAndAntipodalCenters {d : ℕ} (hd : 2 ≤ d) :
    (verticesAndAntipodalCenters d).card = 2 * d + 2 := by
  let : DecidableEq (EuclideanSpace ℝ (Fin d)) := Classical.decEq _
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hpos_dist : (0 : ℝ) < 2 * ((d : ℝ) - 1) / d := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_pos (by linarith) hd_pos
  have hcenter_ne_vertex : ∀ (σ : Fin d → Bool) (i : Fin d) (b : Bool),
      crossFacetCenter σ ≠ crossVertex i b := fun σ i b heq ↦ by
    have hge := l1Norm_crossFacetCenter_sub_crossVertex_ge hd1 σ i b
    rw [heq, sub_self, l1Norm_zero] at hge
    linarith
  have hcenters_ne : crossFacetCenter (fun _ : Fin d ↦ true) ≠
      crossFacetCenter (fun _ : Fin d ↦ false) := fun heq ↦ by
    have hfun := congr_fun (crossFacetCenter_injective hd1 heq) ⟨0, hd1⟩
    simp at hfun
  let V : Finset (EuclideanSpace ℝ (Fin d)) :=
    Finset.univ.image (fun p : Fin d × Bool ↦ crossVertex p.1 p.2)
  have hnot_false : crossFacetCenter (fun _ ↦ false) ∉ V := by
    intro hmem
    obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hmem
    exact hcenter_ne_vertex _ p.1 p.2 hp.symm
  have hnot_true : crossFacetCenter (fun _ ↦ true) ∉
      insert (crossFacetCenter (fun _ ↦ false)) V := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact hcenters_ne h1
    · obtain ⟨p, -, hp⟩ := Finset.mem_image.mp h2
      exact hcenter_ne_vertex _ p.1 p.2 hp.symm
  have hV_card : V.card = 2 * d := by
    rw [Finset.card_image_of_injective _ crossVertex_injective,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  rw [verticesAndAntipodalCenters_def]
  change (insert (crossFacetCenter (fun _ ↦ true))
    (insert (crossFacetCenter (fun _ ↦ false)) V)).card = 2 * d + 2
  rw [Finset.card_insert_of_notMem hnot_true, Finset.card_insert_of_notMem hnot_false, hV_card]

/-- Any two distinct points of `verticesAndAntipodalCenters d` (`1 ≤ d`) lie at $\ell_1$-distance at
least `2 * (d - 1) / d`. -/
theorem two_mul_sub_one_div_le_l1Norm_of_mem_verticesAndAntipodalCenters {d : ℕ} (hd : 1 ≤ d)
    {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ verticesAndAntipodalCenters d) (hy : y ∈ verticesAndAntipodalCenters d)
    (hxy : x ≠ y) :
    2 * ((d : ℝ) - 1) / d ≤ l1Norm (x - y) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hle2 : 2 * ((d : ℝ) - 1) / d ≤ 2 :=
    (div_le_iff₀ hd_pos).mpr (by linarith)
  rw [mem_verticesAndAntipodalCenters_iff] at hx hy
  rcases hx with ⟨i, b, rfl⟩ | rfl | rfl <;> rcases hy with ⟨j, b', rfl⟩ | rfl | rfl
  · have hne : (i, b) ≠ (j, b') := fun h ↦ hxy (by cases h; rfl)
    rw [l1Norm_crossVertex_sub_eq_two hne]
    exact hle2
  · rw [l1Norm_sub_comm]
    exact l1Norm_crossFacetCenter_sub_crossVertex_ge hd _ i b
  · rw [l1Norm_sub_comm]
    exact l1Norm_crossFacetCenter_sub_crossVertex_ge hd _ i b
  · exact l1Norm_crossFacetCenter_sub_crossVertex_ge hd _ j b'
  · exact absurd rfl hxy
  · have h2 := l1Norm_crossFacetCenter_sub_antipodal hd (fun _ : Fin d ↦ true)
    simpa using h2 ▸ hle2
  · exact l1Norm_crossFacetCenter_sub_crossVertex_ge hd _ j b'
  · rw [l1Norm_sub_comm]
    have h2 := l1Norm_crossFacetCenter_sub_antipodal hd (fun _ : Fin d ↦ true)
    simpa using h2 ▸ hle2
  · exact absurd rfl hxy

/-- For `2 ≤ d` and any positive ratio `0 < μ`, the `(2 * d + 2)`-element set
`verticesAndAntipodalCenters d` is covered by `2 * d + 2` homothetic copies of
`unitCrossPolytope d` of ratio `μ` centred at the points of `verticesAndAntipodalCenters d`
themselves. -/
theorem verticesAndAntipodalCenters_subset_biUnion_self {d : ℕ} (hd : 2 ≤ d) {μ : ℝ}
    (hμ : 0 < μ) :
    (verticesAndAntipodalCenters d).card = 2 * d + 2 ∧
      (verticesAndAntipodalCenters d : Set (EuclideanSpace ℝ (Fin d))) ⊆
        ⋃ u ∈ verticesAndAntipodalCenters d, homotheticTranslate (unitCrossPolytope d) μ u := by
  refine ⟨card_verticesAndAntipodalCenters hd, fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, ?_⟩⟩
  rw [homotheticTranslate_unitCrossPolytope_eq hμ, mem_homotheticCrossPolytope_iff, sub_self,
    l1Norm_zero]
  exact hμ.le

/-- Concrete witness for `2 ≤ d` at ratio `μ = 1 / 4 < (d - 1) / d`: the `(2 * d + 2)`-element
set `verticesAndAntipodalCenters d` is covered by `2 * d + 2` homothetic translates of
`unitCrossPolytope d` of ratio `1 / 4`. -/
theorem verticesAndAntipodalCenters_covered_at_quarter {d : ℕ} (hd : 2 ≤ d) :
    (1 / 4 : ℝ) < ((d : ℝ) - 1) / d ∧
      (verticesAndAntipodalCenters d).card = 2 * d + 2 ∧
      (verticesAndAntipodalCenters d : Set (EuclideanSpace ℝ (Fin d))) ⊆
        ⋃ u ∈ verticesAndAntipodalCenters d,
          homotheticTranslate (unitCrossPolytope d) (1 / 4) u := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlt : (1 / 4 : ℝ) < ((d : ℝ) - 1) / d := (lt_div_iff₀ hd_pos).mpr (by linarith)
  exact ⟨hlt, verticesAndAntipodalCenters_subset_biUnion_self hd (by norm_num)⟩

end TwoMulAddTwo

end Papers.arxiv_2305_00569
