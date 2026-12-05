module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Åsmund Hausken Sande, Johan S. Wind,
   "Minimal Convex Environmental Contours", arXiv:2308.01753, https://arxiv.org/abs/2308.01753.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_01753.CubedHypersphere
public import Papers.arxiv_2308_01753.HausdorffConvergence
public import Papers.arxiv_2308_01753.PlanarExamples
public import Papers.arxiv_2308_01753.PlanarPerimeter
public import Papers.arxiv_2308_01753.TriangleExamples

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Main Results Synthesis, Reliability Reduction, and LP Discrepancy Witnesses

Synthesis of the main results of Sande and Wind, *"Minimal Convex Environmental Contours"*
(`arXiv:2308.01753`), together with the separating-hyperplane reliability reduction from Section 1
and Section 5 (Example 5.3), the three-dimensional cubed hypersphere convergence regime from
Section 5 (Example 5.4), and counterexample witnesses for the boundary assumptions omitted in
Section 4.2 (Proposition 4.2 and Corollary 4.3):

- **Reliability separating-hyperplane reduction (Section 1, Example 5.3)**:
  `prob_mem_le_prob_inner_ge_of_disjoint_convex` and `naiveContour_eq_empty_of_sum_neg`.
- **Two-dimensional uniform-grid main theorem (Section 2)**:
  `circleUniform_thresholds_le_of_fortyFive_le` and `planarUniform_main_theorem` combining
  uniform planar quadrature (`isEpsilonAccurate_circleUniform`, `dispersion_circleUniform_lt`),
  2D perimeter-LP equivalence (`isLP2DOptimal_uniform_iff_min_perimeter`,
  `isLP2DOptimal_uniform_iff_min_croftonPerimeter`, `croftonPerimeter_BPrime_eq_sum_sideLength`),
  and discrete-to-continuous inflation near-optimality in both mean width and Crofton perimeter
  (`inflateBody_mem_contNearOpt_of_mem_discNearOpt`,
  `inflateBody_univ_mem_contNearOpt_of_mem_discNearOpt`).
- **Discrepancy witnesses for Section 4.2 (Proposition 4.2, Corollary 4.3)**:
  `exists_isLPOptimal_weight_zero_strict_gap` (slack inequalities $H_{\mathcal{B}^*}(u_i) < B_i$
  and $H_{\mathcal{B}'}(u_i) < B_i$ on a positively spanning grid when $w_i = 0$) and
  `exists_BPrime_not_compact_not_positiveSpan` (unboundedness of $\mathcal{B}'$ on a
  $3$-direction positive-weight grid when $\{u_i\}$ does not positively span $\mathbb{R}^2$).
- **Three-dimensional and asymptotic cubed hypersphere guarantees (Example 5.4,
  Theorem 6.9)**: `roundSphereVolume_two`, `cubedSphere_finThree_thresholds_le`, and
  `cubedSphere_asymptotic_convergence`.

## Main declarations

- `prob_mem_le_prob_inner_ge_of_disjoint_convex`, `naiveContour_eq_empty_of_sum_neg`.
- `circleUniform_thresholds_le_of_fortyFive_le`, `planarUniform_main_theorem`.
- `exists_isLPOptimal_weight_zero_strict_gap`, `exists_BPrime_not_compact_not_positiveSpan`.
- `roundSphereVolume_two`, `cubedSphere_finThree_thresholds_le`,
  `cubedSphere_asymptotic_convergence`
  (all in `Papers.arxiv_2308_01753`).

## Source correspondence

Compiled source `main.tex` (`arXiv:2308.01753`):

- Section 1 (lines 217, 226–228) & Example 5.3 (lines 878–893):
  `prob_mem_le_prob_inner_ge_of_disjoint_convex`, `naiveContour_eq_empty_of_sum_neg`.
- Section 2 (lines 236–246):
  `circleUniform_thresholds_le_of_fortyFive_le`, `planarUniform_main_theorem`.
- Section 4.2 (Proposition 4.2, lines 468–496; Corollary 4.3, lines 499–511):
  `exists_isLPOptimal_weight_zero_strict_gap`, `exists_BPrime_not_compact_not_positiveSpan`.
- Section 5 (Example 5.4, lines 903–907) & Section 6.3 (Theorem 6.9, lines
  1170–1225): `roundSphereVolume_two`, `cubedSphere_finThree_thresholds_le`,
  `cubedSphere_asymptotic_convergence`.

## Formalization notes

1. In `main.tex` (Proposition 4.2 and Corollary 4.3,
   Section 4.2), the identities $B(\mathcal{B}^*, u_i) = B_i$ and $B(\mathcal{B}', u_i) = B_i$ are
   stated for all $i = 1, \dots, m$ for any optimal LP solution, without assuming $w_i > 0$. When
   $w_i = 0$ (which can occur in `reweightWeights`), $B_i$ is unconstrained from above in the LP
   objective, so an optimal solution on a positively spanning direction grid can satisfy both
   $H_{\mathcal{B}^*}(u_i) < B_i$ and $H_{\mathcal{B}'}(u_i) < B_i$
   (`exists_isLPOptimal_weight_zero_strict_gap`).
2. In `main.tex` (Corollary 4.3, Section 4.2),
   $\mathcal{B}' = \bigcap_{i=1}^m \Pi^-(u_i, B_i)$ is claimed to define an $(\mathcal{S}, C)$-valid
   contour (hence compact) without requiring $\{u_i\}_{i=1}^m$ to positively span $\mathbb{R}^N$.
   When positive spanning fails, $\mathcal{B}'$ is unbounded
   (`exists_BPrime_not_compact_not_positiveSpan`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2308_01753

/-! ### 1. Separating-Hyperplane Reliability Reduction and Naive Noise Failure -/

section ReliabilityReduction

variable {N : ℕ}

/-- Separating-hyperplane reliability reduction (Section 1 and Example 5.3): if `K` is
continuously valid for `C` (`K ∈ contFeasible C`) and every directional exceedance event
`{w | C u ≤ ⟪w, u⟫}` has probability at most `p_e` under a probability measure `P`, then every
closed convex failure set `F` disjoint from `K` has probability `P.real F ≤ p_e`. -/
theorem prob_mem_le_prob_inner_ge_of_disjoint_convex [NeZero N]
    (P : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure P]
    {K : ConvexBody (EuclideanSpace ℝ (Fin N))}
    {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} (hK : K ∈ contFeasible C)
    {p_e : ℝ} (hquant : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      P.real {w : EuclideanSpace ℝ (Fin N) | C u ≤ ⟪w, u.1⟫_ℝ} ≤ p_e)
    {F : Set (EuclideanSpace ℝ (Fin N))} (hF_conv : Convex ℝ F) (hF_closed : IsClosed F)
    (hdisj : Disjoint (K : Set (EuclideanSpace ℝ (Fin N))) F) :
    P.real F ≤ p_e := by
  rcases F.eq_empty_or_nonempty with rfl | hF_ne
  · obtain ⟨u₀, hu₀⟩ :=
      (NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin N))).mpr (zero_le_one : (0 : ℝ) ≤ 1)
    have hnonneg : 0 ≤ P.real {w : EuclideanSpace ℝ (Fin N) | C ⟨u₀, hu₀⟩ ≤ ⟪w, u₀⟫_ℝ} :=
      measureReal_nonneg
    simpa only [measureReal_empty] using hnonneg.trans (hquant ⟨u₀, hu₀⟩)
  · obtain ⟨f, a, b, hfK, hab, hfF⟩ :=
      geometric_hahn_banach_compact_closed K.convex K.isCompact hF_conv hF_closed hdisj
    let y : EuclideanSpace ℝ (Fin N) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm f
    have hfy : ∀ x : EuclideanSpace ℝ (Fin N), f x = ⟪x, y⟫_ℝ := fun x ↦ by
      dsimp only [y]
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    have hy_ne : y ≠ 0 := by
      intro hy0
      obtain ⟨x₀, hx₀⟩ := K.nonempty
      obtain ⟨w₀, hw₀⟩ := hF_ne
      have hx_lt := hfK x₀ hx₀
      have hw_gt := hfF w₀ hw₀
      rw [hfy, hy0, inner_zero_right] at hx_lt hw_gt
      linarith
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
    let u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
      ⟨‖y‖⁻¹ • y, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
          inv_mul_cancel₀ hy_pos.ne']⟩
    have hCu_lt : C u < ‖y‖⁻¹ * b := by
      have hK_le : K.innerSupportFun u.1 ≤ ‖y‖⁻¹ * a := by
        refine ConvexBody.innerSupportFun_le_iff.mpr fun x hx ↦ ?_
        dsimp only [u]
        rw [real_inner_smul_right, ← hfy]
        exact mul_le_mul_of_nonneg_left (hfK x hx).le (inv_nonneg.mpr hy_pos.le)
      have hab_mul : ‖y‖⁻¹ * a < ‖y‖⁻¹ * b :=
        mul_lt_mul_of_pos_left hab (inv_pos.mpr hy_pos)
      exact (hK u).trans_lt (hK_le.trans_lt hab_mul)
    have hF_sub : F ⊆ {w : EuclideanSpace ℝ (Fin N) | C u ≤ ⟪w, u.1⟫_ℝ} := by
      intro w hw
      change C u ≤ ⟪w, u.1⟫_ℝ
      dsimp only [u]
      rw [real_inner_smul_right, ← hfy]
      have hwb : ‖y‖⁻¹ * b < ‖y‖⁻¹ * f w :=
        mul_lt_mul_of_pos_left (hfF w hw) (inv_pos.mpr hy_pos)
      linarith
    exact (measureReal_mono hF_sub).trans (hquant u)

/-- If noisy quantile estimates satisfy `C u₀ + C (-u₀) < 0` in some direction `u₀`, the naive
half-space intersection `naiveContour C` is empty (Example 5.3, Figure 3). -/
theorem naiveContour_eq_empty_of_sum_neg {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ}
    (u₀ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (hneg : C u₀ + C (-u₀) < 0) :
    naiveContour C = ∅ := by
  ext x
  simp only [mem_naiveContour, mem_empty_iff_false, iff_false]
  intro hx
  have h1 : ⟪u₀.1, x⟫_ℝ ≤ C u₀ := hx u₀
  have h2 : ⟪(-u₀).1, x⟫_ℝ ≤ C (-u₀) := hx (-u₀)
  change ⟪-u₀.1, x⟫_ℝ ≤ C (-u₀) at h2
  rw [inner_neg_left] at h2
  linarith

end ReliabilityReduction

/-! ### 2. Main Results in Two Dimensions (Section 2) -/

section PlanarMainTheorem

/-- For every uniform planar grid size `m ≥ 45`, both the quadrature accuracy `π / (2 m)` and the
dispersion of `circleUniformPt m` are at most `1 / (10 √2)`. -/
theorem circleUniform_thresholds_le_of_fortyFive_le {m : ℕ} (hm : 45 ≤ m) :
    Real.pi / (2 * (m : ℝ)) ≤ 1 / (10 * Real.sqrt 2) ∧
      dispersion (Set.range (circleUniformPt m)) ≤ 1 / (10 * Real.sqrt 2) := by
  have : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge : (45 : ℝ) ≤ m := by exact_mod_cast hm
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt2_lt : Real.sqrt 2 < 1415 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpi_lt : Real.pi < 31416 / 10000 := by
    linarith [Real.pi_lt_d4]
  have hprod_lt : 10 * Real.sqrt 2 * Real.pi < 45 := by nlinarith [Real.pi_pos]
  have hpi_m_le : Real.pi / (m : ℝ) ≤ 1 / (10 * Real.sqrt 2) := by
    rw [div_le_div_iff₀ hm_pos (by positivity)]
    nlinarith
  have hhalf_le : Real.pi / (2 * (m : ℝ)) ≤ Real.pi / (m : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hm_pos]
    nlinarith [Real.pi_pos]
  have hdisp_le : dispersion (Set.range (circleUniformPt m)) ≤ Real.pi / (m : ℝ) :=
    (dispersion_circleUniform_lt m).le
  exact ⟨hhalf_le.trans hpi_m_le, hdisp_le.trans hpi_m_le⟩

/-- **Main Result in Two Dimensions (Section 2)**: for any $L_C$-Lipschitz
constraint $C : S^1 \to \mathbb{R}$ ($L_C \ge 0$) and $m \ge 45$ evenly spaced directions:
1. The 2D perimeter-LP and general LP admit a common optimal polyhedral contour
   $\mathcal{B}' \in \mathcal{D}^0$ minimizing both discrete mean width and perimeter.
2. Inflating $\mathcal{B}'$ along the sample directions by
   $e = \delta (L_C + 12\sqrt{2}\|C\|_\infty) = \mathcal{O}(\frac{1}{m}(L_C + \|C\|_\infty))$
   yields a continuously valid contour $\mathcal{B}^e \in \mathcal{C}^\infty$ whose mean width
   exceeds $2 V^{\mathrm{CP}}$ by at most $\mathcal{O}(\frac{1}{m}(L_C + \|C\|_\infty))$.
3. Inflating $\mathcal{B}'$ uniformly in all directions by $e$ yields a continuously valid
   near-optimal contour at Hausdorff distance $e$ from $\mathcal{B}'$. -/
theorem planarUniform_main_theorem {m : ℕ} (hm : 45 ≤ m)
    {C : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ} {L_C : ℝ} (hLC : 0 ≤ L_C)
    (hlip : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, |C x - C y| ≤ L_C * ‖x.1 - y.1‖) :
    let u := circleUniformPt m
    let θ := uniformPlanarAngles m
    let w : Fin m → ℝ := fun _ ↦ 1 / (m : ℝ)
    let δ := dispersion (Set.range u)
    let ε := Real.pi / (2 * (m : ℝ))
    let e := δ * (L_C + 12 * Real.sqrt 2 * sphereSupNorm C)
    ∃ (B : Fin m → ℝ) (hne : (BPrime u B).Nonempty)
      (hspan : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∃ i : Fin m, 0 < ⟪v.1, (u i).1⟫_ℝ),
      IsLP2DOptimal C θ w B ∧
      BPrimeBody u B hne hspan ∈ discNearOpt C u w 0 ∧
      croftonPerimeter (BPrime u B) = ∑ i : Fin m, sideLength θ B i ∧
      (crossingPointPolygon θ B).perimeter = croftonPerimeter (BPrime u B) ∧
      (∀ B', IsLP2DFeasible C θ B' →
        croftonPerimeter (BPrime u B) ≤
          croftonPerimeter (BPrime (fun j ↦ planarUnitDir (θ j)) B')) ∧
      e ≤ (Real.pi / (m : ℝ)) * (L_C + 12 * Real.sqrt 2 * sphereSupNorm C) ∧
      ∃ (he : 0 ≤ e)
        (hspan_r : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ∃ w' ∈ Set.range u, 0 < ⟪v.1, w'.1⟫_ℝ),
        inflateBody (BPrimeBody u B hne hspan) (Set.range u) e he hspan_r ∈ contFeasible C ∧
        meanWidth (inflateBody (BPrimeBody u B hne hspan) (Set.range u) e he hspan_r) ≤
          2 * contOptVal C + 2 * (4 * e + 32 * Real.sqrt 2 * sphereSupNorm C * ε) ∧
        croftonPerimeter
          (inflateBody (BPrimeBody u B hne hspan) (Set.range u) e he hspan_r :
            Set (EuclideanSpace ℝ (Fin 2))) ≤
          2 * Real.pi * contOptVal C +
            2 * Real.pi * (4 * e + 32 * Real.sqrt 2 * sphereSupNorm C * ε) ∧
        (∀ K ∈ contFeasible C,
          croftonPerimeter
            (inflateBody (BPrimeBody u B hne hspan) (Set.range u) e he hspan_r :
              Set (EuclideanSpace ℝ (Fin 2))) ≤
            croftonPerimeter (K : Set (EuclideanSpace ℝ (Fin 2))) +
              2 * Real.pi * (4 * e + 32 * Real.sqrt 2 * sphereSupNorm C * ε)) ∧
        inflateBody (BPrimeBody u B hne hspan) Set.univ e he positiveSpan_univ ∈
          contNearOpt C (e + 32 * Real.sqrt 2 * sphereSupNorm C * ε) ∧
        croftonPerimeter
          (inflateBody (BPrimeBody u B hne hspan) Set.univ e he positiveSpan_univ :
            Set (EuclideanSpace ℝ (Fin 2))) ≤
          2 * Real.pi * contOptVal C +
            2 * Real.pi * (e + 32 * Real.sqrt 2 * sphereSupNorm C * ε) ∧
        dist (inflateBody (BPrimeBody u B hne hspan) Set.univ e he positiveSpan_univ)
          (BPrimeBody u B hne hspan) = e := by
  have : NeZero m := ⟨by omega⟩
  have hm3 : 3 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hθ : IsOrderedPlanarMesh (uniformPlanarAngles m) :=
    isOrderedPlanarMesh_uniformPlanarAngles hm3
  have hw : ∀ i : Fin m, 0 ≤ (1 / (m : ℝ)) := fun _ ↦ by positivity
  obtain ⟨B, hopt2d⟩ := exists_isLP2DOptimal (C := C) hθ hw
  have hu_eq : circleUniformPt m = fun i ↦ planarUnitDir (uniformPlanarAngles m i) :=
    funext fun k ↦ circleUniformPt_eq_planarUnitDir m k
  have hne_mesh : (BPrime (fun i ↦ planarUnitDir (uniformPlanarAngles m i)) B).Nonempty :=
    BPrime_nonempty_of_sideLength_nonneg hθ hopt2d.1.1
  have hspan_mesh : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ i : Fin m, 0 < ⟪v.1, (planarUnitDir (uniformPlanarAngles m i)).1⟫_ℝ :=
    positiveSpan_of_isOrderedPlanarMesh hθ
  have hne : (BPrime (circleUniformPt m) B).Nonempty := hu_eq ▸ hne_mesh
  have hspan : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ i : Fin m, 0 < ⟪v.1, (circleUniformPt m i).1⟫_ℝ := hu_eq ▸ hspan_mesh
  have hKDP_near : BPrimeBody (circleUniformPt m) B hne hspan ∈
      discNearOpt C (circleUniformPt m) (fun _ ↦ 1 / (m : ℝ)) 0 := by
    have h := BPrimeBody_mem_discNearOpt_of_isLP2DOptimal hθ hw hopt2d
    simpa only [← hu_eq] using h
  obtain ⟨hε_le, hδ_le⟩ := circleUniform_thresholds_le_of_fortyFive_le hm
  have hq := isEpsilonAccurate_circleUniform m
  have hM : 0 ≤ sphereSupNorm C := sphereSupNorm_nonneg C
  have hδ0 : 0 ≤ dispersion (Set.range (circleUniformPt m)) :=
    dispersion_nonneg (Set.range_nonempty _)
  have he : 0 ≤ dispersion (Set.range (circleUniformPt m)) *
      (L_C + 12 * Real.sqrt 2 * sphereSupNorm C) := by positivity
  have hspan_r : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ w' ∈ Set.range (circleUniformPt m), 0 < ⟪v.1, w'.1⟫_ℝ :=
    positiveSpan_range_of_dispersion_le hδ_le
  have he_bound : dispersion (Set.range (circleUniformPt m)) *
      (L_C + 12 * Real.sqrt 2 * sphereSupNorm C) ≤
      (Real.pi / (m : ℝ)) * (L_C + 12 * Real.sqrt 2 * sphereSupNorm C) :=
    mul_le_mul_of_nonneg_right (dispersion_circleUniform_lt m).le (by positivity)
  have hdisc_near := inflateBody_mem_contNearOpt_of_mem_discNearOpt hLC hlip hq hε_le hδ_le
    le_rfl hKDP_near
  have hcont_near := inflateBody_univ_mem_contNearOpt_of_mem_discNearOpt hLC hlip hq hε_le hδ_le
    le_rfl hKDP_near
  simp only [add_zero, zero_add, Nat.cast_ofNat] at hdisc_near hcont_near
  have hper_eq : croftonPerimeter (BPrime (circleUniformPt m) B) =
      ∑ i : Fin m, sideLength (uniformPlanarAngles m) B i := by
    rw [hu_eq]
    exact croftonPerimeter_BPrime_eq_sum_sideLength hθ hopt2d.1.1
  have hpoly_eq : (crossingPointPolygon (uniformPlanarAngles m) B).perimeter =
      croftonPerimeter (BPrime (circleUniformPt m) B) := by
    rw [hu_eq]
    exact (croftonPerimeter_BPrime_eq_perimeter_crossingPointPolygon hθ hopt2d.1.1).symm
  have hper_opt : ∀ B', IsLP2DFeasible C (uniformPlanarAngles m) B' →
      croftonPerimeter (BPrime (circleUniformPt m) B) ≤
        croftonPerimeter (BPrime (fun j ↦ planarUnitDir (uniformPlanarAngles m j)) B') := by
    rw [hu_eq]
    exact ((isLP2DOptimal_uniform_iff_min_croftonPerimeter hm3 C B).mpr hopt2d).2
  have hmw_le :
      meanWidth (inflateBody (BPrimeBody (circleUniformPt m) B hne hspan)
        (Set.range (circleUniformPt m))
        (dispersion (Set.range (circleUniformPt m)) *
          (L_C + 12 * Real.sqrt 2 * sphereSupNorm C)) he hspan_r) ≤
        2 * contOptVal C +
          2 * (4 * (dispersion (Set.range (circleUniformPt m)) *
            (L_C + 12 * Real.sqrt 2 * sphereSupNorm C)) +
            32 * Real.sqrt 2 * sphereSupNorm C * (Real.pi / (2 * (m : ℝ)))) := by
    have hmr := hdisc_near.2
    rw [meanWidth_def]
    linarith
  have hcrofton_disc :
      croftonPerimeter
        (inflateBody (BPrimeBody (circleUniformPt m) B hne hspan)
          (Set.range (circleUniformPt m))
          (dispersion (Set.range (circleUniformPt m)) *
            (L_C + 12 * Real.sqrt 2 * sphereSupNorm C)) he hspan_r :
          Set (EuclideanSpace ℝ (Fin 2))) ≤
        2 * Real.pi * contOptVal C +
          2 * Real.pi * (4 * (dispersion (Set.range (circleUniformPt m)) *
            (L_C + 12 * Real.sqrt 2 * sphereSupNorm C)) +
            32 * Real.sqrt 2 * sphereSupNorm C * (Real.pi / (2 * (m : ℝ)))) := by
    rw [croftonPerimeter_coe_eq_pi_mul_meanWidth]
    nlinarith [Real.pi_pos]
  have hcrofton_all : ∀ K ∈ contFeasible C,
      croftonPerimeter
        (inflateBody (BPrimeBody (circleUniformPt m) B hne hspan)
          (Set.range (circleUniformPt m))
          (dispersion (Set.range (circleUniformPt m)) *
            (L_C + 12 * Real.sqrt 2 * sphereSupNorm C)) he hspan_r :
          Set (EuclideanSpace ℝ (Fin 2))) ≤
        croftonPerimeter (K : Set (EuclideanSpace ℝ (Fin 2))) +
          2 * Real.pi * (4 * (dispersion (Set.range (circleUniformPt m)) *
            (L_C + 12 * Real.sqrt 2 * sphereSupNorm C)) +
            32 * Real.sqrt 2 * sphereSupNorm C * (Real.pi / (2 * (m : ℝ)))) := by
    intro K hK
    have hK_le : 2 * Real.pi * contOptVal C ≤
        croftonPerimeter (K : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [croftonPerimeter_coe_eq_two_pi_mul_meanRadius K]
      exact mul_le_mul_of_nonneg_left (contOptVal_le_meanRadius hK) Real.two_pi_pos.le
    linarith
  have hcrofton_univ :
      croftonPerimeter
        (inflateBody (BPrimeBody (circleUniformPt m) B hne hspan) Set.univ
          (dispersion (Set.range (circleUniformPt m)) *
            (L_C + 12 * Real.sqrt 2 * sphereSupNorm C)) he positiveSpan_univ :
          Set (EuclideanSpace ℝ (Fin 2))) ≤
        2 * Real.pi * contOptVal C +
          2 * Real.pi * (dispersion (Set.range (circleUniformPt m)) *
            (L_C + 12 * Real.sqrt 2 * sphereSupNorm C) +
            32 * Real.sqrt 2 * sphereSupNorm C * (Real.pi / (2 * (m : ℝ)))) := by
    rw [croftonPerimeter_coe_eq_two_pi_mul_meanRadius]
    have hmr_u := hcont_near.2
    nlinarith [Real.pi_pos]
  exact ⟨B, hne, hspan, hopt2d, hKDP_near, hper_eq, hpoly_eq, hper_opt, he_bound, he, hspan_r,
    hdisc_near.1, hmw_le, hcrofton_disc, hcrofton_all, hcont_near, hcrofton_univ,
    dist_inflateBody_univ_eq _ he⟩

end PlanarMainTheorem

/-! ### 3. Discrepancy Witnesses for Section 4.2 (Proposition 4.2, Corollary 4.3) -/

section DiscreteLPErrata

private lemma isEpsilonAccurate_two_of_sum_weights_eq_one {N m : ℕ} [NeZero N]
    {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1} {w : Fin m → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    IsEpsilonAccurate u w 2 := by
  refine ⟨hw0, fun L f hL hlip ↦ ?_⟩
  have hcont : Continuous f := continuous_of_sphere_lipschitz hL hlip
  have hbound : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      ‖f x‖ ≤ sphereSupNorm f := fun x ↦ by
    rw [Real.norm_eq_abs]
    exact abs_apply_le_sphereSupNorm_of_continuous hcont x
  have hint : |∫ x : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, f x
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N))| ≤
      sphereSupNorm f := by
    have h := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)))
      (ae_of_all _ hbound)
    simpa [Real.norm_eq_abs, probReal_univ] using h
  have hsum : |∑ i : Fin m, f (u i) * w i| ≤ sphereSupNorm f := by
    calc |∑ i : Fin m, f (u i) * w i|
        ≤ ∑ i : Fin m, |f (u i) * w i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin m, |f (u i)| * w i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hw0 i)]
      _ ≤ ∑ i : Fin m, sphereSupNorm f * w i :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (abs_apply_le_sphereSupNorm_of_continuous hcont (u i))
              (hw0 i)
      _ = sphereSupNorm f * ∑ i : Fin m, w i := by rw [← Finset.mul_sum]
      _ = sphereSupNorm f := by rw [hw1, mul_one]
  have hsup0 : 0 ≤ sphereSupNorm f := sphereSupNorm_nonneg f
  calc |∫ x : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, f x
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) -
          ∑ i : Fin m, f (u i) * w i|
      ≤ |∫ x : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, f x
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N))| +
          |∑ i : Fin m, f (u i) * w i| := abs_sub _ _
    _ ≤ sphereSupNorm f + sphereSupNorm f := add_le_add hint hsum
    _ ≤ 2 * (L + sphereSupNorm f) := by linarith

/-- Discrepancy witness for Proposition 4.2 and Corollary 4.3 (Section 4.2): when some
quadrature weight vanishes (`w 4 = 0`, which can occur in `reweightWeights`), an optimal LP
solution `(p*, B*)` on a positively spanning set of pairwise distinct directions with Lipschitz
constraint `C` and `2`-accurate weights need not satisfy either `H_{B*}(u_4) = B*_4` or
`H_{B'}(u_4) = B*_4`. -/
theorem exists_isLPOptimal_weight_zero_strict_gap :
    ∃ (C : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ)
      (u : Fin 5 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (w : Fin 5 → ℝ)
      (p : Fin 5 → EuclideanSpace ℝ (Fin 2)) (B : Fin 5 → ℝ)
      (hne : (BPrime u B).Nonempty)
      (hspan : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∃ i : Fin 5, 0 < ⟪v.1, (u i).1⟫_ℝ),
      Continuous C ∧
      (∃ L_C ≥ 0, ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        |C x - C y| ≤ L_C * ‖x.1 - y.1‖) ∧
      Function.Injective u ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∃ ε > 0, IsEpsilonAccurate u w ε) ∧
      IsLPOptimal C u w p B ∧
      (BStar p).innerSupportFun (u 4).1 < B 4 ∧
      (BPrimeBody u B hne hspan).innerSupportFun (u 4).1 < B 4 := by
  let u : Fin 5 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
    | ⟨0, _⟩ => planarUnitDir 0
    | ⟨1, _⟩ => planarUnitDir (Real.pi / 2)
    | ⟨2, _⟩ => planarUnitDir Real.pi
    | ⟨3, _⟩ => planarUnitDir (Real.pi / 2 + Real.pi)
    | ⟨_ + 4, _⟩ => planarUnitDir (Real.pi / 4)
  let w : Fin 5 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4, 0]
  let p : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun i ↦ (u i).1
  let B : Fin 5 → ℝ := ![1, 1, 1, 1, 2]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hinj : Function.Injective u := by
    intro i j hij
    have hc0 := congr_arg (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ q.1 0) hij
    have hc1 := congr_arg (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ q.1 1) hij
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | (exfalso
         simp only [u, planarUnitDir_zero_coord, planarUnitDir_one_coord, Real.cos_zero,
           Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_add_pi, Real.sin_add_pi,
           Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four,
           Real.sin_pi_div_four] at hc0 hc1
         linarith)
  have hpB : IsLPFeasible constOneConstraint u p B := by
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · dsimp only [p]
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, constOneConstraint_apply]
    · have hle1 : ∀ k : Fin 5, ⟪(u i).1, (u k).1⟫_ℝ ≤ 1 := fun k ↦ by
        calc ⟪(u i).1, (u k).1⟫_ℝ
            ≤ ‖(u i).1‖ * ‖(u k).1‖ := real_inner_le_norm _ _
          _ = 1 := by rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one]
      fin_cases j <;> dsimp only [p] <;> norm_num [B] <;>
        linarith [hle1 0, hle1 1, hle1 2, hle1 3, hle1 4]
  have hopt : IsLPOptimal constOneConstraint u w p B := by
    refine ⟨hpB, fun p' B' hpB' ↦ ?_⟩
    have hobj : lpObj w B = 1 := by
      simp [lpObj_def, Fin.sum_univ_five, w, B]
      norm_num
    rw [hobj]
    have hB' : ∀ i : Fin 5, 1 ≤ B' i := fun i ↦ by
      have h1 := hpB'.1 i
      have h2 := hpB'.2 i i
      rw [constOneConstraint_apply] at h1
      linarith
    have hobj' : lpObj w B' = (B' 0 + B' 1 + B' 2 + B' 3) / 4 := by
      simp [lpObj_def, Fin.sum_univ_five, w]
      ring
    rw [hobj']
    linarith [hB' 0, hB' 1, hB' 2, hB' 3]
  have hne : (BPrime u B).Nonempty :=
    ⟨p 0, coe_BStar_subset_BPrime hpB (subset_convexHull ℝ _ ⟨0, rfl⟩)⟩
  have hspan : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ i : Fin 5, 0 < ⟪v.1, (u i).1⟫_ℝ := fun v ↦ by
    have hv_norm : ‖v.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hv_norm
    rw [Fin.sum_univ_two] at hv_norm
    simp only [Real.norm_eq_abs, sq_abs] at hv_norm
    have h0 : ⟪v.1, (u 0).1⟫_ℝ = v.1 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [u, planarUnitDir_zero_coord, planarUnitDir_one_coord]
    have h1 : ⟪v.1, (u 1).1⟫_ℝ = v.1 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [u, planarUnitDir_zero_coord, planarUnitDir_one_coord,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
    have h2 : ⟪v.1, (u 2).1⟫_ℝ = -v.1 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [u, planarUnitDir_zero_coord, planarUnitDir_one_coord]
    have h3 : ⟪v.1, (u 3).1⟫_ℝ = -v.1 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [u, planarUnitDir_zero_coord, planarUnitDir_one_coord,
        Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    by_cases hv0 : v.1 0 = 0
    · have hv1 : v.1 1 ≠ 0 := by
        intro h10
        rw [hv0, h10] at hv_norm
        norm_num at hv_norm
      rcases lt_or_gt_of_ne hv1 with hlt | hgt
      · exact ⟨3, by linarith⟩
      · exact ⟨1, by linarith⟩
    · rcases lt_or_gt_of_ne hv0 with hlt | hgt
      · exact ⟨2, by linarith⟩
      · exact ⟨0, by linarith⟩
  have hBPrime_le : (BPrimeBody u B hne hspan).innerSupportFun (u 4).1 ≤ Real.sqrt 2 := by
    refine ConvexBody.innerSupportFun_le_iff.mpr fun x hx ↦ ?_
    have hx0 : x 0 ≤ 1 := by
      have h := (mem_BPrimeBody.mp hx) 0
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h
      simpa [u, B, planarUnitDir_zero_coord, planarUnitDir_one_coord] using h
    have hx1 : x 1 ≤ 1 := by
      have h := (mem_BPrimeBody.mp hx) 1
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h
      simpa [u, B, planarUnitDir_zero_coord, planarUnitDir_one_coord,
        Real.cos_pi_div_two, Real.sin_pi_div_two] using h
    have hinner4 : ⟪x, (u 4).1⟫_ℝ = (x 0 + x 1) * (Real.sqrt 2 / 2) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [u, planarUnitDir_zero_coord, planarUnitDir_one_coord,
        Real.cos_pi_div_four, Real.sin_pi_div_four, Pi.star_apply, star_trivial]
      ring
    rw [hinner4]
    nlinarith
  have hBStar_le : (BStar p).innerSupportFun (u 4).1 ≤ Real.sqrt 2 :=
    (ConvexBody.innerSupportFun_mono (BStar_le_BPrimeBody (hne := hne) (hspan := hspan) hpB)
      (u 4).1).trans hBPrime_le
  have hB4 : B 4 = 2 := rfl
  have hw0 : ∀ i : Fin 5, 0 ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hw1 : ∑ i : Fin 5, w i = 1 := by simp [Fin.sum_univ_five, w]; norm_num
  refine ⟨constOneConstraint, u, w, p, B, hne, hspan,
    continuous_const.congr (fun x ↦ (constOneConstraint_apply x).symm),
    ⟨0, le_rfl, fun _ _ ↦ by simp⟩, hinj, hw0, hw1,
    ⟨2, two_pos, isEpsilonAccurate_two_of_sum_weights_eq_one hw0 hw1⟩,
    hopt, by linarith, by linarith⟩

/-- Discrepancy witness for Corollary 4.3 (Section 4.2): without positive spanning of
`{u_i}_{i=1}^m`, even for $m = 3$ pairwise distinct unit directions, continuous Lipschitz `C`,
strictly positive normalized weights, and `2`-accurate quadrature, the half-space intersection
`BPrime u B` can contain an unbounded ray and fail to be compact. -/
theorem exists_BPrime_not_compact_not_positiveSpan :
    ∃ (C : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ)
      (u : Fin 3 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (w : Fin 3 → ℝ)
      (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (B : Fin 3 → ℝ),
      Continuous C ∧
      (∃ L_C ≥ 0, ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        |C x - C y| ≤ L_C * ‖x.1 - y.1‖) ∧
      Function.Injective u ∧
      (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      (∃ ε > 0, IsEpsilonAccurate u w ε) ∧
      IsLPOptimal C u w p B ∧ ¬ IsCompact (BPrime u B) := by
  let u : Fin 3 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
    | ⟨0, _⟩ => planarUnitDir (Real.pi / 4)
    | ⟨1, _⟩ => planarUnitDir (Real.pi / 2)
    | ⟨_ + 2, _⟩ => planarUnitDir (Real.pi / 4 + Real.pi / 2)
  let w : Fin 3 → ℝ := fun _ ↦ 1 / 3
  let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ (u i).1
  let B : Fin 3 → ℝ := fun _ ↦ 1
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinj : Function.Injective u := by
    intro i j hij
    have hc0 := congr_arg (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ q.1 0) hij
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | (exfalso
         simp only [u, planarUnitDir_zero_coord, Real.cos_add_pi_div_two,
           Real.cos_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four] at hc0
         linarith)
  have hpB : IsLPFeasible constOneConstraint u p B := by
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · dsimp only [p]
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, constOneConstraint_apply]
    · calc ⟪p i, (u j).1⟫_ℝ
          ≤ ‖(u i).1‖ * ‖(u j).1‖ := real_inner_le_norm _ _
        _ = 1 := by rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one]
  have hopt : IsLPOptimal constOneConstraint u w p B := by
    refine ⟨hpB, fun p' B' hpB' ↦ ?_⟩
    have hobj : lpObj w B = 1 := by simp [lpObj_def, w, B]
    rw [hobj]
    have hB' : ∀ i : Fin 3, 1 ≤ B' i := fun i ↦ by
      have h1 := hpB'.1 i
      have h2 := hpB'.2 i i
      rw [constOneConstraint_apply] at h1
      linarith
    have hsum : (∑ i : Fin 3, w i * B' i) ≥ 1 := by
      calc (1 : ℝ) = ∑ i : Fin 3, w i * 1 := by simp [w]
        _ ≤ ∑ i : Fin 3, w i * B' i :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hB' i) (by norm_num [w])
    exact hsum
  have hw_pos : ∀ i : Fin 3, 0 < w i := fun _ ↦ by norm_num [w]
  have hw0 : ∀ i : Fin 3, 0 ≤ w i := fun i ↦ (hw_pos i).le
  have hw1 : ∑ i : Fin 3, w i = 1 := by simp [w]
  refine ⟨constOneConstraint, u, w, p, B,
    continuous_const.congr (fun x ↦ (constOneConstraint_apply x).symm),
    ⟨0, le_rfl, fun _ _ ↦ by simp⟩, hinj, hw_pos, hw1,
    ⟨2, two_pos, isEpsilonAccurate_two_of_sum_weights_eq_one hw0 hw1⟩, hopt, fun hcpt ↦ ?_⟩
  obtain ⟨R, hR⟩ := hcpt.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -(max 0 R + 1)]
  have hx_mem : x ∈ BPrime u B := by
    rw [mem_BPrime]
    intro i
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [Pi.star_apply, star_trivial]
    have hu1_nonneg : 0 ≤ (u i).1 1 := by
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, u, planarUnitDir_one_coord, Real.sin_pi_div_four]
        positivity
      · simp [u, planarUnitDir_one_coord]
      · simp only [Fin.reduceFinMk, Fin.isValue, u, planarUnitDir_one_coord,
          Real.sin_add_pi_div_two, Real.cos_pi_div_four]
        positivity
    have hx_coord : x 0 = 0 ∧ x 1 = -(max 0 R + 1) := ⟨rfl, rfl⟩
    have hprod : x 0 * (u i).1 0 + x 1 * (u i).1 1 ≤ 0 := by
      rw [hx_coord.1, hx_coord.2, zero_mul, zero_add, neg_mul]
      exact neg_nonpos.mpr (mul_nonneg (by positivity) hu1_nonneg)
    have hBi : (0 : ℝ) ≤ B i := by norm_num [B]
    exact hprod.trans hBi
  have hx_ball := hR hx_mem
  rw [mem_closedBall_zero_iff] at hx_ball
  have hnorm_ge : max 0 R + 1 ≤ ‖x‖ := by
    have h1 : |x 1| ≤ ‖x‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 1
    have hx1 : x 1 = -(max 0 R + 1) := rfl
    rw [hx1, abs_neg, abs_of_nonneg (by positivity)] at h1
    exact h1
  linarith [le_max_right (0 : ℝ) R]

end DiscreteLPErrata

/-! ### 4. Three-Dimensional and Asymptotic Cubed Hypersphere Guarantees (Example 5.4) -/

section CubedHypersphereAsymptotic

/-- Surface area of the $2$-sphere $S^2 \subset \mathbb{R}^3$:
`TauCeti.roundSphereVolume 2 = 4 π`. -/
theorem roundSphereVolume_two : TauCeti.roundSphereVolume 2 = 4 * Real.pi := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have harg : (((2 : ℕ) : ℝ) + 1) / 2 = 3 / 2 := by norm_num
  have hgamma : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hpow : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [harg, hgamma, hpow]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
  ring

/-- In dimension $N = 3$ (Example 5.4), for every subdivision count $s \ge 246$
($6 s^2$ grid nodes), both the cubed hypersphere accuracy bound and the grid dispersion satisfy the
near-optimality threshold $\varepsilon, \delta \le 1 / (10\sqrt{3})$. -/
theorem cubedSphere_finThree_thresholds_le {s : ℕ} (hs : 246 ≤ s) :
    ((3 : ℝ) ^ 2 * 2 ^ 3 * Real.sqrt ((3 : ℕ) - 1) /
        (TauCeti.roundSphereVolume ((3 : ℕ) - 1) * s)) ≤ 1 / (10 * Real.sqrt 3) ∧
      dispersion (Set.range (fun k : Fin (2 * 3 * s ^ (3 - 1)) ↦
        cubedSpherePt (cubedSphereEquiv 3 s k))) ≤ 1 / (10 * Real.sqrt 3) := by
  have : NeZero s := ⟨by omega⟩
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hs_ge : (246 : ℝ) ≤ s := by exact_mod_cast hs
  have hvol : TauCeti.roundSphereVolume ((3 : ℕ) - 1) = 4 * Real.pi := roundSphereVolume_two
  have hsqrt2 : Real.sqrt 2 < 1415 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3 : Real.sqrt 3 < 1733 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpi : 31415 / 10000 < Real.pi := by linarith [Real.pi_gt_d4]
  have heps_simp : ((3 : ℝ) ^ 2 * 2 ^ 3 * Real.sqrt ((3 : ℕ) - 1) /
      (TauCeti.roundSphereVolume ((3 : ℕ) - 1) * s)) =
      18 * Real.sqrt 2 / (Real.pi * s) := by
    rw [hvol]
    norm_num
    field_simp [Real.pi_ne_zero, hs_pos.ne']
    ring
  have heps_le : 18 * Real.sqrt 2 / (Real.pi * s) ≤ 1 / (10 * Real.sqrt 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod1 : 180 * Real.sqrt 2 * Real.sqrt 3 < 180 * (1415 / 1000) * (1733 / 1000) := by
      nlinarith [Real.sqrt_nonneg 2]
    have hprod2 : (31415 / 10000 : ℝ) * 246 ≤ Real.pi * s := by nlinarith
    linarith
  have hrange : Set.range (fun k : Fin (2 * 3 * s ^ (3 - 1)) ↦
      cubedSpherePt (cubedSphereEquiv 3 s k)) =
      Set.range (cubedSpherePt (N := 3) (s := s)) :=
    (cubedSphereEquiv 3 s).surjective.range_comp _
  have hdisp_le : dispersion (Set.range (cubedSpherePt (N := 3) (s := s))) ≤
      1 / (10 * Real.sqrt 3) := by
    refine (dispersion_cubedSphere_le 3 s).trans ?_
    have hsub3 : Real.sqrt ((3 : ℕ) - 1) = Real.sqrt 2 := by norm_num
    rw [hsub3, div_le_div_iff₀ hs_pos (by positivity)]
    nlinarith [Real.sqrt_nonneg 2]
  exact ⟨heps_simp ▸ heps_le, hrange ▸ hdisp_le⟩

/-- **Asymptotic Cubed Hypersphere Convergence (Theorem 6.9 + Proposition 8.1)**:
in any dimension $N \ge 1$, for every $L_C$-Lipschitz
constraint $C : S^{N-1} \to \mathbb{R}$ ($L_C \ge 0$), choosing subdivisions $s_n = n + s_0$ for
sufficiently large $s_0$ guarantees $\varepsilon_n, \delta_n \le 1 / (10\sqrt{N})$ and convergence
of both $V^{\mathrm{DP}}_n \to V^{\mathrm{CP}}$ and
$d_{\mathcal{H}}(\mathcal{D}^{\gamma_n}_n, \mathcal{C}^0) \to 0$. -/
theorem cubedSphere_asymptotic_convergence {N : ℕ} [NeZero N]
    {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} {L_C : ℝ} (hLC : 0 ≤ L_C)
    (hlip : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, |C x - C y| ≤ L_C * ‖x.1 - y.1‖) :
    ∃ s₀ : ℕ, 0 < s₀ ∧
      let s : ℕ → ℕ := fun n ↦ n + s₀
      let I : ℕ → ℕ := fun n ↦ 2 * N * (s n) ^ (N - 1)
      let u : ∀ n, Fin (I n) → sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
        fun n k ↦ cubedSpherePt (cubedSphereEquiv N (s n) k)
      let w : ∀ n, Fin (I n) → ℝ :=
        fun n k ↦ cubedSphereWeight (cubedSphereEquiv N (s n) k)
      let ε : ℕ → ℝ := fun n ↦
        (N : ℝ) ^ 2 * 2 ^ N * Real.sqrt (N - 1) / (TauCeti.roundSphereVolume (N - 1) * (s n))
      let γ : ℕ → ℝ := fun n ↦
        16 * Real.sqrt N * sphereSupNorm C * (2 * ε n + dispersion (Set.range (u n))) +
          L_C * dispersion (Set.range (u n))
      Tendsto (fun n ↦ discOptVal C (u n) (w n)) atTop (𝓝 (contOptVal C)) ∧
      Tendsto (fun n ↦ Metric.hausdorffDist (discNearOpt C (u n) (w n) (γ n)) (contNearOpt C 0))
        atTop (𝓝 0) := by
  have hC : Continuous C := continuous_of_sphere_lipschitz hLC hlip
  have hvol_pos : 0 < TauCeti.roundSphereVolume (N - 1) := TauCeti.roundSphereVolume_pos (N - 1)
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  let A : ℝ := ((N : ℝ) ^ 2 * 2 ^ N * Real.sqrt (N - 1) / TauCeti.roundSphereVolume (N - 1)) *
    (10 * Real.sqrt N)
  let B_const : ℝ := Real.sqrt (N - 1) * (10 * Real.sqrt N)
  obtain ⟨s₀, hs₀_gt⟩ := exists_nat_gt (max A B_const)
  have hs₀_pos : 0 < s₀ := by
    have hB0 : 0 ≤ B_const := by positivity
    have hs₀_real : (0 : ℝ) < s₀ := lt_of_le_of_lt (hB0.trans (le_max_right _ _)) hs₀_gt
    exact Nat.cast_pos.mp hs₀_real
  refine ⟨s₀, hs₀_pos, ?_⟩
  intro s I u w ε γ
  have hs_pos : ∀ n, (0 : ℝ) < s n := fun n ↦ by
    dsimp only [s]
    exact Nat.cast_pos.mpr (by omega)
  have hs_ge_s₀ : ∀ n, (s₀ : ℝ) ≤ s n := fun n ↦ by
    dsimp only [s]
    exact_mod_cast Nat.le_add_left s₀ n
  have hI_ne : ∀ n, NeZero (I n) := fun n ↦
    ⟨mul_ne_zero (mul_ne_zero two_ne_zero (NeZero.ne N)) (pow_ne_zero _ (by dsimp [s]; omega))⟩
  have hq : ∀ n, IsEpsilonAccurate (u n) (w n) (ε n) := fun n ↦ by
    have : NeZero (s n) := ⟨by dsimp [s]; omega⟩
    exact isEpsilonAccurate_cubedSphere N (s n)
  have hε_le : ∀ n, ε n ≤ 1 / (10 * Real.sqrt N) := fun n ↦ by
    dsimp only [ε]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hA_le : A ≤ s n := (le_max_left A B_const).trans (hs₀_gt.le.trans (hs_ge_s₀ n))
    dsimp only [A] at hA_le
    rw [div_mul_eq_mul_div, div_le_iff₀ hvol_pos] at hA_le
    nlinarith
  have hrange : ∀ n, Set.range (u n) = Set.range (cubedSpherePt (N := N) (s := s n)) := fun n ↦
    (cubedSphereEquiv N (s n)).surjective.range_comp _
  have hδ_le : ∀ n, dispersion (Set.range (u n)) ≤ 1 / (10 * Real.sqrt N) := fun n ↦ by
    rw [hrange n]
    have : NeZero (s n) := ⟨by dsimp [s]; omega⟩
    refine (dispersion_cubedSphere_le N (s n)).trans ?_
    rw [div_le_div_iff₀ (hs_pos n) (by positivity)]
    have hB_le : B_const ≤ s n := (le_max_right A B_const).trans (hs₀_gt.le.trans (hs_ge_s₀ n))
    dsimp only [B_const] at hB_le
    nlinarith
  have hs_inv_lim : Tendsto (fun n ↦ (1 : ℝ) / (s n)) atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + (s₀ : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + (s₀ : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa only [s, Nat.cast_add] using hlim
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have hlim : Tendsto (fun n ↦
        ((N : ℝ) ^ 2 * 2 ^ N * Real.sqrt (N - 1) / TauCeti.roundSphereVolume (N - 1)) *
          ((1 : ℝ) / (s n))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hs_inv_lim
    refine hlim.congr fun n ↦ ?_
    dsimp only [ε]
    ring
  have hδ_lim : Tendsto (fun n ↦ dispersion (Set.range (u n))) atTop (𝓝 0) := by
    have hub : Tendsto (fun n ↦ Real.sqrt (N - 1) * ((1 : ℝ) / (s n))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hs_inv_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
      (fun n ↦ dispersion_nonneg (Set.range_nonempty (u n))) fun n ↦ ?_
    rw [hrange n]
    have : NeZero (s n) := ⟨by dsimp [s]; omega⟩
    refine (dispersion_cubedSphere_le N (s n)).trans_eq ?_
    ring
  refine ⟨?_, tendsto_hausdorffDist_discNearOpt_contNearOpt_zero hLC hlip hq hε_le hδ_le
    hε_lim hδ_lim⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have habs_ub : ∀ n, dist (discOptVal C (u n) (w n)) (contOptVal C) ≤
      12 * Real.sqrt N * sphereSupNorm C * (2 * ε n + dispersion (Set.range (u n))) +
        L_C * dispersion (Set.range (u n)) := fun n ↦ by
    rw [Real.dist_eq, abs_le]
    have hup := discOptVal_sub_contOptVal_le hC (hq n)
    have hdn := contOptVal_sub_discOptVal_le hLC hlip (hq n) (hε_le n) (hδ_le n)
    have hM0 : 0 ≤ sphereSupNorm C := sphereSupNorm_nonneg C
    have hε0 : 0 ≤ ε n := (hq n).nonneg
    have hδ0 : 0 ≤ dispersion (Set.range (u n)) := dispersion_nonneg (Set.range_nonempty (u n))
    have hdist_eq : 12 * Real.sqrt N * sphereSupNorm C * (2 * ε n + dispersion (Set.range (u n))) =
        8 * Real.sqrt N * sphereSupNorm C * ε n +
          16 * Real.sqrt N * sphereSupNorm C * ε n +
          12 * Real.sqrt N * sphereSupNorm C * dispersion (Set.range (u n)) := by ring
    have hterm1 : 0 ≤ 16 * Real.sqrt N * sphereSupNorm C * ε n := by positivity
    have hterm2 : 0 ≤ 12 * Real.sqrt N * sphereSupNorm C * dispersion (Set.range (u n)) := by
      positivity
    have hterm3 : 0 ≤ L_C * dispersion (Set.range (u n)) := by positivity
    constructor <;> linarith
  have hlim_ub : Tendsto (fun n ↦
      12 * Real.sqrt N * sphereSupNorm C * (2 * ε n + dispersion (Set.range (u n))) +
        L_C * dispersion (Set.range (u n))) atTop (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := 12 * Real.sqrt N * sphereSupNorm C)).mul
      (((tendsto_const_nhds (x := (2 : ℝ))).mul hε_lim).add hδ_lim)).add
      ((tendsto_const_nhds (x := L_C)).mul hδ_lim))
    simpa only [mul_zero, add_zero] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_ub
    (fun _ ↦ dist_nonneg) habs_ub

end CubedHypersphereAsymptotic

end Papers.arxiv_2308_01753

end
