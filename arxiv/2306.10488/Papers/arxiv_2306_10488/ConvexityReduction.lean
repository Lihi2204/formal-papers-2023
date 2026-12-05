module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiu-Yuen Cheng, Zhongzi Wang,
   "Distributions of points on non-extensible closed curves in $\R^3$ realizing maximum
   energies", arXiv:2306.10488, https://arxiv.org/abs/2306.10488, DOI:
   https://doi.org/10.1007/s10711-023-00808-9. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.10488/README.md.
-/

public import Papers.arxiv_2306_10488.CollinearHinge
public import Papers.arxiv_2306_10488.NondegenerateLifting
public import Papers.arxiv_2306_10488.RegularLifting

/-!
# Proposition 3.2 (`\label{convex2}`) and Theorem 3.1 (`\label{convex1}`)

Formalization of Proposition `\label{convex2}` Parts (i)–(iv) and Theorem `\label{convex1}` (full
unpermuted statements for all `2 ≤ n` and `StrictMonoOn f (Set.Ioi 0)`, together with the `n = 2`,
`n = 3`, `n = 4`, collinear, regular, and straight-segment curve characterizations) from Shiu-Yuen
Cheng and Zhongzi Wang, *Distributions of points on non-extensible closed curves in $\mathbb{R}^3$
realizing maximum energies* (`arXiv:2306.10488`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.10488».planar_maximizer_boundary_order_unitBounded`
* `Papers.«arxiv-2306.10488».prop_convex2_part_iii`,
  `Papers.«arxiv-2306.10488».prop_convex2_part_iv`,
  `Papers.«arxiv-2306.10488».prop_convex2`
* `Papers.«arxiv-2306.10488».thm_convex1`,
  `Papers.«arxiv-2306.10488».thm_convex1_collinear`,
  `Papers.«arxiv-2306.10488».thm_convex1_two`,
  `Papers.«arxiv-2306.10488».thm_convex1_three`,
  `Papers.«arxiv-2306.10488».thm_convex1_four`,
  `Papers.«arxiv-2306.10488».thm_convex1_regular`
* `Papers.«arxiv-2306.10488».thm_convex1_curve`,
  `Papers.«arxiv-2306.10488».thm_convex1_curve_two`,
  `Papers.«arxiv-2306.10488».thm_convex1_curve_three`,
  `Papers.«arxiv-2306.10488».thm_convex1_curve_four`,
  `Papers.«arxiv-2306.10488».thm_convex1_curve_straight_segments`

## Source correspondence

* Section 3 (`Cheng-Wang_4.tex`, lines 383–426, 477–547): Proposition `\label{convex2}` (i)–(iv)
  and Theorem `\label{convex1}`, together with the straight-segment curve characterization. In
  general non-collinear non-regular cases (`n ≥ 5`), Lean supplies the inverse-permutation step
  from boundary-ordered `Γ_n` back to original `G_n` via Claim (a)
  (`nondegenerate_lift_of_isMax`).

-/

public section

open Filter Module Set
open scoped BigOperators Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2306_10488

section ConvexityReduction

private lemma planar_isUnitBoundedEdges_of_map_isometry {n : ℕ}
    {ι : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)} (hι : Isometry ι)
    {q : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hpoly : IsUnitBoundedEdges (q.map ι)) :
    IsUnitBoundedEdges q := isUnitBoundedEdges_iff.mpr fun i ↦ by
  have hi := isUnitBoundedEdges_iff.mp hpoly i
  rwa [Polygon.edgeLength_def, Polygon.map_apply, Polygon.map_apply, hι.dist_eq,
    ← Polygon.edgeLength_def] at hi

private lemma planar_isMax_of_map_isometry {n : ℕ} {f : ℝ → ℝ}
    {ι : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)} (hι : Isometry ι)
    {q : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hmax : ∀ r : Polygon (EuclideanSpace ℝ (Fin 3)) n, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤ pairEnergyWithBot f (q.map ι)) :
    ∀ r : Polygon (EuclideanSpace ℝ (Fin 2)) n, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤ pairEnergyWithBot f q := fun r hr ↦ by
  have hr3 : IsUnitBoundedEdges (r.map ι) := isUnitBoundedEdges_iff.mpr fun i ↦ by
    rw [Polygon.edgeLength_def, Polygon.map_apply, Polygon.map_apply, hι.dist_eq,
      ← Polygon.edgeLength_def]
    exact isUnitBoundedEdges_iff.mp hr i
  have hle := hmax (r.map ι) hr3
  rwa [pairEnergyWithBot_map_isometry hι, pairEnergyWithBot_map_isometry hι] at hle

private lemma finrank_vectorSpan_eq_two_of_nonempty_interior {n : ℕ}
    {q : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hint : (interior (q.hull ℝ)).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ (Set.range q)) = 2 := by
  have hdim_le : Module.finrank ℝ (vectorSpan ℝ (Set.range q)) ≤ 2 := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (vectorSpan ℝ (Set.range q))
  obtain ⟨O, hO⟩ := hint
  have hnot_lt : ¬ Module.finrank ℝ (vectorSpan ℝ (Set.range q)) < 2 := by
    intro hlt
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior O hO
    have hsub_span : vectorSpan ℝ (q.hull ℝ) = vectorSpan ℝ (Set.range q) := by
      rw [Polygon.hull_def, Polygon.vertexSet_def, ← direction_affineSpan,
        affineSpan_convexHull, direction_affineSpan]
    have hfin_pos : 0 < Module.finrank ℝ (vectorSpan ℝ (Set.range q))ᗮ := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ (Set.range q))
      rw [finrank_euclideanSpace_fin] at h1
      omega
    have : Nontrivial (vectorSpan ℝ (Set.range q))ᗮ := Module.nontrivial_of_finrank_pos hfin_pos
    obtain ⟨⟨w₀, hw₀⟩, hw₀_ne⟩ := exists_ne (0 : (vectorSpan ℝ (Set.range q))ᗮ)
    have hw₀_ne' : w₀ ≠ 0 := fun h ↦ hw₀_ne (Subtype.ext h)
    let w : EuclideanSpace ℝ (Fin 2) := ‖w₀‖⁻¹ • w₀
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hw₀_ne')),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne')]
    have hball : O + (r / 2) • w ∈ q.hull ℝ := interior_subset (hr_sub (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr_pos), hw_norm, mul_one]
      linarith))
    have hx_span : (O + (r / 2) • w) - O ∈ vectorSpan ℝ (Set.range q) := by
      rw [← hsub_span]
      exact vsub_mem_vectorSpan ℝ hball (interior_subset hO)
    have hzero : ⟪(O + (r / 2) • w) - O, w⟫ = 0 := by
      dsimp only [w]
      rw [inner_smul_right, (Submodule.mem_orthogonal _ w₀).mp hw₀ _ hx_span, mul_zero]
    rw [add_sub_cancel_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq, hw_norm] at hzero
    linarith
  omega

private lemma finrank_vectorSpan_map_isometry {n : ℕ}
    {q : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {ι : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)} (hι : Isometry ι) :
    Module.finrank ℝ (vectorSpan ℝ (Set.range (q.map ι))) =
      Module.finrank ℝ (vectorSpan ℝ (Set.range q)) := by
  have hlin_inj : Function.Injective ι.linear := fun x y hxy ↦ by
    have hdist : dist (ι x) (ι y) = dist x y := hι.dist_eq x y
    rw [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 3)), dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)),
      ← AffineMap.linear_apply_vsub, vsub_eq_sub, map_sub, hxy, sub_self, norm_zero] at hdist
    exact sub_eq_zero.mp (norm_eq_zero.mp hdist.symm)
  have hmap_span : (vectorSpan ℝ (Set.range q)).map ι.linear =
      vectorSpan ℝ (Set.range (q.map ι)) := by
    rw [vectorSpan_def, vectorSpan_def]
    refine le_antisymm ?_ ?_
    · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, AffineMap.linear_apply_vsub]
      exact Submodule.subset_span
        ⟨_, ⟨i, Polygon.map_apply _ _ _⟩, _, ⟨j, Polygon.map_apply _ _ _⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      dsimp only
      rw [Polygon.map_apply, Polygon.map_apply, ← AffineMap.linear_apply_vsub]
      exact Submodule.mem_map_of_mem
        (Submodule.subset_span ⟨q i, ⟨i, rfl⟩, q j, ⟨j, rfl⟩, rfl⟩)
  rw [← hmap_span, ← LinearMap.range_domRestrict]
  exact (LinearEquiv.finrank_eq (LinearEquiv.ofInjective
    (ι.linear.domRestrict (vectorSpan ℝ (Set.range q)))
    (fun x y h ↦ Subtype.ext (hlin_inj h)))).symm

private lemma evalIoiWithBot_lt_of_lt_one {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ioi 0))
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    Polygon.evalIoiWithBot f d < (f 1 : WithBot ℝ) := by
  rcases eq_or_lt_of_le hd0 with rfl | hd_pos
  · by_cases hbdd : BddBelow (f '' Set.Ioi 0)
    · rw [Polygon.evalIoiWithBot_of_nonpos_of_bddBelow f le_rfl hbdd, WithBot.coe_lt_coe]
      have h1 : sInf (f '' Set.Ioi 0) ≤ f (1 / 2) := csInf_le hbdd ⟨1 / 2, by norm_num, rfl⟩
      have h2 : f (1 / 2) < f 1 := hf (by norm_num) zero_lt_one (by norm_num)
      linarith
    · rw [Polygon.evalIoiWithBot_of_nonpos_of_not_bddBelow f le_rfl hbdd]
      exact WithBot.bot_lt_coe _
  · rw [Polygon.evalIoiWithBot_of_pos f hd_pos, WithBot.coe_lt_coe]
    exact hf hd_pos zero_lt_one hd1

private lemma withBot_add3_lt_of_le {a b c : WithBot ℝ} {r : ℝ}
    (ha : a ≤ (r : WithBot ℝ)) (hb : b ≤ (r : WithBot ℝ)) (hc : c ≤ (r : WithBot ℝ))
    (hstrict : a < (r : WithBot ℝ) ∨ b < (r : WithBot ℝ) ∨ c < (r : WithBot ℝ)) :
    a + b + c < (r : WithBot ℝ) + (r : WithBot ℝ) + (r : WithBot ℝ) := by
  cases a with
  | bot => rw [WithBot.bot_add, WithBot.bot_add]; exact WithBot.bot_lt_coe _
  | coe x =>
    cases b with
    | bot => rw [WithBot.add_bot, WithBot.bot_add]; exact WithBot.bot_lt_coe _
    | coe y =>
      cases c with
      | bot => rw [WithBot.add_bot]; exact WithBot.bot_lt_coe _
      | coe z =>
        rw [WithBot.coe_le_coe] at ha hb hc
        rw [WithBot.coe_lt_coe, WithBot.coe_lt_coe, WithBot.coe_lt_coe] at hstrict
        rw [← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add,
          WithBot.coe_lt_coe]
        rcases hstrict with hx | hy | hz <;> linarith

/-- Unified planar Proposition 3.2(iii): any planar maximizer `q` (`2 ≤ n`,
`StrictMonoOn f (Set.Ioi 0)`) admits a vertex permutation `σ` such that `⟨q ∘ σ⟩` has unit-bounded
edges and satisfies either degenerate collinear ordering or nondegenerate convex-hull boundary
ordering along the extreme polygon `V`. -/
theorem planar_maximizer_boundary_order_unitBounded {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Ioi 0))
    {q : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hq : IsUnitBoundedEdges q)
    (hmax : ∀ r : Polygon (EuclideanSpace ℝ (Fin 2)) n, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤ pairEnergyWithBot f q) :
    ∃ σ : Fin n ≃ Fin n,
      IsUnitBoundedEdges (⟨q ∘ σ⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) n) ∧
      (IsCollinearConvex (⟨q ∘ σ⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) n) ∨
        ∃ (m : ℕ) (_ : NeZero m) (V : Polygon (EuclideanSpace ℝ (Fin 2)) m) (τ : Fin n → ℝ),
          V.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation ∧
          V.hull ℝ = q.hull ℝ ∧
          (∀ e : Fin m, V e ∈ Set.range (q ∘ σ)) ∧
          (∀ i : Fin n, τ i ∈ Set.Ico (0 : ℝ) m) ∧
          (∀ i : Fin n, V.boundaryParam (τ i) = q (σ i)) ∧
          (∀ p r : Fin n, p ≤ r → τ p ≤ τ r)) := by
  by_cases hInt : (interior (q.hull ℝ)).Nonempty
  · obtain ⟨σ, m, inst, V, τ, hV, hV_hull, hV_mem, hτ_mem, hτ_param, hτ_mono, hunit⟩ :=
      nondegenerate_boundary_order_unitBounded hn hf hq hmax hInt
    exact ⟨σ, hunit, Or.inr ⟨m, inst, V, τ, hV, hV_hull, hV_mem, hτ_mem, hτ_param, hτ_mono⟩⟩
  · obtain ⟨σ, hcol, hunit⟩ := collinear_boundary_order_unitBounded hn hf hq hmax hInt
    exact ⟨σ, hunit, Or.inl hcol⟩

private lemma exists_planar_isMax_of_isMax {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Ioi 0))
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) n} (hpoly : IsUnitBoundedEdges poly)
    (hmax : ∀ r : Polygon (EuclideanSpace ℝ (Fin 3)) n, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤ pairEnergyWithBot f poly) :
    ∃ (ι : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
      (q : Polygon (EuclideanSpace ℝ (Fin 2)) n),
      Isometry ι ∧ poly = q.map ι ∧ IsUnitBoundedEdges q ∧
      (∀ r : Polygon (EuclideanSpace ℝ (Fin 2)) n, IsUnitBoundedEdges r →
        pairEnergyWithBot f r ≤ pairEnergyWithBot f q) := by
  obtain ⟨ι, q, hι, rfl⟩ := maximizer_coplanar hn hf hpoly hmax
  exact ⟨ι, q, hι, rfl, planar_isUnitBoundedEdges_of_map_isometry hι hpoly,
    planar_isMax_of_map_isometry hι hmax⟩

/-- Proposition 3.2(iii) (`\label{convex2}`): every `2 ≤ n` maximizer `poly` of
`pairEnergyWithBot f` in `ℝ³` (`StrictMonoOn f (Set.Ioi 0)`) embeds isometrically into `ℝ²` as a
planar polygon `q` such that adjacent vertices on an edge of the nondegenerate extreme polygon `V`
have distance `≤ 1`, and in the collinear case a boundary-reordered cycle has unit-bounded edges. -/
theorem prop_convex2_part_iii {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ioi 0))
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) n} (hpoly : IsUnitBoundedEdges poly)
    (hmax : ∀ r : Polygon (EuclideanSpace ℝ (Fin 3)) n, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤ pairEnergyWithBot f poly) :
    ∃ (ι : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
      (q : Polygon (EuclideanSpace ℝ (Fin 2)) n),
      Isometry ι ∧ poly = q.map ι ∧ IsUnitBoundedEdges q ∧
      ((interior (q.hull ℝ)).Nonempty →
        ∀ {m : ℕ} {V : Polygon (EuclideanSpace ℝ (Fin 2)) m},
          V.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation →
          V.hull ℝ = q.hull ℝ →
          ∀ (e : Fin m) {i₁ i₂ : Fin n} {s₁ s₂ : ℝ}, s₁ < s₂ →
            q i₁ = V.edgePath ℝ e s₁ → q i₂ = V.edgePath ℝ e s₂ →
            (∀ j : Fin n, ∀ a ∈ Set.Icc (0 : ℝ) 1,
              V.edgePath ℝ e a = q j → ¬ (s₁ < a ∧ a < s₂)) →
            dist (q i₁) (q i₂) ≤ 1) ∧
      (¬ (interior (q.hull ℝ)).Nonempty →
        ∃ σ : Fin n ≃ Fin n,
          IsCollinearConvex (⟨q ∘ σ⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) n) ∧
          IsUnitBoundedEdges (⟨q ∘ σ⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) n)) := by
  obtain ⟨ι, q, hι, rfl, hq, hq_max⟩ := exists_planar_isMax_of_isMax hn hf hpoly hmax
  refine ⟨ι, q, hι, rfl, hq, fun _ {m} {V} hV hV_hull e {i₁ i₂ s₁ s₂} hs12 h1 h2 hno ↦
    nondegenerate_edge_adjacent_dist_le_one hn hf hq hq_max hV hV_hull e hs12 h1 h2 hno,
    fun hnot ↦ collinear_boundary_order_unitBounded hn hf hq hq_max hnot⟩

/-- Theorem 3.1 (`\label{convex1}`): every `2 ≤ n` maximizer `poly` of `pairEnergyWithBot f` over
`IsUnitBoundedEdges` polygons in `ℝ³` (`StrictMonoOn f (Set.Ioi 0)`) is a convex space `n`-gon
(possibly degenerate collinear) with all edges of length `1` in its original cyclic vertex
order. -/
theorem thm_convex1 {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ioi 0))
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) n} (hpoly : IsUnitBoundedEdges poly)
    (hmax : ∀ r : Polygon (EuclideanSpace ℝ (Fin 3)) n, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤ pairEnergyWithBot f poly) :
    IsConvexSpacePolygon poly ∧ IsUnitEdges poly := by
  obtain ⟨ι, q, hι, rfl, hq, hq_max⟩ := exists_planar_isMax_of_isMax hn hf hpoly hmax
  by_cases hInt : (interior (q.hull ℝ)).Nonempty
  · obtain ⟨hq_conv, hq_unit⟩ := nondegenerate_lift_of_isMax hn hf hq hq_max hInt
    exact ⟨isConvexSpacePolygon_iff.mpr ⟨ι, q, hι, hq_conv, rfl⟩,
      isUnitEdges_map_isometry hι hq_unit⟩
  · obtain ⟨σ, hΓ_col, hΓ_bdd⟩ := collinear_boundary_order_unitBounded hn hf hq hq_max hInt
    have hΓ_max : ∀ r : Polygon (EuclideanSpace ℝ (Fin 2)) n, IsUnitBoundedEdges r →
        pairEnergyWithBot f r ≤
          pairEnergyWithBot f (⟨q ∘ σ⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) n) := fun r hr ↦ by
      rw [pairEnergyWithBot_comp_equiv]
      exact hq_max r hr
    have hΓ_unit := collinear_isUnitEdges_of_isMax hn hf hΓ_col hΓ_bdd hΓ_max
    obtain ⟨hq_col, hq_unit⟩ := collinear_lift_of_unitEdges hq hΓ_col hΓ_unit
    exact ⟨isConvexSpacePolygon_iff.mpr
        ⟨ι, q, hι, isPlanarConvexPolygon_iff.mpr (Or.inr hq_col), rfl⟩,
      isUnitEdges_map_isometry hι hq_unit⟩

/-- Proposition 3.2(iv) (`\label{convex2}`): every `2 ≤ n` maximizer `poly` of
`pairEnergyWithBot f` over `IsUnitBoundedEdges` polygons in `ℝ³` (`StrictMonoOn f (Set.Ioi 0)`)
is a convex space `n`-gon with all edges of length `1`. -/
theorem prop_convex2_part_iv {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ioi 0))
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) n} (hpoly : IsUnitBoundedEdges poly)
    (hmax : ∀ r : Polygon (EuclideanSpace ℝ (Fin 3)) n, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤ pairEnergyWithBot f poly) :
    IsConvexSpacePolygon poly ∧ IsUnitEdges poly :=
  thm_convex1 hn hf hpoly hmax

/-- Full Proposition 3.2 (`\label{convex2}`, Parts (i)–(iv)): every `2 ≤ n` maximizer `poly` of
`pairEnergyWithBot f` over `IsUnitBoundedEdges` polygons in `ℝ³` (`StrictMonoOn f (Set.Ioi 0)`)
embeds isometrically into `ℝ²` (`poly = q.map ι`), places all vertices `q i` on
`frontier (q.hull ℝ)`, satisfies the edge-adjacency distance bound `≤ 1` (and collinear boundary
order under Conventions `(*)`), and is itself a convex space `n`-gon with all edges of length
`1`. -/
theorem prop_convex2 {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ioi 0))
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) n} (hpoly : IsUnitBoundedEdges poly)
    (hmax : ∀ r : Polygon (EuclideanSpace ℝ (Fin 3)) n, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤ pairEnergyWithBot f poly) :
    ∃ (ι : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
      (q : Polygon (EuclideanSpace ℝ (Fin 2)) n),
      Isometry ι ∧ poly = q.map ι ∧ IsUnitBoundedEdges q ∧
      (∀ i : Fin n, q i ∈ frontier (q.hull ℝ)) ∧
      ((interior (q.hull ℝ)).Nonempty →
        ∀ {m : ℕ} {V : Polygon (EuclideanSpace ℝ (Fin 2)) m},
          V.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation →
          V.hull ℝ = q.hull ℝ →
          ∀ (e : Fin m) {i₁ i₂ : Fin n} {s₁ s₂ : ℝ}, s₁ < s₂ →
            q i₁ = V.edgePath ℝ e s₁ → q i₂ = V.edgePath ℝ e s₂ →
            (∀ j : Fin n, ∀ a ∈ Set.Icc (0 : ℝ) 1,
              V.edgePath ℝ e a = q j → ¬ (s₁ < a ∧ a < s₂)) →
            dist (q i₁) (q i₂) ≤ 1) ∧
      (¬ (interior (q.hull ℝ)).Nonempty →
        ∃ σ : Fin n ≃ Fin n,
          IsCollinearConvex (⟨q ∘ σ⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) n) ∧
          IsUnitBoundedEdges (⟨q ∘ σ⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) n)) ∧
      (IsConvexSpacePolygon poly ∧ IsUnitEdges poly) := by
  obtain ⟨ι, q, hι, rfl, hq, hq_max⟩ := exists_planar_isMax_of_isMax hn hf hpoly hmax
  exact ⟨ι, q, hι, rfl, hq, maximizer_mem_frontier_hull hn hf hq hq_max,
    fun _ {m} {V} hV hV_hull e {i₁ i₂ s₁ s₂} hs12 h1 h2 hno ↦
      nondegenerate_edge_adjacent_dist_le_one hn hf hq hq_max hV hV_hull e hs12 h1 h2 hno,
    fun hnot ↦ collinear_boundary_order_unitBounded hn hf hq hq_max hnot,
    thm_convex1 hn hf hpoly hmax⟩

/-- Exact unpermuted Theorem 3.1 for collinear maximizers (`2 ≤ n`): if `poly` maximizes
`pairEnergyWithBot f` over `IsUnitBoundedEdges` polygons in `ℝ³` and its vertices are collinear,
then `poly` itself is a convex space `n`-gon with all edges of length `1`. -/
theorem thm_convex1_collinear {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ioi 0))
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) n} (hpoly : IsUnitBoundedEdges poly)
    (hmax : ∀ r : Polygon (EuclideanSpace ℝ (Fin 3)) n, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤ pairEnergyWithBot f poly)
    (hcol : Module.finrank ℝ (vectorSpan ℝ (Set.range poly)) ≤ 1) :
    IsConvexSpacePolygon poly ∧ IsUnitEdges poly := by
  obtain ⟨ι, q, hι, rfl, hq, hq_max⟩ := exists_planar_isMax_of_isMax hn hf hpoly hmax
  have hnot : ¬ (interior (q.hull ℝ)).Nonempty := fun hInt ↦ by
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range (q.map ι))) = 2 :=
      (finrank_vectorSpan_map_isometry hι).trans
        (finrank_vectorSpan_eq_two_of_nonempty_interior hInt)
    omega
  obtain ⟨σ, hΓ_col, hΓ_bdd⟩ := collinear_boundary_order_unitBounded hn hf hq hq_max hnot
  have hΓ_max : ∀ r : Polygon (EuclideanSpace ℝ (Fin 2)) n, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤
        pairEnergyWithBot f (⟨q ∘ σ⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) n) := fun r hr ↦ by
    rw [pairEnergyWithBot_comp_equiv]
    exact hq_max r hr
  have hΓ_unit := collinear_isUnitEdges_of_isMax hn hf hΓ_col hΓ_bdd hΓ_max
  obtain ⟨hq_col, hq_unit⟩ := collinear_lift_of_unitEdges hq hΓ_col hΓ_unit
  exact ⟨isConvexSpacePolygon_iff.mpr ⟨ι, q, hι, isPlanarConvexPolygon_iff.mpr (Or.inr hq_col),
    rfl⟩, isUnitEdges_map_isometry hι hq_unit⟩

/-- Exact unpermuted Theorem 3.1 at `n = 2`: every `2`-gon maximizer in `ℝ³` is a convex space
`2`-gon with unit edges and is congruent to the double straight arc `doubleStraightArcSpace 1`. -/
theorem thm_convex1_two {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ioi 0))
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 2} (hpoly : IsUnitBoundedEdges poly)
    (hmax : ∀ r : Polygon (EuclideanSpace ℝ (Fin 3)) 2, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤ pairEnergyWithBot f poly) :
    IsConvexSpacePolygon poly ∧ IsUnitEdges poly ∧ IsCongruentToDoubleArc (m := 1) poly := by
  have hd_le : dist (poly 0) (poly 1) ≤ 1 := by
    have hi := isUnitBoundedEdges_iff.mp hpoly 0
    rwa [Polygon.edgeLength_def, show finRotate 2 0 = 1 by decide] at hi
  have hd_arc : dist (doubleStraightArcSpace 1 0) (doubleStraightArcSpace 1 1) = 1 := by
    have hi := edgeLength_doubleStraightArcSpace (m := 1) le_rfl 0
    rwa [Polygon.edgeLength_def, show finRotate 2 0 = 1 by decide] at hi
  have hge := hmax (doubleStraightArcSpace 1)
    (isConvexSpacePolygon_doubleStraightArcSpace (m := 1) le_rfl).2.isUnitBoundedEdges
  have hE2 : ∀ (g : ℝ → ℝ) (q : Polygon (EuclideanSpace ℝ (Fin 3)) 2),
      pairEnergyWithBot g q = Polygon.evalIoiWithBot g (dist (q 0) (q 1)) := fun g q ↦ by
    rw [pairEnergyWithBot_def, Fin.sum_univ_two, show Finset.Ioi (0 : Fin 2) = {1} by decide,
      show Finset.Ioi (1 : Fin 2) = ∅ by decide, Finset.sum_singleton, Finset.sum_empty, add_zero]
  rw [hE2 f poly, hE2 f (doubleStraightArcSpace 1), hd_arc,
    Polygon.evalIoiWithBot_of_pos f zero_lt_one] at hge
  have hd01 : dist (poly 0) (poly 1) = 1 := by
    by_contra hne
    exact (evalIoiWithBot_lt_of_lt_one hf dist_nonneg (lt_of_le_of_ne hd_le hne)).not_ge hge
  have hunit : IsUnitEdges poly := isUnitEdges_iff.mpr fun i ↦ by
    rw [Polygon.edgeLength_def]
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · rw [show finRotate 2 0 = 1 by decide, hd01]
    · rw [show finRotate 2 1 = 0 by decide, dist_comm, hd01]
  have hcol : Module.finrank ℝ (vectorSpan ℝ (Set.range poly)) ≤ 1 := by
    have hle : vectorSpan ℝ (Set.range poly) ≤ ℝ ∙ (poly 1 - poly 0) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      change poly i -ᵥ poly j ∈ ℝ ∙ (poly 1 - poly 0)
      rw [vsub_eq_sub]
      rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
        rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
      · rw [sub_self]; exact Submodule.zero_mem _
      · have hmem : -(poly 1 - poly 0) ∈ ℝ ∙ (poly 1 - poly 0) :=
          (ℝ ∙ (poly 1 - poly 0)).neg_mem (Submodule.subset_span (Set.mem_singleton _))
        simpa [neg_sub] using hmem
      · exact Submodule.subset_span (Set.mem_singleton _)
      · rw [sub_self]; exact Submodule.zero_mem _
    have hne : poly 1 - poly 0 ≠ 0 := fun h ↦ by
      rw [dist_comm, dist_eq_norm, h, norm_zero] at hd01; norm_num at hd01
    exact (Submodule.finrank_mono hle).trans (finrank_span_singleton hne).le
  have hconv := (thm_convex1_collinear le_rfl hf hpoly hmax hcol).1
  have hpow : powerEnergyWithBot 1 poly = powerEnergyWithBot 1 (doubleStraightArcSpace 1) := by
    rw [powerEnergyWithBot_def, powerEnergyWithBot_def, hE2, hE2, hd01, hd_arc]
  exact ⟨hconv, hunit, (powerEnergyWithBot_two_max_iff 1 hpoly).mp hpow⟩

/-- Exact unpermuted Theorem 3.1 at `n = 3`: every `3`-gon maximizer in `ℝ³` is a convex space
`3`-gon with unit edges and is congruent to the unit equilateral triangle `unitRegularSpace 3`. -/
theorem thm_convex1_three {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ioi 0))
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 3} (hpoly : IsUnitBoundedEdges poly)
    (hmax : ∀ r : Polygon (EuclideanSpace ℝ (Fin 3)) 3, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤ pairEnergyWithBot f poly) :
    IsConvexSpacePolygon poly ∧ IsUnitEdges poly ∧ IsCongruentToRegular poly := by
  have h01_le : dist (poly 0) (poly 1) ≤ 1 := by
    simpa [Polygon.edgeLength_def] using isUnitBoundedEdges_iff.mp hpoly 0
  have h12_le : dist (poly 1) (poly 2) ≤ 1 := by
    simpa [Polygon.edgeLength_def] using isUnitBoundedEdges_iff.mp hpoly 1
  have h02_le : dist (poly 0) (poly 2) ≤ 1 := by
    rw [dist_comm]; simpa [Polygon.edgeLength_def] using isUnitBoundedEdges_iff.mp hpoly 2
  have hr01 : dist (unitRegularSpace 3 0) (unitRegularSpace 3 1) = 1 := by
    simpa [Polygon.edgeLength_def] using edgeLength_unitRegularSpace (by omega : 2 ≤ 3) 0
  have hr12 : dist (unitRegularSpace 3 1) (unitRegularSpace 3 2) = 1 := by
    simpa [Polygon.edgeLength_def] using edgeLength_unitRegularSpace (by omega : 2 ≤ 3) 1
  have hr02 : dist (unitRegularSpace 3 0) (unitRegularSpace 3 2) = 1 := by
    rw [dist_comm]
    simpa [Polygon.edgeLength_def] using edgeLength_unitRegularSpace (by omega : 2 ≤ 3) 2
  have hE3 : ∀ (g : ℝ → ℝ) (q : Polygon (EuclideanSpace ℝ (Fin 3)) 3), pairEnergyWithBot g q =
      Polygon.evalIoiWithBot g (dist (q 0) (q 1)) + Polygon.evalIoiWithBot g (dist (q 0) (q 2)) +
        Polygon.evalIoiWithBot g (dist (q 1) (q 2)) := fun g q ↦ by
    rw [pairEnergyWithBot_def, Fin.sum_univ_three,
      show Finset.Ioi (0 : Fin 3) = {1, 2} by decide,
      show Finset.Ioi (1 : Fin 3) = {2} by decide,
      show Finset.Ioi (2 : Fin 3) = ∅ by decide,
      Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.sum_singleton, Finset.sum_singleton, Finset.sum_empty, add_zero, add_assoc]
  have hge := hmax (unitRegularSpace 3)
    (isConvexSpacePolygon_unitRegularSpace (by omega : 3 ≤ 3)).2.isUnitBoundedEdges
  rw [hE3 f poly, hE3 f (unitRegularSpace 3), hr01, hr02, hr12,
    Polygon.evalIoiWithBot_of_pos f zero_lt_one] at hge
  have hle_eval : ∀ d : ℝ, 0 ≤ d → d ≤ 1 →
      Polygon.evalIoiWithBot f d ≤ (f 1 : WithBot ℝ) := fun d hd0 hd1 ↦ by
    rcases eq_or_lt_of_le hd1 with rfl | hlt
    · rw [Polygon.evalIoiWithBot_of_pos f zero_lt_one]
    · exact (evalIoiWithBot_lt_of_lt_one hf hd0 hlt).le
  have h01 : dist (poly 0) (poly 1) = 1 := by
    by_contra hne
    exact (withBot_add3_lt_of_le (hle_eval _ dist_nonneg h01_le) (hle_eval _ dist_nonneg h02_le)
      (hle_eval _ dist_nonneg h12_le)
      (Or.inl (evalIoiWithBot_lt_of_lt_one hf dist_nonneg (lt_of_le_of_ne h01_le hne)))).not_ge hge
  have h02 : dist (poly 0) (poly 2) = 1 := by
    by_contra hne
    exact (withBot_add3_lt_of_le (hle_eval _ dist_nonneg h01_le) (hle_eval _ dist_nonneg h02_le)
      (hle_eval _ dist_nonneg h12_le) (Or.inr (Or.inl
        (evalIoiWithBot_lt_of_lt_one hf dist_nonneg (lt_of_le_of_ne h02_le hne))))).not_ge hge
  have h12 : dist (poly 1) (poly 2) = 1 := by
    by_contra hne
    exact (withBot_add3_lt_of_le (hle_eval _ dist_nonneg h01_le) (hle_eval _ dist_nonneg h02_le)
      (hle_eval _ dist_nonneg h12_le) (Or.inr (Or.inr
        (evalIoiWithBot_lt_of_lt_one hf dist_nonneg (lt_of_le_of_ne h12_le hne))))).not_ge hge
  have hpow : powerEnergyWithBot 1 poly = powerEnergyWithBot 1 (unitRegularSpace 3) := by
    rw [powerEnergyWithBot_def, powerEnergyWithBot_def, hE3, hE3, h01, h02, h12, hr01, hr02, hr12]
  have hreg := (powerEnergyWithBot_three_max_iff 1 hpoly).mp hpow
  obtain ⟨τ, hτ, rfl⟩ := isCongruentToRegular_iff.mp hreg
  refine ⟨isConvexSpacePolygon_iff.mpr
      ⟨τ, Polygon.unitRegular 3 0 0, hτ, isPlanarConvexPolygon_unitRegular le_rfl, rfl⟩,
    isUnitEdges_map_isometry hτ
      (isUnitEdges_iff.mpr (Polygon.edgeLength_unitRegular (by omega) 0 0)),
    hreg⟩

/-- Exact unpermuted Theorem 3.1 at `n = 4`: every `4`-gon maximizer of `pairEnergyWithBot f`
over `IsUnitBoundedEdges` polygons in `ℝ³` (`StrictMonoOn f (Set.Ioi 0)`) is a convex space
`4`-gon with all edges of length `1`. -/
theorem thm_convex1_four {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ioi 0))
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 4} (hpoly : IsUnitBoundedEdges poly)
    (hmax : ∀ r : Polygon (EuclideanSpace ℝ (Fin 3)) 4, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤ pairEnergyWithBot f poly) :
    IsConvexSpacePolygon poly ∧ IsUnitEdges poly :=
  thm_convex1 (by omega) hf hpoly hmax

/-- Exact unpermuted Theorem 3.1 whenever a boundary-reordered polygon is congruent to the regular
`n`-gon (`3 ≤ n`): `poly` itself is a convex space `n`-gon, unit-edged, and congruent to
`unitRegularSpace n`. -/
theorem thm_convex1_regular {n : ℕ} (hn : 3 ≤ n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) n} (hpoly : IsUnitBoundedEdges poly)
    {σ : Fin n ≃ Fin n}
    (hreg : IsCongruentToRegular (⟨poly ∘ σ⟩ : Polygon (EuclideanSpace ℝ (Fin 3)) n)) :
    IsConvexSpacePolygon poly ∧ IsUnitEdges poly ∧ IsCongruentToRegular poly :=
  space_regular_lift_of_unitEdges hn hpoly hreg

private lemma polygon_isMax_of_curve_isMax {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    {γ : NonExtensibleClosedCurve n}
    (hmax : ∀ δ : NonExtensibleClosedCurve n,
      pairEnergyWithBot f δ.toPolygon ≤ pairEnergyWithBot f γ.toPolygon) :
    ∀ r : Polygon (EuclideanSpace ℝ (Fin 3)) n, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤ pairEnergyWithBot f γ.toPolygon := fun r hr ↦ by
  obtain ⟨δ, hδ_poly, _⟩ := exists_nonExtensibleClosedCurve_toPolygon_eq hn hr
  rw [← hδ_poly]
  exact hmax δ

/-- Straight-segment characterization along a non-extensible closed curve: whenever `γ.toPolygon`
has all edges of length `1`, `γ` traces the straight line segment between `γ.toPolygon i` and
`γ.toPolygon (finRotate n i)` on each `[i, i + 1]`. -/
theorem thm_convex1_curve_straight_segments {n : ℕ} {γ : NonExtensibleClosedCurve n}
    (hunit : IsUnitEdges γ.toPolygon) (i : Fin n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    γ ((i : ℝ) + t) = AffineMap.lineMap (γ.toPolygon i) (γ.toPolygon (finRotate n i)) t :=
  γ.eq_lineMap_of_edgeLength_eq_one i (isUnitEdges_iff.mp hunit i) ht0 ht1

/-- Curve version of Theorem 3.1 (`\label{convex1}`, `2 ≤ n`): if a non-extensible closed curve `γ`
maximizes `pairEnergyWithBot f ·.toPolygon` (`StrictMonoOn f (Set.Ioi 0)`), then `γ.toPolygon` is
a convex space `n`-gon with all edges of length `1` and `γ` traces straight line segments between
consecutive vertices. -/
theorem thm_convex1_curve {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ioi 0))
    {γ : NonExtensibleClosedCurve n}
    (hmax : ∀ δ : NonExtensibleClosedCurve n,
      pairEnergyWithBot f δ.toPolygon ≤ pairEnergyWithBot f γ.toPolygon) :
    IsConvexSpacePolygon γ.toPolygon ∧ IsUnitEdges γ.toPolygon ∧
      ∀ (i : Fin n) {t : ℝ}, 0 ≤ t → t ≤ 1 →
        γ ((i : ℝ) + t) =
          AffineMap.lineMap (γ.toPolygon i) (γ.toPolygon (finRotate n i)) t := by
  obtain ⟨hconv, hunit⟩ :=
    thm_convex1 hn hf γ.isUnitBoundedEdges (polygon_isMax_of_curve_isMax (by omega) hmax)
  exact ⟨hconv, hunit, fun i _ ht0 ht1 ↦ thm_convex1_curve_straight_segments hunit i ht0 ht1⟩

/-- Exact unpermuted curve Theorem 3.1 at `n = 2`. -/
theorem thm_convex1_curve_two {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ioi 0))
    {γ : NonExtensibleClosedCurve 2}
    (hmax : ∀ δ : NonExtensibleClosedCurve 2,
      pairEnergyWithBot f δ.toPolygon ≤ pairEnergyWithBot f γ.toPolygon) :
    IsConvexSpacePolygon γ.toPolygon ∧ IsUnitEdges γ.toPolygon ∧
      IsCongruentToDoubleArc (m := 1) γ.toPolygon :=
  thm_convex1_two hf γ.isUnitBoundedEdges (polygon_isMax_of_curve_isMax (by omega) hmax)

/-- Exact unpermuted curve Theorem 3.1 at `n = 3`. -/
theorem thm_convex1_curve_three {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ioi 0))
    {γ : NonExtensibleClosedCurve 3}
    (hmax : ∀ δ : NonExtensibleClosedCurve 3,
      pairEnergyWithBot f δ.toPolygon ≤ pairEnergyWithBot f γ.toPolygon) :
    IsConvexSpacePolygon γ.toPolygon ∧ IsUnitEdges γ.toPolygon ∧
      IsCongruentToRegular γ.toPolygon :=
  thm_convex1_three hf γ.isUnitBoundedEdges (polygon_isMax_of_curve_isMax (by omega) hmax)

/-- Exact unpermuted curve Theorem 3.1 at `n = 4`. -/
theorem thm_convex1_curve_four {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ioi 0))
    {γ : NonExtensibleClosedCurve 4}
    (hmax : ∀ δ : NonExtensibleClosedCurve 4,
      pairEnergyWithBot f δ.toPolygon ≤ pairEnergyWithBot f γ.toPolygon) :
    IsConvexSpacePolygon γ.toPolygon ∧ IsUnitEdges γ.toPolygon :=
  thm_convex1_four hf γ.isUnitBoundedEdges (polygon_isMax_of_curve_isMax (by omega) hmax)

end ConvexityReduction

end Papers.arxiv_2306_10488
