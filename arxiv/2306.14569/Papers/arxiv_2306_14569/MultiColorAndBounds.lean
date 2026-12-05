module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamalakar Karlapalem, "Scenic Routes in
   $R^d$", arXiv:2306.14569, https://arxiv.org/abs/2306.14569. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Papers.arxiv_2306_14569.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2306_14569.HighDim

/-!
# Centroid Scenic Points, Multi-Color Points, and Arrangement Bounds (Sections 6 & 7)

Formalization of Sections 6 and 7 of *Scenic Routes in $R^d$* (`arXiv:2306.14569`), covering:

* Centroid scenic points (`paper.md:216, 224`): membership in `convexHull ℝ S`, exact
  parallel-axis identity `∑ dist(p, x)^2 = ∑ dist(c, x)^2 + |S| dist(p, c)^2`, unique
  sum-of-squared-distances optimality, and the union centroid `centroidScenicPoint (R_P ∪ C_P)`.
* Multi-color and three-color scenic points (`paper.md:226–228`): equivalence of pairwise
  multi-color scenic points with two-color bisectors, and existence and uniqueness of the
  three-color scenic point (circumcenter via `Affine.Simplex.circumcenter`) for three
  non-collinear differently colored points in `ℝ²`.
* Exact combinatorial growth bounds (`paper.md:57, 83, 234`):
  - Two-color scenic lines: `|(twoColorBisectors R B)| ≤ |R| · |B| ≤ (|R| + |B|)^2 / 4`.
  - All-pairs scenic lines: `|(allPairsBisectors S)| ≤ n.choose 2`.
  - Formalization-note disproof (`card_allPairsBisectors_100_lt`,
    `card_twoColorBisectors_100_lt`) refuting the literal claim *"For 100 points, 100 million
    scenic lines are there"* (`paper.md:234`), showing `≤ 2500` (two-color) and `≤ 4950`
    (all pairs).
  - Exact `O(n^4)` bound on planar bisector intersection points `|I_P| ≤ (|R|·|B|).choose 2`
    (`32 * |I_P| ≤ n^4`), consistent with Figure 2 (`26 ≤ 28`) and Figure 3 (`107 ≤ 120`),
    plus the exact `O(n^4)` upper bound on consecutive scenic edges `|E_P|`.
-/

public section

namespace Papers.arxiv_2306_14569

open scoped RealInnerProductSpace

/-! ### Section 6.1: Centroid Scenic Points -/

/-- The centroid scenic point of any nonempty finite set `S ⊆ ℝ^d` lies in its convex hull
(`paper.md:216`). -/
theorem centroidScenicPoint_mem_convexHull {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS : S.Nonempty) :
    centroidScenicPoint S ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [centroidScenicPoint_eq_finset_centroid]
  exact S.centroid_mem_convexHull hS

/-- For nonempty class point sets `R_P, C_P`, the centroid of `R_P ∪ C_P` lies in
`convexHull ℝ (R_P ∪ C_P)` (clarifying the notation `R_P ∪ C_P` in `paper.md:224`). -/
theorem centroidScenicPoint_union_mem_convexHull {d : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin d))]
    {R_P C_P : Finset (EuclideanSpace ℝ (Fin d))} (hR : R_P.Nonempty) :
    centroidScenicPoint (R_P ∪ C_P) ∈
      convexHull ℝ ((R_P ∪ C_P : Finset (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) :=
  centroidScenicPoint_mem_convexHull (hR.mono Finset.subset_union_left)

/-- Exact parallel-axis identity for `centroidScenicPoint S`: for any nonempty finite set `S`
and any query point `p ∈ ℝ^d`,
`∑ x ∈ S, dist p x ^ 2 = ∑ x ∈ S, dist c x ^ 2 + S.card * dist p c ^ 2`. -/
theorem sum_dist_sq_eq_centroid_add {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS : S.Nonempty)
    (p : EuclideanSpace ℝ (Fin d)) :
    ∑ x ∈ S, dist p x ^ 2 =
      ∑ x ∈ S, dist (centroidScenicPoint S) x ^ 2 +
        (S.card : ℝ) * dist p (centroidScenicPoint S) ^ 2 := by
  let c := centroidScenicPoint S
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hcard_ne : (S.card : ℝ) ≠ 0 := hcard_pos.ne'
  have hc_sum : c = ∑ x ∈ S, ((S.card : ℝ)⁻¹) • x := by
    rw [show c = S.centroid ℝ id from centroidScenicPoint_eq_finset_centroid S,
      Finset.centroid_def,
      Finset.affineCombination_eq_linear_combination S id (S.centroidWeights ℝ)
        (S.sum_centroidWeights_eq_one_of_nonempty ℝ hS)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.centroidWeights_apply, id_eq]
  have hzero : ∑ x ∈ S, (c - x) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hc_sum,
      ← Finset.smul_sum, smul_smul, mul_inv_cancel₀ hcard_ne, one_smul, sub_self]
  have hterm : ∀ x ∈ S,
      dist p x ^ 2 = dist p c ^ 2 + 2 * ⟪p - c, c - x⟫ + dist c x ^ 2 := by
    intro x _
    have hsplit : p - x = (p - c) + (c - x) := by abel
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hsplit, norm_add_sq_real]
  calc
    ∑ x ∈ S, dist p x ^ 2
        = ∑ x ∈ S, (dist p c ^ 2 + 2 * ⟪p - c, c - x⟫ + dist c x ^ 2) :=
          Finset.sum_congr rfl hterm
    _ = (∑ _x ∈ S, dist p c ^ 2) + (∑ x ∈ S, 2 * ⟪p - c, c - x⟫) +
          (∑ x ∈ S, dist c x ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = (S.card : ℝ) * dist p c ^ 2 + 2 * ⟪p - c, ∑ x ∈ S, (c - x)⟫ +
          ∑ x ∈ S, dist c x ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum]
    _ = ∑ x ∈ S, dist c x ^ 2 + (S.card : ℝ) * dist p c ^ 2 := by
          rw [hzero, inner_zero_right, mul_zero, add_zero, add_comm]

/-- Variational optimality of the centroid scenic point: `centroidScenicPoint S` uniquely
minimizes the sum of squared distances to `S` (`paper.md:216`). -/
theorem centroidScenicPoint_minimizes_sum_dist_sq {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS : S.Nonempty)
    (p : EuclideanSpace ℝ (Fin d)) :
    ∑ x ∈ S, dist (centroidScenicPoint S) x ^ 2 ≤ ∑ x ∈ S, dist p x ^ 2 := by
  rw [sum_dist_sq_eq_centroid_add hS p]
  have hnn : 0 ≤ (S.card : ℝ) * dist p (centroidScenicPoint S) ^ 2 := by positivity
  linarith

/-- Uniqueness of the squared-distance minimizer at `centroidScenicPoint S`. -/
theorem eq_centroidScenicPoint_of_sum_dist_sq_eq {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS : S.Nonempty)
    {p : EuclideanSpace ℝ (Fin d)}
    (heq : ∑ x ∈ S, dist p x ^ 2 = ∑ x ∈ S, dist (centroidScenicPoint S) x ^ 2) :
    p = centroidScenicPoint S := by
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hid := sum_dist_sq_eq_centroid_add hS p
  have hmul : (S.card : ℝ) * dist p (centroidScenicPoint S) ^ 2 = 0 := by linarith
  have hsq : dist p (centroidScenicPoint S) ^ 2 = 0 :=
    (mul_eq_zero.mp hmul).resolve_left hcard_pos.ne'
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-! ### Section 6.2: Multi-Color and Three-Color Scenic Points -/

/-- A point is a pairwise multi-color scenic point iff it lies on the perpendicular bisector of
some pair of differently colored points (`paper.md:226`). -/
theorem isTwoColorScenicPoint_iff_exists_bisector {d : ℕ} {C : Type*}
    {P : Set (ColoredPoint d C)} {q : EuclideanSpace ℝ (Fin d)} :
    IsTwoColorScenicPoint P q ↔
      ∃ p₁ ∈ P, ∃ p₂ ∈ P, p₁.color ≠ p₂.color ∧ q ∈ scenicBisector p₁.pos p₂.pos := by
  rw [isTwoColorScenicPoint_iff]
  simp only [isScenicPointFor_iff_mem_scenicBisector]

/-- Three-color scenic point theorem in `ℝ²` (`paper.md:228`): for three non-collinear points
of pairwise distinct colors in `ℝ²`, there exists a unique point `q` equidistant from all three
(namely their circumcenter), and `q` is simultaneously the unique intersection of the pairwise
two-color scenic bisectors. -/
theorem existsUnique_threeColorScenicPoint_2D {C : Type*}
    {p₁ p₂ p₃ : ColoredPoint 2 C}
    (hc₁₂ : p₁.color ≠ p₂.color) (hc₂₃ : p₂.color ≠ p₃.color) (hc₁₃ : p₁.color ≠ p₃.color)
    (haff : AffineIndependent ℝ ![p₁.pos, p₂.pos, p₃.pos]) :
    let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := ⟨![p₁.pos, p₂.pos, p₃.pos], haff⟩
    (∃! q : EuclideanSpace ℝ (Fin 2),
      q ∈ scenicBisector p₁.pos p₂.pos ∧ q ∈ scenicBisector p₂.pos p₃.pos) ∧
      s.circumcenter ∈ scenicBisector p₁.pos p₂.pos ∧
      s.circumcenter ∈ scenicBisector p₂.pos p₃.pos ∧
      s.circumcenter ∈ scenicBisector p₁.pos p₃.pos ∧
      IsThreeColorScenicPoint ({p₁, p₂, p₃} : Set (ColoredPoint 2 C)) s.circumcenter := by
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := ⟨![p₁.pos, p₂.pos, p₃.pos], haff⟩
  have hspan_top : affineSpan ℝ (Set.range s.points) = ⊤ := by
    rw [haff.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp
  have hd0 : dist s.circumcenter p₁.pos = s.circumradius :=
    s.dist_circumcenter_eq_circumradius' 0
  have hd1 : dist s.circumcenter p₂.pos = s.circumradius :=
    s.dist_circumcenter_eq_circumradius' 1
  have hd2 : dist s.circumcenter p₃.pos = s.circumradius :=
    s.dist_circumcenter_eq_circumradius' 2
  have hmem₁₂ : s.circumcenter ∈ scenicBisector p₁.pos p₂.pos := by
    rw [mem_scenicBisector_iff_dist_eq, hd0, hd1]
  have hmem₂₃ : s.circumcenter ∈ scenicBisector p₂.pos p₃.pos := by
    rw [mem_scenicBisector_iff_dist_eq, hd1, hd2]
  have hmem₁₃ : s.circumcenter ∈ scenicBisector p₁.pos p₃.pos := by
    rw [mem_scenicBisector_iff_dist_eq, hd0, hd2]
  refine ⟨⟨s.circumcenter, ⟨hmem₁₂, hmem₂₃⟩, ?_⟩, hmem₁₂, hmem₂₃, hmem₁₃, ?_⟩
  · intro q ⟨hq₁₂, hq₂₃⟩
    rw [mem_scenicBisector_iff_dist_eq] at hq₁₂ hq₂₃
    have hq_span : q ∈ affineSpan ℝ (Set.range s.points) := by
      rw [hspan_top]
      exact AffineSubspace.mem_top ℝ _ q
    refine s.eq_circumcenter_of_dist_eq hq_span (r := dist p₁.pos q) (fun i ↦ ?_)
    fin_cases i
    · rfl
    · exact (dist_comm p₂.pos q).trans (hq₁₂.symm.trans (dist_comm q p₁.pos))
    · exact (dist_comm p₃.pos q).trans ((hq₁₂.trans hq₂₃).symm.trans (dist_comm q p₁.pos))
  · rw [isThreeColorScenicPoint_iff]
    exact ⟨p₁, by simp, p₂, by simp, p₃, by simp, hc₁₂, hc₂₃, hc₁₃,
      hd0.trans hd1.symm, hd1.trans hd2.symm⟩

/-! ### Section 7: Exact Combinatorial Bounds on Scenic Lines, Intersections, and Edges -/

/-- The finite set of distinct perpendicular bisectors determined by two-color pairs `(r, b)`
with `r ∈ R` and `b ∈ B`. -/
noncomputable def twoColorBisectors {d : ℕ}
    (R B : Finset (EuclideanSpace ℝ (Fin d))) :
    Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact (R ×ˢ B).image (fun p ↦ scenicBisector p.1 p.2)

/-- The finite set of distinct perpendicular bisectors determined by all pairs of distinct
points from a finite point set `S ⊆ ℝ^d`. -/
noncomputable def allPairsBisectors {d : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin d))) :
    Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact S.offDiag.image (fun p ↦ scenicBisector p.1 p.2)

/-- The number of distinct two-color scenic bisectors is at most `|R| · |B|` (`paper.md:49`). -/
theorem card_twoColorBisectors_le_mul {d : ℕ}
    (R B : Finset (EuclideanSpace ℝ (Fin d))) :
    (twoColorBisectors R B).card ≤ R.card * B.card := by
  classical
  calc
    (twoColorBisectors R B).card ≤ (R ×ˢ B).card := Finset.card_image_le
    _ = R.card * B.card := Finset.card_product R B

/-- AM-GM quadratic upper bound: `4 * |twoColorBisectors R B| ≤ (|R| + |B|)^2`. -/
theorem four_mul_card_twoColorBisectors_le_sq {d : ℕ}
    (R B : Finset (EuclideanSpace ℝ (Fin d))) :
    4 * (twoColorBisectors R B).card ≤ (R.card + B.card) ^ 2 := by
  have hmul := card_twoColorBisectors_le_mul R B
  have hamgm : 4 * (R.card * B.card) ≤ (R.card + B.card) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((R.card : ℤ) - (B.card : ℤ))]
  omega

/-- Exact quadratic upper bound on two-color scenic bisectors:
`|twoColorBisectors R B| ≤ (|R| + |B|)^2 / 4`. -/
theorem card_twoColorBisectors_le_sq_div_four {d : ℕ}
    (R B : Finset (EuclideanSpace ℝ (Fin d))) :
    (twoColorBisectors R B).card ≤ (R.card + B.card) ^ 2 / 4 := by
  have h := four_mul_card_twoColorBisectors_le_sq R B
  omega

/-- Exact quadratic upper bound on all-pairs scenic bisectors: for any `n`-point set `S ⊆ ℝ^d`,
there are at most `n.choose 2` distinct perpendicular bisectors. -/
theorem card_allPairsBisectors_le_choose_two {d : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin d))) :
    (allPairsBisectors S).card ≤ S.card.choose 2 := by
  classical
  have h2 : 2 * (allPairsBisectors S).card ≤ S.offDiag.card := by
    have hsum : S.offDiag.card =
        ∑ H ∈ allPairsBisectors S,
          (S.offDiag.filter (fun p ↦ scenicBisector p.1 p.2 = H)).card := by
      simpa [allPairsBisectors] using
        (Finset.card_eq_sum_card_image (f := fun p : _ × _ ↦ scenicBisector p.1 p.2) S.offDiag)
    rw [hsum]
    calc
      2 * (allPairsBisectors S).card = ∑ _H ∈ allPairsBisectors S, 2 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ H ∈ allPairsBisectors S,
            (S.offDiag.filter (fun p ↦ scenicBisector p.1 p.2 = H)).card := by
        refine Finset.sum_le_sum fun H hH ↦ ?_
        rw [allPairsBisectors, Finset.mem_image] at hH
        rcases hH with ⟨⟨a, b⟩, hab, hH_eq⟩
        rw [Finset.mem_offDiag] at hab
        have hba_mem : (b, a) ∈ S.offDiag.filter (fun p ↦ scenicBisector p.1 p.2 = H) := by
          rw [Finset.mem_filter, Finset.mem_offDiag]
          exact ⟨⟨hab.2.1, hab.1, hab.2.2.symm⟩, by rw [scenicBisector_comm, hH_eq]⟩
        have hab_mem : (a, b) ∈ S.offDiag.filter (fun p ↦ scenicBisector p.1 p.2 = H) := by
          rw [Finset.mem_filter, Finset.mem_offDiag]
          exact ⟨hab, hH_eq⟩
        have hpair_ne : (a, b) ≠ (b, a) := by
          intro h
          exact hab.2.2 (congrArg Prod.fst h)
        have hsub : ({(a, b), (b, a)} : Finset _) ⊆
            S.offDiag.filter (fun p ↦ scenicBisector p.1 p.2 = H) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hab_mem
          · rw [Finset.mem_singleton.mp hx']
            exact hba_mem
        calc
          2 = ({(a, b), (b, a)} : Finset _).card := (Finset.card_pair hpair_ne).symm
          _ ≤ (S.offDiag.filter (fun p ↦ scenicBisector p.1 p.2 = H)).card :=
            Finset.card_le_card hsub
  have hoff : S.offDiag.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card]
    cases hc : S.card with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.mul_succ, Nat.add_sub_cancel]
  rw [Nat.choose_two_right]
  omega

/-- Formalization-note disproof (`paper.md:234`): for any 100 points partitioned into red and
blue sets `R, B ⊆ ℝ²` (`|R| + |B| = 100`), there are at most `2500` scenic lines, strictly
fewer than the `100,000,000` stated in Section 7. -/
theorem card_twoColorBisectors_100_lt
    {R B : Finset (EuclideanSpace ℝ (Fin 2))} (h100 : R.card + B.card = 100) :
    (twoColorBisectors R B).card ≤ 2500 ∧ (twoColorBisectors R B).card < 100000000 := by
  have h := card_twoColorBisectors_le_sq_div_four R B
  rw [h100] at h
  omega

/-- Formalization-note disproof (`paper.md:234`): even counting all unordered pairs among any
100 points in `ℝ²`, there are at most `4950` scenic lines, strictly fewer than `100,000,000`. -/
theorem card_allPairsBisectors_100_lt
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (h100 : S.card = 100) :
    (allPairsBisectors S).card ≤ 4950 ∧ (allPairsBisectors S).card < 100000000 := by
  have h := card_allPairsBisectors_le_choose_two S
  rw [h100] at h
  norm_num [Nat.choose] at h
  omega

/-- Two distinct 1-dimensional affine lines in `ℝ²` intersect in at most one point. -/
theorem planar_lines_inter_subsingleton
    {H₁ H₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hne : H₁ ≠ H₂)
    (h1 : Module.finrank ℝ H₁.direction = 1)
    (h2 : Module.finrank ℝ H₂.direction = 1) :
    ((H₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩
      (H₂ : Set (EuclideanSpace ℝ (Fin 2)))).Subsingleton := by
  intro p hp q hq
  by_contra hpq
  have hv_ne : q -ᵥ p ≠ 0 := vsub_ne_zero.mpr (Ne.symm hpq)
  have hv₁ : q -ᵥ p ∈ H₁.direction := AffineSubspace.vsub_mem_direction hq.1 hp.1
  have hv₂ : q -ᵥ p ∈ H₂.direction := AffineSubspace.vsub_mem_direction hq.2 hp.2
  have hspan_le₁ : (ℝ ∙ (q -ᵥ p)) ≤ H₁.direction :=
    Submodule.span_singleton_le_iff_mem _ _ |>.mpr hv₁
  have hspan_le₂ : (ℝ ∙ (q -ᵥ p)) ≤ H₂.direction :=
    Submodule.span_singleton_le_iff_mem _ _ |>.mpr hv₂
  have hdir₁ : (ℝ ∙ (q -ᵥ p)) = H₁.direction :=
    Submodule.eq_of_le_of_finrank_eq hspan_le₁ (by rw [finrank_span_singleton hv_ne, h1])
  have hdir₂ : (ℝ ∙ (q -ᵥ p)) = H₂.direction :=
    Submodule.eq_of_le_of_finrank_eq hspan_le₂ (by rw [finrank_span_singleton hv_ne, h2])
  apply hne
  ext x
  have hx₁ : x ∈ H₁ ↔ x -ᵥ p ∈ H₁.direction :=
    (AffineSubspace.vsub_right_mem_direction_iff_mem hp.1 x).symm
  have hx₂ : x ∈ H₂ ↔ x -ᵥ p ∈ H₂.direction :=
    (AffineSubspace.vsub_right_mem_direction_iff_mem hp.2 x).symm
  rw [hx₁, hx₂, ← hdir₁, ← hdir₂]

/-- Exact `O(n^4)` upper bound on planar bisector intersections `|I_P|` (`paper.md:57, 83, 234`):
for disjoint finite red and blue point sets `R, B ⊆ ℝ²`, the set `scenicIntersections R B` is
finite and satisfies
`|I_P| ≤ (|twoColorBisectors R B|).choose 2 ≤ (|R| · |B|).choose 2`,
whence `32 * |I_P| ≤ (|R| + |B|)^4`. -/
theorem scenicIntersections_finite_and_ncard_le
    {R B : Finset (EuclideanSpace ℝ (Fin 2))} (hdisj : Disjoint R B) :
    let I := scenicIntersections (R : Set (EuclideanSpace ℝ (Fin 2)))
      (B : Set (EuclideanSpace ℝ (Fin 2)))
    I.Finite ∧
      I.ncard ≤ (twoColorBisectors R B).card.choose 2 ∧
      I.ncard ≤ (R.card * B.card).choose 2 ∧
      32 * I.ncard ≤ (R.card + B.card) ^ 4 := by
  classical
  let L := twoColorBisectors R B
  let I := scenicIntersections (R : Set (EuclideanSpace ℝ (Fin 2)))
    (B : Set (EuclideanSpace ℝ (Fin 2)))
  have hline : ∀ H ∈ L, Module.finrank ℝ H.direction = 1 := by
    intro H hH
    rw [show L = (R ×ˢ B).image (fun p ↦ scenicBisector p.1 p.2) from rfl,
      Finset.mem_image] at hH
    rcases hH with ⟨⟨r, b⟩, hrb, rfl⟩
    rw [Finset.mem_product] at hrb
    have hne : r ≠ b := fun heq ↦ Finset.disjoint_left.mp hdisj hrb.1 (heq ▸ hrb.2)
    exact finrank_direction_scenicBisector_2D hne
  -- Map each 2-element subset of L to its unique intersection point (when it exists)
  let pairs := L.powersetCard 2
  have hcover : I ⊆ ⋃ s ∈ pairs,
      {p : EuclideanSpace ℝ (Fin 2) | ∀ H ∈ s, p ∈ H} := by
    intro p hp
    rw [mem_scenicIntersections_iff] at hp
    rcases hp with ⟨r₁, hr₁, b₁, hb₁, r₂, hr₂, b₂, hb₂, hne, hp₁, hp₂⟩
    have hH₁ : scenicBisector r₁ b₁ ∈ L :=
      Finset.mem_image.mpr ⟨(r₁, b₁), Finset.mem_product.mpr ⟨hr₁, hb₁⟩, rfl⟩
    have hH₂ : scenicBisector r₂ b₂ ∈ L :=
      Finset.mem_image.mpr ⟨(r₂, b₂), Finset.mem_product.mpr ⟨hr₂, hb₂⟩, rfl⟩
    refine Set.mem_biUnion (x := ({scenicBisector r₁ b₁, scenicBisector r₂ b₂} : Finset _)) ?_ ?_
    · rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair hne⟩
      intro H hH
      rcases Finset.mem_insert.mp hH with rfl | hH'
      · exact hH₁
      · rw [Finset.mem_singleton.mp hH']
        exact hH₂
    · intro H hH
      rcases Finset.mem_insert.mp hH with rfl | hH'
      · exact hp₁
      · rw [Finset.mem_singleton.mp hH']
        exact hp₂
  have hsub : ∀ s ∈ pairs, ({p : EuclideanSpace ℝ (Fin 2) | ∀ H ∈ s, p ∈ H}).Subsingleton := by
    intro s hs
    rw [Finset.mem_powersetCard] at hs
    rcases Finset.card_eq_two.mp hs.2 with ⟨H₁, H₂, hne, rfl⟩
    have h1 : Module.finrank ℝ H₁.direction = 1 :=
      hline H₁ (hs.1 (Finset.mem_insert_self H₁ {H₂}))
    have h2 : Module.finrank ℝ H₂.direction = 1 :=
      hline H₂ (hs.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self H₂)))
    have hsub_inter := planar_lines_inter_subsingleton hne h1 h2
    refine hsub_inter.anti ?_
    intro p hp
    exact ⟨hp H₁ (Finset.mem_insert_self H₁ {H₂}),
      hp H₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self H₂))⟩
  have hfin_union : (⋃ s ∈ pairs, {p : EuclideanSpace ℝ (Fin 2) | ∀ H ∈ s, p ∈ H}).Finite :=
    pairs.finite_toSet.biUnion fun s hs ↦ (hsub s hs).finite
  have hfin : I.Finite := hfin_union.subset hcover
  have hncard_le_pairs : I.ncard ≤ pairs.card := by
    -- Inject `I` into `pairs` by picking one witnessing pair `s ∈ pairs` for each `p ∈ I`
    have hex : ∀ p : hfin.toFinset, ∃ s ∈ pairs, ∀ H ∈ s, (p : EuclideanSpace ℝ (Fin 2)) ∈ H := by
      intro p
      have hp : (p : EuclideanSpace ℝ (Fin 2)) ∈ I := hfin.mem_toFinset.mp p.2
      have hu := hcover hp
      rw [Set.mem_iUnion₂] at hu
      rcases hu with ⟨s, hs, hps⟩
      exact ⟨s, hs, hps⟩
    let f : hfin.toFinset → pairs := fun p ↦ ⟨(hex p).choose, (hex p).choose_spec.1⟩
    have hf_inj : Function.Injective f := by
      intro p q hpq
      have hs_eq : (hex p).choose = (hex q).choose := congrArg Subtype.val hpq
      have hp_mem : (p : EuclideanSpace ℝ (Fin 2)) ∈
          {x | ∀ H ∈ (hex p).choose, x ∈ H} := (hex p).choose_spec.2
      have hq_mem : (q : EuclideanSpace ℝ (Fin 2)) ∈
          {x | ∀ H ∈ (hex p).choose, x ∈ H} := by
        rw [hs_eq]
        exact (hex q).choose_spec.2
      exact Subtype.ext (hsub (hex p).choose (hex p).choose_spec.1 hp_mem hq_mem)
    have hcard_le := Fintype.card_le_of_injective f hf_inj
    rw [Fintype.card_coe, Fintype.card_coe] at hcard_le
    rwa [Set.ncard_eq_toFinset_card I hfin]
  have hpairs_card : pairs.card = L.card.choose 2 := Finset.card_powersetCard 2 L
  have hbound1 : I.ncard ≤ L.card.choose 2 := hpairs_card ▸ hncard_le_pairs
  have hbound2 : I.ncard ≤ (R.card * B.card).choose 2 :=
    hbound1.trans (Nat.choose_le_choose 2 (card_twoColorBisectors_le_mul R B))
  have hbound3 : 32 * I.ncard ≤ (R.card + B.card) ^ 4 := by
    have hmul : 4 * (R.card * B.card) ≤ (R.card + B.card) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((R.card : ℤ) - (B.card : ℤ))]
    have hch : 2 * (R.card * B.card).choose 2 ≤ (R.card * B.card) ^ 2 := by
      rw [Nat.choose_two_right, sq]
      have hsub_le : R.card * B.card - 1 ≤ R.card * B.card := Nat.sub_le _ _
      have hprod :
          (R.card * B.card) * (R.card * B.card - 1) ≤ (R.card * B.card) * (R.card * B.card) :=
        Nat.mul_le_mul_left _ hsub_le
      omega
    have hsq4 : (4 * (R.card * B.card)) ^ 2 ≤ ((R.card + B.card) ^ 2) ^ 2 :=
      Nat.pow_le_pow_left hmul 2
    nlinarith
  exact ⟨hfin, hbound1, hbound2, hbound3⟩

/-- Consistency check with Figures 2 and 3 (`paper.md:57, 83`): any disjoint planar configuration
with `|R| = 2, |B| = 4` has at most `28` bisector intersections (`26 ≤ 28`), and any disjoint
configuration with `|R| = 4, |B| = 4` has at most `120` bisector intersections (`107 ≤ 120`). -/
theorem fig2_fig3_intersection_upper_bounds
    {R₂ B₂ R₃ B₃ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hd₂ : Disjoint R₂ B₂) (hR₂ : R₂.card = 2) (hB₂ : B₂.card = 4)
    (hd₃ : Disjoint R₃ B₃) (hR₃ : R₃.card = 4) (hB₃ : B₃.card = 4) :
    (scenicIntersections (R₂ : Set (EuclideanSpace ℝ (Fin 2)))
      (B₂ : Set (EuclideanSpace ℝ (Fin 2)))).ncard ≤ 28 ∧
    (scenicIntersections (R₃ : Set (EuclideanSpace ℝ (Fin 2)))
      (B₃ : Set (EuclideanSpace ℝ (Fin 2)))).ncard ≤ 120 := by
  have h2 := (scenicIntersections_finite_and_ncard_le hd₂).2.2.1
  have h3 := (scenicIntersections_finite_and_ncard_le hd₃).2.2.1
  rw [hR₂, hB₂] at h2
  rw [hR₃, hB₃] at h3
  norm_num [Nat.choose] at h2 h3
  exact ⟨h2, h3⟩

/-- Number of consecutive pairs on a finite subset of a 1D line in `ℝ²` is at most `|S| - 1`. -/
private theorem card_consecutive_edges_on_line_le
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hdim : Module.finrank ℝ H.direction = 1)
    {I : Set (EuclideanSpace ℝ (Fin 2))} (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hSI : ∀ x ∈ S, x ∈ I) (hSH : ∀ x ∈ S, x ∈ H) :
    let E : Set (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
      {e | ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ (∀ w ∈ I, ¬ Sbtw ℝ u w v) ∧ e = s(u, v)}
    E.Finite ∧ E.ncard ≤ S.card - 1 := by
  classical
  let E : Set (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
    {e | ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ (∀ w ∈ I, ¬ Sbtw ℝ u w v) ∧ e = s(u, v)}
  have hE_sub : E ⊆ ((S ×ˢ S).image (fun p ↦ s(p.1, p.2)) : Set (Sym2 _)) := by
    rintro e ⟨u, hu, v, hv, _, _, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩)
  have hfin : E.Finite := (Finset.finite_toSet _).subset hE_sub
  refine ⟨hfin, ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  -- Pick a nonzero vector `v₀ ∈ H.direction` to define a strictly monotone 1D coordinate `coord`
  have hne_bot : H.direction ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hdir_eq : (ℝ ∙ v₀) = H.direction :=
    Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hv₀_mem)
      (by rw [finrank_span_singleton hv₀_ne, hdim])
  have hv₀_sq : 0 < ⟪v₀, v₀⟫ := real_inner_self_pos.mpr hv₀_ne
  let coord : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪x - p₀, v₀⟫
  -- Every x ∈ H is p₀ + (coord x / ⟪v₀, v₀⟫) • v₀
  have hcoord_repr : ∀ x ∈ H, x - p₀ = (coord x / ⟪v₀, v₀⟫) • v₀ := by
    intro x hx
    have hx_dir : x - p₀ ∈ (ℝ ∙ v₀) := by
      rw [hdir_eq, ← vsub_eq_sub]
      exact AffineSubspace.vsub_mem_direction hx (hSH p₀ hp₀)
    rcases Submodule.mem_span_singleton.mp hx_dir with ⟨t, ht⟩
    have hc : coord x = t * ⟪v₀, v₀⟫ := by
      dsimp only [coord]
      rw [← ht, inner_smul_left, RCLike.conj_to_real]
    rw [hc, mul_div_cancel_right₀ t hv₀_sq.ne', ht]
  have hcoord_inj : ∀ {x y}, x ∈ H → y ∈ H → coord x = coord y → x = y := by
    intro x y hx hy heq
    have hsub : x - p₀ = y - p₀ := by rw [hcoord_repr x hx, hcoord_repr y hy, heq]
    exact sub_left_inj.mp hsub
  have hsbtw_of_coord : ∀ {u w v}, u ∈ H → w ∈ H → v ∈ H →
      coord u < coord w → coord w < coord v → Sbtw ℝ u w v := by
    intro u w v hu hw hv huw hwv
    have huv_pos : 0 < coord v - coord u := by linarith
    let t : ℝ := (coord w - coord u) / (coord v - coord u)
    have ht0 : 0 < t := div_pos (by linarith) huv_pos
    have ht1 : t < 1 := (div_lt_one huv_pos).mpr (by linarith)
    refine ⟨⟨t, ⟨ht0.le, ht1.le⟩, ?_⟩, ?_, ?_⟩
    · rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
      have hre : w - p₀ = t • (v - u) + (u - p₀) := by
        have hvu : v - u = (v - p₀) - (u - p₀) := by abel
        rw [hvu, hcoord_repr w hw, hcoord_repr v hv, hcoord_repr u hu, ← sub_smul, smul_smul,
          ← add_smul]
        congr 1
        dsimp only [t]
        field_simp [hv₀_sq.ne', huv_pos.ne']
        ring
      have hadd := congrArg (· + p₀) hre
      simp only [sub_add_cancel] at hadd
      rw [hadd]
      abel
    · intro hwu
      have hcw := congrArg coord hwu
      linarith
    · intro hwv'
      have hcw := congrArg coord hwv'
      linarith
  -- Find maximum coordinate point in S
  obtain ⟨m, hmS, hm_max⟩ := S.exists_max_image coord ⟨p₀, hp₀⟩
  -- Each edge e ∈ E maps injectively to its smaller-coordinate endpoint in S.erase m
  have hrep : ∀ e : hfin.toFinset,
      ∃ u ∈ S.erase m, ∃ v ∈ S, coord u < coord v ∧
        (∀ w ∈ I, ¬ Sbtw ℝ u w v) ∧ (e : Sym2 (EuclideanSpace ℝ (Fin 2))) = s(u, v) := by
    intro e
    have he : (e : Sym2 _) ∈ E := hfin.mem_toFinset.mp e.2
    rcases he with ⟨u, hu, v, hv, huv, hconsec, heq⟩
    have hcne : coord u ≠ coord v := fun h ↦ huv (hcoord_inj (hSH u hu) (hSH v hv) h)
    rcases lt_or_gt_of_ne hcne with hlt | hgt
    · have hum : u ≠ m := fun h ↦ by
        subst h
        have hle := hm_max v hv
        linarith
      exact ⟨u, Finset.mem_erase.mpr ⟨hum, hu⟩, v, hv, hlt, hconsec, heq⟩
    · have hvm : v ≠ m := fun h ↦ by
        subst h
        have hle := hm_max u hu
        linarith
      refine ⟨v, Finset.mem_erase.mpr ⟨hvm, hv⟩, u, hu, hgt, ?_, ?_⟩
      · intro w hw hbtw
        exact hconsec w hw hbtw.symm
      · rw [heq, Sym2.eq_swap]
  let f : hfin.toFinset → S.erase m := fun e ↦ ⟨(hrep e).choose, (hrep e).choose_spec.1⟩
  have hf_inj : Function.Injective f := by
    intro e₁ e₂ hfeq
    have hu_eq : (hrep e₁).choose = (hrep e₂).choose := congrArg Subtype.val hfeq
    rcases (hrep e₁).choose_spec with ⟨hu₁_er, v₁, hv₁, hlt₁, hc₁, he₁⟩
    rcases (hrep e₂).choose_spec with ⟨_, v₂, hv₂, hlt₂, hc₂, he₂⟩
    have hu₁S : (hrep e₁).choose ∈ S := Finset.mem_of_mem_erase hu₁_er
    rw [← hu_eq] at hlt₂ hc₂ he₂
    have hv_eq : v₁ = v₂ := by
      by_contra hne_v
      have hcne : coord v₁ ≠ coord v₂ := fun h ↦ hne_v (hcoord_inj (hSH v₁ hv₁) (hSH v₂ hv₂) h)
      rcases lt_or_gt_of_ne hcne with h12 | h21
      · exact hc₂ v₁ (hSI v₁ hv₁)
          (hsbtw_of_coord (hSH _ hu₁S) (hSH v₁ hv₁) (hSH v₂ hv₂) hlt₁ h12)
      · exact hc₁ v₂ (hSI v₂ hv₂)
          (hsbtw_of_coord (hSH _ hu₁S) (hSH v₂ hv₂) (hSH v₁ hv₁) hlt₂ h21)
    apply Subtype.ext
    rw [he₁, he₂, hv_eq]
  have hcard_le := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_coe, Fintype.card_coe, Finset.card_erase_of_mem hmS] at hcard_le
  rwa [Set.ncard_eq_toFinset_card E hfin]

/-- Exact `O(n^4)` upper bound on edges `|E_P|` of the 2D scenic graph `G(I_P, E_P)`
(`paper.md:27, 234`): for disjoint finite `R, B ⊆ ℝ²` with `m = |twoColorBisectors R B|`,
the edge set of `scenicGraph R B` is finite and has at most `m * (m - 1)` edges
(hence `16 * |E_P| ≤ (|R| + |B|)^4`). -/
theorem scenicGraph_edgeSet_finite_and_ncard_le
    {R B : Finset (EuclideanSpace ℝ (Fin 2))} (hdisj : Disjoint R B) :
    let G := scenicGraph (R : Set (EuclideanSpace ℝ (Fin 2)))
      (B : Set (EuclideanSpace ℝ (Fin 2)))
    let m := (twoColorBisectors R B).card
    G.edgeSet.Finite ∧
      G.edgeSet.ncard ≤ m * (m - 1) ∧
      16 * G.edgeSet.ncard ≤ (R.card + B.card) ^ 4 := by
  classical
  let R' : Set (EuclideanSpace ℝ (Fin 2)) := (R : Set _)
  let B' : Set (EuclideanSpace ℝ (Fin 2)) := (B : Set _)
  let I := scenicIntersections R' B'
  let L := twoColorBisectors R B
  let G := scenicGraph R' B'
  have hI_fin : I.Finite := (scenicIntersections_finite_and_ncard_le hdisj).1
  have hline : ∀ H ∈ L, Module.finrank ℝ H.direction = 1 := by
    intro H hH
    rw [show L = (R ×ˢ B).image (fun p ↦ scenicBisector p.1 p.2) from rfl,
      Finset.mem_image] at hH
    rcases hH with ⟨⟨r, b⟩, hrb, rfl⟩
    rw [Finset.mem_product] at hrb
    have hne : r ≠ b := fun heq ↦ Finset.disjoint_left.mp hdisj hrb.1 (heq ▸ hrb.2)
    exact finrank_direction_scenicBisector_2D hne
  -- Embed G.edgeSet into Sym2 (EuclideanSpace ℝ (Fin 2)) via Sym2.map Subtype.val
  let emb : Sym2 I → Sym2 (EuclideanSpace ℝ (Fin 2)) := Sym2.map Subtype.val
  have hemb_inj : Function.Injective emb := Sym2.map.injective Subtype.val_injective
  let E_H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → Set (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
    fun H ↦
      let S := hI_fin.toFinset.filter (fun p ↦ p ∈ H)
      {e | ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ (∀ w ∈ I, ¬ Sbtw ℝ u w v) ∧ e = s(u, v)}
  have hcover : emb '' G.edgeSet ⊆ ⋃ H ∈ L, E_H H := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := he
      rw [scenicGraph_adj_iff] at hadj
      rcases hadj with ⟨hne, ⟨r, hr, b, hb, huH, hvH⟩, hconsec⟩
      have hHL : scenicBisector r b ∈ L :=
        Finset.mem_image.mpr ⟨(r, b), Finset.mem_product.mpr ⟨hr, hb⟩, rfl⟩
      refine Set.mem_biUnion hHL ?_
      refine ⟨u.1, Finset.mem_filter.mpr ⟨hI_fin.mem_toFinset.mpr u.2, huH⟩,
        v.1, Finset.mem_filter.mpr ⟨hI_fin.mem_toFinset.mpr v.2, hvH⟩,
        hne, hconsec, rfl⟩
  have hE_bound : ∀ H ∈ L, (E_H H).Finite ∧ (E_H H).ncard ≤ L.card - 1 := by
    intro H hH
    let S := hI_fin.toFinset.filter (fun p ↦ p ∈ H)
    have hcard_S : S.card ≤ L.card - 1 := by
      -- Every p ∈ S lies on some H' ∈ L.erase H, and H ∩ H' is subsingleton
      have hex : ∀ p : S, ∃ H' ∈ L.erase H, (p : EuclideanSpace ℝ (Fin 2)) ∈ H' := by
        intro p
        have hpS := p.2
        rw [Finset.mem_filter] at hpS
        have hpI : (p : EuclideanSpace ℝ (Fin 2)) ∈ I := hI_fin.mem_toFinset.mp hpS.1
        rw [mem_scenicIntersections_iff] at hpI
        rcases hpI with ⟨r₁, hr₁, b₁, hb₁, r₂, hr₂, b₂, hb₂, hne12, hp₁, hp₂⟩
        have h1L : scenicBisector r₁ b₁ ∈ L :=
          Finset.mem_image.mpr ⟨(r₁, b₁), Finset.mem_product.mpr ⟨hr₁, hb₁⟩, rfl⟩
        have h2L : scenicBisector r₂ b₂ ∈ L :=
          Finset.mem_image.mpr ⟨(r₂, b₂), Finset.mem_product.mpr ⟨hr₂, hb₂⟩, rfl⟩
        by_cases heq1 : scenicBisector r₁ b₁ = H
        · have hne2 : scenicBisector r₂ b₂ ≠ H := by
            intro h
            exact hne12 (heq1.trans h.symm)
          exact ⟨scenicBisector r₂ b₂, Finset.mem_erase.mpr ⟨hne2, h2L⟩, hp₂⟩
        · exact ⟨scenicBisector r₁ b₁, Finset.mem_erase.mpr ⟨heq1, h1L⟩, hp₁⟩
      let g : S → L.erase H := fun p ↦ ⟨(hex p).choose, (hex p).choose_spec.1⟩
      have hg_inj : Function.Injective g := by
        intro p q hpq
        have hH'_eq : (hex p).choose = (hex q).choose := congrArg Subtype.val hpq
        have hH'_er := (hex p).choose_spec.1
        have hH'_ne : (hex p).choose ≠ H := Finset.ne_of_mem_erase hH'_er
        have hH'_L : (hex p).choose ∈ L := Finset.mem_of_mem_erase hH'_er
        have hsub := planar_lines_inter_subsingleton hH'_ne.symm (hline H hH)
          (hline _ hH'_L)
        have hpH : (p : EuclideanSpace ℝ (Fin 2)) ∈ H := (Finset.mem_filter.mp p.2).2
        have hqH : (q : EuclideanSpace ℝ (Fin 2)) ∈ H := (Finset.mem_filter.mp q.2).2
        have hpH' : (p : EuclideanSpace ℝ (Fin 2)) ∈ (hex p).choose := (hex p).choose_spec.2
        have hqH' : (q : EuclideanSpace ℝ (Fin 2)) ∈ (hex p).choose := by
          rw [hH'_eq]
          exact (hex q).choose_spec.2
        exact Subtype.ext (hsub ⟨hpH, hpH'⟩ ⟨hqH, hqH'⟩)
      have hle := Fintype.card_le_of_injective g hg_inj
      rw [Fintype.card_coe, Fintype.card_coe, Finset.card_erase_of_mem hH] at hle
      exact hle
    have hline_bound := card_consecutive_edges_on_line_le (hline H hH) S
      (fun x hx ↦ hI_fin.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
      (fun x hx ↦ (Finset.mem_filter.mp hx).2)
    refine ⟨hline_bound.1,
      hline_bound.2.trans ((Nat.sub_le_sub_right hcard_S 1).trans (Nat.sub_le _ _))⟩
  have hfin_union : (⋃ H ∈ L, E_H H).Finite :=
    L.finite_toSet.biUnion fun H hH ↦ (hE_bound H hH).1
  have himg_fin : (emb '' G.edgeSet).Finite := hfin_union.subset hcover
  have hG_fin : G.edgeSet.Finite := Set.Finite.of_finite_image himg_fin hemb_inj.injOn
  have hncard_img : G.edgeSet.ncard = (emb '' G.edgeSet).ncard :=
    (Set.ncard_image_of_injective G.edgeSet hemb_inj).symm
  have hncard_le_sum : (emb '' G.edgeSet).ncard ≤ ∑ H ∈ L, (E_H H).ncard := by
    have h1 : (emb '' G.edgeSet).ncard ≤ (⋃ H ∈ L, E_H H).ncard :=
      Set.ncard_le_ncard hcover hfin_union
    refine h1.trans ?_
    have hfin_eq : (⋃ H ∈ L, E_H H) =
        ((L.biUnion fun H ↦ if h : H ∈ L then (hE_bound H h).1.toFinset else ∅) : Set _) := by
      ext e
      simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_biUnion]
      constructor
      · rintro ⟨H, hH, he⟩
        exact ⟨H, hH, by simp only [hH, ↓reduceDIte, Set.Finite.mem_toFinset]; exact he⟩
      · rintro ⟨H, hH, he⟩
        simp only [hH, ↓reduceDIte, Set.Finite.mem_toFinset] at he
        exact ⟨H, hH, he⟩
    rw [hfin_eq, Set.ncard_coe_finset]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun H hH ↦ ?_)
    simp only [hH, ↓reduceDIte]
    rw [← Set.ncard_eq_toFinset_card (E_H H) (hE_bound H hH).1]
  have hbound_m : G.edgeSet.ncard ≤ L.card * (L.card - 1) := by
    rw [hncard_img]
    calc
      (emb '' G.edgeSet).ncard ≤ ∑ H ∈ L, (E_H H).ncard := hncard_le_sum
      _ ≤ ∑ _H ∈ L, (L.card - 1) := Finset.sum_le_sum fun H hH ↦ (hE_bound H hH).2
      _ = L.card * (L.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hbound_n4 : 16 * G.edgeSet.ncard ≤ (R.card + B.card) ^ 4 := by
    have h4L : 4 * L.card ≤ (R.card + B.card) ^ 2 := four_mul_card_twoColorBisectors_le_sq R B
    have hL2 : L.card * (L.card - 1) ≤ L.card ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_left L.card (Nat.sub_le L.card 1)
    have hsq4 : (4 * L.card) ^ 2 ≤ ((R.card + B.card) ^ 2) ^ 2 := Nat.pow_le_pow_left h4L 2
    nlinarith
  exact ⟨hG_fin, hbound_m, hbound_n4⟩

end Papers.arxiv_2306_14569
