module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, "Improved Bounds for Covering
   Paths and Trees in the Plane", arXiv:2303.04350, https://arxiv.org/abs/2303.04350. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04350.TreePolygon

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shaved Offset Polygon Core (`arXiv:2303.04350`, Section 4)

This module sets up the asymmetric miter construction `miterVec2`, the leg-shaving specification
`ShavedLegSpec` and parameter hierarchy `ShavedParams`, and the shaved enclosing polygon
`shavedPoly` used to avoid any points of `F = P \ K` lying in the open interiors of leaf-ended
`Case A2-4cup` legs `B` while preserving the exact polygon size `2 * s + t` for
**Theorem 3 (`\label{polygon-thr}`, `main.tex:465-468`)**.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace Real

/-! ### Asymmetric Miter Vector (`miterVec2`) -/

section AsymmetricMiter

/-- Asymmetric miter offset vector at a non-straight corner (`cross2 d_in d_out ≠ 0`), placing
signed perpendicular height `ε_in` along the incoming right normal `rot90 d_in` and `ε_out` along
the outgoing right normal `-rot90 d_out`. -/
noncomputable def miterVec2 (d_in d_out : EuclideanSpace ℝ (Fin 2)) (ε_in ε_out : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / cross2 d_in d_out) • (ε_out • d_in + ε_in • d_out)

/-- Signed perpendicular height of `miterVec2 d_in d_out ε_in ε_out` along `rot90 d_in`. -/
theorem inner_miterVec2_in {d_in d_out : EuclideanSpace ℝ (Fin 2)}
    (hcr : cross2 d_in d_out ≠ 0) (ε_in ε_out : ℝ) :
    inner ℝ (miterVec2 d_in d_out ε_in ε_out) (rot90 d_in) = ε_in := by
  rw [miterVec2, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_self_rot90, mul_zero, zero_add]
  have h1 : inner ℝ d_out (rot90 d_in) = cross2 d_in d_out := by
    rw [real_inner_comm, inner_rot90_left]
  rw [h1]; field_simp [hcr]

/-- Signed perpendicular height of `miterVec2 d_in d_out ε_in ε_out` along `-rot90 d_out`. -/
theorem inner_miterVec2_out {d_in d_out : EuclideanSpace ℝ (Fin 2)}
    (hcr : cross2 d_in d_out ≠ 0) (ε_in ε_out : ℝ) :
    inner ℝ (miterVec2 d_in d_out ε_in ε_out) (-rot90 d_out) = ε_out := by
  rw [miterVec2, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_neg_right, inner_neg_right, inner_self_rot90, neg_zero, mul_zero, add_zero,
    inner_rot90_right, neg_neg]
  field_simp [hcr]

/-- `cross2 d_in (miterVec2 d_in d_out ε_in ε_out) = ε_in`. -/
theorem cross2_in_miterVec2 {d_in d_out : EuclideanSpace ℝ (Fin 2)}
    (hcr : cross2 d_in d_out ≠ 0) (ε_in ε_out : ℝ) :
    cross2 d_in (miterVec2 d_in d_out ε_in ε_out) = ε_in := by
  rw [← inner_rot90_left, real_inner_comm]; exact inner_miterVec2_in hcr ε_in ε_out

/-- `cross2 (miterVec2 d_in d_out ε_in ε_out) d_out = ε_out`. -/
theorem cross2_miterVec2_out {d_in d_out : EuclideanSpace ℝ (Fin 2)}
    (hcr : cross2 d_in d_out ≠ 0) (ε_in ε_out : ℝ) :
    cross2 (miterVec2 d_in d_out ε_in ε_out) d_out = ε_out := by
  have h1 : cross2 (miterVec2 d_in d_out ε_in ε_out) d_out =
      inner ℝ (miterVec2 d_in d_out ε_in ε_out) (-rot90 d_out) := by
    rw [inner_neg_right, inner_rot90_right, neg_neg]
  rw [h1]; exact inner_miterVec2_out hcr ε_in ε_out

/-- Norm upper bound on `miterVec2 d_in d_out ε_in ε_out` for unit vectors `d_in, d_out`. -/
theorem norm_miterVec2_le {d_in d_out : EuclideanSpace ℝ (Fin 2)}
    (hin : ‖d_in‖ = 1) (hout : ‖d_out‖ = 1) (ε_in ε_out : ℝ) :
    ‖miterVec2 d_in d_out ε_in ε_out‖ ≤ (|ε_in| + |ε_out|) / |cross2 d_in d_out| := by
  rw [miterVec2, norm_smul, Real.norm_eq_abs, one_div, abs_inv]
  have htri : ‖ε_out • d_in + ε_in • d_out‖ ≤ |ε_in| + |ε_out| := by
    calc ‖ε_out • d_in + ε_in • d_out‖
        ≤ ‖ε_out • d_in‖ + ‖ε_in • d_out‖ := norm_add_le _ _
      _ = |ε_out| * ‖d_in‖ + |ε_in| * ‖d_out‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = |ε_in| + |ε_out| := by rw [hin, hout]; ring
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (abs_nonneg _))

/-- Projection of `miterVec2 d_in d_out ε_in ε_out` along `d_out` (for unit `d_out`). -/
theorem inner_miterVec2_out_dir {d_in d_out : EuclideanSpace ℝ (Fin 2)}
    (hout : ‖d_out‖ = 1) (ε_in ε_out : ℝ) :
    inner ℝ (miterVec2 d_in d_out ε_in ε_out) d_out =
      (ε_in + ε_out * inner ℝ d_in d_out) / cross2 d_in d_out := by
  rw [miterVec2, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hout, one_pow, mul_one]
  ring

/-- Projection of `miterVec2 d_in d_out ε_in ε_out` along `d_in` (for unit `d_in`). -/
theorem inner_miterVec2_in_dir {d_in d_out : EuclideanSpace ℝ (Fin 2)}
    (hin : ‖d_in‖ = 1) (ε_in ε_out : ℝ) :
    inner ℝ (miterVec2 d_in d_out ε_in ε_out) d_in =
      (ε_out + ε_in * inner ℝ d_in d_out) / cross2 d_in d_out := by
  rw [miterVec2, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hin, one_pow, mul_one, real_inner_comm d_out d_in]
  ring

/-- Symmetric specialization: `miterVec2 d_in d_out ε ε = miterVec d_in d_out ε` whenever
`‖d_in‖ = 1`, `‖d_out‖ = 1`, and `cross2 d_in d_out ≠ 0`. -/
theorem miterVec2_eq_miterVec {d_in d_out : EuclideanSpace ℝ (Fin 2)}
    (hin : ‖d_in‖ = 1) (hout : ‖d_out‖ = 1) (hcr : cross2 d_in d_out ≠ 0) (ε : ℝ) :
    miterVec2 d_in d_out ε ε = miterVec d_in d_out ε := by
  have hne : d_in ≠ d_out := fun h ↦ hcr (h ▸ cross2_self d_in)
  set w := miterVec2 d_in d_out ε ε - miterVec d_in d_out ε
  have hw1 : inner ℝ w (rot90 d_in) = 0 := by
    rw [inner_sub_left, inner_miterVec2_in hcr ε ε, inner_miterVec_in hin hout hne ε, sub_self]
  have hw2 : inner ℝ w (-rot90 d_out) = 0 := by
    rw [inner_sub_left, inner_miterVec2_out hcr ε ε, inner_miterVec_out hin hout hne ε, sub_self]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
    PiLp.neg_apply, rot90_zero, rot90_one] at hw1 hw2
  rw [cross2_eq] at hcr
  have h0 : w 0 = 0 := by
    have hmul : (d_in 0 * d_out 1 - d_in 1 * d_out 0) * w 0 = 0 := by
      linear_combination d_out 0 * hw1 + d_in 0 * hw2
    exact (mul_eq_zero.mp hmul).resolve_left hcr
  have h1 : w 1 = 0 := by
    have hmul : (d_in 0 * d_out 1 - d_in 1 * d_out 0) * w 1 = 0 := by
      linear_combination d_out 1 * hw1 + d_in 1 * hw2
    exact (mul_eq_zero.mp hmul).resolve_left hcr
  have hw0 : w = 0 := pt_ext h0 h1
  exact sub_eq_zero.mp hw0

end AsymmetricMiter

/-! ### Shaved Leg Specification, Chain Classification, and `shavedPoly` -/

section ShavedPolyDef

/-- Bundled invariants on a finite noncrossing tree `T` and pairwise-disjoint set `B` of
leaf-ended legs `(r_v, l_v)` capturing all intersections of `T` with `F`. -/
structure ShavedLegSpec {V : Type*} [Fintype V] [DecidableEq V]
    (T : GeometricTree V) (B : Finset (V × V)) (K F : Finset (EuclideanSpace ℝ (Fin 2))) where
  /-- Each `(r_v, l_v) ∈ B` is a straight segment in `T` from a non-leaf `r_v` to a leaf `l_v`. -/
  hB_struct : ∀ p ∈ B, p.1 ≠ p.2 ∧
    (∃ w, T.graph.Adj p.2 w ∧ ∀ u, T.graph.Adj p.2 u → u = w) ∧
    (∃ w₁ w₂, T.graph.Adj p.1 w₁ ∧ T.graph.Adj p.1 w₂ ∧ w₁ ≠ w₂) ∧
    segment ℝ (T.pos p.1) (T.pos p.2) ⊆ T.pointSet
  /-- Distinct legs in `B` have pairwise disjoint closed segments. -/
  hB_disj : ∀ p₁ ∈ B, ∀ p₂ ∈ B, p₁ ≠ p₂ →
    Disjoint (segment ℝ (T.pos p₁.1) (T.pos p₁.2)) (segment ℝ (T.pos p₂.1) (T.pos p₂.2))
  /-- Every leg leaf `l_v` sits at a point of `K`. -/
  hB_leafK : ∀ p ∈ B, T.pos p.2 ∈ K
  /-- No point of `K` lies on a leg segment except its leaf endpoint `l_v`. -/
  hB_noK : ∀ p ∈ B, ∀ z ∈ K, z ∈ segment ℝ (T.pos p.1) (T.pos p.2) → z = T.pos p.2
  /-- No non-leg edge incident to `r_v` is collinear with `r_v—l_v`. -/
  hB_noncol : ∀ p ∈ B, ∀ w : V, T.graph.Adj p.1 w →
    T.pos w ∉ segment ℝ (T.pos p.1) (T.pos p.2) →
    orient2 (T.pos p.1) (T.pos p.2) (T.pos w) ≠ 0
  /-- No vertex of `T` equals any point of `F`. -/
  hF_no_vert : ∀ q ∈ F, ∀ u : V, T.pos u ≠ q
  /-- Every point of `F ∩ T.pointSet` lies in the open interior of some leg in `B`. -/
  hF_only_B : ∀ q ∈ F, q ∈ T.pointSet → ∃ p ∈ B, q ∈ openSegment ℝ (T.pos p.1) (T.pos p.2)
  /-- `K` and `F` are disjoint. -/
  hKF_disj : Disjoint K F

/-- Chain `i` of `CT` is a forward shaved chain along leg `p = (r_v, l_v)` if its underlying
segment lies on `segment ℝ (T.pos p.1) (T.pos p.2)` and runs in direction `unitDir p.1 p.2`. -/
@[expose] def IsShavedChainFor {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (p : V × V) (i : Fin m) : Prop :=
  CT.chainSeg i ⊆ segment ℝ (T.pos p.1) (T.pos p.2) ∧
    CT.chainDir i = unitDir (T.pos p.1) (T.pos p.2)

/-- Chain `i` of `CT` is shaved for some leg `p ∈ B`. -/
@[expose] def IsShavedChain {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (B : Finset (V × V)) (i : Fin m) : Prop :=
  ∃ p ∈ B, IsShavedChainFor CT p i

/-- Uniqueness of the leg `p ∈ B` containing a shaved chain `i`. -/
theorem isShavedChainFor_unique {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} {CT : CornerTour T m} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} (spec : ShavedLegSpec T B K F)
    {p₁ p₂ : V × V} (hp₁ : p₁ ∈ B) (hp₂ : p₂ ∈ B) {i : Fin m}
    (h1 : IsShavedChainFor CT p₁ i) (h2 : IsShavedChainFor CT p₂ i) : p₁ = p₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (spec.hB_disj p₁ hp₁ p₂ hp₂ hne)
    (h1.1 (left_mem_segment ℝ _ _)) (h2.1 (left_mem_segment ℝ _ _))

/-- Two consecutive chains `(finRotate m).symm i` and `i` cannot both be shaved. -/
theorem not_both_consecutive_shaved {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m)
    {B : Finset (V × V)} {K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (spec : ShavedLegSpec T B K F) (i : Fin m) :
    ¬ (IsShavedChain CT B ((finRotate m).symm i) ∧ IsShavedChain CT B i) := by
  rintro ⟨⟨p₁, hp₁, h1⟩, ⟨p₂, hp₂, h2⟩⟩
  have hv1 : T.pos (CT.vert i) ∈ segment ℝ (T.pos p₁.1) (T.pos p₁.2) := by
    have hmem : T.pos (CT.vert (finRotate m ((finRotate m).symm i))) ∈
        CT.chainSeg ((finRotate m).symm i) := right_mem_segment ℝ _ _
    rw [Equiv.apply_symm_apply] at hmem
    exact h1.1 hmem
  have hv2 : T.pos (CT.vert i) ∈ segment ℝ (T.pos p₂.1) (T.pos p₂.2) :=
    h2.1 (left_mem_segment ℝ _ _)
  have hp_eq : p₁ = p₂ := by
    by_contra hne
    exact Set.disjoint_left.mp (spec.hB_disj p₁ hp₁ p₂ hp₂ hne) hv1 hv2
  subst hp_eq
  have hdir_in : unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1) = -CT.chainDir i := by
    have hprev := CT.chainDart_unitDir ((finRotate m).symm i) (CT.chainLen_pos _) le_rfl
    rw [CornerTour.chainDart_eq, CT.chain_end, Equiv.apply_symm_apply] at hprev
    have h12 : CT.chainDir ((finRotate m).symm i) = CT.chainDir i := h1.2.trans h2.2.symm
    rw [h12] at hprev
    rw [show CT.vert i = (CT.dart i).1.2 from rfl, unitDir_symm, hprev]
  have hstr : IsStraightCorner T (CT.dart i) := by
    rw [isStraightCorner_iff]
    change CT.chainDir i = -unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1)
    rw [hdir_in, neg_neg]
  exact (isCornerDart_iff T _).mp (CT.dart_isCorner i) hstr

/-- Around any leaf `v` (with unique neighbor `w`) of a finite noncrossing tree `T`, a small
metric ball intersects `T.pointSet` exclusively inside `segment ℝ (T.pos v) (T.pos w)`. -/
private lemma exists_ball_mem_leaf_edge {V : Type*} [Finite V]
    {T : GeometricTree V} (hnc : T.IsNoncrossing) {v w : V}
    (hvw : T.graph.Adj v w) (huniq : ∀ u, T.graph.Adj v u → u = w) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ T.pointSet, dist z (T.pos v) < r →
      z ∈ segment ℝ (T.pos v) (T.pos w) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ e ∈ (T.graph.edgeSet \ {s(v, w)}), T.sym2Segment e
  have hU_closed : IsClosed U := by
    refine (Set.toFinite _).isClosed_biUnion fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ x y => rw [GeometricTree.sym2Segment_mk]; exact (isCompact_segment_fin2 _ _).isClosed
  have hv_not_U : T.pos v ∉ U := by
    simp only [U, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, exists_prop]
    rintro ⟨e, ⟨he, hne⟩, hze⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : T.graph.Adj x y := (SimpleGraph.mem_edgeSet ..).mp he
      rw [GeometricTree.sym2Segment_mk] at hze
      have hnc_e := (segmentsNoncrossing_iff ..).mp (hnc_raw.2.2 x y v w hxy hvw hne)
      rcases (hnc_e ⟨hze, left_mem_segment ℝ _ _⟩).1 with h1 | h1
      · have hvx : v = x := hnc_raw.2.1 h1; subst hvx
        exact hne (by rw [huniq y hxy])
      · have hvy : v = y := hnc_raw.2.1 h1; subst hvy
        exact hne (by rw [huniq x hxy.symm, Sym2.eq_swap])
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU_closed.isOpen_compl (T.pos v) hv_not_U
  refine ⟨r, hr_pos, fun z hz hdist ↦ ?_⟩
  have hnotU : z ∉ U := hball hdist
  rcases (T.mem_pointSet_iff z).mp hz with ⟨u, rfl⟩ | ⟨x, y, hxy, hseg⟩
  · by_cases huv : u = v
    · rw [huv]; exact left_mem_segment ℝ _ _
    · by_cases huw : u = w
      · rw [huw]; exact right_mem_segment ℝ _ _
      · exfalso
        cases p : (hnc_raw.1.connected u v).some with
        | nil => exact huv rfl
        | @cons _ u' _ hu1 _ =>
          have hne_e : s(u, u') ≠ s(v, w) := by
            intro hEq
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact huv rfl
            · exact huw rfl
          exact hnotU (Set.mem_biUnion ⟨(SimpleGraph.mem_edgeSet ..).mpr hu1, hne_e⟩
            (by rw [GeometricTree.sym2Segment_mk]; exact left_mem_segment ℝ _ _))
  · by_cases he : s(x, y) = s(v, w)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hseg
      · rwa [segment_symm]
    · exact (hnotU (Set.mem_biUnion ⟨(SimpleGraph.mem_edgeSet ..).mpr hxy, he⟩
        (by rw [GeometricTree.sym2Segment_mk]; exact hseg))).elim

/-- Every vertex strictly inside `openSegment ℝ a b` (with `a ≠ b`) of a segment contained in
`T.pointSet` is not a leaf of `T`. -/
theorem not_isLeafVertex_of_mem_openSegment {V : Type*} [Finite V]
    {T : GeometricTree V} (hnc : T.IsNoncrossing) {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    (hsub : segment ℝ a b ⊆ T.pointSet) {v : V} (hv : T.pos v ∈ openSegment ℝ a b) :
    ¬ IsLeafVertex T v := by
  classical
  intro hleaf
  obtain ⟨w, hvw, huniq⟩ := (isLeafVertex_iff T v).mp hleaf
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  obtain ⟨r, hr_pos, hball⟩ := exists_ball_mem_leaf_edge hnc hvw huniq
  rcases hv with ⟨sa, sb, hsa, hsb, hsab, hv_eq⟩
  have hba_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  let δ : ℝ := min (min (sa / 2) (sb / 2)) (r / (2 * ‖b - a‖))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (by linarith) (by linarith)) (div_pos hr_pos (by positivity))
  let z₁ : EuclideanSpace ℝ (Fin 2) := (sa - δ) • a + (sb + δ) • b
  let z₂ : EuclideanSpace ℝ (Fin 2) := (sa + δ) • a + (sb - δ) • b
  have hδ_sa : δ ≤ sa / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_sb : δ ≤ sb / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hz1_seg : z₁ ∈ segment ℝ a b := ⟨sa - δ, sb + δ, by linarith, by linarith, by linarith, rfl⟩
  have hz2_seg : z₂ ∈ segment ℝ a b := ⟨sa + δ, sb - δ, by linarith, by linarith, by linarith, rfl⟩
  have hdist_le : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z - T.pos v‖ = δ * ‖b - a‖ →
    dist z (T.pos v) < r := by
    intro z hz
    rw [dist_eq_norm, hz]
    have hδ_r : δ ≤ r / (2 * ‖b - a‖) := min_le_right _ _
    have hmul : δ * ‖b - a‖ ≤ r / 2 := by
      have h1 := mul_le_mul_of_nonneg_right hδ_r hba_pos.le
      have h2 : r / (2 * ‖b - a‖) * ‖b - a‖ = r / 2 := by field_simp [hba_pos.ne']
      linarith
    linarith
  have hz1_vw := hball z₁ (hsub hz1_seg) (hdist_le z₁ (by
    have hsub : z₁ - T.pos v = δ • (b - a) := by rw [← hv_eq]; dsimp only [z₁]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg hδ_pos.le]))
  have hz2_vw := hball z₂ (hsub hz2_seg) (hdist_le z₂ (by
    have hsub : z₂ - T.pos v = (-δ) • (b - a) := by rw [← hv_eq]; dsimp only [z₂]; module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]))
  rcases hz1_vw with ⟨s₁, t₁, hs₁, ht₁, hst₁, h1⟩
  rcases hz2_vw with ⟨s₂, t₂, hs₂, ht₂, hst₂, h2⟩
  have hsum : z₁ + z₂ = (2 : ℝ) • T.pos v := by rw [← hv_eq]; dsimp only [z₁, z₂]; module
  have hlin : (t₁ + t₂) • (T.pos w - T.pos v) = 0 := by
    have hEq : (s₁ • T.pos v + t₁ • T.pos w) + (s₂ • T.pos v + t₂ • T.pos w) =
      (2 : ℝ) • T.pos v := by
      rw [h1, h2, hsum]
    have hs_eq : s₁ + s₂ = 2 - (t₁ + t₂) := by linarith
    have hcalc : (t₁ + t₂) • (T.pos w - T.pos v) =
        ((s₁ • T.pos v + t₁ • T.pos w) + (s₂ • T.pos v + t₂ • T.pos w)) - (2 : ℝ) • T.pos v := by
      have : s₁ = 1 - t₁ := by linarith
      have : s₂ = 1 - t₂ := by linarith
      subst_vars; module
    rw [hcalc, hEq, sub_self]
  have hvw_ne : T.pos w - T.pos v ≠ 0 := sub_ne_zero.mpr (fun h ↦ hvw.ne' (hnc_raw.2.1 h))
  have ht_sum0 : t₁ + t₂ = 0 := (smul_eq_zero.mp hlin).resolve_right hvw_ne
  have ht1_0 : t₁ = 0 := by linarith
  have hs1_1 : s₁ = 1 := by linarith
  subst ht1_0; subst hs1_1
  simp only [one_smul, zero_smul, add_zero] at h1
  have hsub0 : δ • (b - a) = 0 := by
    have : z₁ - T.pos v = δ • (b - a) := by rw [← hv_eq]; dsimp only [z₁]; module
    rw [← this, h1, sub_self]
  exact hδ_pos.ne' ((smul_eq_zero.mp hsub0).resolve_right (sub_ne_zero.mpr hab.symm))

/-- The starting vertex of any shaved chain is NEVER a leaf of `T`. -/
theorem not_isLeafVertex_of_isShavedChain {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (hnc : T.IsNoncrossing)
    {B : Finset (V × V)} {K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (spec : ShavedLegSpec T B K F) {i : Fin m} (hsh : IsShavedChain CT B i) :
    ¬ IsLeafVertex T (CT.vert i) := by
  rcases hsh with ⟨p, hp, hsub_seg, hdir_eq⟩
  obtain ⟨hp_ne, _, ⟨w₁, w₂, hw₁, hw₂, hw12⟩, hseg_sub⟩ := spec.hB_struct p hp
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hv_in : T.pos (CT.vert i) ∈ segment ℝ (T.pos p.1) (T.pos p.2) :=
    hsub_seg (left_mem_segment ℝ _ _)
  by_cases hv1 : CT.vert i = p.1
  · intro hleaf
    obtain ⟨w, _, huniq⟩ := (isLeafVertex_iff T (CT.vert i)).mp hleaf
    rw [hv1] at huniq
    exact hw12 ((huniq w₁ hw₁).trans (huniq w₂ hw₂).symm)
  · by_cases hv2 : CT.vert i = p.2
    · exfalso
      have hend_in : T.pos (CT.vert (finRotate m i)) ∈ segment ℝ (T.pos p.1) (T.pos p.2) :=
        hsub_seg (right_mem_segment ℝ _ _)
      set u := unitDir (T.pos p.1) (T.pos p.2)
      set L_p := ‖T.pos p.2 - T.pos p.1‖
      have hu_n : ‖u‖ = 1 := norm_unitDir (fun h ↦ hp_ne (hnc_raw.2.1 h))
      have hdisp_end : T.pos (CT.vert (finRotate m i)) - T.pos p.2 =
          ‖T.pos (CT.vert (finRotate m i)) - T.pos p.2‖ • u := by
        have h1 := sub_eq_norm_smul_unitDir (T.pos (CT.vert i)) (T.pos (CT.vert (finRotate m i)))
        rw [(CT.chain_endpoints_dir hnc i).2, hdir_eq, hv2] at h1; exact h1
      have hdisp_leg : T.pos p.2 - T.pos p.1 = L_p • u :=
        sub_eq_norm_smul_unitDir (T.pos p.1) (T.pos p.2)
      have hproj_gt : L_p < inner ℝ (T.pos (CT.vert (finRotate m i)) - T.pos p.1) u := by
        have hsplit : T.pos (CT.vert (finRotate m i)) - T.pos p.1 =
            (T.pos p.2 - T.pos p.1) + (T.pos (CT.vert (finRotate m i)) - T.pos p.2) := by abel
        rw [hsplit, hdisp_leg, hdisp_end, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n, one_pow, mul_one, mul_one]
        have hpos : 0 < ‖T.pos (CT.vert (finRotate m i)) - T.pos p.2‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (hv2 ▸ (CT.chain_endpoints_dir hnc i).1.symm))
        linarith
      rcases hend_in with ⟨s₁, t₁, hs₁, ht₁, hst₁, hEq⟩
      have hproj_le : inner ℝ (T.pos (CT.vert (finRotate m i)) - T.pos p.1) u ≤ L_p := by
        have hsub : T.pos (CT.vert (finRotate m i)) - T.pos p.1 = t₁ • (T.pos p.2 - T.pos p.1) := by
          rw [← hEq, show s₁ = 1 - t₁ by linarith]; module
        rw [hsub, hdisp_leg, smul_smul, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n,
          one_pow, mul_one]
        have ht1_le : t₁ ≤ 1 := by linarith
        nlinarith [norm_nonneg (T.pos p.2 - T.pos p.1)]
      linarith
    · have hv_open : T.pos (CT.vert i) ∈ openSegment ℝ (T.pos p.1) (T.pos p.2) := by
        rw [openSegment_eq_segment_sdiff (fun h ↦ hp_ne (hnc_raw.2.1 h))]
        exact ⟨hv_in, fun h ↦ h.elim (fun h ↦ hv1 (hnc_raw.2.1 h)) (fun h ↦ hv2 (hnc_raw.2.1 h))⟩
      exact not_isLeafVertex_of_mem_openSegment hnc (fun h ↦ hp_ne (hnc_raw.2.1 h)) hseg_sub hv_open

/-- Helper: every dart `(u, v)` whose segment lies on `segment ℝ (T.pos p.1) (T.pos p.2)` has
direction either `+u_p` or `-u_p`. -/
theorem unitDir_of_mem_leg_segment {V : Type*}
    {T : GeometricTree V} (hnc : T.IsNoncrossing) {p : V × V} (hp_ne : p.1 ≠ p.2)
    {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    (ha : a ∈ segment ℝ (T.pos p.1) (T.pos p.2)) (hb : b ∈ segment ℝ (T.pos p.1) (T.pos p.2)) :
    unitDir a b = unitDir (T.pos p.1) (T.pos p.2) ∨
      unitDir a b = -unitDir (T.pos p.1) (T.pos p.2) := by
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hp_pos_ne : T.pos p.1 ≠ T.pos p.2 := fun h ↦ hp_ne (hnc_raw.2.1 h)
  rcases ha with ⟨sa, ta, _, _, hsata, rfl⟩
  rcases hb with ⟨sb, tb, _, _, hsbtb, rfl⟩
  have hdiff : (sb • T.pos p.1 + tb • T.pos p.2) - (sa • T.pos p.1 + ta • T.pos p.2) =
      (tb - ta) • (T.pos p.2 - T.pos p.1) := by
    have : sa = 1 - ta := by linarith
    have : sb = 1 - tb := by linarith
    subst_vars; module
  have hdt_ne : tb - ta ≠ 0 := fun h0 ↦
    hab (sub_eq_zero.mp (by rw [hdiff, h0, zero_smul])).symm
  rcases lt_or_gt_of_ne hdt_ne with hlt | hgt
  · right
    rw [unitDir_eq, unitDir_eq, hdiff, norm_smul, Real.norm_eq_abs, abs_of_neg hlt, smul_smul,
      ← neg_smul]
    congr 1
    have hn : 0 < ‖T.pos p.2 - T.pos p.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp_pos_ne.symm)
    field_simp [hlt.ne, hn.ne']
  · left
    rw [unitDir_eq, unitDir_eq, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hgt, smul_smul]
    congr 1
    have hn : 0 < ‖T.pos p.2 - T.pos p.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp_pos_ne.symm)
    field_simp [hgt.ne', hn.ne']

/-- Every leg leaf `p.2` (`p ∈ B`) has a unique corner `i_l` in `CT`, whose incoming chain
`(finRotate m).symm i_l` is shaved for `p`, while its outgoing chain `i_l` is NOT shaved and
neither chain is leaf-to-leaf. -/
theorem leg_leaf_corner_props {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (hnc : T.IsNoncrossing)
    {B : Finset (V × V)} {K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (spec : ShavedLegSpec T B K F) {p : V × V} (hp : p ∈ B) :
    ∃! i_l : Fin m, CT.vert i_l = p.2 := by
  obtain ⟨_, ⟨w, hpw, huniq⟩, _, _⟩ := spec.hB_struct p hp
  have hleaf : IsLeafVertex T p.2 := (isLeafVertex_iff T p.2).mpr ⟨w, hpw, huniq⟩
  let d₀ : TreeDart T := ⟨(w, p.2), hpw.symm⟩
  obtain ⟨i₀, hi₀⟩ := CT.dart_surj_corner d₀ (isCornerDart_of_leaf hnc hleaf)
  refine ⟨i₀, congrArg (fun d : TreeDart T ↦ d.1.2) hi₀, fun j hj ↦ ?_⟩
  have hsrc : (CT.dart j).1.1 = w := huniq _ (hj ▸ (CT.dart j).2.symm)
  exact CT.dart_injective (Subtype.ext (Prod.ext hsrc hj) |>.trans hi₀.symm)

/-- Any straight chain of `CT` containing a dart with both endpoints in `segment ℝ (T.pos p.1)
(T.pos p.2)` (`p ∈ B`) has its entire segment contained in `segment ℝ (T.pos p.1) (T.pos p.2)`. -/
theorem chainSeg_subset_leg_of_dart {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (hnc : T.IsNoncrossing)
    {B : Finset (V × V)} {K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (spec : ShavedLegSpec T B K F) {p : V × V} (hp : p ∈ B) (j : Fin m) (r₀ : ℕ)
    (hr₀1 : 1 ≤ r₀) (hr₀2 : r₀ ≤ CT.chainLen j)
    (ha₀ : T.pos (CT.chainDart j r₀).1.1 ∈ segment ℝ (T.pos p.1) (T.pos p.2))
    (hb₀ : T.pos (CT.chainDart j r₀).1.2 ∈ segment ℝ (T.pos p.1) (T.pos p.2)) :
    CT.chainSeg j ⊆ segment ℝ (T.pos p.1) (T.pos p.2) := by
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  obtain ⟨hp_ne, ⟨w, hpw, huniq⟩, _, _⟩ := spec.hB_struct p hp
  have hleaf_p2 : IsLeafVertex T p.2 := (isLeafVertex_iff T p.2).mpr ⟨w, hpw, huniq⟩
  have hp_pos_ne : T.pos p.1 ≠ T.pos p.2 := fun h ↦ hp_ne (hnc_raw.2.1 h)
  have hstep_seg : ∀ (u0 v0 w0 : V), T.graph.Adj v0 u0 → T.graph.Adj v0 w0 →
      unitDir (T.pos v0) (T.pos w0) = -unitDir (T.pos v0) (T.pos u0) → v0 ≠ p.2 →
      T.pos u0 ∈ segment ℝ (T.pos p.1) (T.pos p.2) →
      T.pos v0 ∈ segment ℝ (T.pos p.1) (T.pos p.2) →
      T.pos w0 ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
    intro u0 v0 w0 hvu0 hvw0 hcol_v hv0_ne2 ha hb
    have hv0_ne1 : v0 ≠ p.1 := by
      intro hEq
      have hcol_or : orient2 (T.pos p.1) (T.pos p.2) (T.pos w0) = 0 := by
        have hu_ne_v : T.pos u0 ≠ T.pos v0 := fun h ↦ hvu0.ne' (hnc_raw.2.1 h)
        have hu_dir := unitDir_of_mem_leg_segment hnc hp_ne hu_ne_v.symm hb ha
        have hdisp_w : T.pos w0 - T.pos p.1 =
            ‖T.pos w0 - T.pos p.1‖ • unitDir (T.pos p.1) (T.pos w0) :=
          sub_eq_norm_smul_unitDir _ _
        have hdisp_leg : T.pos p.2 - T.pos p.1 =
            ‖T.pos p.2 - T.pos p.1‖ • unitDir (T.pos p.1) (T.pos p.2) :=
          sub_eq_norm_smul_unitDir _ _
        rw [hEq] at hcol_v hu_dir
        rcases hu_dir with h1 | h1
        · rw [h1] at hcol_v
          have hcross : cross2 (T.pos p.2 - T.pos p.1) (T.pos w0 - T.pos p.1) = 0 := by
            rw [hdisp_leg, hdisp_w, hcol_v]; simp [cross2_eq]; ring
          simpa only [orient2_eq, cross2_eq, PiLp.sub_apply] using hcross
        · rw [h1, neg_neg] at hcol_v
          have hcross : cross2 (T.pos p.2 - T.pos p.1) (T.pos w0 - T.pos p.1) = 0 := by
            rw [hdisp_leg, hdisp_w, hcol_v]; simp [cross2_eq]; ring
          simpa only [orient2_eq, cross2_eq, PiLp.sub_apply] using hcross
      have hw0_in : T.pos w0 ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
        by_contra hnot
        exact spec.hB_noncol p hp w0 (hEq ▸ hvw0) hnot hcol_or
      rw [hEq] at hcol_v
      rcases ha with ⟨sa, ta, _, hta, hsata, hu0_eq⟩
      rcases hw0_in with ⟨sw, tw, _, htw, hswtw, hw0_eq⟩
      have hta_pos : 0 < ta := by
        rcases eq_or_lt_of_le hta with rfl | hpos
        · exfalso; have : sa = 1 := by linarith
          subst this; simp only [one_smul, zero_smul, add_zero] at hu0_eq
          exact hvu0.ne' (hnc_raw.2.1 (hu0_eq.symm.trans (congrArg T.pos hEq.symm)))
        · exact hpos
      have htw_pos : 0 < tw := by
        rcases eq_or_lt_of_le htw with rfl | hpos
        · exfalso; have : sw = 1 := by linarith
          subst this; simp only [one_smul, zero_smul, add_zero] at hw0_eq
          exact hvw0.ne' (hnc_raw.2.1 (hw0_eq.symm.trans (congrArg T.pos hEq.symm)))
        · exact hpos
      have hdir_u : unitDir (T.pos p.1) (T.pos u0) = unitDir (T.pos p.1) (T.pos p.2) := by
        rw [unitDir_eq, unitDir_eq, ← hu0_eq]
        have hsub : (sa • T.pos p.1 + ta • T.pos p.2) - T.pos p.1 =
            ta • (T.pos p.2 - T.pos p.1) := by rw [show sa = 1 - ta by linarith]; module
        rw [hsub, norm_smul, Real.norm_of_nonneg hta_pos.le, smul_smul]
        congr 1; field_simp [hta_pos.ne', (norm_pos_iff.mpr (sub_ne_zero.mpr hp_pos_ne.symm)).ne']
      have hdir_w : unitDir (T.pos p.1) (T.pos w0) = unitDir (T.pos p.1) (T.pos p.2) := by
        rw [unitDir_eq, unitDir_eq, ← hw0_eq]
        have hsub : (sw • T.pos p.1 + tw • T.pos p.2) - T.pos p.1 =
            tw • (T.pos p.2 - T.pos p.1) := by rw [show sw = 1 - tw by linarith]; module
        rw [hsub, norm_smul, Real.norm_of_nonneg htw_pos.le, smul_smul]
        congr 1; field_simp [htw_pos.ne', (norm_pos_iff.mpr (sub_ne_zero.mpr hp_pos_ne.symm)).ne']
      rw [hdir_w, hdir_u] at hcol_v
      have h0 : unitDir (T.pos p.1) (T.pos p.2) = 0 := by
        have : (2 : ℝ) • unitDir (T.pos p.1) (T.pos p.2) = 0 := by
          calc (2 : ℝ) • unitDir (T.pos p.1) (T.pos p.2)
              = unitDir (T.pos p.1) (T.pos p.2) + unitDir (T.pos p.1) (T.pos p.2) := by module
            _ = (-unitDir (T.pos p.1) (T.pos p.2)) + unitDir (T.pos p.1) (T.pos p.2) := by
                conv_lhs => arg 1; rw [hcol_v]
            _ = 0 := neg_add_cancel _
        exact (smul_eq_zero.mp this).resolve_left (by norm_num)
      have hn := norm_unitDir hp_pos_ne
      rw [h0, norm_zero] at hn; norm_num at hn
    have hv0_open : T.pos v0 ∈ openSegment ℝ (T.pos p.1) (T.pos p.2) := by
      rw [openSegment_eq_segment_sdiff hp_pos_ne]
      exact ⟨hb, fun h ↦ h.elim (fun h ↦ hv0_ne1 (hnc_raw.2.1 h)) (fun h ↦ hv0_ne2 (hnc_raw.2.1 h))⟩
    rcases hv0_open with ⟨sv, tv, hsv, htv, hsvtv, hv0_eq⟩
    set u_leg := unitDir (T.pos p.1) (T.pos p.2)
    have hleg_disp : T.pos p.2 - T.pos p.1 = ‖T.pos p.2 - T.pos p.1‖ • u_leg :=
      sub_eq_norm_smul_unitDir _ _
    have hu_dir := unitDir_of_mem_leg_segment hnc hp_ne
      (fun h ↦ hvu0.ne (hnc_raw.2.1 h)) hb ha
    have hL_pos : 0 < ‖T.pos p.2 - T.pos p.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp_pos_ne.symm)
    have hdw_pos : 0 < ‖T.pos w0 - T.pos v0‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hvw0.ne' (hnc_raw.2.1 h)))
    have hw_disp : T.pos w0 - T.pos v0 = ‖T.pos w0 - T.pos v0‖ • unitDir (T.pos v0) (T.pos w0) :=
      sub_eq_norm_smul_unitDir _ _
    set lamW := ‖T.pos w0 - T.pos v0‖ / ‖T.pos p.2 - T.pos p.1‖
    have hlam_pos : 0 < lamW := div_pos hdw_pos hL_pos
    rcases hu_dir with h1 | h1
    · rw [h1] at hcol_v
      have hw_expr : T.pos w0 = (sv + lamW) • T.pos p.1 + (tv - lamW) • T.pos p.2 := by
        have h2 : T.pos w0 - T.pos v0 = (-lamW) • (T.pos p.2 - T.pos p.1) := by
          rw [hw_disp, hcol_v, smul_neg, hleg_disp, smul_smul, ← neg_smul]
          congr 1; dsimp only [lamW]; field_simp [hL_pos.ne']
        have h3 : T.pos w0 = T.pos v0 + (T.pos w0 - T.pos v0) := by abel
        rw [h3, h2, ← hv0_eq]; module
      have hlam_le : lamW ≤ tv := by
        by_contra hgt; push Not at hgt
        have hp1_open : T.pos p.1 ∈ openSegment ℝ (T.pos v0) (T.pos w0) := by
          refine ⟨1 - tv / lamW, tv / lamW, by rw [sub_pos, div_lt_one hlam_pos]; exact hgt,
            div_pos htv hlam_pos, by ring, ?_⟩
          rw [← hv0_eq, hw_expr]
          have hinv : (tv / lamW) * lamW = tv := div_mul_cancel₀ tv hlam_pos.ne'
          have h1' : sv = 1 - tv := by linarith
          rw [h1']; apply pt_ext <;>
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linear_combination (T.pos p.1 _ - T.pos p.2 _) * hinv
        exact noncrossing_pos_notMem_openSegment hnc hvw0 hp1_open
      exact ⟨sv + lamW, tv - lamW, by linarith, by linarith, by linarith, hw_expr.symm⟩
    · rw [h1, neg_neg] at hcol_v
      have hw_expr : T.pos w0 = (sv - lamW) • T.pos p.1 + (tv + lamW) • T.pos p.2 := by
        have h2 : T.pos w0 - T.pos v0 = lamW • (T.pos p.2 - T.pos p.1) := by
          rw [hw_disp, hcol_v, hleg_disp, smul_smul]
          congr 1; dsimp only [lamW]; field_simp [hL_pos.ne']
        have h3 : T.pos w0 = T.pos v0 + (T.pos w0 - T.pos v0) := by abel
        rw [h3, h2, ← hv0_eq]; module
      have hlam_le : lamW ≤ sv := by
        by_contra hgt; push Not at hgt
        have hp2_open : T.pos p.2 ∈ openSegment ℝ (T.pos v0) (T.pos w0) := by
          refine ⟨1 - sv / lamW, sv / lamW, by rw [sub_pos, div_lt_one hlam_pos]; exact hgt,
            div_pos hsv hlam_pos, by ring, ?_⟩
          rw [← hv0_eq, hw_expr]
          have hinv : (sv / lamW) * lamW = sv := div_mul_cancel₀ sv hlam_pos.ne'
          have h1' : tv = 1 - sv := by linarith
          rw [h1']; apply pt_ext <;>
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linear_combination (T.pos p.2 _ - T.pos p.1 _) * hinv
        exact noncrossing_pos_notMem_openSegment hnc hvw0 hp2_open
      exact ⟨sv - lamW, tv + lamW, by linarith, by linarith, by linarith, hw_expr.symm⟩
  have hstep_fwd : ∀ r : ℕ, 1 ≤ r → r < CT.chainLen j →
      T.pos (CT.chainDart j r).1.1 ∈ segment ℝ (T.pos p.1) (T.pos p.2) →
      T.pos (CT.chainDart j r).1.2 ∈ segment ℝ (T.pos p.1) (T.pos p.2) →
      T.pos (CT.chainDart j (r + 1)).1.1 ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
      T.pos (CT.chainDart j (r + 1)).1.2 ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
    intro r hr1 hrl ha hb
    have hstr := CT.chain_mid_straight j r hr1 hrl
    have hsrc_next : (CT.chainDart j (r + 1)).1.1 = (CT.chainDart j r).1.2 := by
      rw [CornerTour.chainDart_eq, CornerTour.chainDart_eq, Function.iterate_succ_apply',
        nextDart_src]
    refine ⟨hsrc_next ▸ hb, hstep_seg _ _ _ (CT.chainDart j r).2.symm
      (hsrc_next ▸ (CT.chainDart j (r + 1)).2) ?_ ?_ ha hb⟩
    · have h := (isStraightCorner_iff T (CT.chainDart j r)).mp hstr
      simpa only [CornerTour.chainDart_eq, Function.iterate_succ_apply', nextDart_src] using h
    · intro hEq
      have hlf : IsLeafVertex T (CT.chainDart j r).1.2 := hEq.symm ▸ hleaf_p2
      exact (isCornerDart_iff T _).mp (isCornerDart_of_leaf hnc hlf) hstr
  have hstep_bwd : ∀ r : ℕ, 1 ≤ r → r < CT.chainLen j →
      T.pos (CT.chainDart j (r + 1)).1.1 ∈ segment ℝ (T.pos p.1) (T.pos p.2) →
      T.pos (CT.chainDart j (r + 1)).1.2 ∈ segment ℝ (T.pos p.1) (T.pos p.2) →
      T.pos (CT.chainDart j r).1.1 ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
      T.pos (CT.chainDart j r).1.2 ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
    intro r hr1 hrl ha hb
    have hstr := CT.chain_mid_straight j r hr1 hrl
    have hsrc_next : (CT.chainDart j (r + 1)).1.1 = (CT.chainDart j r).1.2 := by
      rw [CornerTour.chainDart_eq, CornerTour.chainDart_eq, Function.iterate_succ_apply',
        nextDart_src]
    have hv_mem : T.pos (CT.chainDart j r).1.2 ∈ segment ℝ (T.pos p.1) (T.pos p.2) :=
      hsrc_next ▸ ha
    refine ⟨hstep_seg _ _ _ (hsrc_next ▸ (CT.chainDart j (r + 1)).2) (CT.chainDart j r).2.symm
      ?_ ?_ hb hv_mem, hv_mem⟩
    · have h := (isStraightCorner_iff T (CT.chainDart j r)).mp hstr
      have h' : unitDir (T.pos (CT.chainDart j r).1.2) (T.pos (CT.chainDart j (r + 1)).1.2) =
          -unitDir (T.pos (CT.chainDart j r).1.2) (T.pos (CT.chainDart j r).1.1) := by
        simpa only [CornerTour.chainDart_eq, Function.iterate_succ_apply', nextDart_src] using h
      rw [h', neg_neg]
    · intro hEq
      have hlf : IsLeafVertex T (CT.chainDart j r).1.2 := hEq.symm ▸ hleaf_p2
      exact (isCornerDart_iff T _).mp (isCornerDart_of_leaf hnc hlf) hstr
  have hfwd_all : ∀ k : ℕ, r₀ + k ≤ CT.chainLen j →
      T.pos (CT.chainDart j (r₀ + k)).1.1 ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
      T.pos (CT.chainDart j (r₀ + k)).1.2 ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
    intro k; induction k with
    | zero => intro _; exact ⟨ha₀, hb₀⟩
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      exact hstep_fwd (r₀ + k) (by omega) (by omega) h1 h2
  have hbwd_all : ∀ k : ℕ, k < r₀ →
      T.pos (CT.chainDart j (r₀ - k)).1.1 ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
      T.pos (CT.chainDart j (r₀ - k)).1.2 ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
    intro k; induction k with
    | zero => intro _; exact ⟨ha₀, hb₀⟩
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hEq : r₀ - (k + 1) + 1 = r₀ - k := by omega
      exact hstep_bwd (r₀ - (k + 1)) (by omega) (by omega) (hEq ▸ h1) (hEq ▸ h2)
  have hstart : T.pos (CT.vert j) ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
    have h1 := (hbwd_all (r₀ - 1) (by omega)).1
    have hEq : r₀ - (r₀ - 1) = 1 := by omega
    rw [hEq, CornerTour.chainDart_eq, Function.iterate_one, nextDart_src] at h1
    exact h1
  have hend : T.pos (CT.vert (finRotate m j)) ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
    have h1 := (hfwd_all (CT.chainLen j - r₀) (by omega)).2
    have hEq : r₀ + (CT.chainLen j - r₀) = CT.chainLen j := by omega
    rw [hEq, CornerTour.chainDart_eq, CT.chain_end] at h1
    exact h1
  exact (convex_segment (T.pos p.1) (T.pos p.2)).segment_subset hstart hend

/-- For any corner `i_l` at a leg leaf `p.2` (`p ∈ B`), its incoming chain `(finRotate m).symm i_l`
is shaved for `p`, its outgoing chain `i_l` runs in direction `-unitDir p.1 p.2` and is NOT shaved,
and neither chain is leaf-to-leaf. -/
theorem leg_leaf_chains_spec {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (hnc : T.IsNoncrossing)
    {B : Finset (V × V)} {K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (spec : ShavedLegSpec T B K F) {p : V × V} (hp : p ∈ B) {i_l : Fin m}
    (hvi : CT.vert i_l = p.2) :
    IsLeafVertex T (CT.vert i_l) ∧
    IsShavedChainFor CT p ((finRotate m).symm i_l) ∧
    CT.chainDir i_l = -unitDir (T.pos p.1) (T.pos p.2) ∧
    CT.chainSeg i_l ⊆ segment ℝ (T.pos p.1) (T.pos p.2) ∧
    ¬ IsShavedChain CT B i_l ∧
    ¬ IsLeafToLeafChain CT i_l ∧
    ¬ IsLeafToLeafChain CT ((finRotate m).symm i_l) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  obtain ⟨hp_ne, ⟨w, hpw, huniq⟩, ⟨w₁, w₂, hw₁, hw₂, hw12⟩, hseg_sub⟩ := spec.hB_struct p hp
  have hleaf : IsLeafVertex T (CT.vert i_l) :=
    hvi.symm ▸ (isLeafVertex_iff T p.2).mpr ⟨w, hpw, huniq⟩
  have hp_pos_ne : T.pos p.1 ≠ T.pos p.2 := fun h ↦ hp_ne (hnc_raw.2.1 h)
  have hw_in_leg : T.pos w ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
    obtain ⟨r, hr_pos, hball⟩ := exists_ball_mem_leaf_edge hnc hpw huniq
    have hba_pos : 0 < ‖T.pos p.2 - T.pos p.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp_pos_ne.symm)
    let δ : ℝ := min (1 / 2) (r / (2 * ‖T.pos p.2 - T.pos p.1‖))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hr_pos (by positivity))
    let z : EuclideanSpace ℝ (Fin 2) := δ • T.pos p.1 + (1 - δ) • T.pos p.2
    have hz_leg : z ∈ segment ℝ (T.pos p.1) (T.pos p.2) :=
      ⟨δ, 1 - δ, hδ_pos.le,
        by linarith [min_le_left (1 / 2 : ℝ) (r / (2 * ‖T.pos p.2 - T.pos p.1‖))], by ring, rfl⟩
    have hz_dist : dist z (T.pos p.2) < r := by
      rw [dist_eq_norm]
      have hsub : z - T.pos p.2 = (-δ) • (T.pos p.2 - T.pos p.1) := by dsimp only [z]; module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
      have hδ_r : δ ≤ r / (2 * ‖T.pos p.2 - T.pos p.1‖) := min_le_right _ _
      have hmul : δ * ‖T.pos p.2 - T.pos p.1‖ ≤ r / 2 := by
        have h1 := mul_le_mul_of_nonneg_right hδ_r hba_pos.le
        have h2 : r / (2 * ‖T.pos p.2 - T.pos p.1‖) * ‖T.pos p.2 - T.pos p.1‖ = r / 2 := by
          field_simp [hba_pos.ne']
        linarith
      linarith
    have hz_pw : z ∈ segment ℝ (T.pos p.2) (T.pos w) := hball z (hseg_sub hz_leg) hz_dist
    rcases hz_pw with ⟨s₁, t₁, hs₁, ht₁, hst₁, hEq⟩
    have ht₁_pos : 0 < t₁ := by
      rcases eq_or_lt_of_le ht₁ with rfl | hpos
      · exfalso
        have hs1 : s₁ = 1 := by linarith
        subst hs1; simp only [one_smul, zero_smul, add_zero] at hEq
        have hsub0 : (-δ) • (T.pos p.2 - T.pos p.1) = 0 := by
          have : z - T.pos p.2 = (-δ) • (T.pos p.2 - T.pos p.1) := by dsimp only [z]; module
          rw [← this, hEq, sub_self]
        exact hδ_pos.ne' (neg_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_right
          (sub_ne_zero.mpr hp_pos_ne.symm)))
      · exact hpos
    have hw_ray : T.pos w - T.pos p.2 = (δ / t₁) • (T.pos p.1 - T.pos p.2) := by
      have h1 : t₁ • (T.pos w - T.pos p.2) = δ • (T.pos p.1 - T.pos p.2) := by
        have h2 : z - T.pos p.2 = t₁ • (T.pos w - T.pos p.2) := by
          rw [← hEq, show s₁ = 1 - t₁ by linarith]; module
        have h3 : z - T.pos p.2 = δ • (T.pos p.1 - T.pos p.2) := by dsimp only [z]; module
        rw [← h2, h3]
      calc T.pos w - T.pos p.2 = t₁⁻¹ • (t₁ • (T.pos w - T.pos p.2)) := by
            rw [smul_smul, inv_mul_cancel₀ ht₁_pos.ne', one_smul]
        _ = (δ / t₁) • (T.pos p.1 - T.pos p.2) := by rw [h1, smul_smul, div_eq_inv_mul]
    have hratio_le1 : δ / t₁ ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hp1_open : T.pos p.1 ∈ openSegment ℝ (T.pos p.2) (T.pos w) := by
        refine ⟨1 - t₁ / δ, t₁ / δ, ?_, div_pos ht₁_pos hδ_pos, by ring, ?_⟩
        · rw [sub_pos, div_lt_one hδ_pos]; exact (one_lt_div ht₁_pos).mp hgt
        · have hinv : (t₁ / δ) * (δ / t₁) = 1 := by field_simp [hδ_pos.ne', ht₁_pos.ne']
          have : (1 - t₁ / δ) • T.pos p.2 + (t₁ / δ) • T.pos w =
              T.pos p.2 + (t₁ / δ) • (T.pos w - T.pos p.2) := by module
          rw [this, hw_ray, smul_smul, hinv, one_smul]; abel
      exact noncrossing_pos_notMem_openSegment hnc hpw hp1_open
    refine ⟨δ / t₁, 1 - δ / t₁, div_nonneg hδ_pos.le ht₁_pos.le, by linarith, by ring, ?_⟩
    have : (δ / t₁) • T.pos p.1 + (1 - δ / t₁) • T.pos p.2 =
        T.pos p.2 + (δ / t₁) • (T.pos p.1 - T.pos p.2) := by module
    rw [this, ← hw_ray]; abel
  have hw_dir : unitDir (T.pos p.2) (T.pos w) = -unitDir (T.pos p.1) (T.pos p.2) := by
    rcases unitDir_of_mem_leg_segment hnc hp_ne (fun h ↦ hpw.ne (hnc_raw.2.1 h))
        (right_mem_segment ℝ _ _) hw_in_leg with hpos | hneg
    · exfalso
      set u := unitDir (T.pos p.1) (T.pos p.2)
      set L_p := ‖T.pos p.2 - T.pos p.1‖
      have hu_n : ‖u‖ = 1 := norm_unitDir hp_pos_ne
      have hdisp_w : T.pos w - T.pos p.2 = ‖T.pos w - T.pos p.2‖ • u := by
        have h := sub_eq_norm_smul_unitDir (T.pos p.2) (T.pos w); rwa [hpos] at h
      have hdisp_l : T.pos p.2 - T.pos p.1 = L_p • u :=
        sub_eq_norm_smul_unitDir (T.pos p.1) (T.pos p.2)
      have hgt : L_p < inner ℝ (T.pos w - T.pos p.1) u := by
        have hsplit : T.pos w - T.pos p.1 = (T.pos p.2 - T.pos p.1) + (T.pos w - T.pos p.2) := by
          abel
        rw [hsplit, hdisp_l, hdisp_w, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hu_n, one_pow, mul_one, mul_one]
        linarith [norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hpw.ne' (hnc_raw.2.1 h)))]
      rcases hw_in_leg with ⟨s₁, t₁, hs₁, _, hst₁, hEq⟩
      have hle : inner ℝ (T.pos w - T.pos p.1) u ≤ L_p := by
        have hsub : T.pos w - T.pos p.1 = t₁ • (T.pos p.2 - T.pos p.1) := by
          rw [← hEq, show s₁ = 1 - t₁ by linarith]; module
        rw [hsub, hdisp_l, smul_smul, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n,
          one_pow, mul_one]
        nlinarith [norm_nonneg (T.pos p.2 - T.pos p.1)]
      linarith
    · exact hneg
  have hdir_out : CT.chainDir i_l = -unitDir (T.pos p.1) (T.pos p.2) := by
    have hnx := nextDart_at_leaf hnc hleaf
    have hsrc : (CT.dart i_l).1.1 = w := huniq _ (hvi ▸ (CT.dart i_l).2.symm)
    change unitDir (T.pos (CT.vert i_l)) (T.pos (nextDart T (CT.dart i_l)).1.2) = _
    rw [hnx]; dsimp only; rw [hvi, hsrc]; exact hw_dir
  have hdir_in : CT.chainDir ((finRotate m).symm i_l) = unitDir (T.pos p.1) (T.pos p.2) := by
    have h1 := CT.chainDart_unitDir ((finRotate m).symm i_l) (CT.chainLen_pos _) le_rfl
    rw [CornerTour.chainDart_eq, CT.chain_end, Equiv.apply_symm_apply] at h1
    have hsrc : (CT.dart i_l).1.1 = w := huniq _ (hvi ▸ (CT.dart i_l).2.symm)
    rw [← h1, hsrc, show (CT.dart i_l).1.2 = p.2 from hvi, unitDir_symm, hw_dir, neg_neg]
  have hsub_in : CT.chainSeg ((finRotate m).symm i_l) ⊆ segment ℝ (T.pos p.1) (T.pos p.2) := by
    have hsrc : (CT.dart i_l).1.1 = w := huniq _ (hvi ▸ (CT.dart i_l).2.symm)
    refine chainSeg_subset_leg_of_dart CT hnc spec hp ((finRotate m).symm i_l)
      (CT.chainLen ((finRotate m).symm i_l)) (CT.chainLen_pos _) le_rfl ?_ ?_
    · rw [CornerTour.chainDart_eq, CT.chain_end, Equiv.apply_symm_apply, hsrc]; exact hw_in_leg
    · rw [CornerTour.chainDart_eq, CT.chain_end, Equiv.apply_symm_apply]
      change T.pos (CT.vert i_l) ∈ _; rw [hvi]; exact right_mem_segment ℝ _ _
  have hsub_out : CT.chainSeg i_l ⊆ segment ℝ (T.pos p.1) (T.pos p.2) := by
    have hnx := nextDart_at_leaf hnc hleaf
    have hsrc : (CT.dart i_l).1.1 = w := huniq _ (hvi ▸ (CT.dart i_l).2.symm)
    refine chainSeg_subset_leg_of_dart CT hnc spec hp i_l 1 le_rfl (CT.chainLen_pos i_l) ?_ ?_
    · rw [CornerTour.chainDart_eq, Function.iterate_one, nextDart_src]
      change T.pos (CT.vert i_l) ∈ _; rw [hvi]; exact right_mem_segment ℝ _ _
    · rw [CornerTour.chainDart_eq, Function.iterate_one, hnx]; dsimp only; rw [hsrc]
      exact hw_in_leg
  have hsh_in : IsShavedChainFor CT p ((finRotate m).symm i_l) := ⟨hsub_in, hdir_in⟩
  have hnot_sh_out : ¬ IsShavedChain CT B i_l := fun h ↦
    not_both_consecutive_shaved CT spec i_l ⟨⟨p, hp, hsh_in⟩, h⟩
  have hnot_l2l_in : ¬ IsLeafToLeafChain CT ((finRotate m).symm i_l) := fun h ↦
    not_isLeafVertex_of_isShavedChain CT hnc spec ⟨p, hp, hsh_in⟩
      ((isLeafToLeafChain_iff CT _).mp h).1
  have hnot_l2l_out : ¬ IsLeafToLeafChain CT i_l := by
    intro h
    have hlf2 := ((isLeafToLeafChain_iff CT i_l).mp h).2
    have hv2_in : T.pos (CT.vert (finRotate m i_l)) ∈ segment ℝ (T.pos p.1) (T.pos p.2) :=
      hsub_out (right_mem_segment ℝ _ _)
    have hv2_ne2 : CT.vert (finRotate m i_l) ≠ p.2 := fun hEq ↦
      (CT.chain_endpoints_dir hnc i_l).1 (by rw [hvi, hEq])
    by_cases hv2_eq1 : CT.vert (finRotate m i_l) = p.1
    · obtain ⟨u, _, huniq'⟩ := (isLeafVertex_iff T _).mp hlf2
      rw [hv2_eq1] at huniq'
      exact hw12 ((huniq' w₁ hw₁).trans (huniq' w₂ hw₂).symm)
    · have hv2_open : T.pos (CT.vert (finRotate m i_l)) ∈
          openSegment ℝ (T.pos p.1) (T.pos p.2) := by
        rw [openSegment_eq_segment_sdiff hp_pos_ne]
        exact ⟨hv2_in,
          fun hEq ↦ hEq.elim (fun h ↦ hv2_eq1 (hnc_raw.2.1 h)) (fun h ↦ hv2_ne2 (hnc_raw.2.1 h))⟩
      exact not_isLeafVertex_of_mem_openSegment hnc hp_pos_ne hseg_sub hv2_open hlf2
  exact ⟨hleaf, hsh_in, hdir_out, hsub_out, hnot_sh_out, hnot_l2l_out, hnot_l2l_in⟩

/-- The unique corner index `i_l : Fin m` at the leaf endpoint `p.2` of a leg `p ∈ B`. -/
noncomputable def legLeafCorner {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (hnc : T.IsNoncrossing)
    {B : Finset (V × V)} {K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (spec : ShavedLegSpec T B K F) (p : V × V) (hp : p ∈ B) : Fin m :=
  Classical.choose (leg_leaf_corner_props CT hnc spec hp).exists

/-- `CT.vert (legLeafCorner CT hnc spec p hp) = p.2`. -/
theorem legLeafCorner_vert {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (hnc : T.IsNoncrossing)
    {B : Finset (V × V)} {K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (spec : ShavedLegSpec T B K F) {p : V × V} (hp : p ∈ B) :
    CT.vert (legLeafCorner CT hnc spec p hp) = p.2 :=
  Classical.choose_spec (leg_leaf_corner_props CT hnc spec hp).exists

/-- Uniqueness characterization of `legLeafCorner`. -/
theorem eq_legLeafCorner_of_vert {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (hnc : T.IsNoncrossing)
    {B : Finset (V × V)} {K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (spec : ShavedLegSpec T B K F) {p : V × V} (hp : p ∈ B) {i : Fin m}
    (hvi : CT.vert i = p.2) : i = legLeafCorner CT hnc spec p hp :=
  (leg_leaf_corner_props CT hnc spec hp).unique hvi (legLeafCorner_vert CT hnc spec hp)

/-- Shaved offset parameters bundling `P : OffsetParams G R'`, strict sine-miter bound
`(2 / G.s_sin) * P.ε ≤ P.δ / 4`, global shave height `e₁ > 0`, and per-leg leaf tilt `η_leg p`. -/
structure ShavedParams {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (hnc : T.IsNoncrossing)
    (G : TreeGeomConsts T CT) {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} (spec : ShavedLegSpec T B K F) (R : ℝ) where
  /-- Base offset parameters at tightened radius `R' ≤ R`. -/
  P : OffsetParams G R
  /-- Tighter miter bound using `G.s_sin` (so `‖miterVec2‖ ≤ P.δ / 4`). -/
  hε_sin : (2 / G.s_sin) * P.ε ≤ P.δ / 4
  /-- Global shave height `e₁ > 0` on the `-n_p` side of every shaved chain. -/
  e₁ : ℝ
  /-- `0 < e₁`. -/
  he₁_pos : 0 < e₁
  /-- Per-leg leaf lateral offset `η_leg p` on the `+n_p` side of leaf `p.2`. -/
  η_leg : V × V → ℝ
  /-- `0 < η_leg p` for all `p ∈ B`. -/
  hη_leg_pos : ∀ p ∈ B, 0 < η_leg p
  /-- `16 * e₁ ≤ P.ε * G.s_sin`. -/
  he₁_sin : 16 * e₁ ≤ P.ε * G.s_sin
  /-- `16 * (e₁ + η_leg p) ≤ P.ε * G.s_sin`. -/
  hη_leg_sin : ∀ p ∈ B, 16 * (e₁ + η_leg p) ≤ P.ε * G.s_sin
  /-- `16 * (e₁ + η_leg p) ≤ P.η * G.s_sin` (including leaf-to-leaf chains of height `P.η`). -/
  hη_leg_eta_sin : ∀ p ∈ B, 16 * (e₁ + η_leg p) ≤ P.η * G.s_sin
  /-- For every leg `p ∈ B` and non-collinear tree edge leaving a vertex on `p`,
  `16 * (e₁ + η_leg p) ≤ P.η * |cross2 u_p (unitDir v w)|`. -/
  hη_leg_edge_sin : ∀ p ∈ B, ∀ v w : V, T.graph.Adj v w →
    T.pos v ∈ segment ℝ (T.pos p.1) (T.pos p.2) →
    cross2 (unitDir (T.pos p.1) (T.pos p.2)) (unitDir (T.pos v) (T.pos w)) ≠ 0 →
    16 * (e₁ + η_leg p) ≤
      P.η * |cross2 (unitDir (T.pos p.1) (T.pos p.2)) (unitDir (T.pos v) (T.pos w))|
  /-- `η_leg p ≤ P.η`. -/
  hη_leg_eta : ∀ p ∈ B, η_leg p ≤ P.η
  /-- Separation between shaved forward chain and opposite return chain (also gives `cross2 > 0`
  at the leaf corner `p.2`). -/
  hη_leg_ret : ∀ p ∈ B, 8 * (G.D_max + 2 * P.δ) * (e₁ + η_leg p) ≤ P.ε * G.d_vert
  /-- Return-chain height at `s = L_p` exceeds `4 * e₁` (`> 2 * e₁ = h_mid`). -/
  hη_leg_ret_mid : ∀ p ∈ B, (4 * e₁ + η_leg p) * (G.D_max + 2 * P.δ) < P.ε * P.δ
  /-- Every `q ∈ F ∩ openSegment p.1 p.2` sits strictly outside the shaved forward edge
  (i.e. `y_fwd(s_q) > 0` for all `s_start ≥ s_c - P.δ / 4`). -/
  hη_leg_avoidF : ∀ p (hp : p ∈ B), ∀ q ∈ F, q ∈ openSegment ℝ (T.pos p.1) (T.pos p.2) →
    let u_p := unitDir (T.pos p.1) (T.pos p.2)
    let L_p := ‖T.pos p.2 - T.pos p.1‖
    let i_f := (finRotate m).symm (legLeafCorner CT hnc spec p hp)
    let s_c := inner ℝ (T.pos (CT.vert i_f) - T.pos p.1) u_p
    let s_q := inner ℝ (q - T.pos p.1) u_p
    (s_q - (s_c - P.δ / 4)) * (e₁ + η_leg p) < e₁ * (L_p + P.δ - (s_c - P.δ / 4))
  /-- Leaf endpoint `T.pos p.2` (`s = L_p`) sits strictly inside the shaved forward edge
  (i.e. `y_fwd(L_p) < 0` for all `s_start ≤ s_c + P.δ / 4`). -/
  hη_leg_enclL : ∀ p (hp : p ∈ B),
    let u_p := unitDir (T.pos p.1) (T.pos p.2)
    let L_p := ‖T.pos p.2 - T.pos p.1‖
    let i_f := (finRotate m).symm (legLeafCorner CT hnc spec p hp)
    let s_c := inner ℝ (T.pos (CT.vert i_f) - T.pos p.1) u_p
    e₁ * (L_p + P.δ - (s_c + P.δ / 4)) < (L_p - (s_c + P.δ / 4)) * (e₁ + η_leg p)

/-- Existence of `ShavedParams CT hnc spec R'` for every sufficiently small radius `R' > 0`
satisfying `16 * R' ≤ ‖q - T.pos u‖` for all `q ∈ F, u : V` (so `4 * P.δ ≤ d_FV / 16`). -/
theorem exists_shavedParams {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (hnc : T.IsNoncrossing)
    (G : TreeGeomConsts T CT) {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} (spec : ShavedLegSpec T B K F)
    {R : ℝ} (hR : 0 < R) (hR_FV : ∀ q ∈ F, ∀ u : V, 4 * R ≤ ‖q - T.pos u‖) :
    Nonempty (ShavedParams CT hnc G spec R) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  -- Step 1: construct `P : OffsetParams G R` with extra bound `(2 / G.s_sin) * P.ε ≤ P.δ / 4`:
  let C_ray : ℝ := 1 + 2 * Real.sqrt (2 / G.c_gap)
  have hC_pos : 0 < 4 * C_ray + 8 := by
    have : 0 ≤ Real.sqrt (2 / G.c_gap) := Real.sqrt_nonneg _
    linarith
  let M_m : ℝ := max (2 / G.c_gap) (2 / G.s_sin)
  have hM_ge1 : 1 ≤ M_m := by
    have h1 : 1 ≤ 2 / G.c_gap := by rw [one_le_div G.hc_gap]; exact G.hc_gap_le
    exact h1.trans (le_max_left _ _)
  let δ : ℝ := min (R / 4) (min (G.d_sep / 12) (min (G.d_vert / (4 * C_ray + 8))
    (min (G.d_vert * G.s_sin / 16) (G.gap_x / 4))))
  have hδ_pos : 0 < δ :=
    lt_min (by linarith) (lt_min (by linarith [G.hd_sep])
      (lt_min (div_pos G.hd_vert hC_pos)
        (lt_min (div_pos (mul_pos G.hd_vert G.hs_sin) (by norm_num)) (by linarith [G.hgap_x]))))
  let ε : ℝ := δ / (4 * M_m)
  have hε_pos : 0 < ε := div_pos hδ_pos (by linarith)
  let η : ℝ := min (ε / 4) (min (ε * δ / (8 * (G.D_max + δ)))
    (min (δ * G.x_slope / 4) (ε * δ * G.x_slope / (8 * (G.D_max + δ)))))
  have hDδ : 0 < G.D_max + δ := by linarith [G.hD_max]
  have hη_pos : 0 < η :=
    lt_min (by linarith) (lt_min (div_pos (mul_pos hε_pos hδ_pos) (by linarith))
      (lt_min (div_pos (mul_pos hδ_pos G.hx_slope) (by norm_num))
        (div_pos (mul_pos (mul_pos hε_pos hδ_pos) G.hx_slope) (by linarith))))
  have hδ1 : δ ≤ R / 4 := min_le_left _ _
  have hδ2 : δ ≤ G.d_sep / 12 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ G.d_vert / (4 * C_ray + 8) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ4 : δ ≤ G.d_vert * G.s_sin / 16 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ5 : δ ≤ G.gap_x / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  have hη1 : η ≤ ε / 4 := min_le_left _ _
  have hη2 : η ≤ ε * δ / (8 * (G.D_max + δ)) := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ δ * G.x_slope / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη4 : η ≤ ε * δ * G.x_slope / (8 * (G.D_max + δ)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hMε_eq : M_m * ε = δ / 4 := by
    dsimp only [ε]; field_simp [show M_m ≠ 0 by linarith]
  have hε_cg : (2 / G.c_gap) * ε ≤ δ / 4 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hε_pos.le).trans_eq hMε_eq
  have hε_sin : (2 / G.s_sin) * ε ≤ δ / 4 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hε_pos.le).trans_eq hMε_eq
  let P : OffsetParams G R :=
    { δ := δ, ε := ε, η := η, hδ_pos := hδ_pos, hε_pos := hε_pos, hη_pos := hη_pos
      hδ_R := by linarith
      hδ_sep := by linarith
      hδ_ray := by have h := (le_div_iff₀ hC_pos).mp hδ3; dsimp only [C_ray] at h; linarith
      hδ_sin := by linarith
      hδ_gapx := by linarith
      hε_miter := hε_cg
      hη_eps := by linarith
      hη_cross := by have h :=
        (le_div_iff₀ (show 0 < 8 * (G.D_max + δ) by linarith)).mp hη2; linarith
      hη_slope := by linarith
      hη_encl := by have h :=
        (le_div_iff₀ (show 0 < 8 * (G.D_max + δ) by linarith)).mp hη4; linarith }
  -- Step 2: for each `p ∈ B`, compute the ratio `c_leg p > 0` (`η_leg p = c_leg p * e₁`):
  have hδ_dv16 : 16 * P.δ ≤ G.d_vert := by
    have h1 : 16 * P.δ ≤ G.d_vert * G.s_sin := P.hδ_sin
    have h2 : G.d_vert * G.s_sin ≤ G.d_vert * 1 :=
      mul_le_mul_of_nonneg_left G.hs_sin_le G.hd_vert.le
    linarith
  have hleg_ratio : ∀ p : V × V, (hp : p ∈ B) →
      ∃ c_p : ℝ, 0 < c_p ∧
        (∀ q ∈ F, q ∈ openSegment ℝ (T.pos p.1) (T.pos p.2) →
          let u_p := unitDir (T.pos p.1) (T.pos p.2)
          let L_p := ‖T.pos p.2 - T.pos p.1‖
          let i_f := (finRotate m).symm (legLeafCorner CT hnc spec p hp)
          let s_c := inner ℝ (T.pos (CT.vert i_f) - T.pos p.1) u_p
          let s_q := inner ℝ (q - T.pos p.1) u_p
          (s_q - (s_c - P.δ / 4)) * (1 + c_p) < (L_p + P.δ - (s_c - P.δ / 4))) ∧
        (let u_p := unitDir (T.pos p.1) (T.pos p.2)
         let L_p := ‖T.pos p.2 - T.pos p.1‖
         let i_f := (finRotate m).symm (legLeafCorner CT hnc spec p hp)
         let s_c := inner ℝ (T.pos (CT.vert i_f) - T.pos p.1) u_p
         (L_p + P.δ - (s_c + P.δ / 4)) < (L_p - (s_c + P.δ / 4)) * (1 + c_p)) := by
    intro p hp
    set u_p := unitDir (T.pos p.1) (T.pos p.2)
    set L_p := ‖T.pos p.2 - T.pos p.1‖
    set i_l := legLeafCorner CT hnc spec p hp
    set i_f := (finRotate m).symm i_l
    set s_c := inner ℝ (T.pos (CT.vert i_f) - T.pos p.1) u_p
    have hp_ne := (spec.hB_struct p hp).1
    have hu_n : ‖u_p‖ = 1 := norm_unitDir (fun h ↦ hp_ne (hnc_raw.2.1 h))
    have hleg_disp : T.pos p.2 - T.pos p.1 = L_p • u_p := sub_eq_norm_smul_unitDir _ _
    have hvi : CT.vert i_l = p.2 := legLeafCorner_vert CT hnc spec hp
    have hsh := (leg_leaf_chains_spec CT hnc spec hp hvi).2.1
    -- `T.pos (CT.vert i_f) ∈ segment p.1 p.2` and `CT.vert i_f ≠ p.2`, so `s_c ≤ L_p - G.d_vert`:
    have hsc_le : s_c ≤ L_p - G.d_vert := by
      have hvc_in : T.pos (CT.vert i_f) ∈ segment ℝ (T.pos p.1) (T.pos p.2) :=
        hsh.1 (left_mem_segment ℝ _ _)
      have hne_c : CT.vert i_f ≠ p.2 := fun hEq ↦ by
        have h1 := (CT.chain_endpoints_dir hnc i_f).1
        rw [Equiv.apply_symm_apply, hvi, hEq] at h1; exact h1 rfl
      have hdist_ge : G.d_vert ≤ ‖T.pos p.2 - T.pos (CT.vert i_f)‖ :=
        G.hvert p.2 (CT.vert i_f) hne_c.symm
      rcases hvc_in with ⟨s₁, t₁, hs₁, ht₁, hst₁, hEq⟩
      have hsub1 : T.pos (CT.vert i_f) - T.pos p.1 = t₁ • (T.pos p.2 - T.pos p.1) := by
        rw [← hEq, show s₁ = 1 - t₁ by linarith]; module
      have hsub2 : T.pos p.2 - T.pos (CT.vert i_f) = s₁ • (T.pos p.2 - T.pos p.1) := by
        rw [← hEq, show t₁ = 1 - s₁ by linarith]; module
      have hsc_eq : s_c = t₁ * L_p := by
        dsimp only [s_c]; rw [hsub1, hleg_disp, smul_smul, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hu_n, one_pow, mul_one]
      have hnorm_eq : ‖T.pos p.2 - T.pos (CT.vert i_f)‖ = s₁ * L_p := by
        rw [hsub2, norm_smul, Real.norm_of_nonneg hs₁]
      have hadd : s_c + s₁ * L_p = L_p := by rw [hsc_eq]; linear_combination L_p * hst₁
      linarith
    -- Every `q ∈ F ∩ openSegment p.1 p.2` has `inner (q - T.pos p.1) u_p ≤ L_p - 16 * P.δ`:
    let F_p : Finset (EuclideanSpace ℝ (Fin 2)) :=
      F.filter (fun q ↦ q ∈ openSegment ℝ (T.pos p.1) (T.pos p.2))
    let s_max : ℝ := if hne : F_p.Nonempty then
        F_p.sup' hne (fun q ↦ inner ℝ (q - T.pos p.1) u_p)
      else 0
    have hs_max_le : s_max ≤ L_p - 16 * P.δ := by
      dsimp only [s_max]
      split_ifs with hne
      · rw [Finset.sup'_le_iff]
        intro q hq
        have hqF : q ∈ F := (Finset.mem_filter.mp hq).1
        have hq_op : q ∈ openSegment ℝ (T.pos p.1) (T.pos p.2) := (Finset.mem_filter.mp hq).2
        have hdist : 4 * R ≤ ‖q - T.pos p.2‖ := hR_FV q hqF p.2
        rcases openSegment_subset_segment ℝ _ _ hq_op with ⟨s₁, t₁, hs₁, _, hst₁, hEq⟩
        have hsub1 : q - T.pos p.1 = t₁ • (T.pos p.2 - T.pos p.1) := by
          rw [← hEq, show s₁ = 1 - t₁ by linarith]; module
        have hsub2 : T.pos p.2 - q = s₁ • (T.pos p.2 - T.pos p.1) := by
          rw [← hEq, show t₁ = 1 - s₁ by linarith]; module
        have hsq_eq : inner ℝ (q - T.pos p.1) u_p = t₁ * L_p := by
          rw [hsub1, hleg_disp, smul_smul, real_inner_smul_left, real_inner_self_eq_norm_sq,
            hu_n, one_pow, mul_one]
        have hn_eq : ‖q - T.pos p.2‖ = s₁ * L_p := by
          rw [norm_sub_rev, hsub2, norm_smul, Real.norm_of_nonneg hs₁]
        have hadd : t₁ * L_p + s₁ * L_p = L_p := by linear_combination L_p * hst₁
        linarith [P.hδ_R]
      · have hL_ge : G.d_vert ≤ L_p := G.hvert p.2 p.1 hp_ne.symm
        linarith
    have hs_q_le : ∀ q ∈ F, q ∈ openSegment ℝ (T.pos p.1) (T.pos p.2) →
        inner ℝ (q - T.pos p.1) u_p ≤ s_max := by
      intro q hqF hq_op
      have hq_mem : q ∈ F_p := Finset.mem_filter.mpr ⟨hqF, hq_op⟩
      have hne : F_p.Nonempty := ⟨q, hq_mem⟩
      dsimp only [s_max]; simp only [hne, ↓reduceDIte]
      exact Finset.le_sup' (fun z ↦ inner ℝ (z - T.pos p.1) u_p) hq_mem
    let s_low : ℝ := s_c - P.δ / 4
    let s_high : ℝ := s_c + P.δ / 4
    let s_zero : ℝ := (max s_max s_high + L_p) / 2
    have hsh_le : s_high ≤ L_p - 15 * P.δ := by dsimp only [s_high]; linarith
    have hmax_le : max s_max s_high ≤ L_p - 15 * P.δ := max_le (by linarith) hsh_le
    have hden_pos : 0 < s_zero - s_low := by
      have hge : s_high ≤ max s_max s_high := le_max_right _ _
      dsimp only [s_zero, s_low, s_high] at hge hsh_le ⊢; linarith [P.hδ_pos]
    have hnum_pos : 0 < L_p + P.δ - s_zero := by
      dsimp only [s_zero]; linarith [P.hδ_pos]
    let c_p : ℝ := (L_p + P.δ - s_zero) / (s_zero - s_low)
    have hc_pos : 0 < c_p := div_pos hnum_pos hden_pos
    have h1pc : 1 + c_p = (L_p + P.δ - s_low) / (s_zero - s_low) := by
      dsimp only [c_p]; field_simp [hden_pos.ne']; ring
    refine ⟨c_p, hc_pos, ?_, ?_⟩
    · intro q hqF hq_op
      dsimp only
      have hsq : inner ℝ (q - T.pos p.1) u_p < s_zero := by
        have h1 := hs_q_le q hqF hq_op
        have h2 : s_max ≤ max s_max s_high := le_max_left _ _
        dsimp only [s_zero]; linarith [P.hδ_pos]
      change (inner ℝ (q - T.pos p.1) u_p - s_low) * (1 + c_p) < L_p + P.δ - s_low
      rw [h1pc, mul_div_assoc']
      rw [div_lt_iff₀ hden_pos]
      have hL_pos : 0 < L_p + P.δ - s_low := by linarith
      nlinarith
    · dsimp only
      change L_p + P.δ - s_high < (L_p - s_high) * (1 + c_p)
      rw [h1pc, mul_div_assoc', lt_div_iff₀ hden_pos]
      -- Equivalent to `(L_p + P.δ - s_high) * (s_zero - s_low) < (L_p - s_high) * (L_p + P.δ -
      -- s_low)`.
      -- Rewrite RHS - LHS = `(L_p - s_high) * (L_p + P.δ - s_zero) - P.δ * (s_zero - s_low)`
      --   `> 0`? Check! Wait: `s_low = s_high - P.δ / 2`, so:
      --   `(L_p - s_high) * (L_p + P.δ - s_low) - (L_p + P.δ - s_high) * (s_zero - s_low)`
      --   `= (L_p + P.δ - s_low) * (L_p - s_zero) - P.δ * (s_zero - s_low)`? Let's expand cleanly!
      have hdiff : (L_p - s_high) * (L_p + P.δ - s_low) -
          (L_p + P.δ - s_high) * (s_zero - s_low) =
          (L_p - s_zero - P.δ / 2) * (L_p + P.δ - s_zero) +
          (s_zero - s_high) * (L_p - s_zero) +
          (P.δ / 2) * (L_p - s_zero) := by
        dsimp only [s_low, s_high]; ring
      have hLz : 7 * P.δ ≤ L_p - s_zero := by dsimp only [s_zero]; linarith
      have hszh : 0 ≤ s_zero - s_high := by
        have : s_high ≤ max s_max s_high := le_max_right _ _
        dsimp only [s_zero]; linarith
      have h1 : 0 < (L_p - s_zero - P.δ / 2) * (L_p + P.δ - s_zero) :=
        mul_pos (by linarith [P.hδ_pos]) hnum_pos
      have h2 : 0 ≤ (s_zero - s_high) * (L_p - s_zero) := mul_nonneg hszh (by linarith [P.hδ_pos])
      have h3 : 0 < (P.δ / 2) * (L_p - s_zero) :=
        mul_pos (by linarith [P.hδ_pos]) (by linarith [P.hδ_pos])
      linarith
  choose c_raw hc_raw_pos hc_raw_spec using hleg_ratio
  let c_leg : V × V → ℝ := fun p ↦ if hp : p ∈ B then c_raw p hp else 1
  have hc_pos : ∀ p ∈ B, 0 < c_leg p := fun p hp ↦ by simp [c_leg, hp, hc_raw_pos p hp]
  -- Pick `C_max ≥ 1` bounding `1 + c_leg p` over all `p ∈ B`:
  let C_max : ℝ := 4 + B.sum (fun p ↦ c_leg p)
  have hC_ge4 : 4 ≤ C_max := by
    have hnn : 0 ≤ B.sum (fun p ↦ c_leg p) := Finset.sum_nonneg fun p hp ↦ (hc_pos p hp).le
    linarith
  have hC_bound : ∀ p ∈ B, 1 + c_leg p ≤ C_max := fun p hp ↦ by
    have hle : c_leg p ≤ B.sum (fun q ↦ c_leg q) :=
      Finset.single_le_sum (fun q hq ↦ (hc_pos q hq).le) hp
    linarith
  have hC_bound4 : ∀ p ∈ B, 4 + c_leg p ≤ C_max := fun p hp ↦ by
    have hle : c_leg p ≤ B.sum (fun q ↦ c_leg q) :=
      Finset.single_le_sum (fun q hq ↦ (hc_pos q hq).le) hp
    linarith
  have hC_pos' : 0 < C_max := by linarith
  have hD2δ : 0 < G.D_max + 2 * P.δ := by linarith [G.hD_max, P.hδ_pos]
  let triples_B : Finset ((V × V) × V × V) :=
    (B ×ˢ (Finset.univ ×ˢ Finset.univ)).filter (fun t ↦
      T.graph.Adj t.2.1 t.2.2 ∧
      T.pos t.2.1 ∈ segment ℝ (T.pos t.1.1) (T.pos t.1.2) ∧
      cross2 (unitDir (T.pos t.1.1) (T.pos t.1.2)) (unitDir (T.pos t.2.1) (T.pos t.2.2)) ≠ 0)
  have ⟨s_B, hs_B_pos, hs_B_le⟩ : ∃ s_B : ℝ, 0 < s_B ∧
      ∀ p ∈ B, ∀ v w : V, T.graph.Adj v w → T.pos v ∈ segment ℝ (T.pos p.1) (T.pos p.2) →
        cross2 (unitDir (T.pos p.1) (T.pos p.2)) (unitDir (T.pos v) (T.pos w)) ≠ 0 →
        s_B ≤ |cross2 (unitDir (T.pos p.1) (T.pos p.2)) (unitDir (T.pos v) (T.pos w))| := by
    by_cases hne : triples_B.Nonempty
    · obtain ⟨t₀, ht₀, htmin⟩ := Finset.exists_min_image triples_B
        (fun t ↦ |cross2 (unitDir (T.pos t.1.1) (T.pos t.1.2))
          (unitDir (T.pos t.2.1) (T.pos t.2.2))|) hne
      have hne0 := (Finset.mem_filter.mp ht₀).2.2.2
      exact ⟨_, abs_pos.mpr hne0, fun p hp v w hvw hv hcr ↦
        htmin (p, v, w) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩,
          hvw, hv, hcr⟩)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun p hp v w hvw hv hcr ↦ ?_⟩
      have hmem : (p, v, w) ∈ triples_B := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩, hvw, hv, hcr⟩
      rw [hne] at hmem; simp at hmem
  let s_min : ℝ := min G.s_sin s_B
  have hs_min_pos : 0 < s_min := lt_min G.hs_sin hs_B_pos
  have hs_min_le1 : s_min ≤ G.s_sin := min_le_left _ _
  have hs_min_le2 : s_min ≤ s_B := min_le_right _ _
  let e₁ : ℝ := min (P.η * s_min / (16 * C_max))
    (min (P.ε * G.d_vert / (8 * (G.D_max + 2 * P.δ) * C_max))
      (P.ε * P.δ / (2 * (G.D_max + 2 * P.δ) * C_max)))
  have he₁_pos : 0 < e₁ :=
    lt_min (div_pos (mul_pos P.hη_pos hs_min_pos) (by positivity))
      (lt_min (div_pos (mul_pos P.hε_pos G.hd_vert) (by positivity))
        (div_pos (mul_pos P.hε_pos P.hδ_pos) (by positivity)))
  let η_leg : V × V → ℝ := fun p ↦ e₁ * c_leg p
  have he1_b0 : e₁ ≤ P.η * s_min / (16 * C_max) := min_le_left _ _
  have he1_b3 : e₁ ≤ P.ε * G.d_vert / (8 * (G.D_max + 2 * P.δ) * C_max) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have he1_b4 : e₁ ≤ P.ε * P.δ / (2 * (G.D_max + 2 * P.δ) * C_max) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have he1_mul_smin : 16 * (e₁ * C_max) ≤ P.η * s_min := by
    have h1 := (le_div_iff₀ (show 0 < 16 * C_max by positivity)).mp he1_b0
    linarith
  refine ⟨{
    P := P
    hε_sin := hε_sin
    e₁ := e₁
    he₁_pos := he₁_pos
    η_leg := η_leg
    hη_leg_pos := fun p hp ↦ mul_pos he₁_pos (hc_pos p hp)
    he₁_sin := by
      have h1 : 16 * e₁ ≤ 16 * (e₁ * C_max) := by nlinarith
      have h2 : P.η * s_min ≤ P.ε * G.s_sin :=
        mul_le_mul (by linarith [P.hη_eps, P.hη_pos]) hs_min_le1 hs_min_pos.le P.hε_pos.le
      linarith
    hη_leg_sin := fun p hp ↦ by
      have h2 : e₁ + η_leg p = e₁ * (1 + c_leg p) := by dsimp only [η_leg]; ring
      rw [h2]
      have h3 : e₁ * (1 + c_leg p) ≤ e₁ * C_max :=
        mul_le_mul_of_nonneg_left (hC_bound p hp) he₁_pos.le
      have h4 : P.η * s_min ≤ P.ε * G.s_sin :=
        mul_le_mul (by linarith [P.hη_eps, P.hη_pos]) hs_min_le1 hs_min_pos.le P.hε_pos.le
      linarith
    hη_leg_eta_sin := fun p hp ↦ by
      have h2 : e₁ + η_leg p = e₁ * (1 + c_leg p) := by dsimp only [η_leg]; ring
      rw [h2]
      have h3 : e₁ * (1 + c_leg p) ≤ e₁ * C_max :=
        mul_le_mul_of_nonneg_left (hC_bound p hp) he₁_pos.le
      have h4 : P.η * s_min ≤ P.η * G.s_sin := mul_le_mul_of_nonneg_left hs_min_le1 P.hη_pos.le
      linarith
    hη_leg_edge_sin := fun p hp v w hvw hv hcr ↦ by
      have h2 : e₁ + η_leg p = e₁ * (1 + c_leg p) := by dsimp only [η_leg]; ring
      rw [h2]
      have h3 : e₁ * (1 + c_leg p) ≤ e₁ * C_max :=
        mul_le_mul_of_nonneg_left (hC_bound p hp) he₁_pos.le
      have h4 : P.η * s_min ≤
          P.η * |cross2 (unitDir (T.pos p.1) (T.pos p.2)) (unitDir (T.pos v) (T.pos w))| :=
        mul_le_mul_of_nonneg_left (hs_min_le2.trans (hs_B_le p hp v w hvw hv hcr)) P.hη_pos.le
      linarith
    hη_leg_eta := fun p hp ↦ by
      have h2 : c_leg p ≤ C_max := by linarith [hC_bound p hp]
      have h3 : e₁ * c_leg p ≤ e₁ * C_max := mul_le_mul_of_nonneg_left h2 he₁_pos.le
      have h4 : P.η * s_min ≤ P.η * 1 :=
        mul_le_mul_of_nonneg_left (hs_min_le1.trans G.hs_sin_le) P.hη_pos.le
      dsimp only [η_leg]; linarith [P.hη_pos]
    hη_leg_ret := fun p hp ↦ by
      have h1 := (le_div_iff₀ (show 0 < 8 * (G.D_max + 2 * P.δ) * C_max by positivity)).mp he1_b3
      have h2 : e₁ + η_leg p = e₁ * (1 + c_leg p) := by dsimp only [η_leg]; ring
      rw [h2]
      have h3 : e₁ * (1 + c_leg p) ≤ e₁ * C_max :=
        mul_le_mul_of_nonneg_left (hC_bound p hp) he₁_pos.le
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 8 * (G.D_max + 2 * P.δ) by positivity)
      linarith
    hη_leg_ret_mid := fun p hp ↦ by
      have h1 := (le_div_iff₀ (show 0 < 2 * (G.D_max + 2 * P.δ) * C_max by positivity)).mp he1_b4
      have h2 : 4 * e₁ + η_leg p = e₁ * (4 + c_leg p) := by dsimp only [η_leg]; ring
      rw [h2]
      have h3 : e₁ * (4 + c_leg p) ≤ e₁ * C_max :=
        mul_le_mul_of_nonneg_left (hC_bound4 p hp) he₁_pos.le
      have h4 := mul_le_mul_of_nonneg_right h3 hD2δ.le
      have hpos : 0 < P.ε * P.δ := mul_pos P.hε_pos P.hδ_pos
      linarith
    hη_leg_avoidF := fun p hp q hqF hq_op ↦ by
      dsimp only [η_leg]
      have hraw := (hc_raw_spec p hp).1 q hqF hq_op
      have hc_eq : c_leg p = c_raw p hp := by simp [c_leg, hp]
      rw [hc_eq]
      have hmul := mul_lt_mul_of_pos_left hraw he₁_pos
      linarith
    hη_leg_enclL := fun p hp ↦ by
      dsimp only [η_leg]
      have hraw := (hc_raw_spec p hp).2
      have hc_eq : c_leg p = c_raw p hp := by simp [c_leg, hp]
      rw [hc_eq]
      have hmul := mul_lt_mul_of_pos_left hraw he₁_pos
      linarith }⟩

/-- The shaved enclosing polygon of exact size `m = 2 * s + t` around `(CT, B)`. Every corner
outside `B` coincides identically with `offsetPoly CT SP.P`. -/
noncomputable def shavedPoly {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) {hnc : T.IsNoncrossing}
    {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) : Polygon (EuclideanSpace ℝ (Fin 2)) m :=
  ⟨fun i ↦
    let v := T.pos (CT.vert i)
    let d_in := unitDir v (T.pos (CT.dart i).1.1)
    @ite _ (IsLeafVertex T (CT.vert i)) (Classical.propDecidable _)
      (if hB : ∃ p ∈ B, CT.vert i = p.2 then
        v + SP.P.δ • (-d_in) + SP.η_leg (Classical.choose hB) • rot90 d_in
      else
        offsetPoly CT SP.P i)
      (@ite _ (IsShavedChain CT B i) (Classical.propDecidable _)
        (v + miterVec2 d_in (CT.chainDir i) SP.P.ε (-SP.e₁))
        (@ite _ (IsShavedChain CT B ((finRotate m).symm i)) (Classical.propDecidable _)
          (v + miterVec2 d_in (CT.chainDir i) (-SP.e₁) SP.P.ε)
          (offsetPoly CT SP.P i)))⟩

/-- Value of `shavedPoly CT SP` at a leg-leaf corner `CT.vert i = p.2` (`p ∈ B`). -/
theorem shavedPoly_of_legLeaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) {hnc : T.IsNoncrossing}
    {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {p : V × V} (hp : p ∈ B) {i : Fin m}
    (hvi : CT.vert i = p.2) :
    let v := T.pos (CT.vert i)
    let d_in := unitDir v (T.pos (CT.dart i).1.1)
    shavedPoly CT SP i = v + SP.P.δ • (-d_in) + SP.η_leg p • rot90 d_in := by
  classical
  have hleaf := (leg_leaf_chains_spec CT hnc spec hp hvi).1
  have hex : ∃ q ∈ B, CT.vert i = q.2 := ⟨p, hp, hvi⟩
  have huniq : Classical.choose hex = p := by
    have hspec := Classical.choose_spec hex
    set q := Classical.choose hex
    by_contra hne
    have h1 : T.pos (CT.vert i) ∈ segment ℝ (T.pos q.1) (T.pos q.2) := by
      rw [hspec.2]; exact right_mem_segment ℝ _ _
    have h2 : T.pos (CT.vert i) ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
      rw [hvi]; exact right_mem_segment ℝ _ _
    exact Set.disjoint_left.mp (spec.hB_disj q hspec.1 p hp hne) h1 h2
  change (if IsLeafVertex T (CT.vert i) then
      if hB : ∃ q ∈ B, CT.vert i = q.2 then _ else _
    else _) = _
  simp only [hleaf, hex, ↓reduceIte, dite_true, huniq]

/-- Value of `shavedPoly CT SP` at a corner `i` starting a shaved chain (`IsShavedChain CT B i`). -/
theorem shavedPoly_of_shaved_out {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) {hnc : T.IsNoncrossing}
    {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {i : Fin m} (hsh : IsShavedChain CT B i) :
    shavedPoly CT SP i =
      T.pos (CT.vert i) +
        miterVec2 (unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1))
          (CT.chainDir i) SP.P.ε (-SP.e₁) := by
  classical
  have hnl := not_isLeafVertex_of_isShavedChain CT hnc spec hsh
  change (if IsLeafVertex T (CT.vert i) then _ else if IsShavedChain CT B i then _ else _) = _
  simp only [hnl, hsh, ↓reduceIte]

/-- Value of `shavedPoly CT SP` at a non-leaf corner `i` ending a shaved chain. -/
theorem shavedPoly_of_shaved_in {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) {hnc : T.IsNoncrossing}
    {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {i : Fin m}
    (hnl : ¬ IsLeafVertex T (CT.vert i)) (hsh_in : IsShavedChain CT B ((finRotate m).symm i)) :
    shavedPoly CT SP i =
      T.pos (CT.vert i) +
        miterVec2 (unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1))
          (CT.chainDir i) (-SP.e₁) SP.P.ε := by
  classical
  have hnot_out : ¬ IsShavedChain CT B i := fun h ↦
    not_both_consecutive_shaved CT spec i ⟨hsh_in, h⟩
  change (if IsLeafVertex T (CT.vert i) then _
    else if IsShavedChain CT B i then _
    else if IsShavedChain CT B ((finRotate m).symm i) then _
    else _) = _
  simp only [hnl, hnot_out, hsh_in, ↓reduceIte]

/-- Value of `shavedPoly CT SP` at any unshaved corner coincides with `offsetPoly CT SP.P`. -/
theorem shavedPoly_of_unshaved {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) {hnc : T.IsNoncrossing}
    {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {i : Fin m}
    (hnot_leaf : ∀ p ∈ B, CT.vert i ≠ p.2)
    (hnot_out : ¬ IsShavedChain CT B i)
    (hnot_in : ¬ IsShavedChain CT B ((finRotate m).symm i)) :
    shavedPoly CT SP i = offsetPoly CT SP.P i := by
  classical
  have hno_ex : ¬ (∃ p ∈ B, CT.vert i = p.2) := by rintro ⟨p, hp, h⟩; exact hnot_leaf p hp h
  change (if IsLeafVertex T (CT.vert i) then
      if hB : ∃ p ∈ B, CT.vert i = p.2 then _ else _
    else if IsShavedChain CT B i then _
    else if IsShavedChain CT B ((finRotate m).symm i) then _
    else _) = _
  by_cases hl : IsLeafVertex T (CT.vert i)
  · simp only [hl, hno_ex, ↓reduceIte, dite_false]
  · simp only [hl, hnot_out, hnot_in, ↓reduceIte]

/-- Every vertex of `shavedPoly CT SP` lies strictly within `2 * SP.P.δ` of its underlying tree
vertex (in fact `≤ SP.P.δ / 4` at non-leaf corners and `≤ SP.P.δ + SP.P.η` at leaves). -/
theorem shavedPoly_vert_dist_lt_two_delta {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) {hnc : T.IsNoncrossing}
    {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) (i : Fin m) :
    ‖shavedPoly CT SP i - T.pos (CT.vert i)‖ < 2 * SP.P.δ := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  by_cases hl : IsLeafVertex T (CT.vert i)
  · by_cases hex : ∃ p ∈ B, CT.vert i = p.2
    · obtain ⟨p, hp, hvi⟩ := hex
      rw [shavedPoly_of_legLeaf CT SP hp hvi]
      set d_in := unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1)
      have hdin_n : ‖d_in‖ = 1 := norm_unitDir (fun h ↦ (CT.dart i).2.ne' (hnc_raw.2.1 h))
      have hsub : (T.pos (CT.vert i) + SP.P.δ • (-d_in) + SP.η_leg p • rot90 d_in) -
          T.pos (CT.vert i) = SP.P.δ • (-d_in) + SP.η_leg p • rot90 d_in := by abel
      rw [hsub]
      calc ‖SP.P.δ • (-d_in) + SP.η_leg p • rot90 d_in‖
          ≤ ‖SP.P.δ • (-d_in)‖ + ‖SP.η_leg p • rot90 d_in‖ := norm_add_le _ _
        _ = SP.P.δ + SP.η_leg p := by
            rw [norm_smul, norm_smul, norm_neg, norm_rot90, hdin_n,
              Real.norm_of_nonneg SP.P.hδ_pos.le, Real.norm_of_nonneg (SP.hη_leg_pos p hp).le]
            ring
        _ < 2 * SP.P.δ := by
            have h1 := SP.hη_leg_eta p hp
            have h2 := SP.P.hη_eps
            have h3 : SP.P.ε ≤ SP.P.δ / 4 := by
              have hcg : (2 / G.c_gap) ≥ 1 := by
                rw [ge_iff_le, one_le_div G.hc_gap]; exact G.hc_gap_le
              nlinarith [SP.P.hε_miter, SP.P.hε_pos]
            linarith [SP.P.hδ_pos]
    · have hnot_leaf : ∀ p ∈ B, CT.vert i ≠ p.2 := fun p hp h ↦ hex ⟨p, hp, h⟩
      have hnot_out : ¬ IsShavedChain CT B i :=
        fun h ↦ not_isLeafVertex_of_isShavedChain CT hnc spec h hl
      have hnot_in : ¬ IsShavedChain CT B ((finRotate m).symm i) := by
        rintro ⟨p, hp, hsub, _⟩
        -- If `prev(i)` is on leg `p` in direction `+u_p` and ends at leaf `CT.vert i`, then
        -- `CT.vert i = p.2`!
        have hv_in : T.pos (CT.vert i) ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
          have hmem : T.pos (CT.vert (finRotate m ((finRotate m).symm i))) ∈
              CT.chainSeg ((finRotate m).symm i) := right_mem_segment ℝ _ _
          rw [Equiv.apply_symm_apply] at hmem; exact hsub hmem
        have hp_ne := (spec.hB_struct p hp).1
        have hne1 : CT.vert i ≠ p.1 := by
          intro hEq
          obtain ⟨_, _, ⟨w₁, w₂, hw₁, hw₂, hw12⟩, _⟩ := spec.hB_struct p hp
          obtain ⟨w, _, huniq⟩ := (isLeafVertex_iff T _).mp hl
          rw [hEq] at huniq; exact hw12 ((huniq w₁ hw₁).trans (huniq w₂ hw₂).symm)
        have hne2 : CT.vert i ≠ p.2 := hnot_leaf p hp
        have hv_open : T.pos (CT.vert i) ∈ openSegment ℝ (T.pos p.1) (T.pos p.2) := by
          rw [openSegment_eq_segment_sdiff (fun h ↦ hp_ne (hnc_raw.2.1 h))]
          exact ⟨hv_in,
            fun h ↦ h.elim (fun h ↦ hne1 (hnc_raw.2.1 h)) (fun h ↦ hne2 (hnc_raw.2.1 h))⟩
        exact not_isLeafVertex_of_mem_openSegment hnc (fun h ↦ hp_ne (hnc_raw.2.1 h))
          (spec.hB_struct p hp).2.2.2 hv_open hl
      rw [shavedPoly_of_unshaved CT SP hnot_leaf hnot_out hnot_in]
      exact offsetPoly_vert_dist_lt_two_delta CT hnc SP.P i
  · set d_in := unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1)
    set d_out := CT.chainDir i
    have hdin_n : ‖d_in‖ = 1 := norm_unitDir (fun h ↦ (CT.dart i).2.ne' (hnc_raw.2.1 h))
    have hdout_n : ‖d_out‖ = 1 := CT.norm_chainDir hnc i
    have hsin_b : G.s_sin ≤ |cross2 d_in d_out| := G.hsin i hl
    have he1_le : SP.e₁ ≤ SP.P.ε := by
      have := SP.he₁_sin; nlinarith [G.hs_sin_le, SP.P.hε_pos]
    by_cases hsh_out : IsShavedChain CT B i
    · rw [shavedPoly_of_shaved_out CT SP hsh_out, add_sub_cancel_left]
      calc ‖miterVec2 d_in d_out SP.P.ε (-SP.e₁)‖
          ≤ (|SP.P.ε| + |-SP.e₁|) / |cross2 d_in d_out| := norm_miterVec2_le hdin_n hdout_n _ _
        _ ≤ (2 * SP.P.ε) / G.s_sin := by
            rw [abs_of_pos SP.P.hε_pos, abs_neg, abs_of_pos SP.he₁_pos]
            exact div_le_div₀ (by linarith [SP.P.hε_pos]) (by linarith) G.hs_sin hsin_b
        _ = (2 / G.s_sin) * SP.P.ε := by ring
        _ ≤ SP.P.δ / 4 := SP.hε_sin
        _ < 2 * SP.P.δ := by linarith [SP.P.hδ_pos]
    · by_cases hsh_in : IsShavedChain CT B ((finRotate m).symm i)
      · rw [shavedPoly_of_shaved_in CT SP hl hsh_in, add_sub_cancel_left]
        calc ‖miterVec2 d_in d_out (-SP.e₁) SP.P.ε‖
            ≤ (|-SP.e₁| + |SP.P.ε|) / |cross2 d_in d_out| := norm_miterVec2_le hdin_n hdout_n _ _
          _ ≤ (2 * SP.P.ε) / G.s_sin := by
              rw [abs_of_pos SP.P.hε_pos, abs_neg, abs_of_pos SP.he₁_pos]
              exact div_le_div₀ (by linarith [SP.P.hε_pos]) (by linarith) G.hs_sin hsin_b
          _ = (2 / G.s_sin) * SP.P.ε := by ring
          _ ≤ SP.P.δ / 4 := SP.hε_sin
          _ < 2 * SP.P.δ := by linarith [SP.P.hδ_pos]
      · have hnot_leaf : ∀ p ∈ B, CT.vert i ≠ p.2 := fun p hp hEq ↦ by
          obtain ⟨_, ⟨w, hpw, huniq⟩, _, _⟩ := spec.hB_struct p hp
          exact hl (hEq.symm ▸ (isLeafVertex_iff T p.2).mpr ⟨w, hpw, huniq⟩)
        rw [shavedPoly_of_unshaved CT SP hnot_leaf hsh_out hsh_in]
        exact offsetPoly_vert_dist_lt_two_delta CT hnc SP.P i

/-- Every edge `i` of `shavedPoly CT SP` lies in `closedThickening (2 * SP.P.δ) (CT.chainSeg i)`. -/
theorem shavedPoly_edge_subset_thickening {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) {hnc : T.IsNoncrossing}
    {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) (i : Fin m) :
    (shavedPoly CT SP).edgeSet ℝ i ⊆ closedThickening (2 * SP.P.δ) (CT.chainSeg i) := by
  intro z hz
  rw [Polygon.edgeSet, affineSegment_eq_segment] at hz
  rcases hz with ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩
  let y := s₁ • T.pos (CT.vert i) + t₁ • T.pos (CT.vert (finRotate m i))
  refine mem_closedThickening_iff.mpr ⟨y, ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩, ?_⟩
  have hsub : (s₁ • shavedPoly CT SP i + t₁ • shavedPoly CT SP (finRotate m i)) - y =
      s₁ • (shavedPoly CT SP i - T.pos (CT.vert i)) +
      t₁ • (shavedPoly CT SP (finRotate m i) - T.pos (CT.vert (finRotate m i))) := by
    dsimp only [y]; module
  rw [hsub]
  have h1 := (shavedPoly_vert_dist_lt_two_delta CT SP i).le
  have h2 := (shavedPoly_vert_dist_lt_two_delta CT SP (finRotate m i)).le
  calc ‖s₁ • (shavedPoly CT SP i - T.pos (CT.vert i)) +
        t₁ • (shavedPoly CT SP (finRotate m i) - T.pos (CT.vert (finRotate m i)))‖
      ≤ ‖s₁ • (shavedPoly CT SP i - T.pos (CT.vert i))‖ +
        ‖t₁ • (shavedPoly CT SP (finRotate m i) - T.pos (CT.vert (finRotate m i)))‖ :=
          norm_add_le _ _
    _ = s₁ * ‖shavedPoly CT SP i - T.pos (CT.vert i)‖ +
        t₁ * ‖shavedPoly CT SP (finRotate m i) - T.pos (CT.vert (finRotate m i))‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs₁, Real.norm_of_nonneg ht₁]
    _ ≤ s₁ * (2 * SP.P.δ) + t₁ * (2 * SP.P.δ) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hs₁) (mul_le_mul_of_nonneg_left h2 ht₁)
    _ = 2 * SP.P.δ := by linear_combination (2 * SP.P.δ) * hst₁

end ShavedPolyDef

end Papers.arxiv_2303_04350
