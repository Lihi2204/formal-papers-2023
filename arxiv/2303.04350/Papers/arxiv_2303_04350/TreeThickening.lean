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

public import Papers.arxiv_2303_04350.TreeDefs
public import Papers.arxiv_2303_04350.TreeEulerTour

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.ContinuousLog.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Topology.FilledHull

/-!
# Closed Thickenings, Topological Hulls, and Two-Arc Enclosure (`arXiv:2303.04350`, Section 4)

This module provides the planar topology and Lebesgue-measure foundations needed for **Lemma 3**
(`\label{tree-polygon-lemma}`, `main.tex:446-449`) and **Theorem 3** (`\label{polygon-thr}`,
`main.tex:465-468`):

* `closedThickening`: closed `r`-neighborhood of a subset of `ℝ²`, with convexity, compactness,
  and Lebesgue volume upper bounds (`exists_closedThickening_volume_le`).
* `filledHull_closedThickening_tree_eq_self`: by leaf-peeling induction and `TauCeti.janiszewski`,
  any sufficiently small closed `r`-thickening of a finite noncrossing geometric tree `T` has
  connected complement and equals its own `TauCeti.filledHull`.
* `mem_filledHull_of_two_arcs`: elementary continuous-logarithm criterion showing that a point
  `p₀` enclosed between a right arc and a left arc crossing the vertical line through `p₀` above
  and below `p₀` belongs to `TauCeti.filledHull`.
-/

public section

namespace Papers.arxiv_2303_04350

open Set MeasureTheory
open scoped EuclideanSpace Real

/-! ### Closed Thickenings and Compactness of Tree Point Sets -/

section ClosedThickening

/-- Closed `r`-neighborhood `{z | ∃ y ∈ S, ‖z - y‖ ≤ r}` of a set `S ⊆ ℝ²`. -/
def closedThickening (r : ℝ) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ∃ y ∈ S, ‖z - y‖ ≤ r}

/-- Membership characterization for `closedThickening`. -/
theorem mem_closedThickening_iff {r : ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ closedThickening r S ↔ ∃ y ∈ S, ‖z - y‖ ≤ r := by rfl

/-- Every set is contained in its closed `r`-thickening for `0 ≤ r`. -/
theorem subset_closedThickening {r : ℝ} (hr : 0 ≤ r) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    S ⊆ closedThickening r S :=
  fun y hy ↦ ⟨y, hy, by simpa using hr⟩

/-- Monotonicity of `closedThickening` in both radius and set. -/
theorem closedThickening_mono {r₁ r₂ : ℝ} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hr : r₁ ≤ r₂) (hS : S₁ ⊆ S₂) :
    closedThickening r₁ S₁ ⊆ closedThickening r₂ S₂ :=
  fun _ ⟨y, hy, hd⟩ ↦ ⟨y, hS hy, hd.trans hr⟩

/-- `closedThickening r S ⊆ Metric.thickening R S` whenever `r < R`. -/
theorem closedThickening_subset_thickening {r R : ℝ} (h : r < R)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    closedThickening r S ⊆ Metric.thickening R S := by
  intro z ⟨y, hy, hd⟩
  exact Metric.mem_thickening_iff.mpr ⟨y, hy, by rw [dist_eq_norm]; exact hd.trans_lt h⟩

/-- `closedThickening` distributes over binary union. -/
theorem closedThickening_union (r : ℝ) (S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))) :
    closedThickening r (S₁ ∪ S₂) = closedThickening r S₁ ∪ closedThickening r S₂ := by
  ext z
  simp only [mem_closedThickening_iff, Set.mem_union]
  constructor
  · rintro ⟨y, hy | hy, hd⟩
    · exact Or.inl ⟨y, hy, hd⟩
    · exact Or.inr ⟨y, hy, hd⟩
  · rintro (⟨y, hy, hd⟩ | ⟨y, hy, hd⟩)
    · exact ⟨y, Or.inl hy, hd⟩
    · exact ⟨y, Or.inr hy, hd⟩

/-- Closed `r`-thickening of a convex set is convex. -/
theorem convex_closedThickening {r : ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : Convex ℝ S) : Convex ℝ (closedThickening r S) := by
  rintro z₁ ⟨y₁, hy₁, hd₁⟩ z₂ ⟨y₂, hy₂, hd₂⟩ a b ha hb hab
  refine ⟨a • y₁ + b • y₂, hS hy₁ hy₂ ha hb hab, ?_⟩
  have hsub : (a • z₁ + b • z₂) - (a • y₁ + b • y₂) = a • (z₁ - y₁) + b • (z₂ - y₂) := by module
  rw [hsub]
  calc ‖a • (z₁ - y₁) + b • (z₂ - y₂)‖
      ≤ ‖a • (z₁ - y₁)‖ + ‖b • (z₂ - y₂)‖ := norm_add_le _ _
    _ = a * ‖z₁ - y₁‖ + b * ‖z₂ - y₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hd₁ ha)
        (mul_le_mul_of_nonneg_left hd₂ hb)
    _ = r := by rw [← add_mul, hab, one_mul]

/-- Closed line segments in `ℝ²` are compact. -/
theorem isCompact_segment_fin2 (p q : EuclideanSpace ℝ (Fin 2)) :
    IsCompact (segment ℝ p q) := by
  have hseg : segment ℝ p q = (fun t : ℝ ↦ (1 - t) • p + t • q) '' Set.Icc (0 : ℝ) 1 := by
    ext z; constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨b, ⟨hb, by linarith⟩, by dsimp only; rw [show 1 - b = a by linarith]⟩
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
  rw [hseg]
  exact isCompact_Icc.image (by fun_prop)

/-- Closed `r`-thickening of a compact set is compact. -/
theorem isCompact_closedThickening {r : ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsCompact S) : IsCompact (closedThickening r S) := by
  have heq : closedThickening r S =
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 + p.2) ''
        (S ×ˢ Metric.closedBall 0 r) := by
    ext z; constructor
    · rintro ⟨y, hy, hd⟩
      refine ⟨(y, z - y), ⟨hy, ?_⟩, add_sub_cancel y z⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hd
    · rintro ⟨⟨y, w⟩, ⟨hy, hw⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  rw [heq]
  exact (hS.prod (isCompact_closedBall 0 r)).image (by fun_prop)

/-- The point set of a finite geometric tree is compact. -/
theorem isCompact_tree_pointSet {V : Type*} [Finite V] (T : GeometricTree V) :
    IsCompact T.pointSet := by
  have heq : T.pointSet = Set.range T.pos ∪
      ⋃ p ∈ {p : V × V | T.graph.Adj p.1 p.2}, segment ℝ (T.pos p.1) (T.pos p.2) := by
    ext x; rw [GeometricTree.mem_pointSet_iff]
    simp only [Set.mem_union, Set.mem_range, Set.mem_iUnion, Set.mem_ofPred_eq, Prod.exists,
      exists_prop]
  rw [heq]
  exact (Set.finite_range T.pos).isCompact.union
    ((Set.toFinite {p : V × V | T.graph.Adj p.1 p.2}).isCompact_biUnion fun p _ ↦
      isCompact_segment_fin2 (T.pos p.1) (T.pos p.2))

/-- The point set of a noncrossing geometric tree is preconnected. -/
theorem isPreconnected_tree_pointSet {V : Type*} {T : GeometricTree V}
    (hnc : T.IsNoncrossing) : IsPreconnected T.pointSet := by
  have hconn := ((GeometricTree.isNoncrossing_iff T).mp hnc).1.connected
  by_cases hne : Nonempty V
  · obtain ⟨v₀⟩ := hne
    have hreach_walk : ∀ {a b : V} (p : T.graph.Walk a b),
        T.pos b ∈ connectedComponentIn T.pointSet (T.pos a) := by
      intro a b p
      induction p with
      | nil => exact mem_connectedComponentIn (T.pos_mem_pointSet _)
      | @cons a c b hac q ih =>
        have hseg_sub : segment ℝ (T.pos a) (T.pos c) ⊆ T.pointSet :=
          T.segment_subset_pointSet hac
        have hc_in : T.pos c ∈ connectedComponentIn T.pointSet (T.pos a) :=
          (convex_segment (T.pos a) (T.pos c)).isPreconnected.subset_connectedComponentIn
            (left_mem_segment ℝ _ _) hseg_sub (right_mem_segment ℝ _ _)
        have hcomp_eq : connectedComponentIn T.pointSet (T.pos c) =
            connectedComponentIn T.pointSet (T.pos a) :=
          (connectedComponentIn_eq hc_in).symm
        exact hcomp_eq ▸ ih
    have hsub : T.pointSet ⊆ connectedComponentIn T.pointSet (T.pos v₀) := by
      intro z hz
      rw [GeometricTree.mem_pointSet_iff] at hz
      rcases hz with ⟨v, rfl⟩ | ⟨u, w, huw, hze⟩
      · exact hreach_walk (hconn v₀ v).some
      · have hu_in : T.pos u ∈ connectedComponentIn T.pointSet (T.pos v₀) :=
          hreach_walk (hconn v₀ u).some
        have hcomp_eq : connectedComponentIn T.pointSet (T.pos u) =
            connectedComponentIn T.pointSet (T.pos v₀) :=
          (connectedComponentIn_eq hu_in).symm
        rw [← hcomp_eq]
        exact (convex_segment (T.pos u) (T.pos w)).isPreconnected.subset_connectedComponentIn
          (left_mem_segment ℝ _ _) (T.segment_subset_pointSet huw) hze
    have heq : T.pointSet = connectedComponentIn T.pointSet (T.pos v₀) :=
      Subset.antisymm hsub (connectedComponentIn_subset _ _)
    rw [heq]
    exact isPreconnected_connectedComponentIn
  · have hemp : T.pointSet = ∅ := by
      ext z; simp only [Set.mem_empty_iff_false, iff_false]
      rw [GeometricTree.mem_pointSet_iff]
      rintro (⟨v, _⟩ | ⟨u, _, _, _⟩)
      · exact hne ⟨v⟩
      · exact hne ⟨u⟩
    rw [hemp]; exact isPreconnected_empty

private lemma exists_pos_dist_of_disjoint_segments
    {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hdisj : Disjoint (segment ℝ a b) (segment ℝ c d)) :
    ∃ δ > 0, ∀ x ∈ segment ℝ a b, ∀ y ∈ segment ℝ c d, δ ≤ ‖x - y‖ := by
  have hcomp : IsCompact (segment ℝ a b ×ˢ segment ℝ c d) :=
    (isCompact_segment_fin2 a b).prod (isCompact_segment_fin2 c d)
  have hne : (segment ℝ a b ×ˢ segment ℝ c d).Nonempty :=
    ⟨(a, c), left_mem_segment ℝ a b, left_mem_segment ℝ c d⟩
  have hcont : Continuous
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ‖p.1 - p.2‖) :=
    (continuous_fst.sub continuous_snd).norm
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hxy_ne : x₀ ≠ y₀ := fun hEq ↦ Set.disjoint_left.mp hdisj hx₀ (hEq ▸ hy₀)
  refine ⟨‖x₀ - y₀‖, norm_pos_iff.mpr (sub_ne_zero.mpr hxy_ne), fun x hx y hy ↦ ?_⟩
  exact isMinOn_iff.mp hmin (x, y) (Set.mk_mem_prod hx hy)

/-- Positive separation distance between all pairs of non-incident edges of a finite noncrossing
geometric tree. -/
theorem exists_nonincident_edge_sep {V : Type*} [Finite V]
    {T : GeometricTree V} (hnc : T.IsNoncrossing) :
    ∃ d > 0, ∀ e₁ ∈ T.graph.edgeSet, ∀ e₂ ∈ T.graph.edgeSet,
      (∀ v : V, ¬(v ∈ e₁ ∧ v ∈ e₂)) →
      ∀ x ∈ T.sym2Segment e₁, ∀ y ∈ T.sym2Segment e₂, d ≤ ‖x - y‖ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  let pairs : Finset (Sym2 V × Sym2 V) :=
    Finset.univ.filter fun p ↦
      p.1 ∈ T.graph.edgeSet ∧ p.2 ∈ T.graph.edgeSet ∧ ∀ v : V, ¬(v ∈ p.1 ∧ v ∈ p.2)
  have heach : ∀ p ∈ pairs, ∃ dp > 0,
      ∀ x ∈ T.sym2Segment p.1, ∀ y ∈ T.sym2Segment p.2, dp ≤ ‖x - y‖ := by
    intro ⟨e₁, e₂⟩ hp
    obtain ⟨he₁, he₂, hdisj⟩ := (Finset.mem_filter.mp hp).2
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        simp only [GeometricTree.sym2Segment_mk]
        have h1 : T.graph.Adj u₁ v₁ := (SimpleGraph.mem_edgeSet ..).mp he₁
        have h2 : T.graph.Adj u₂ v₂ := (SimpleGraph.mem_edgeSet ..).mp he₂
        have hne_e : s(u₁, v₁) ≠ s(u₂, v₂) := fun hEq ↦
          hdisj u₁ ⟨Sym2.mem_mk_left u₁ v₁, hEq ▸ Sym2.mem_mk_left u₁ v₁⟩
        have hseg_disj : Disjoint (segment ℝ (T.pos u₁) (T.pos v₁))
            (segment ℝ (T.pos u₂) (T.pos v₂)) := by
          rw [Set.disjoint_left]
          intro z hz1 hz2
          have hmem := (segmentsNoncrossing_iff ..).mp (hnc_raw.2.2 u₁ v₁ u₂ v₂ h1 h2 hne_e)
            ⟨hz1, hz2⟩
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem.1 with rfl | rfl <;> rcases hmem.2 with hEq | hEq
          · exact hdisj u₁ ⟨Sym2.mem_mk_left .., hnc_raw.2.1 hEq ▸ Sym2.mem_mk_left ..⟩
          · exact hdisj u₁ ⟨Sym2.mem_mk_left .., hnc_raw.2.1 hEq ▸ Sym2.mem_mk_right ..⟩
          · exact hdisj v₁ ⟨Sym2.mem_mk_right .., hnc_raw.2.1 hEq ▸ Sym2.mem_mk_left ..⟩
          · exact hdisj v₁ ⟨Sym2.mem_mk_right .., hnc_raw.2.1 hEq ▸ Sym2.mem_mk_right ..⟩
        exact exists_pos_dist_of_disjoint_segments hseg_disj
  by_cases hempty : pairs.Nonempty
  · choose f hf using heach
    let Sd : Finset ℝ := pairs.attach.image fun x ↦ f x.1 x.2
    have hSd_ne : Sd.Nonempty := by simpa [Sd] using hempty.attach
    let d : ℝ := Sd.min' hSd_ne
    have hd_pos : 0 < d := by
      obtain ⟨x, _, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem Sd hSd_ne)
      dsimp only [d]; rw [← hEq]; exact (hf x.1 x.2).1
    refine ⟨d, hd_pos, fun e₁ he₁ e₂ he₂ hdisj x hx y hy ↦ ?_⟩
    have hp : (e₁, e₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁, he₂, hdisj⟩
    have hle : d ≤ f (e₁, e₂) hp := Finset.min'_le Sd _ (Finset.mem_image.mpr
      ⟨⟨(e₁, e₂), hp⟩, Finset.mem_attach _ _, rfl⟩)
    exact hle.trans ((hf (e₁, e₂) hp).2 x hx y hy)
  · rw [Finset.not_nonempty_iff_eq_empty] at hempty
    refine ⟨1, zero_lt_one, fun e₁ he₁ e₂ he₂ hdisj ↦ ?_⟩
    have hp : (e₁, e₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁, he₂, hdisj⟩
    rw [hempty] at hp; exact (Finset.notMem_empty _ hp).elim

end ClosedThickening

/-! ### Simply-Connectedness of Small Tree Thickenings via Janiszewski's Theorem -/

section TreeFilledHull

/-- The complement of any compact convex subset `K ⊆ ℂ` is preconnected. -/
private lemma isPreconnected_compl_compact_convex {K : Set ℂ}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) : IsPreconnected Kᶜ := by
  by_cases hemp : K.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hemp
    obtain ⟨M, hM_pos, hK_bdd⟩ : ∃ M : ℝ, 0 < M ∧ K ⊆ Metric.ball (0 : ℂ) M := by
      obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_ball (0 : ℂ)
      exact ⟨max R 1, by positivity, hR.trans (Metric.ball_subset_ball (le_max_left R 1))⟩
    let Outer : Set ℂ := {w : ℂ | M < ‖w‖}
    have hOuter_sub : Outer ⊆ Kᶜ := fun w hw hwK ↦ by
      have hlt : ‖w‖ < M := by simpa [Metric.mem_ball, dist_eq_norm] using hK_bdd hwK
      linarith [show M < ‖w‖ from hw]
    have hOuter_conn : IsPreconnected Outer := by
      have heq : Outer = (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp (↑p.2 * Complex.I)) ''
          (Set.Ioi M ×ˢ Set.univ) := by
        ext w; constructor
        · intro hw
          refine ⟨(‖w‖, Complex.arg w), ⟨hw, trivial⟩, Complex.norm_mul_exp_arg_mul_I w⟩
        · rintro ⟨⟨r, θ⟩, ⟨hr, _⟩, rfl⟩
          change M < ‖(r : ℂ) * Complex.exp (↑θ * Complex.I)‖
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hM_pos.trans hr).le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hr
      rw [heq]
      exact ((convex_Ioi M).prod convex_univ).isPreconnected.image _ (by fun_prop)
    let w₀ : ℂ := ((M + 1 : ℝ) : ℂ)
    have hw₀_outer : w₀ ∈ Outer := by
      change M < ‖((M + 1 : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hsub : Kᶜ ⊆ connectedComponentIn Kᶜ w₀ := by
      intro z hz
      have hzx₀ : z ≠ x₀ := fun hEq ↦ hz (hEq ▸ hx₀)
      let ray : ℝ → ℂ := fun t ↦ z + t • (z - x₀)
      have hray_sub : ray '' Set.Ici (0 : ℝ) ⊆ Kᶜ := by
        rintro _ ⟨t, ht, rfl⟩ hmem
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · exact hz (by simpa [ray] using hmem)
        · have h1t : 0 < 1 + t := by linarith
          have hz_eq : z = (t / (1 + t)) • x₀ + (1 / (1 + t)) • ray t := by
            dsimp only [ray]
            have h1 : t / (1 + t) + 1 / (1 + t) = 1 := by field_simp [h1t.ne']; ring
            have h2 : (1 / (1 + t)) * t = t / (1 + t) := by ring
            rw [smul_add, smul_smul, h2, smul_sub]
            have h3 : (t / (1 + t)) • x₀ + ((1 / (1 + t)) • z +
                ((t / (1 + t)) • z - (t / (1 + t)) • x₀)) =
                (t / (1 + t) + 1 / (1 + t)) • z := by module
            rw [h3, h1, one_smul]
          exact hz (hz_eq ▸ hK_conv hx₀ hmem (div_nonneg ht_pos.le h1t.le)
            (div_nonneg zero_le_one h1t.le) (by field_simp [h1t.ne']; ring))
      have hray_conn : IsPreconnected (ray '' Set.Ici (0 : ℝ)) :=
        (convex_Ici (0 : ℝ)).isPreconnected.image _ (by fun_prop)
      have hnorm_pos : 0 < ‖z - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx₀)
      let t₁ : ℝ := (M + 1 + ‖z‖) / ‖z - x₀‖
      have ht₁_nonneg : 0 ≤ t₁ := div_nonneg (by linarith [norm_nonneg z]) hnorm_pos.le
      have ht₁_outer : ray t₁ ∈ Outer := by
        change M < ‖z + t₁ • (z - x₀)‖
        have h1 : ‖t₁ • (z - x₀)‖ - ‖-z‖ ≤ ‖t₁ • (z - x₀) - (-z)‖ := norm_sub_norm_le _ _
        rw [norm_neg, sub_neg_eq_add] at h1
        have h2 : ‖t₁ • (z - x₀)‖ = M + 1 + ‖z‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht₁_nonneg]
          dsimp only [t₁]; exact div_mul_cancel₀ _ hnorm_pos.ne'
        rw [add_comm z]
        linarith
      have hunion_conn : IsPreconnected (Outer ∪ ray '' Set.Ici (0 : ℝ)) :=
        hOuter_conn.union' ⟨ray t₁, ht₁_outer, t₁, ht₁_nonneg, rfl⟩ hray_conn
      exact hunion_conn.subset_connectedComponentIn (Or.inl hw₀_outer)
        (Set.union_subset hOuter_sub hray_sub) (Or.inr ⟨0, le_rfl, by simp [ray]⟩)
    have heq : Kᶜ = connectedComponentIn Kᶜ w₀ :=
      Subset.antisymm hsub (connectedComponentIn_subset _ _)
    rw [heq]
    exact isPreconnected_connectedComponentIn
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.compl_empty]
    exact isPreconnected_univ

/-- Deleting a leaf vertex `v` from a tree leaves an induced tree on `{x : V // x ≠ v}`. -/
private lemma isTree_induce_ne_leaf {V : Type*} {G : SimpleGraph V}
    (hT : G.IsTree) {v w : V} (hvw : G.Adj v w) (hdeg : ∀ u, G.Adj v u → u = w) :
    (G.induce {x : V | x ≠ v}).IsTree := by
  have : Nonempty {x : V // x ≠ v} := ⟨⟨w, hvw.ne'⟩⟩
  refine ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩, hT.isAcyclic.induce _⟩
  classical
  let p := (hT.connected a b).some.toPath
  have hv_not : v ∉ p.1.support := by
    intro hv
    obtain ⟨p₁, p₂, _, _, happ⟩ := p.2.mem_support_iff_exists_append.mp hv
    have hp1_ne : ¬ p₁.Nil := by rintro ⟨⟩; exact ha rfl
    have hp2_ne : ¬ p₂.Nil := by rintro ⟨⟩; exact hb rfl
    have hpen : p₁.penultimate = w := hdeg _ (p₁.adj_penultimate hp1_ne).symm
    have hsnd : p₂.snd = w := hdeg _ (p₂.adj_snd hp2_ne)
    have hpen_mem : w ∈ p₁.support.dropLast :=
      hpen ▸ p₁.penultimate_mem_dropLast_support hp1_ne
    have hsnd_mem : w ∈ p₂.support.tail := by
      rw [← hsnd]
      cases p₂ with
      | nil => exact (hp2_ne .nil).elim
      | cons _ _ => simp [SimpleGraph.Walk.snd]
    have hnd := p.2.support_nodup
    rw [happ, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
    exact hnd.2.2 w (List.dropLast_subset _ hpen_mem) w hsnd_mem rfl
  have liftWalk : ∀ {x y : V} (q : G.Walk x y), v ∉ q.support →
      (hx : x ≠ v) → (hy : y ≠ v) →
      (G.induce {z : V | z ≠ v}).Walk ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y q
    induction q with
    | nil => intro _ _ _; exact .nil
    | @cons x z y hxz q ih =>
      intro hnot hx hy
      have hz : z ≠ v := fun hEq ↦ hnot (by
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ (hEq ▸ q.start_mem_support))
      have hnot' : v ∉ q.support := fun hm ↦ hnot (by
        rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hm)
      exact SimpleGraph.Walk.cons (show (G.induce {z : V | z ≠ v}).Adj ⟨x, hx⟩ ⟨z, hz⟩ from hxz)
        (ih hnot' hz hy)
  exact ⟨liftWalk p.1 hv_not ha hb⟩

/-- Complement of a small closed thickening of a finite noncrossing geometric tree is
preconnected in `ℂ`. -/
private lemma isPreconnected_compl_closedThickening_tree.{u} :
    ∀ (n : ℕ) {V : Type u} [Fintype V] {T : GeometricTree V},
      Fintype.card V = n → T.IsNoncrossing → ∀ {r : ℝ}, 0 < r →
      (∀ e₁ ∈ T.graph.edgeSet, ∀ e₂ ∈ T.graph.edgeSet,
        (∀ v : V, ¬(v ∈ e₁ ∧ v ∈ e₂)) →
        ∀ x ∈ T.sym2Segment e₁, ∀ y ∈ T.sym2Segment e₂, 2 * r < ‖x - y‖) →
      IsPreconnected (planeToComplex '' closedThickening r T.pointSet)ᶜ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ T hcard hnc r hr hsep
    classical
    have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
    by_cases hn0 : n = 0
    · subst hn0
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
      have hemp : T.pointSet = ∅ := by
        ext z; simp only [Set.mem_empty_iff_false, iff_false]
        rw [GeometricTree.mem_pointSet_iff]
        rintro (⟨v, _⟩ | ⟨u, _, _, _⟩)
        · exact IsEmpty.false v
        · exact IsEmpty.false u
      have hth : closedThickening r T.pointSet = ∅ := by
        ext z; simp [mem_closedThickening_iff, hemp]
      rw [hth, Set.image_empty, Set.compl_empty]
      exact isPreconnected_univ
    · by_cases hn1 : n = 1
      · subst hn1
        obtain ⟨v₀, hv₀_uniq⟩ := Fintype.card_eq_one_iff.mp hcard
        have hpts : T.pointSet = {T.pos v₀} := by
          ext z; rw [GeometricTree.mem_pointSet_iff]
          simp only [Set.mem_singleton_iff]
          constructor
          · rintro (⟨v, rfl⟩ | ⟨u, w, huw, _⟩)
            · rw [hv₀_uniq v]
            · exact (huw.ne ((hv₀_uniq u).trans (hv₀_uniq w).symm)).elim
          · rintro rfl; exact Or.inl ⟨v₀, rfl⟩
        have hcomp : IsCompact (planeToComplex '' closedThickening r T.pointSet) :=
          (isCompact_closedThickening (isCompact_tree_pointSet T)).image
            planeToComplex.continuous
        have hconv : Convex ℝ (planeToComplex '' closedThickening r T.pointSet) := by
          rw [hpts]
          exact (convex_closedThickening (convex_singleton (T.pos v₀))).linear_image
            planeToComplex.toLinearMap
        exact isPreconnected_compl_compact_convex hcomp hconv
      · -- `n ≥ 2`: peel a leaf `v` with unique neighbor `w` and apply `TauCeti.janiszewski`!
        have hn2 : 2 ≤ Fintype.card V := by omega
        obtain ⟨v, w, hvw, hv_uniq⟩ := exists_leaf_of_isTree hnc_raw.1 hn2
        let V' := {x : V // x ≠ v}
        let T' : GeometricTree V' :=
          { graph := T.graph.induce {x : V | x ≠ v}
            pos := fun x ↦ T.pos x.1 }
        have hcard' : Fintype.card V' = n - 1 := by
          have h1 := Fintype.card_subtype_compl (fun x : V ↦ x = v)
          simp only [Fintype.card_unique] at h1
          change Fintype.card V' = Fintype.card V - 1 at h1
          omega
        have hnc' : T'.IsNoncrossing := (GeometricTree.isNoncrossing_iff T').mpr
          ⟨isTree_induce_ne_leaf hnc_raw.1 hvw hv_uniq,
            fun x y hEq ↦ Subtype.ext (hnc_raw.2.1 hEq),
            fun u₁ v₁ u₂ v₂ h1 h2 hne ↦
              hnc_raw.2.2 u₁.1 v₁.1 u₂.1 v₂.1 h1 h2 (fun hEq ↦ hne (by
                rcases Sym2.eq_iff.mp hEq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
                · rw [Subtype.ext h1', Subtype.ext h2']
                · rw [Subtype.ext h1', Subtype.ext h2', Sym2.eq_swap]))⟩
        have hsep' : ∀ e₁ ∈ T'.graph.edgeSet, ∀ e₂ ∈ T'.graph.edgeSet,
            (∀ x : V', ¬(x ∈ e₁ ∧ x ∈ e₂)) →
            ∀ x ∈ T'.sym2Segment e₁, ∀ y ∈ T'.sym2Segment e₂, 2 * r < ‖x - y‖ := by
          intro e₁ he₁ e₂ he₂ hdisj
          induction e₁ using Sym2.ind with
          | _ u₁ v₁ =>
            induction e₂ using Sym2.ind with
            | _ u₂ v₂ =>
              simp only [GeometricTree.sym2Segment_mk]
              have h1 : s(u₁.1, v₁.1) ∈ T.graph.edgeSet := (SimpleGraph.mem_edgeSet ..).mp he₁
              have h2 : s(u₂.1, v₂.1) ∈ T.graph.edgeSet := (SimpleGraph.mem_edgeSet ..).mp he₂
              have hdisj' : ∀ z : V, ¬(z ∈ s(u₁.1, v₁.1) ∧ z ∈ s(u₂.1, v₂.1)) := by
                intro z ⟨hz1, hz2⟩
                have hzv : z ≠ v := by
                  rcases Sym2.mem_iff.mp hz1 with rfl | rfl
                  · exact u₁.2
                  · exact v₁.2
                refine hdisj ⟨z, hzv⟩ ⟨?_, ?_⟩
                · rcases Sym2.mem_iff.mp hz1 with hEq | hEq
                  · have hu : (⟨z, hzv⟩ : V') = u₁ := Subtype.ext hEq
                    exact hu ▸ Sym2.mem_mk_left u₁ v₁
                  · have hv : (⟨z, hzv⟩ : V') = v₁ := Subtype.ext hEq
                    exact hv ▸ Sym2.mem_mk_right u₁ v₁
                · rcases Sym2.mem_iff.mp hz2 with hEq | hEq
                  · have hu : (⟨z, hzv⟩ : V') = u₂ := Subtype.ext hEq
                    exact hu ▸ Sym2.mem_mk_left u₂ v₂
                  · have hv : (⟨z, hzv⟩ : V') = v₂ := Subtype.ext hEq
                    exact hv ▸ Sym2.mem_mk_right u₂ v₂
              simpa [GeometricTree.sym2Segment_mk, T'] using hsep _ h1 _ h2 hdisj'
        have hpts_eq : T.pointSet = T'.pointSet ∪ segment ℝ (T.pos v) (T.pos w) := by
          ext z
          simp only [Set.mem_union, GeometricTree.mem_pointSet_iff]
          constructor
          · rintro (⟨x, rfl⟩ | ⟨a, b, hab, hze⟩)
            · by_cases hxv : x = v
              · exact Or.inr (hxv ▸ left_mem_segment ℝ _ _)
              · exact Or.inl (Or.inl ⟨⟨x, hxv⟩, rfl⟩)
            · by_cases hav : a = v
              · subst hav
                have hbw := hv_uniq b hab
                subst hbw; exact Or.inr hze
              · by_cases hbv : b = v
                · subst hbv
                  have haw := hv_uniq a hab.symm
                  subst haw; rw [segment_symm] at hze; exact Or.inr hze
                · exact Or.inl (Or.inr ⟨⟨a, hav⟩, ⟨b, hbv⟩, hab, hze⟩)
          · rintro ((⟨x, rfl⟩ | ⟨a, b, hab, hze⟩) | hze)
            · exact Or.inl ⟨x.1, rfl⟩
            · exact Or.inr ⟨a.1, b.1, hab, hze⟩
            · exact Or.inr ⟨v, w, hvw, hze⟩
        let S : Set ℂ := planeToComplex '' closedThickening r T'.pointSet
        let L : Set ℂ := planeToComplex '' closedThickening r (segment ℝ (T.pos v) (T.pos w))
        have hunion_eq : planeToComplex '' closedThickening r T.pointSet = S ∪ L := by
          rw [hpts_eq, closedThickening_union, Set.image_union]
        rw [hunion_eq]
        have hS_comp : IsCompact S :=
          (isCompact_closedThickening (isCompact_tree_pointSet T')).image planeToComplex.continuous
        have hL_comp : IsCompact L :=
          (isCompact_closedThickening (isCompact_segment_fin2 _ _)).image planeToComplex.continuous
        have hS_conn : IsPreconnected Sᶜ := ih (n - 1) (by omega) hcard' hnc' hr hsep'
        have hL_conn : IsPreconnected Lᶜ := isPreconnected_compl_compact_convex hL_comp
          ((convex_closedThickening (convex_segment _ _)).linear_image planeToComplex.toLinearMap)
        -- Show `S ∩ L` is preconnected (star-shaped around `planeToComplex (T.pos w)`).
        have hSL_conn : IsPreconnected (S ∩ L) := by
          rw [← Set.image_inter planeToComplex.injective]
          refine IsPreconnected.image ?_ _ planeToComplex.continuous.continuousOn
          let I : Set (EuclideanSpace ℝ (Fin 2)) :=
            closedThickening r T'.pointSet ∩ closedThickening r (segment ℝ (T.pos v) (T.pos w))
          let pieces : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
            {Metric.closedBall (T.pos w) r ∩ closedThickening r (segment ℝ (T.pos v) (T.pos w))} ∪
            (fun u : V ↦ closedThickening r (segment ℝ (T.pos w) (T.pos u)) ∩
              closedThickening r (segment ℝ (T.pos v) (T.pos w))) ''
                {u : V | u ≠ v ∧ T.graph.Adj w u}
          have hw_in_all : ∀ A ∈ pieces, T.pos w ∈ A := by
            rintro A (rfl | ⟨u, _, rfl⟩)
            · exact ⟨Metric.mem_closedBall_self hr.le,
                subset_closedThickening hr.le _ (right_mem_segment ℝ _ _)⟩
            · exact ⟨subset_closedThickening hr.le _ (left_mem_segment ℝ _ _),
                subset_closedThickening hr.le _ (right_mem_segment ℝ _ _)⟩
          have hall_conn : ∀ A ∈ pieces, IsPreconnected A := by
            rintro A (rfl | ⟨u, _, rfl⟩)
            · exact ((convex_closedBall (T.pos w) r).inter
                (convex_closedThickening (convex_segment _ _))).isPreconnected
            · exact ((convex_closedThickening (convex_segment _ _)).inter
                (convex_closedThickening (convex_segment _ _))).isPreconnected
          have hI_eq : I = ⋃₀ pieces := by
            apply Subset.antisymm
            · rintro z ⟨⟨y, hyT', hzy⟩, hzL⟩
              obtain ⟨y', hy'L, hzy'⟩ := hzL
              rw [GeometricTree.mem_pointSet_iff] at hyT'
              rcases hyT' with ⟨x, rfl⟩ | ⟨a, b, hab, hye⟩
              · by_cases hxw : x.1 = w
                · refine Set.mem_sUnion.mpr ⟨_, Or.inl rfl, ?_, ⟨y', hy'L, hzy'⟩⟩
                  simpa [Metric.mem_closedBall, dist_eq_norm, T', hxw] using hzy
                · have hconn' := ((GeometricTree.isNoncrossing_iff T').mp hnc').1.connected
                  obtain ⟨u, hxu⟩ : ∃ u : V', T'.graph.Adj x u := by
                    cases p : (hconn' x ⟨w, hvw.ne'⟩).some with
                    | nil => exact (hxw rfl).elim
                    | cons h1 _ => exact ⟨_, h1⟩
                  by_cases huw : u.1 = w
                  · refine Set.mem_sUnion.mpr ⟨_, Or.inr ⟨x.1, ⟨x.2, huw ▸ hxu.symm⟩, rfl⟩,
                      ?_, ⟨y', hy'L, hzy'⟩⟩
                    exact ⟨T.pos x.1, right_mem_segment ℝ _ _, hzy⟩
                  · exfalso
                    have hdisj : ∀ q : V, ¬(q ∈ s(v, w) ∧ q ∈ s(x.1, u.1)) := by
                      intro q ⟨hq1, hq2⟩
                      rcases Sym2.mem_iff.mp hq1 with rfl | rfl
                      · rcases Sym2.mem_iff.mp hq2 with hEq | hEq
                        · exact x.2 hEq.symm
                        · exact u.2 hEq.symm
                      · rcases Sym2.mem_iff.mp hq2 with hEq | hEq
                        · exact hxw hEq.symm
                        · exact huw hEq.symm
                    have hgt := hsep s(v, w) ((SimpleGraph.mem_edgeSet ..).mpr hvw)
                      s(x.1, u.1) ((SimpleGraph.mem_edgeSet ..).mpr hxu) hdisj
                      y' (by simpa [GeometricTree.sym2Segment_mk] using hy'L)
                      (T.pos x.1) (by simpa [GeometricTree.sym2Segment_mk] using
                        left_mem_segment ℝ (T.pos x.1) (T.pos u.1))
                    have htri : ‖y' - T.pos x.1‖ ≤ ‖z - y'‖ + ‖z - T.pos x.1‖ := by
                      have : y' - T.pos x.1 = (z - T.pos x.1) - (z - y') := by abel
                      rw [this]; linarith [norm_sub_le (z - T.pos x.1) (z - y')]
                    linarith
              · by_cases haw : a.1 = w
                · refine Set.mem_sUnion.mpr ⟨_, Or.inr ⟨b.1, ⟨b.2, haw ▸ hab⟩, rfl⟩,
                    ⟨y, haw ▸ hye, hzy⟩, ⟨y', hy'L, hzy'⟩⟩
                · by_cases hbw : b.1 = w
                  · refine Set.mem_sUnion.mpr ⟨_, Or.inr ⟨a.1, ⟨a.2, hbw ▸ hab.symm⟩, rfl⟩,
                      ⟨y, ?_, hzy⟩, ⟨y', hy'L, hzy'⟩⟩
                    rw [segment_symm]; exact hbw ▸ hye
                  · exfalso
                    have hdisj : ∀ q : V, ¬(q ∈ s(v, w) ∧ q ∈ s(a.1, b.1)) := by
                      intro q ⟨hq1, hq2⟩
                      rcases Sym2.mem_iff.mp hq1 with rfl | rfl
                      · rcases Sym2.mem_iff.mp hq2 with hEq | hEq
                        · exact a.2 hEq.symm
                        · exact b.2 hEq.symm
                      · rcases Sym2.mem_iff.mp hq2 with hEq | hEq
                        · exact haw hEq.symm
                        · exact hbw hEq.symm
                    have hgt := hsep s(v, w) ((SimpleGraph.mem_edgeSet ..).mpr hvw)
                      s(a.1, b.1) ((SimpleGraph.mem_edgeSet ..).mpr hab) hdisj
                      y' (by simpa [GeometricTree.sym2Segment_mk] using hy'L)
                      y (by simpa [GeometricTree.sym2Segment_mk] using hye)
                    have htri : ‖y' - y‖ ≤ ‖z - y'‖ + ‖z - y‖ := by
                      have : y' - y = (z - y) - (z - y') := by abel
                      rw [this]; linarith [norm_sub_le (z - y) (z - y')]
                    linarith
            · rintro z ⟨A, hA, hzA⟩
              rcases hA with rfl | ⟨u, ⟨huv, hwu⟩, rfl⟩
              · refine ⟨⟨T.pos w, T'.pos_mem_pointSet ⟨w, hvw.ne'⟩, ?_⟩, hzA.2⟩
                simpa [Metric.mem_closedBall, dist_eq_norm] using hzA.1
              · refine ⟨closedThickening_mono le_rfl ?_ hzA.1, hzA.2⟩
                exact T'.segment_subset_pointSet (u := ⟨w, hvw.ne'⟩) (v := ⟨u, huv⟩) hwu
          change IsPreconnected I
          rw [hI_eq]
          exact isPreconnected_sUnion (T.pos w) pieces hw_in_all hall_conn
        by_cases hne_c : (S ∪ L)ᶜ.Nonempty
        · obtain ⟨a₀, ha₀⟩ := hne_c
          have hsub : (S ∪ L)ᶜ ⊆ connectedComponentIn (S ∪ L)ᶜ a₀ := by
            intro b hb
            have haS : a₀ ∈ Sᶜ := fun h ↦ ha₀ (Or.inl h)
            have haL : a₀ ∈ Lᶜ := fun h ↦ ha₀ (Or.inr h)
            have hbS : b ∈ Sᶜ := fun h ↦ hb (Or.inl h)
            have hbL : b ∈ Lᶜ := fun h ↦ hb (Or.inr h)
            exact TauCeti.janiszewski hS_comp.isClosed hL_comp.isClosed
              hS_comp.isBounded hL_comp.isBounded hSL_conn
              (hS_conn.subset_connectedComponentIn haS Subset.rfl hbS)
              (hL_conn.subset_connectedComponentIn haL Subset.rfl hbL)
          have heq : (S ∪ L)ᶜ = connectedComponentIn (S ∪ L)ᶜ a₀ :=
            Subset.antisymm hsub (connectedComponentIn_subset _ _)
          rw [heq]; exact isPreconnected_connectedComponentIn
        · rw [Set.not_nonempty_iff_eq_empty] at hne_c
          rw [hne_c]; exact isPreconnected_empty

/-- For a finite noncrossing geometric tree `T` and any `r > 0` with `2 * r` strictly less than the
distance between every pair of non-incident edges of `T`, `closedThickening r T.pointSet` equals
its own `TauCeti.filledHull`. -/
theorem filledHull_closedThickening_tree_eq_self.{u} {V : Type u} [Finite V]
    {T : GeometricTree V} (hnc : T.IsNoncrossing) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ e₁ ∈ T.graph.edgeSet, ∀ e₂ ∈ T.graph.edgeSet,
      (∀ v : V, ¬(v ∈ e₁ ∧ v ∈ e₂)) →
      ∀ x ∈ T.sym2Segment e₁, ∀ y ∈ T.sym2Segment e₂, 2 * r < ‖x - y‖) :
    TauCeti.filledHull (closedThickening r T.pointSet) = closedThickening r T.pointSet := by
  have : Fintype V := Fintype.ofFinite V
  have hcomp : IsCompact (planeToComplex '' closedThickening r T.pointSet) :=
    (isCompact_closedThickening (isCompact_tree_pointSet T)).image planeToComplex.continuous
  have hconn : IsPreconnected (planeToComplex '' closedThickening r T.pointSet)ᶜ :=
    isPreconnected_compl_closedThickening_tree (Fintype.card V) rfl hnc hr hsep
  have hunbdd : ¬ Bornology.IsBounded (planeToComplex '' closedThickening r T.pointSet)ᶜ := by
    intro hb
    obtain ⟨R₁, hR₁⟩ := hcomp.isBounded.subset_ball (0 : ℂ)
    obtain ⟨R₂, hR₂⟩ := hb.subset_ball (0 : ℂ)
    let M : ℝ := max (max R₁ R₂) 0 + 1
    let w : ℂ := (M : ℂ)
    have hw_norm : ‖w‖ = M := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnot1 : w ∉ planeToComplex '' closedThickening r T.pointSet := fun hm ↦ by
      have hlt : ‖w‖ < R₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hR₁ hm
      linarith [le_max_left R₁ R₂, le_max_left (max R₁ R₂) 0]
    have hlt2 : ‖w‖ < R₂ := by simpa [Metric.mem_ball, dist_eq_norm] using hR₂ hnot1
    linarith [le_max_right R₁ R₂, le_max_left (max R₁ R₂) 0]
  have hC := TauCeti.filledHull_eq_self hconn hunbdd
  rw [← image_planeToComplex_filledHull] at hC
  exact planeToComplex.injective.image_injective hC

end TreeFilledHull

/-! ### Lebesgue Volume Bound for Small Tree Thickenings -/

section VolumeBound

/-- Lebesgue area of the closed `r`-thickening of a single segment `segment ℝ p q` is at most
`(⌈‖q - p‖ / r⌉₊ + 2) * (4 * π * r ^ 2)`. -/
theorem volume_closedThickening_segment_le (p q : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) :
    volume (closedThickening r (segment ℝ p q)) ≤
      ENNReal.ofReal (((⌈‖q - p‖ / r⌉₊ + 2 : ℕ) : ℝ) * (4 * π * r ^ 2)) := by
  let N : ℕ := ⌈‖q - p‖ / r⌉₊ + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hstep : ‖q - p‖ / N ≤ r := by
    rw [div_le_iff₀ hN_pos]
    have h1 : ‖q - p‖ / r ≤ ⌈‖q - p‖ / r⌉₊ := Nat.le_ceil _
    have h2 : ‖q - p‖ ≤ (⌈‖q - p‖ / r⌉₊ : ℝ) * r := (div_le_iff₀ hr).mp h1
    have h3 : (⌈‖q - p‖ / r⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ _
    nlinarith
  let center : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    (1 - (k : ℝ) / N) • p + ((k : ℝ) / N) • q
  have hcov : closedThickening r (segment ℝ p q) ⊆
      ⋃ k ∈ Finset.range (N + 1), Metric.closedBall (center k) (2 * r) := by
    rintro z ⟨y, ⟨a, b, ha, hb, hab, rfl⟩, hzy⟩
    let k : ℕ := ⌊b * (N : ℝ)⌋₊
    have hb1 : b ≤ 1 := by linarith
    have hk_le : k ≤ N := by
      have h1 : b * (N : ℝ) ≤ N := by nlinarith
      exact Nat.floor_le_of_le (by exact_mod_cast h1)
    have hk_mem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    refine Set.mem_biUnion hk_mem ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff_b : |b - (k : ℝ) / N| ≤ 1 / N := by
      have hlo : (k : ℝ) ≤ b * N := Nat.floor_le (mul_nonneg hb hN_pos.le)
      have hhi : b * N < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [abs_le]
      constructor
      · rw [le_sub_iff_add_le]
        have : (k : ℝ) / N - 1 / N ≤ b := by
          rw [← sub_div, div_le_iff₀ hN_pos]; linarith
        linarith
      · rw [sub_le_iff_le_add]
        have : b ≤ (k : ℝ) / N + 1 / N := by
          rw [← add_div, le_div_iff₀ hN_pos]; linarith
        linarith
    have hyc : (a • p + b • q) - center k = (b - (k : ℝ) / N) • (q - p) := by
      dsimp only [center]
      rw [show a = 1 - b by linarith]; module
    have hdist_yc : ‖(a • p + b • q) - center k‖ ≤ r := by
      rw [hyc, norm_smul, Real.norm_eq_abs]
      calc |b - (k : ℝ) / N| * ‖q - p‖
          ≤ (1 / N) * ‖q - p‖ := mul_le_mul_of_nonneg_right hdiff_b (norm_nonneg _)
        _ = ‖q - p‖ / N := by ring
        _ ≤ r := hstep
    calc ‖z - center k‖
        = ‖(z - (a • p + b • q)) + ((a • p + b • q) - center k)‖ := by abel_nf
      _ ≤ ‖z - (a • p + b • q)‖ + ‖(a • p + b • q) - center k‖ := norm_add_le _ _
      _ ≤ r + r := add_le_add hzy hdist_yc
      _ = 2 * r := by ring
  calc volume (closedThickening r (segment ℝ p q))
      ≤ volume (⋃ k ∈ Finset.range (N + 1), Metric.closedBall (center k) (2 * r)) :=
        measure_mono hcov
    _ ≤ ∑ k ∈ Finset.range (N + 1), volume (Metric.closedBall (center k) (2 * r)) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _k ∈ Finset.range (N + 1), ENNReal.ofReal (4 * π * r ^ 2) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ = ((N + 1 : ℕ) : ENNReal) * ENNReal.ofReal (4 * π * r ^ 2) := by
        simp [Finset.sum_const, Finset.card_range]
    _ = ENNReal.ofReal (((⌈‖q - p‖ / r⌉₊ + 2 : ℕ) : ℝ) * (4 * π * r ^ 2)) := by
        rw [← ENNReal.ofReal_natCast (N + 1), ← ENNReal.ofReal_mul (by positivity)]

/-- For any finite geometric tree `T` and any target area `ε > 0`, there exists `r₀ > 0` such that
every closed `r`-thickening of `T.pointSet` with `0 < r ≤ r₀` has Lebesgue area at most `ε`. -/
theorem exists_closedThickening_volume_le {V : Type*} [Finite V]
    (T : GeometricTree V) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      volume.real (closedThickening r T.pointSet) ≤ ε := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let E : Finset (Sym2 V) := Finset.univ.filter (· ∈ T.graph.edgeSet)
  let edgeLen : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ ‖T.pos v - T.pos u‖,
    fun u v ↦ norm_sub_rev (T.pos v) (T.pos u)⟩
  let L_tot : ℝ := ∑ e ∈ E, edgeLen e
  have hL_nonneg : 0 ≤ L_tot := Finset.sum_nonneg fun e _ ↦ by
    induction e using Sym2.ind with
    | _ u v => exact norm_nonneg (T.pos v - T.pos u)
  let C : ℝ := 4 * π * L_tot + 12 * π * (E.card : ℝ) + π * (Fintype.card V : ℝ) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hC_pos), fun r hr hr_le ↦ ?_⟩
  have hr1 : r ≤ 1 := hr_le.trans (min_le_left _ _)
  have hrC : r * C ≤ ε := by
    have h1 : r ≤ ε / C := hr_le.trans (min_le_right _ _)
    exact (le_div_iff₀ hC_pos).mp h1
  have hcov : closedThickening r T.pointSet ⊆
      (⋃ v ∈ (Finset.univ : Finset V), Metric.closedBall (T.pos v) r) ∪
      (⋃ e ∈ E, closedThickening r (T.sym2Segment e)) := by
    rintro z ⟨y, hy, hzy⟩
    rw [GeometricTree.mem_pointSet_iff] at hy
    rcases hy with ⟨v, rfl⟩ | ⟨u, w, huw, hye⟩
    · refine Or.inl (Set.mem_biUnion (Finset.mem_univ v) ?_)
      simpa [Metric.mem_closedBall, dist_eq_norm] using hzy
    · refine Or.inr (Set.mem_biUnion
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.mem_edgeSet ..).mpr huw⟩) ?_)
      exact ⟨y, by simpa [GeometricTree.sym2Segment_mk] using hye, hzy⟩
  have hvol_le : volume (closedThickening r T.pointSet) ≤ ENNReal.ofReal (r * C) := by
    have hV_vol : volume (⋃ v ∈ (Finset.univ : Finset V), Metric.closedBall (T.pos v) r) ≤
        ENNReal.ofReal ((Fintype.card V : ℝ) * (π * r ^ 2)) := by
      calc volume (⋃ v ∈ (Finset.univ : Finset V), Metric.closedBall (T.pos v) r)
          ≤ ∑ v ∈ (Finset.univ : Finset V), volume (Metric.closedBall (T.pos v) r) :=
            measure_biUnion_finset_le _ _
        _ = ∑ _v ∈ (Finset.univ : Finset V), ENNReal.ofReal (π * r ^ 2) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hr.le,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
        _ = ENNReal.ofReal ((Fintype.card V : ℝ) * (π * r ^ 2)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    have hE_vol : volume (⋃ e ∈ E, closedThickening r (T.sym2Segment e)) ≤
        ENNReal.ofReal (4 * π * L_tot * r + 12 * π * (E.card : ℝ) * r ^ 2) := by
      have heach : ∀ e ∈ E, volume (closedThickening r (T.sym2Segment e)) ≤
          ENNReal.ofReal ((edgeLen e / r + 3) * (4 * π * r ^ 2)) := by
        intro e _
        induction e using Sym2.ind with
        | _ u v =>
          rw [GeometricTree.sym2Segment_mk]
          refine (volume_closedThickening_segment_le (T.pos u) (T.pos v) hr).trans ?_
          apply ENNReal.ofReal_le_ofReal
          have hceil : (⌈‖T.pos v - T.pos u‖ / r⌉₊ : ℝ) ≤ ‖T.pos v - T.pos u‖ / r + 1 :=
            (Nat.ceil_lt_add_one (div_nonneg (norm_nonneg _) hr.le)).le
          have hlen : edgeLen s(u, v) = ‖T.pos v - T.pos u‖ := rfl
          rw [hlen]; push_cast
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc volume (⋃ e ∈ E, closedThickening r (T.sym2Segment e))
          ≤ ∑ e ∈ E, volume (closedThickening r (T.sym2Segment e)) := measure_biUnion_finset_le _ _
        _ ≤ ∑ e ∈ E, ENNReal.ofReal ((edgeLen e / r + 3) * (4 * π * r ^ 2)) :=
            Finset.sum_le_sum heach
        _ = ENNReal.ofReal (∑ e ∈ E, (edgeLen e / r + 3) * (4 * π * r ^ 2)) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro e _; induction e using Sym2.ind with
            | _ u v =>
              have : 0 ≤ edgeLen s(u, v) := norm_nonneg (T.pos v - T.pos u)
              positivity
        _ = ENNReal.ofReal (4 * π * L_tot * r + 12 * π * (E.card : ℝ) * r ^ 2) := by
            congr 1
            have hterm : ∀ e ∈ E,
                (edgeLen e / r + 3) * (4 * π * r ^ 2) =
                  edgeLen e * (4 * π * r) + 12 * π * r ^ 2 := fun e _ ↦ by
              field_simp [hr.ne']; ring
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
              Finset.sum_const, nsmul_eq_mul]
            dsimp only [L_tot]; ring
    calc volume (closedThickening r T.pointSet)
        ≤ volume ((⋃ v ∈ (Finset.univ : Finset V), Metric.closedBall (T.pos v) r) ∪
            (⋃ e ∈ E, closedThickening r (T.sym2Segment e))) := measure_mono hcov
      _ ≤ volume (⋃ v ∈ (Finset.univ : Finset V), Metric.closedBall (T.pos v) r) +
          volume (⋃ e ∈ E, closedThickening r (T.sym2Segment e)) := measure_union_le _ _
      _ ≤ ENNReal.ofReal ((Fintype.card V : ℝ) * (π * r ^ 2)) +
          ENNReal.ofReal (4 * π * L_tot * r + 12 * π * (E.card : ℝ) * r ^ 2) :=
          add_le_add hV_vol hE_vol
      _ = ENNReal.ofReal ((Fintype.card V : ℝ) * (π * r ^ 2) +
          (4 * π * L_tot * r + 12 * π * (E.card : ℝ) * r ^ 2)) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (r * C) := by
          apply ENNReal.ofReal_le_ofReal
          have hr_sq : r ^ 2 ≤ r := by nlinarith
          have hV_le : (Fintype.card V : ℝ) * (π * r ^ 2) ≤
              (Fintype.card V : ℝ) * (π * r) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_sq Real.pi_pos.le)
              (Nat.cast_nonneg _)
          have hE_le : 12 * π * (E.card : ℝ) * r ^ 2 ≤ 12 * π * (E.card : ℝ) * r :=
            mul_le_mul_of_nonneg_left hr_sq (by positivity)
          dsimp only [C]; linarith
  rw [Measure.real]
  calc (volume (closedThickening r T.pointSet)).toReal
      ≤ (ENNReal.ofReal (r * C)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    _ = r * C := ENNReal.toReal_ofReal (mul_nonneg hr.le hC_pos.le)
    _ ≤ ε := hrC

end VolumeBound

/-! ### Two-Arc Continuous-Logarithm Enclosure Criterion -/

section TwoArcEnclosure

/-- **Two-Arc Enclosure Criterion**: if a compact set `K ⊆ ℝ²` contains two preconnected arcs
`γR` and `γL` joining `q₁` (directly below `p₀`) to `q₂` (directly above `p₀`), with `γR \ {q₁, q₂}`
strictly to the right of `p₀` and `γL` weakly to the left of `p₀` and avoiding `p₀`, then
`p₀ ∈ TauCeti.filledHull K`. -/
theorem mem_filledHull_of_two_arcs {K γR γL : Set (EuclideanSpace ℝ (Fin 2))}
    {p₀ q₁ q₂ : EuclideanSpace ℝ (Fin 2)}
    (hK_closed : IsClosed K) (hK_bdd : Bornology.IsBounded K)
    (hR_sub : γR ⊆ K) (hL_sub : γL ⊆ K)
    (hR_conn : IsPreconnected γR) (hL_conn : IsPreconnected γL)
    (hq₁R : q₁ ∈ γR) (hq₂R : q₂ ∈ γR) (hq₁L : q₁ ∈ γL) (hq₂L : q₂ ∈ γL)
    (hq₁_x : q₁ 0 = p₀ 0) (hq₁_y : q₁ 1 < p₀ 1)
    (hq₂_x : q₂ 0 = p₀ 0) (hq₂_y : p₀ 1 < q₂ 1)
    (hR_side : ∀ z ∈ γR, p₀ 0 < z 0 ∨ z = q₁ ∨ z = q₂)
    (hL_side : ∀ z ∈ γL, z 0 ≤ p₀ 0 ∧ z ≠ p₀) :
    p₀ ∈ TauCeti.filledHull K := by
  -- Transport to `ℂ` via `planeToComplex`.
  suffices hC : planeToComplex p₀ ∈ TauCeti.filledHull (planeToComplex '' K) by
    rw [← image_planeToComplex_filledHull] at hC
    obtain ⟨x, hx, hEq⟩ := hC
    exact planeToComplex.injective hEq ▸ hx
  let KC : Set ℂ := planeToComplex '' K
  let a : ℂ := planeToComplex p₀
  have hKC_closed : IsClosed KC :=
    planeToComplex.toHomeomorph.isClosed_image.mpr hK_closed
  have hKC_bdd : Bornology.IsBounded KC :=
    planeToComplex.isometry.lipschitzWith.isBounded_image hK_bdd
  by_contra hnot
  obtain ⟨g, hg_cont, hg_exp⟩ :=
    TauCeti.hasContinuousLogOn_iff.mp
      ((TauCeti.hasContinuousLogOn_sub_iff_notMem_filledHull hKC_closed hKC_bdd).mpr hnot)
  -- Local continuous log on `γR`: `L_R z = Complex.log (z - a)`.
  let γRC : Set ℂ := planeToComplex '' γR
  let γLC : Set ℂ := planeToComplex '' γL
  have hγRC_sub : γRC ⊆ KC := Set.image_mono hR_sub
  have hγLC_sub : γLC ⊆ KC := Set.image_mono hL_sub
  have hγRC_conn : IsPreconnected γRC :=
    hR_conn.image _ planeToComplex.continuous.continuousOn
  have hγLC_conn : IsPreconnected γLC :=
    hL_conn.image _ planeToComplex.continuous.continuousOn
  have hR_slit : ∀ z ∈ γRC, z - a ∈ Complex.slitPlane := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Complex.mem_slitPlane_iff]
    rcases hR_side x hx with hgt | rfl | rfl
    · left; simp [a]; linarith
    · right; simp [a]; linarith
    · right; simp [a]; linarith
  have hL_slit : ∀ z ∈ γLC, -(z - a) ∈ Complex.slitPlane := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Complex.mem_slitPlane_iff]
    obtain ⟨hxle, hxne⟩ := hL_side x hx
    rcases lt_or_eq_of_le hxle with hlt | heq
    · left; simp [a]; linarith
    · right
      have hyne : x 1 ≠ p₀ 1 := fun hy ↦ hxne (pt_ext heq hy)
      simp only [a, neg_sub, Complex.sub_im, planeToComplex_im, ne_eq]
      exact sub_ne_zero.mpr hyne.symm
  -- Compare `g` with `L_R` on `γRC`.
  let LR : ℂ → ℂ := fun z ↦ Complex.log (z - a)
  have hsubR_cont : ContinuousOn (fun z : ℂ ↦ z - a) γRC :=
    continuousOn_id.sub continuousOn_const
  have hLR_cont : ContinuousOn LR γRC := fun z hz ↦
    (continuousAt_clog (hR_slit z hz)).comp_continuousWithinAt (f := fun w : ℂ ↦ w - a)
      (hsubR_cont z hz)
  have hdiffR_conn : IsPreconnected ((fun z ↦ g z - LR z) '' γRC) :=
    hγRC_conn.image _ ((hg_cont.mono hγRC_sub).sub hLR_cont)
  have hdiffR_exp : ∀ w ∈ (fun z ↦ g z - LR z) '' γRC, Complex.exp w = 1 := by
    rintro _ ⟨z, hz, rfl⟩
    rw [Complex.exp_sub, hg_exp z (hγRC_sub hz), Complex.exp_log (Complex.slitPlane_ne_zero
      (hR_slit z hz)), div_self (Complex.slitPlane_ne_zero (hR_slit z hz))]
  have hEqR : g (planeToComplex q₂) - LR (planeToComplex q₂) =
      g (planeToComplex q₁) - LR (planeToComplex q₁) :=
    TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one hdiffR_conn hdiffR_exp
      ⟨planeToComplex q₂, ⟨q₂, hq₂R, rfl⟩, rfl⟩ ⟨planeToComplex q₁, ⟨q₁, hq₁R, rfl⟩, rfl⟩
  -- Compare `g` with `L_L z = Complex.log (-(z - a)) + π * I` on `γLC`.
  let LL : ℂ → ℂ := fun z ↦ Complex.log (-(z - a)) + (π : ℂ) * Complex.I
  have hsubL_cont : ContinuousOn (fun z : ℂ ↦ -(z - a)) γLC :=
    (continuousOn_id.sub continuousOn_const).neg
  have hLL_cont : ContinuousOn LL γLC :=
    (show ContinuousOn (fun z ↦ Complex.log (-(z - a))) γLC from fun z hz ↦
      (continuousAt_clog (hL_slit z hz)).comp_continuousWithinAt (f := fun w : ℂ ↦ -(w - a))
        (hsubL_cont z hz)).add continuousOn_const
  have hdiffL_conn : IsPreconnected ((fun z ↦ g z - LL z) '' γLC) :=
    hγLC_conn.image _ ((hg_cont.mono hγLC_sub).sub hLL_cont)
  have hdiffL_exp : ∀ w ∈ (fun z ↦ g z - LL z) '' γLC, Complex.exp w = 1 := by
    rintro _ ⟨z, hz, rfl⟩
    have hne : z - a ≠ 0 := by
      have := Complex.slitPlane_ne_zero (hL_slit z hz); exact neg_ne_zero.mp this
    rw [Complex.exp_sub, hg_exp z (hγLC_sub hz)]
    have hLL : Complex.exp (LL z) = z - a := by
      dsimp only [LL]
      rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hL_slit z hz)),
        Complex.exp_pi_mul_I]; ring
    rw [hLL, div_self hne]
  have hEqL : g (planeToComplex q₂) - LL (planeToComplex q₂) =
      g (planeToComplex q₁) - LL (planeToComplex q₁) :=
    TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one hdiffL_conn hdiffL_exp
      ⟨planeToComplex q₂, ⟨q₂, hq₂L, rfl⟩, rfl⟩ ⟨planeToComplex q₁, ⟨q₁, hq₁L, rfl⟩, rfl⟩
  -- Compute exact imaginary parts at `q₁` and `q₂`.
  have harg_q₂ : Complex.arg (planeToComplex q₂ - a) = π / 2 :=
    Complex.arg_eq_pi_div_two_iff.mpr ⟨by simp [a, hq₂_x], by simp [a]; linarith⟩
  have harg_nq₁ : Complex.arg (-(planeToComplex q₁ - a)) = π / 2 :=
    Complex.arg_eq_pi_div_two_iff.mpr ⟨by simp [a, hq₁_x], by simp [a]; linarith⟩
  have harg_q₁ : Complex.arg (planeToComplex q₁ - a) = -(π / 2) := by
    have h1 := Complex.arg_neg_eq_arg_sub_pi_iff.mpr (Or.inl (show 0 < (-(planeToComplex q₁ - a)).im
      by simp [a]; linarith))
    rw [neg_neg, harg_nq₁] at h1; linarith
  have harg_nq₂ : Complex.arg (-(planeToComplex q₂ - a)) = -(π / 2) := by
    have h1 := Complex.arg_neg_eq_arg_sub_pi_iff.mpr (Or.inl (show 0 < (planeToComplex q₂ - a).im
      by simp [a]; linarith))
    rw [harg_q₂] at h1; linarith
  have himR := congrArg Complex.im hEqR
  have himL := congrArg Complex.im hEqL
  simp only [LR, LL, Complex.sub_im, Complex.add_im, Complex.log_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
    add_zero, harg_q₁, harg_q₂, harg_nq₁, harg_nq₂] at himR himL
  linarith [Real.pi_pos]

end TwoArcEnclosure

end Papers.arxiv_2303_04350
