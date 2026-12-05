module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, László Kozma,
   Michal Opler, "Optimization with pattern-avoiding input", arXiv:2310.04236 (v1),
   https://arxiv.org/abs/2310.04236. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04236.EuclideanTSP
public import Papers.arxiv_2310_04236.CanonicalGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euclidean TSP Lower Bounds and Subclass Dichotomy (Section 7)

Formalization of the Euclidean TSP lower bounds and subclass dichotomy of Berendsohn, Kozma,
and Opler (`arXiv:2310.04236v1`, Section 3.3 and Section 7.1–7.2), under standard Lean axioms:
- **Section 7.1, Theorem `p:mst-sep-lb`** (`exists_avoids231_euclideanTSP_ge`,
  `exists_avoids231_euclideanTSP_ge_log`): recursive balanced-tree point set `balancedTreePoints k`
  in general position avoiding `231` with `NN(P_k) ≥ k * 2^{k-1}`, yielding `231`-avoiding point
  sets `P ⊆ [0, 1]^2` of size `n ≥ 4` with `TSP(P) = Ω(log n)`.
- **Section 7.1, Theorem `p:mst-sep-subclasses-ind`**
  (`euclideanTSP_le_of_avoids231_and_pattern`): every point set `P ⊆ [0, 1]^2` in general
  position avoiding both `231` and a `231`-avoiding pattern `π` of size `k ≥ 1` satisfies
  `TSP(P) ≤ 12 * k`.
- **Section 7.2, Lemma `p:mst-tww-constr` & Theorem `p:mst-tww-lb`**
  (`euclideanSteinerTree_gridInflation_ge`, `exists_twinWidth_euclideanTSP_ge`): iterated grid
  inflation `gridInflationPoints d t` of twin-width `d` with `MStT(P^d_t) ≥ (d / 5) * t` for
  `d ≥ 40`, yielding `n`-point sets `P ⊆ [0, 1]^2` of twin-width `d` with
  `TSP(P) = Ω((d / log d) * log n)`.
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

/-! ### 1. Metric, Affine Transformation, and Graph Gluing Helpers -/

/-- The horizontal coordinate difference between two planar points is at most their Euclidean
distance. -/
theorem abs_xCoord_sub_le_dist (p q : Point2) : |xCoord p - xCoord q| ≤ dist p q := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [← xCoord_apply, ← yCoord_apply, Real.dist_eq, sq_abs]
  refine Real.le_sqrt_of_sq_le ?_; rw [sq_abs]; linarith [sq_nonneg (yCoord p - yCoord q)]

/-- The vertical coordinate difference between two planar points is at most their Euclidean
distance. -/
theorem abs_yCoord_sub_le_dist (p q : Point2) : |yCoord p - yCoord q| ≤ dist p q := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [← xCoord_apply, ← yCoord_apply, Real.dist_eq, sq_abs]
  refine Real.le_sqrt_of_sq_le ?_; rw [sq_abs]; linarith [sq_nonneg (xCoord p - xCoord q)]

/-- Lower bound on Euclidean distance from a signed `x`-coordinate gap. -/
theorem xCoord_sub_le_dist {p q : Point2} {r : ℝ} (h : r ≤ xCoord q - xCoord p) : r ≤ dist p q :=
  h.trans ((le_abs_self _).trans (by rw [abs_sub_comm]; exact abs_xCoord_sub_le_dist p q))

/-- Lower bound on Euclidean distance from a signed `y`-coordinate gap. -/
theorem yCoord_sub_le_dist {p q : Point2} {r : ℝ} (h : r ≤ yCoord q - yCoord p) : r ≤ dist p q :=
  h.trans ((le_abs_self _).trans (by rw [abs_sub_comm]; exact abs_yCoord_sub_le_dist p q))

theorem dist_mkPoint2_x_eq {x y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    dist (mkPoint2 x y₁) (mkPoint2 x y₂) ≤ y₂ - y₁ := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [← xCoord_apply, ← yCoord_apply, xCoord_mkPoint2, yCoord_mkPoint2,
    dist_self, zero_pow two_ne_zero, zero_add, Real.dist_eq, sq_abs]
  rw [Real.sqrt_sq_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy)]

theorem dist_mkPoint2_y_eq {x₁ x₂ y : ℝ} (hx : x₁ ≤ x₂) :
    dist (mkPoint2 x₁ y) (mkPoint2 x₂ y) ≤ x₂ - x₁ := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [← xCoord_apply, ← yCoord_apply, xCoord_mkPoint2, yCoord_mkPoint2,
    dist_self, zero_pow two_ne_zero, add_zero, Real.dist_eq, sq_abs]
  rw [Real.sqrt_sq_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx)]

/-- Homothety-translation map `(x, y) ↦ (cx + s * x, cy + s * y)` on the plane. -/
def affinePt (s cx cy : ℝ) (p : Point2) : Point2 :=
  mkPoint2 (cx + s * xCoord p) (cy + s * yCoord p)

@[simp] theorem xCoord_affinePt (s cx cy : ℝ) (p : Point2) :
    xCoord (affinePt s cx cy p) = cx + s * xCoord p := xCoord_mkPoint2 _ _

@[simp] theorem yCoord_affinePt (s cx cy : ℝ) (p : Point2) :
    yCoord (affinePt s cx cy p) = cy + s * yCoord p := yCoord_mkPoint2 _ _

/-- Any homothety-translation `affinePt s cx cy` with `s ≠ 0` is injective. -/
theorem affinePt_injective {s : ℝ} (hs : s ≠ 0) (cx cy : ℝ) :
    Function.Injective (affinePt s cx cy) := fun p q h ↦ by
  have hx := congrArg xCoord h; have hy := congrArg yCoord h
  simp only [xCoord_affinePt, yCoord_affinePt, add_right_inj,
    mul_eq_mul_left_iff, hs, or_false] at hx hy
  exact point2_ext hx hy

/-- Scaling property of Euclidean distance under `affinePt s cx cy` for `0 ≤ s`. -/
theorem dist_affinePt {s : ℝ} (hs : 0 ≤ s) (cx cy : ℝ) (p q : Point2) :
    dist (affinePt s cx cy p) (affinePt s cx cy q) = s * dist p q := by
  have hsq : dist (affinePt s cx cy p) (affinePt s cx cy q) ^ 2 = (s * dist p q) ^ 2 := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    simp only [← xCoord_apply, ← yCoord_apply, Real.dist_eq, sq_abs,
      xCoord_affinePt, yCoord_affinePt]; ring
  nlinarith [dist_nonneg (x := affinePt s cx cy p) (y := affinePt s cx cy q),
    mul_nonneg hs (dist_nonneg (x := p) (y := q))]

/-- Positive homotheties preserve permutation pattern avoidance for planar point sets. -/
theorem pointSetAvoidsPattern_affinePt {s : ℝ} (hs : 0 < s) (cx cy : ℝ)
    {P : Finset Point2} {k : ℕ} {π : Equiv.Perm (Fin k)} (hav : PointSetAvoidsPattern P π) :
    PointSetAvoidsPattern (P.image (affinePt s cx cy)) π := by
  rintro ⟨f, hfP, hfx, hfy⟩
  choose g hgP hg_eq using fun i ↦ Finset.mem_image.mp (hfP i)
  apply hav; refine ⟨g, hgP, fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · have h1 := hfx i j hij; rw [← hg_eq i, ← hg_eq j] at h1
    simp only [xCoord_affinePt, add_lt_add_iff_left, mul_lt_mul_iff_of_pos_left hs] at h1; exact h1
  · have h1 := hfy i j; rw [← hg_eq i, ← hg_eq j] at h1
    simp only [yCoord_affinePt, add_lt_add_iff_left, mul_lt_mul_iff_of_pos_left hs] at h1; exact h1

/-- Nonzero homotheties preserve general position of planar point sets. -/
theorem inGeneralPosition_affinePt {s : ℝ} (hs : s ≠ 0) (cx cy : ℝ)
    {P : Finset Point2} (hP : InGeneralPosition P) :
    InGeneralPosition (P.image (affinePt s cx cy)) := by
  intro p hp q hq hpq
  rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
  rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
  rcases hP p' hp' q' hq' (fun h ↦ hpq (by rw [h])) with ⟨hx, hy⟩
  simp only [xCoord_affinePt, yCoord_affinePt]
  exact ⟨fun h ↦ hx (mul_left_cancel₀ hs (add_left_cancel h)),
    fun h ↦ hy (mul_left_cancel₀ hs (add_left_cancel h))⟩

/-- Monotonicity of the optimum Euclidean Steiner tree weight under subsets. -/
theorem euclideanSteinerTree_mono {P Q : Finset Point2} (hPQ : P ⊆ Q) (hQ : Q.Nonempty) :
    euclideanSteinerTree P ≤ euclideanSteinerTree Q := by
  have : Nonempty ↥Q := hQ.to_subtype
  rcases (SimpleGraph.connected_top (V := ↥Q)).exists_isTree_le with ⟨T, _, hT⟩
  have hne : { w : ℝ | ∃ S : Finset Point2, Q ⊆ S ∧ S.Nonempty ∧
      ∃ T : SimpleGraph ↥S, T.IsTree ∧ euclideanGraphWeight S T = w }.Nonempty :=
    ⟨euclideanGraphWeight Q T, Q, Finset.Subset.refl Q, hQ, T, hT, rfl⟩
  have hbdd : BddBelow { w : ℝ | ∃ S : Finset Point2, P ⊆ S ∧ S.Nonempty ∧
      ∃ T : SimpleGraph ↥S, T.IsTree ∧ euclideanGraphWeight S T = w } :=
    ⟨0, by rintro w ⟨S, _, _, T, _, hw⟩; subst hw; exact euclideanGraphWeight_nonneg S T⟩
  exact le_csInf hne fun w ⟨S, hQS, hS, T, hT, hw⟩ ↦ csInf_le hbdd ⟨S, hPQ.trans hQS, hS, T, hT, hw⟩

/-- Nearest-neighbor distances are always nonnegative. -/
theorem nearestNeighborDist_nonneg (P : Finset Point2) (x : Point2) :
    0 ≤ nearestNeighborDist P x := by
  rw [nearestNeighborDist_def]; split_ifs
  · exact Real.sInf_nonneg (by rintro d ⟨y, _, rfl⟩; exact dist_nonneg)
  · exact le_rfl

/-- Characterization of `nearestNeighborDist P x` as an infimum when `P.erase x` is nonempty. -/
theorem nearestNeighborDist_eq_sInf {P : Finset Point2} {x : Point2} (hne : (P.erase x).Nonempty) :
    nearestNeighborDist P x = sInf { d : ℝ | ∃ y ∈ P.erase x, dist x y = d } := by
  rw [nearestNeighborDist_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hne h

private theorem sym2_out_lift_pairs {α : Type*} (e : Sym2 α) (x y : α) (h : s(x, y) = e)
    {β : Type*} (f : α → β) :
    (f e.out.1, f e.out.2) = (f x, f y) ∨ (f e.out.1, f e.out.2) = (f y, f x) := by
  rcases Sym2.eq_iff.mp ((Quot.out_eq e).trans h.symm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (Prod.ext (congrArg f h1) (congrArg f h2))
  · exact Or.inr (Prod.ext (congrArg f h1) (congrArg f h2))

private theorem subtype_pair_ext {S' : Finset Point2} {p q : Point2 × Point2}
    {hp1 : p.1 ∈ S'} {hp2 : p.2 ∈ S'} {hq1 : q.1 ∈ S'} {hq2 : q.2 ∈ S'} (h : p = q) :
    ((⟨p.1, hp1⟩, ⟨p.2, hp2⟩) : ↥S' × ↥S') = (⟨q.1, hq1⟩, ⟨q.2, hq2⟩) :=
  Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

private theorem sum_edgeFinset_eq_attach {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (f : V → V → ℝ) (hf : ∀ u v, f u v = f v u) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e =
      ∑ e ∈ G.edgeFinset.attach, f e.val.out.1 e.val.out.2 := by
  rw [← Finset.sum_attach G.edgeFinset]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hq : Quot.mk (Sym2.Rel V) e.val.out = e.val := Quot.out_eq e.val
  conv_lhs => rw [← hq, Sym2.lift_mk]

private theorem reachable_of_walk_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ {a b}, G.Adj a b → H.Adj (f a) (f b))
    {a b : V} (w : G.Walk a b) : H.Reachable (f a) (f b) := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y _ ha _ ih => exact (SimpleGraph.Adj.reachable (hf ha)).trans ih

private theorem euclideanGraphWeight_le_sum_image {P : Finset Point2} (T : SimpleGraph ↥P)
    {ι : Type*} (s : Finset ι) (g : ι → ↥P × ↥P)
    (hsub : ∀ u v, T.Adj u v → ∃ i ∈ s, g i = (u, v) ∨ g i = (v, u)) :
    euclideanGraphWeight P T ≤ ∑ i ∈ s, dist (g i).1.val (g i).2.val := by
  classical
  rw [euclideanGraphWeight_def]; dsimp only
  let _inst : Fintype ↑T.edgeSet :=
    @Subtype.fintype (Sym2 ↥P) (· ∈ T.edgeSet) (Classical.decPred _) inferInstance
  let wt : Sym2 ↥P → ℝ :=
    Sym2.lift ⟨fun u v ↦ dist u.val v.val, fun u v ↦ dist_comm u.val v.val⟩
  have hwt_nn : ∀ e : Sym2 ↥P, 0 ≤ wt e := fun e ↦ by
    induction e using Sym2.ind with | _ u v => simp only [wt, Sym2.lift_mk]; exact dist_nonneg
  have hedge : T.edgeFinset ⊆ s.image fun i ↦ s((g i).1, (g i).2) := fun e he ↦ by
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rcases hsub u v he with ⟨i, his, h1 | h2⟩
      · exact Finset.mem_image.mpr ⟨i, his, by rw [h1]⟩
      · exact Finset.mem_image.mpr ⟨i, his, by rw [h2, Sym2.eq_swap]⟩
  calc ∑ e ∈ T.edgeFinset, wt e
    _ ≤ ∑ e ∈ s.image (fun i ↦ s((g i).1, (g i).2)), wt e :=
        Finset.sum_le_sum_of_subset_of_nonneg hedge fun e _ _ ↦ hwt_nn e
    _ ≤ ∑ i ∈ s, wt s((g i).1, (g i).2) := Finset.sum_image_le_of_nonneg fun i _ ↦ hwt_nn _
    _ = ∑ i ∈ s, dist (g i).1.val (g i).2.val := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [wt, Sym2.lift_mk]

/-- Extending a spanning tree on `S` by connecting a new point `v` to `u ∈ S` yields a spanning
tree on `insert v S` of weight at most `weight(T) + dist u v`. -/
theorem exists_tree_insert_edge {S : Finset Point2} {T : SimpleGraph ↥S} (hT : T.IsTree)
    (u : ↥S) (v : Point2) :
    ∃ T' : SimpleGraph ↥(insert v S), T'.IsTree ∧
      euclideanGraphWeight (insert v S) T' ≤ euclideanGraphWeight S T + dist u.val v := by
  classical
  by_cases hv : v ∈ S
  · have hins : insert v S = S := Finset.insert_eq_of_mem hv
    have hex : ∃ T' : SimpleGraph ↥(insert v S), T'.IsTree ∧
        euclideanGraphWeight (insert v S) T' ≤ euclideanGraphWeight S T := by
      rw [hins]; exact ⟨T, hT, le_rfl⟩
    rcases hex with ⟨T', hT', hw'⟩; exact ⟨T', hT', hw'.trans (le_add_of_nonneg_right dist_nonneg)⟩
  · let u' : ↥(insert v S) := ⟨u.val, Finset.mem_insert_of_mem u.2⟩
    let v' : ↥(insert v S) := ⟨v, Finset.mem_insert_self v S⟩
    have huv' : u' ≠ v' := fun h ↦ by
      have hv_eq : u.val = v := congrArg Subtype.val h; exact hv (hv_eq ▸ u.2)
    let G : SimpleGraph ↥(insert v S) := {
      Adj := fun x y ↦ (∃ (hx : x.val ∈ S) (hy : y.val ∈ S), T.Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩) ∨
        (x = u' ∧ y = v') ∨ (x = v' ∧ y = u')
      symm := ⟨fun _ _ h ↦ h.imp (fun ⟨hx, hy, ha⟩ ↦ ⟨hy, hx, ha.symm⟩)
        (fun h ↦ h.symm.imp And.symm And.symm)⟩
      loopless := ⟨fun x h ↦ by
        rcases h with ⟨_, _, ha⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
        · exact T.ne_of_adj ha rfl
        · exact huv' h2
        · exact huv' h2.symm⟩ }
    have hconn : G.Connected := by
      have : Nonempty ↥(insert v S) := ⟨v'⟩
      refine SimpleGraph.Connected.mk fun x y ↦ ?_
      suffices hto : ∀ z : ↥(insert v S), G.Reachable v' z from (hto x).symm.trans (hto y)
      intro z; rcases Finset.mem_insert.mp z.2 with hz_eq | hzS
      · have hzv : z = v' := Subtype.ext hz_eq
        rw [hzv]
      · rcases hT.1 u ⟨z.val, hzS⟩ with ⟨w⟩
        have hadj : G.Adj v' u' := Or.inr (Or.inr ⟨rfl, rfl⟩)
        exact hadj.reachable.trans (reachable_of_walk_map
          (fun a : ↥S ↦ (⟨a.val, Finset.mem_insert_of_mem a.2⟩ : ↥(insert v S)))
          (fun ha ↦ Or.inl ⟨_, _, ha⟩) w)
    rcases hconn.exists_isTree_le with ⟨T', hT'G, hT'⟩; refine ⟨T', hT', ?_⟩
    let _inst : Fintype ↑T.edgeSet :=
      @Subtype.fintype (Sym2 ↥S) (· ∈ T.edgeSet) (Classical.decPred _) inferInstance
    let s : Finset (Option (↥T.edgeFinset)) := insert none (T.edgeFinset.attach.image some)
    let g : Option (↥T.edgeFinset) → ↥(insert v S) × ↥(insert v S) := fun o ↦ match o with
      | none => (u', v')
      | some e => (⟨e.val.out.1.val, Finset.mem_insert_of_mem e.val.out.1.2⟩,
                   ⟨e.val.out.2.val, Finset.mem_insert_of_mem e.val.out.2.2⟩)
    have hwt := euclideanGraphWeight_le_sum_image T' s g fun x y hxy ↦ by
      rcases hT'G hxy with ⟨hx, hy, ha⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · let e : ↥T.edgeFinset := ⟨s(⟨x.val, hx⟩, ⟨y.val, hy⟩), SimpleGraph.mem_edgeFinset.mpr ha⟩
        refine ⟨some e, Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)), ?_⟩
        exact (sym2_out_lift_pairs e.val ⟨x.val, hx⟩ ⟨y.val, hy⟩ rfl Subtype.val).imp
          subtype_pair_ext subtype_pair_ext
      · exact ⟨none, Finset.mem_insert_self _ _, Or.inl rfl⟩
      · exact ⟨none, Finset.mem_insert_self _ _, Or.inr rfl⟩
    refine hwt.trans ?_
    rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h),
      euclideanGraphWeight_def]; dsimp only
    rw [sum_edgeFinset_eq_attach T _ (fun _ _ ↦ dist_comm _ _)]; dsimp [g, u', v']; linarith

/-- Extending a spanning tree on `S` by connecting two points `v₁, v₂` to `u₁, u₂ ∈ S`. -/
theorem exists_tree_insert_two_edges {S : Finset Point2} {T : SimpleGraph ↥S}
    (hT : T.IsTree) (u₁ : ↥S) (v₁ : Point2) (u₂ : ↥S) (v₂ : Point2) :
    ∃ T' : SimpleGraph ↥(insert v₂ (insert v₁ S)), T'.IsTree ∧
      euclideanGraphWeight (insert v₂ (insert v₁ S)) T' ≤
        euclideanGraphWeight S T + dist u₁.val v₁ + dist u₂.val v₂ := by
  rcases exists_tree_insert_edge hT u₁ v₁ with ⟨T₁, hT₁, hw₁⟩
  rcases exists_tree_insert_edge hT₁ ⟨u₂.val, Finset.mem_insert_of_mem u₂.2⟩ v₂ with ⟨T₂, hT₂, hw₂⟩
  exact ⟨T₂, hT₂, by dsimp only at hw₂; linarith⟩

/-- Merging two spanning trees on finite point sets `S₁, S₂` with nonempty intersection yields a
spanning tree on `S₁ ∪ S₂` of weight at most the sum of their weights. -/
theorem exists_tree_union_of_inter_nonempty {S₁ S₂ : Finset Point2}
    (hinter : (S₁ ∩ S₂).Nonempty) {T₁ : SimpleGraph ↥S₁} (hT₁ : T₁.IsTree)
    {T₂ : SimpleGraph ↥S₂} (hT₂ : T₂.IsTree) :
    ∃ T : SimpleGraph ↥(S₁ ∪ S₂), T.IsTree ∧
      euclideanGraphWeight (S₁ ∪ S₂) T ≤
        euclideanGraphWeight S₁ T₁ + euclideanGraphWeight S₂ T₂ := by
  classical
  let G : SimpleGraph ↥(S₁ ∪ S₂) := {
    Adj := fun x y ↦
      (∃ (hx : x.val ∈ S₁) (hy : y.val ∈ S₁), T₁.Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩) ∨
      (∃ (hx : x.val ∈ S₂) (hy : y.val ∈ S₂), T₂.Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩)
    symm := ⟨fun _ _ h ↦ h.imp (fun ⟨hx, hy, ha⟩ ↦ ⟨hy, hx, ha.symm⟩)
      (fun ⟨hx, hy, ha⟩ ↦ ⟨hy, hx, ha.symm⟩)⟩
    loopless := ⟨fun x h ↦ by
      rcases h with ⟨_, _, ha⟩ | ⟨_, _, ha⟩
      · exact T₁.ne_of_adj ha rfl
      · exact T₂.ne_of_adj ha rfl⟩ }
  rcases hinter with ⟨c, hc⟩; rcases Finset.mem_inter.mp hc with ⟨hc1, hc2⟩
  let c' : ↥(S₁ ∪ S₂) := ⟨c, Finset.mem_union_left _ hc1⟩
  have hconn : G.Connected := by
    have : Nonempty ↥(S₁ ∪ S₂) := ⟨c'⟩
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    suffices hto : ∀ z : ↥(S₁ ∪ S₂), G.Reachable c' z from (hto x).symm.trans (hto y)
    intro z; rcases Finset.mem_union.mp z.2 with hz1 | hz2
    · rcases hT₁.1 ⟨c, hc1⟩ ⟨z.val, hz1⟩ with ⟨w⟩
      exact reachable_of_walk_map
        (fun a : ↥S₁ ↦ (⟨a.val, Finset.mem_union_left _ a.2⟩ : ↥(S₁ ∪ S₂)))
        (fun ha ↦ Or.inl ⟨_, _, ha⟩) w
    · rcases hT₂.1 ⟨c, hc2⟩ ⟨z.val, hz2⟩ with ⟨w⟩
      exact reachable_of_walk_map
        (fun a : ↥S₂ ↦ (⟨a.val, Finset.mem_union_right _ a.2⟩ : ↥(S₁ ∪ S₂)))
        (fun ha ↦ Or.inr ⟨_, _, ha⟩) w
  rcases hconn.exists_isTree_le with ⟨T, hTG, hT⟩; refine ⟨T, hT, ?_⟩
  let _inst₁ : Fintype ↑T₁.edgeSet :=
    @Subtype.fintype (Sym2 ↥S₁) (· ∈ T₁.edgeSet) (Classical.decPred _) inferInstance
  let _inst₂ : Fintype ↑T₂.edgeSet :=
    @Subtype.fintype (Sym2 ↥S₂) (· ∈ T₂.edgeSet) (Classical.decPred _) inferInstance
  let s : Finset (↥T₁.edgeFinset ⊕ ↥T₂.edgeFinset) :=
    T₁.edgeFinset.attach.image Sum.inl ∪ T₂.edgeFinset.attach.image Sum.inr
  let g : (↥T₁.edgeFinset ⊕ ↥T₂.edgeFinset) → ↥(S₁ ∪ S₂) × ↥(S₁ ∪ S₂) := fun o ↦ match o with
    | Sum.inl e => (⟨e.val.out.1.val, Finset.mem_union_left _ e.val.out.1.2⟩,
                    ⟨e.val.out.2.val, Finset.mem_union_left _ e.val.out.2.2⟩)
    | Sum.inr e => (⟨e.val.out.1.val, Finset.mem_union_right _ e.val.out.1.2⟩,
                    ⟨e.val.out.2.val, Finset.mem_union_right _ e.val.out.2.2⟩)
  have hwt := euclideanGraphWeight_le_sum_image T s g fun x y hxy ↦ by
    rcases hTG hxy with ⟨hx, hy, ha⟩ | ⟨hx, hy, ha⟩
    · let e : ↥T₁.edgeFinset := ⟨s(⟨x.val, hx⟩, ⟨y.val, hy⟩), SimpleGraph.mem_edgeFinset.mpr ha⟩
      exact ⟨Sum.inl e, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)),
        (sym2_out_lift_pairs e.val ⟨x.val, hx⟩ ⟨y.val, hy⟩ rfl Subtype.val).imp
          subtype_pair_ext subtype_pair_ext⟩
    · let e : ↥T₂.edgeFinset := ⟨s(⟨x.val, hx⟩, ⟨y.val, hy⟩), SimpleGraph.mem_edgeFinset.mpr ha⟩
      exact ⟨Sum.inr e,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)),
        (sym2_out_lift_pairs e.val ⟨x.val, hx⟩ ⟨y.val, hy⟩ rfl Subtype.val).imp
          subtype_pair_ext subtype_pair_ext⟩
  refine hwt.trans ?_
  have hdisj : Disjoint (T₁.edgeFinset.attach.image Sum.inl)
      (T₂.edgeFinset.attach.image Sum.inr) := by
    rw [Finset.disjoint_left]; rintro _ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
  rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
    Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h),
    euclideanGraphWeight_def, euclideanGraphWeight_def]; dsimp only
  rw [sum_edgeFinset_eq_attach T₁ _ (fun _ _ ↦ dist_comm _ _),
    sum_edgeFinset_eq_attach T₂ _ (fun _ _ ↦ dist_comm _ _)]

/-- Transporting a spanning tree on `S` along a positive homothety `affinePt s cx cy` scales its
weight by `s`. -/
theorem exists_tree_image_affine {S : Finset Point2} {T : SimpleGraph ↥S} (hT : T.IsTree)
    {s : ℝ} (hs : 0 < s) (cx cy : ℝ) :
    ∃ T' : SimpleGraph ↥(S.image (affinePt s cx cy)), T'.IsTree ∧
      euclideanGraphWeight (S.image (affinePt s cx cy)) T' ≤ s * euclideanGraphWeight S T := by
  let f := affinePt s cx cy
  have hfinj : Function.Injective f := affinePt_injective (ne_of_gt hs) cx cy
  let eVert : ↥S ≃ ↥(S.image f) :=
    { toFun := fun x ↦ ⟨f x.val, Finset.mem_image_of_mem f x.2⟩
      invFun := fun y ↦ ⟨(Finset.mem_image.mp y.2).choose, (Finset.mem_image.mp y.2).choose_spec.1⟩
      left_inv := fun x ↦ Subtype.ext (hfinj (Finset.mem_image.mp
        (Finset.mem_image_of_mem f x.2)).choose_spec.2)
      right_inv := fun y ↦ Subtype.ext (Finset.mem_image.mp y.2).choose_spec.2 }
  let T' : SimpleGraph ↥(S.image f) := T.comap eVert.symm
  let _inst : Fintype ↑T.edgeSet :=
    @Subtype.fintype (Sym2 ↥S) (· ∈ T.edgeSet) (Classical.decPred _) inferInstance
  let _inst' : Fintype ↑T'.edgeSet :=
    @Subtype.fintype (Sym2 ↥(S.image f)) (· ∈ T'.edgeSet) (Classical.decPred _) inferInstance
  have hT' : T'.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card] at hT ⊢; refine ⟨?_, ?_⟩
    · have : Nonempty ↥(S.image f) := ⟨eVert (Classical.choice hT.1.nonempty)⟩
      refine SimpleGraph.Connected.mk fun x y ↦ ?_
      rcases hT.1 (eVert.symm x) (eVert.symm y) with ⟨w⟩
      simpa using reachable_of_walk_map (G := T) (H := T') eVert
        (fun {a b} ha ↦ by simpa [T'] using ha) w
    · have hedge_bij : T'.edgeFinset.card = T.edgeFinset.card := by
        refine Finset.card_bij (fun e _ ↦ Sym2.map eVert.symm e) ?_ ?_ ?_
        · intro e he; rw [SimpleGraph.mem_edgeFinset] at he ⊢
          induction e using Sym2.ind with | _ x y => exact he
        · intro e₁ _ e₂ _ h; exact Sym2.map.injective eVert.symm.injective h
        · intro e he; rw [SimpleGraph.mem_edgeFinset] at he
          induction e using Sym2.ind with
          | _ a b =>
            refine ⟨s(eVert a, eVert b), ?_, by simp⟩
            rw [SimpleGraph.mem_edgeFinset]
            change T.Adj (eVert.symm (eVert a)) (eVert.symm (eVert b)); simpa using he
      have hcardS : (S.image f).card = S.card := Finset.card_image_of_injective S hfinj
      have h2 := hT.2
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe,
        ← Set.toFinset_card] at h2 ⊢
      change T'.edgeFinset.card + 1 = (S.image f).card
      change T.edgeFinset.card + 1 = S.card at h2; omega
  refine ⟨T', hT', ?_⟩
  have hwt := euclideanGraphWeight_le_sum_image T' T.edgeFinset.attach
    (fun e ↦ (eVert e.val.out.1, eVert e.val.out.2)) fun x y hxy ↦ by
      let e : ↥T.edgeFinset := ⟨s(eVert.symm x, eVert.symm y), SimpleGraph.mem_edgeFinset.mpr hxy⟩
      refine ⟨e, Finset.mem_attach _ _, ?_⟩
      rcases sym2_out_lift_pairs e.val (eVert.symm x) (eVert.symm y) rfl eVert with h | h
      · exact Or.inl (Prod.ext ((congrArg Prod.fst h).trans (eVert.apply_symm_apply x))
          ((congrArg Prod.snd h).trans (eVert.apply_symm_apply y)))
      · exact Or.inr (Prod.ext ((congrArg Prod.fst h).trans (eVert.apply_symm_apply y))
          ((congrArg Prod.snd h).trans (eVert.apply_symm_apply x)))
  refine hwt.trans ?_
  rw [euclideanGraphWeight_def]; dsimp only
  rw [sum_edgeFinset_eq_attach T _ (fun _ _ ↦ dist_comm _ _), Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun e _ ↦
    dist_affinePt (le_of_lt hs) cx cy e.val.out.1.val e.val.out.2.val)

/-! ### 2. Section 7.1 Lower Bound for `231`-Avoiding Point Sets (`p:mst-sep-lb`) -/

private theorem pow2_succ_cast (k : ℕ) :
    ((2 ^ (k + 1) : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) + ((2 ^ k : ℕ) : ℝ) := by
  rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]; ring

private theorem pow2_sub_one_cast (k : ℕ) :
    ((2 ^ k - 1 : ℕ) : ℝ) + 1 = ((2 ^ k : ℕ) : ℝ) := by
  exact_mod_cast Nat.sub_add_cancel (Nat.one_le_pow k 2 (by decide))

private theorem pow2_le_cast {a b : ℕ} (hab : a ≤ b) :
    ((2 ^ a : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by
  exact_mod_cast Nat.pow_le_pow_right (by omega) hab

/-- Recursive balanced-tree point set `P_k` of size `2^k - 1` on `[2^k - 1]^2` (`k ≥ 1`)
from Section 7.1 (`p:mst-sep-lb`). -/
noncomputable def balancedTreePoints : ℕ → Finset Point2
  | 0 => ∅
  | 1 => {mkPoint2 1 1}
  | m + 2 =>
      let s : ℝ := ((2 ^ (m + 1) : ℕ) : ℝ)
      {mkPoint2 1 s} ∪
        (balancedTreePoints (m + 1)).image (fun p ↦ mkPoint2 (xCoord p + 1) (yCoord p)) ∪
        (balancedTreePoints (m + 1)).image (fun p ↦ mkPoint2 (xCoord p + s) (yCoord p + s))

theorem balancedTreePoints_zero : balancedTreePoints 0 = ∅ := rfl

theorem balancedTreePoints_one : balancedTreePoints 1 = {mkPoint2 1 1} := rfl

theorem balancedTreePoints_succ_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    balancedTreePoints (k + 1) =
      {mkPoint2 1 ((2 ^ k : ℕ) : ℝ)} ∪
        (balancedTreePoints k).image (fun p ↦ mkPoint2 (xCoord p + 1) (yCoord p)) ∪
        (balancedTreePoints k).image
          (fun p ↦ mkPoint2 (xCoord p + ((2 ^ k : ℕ) : ℝ)) (yCoord p + ((2 ^ k : ℕ) : ℝ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [Nat.add_comm 1 m]; rfl

private theorem balancedTreePoints_succ_affine {k : ℕ} (hk : 1 ≤ k) :
    balancedTreePoints (k + 1) =
      {mkPoint2 1 ((2 ^ k : ℕ) : ℝ)} ∪
        (balancedTreePoints k).image (affinePt 1 1 0) ∪
        (balancedTreePoints k).image (affinePt 1 ((2 ^ k : ℕ) : ℝ) ((2 ^ k : ℕ) : ℝ)) := by
  rw [balancedTreePoints_succ_of_one_le hk]; congr 1
  · congr 1; refine Finset.image_congr fun p _ ↦ point2_ext (by simp [add_comm]) (by simp)
  · refine Finset.image_congr fun p _ ↦ point2_ext (by simp [add_comm]) (by simp [add_comm])

/-- Every point in `balancedTreePoints k` lies in `[1, 2^k - 1]^2`. -/
theorem balancedTreePoints_bounds :
    ∀ (k : ℕ) {p : Point2}, p ∈ balancedTreePoints k →
      xCoord p ∈ Set.Icc (1 : ℝ) ((2 ^ k - 1 : ℕ) : ℝ) ∧
      yCoord p ∈ Set.Icc (1 : ℝ) ((2 ^ k - 1 : ℕ) : ℝ)
  | 0, _, hp => by simp [balancedTreePoints_zero] at hp
  | 1, p, hp => by rw [balancedTreePoints_one, Finset.mem_singleton] at hp; subst hp; simp
  | m + 2, p, hp => by
    rw [balancedTreePoints_succ_affine (by omega), Finset.mem_union, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_image] at hp
    have hcast_succ : ((2 ^ (m + 2) - 1 : ℕ) : ℝ) =
        ((2 ^ (m + 1) : ℕ) : ℝ) + ((2 ^ (m + 1) - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by have := Nat.one_le_pow (m + 1) 2 (by omega); rw [pow_succ]; omega :
        2 ^ (m + 2) - 1 = 2 ^ (m + 1) + (2 ^ (m + 1) - 1))
    have hcast_pow : (2 : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_self_pow (by omega) 2
    have hcast_sub : (1 : ℝ) ≤ ((2 ^ (m + 1) - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by have := Nat.le_self_pow (by omega : m + 1 ≠ 0) 2; omega :
        1 ≤ 2 ^ (m + 1) - 1)
    rcases hp with (rfl | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
    · simp only [xCoord_mkPoint2, yCoord_mkPoint2, Set.mem_Icc]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rcases balancedTreePoints_bounds (m + 1) hq with ⟨hxq, hyq⟩
      simp only [xCoord_affinePt, yCoord_affinePt, one_mul, zero_add, Set.mem_Icc] at hxq hyq ⊢
      exact ⟨⟨by linarith, by linarith⟩, ⟨hyq.1, by linarith⟩⟩
    · rcases balancedTreePoints_bounds (m + 1) hq with ⟨hxq, hyq⟩
      simp only [xCoord_affinePt, yCoord_affinePt, one_mul, Set.mem_Icc] at hxq hyq ⊢
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- `balancedTreePoints k` has cardinality `2^k - 1`. -/
theorem card_balancedTreePoints : ∀ (k : ℕ), (balancedTreePoints k).card = 2 ^ k - 1
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    rw [balancedTreePoints_succ_affine (by omega)]; have hcast := pow2_sub_one_cast (m + 1)
    let rPt := mkPoint2 1 ((2 ^ (m + 1) : ℕ) : ℝ)
    let A := (balancedTreePoints (m + 1)).image (affinePt 1 1 0)
    let B := (balancedTreePoints (m + 1)).image
      (affinePt 1 ((2 ^ (m + 1) : ℕ) : ℝ) ((2 ^ (m + 1) : ℕ) : ℝ))
    have hdisj1 : Disjoint ({rPt} : Finset Point2) A := by
      rw [Finset.disjoint_singleton_left, Finset.mem_image]; rintro ⟨q, hq, heq⟩
      have hx := congrArg xCoord heq
      simp only [rPt, xCoord_affinePt, xCoord_mkPoint2, one_mul] at hx
      linarith [(balancedTreePoints_bounds (m + 1) hq).1.1]
    have hdisj2 : Disjoint ({rPt} ∪ A) B := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; rcases Finset.mem_image.mp hx2 with ⟨q₂, hq₂, rfl⟩
      have hxq₂ := (balancedTreePoints_bounds (m + 1) hq₂).1.1
      rcases Finset.mem_union.mp hx1 with hx1 | hx1
      · rw [Finset.mem_singleton] at hx1; have hx := congrArg xCoord hx1
        simp only [rPt, xCoord_affinePt, xCoord_mkPoint2, one_mul] at hx; linarith
      · rcases Finset.mem_image.mp hx1 with ⟨q₁, hq₁, heq⟩
        have hx := congrArg xCoord heq; simp only [xCoord_affinePt, one_mul] at hx
        linarith [(balancedTreePoints_bounds (m + 1) hq₁).1.2]
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_singleton, Finset.card_image_of_injective _ (affinePt_injective one_ne_zero _ _),
      Finset.card_image_of_injective _ (affinePt_injective one_ne_zero _ _),
      card_balancedTreePoints (m + 1)]
    have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
    have hpow : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [pow_succ']; ring
    omega

/-- `balancedTreePoints k` is in general position. -/
theorem inGeneralPosition_balancedTreePoints :
    ∀ (k : ℕ), InGeneralPosition (balancedTreePoints k)
  | 0 => fun _ hp ↦ by simp [balancedTreePoints_zero] at hp
  | 1 => fun p hp q hq hpq ↦ by
    rw [balancedTreePoints_one, Finset.mem_singleton] at hp hq; exact absurd (hp.trans hq.symm) hpq
  | m + 2 => by
    have ih := inGeneralPosition_balancedTreePoints (m + 1); have hcast := pow2_sub_one_cast (m + 1)
    let rPt := mkPoint2 1 ((2 ^ (m + 1) : ℕ) : ℝ)
    have h_r_A : ∀ q ∈ balancedTreePoints (m + 1),
        xCoord rPt ≠ xCoord (affinePt 1 1 0 q) ∧
        yCoord rPt ≠ yCoord (affinePt 1 1 0 q) := fun q hq ↦ by
      have hb := balancedTreePoints_bounds (m + 1) hq
      simp only [rPt, xCoord_affinePt, yCoord_affinePt, xCoord_mkPoint2, yCoord_mkPoint2, one_mul]
      exact ⟨by linarith [hb.1.1], by linarith [hb.2.2]⟩
    have h_r_B : ∀ q ∈ balancedTreePoints (m + 1),
        xCoord rPt ≠ xCoord (affinePt 1 ((2 ^ (m + 1) : ℕ) : ℝ) ((2 ^ (m + 1) : ℕ) : ℝ) q) ∧
        yCoord rPt ≠
          yCoord (affinePt 1 ((2 ^ (m + 1) : ℕ) : ℝ) ((2 ^ (m + 1) : ℕ) : ℝ) q) := fun q hq ↦ by
      have hb := balancedTreePoints_bounds (m + 1) hq
      simp only [rPt, xCoord_affinePt, yCoord_affinePt, xCoord_mkPoint2, yCoord_mkPoint2, one_mul]
      exact ⟨by linarith [hb.1.1], by linarith [hb.2.1]⟩
    have h_A_B : ∀ p ∈ balancedTreePoints (m + 1), ∀ q ∈ balancedTreePoints (m + 1),
        xCoord (affinePt 1 1 0 p) ≠
          xCoord (affinePt 1 ((2 ^ (m + 1) : ℕ) : ℝ) ((2 ^ (m + 1) : ℕ) : ℝ) q) ∧
        yCoord (affinePt 1 1 0 p) ≠
          yCoord (affinePt 1 ((2 ^ (m + 1) : ℕ) : ℝ) ((2 ^ (m + 1) : ℕ) : ℝ) q) :=
      fun p hp q hq ↦ by
        have hb1 := balancedTreePoints_bounds (m + 1) hp
        have hb2 := balancedTreePoints_bounds (m + 1) hq
        simp only [xCoord_affinePt, yCoord_affinePt, one_mul]
        exact ⟨by linarith [hb1.1.2, hb2.1.1], by linarith [hb1.2.2, hb2.2.1]⟩
    intro p hp q hq hpq
    rw [balancedTreePoints_succ_affine (by omega), Finset.mem_union, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_image] at hp hq
    rcases hp with (rfl | ⟨p₁, hp₁, rfl⟩) | ⟨p₁, hp₁, rfl⟩ <;>
      rcases hq with (rfl | ⟨q₁, hq₁, rfl⟩) | ⟨q₁, hq₁, rfl⟩
    · exact absurd rfl hpq
    · exact h_r_A q₁ hq₁
    · exact h_r_B q₁ hq₁
    · exact ⟨(h_r_A p₁ hp₁).1.symm, (h_r_A p₁ hp₁).2.symm⟩
    · exact inGeneralPosition_affinePt one_ne_zero 1 0 ih _ (Finset.mem_image_of_mem _ hp₁)
        _ (Finset.mem_image_of_mem _ hq₁) hpq
    · exact h_A_B p₁ hp₁ q₁ hq₁
    · exact ⟨(h_r_B p₁ hp₁).1.symm, (h_r_B p₁ hp₁).2.symm⟩
    · exact ⟨(h_A_B q₁ hq₁ p₁ hp₁).1.symm, (h_A_B q₁ hq₁ p₁ hp₁).2.symm⟩
    · exact inGeneralPosition_affinePt one_ne_zero _ _ ih _ (Finset.mem_image_of_mem _ hp₁)
        _ (Finset.mem_image_of_mem _ hq₁) hpq

/-- `balancedTreePoints k` avoids `231`. -/
theorem avoids231_balancedTreePoints :
    ∀ (k : ℕ), PointSetAvoidsPattern (balancedTreePoints k) pattern231
  | 0 => by rintro ⟨f, hf, _, _⟩; have := hf 0; simp [balancedTreePoints_zero] at this
  | 1 => by
    rintro ⟨f, hf, hfx, _⟩; have h0 := hf 0; have h1 := hf 1
    rw [balancedTreePoints_one, Finset.mem_singleton] at h0 h1
    have hlt := hfx 0 1 (by decide); rw [h0, h1] at hlt; exact lt_irrefl _ hlt
  | m + 2 => by
    have ih := avoids231_balancedTreePoints (m + 1); have hcast := pow2_sub_one_cast (m + 1)
    let s : ℝ := ((2 ^ (m + 1) : ℕ) : ℝ); let root : Point2 := mkPoint2 1 s
    let A : Finset Point2 := (balancedTreePoints (m + 1)).image (affinePt 1 1 0)
    let B : Finset Point2 := (balancedTreePoints (m + 1)).image (affinePt 1 s s)
    have hA_box : ∀ p ∈ A, xCoord p ∈ Set.Icc (2 : ℝ) s ∧ yCoord p ∈ Set.Icc (1 : ℝ) (s - 1) := by
      intro p hp; rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      have hqb := balancedTreePoints_bounds (m + 1) hq
      simp only [xCoord_affinePt, yCoord_affinePt, one_mul, zero_add, Set.mem_Icc] at hqb ⊢
      exact ⟨⟨by linarith [hqb.1.1], by linarith [hqb.1.2]⟩, ⟨hqb.2.1, by linarith [hqb.2.2]⟩⟩
    have hB_box : ∀ p ∈ B,
        xCoord p ∈ Set.Icc (s + 1) (2 * s - 1) ∧ yCoord p ∈ Set.Icc (s + 1) (2 * s - 1) := by
      intro p hp; rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      have hqb := balancedTreePoints_bounds (m + 1) hq
      simp only [xCoord_affinePt, yCoord_affinePt, one_mul, Set.mem_Icc] at hqb ⊢
      exact ⟨⟨by linarith [hqb.1.1], by linarith [hqb.1.2]⟩,
        ⟨by linarith [hqb.2.1], by linarith [hqb.2.2]⟩⟩
    rintro ⟨f, hfP, hfx, hfy⟩
    have hmem : ∀ i : Fin 3, f i = root ∨ f i ∈ A ∨ f i ∈ B := fun i ↦ by
      have hi := hfP i
      rw [balancedTreePoints_succ_affine (by omega), Finset.mem_union, Finset.mem_union,
        Finset.mem_singleton] at hi
      rcases hi with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hy01 : yCoord (f 0) < yCoord (f 1) := (hfy 0 1).mpr (by decide)
    have hy20 : yCoord (f 2) < yCoord (f 0) := (hfy 2 0).mpr (by decide)
    have hx01 : xCoord (f 0) < xCoord (f 1) := hfx 0 1 (by decide)
    have hx02 : xCoord (f 0) < xCoord (f 2) := hfx 0 2 (by decide)
    rcases hmem 0 with h0 | h0 | h0
    · have hy0 : yCoord (f 0) = s := by simp [h0, root]
      have hf1B : f 1 ∈ B := by
        rcases hmem 1 with h1 | h1 | h1
        · simp [h1, root] at hy01; linarith
        · linarith [(hA_box _ h1).2.2]
        · exact h1
      have hf2A : f 2 ∈ A := by
        rcases hmem 2 with h2 | h2 | h2
        · simp [h2, root] at hy20; linarith
        · exact h2
        · linarith [(hB_box _ h2).2.1]
      linarith [(hB_box _ hf1B).1.1, (hA_box _ hf2A).1.2, hfx 1 2 (by decide)]
    · have hf2A : f 2 ∈ A := by
        rcases hmem 2 with h2 | h2 | h2
        · simp [h2, root] at hx02; linarith [(hA_box _ h0).1.1]
        · exact h2
        · linarith [(hA_box _ h0).2.2, (hB_box _ h2).2.1]
      have hf1A : f 1 ∈ A := by
        rcases hmem 1 with h1 | h1 | h1
        · simp [h1, root] at hx01; linarith [(hA_box _ h0).1.1]
        · exact h1
        · linarith [(hB_box _ h1).1.1, (hA_box _ hf2A).1.2, hfx 1 2 (by decide)]
      exact pointSetAvoidsPattern_affinePt zero_lt_one 1 0 ih
        ⟨f, fun i ↦ by fin_cases i <;> assumption, hfx, hfy⟩
    · have hf1B : f 1 ∈ B := by
        rcases hmem 1 with h1 | h1 | h1
        · simp [h1, root] at hx01; linarith [(hB_box _ h0).1.1]
        · linarith [(hB_box _ h0).1.1, (hA_box _ h1).1.2]
        · exact h1
      have hf2B : f 2 ∈ B := by
        rcases hmem 2 with h2 | h2 | h2
        · simp [h2, root] at hx02; linarith [(hB_box _ h0).1.1]
        · linarith [(hB_box _ h0).1.1, (hA_box _ h2).1.2]
        · exact h2
      exact pointSetAvoidsPattern_affinePt zero_lt_one s s ih
        ⟨f, fun i ↦ by fin_cases i <;> assumption, hfx, hfy⟩

private noncomputable def levelPoints : ℕ → ℕ → Finset Point2
  | 0, _ => ∅
  | 1, 0 => {mkPoint2 1 1}
  | 1, _ + 1 => ∅
  | m + 2, 0 => {mkPoint2 1 ((2 ^ (m + 1) : ℕ) : ℝ)}
  | m + 2, d + 1 =>
      let s : ℝ := ((2 ^ (m + 1) : ℕ) : ℝ)
      (levelPoints (m + 1) d).image (affinePt 1 1 0) ∪
        (levelPoints (m + 1) d).image (affinePt 1 s s)

private theorem balancedTreePoints_eq_biUnion_levelPoints :
    ∀ (k : ℕ), balancedTreePoints k = (Finset.range k).biUnion (levelPoints k)
  | 0 => rfl
  | 1 => by simp [balancedTreePoints_one, levelPoints]
  | m + 2 => by
    rw [balancedTreePoints_succ_affine (by omega),
      balancedTreePoints_eq_biUnion_levelPoints (m + 1)]
    ext x; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ((hx | ⟨p, ⟨d, hd, hp⟩, rfl⟩) | ⟨p, ⟨d, hd, hp⟩, rfl⟩)
      · exact ⟨0, by omega, by simp [levelPoints, hx]⟩
      · exact ⟨d + 1, by omega, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)⟩
      · exact ⟨d + 1, by omega, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩
    · rintro ⟨d, hd, hxd⟩; cases d with
      | zero => simp only [levelPoints, Finset.mem_singleton] at hxd; exact Or.inl (Or.inl hxd)
      | succ d' =>
        dsimp only [levelPoints] at hxd; simp only [Finset.mem_union, Finset.mem_image] at hxd
        rcases hxd with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
        · exact Or.inl (Or.inr ⟨p, ⟨d', by omega, hp⟩, rfl⟩)
        · exact Or.inr ⟨p, ⟨d', by omega, hp⟩, rfl⟩

private theorem levelPoints_subset {k d : ℕ} (hd : d < k) :
    levelPoints k d ⊆ balancedTreePoints k := by
  rw [balancedTreePoints_eq_biUnion_levelPoints]
  exact Finset.subset_biUnion_of_mem (levelPoints k) (Finset.mem_range.mpr hd)

private theorem levelPoints_pairwiseDisjoint :
    ∀ (k : ℕ), ((Finset.range k : Finset ℕ) : Set ℕ).PairwiseDisjoint (levelPoints k)
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have ih := levelPoints_pairwiseDisjoint (m + 1); have hcast := pow2_sub_one_cast (m + 1)
    have h0_succ : ∀ d' < m + 1,
        Disjoint (levelPoints (m + 2) 0) (levelPoints (m + 2) (d' + 1)) := fun d' hd' ↦ by
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      simp only [levelPoints, Finset.mem_singleton, Finset.mem_union, Finset.mem_image] at hx₁ hx₂
      subst hx₁; rcases hx₂ with ⟨p, hp, heq⟩ | ⟨p, hp, heq⟩ <;>
        (have hpb := balancedTreePoints_bounds (m + 1) (levelPoints_subset (by omega) hp)
         have hx := congrArg xCoord heq; simp only [xCoord_affinePt, xCoord_mkPoint2, one_mul] at hx
         linarith [hpb.1.1])
    intro d₁ hd₁ d₂ hd₂ hne; rw [Finset.coe_range, Set.mem_Iio] at hd₁ hd₂
    change Disjoint (levelPoints (m + 2) d₁) (levelPoints (m + 2) d₂)
    cases d₁ with
    | zero => cases d₂ with
      | zero => exact absurd rfl hne
      | succ d₂' => exact h0_succ d₂' (by omega)
    | succ d₁' => cases d₂ with
      | zero => exact (h0_succ d₁' (by omega)).symm
      | succ d₂' =>
        have hdisj := ih (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : d₁' < m + 1)))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : d₂' < m + 1))) (by omega)
        rw [Finset.disjoint_left]; intro x hx₁ hx₂
        simp only [levelPoints, Finset.mem_union, Finset.mem_image] at hx₁ hx₂
        rcases hx₁ with ⟨p₁, hp₁, rfl⟩ | ⟨p₁, hp₁, rfl⟩ <;>
          rcases hx₂ with ⟨p₂, hp₂, heq⟩ | ⟨p₂, hp₂, heq⟩
        · exact Finset.disjoint_left.mp hdisj hp₁
            ((affinePt_injective one_ne_zero 1 0 heq.symm) ▸ hp₂)
        · have hb1 := balancedTreePoints_bounds (m + 1) (levelPoints_subset (by omega) hp₁)
          have hb2 := balancedTreePoints_bounds (m + 1) (levelPoints_subset (by omega) hp₂)
          have hx := congrArg xCoord heq; simp only [xCoord_affinePt, one_mul] at hx
          linarith [hb1.1.2, hb2.1.1, hcast]
        · have hb1 := balancedTreePoints_bounds (m + 1) (levelPoints_subset (by omega) hp₁)
          have hb2 := balancedTreePoints_bounds (m + 1) (levelPoints_subset (by omega) hp₂)
          have hx := congrArg xCoord heq; simp only [xCoord_affinePt, one_mul] at hx
          linarith [hb1.1.1, hb2.1.2, hcast]
        · exact Finset.disjoint_left.mp hdisj hp₁
            ((affinePt_injective one_ne_zero _ _ heq.symm) ▸ hp₂)

private theorem card_levelPoints :
    ∀ (k d : ℕ), d < k → (levelPoints k d).card = 2 ^ d
  | 0, _, hd => by omega
  | 1, 0, _ => rfl
  | 1, _ + 1, hd => by omega
  | m + 2, 0, _ => rfl
  | m + 2, d + 1, hd => by
    simp only [levelPoints]; have hcast := pow2_sub_one_cast (m + 1)
    have hdisj : Disjoint ((levelPoints (m + 1) d).image (affinePt 1 1 0))
        ((levelPoints (m + 1) d).image
          (affinePt 1 ((2 ^ (m + 1) : ℕ) : ℝ) ((2 ^ (m + 1) : ℕ) : ℝ))) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨p₂, hp₂, heq⟩
      have hb1 := balancedTreePoints_bounds (m + 1) (levelPoints_subset (by omega) hp₁)
      have hb2 := balancedTreePoints_bounds (m + 1) (levelPoints_subset (by omega) hp₂)
      have hx := congrArg xCoord heq; simp only [xCoord_affinePt, one_mul] at hx
      linarith [hb1.1.2, hb2.1.1, hcast]
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (affinePt_injective one_ne_zero _ _),
      Finset.card_image_of_injective _ (affinePt_injective one_ne_zero _ _),
      card_levelPoints (m + 1) d (by omega), pow_succ']; ring

private theorem balancedTreePoints_root_sep :
    ∀ (k : ℕ), 1 ≤ k → ∀ p ∈ balancedTreePoints k,
      ((2 ^ (k - 1) : ℕ) : ℝ) ≤ xCoord p ∨
      ((2 ^ (k - 1) : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) - yCoord p
  | 0, _, _, _ => by omega
  | 1, _, p, hp => by rw [balancedTreePoints_one, Finset.mem_singleton] at hp; subst hp; left; simp
  | m + 2, _, p, hp => by
    rw [show m + 2 - 1 = m + 1 by omega]
    rw [balancedTreePoints_succ_affine (by omega), Finset.mem_union, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_image] at hp
    have hpow_succ := pow2_succ_cast (m + 1)
    rcases hp with (rfl | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
    · right; simp only [yCoord_mkPoint2]; linarith
    · right; have hyq := (balancedTreePoints_bounds (m + 1) hq).2.2
      have hcast := pow2_sub_one_cast (m + 1)
      simp only [yCoord_affinePt, one_mul, zero_add]; linarith
    · left; have hxq := (balancedTreePoints_bounds (m + 1) hq).1.1
      simp only [xCoord_affinePt, one_mul]; linarith

private theorem levelPoints_x_le_and_max_ge :
    ∀ (k d : ℕ), d < k → ∀ p ∈ levelPoints k d,
      xCoord p ≤ ((2 ^ k - 2 ^ (k - 1 - d) : ℕ) : ℝ) ∧
      (((2 ^ (k - 1 - d) : ℕ) : ℝ) ≤ xCoord p ∨ ((2 ^ (k - 1 - d) : ℕ) : ℝ) ≤ yCoord p)
  | 0, _, hd, _, _ => by omega
  | 1, 0, _, p, hp => by
    simp only [levelPoints, Finset.mem_singleton] at hp; subst hp; exact ⟨by simp, Or.inl (by simp)⟩
  | 1, _ + 1, hd, _, _ => by omega
  | m + 2, 0, _, p, hp => by
    simp only [levelPoints, Finset.mem_singleton] at hp; subst hp
    rw [show m + 2 - 1 - 0 = m + 1 by omega]
    have hcast_sub : ((2 ^ (m + 2) - 2 ^ (m + 1) : ℕ) : ℝ) = ((2 ^ (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by rw [pow_succ]; omega : 2 ^ (m + 2) - 2 ^ (m + 1) = 2 ^ (m + 1))
    have hcast_ge : (2 : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_self_pow (by omega) 2
    refine ⟨?_, Or.inr (by simp)⟩; simp only [xCoord_mkPoint2, hcast_sub]; linarith
  | m + 2, d + 1, hd, p, hp => by
    simp only [levelPoints, Finset.mem_union, Finset.mem_image] at hp
    rw [show m + 2 - 1 - (d + 1) = m + 1 - 1 - d by omega]
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · rcases levelPoints_x_le_and_max_ge (m + 1) d (by omega) q hq with ⟨hxq, hmaxq⟩
      have hcast : ((2 ^ (m + 1) - 2 ^ (m + 1 - 1 - d) : ℕ) : ℝ) + 1 ≤
          ((2 ^ (m + 2) - 2 ^ (m + 1 - 1 - d) : ℕ) : ℝ) := by
        exact_mod_cast (by
          have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
          have h2 : 2 ^ (m + 1 - 1 - d) ≤ 2 ^ (m + 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          rw [show m + 2 = (m + 1) + 1 by omega, pow_succ']; omega :
          2 ^ (m + 1) - 2 ^ (m + 1 - 1 - d) + 1 ≤ 2 ^ (m + 2) - 2 ^ (m + 1 - 1 - d))
      simp only [xCoord_affinePt, yCoord_affinePt, one_mul, zero_add]
      exact ⟨by linarith, hmaxq.imp (fun hx ↦ by linarith) id⟩
    · rcases levelPoints_x_le_and_max_ge (m + 1) d (by omega) q hq with ⟨hxq, _⟩
      have hcast : ((2 ^ (m + 1) - 2 ^ (m + 1 - 1 - d) : ℕ) : ℝ) + ((2 ^ (m + 1) : ℕ) : ℝ) =
          ((2 ^ (m + 2) - 2 ^ (m + 1 - 1 - d) : ℕ) : ℝ) := by
        exact_mod_cast (by
          have h1 : 2 ^ (m + 1 - 1 - d) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          rw [show m + 2 = (m + 1) + 1 by omega, pow_succ']; omega :
          2 ^ (m + 1) - 2 ^ (m + 1 - 1 - d) + 2 ^ (m + 1) = 2 ^ (m + 2) - 2 ^ (m + 1 - 1 - d))
      have hcast2 : ((2 ^ (m + 1 - 1 - d) : ℕ) : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) :=
        pow2_le_cast (by omega)
      have hxq1 : 1 ≤ xCoord q :=
        (balancedTreePoints_bounds (m + 1) (levelPoints_subset (by omega) hq)).1.1
      simp only [xCoord_affinePt, yCoord_affinePt, one_mul]
      exact ⟨by linarith, Or.inl (by linarith)⟩

private theorem levelPoints_dist_ge :
    ∀ (k d : ℕ), d < k → ∀ p ∈ levelPoints k d, ∀ q ∈ (balancedTreePoints k).erase p,
      ((2 ^ (k - 2 - d) : ℕ) : ℝ) ≤ dist p q
  | 0, _, hd, _, _, _, _ => by omega
  | 1, 0, _, p, hp, q, hq => by
    simp only [levelPoints, Finset.mem_singleton] at hp; subst hp
    simp [balancedTreePoints_one] at hq
  | 1, _ + 1, hd, _, _, _, _ => by omega
  | m + 2, 0, _, p, hp, q, hq => by
    simp only [levelPoints, Finset.mem_singleton] at hp; subst hp
    rw [show m + 2 - 2 - 0 = m by omega]
    rw [Finset.mem_erase, balancedTreePoints_succ_affine (by omega), Finset.mem_union,
      Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_image] at hq
    have hcast := pow2_sub_one_cast (m + 1)
    rcases hq with ⟨hqne, (rfl | ⟨q₁, hq₁, rfl⟩) | ⟨q₁, hq₁, rfl⟩⟩
    · exact absurd rfl hqne
    · have hsep := balancedTreePoints_root_sep (m + 1) (by omega) q₁ hq₁
      rw [show m + 1 - 1 = m by omega] at hsep; have hpow_succ := pow2_succ_cast m
      rcases hsep with hx | hy
      · exact xCoord_sub_le_dist
          (by simp only [xCoord_affinePt, xCoord_mkPoint2, one_mul]; linarith)
      · rw [dist_comm]; exact yCoord_sub_le_dist
          (by simp only [yCoord_affinePt, yCoord_mkPoint2, one_mul, zero_add]; linarith)
    · have hpow_le : ((2 ^ m : ℕ) : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := pow2_le_cast (by omega)
      exact xCoord_sub_le_dist (by
        simp only [xCoord_affinePt, xCoord_mkPoint2, one_mul]
        linarith [(balancedTreePoints_bounds (m + 1) hq₁).1.1])
  | m + 2, d + 1, hd, p, hp, q, hq => by
    rw [show m + 2 - 2 - (d + 1) = m + 1 - 2 - d by omega]
    simp only [levelPoints, Finset.mem_union, Finset.mem_image] at hp
    rw [Finset.mem_erase, balancedTreePoints_succ_affine (by omega), Finset.mem_union,
      Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_image] at hq
    have hpow_le : ((2 ^ (m + 1 - 2 - d) : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := pow2_le_cast (by omega)
    rcases hp with ⟨p₁, hp₁, rfl⟩ | ⟨p₁, hp₁, rfl⟩
    · rcases hq with ⟨hqne, (rfl | ⟨q₁, hq₁, rfl⟩) | ⟨q₁, hq₁, rfl⟩⟩
      · have hdist := levelPoints_dist_ge (m + 2) 0 (by omega)
          (mkPoint2 1 ((2 ^ (m + 1) : ℕ) : ℝ)) (by simp [levelPoints])
          (affinePt 1 1 0 p₁) (Finset.mem_erase.mpr ⟨hqne.symm, levelPoints_subset (by omega)
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp₁))⟩)
        rw [show m + 2 - 2 - 0 = m by omega] at hdist; rw [dist_comm]; exact le_trans hpow_le hdist
      · simpa [dist_affinePt zero_le_one] using levelPoints_dist_ge (m + 1) d (by omega) p₁ hp₁ q₁
          (Finset.mem_erase.mpr ⟨fun h ↦ hqne (by rw [h]), hq₁⟩)
      · have hxp1 := (levelPoints_x_le_and_max_ge (m + 1) d (by omega) p₁ hp₁).1
        have hpow_le' : ((2 ^ (m + 1 - 2 - d) : ℕ) : ℝ) ≤ ((2 ^ (m + 1 - 1 - d) : ℕ) : ℝ) :=
          pow2_le_cast (by omega)
        have hcast_sub : ((2 ^ (m + 1) - 2 ^ (m + 1 - 1 - d) : ℕ) : ℝ) +
            ((2 ^ (m + 1 - 1 - d) : ℕ) : ℝ) = ((2 ^ (m + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (Nat.pow_le_pow_right (by omega) (by omega))
        exact xCoord_sub_le_dist (by
          simp only [xCoord_affinePt, one_mul]
          linarith [(balancedTreePoints_bounds (m + 1) hq₁).1.1])
    · rcases levelPoints_x_le_and_max_ge (m + 1) d (by omega) p₁ hp₁ with ⟨_, hmaxp₁⟩
      have hp₁b := balancedTreePoints_bounds (m + 1) (levelPoints_subset (by omega) hp₁)
      have hpow_succ := pow2_succ_cast m; have hcast := pow2_sub_one_cast (m + 1)
      have hpow_le' : ((2 ^ (m + 1 - 2 - d) : ℕ) : ℝ) ≤ ((2 ^ (m + 1 - 1 - d) : ℕ) : ℝ) :=
        pow2_le_cast (by omega)
      rcases hq with ⟨hqne, (rfl | ⟨q₁, hq₁, rfl⟩) | ⟨q₁, hq₁, rfl⟩⟩
      · rw [dist_comm]; rcases hmaxp₁ with hx | hy
        · exact xCoord_sub_le_dist
            (by simp only [xCoord_affinePt, xCoord_mkPoint2, one_mul]; linarith [hp₁b.1.1])
        · exact yCoord_sub_le_dist
            (by simp only [yCoord_affinePt, yCoord_mkPoint2, one_mul]; linarith [hp₁b.2.1])
      · have hq₁b := balancedTreePoints_bounds (m + 1) hq₁; rw [dist_comm]
        rcases hmaxp₁ with hx | hy
        · exact xCoord_sub_le_dist (by simp only [xCoord_affinePt, one_mul]; linarith [hq₁b.1.2])
        · exact yCoord_sub_le_dist (by simp only [yCoord_affinePt, one_mul]; linarith [hq₁b.2.2])
      · simpa [dist_affinePt zero_le_one] using levelPoints_dist_ge (m + 1) d (by omega) p₁ hp₁ q₁
          (Finset.mem_erase.mpr ⟨fun h ↦ hqne (by rw [h]), hq₁⟩)

/-- For `k ≥ 2`, `NN(balancedTreePoints k) ≥ k * 2^{k-2}`. -/
theorem nearestNeighborSum_balancedTreePoints_ge {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) * ((2 ^ (k - 2) : ℕ) : ℝ) ≤ nearestNeighborSum (balancedTreePoints k) := by
  classical
  rw [nearestNeighborSum_def, balancedTreePoints_eq_biUnion_levelPoints k,
    Finset.sum_biUnion (levelPoints_pairwiseDisjoint k)]
  refine (by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range] :
    (k : ℝ) * ((2 ^ (k - 2) : ℕ) : ℝ) = ∑ _d ∈ Finset.range k, ((2 ^ (k - 2) : ℕ) : ℝ)).trans_le
    (Finset.sum_le_sum fun d hd ↦ ?_)
  have hd_lt : d < k := Finset.mem_range.mp hd
  have hcast : ((2 ^ (k - 2) : ℕ) : ℝ) ≤
      ((2 ^ d : ℕ) : ℝ) * ((2 ^ (k - 2 - d) : ℕ) : ℝ) := by
    exact_mod_cast (by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega) :
      2 ^ (k - 2) ≤ 2 ^ d * 2 ^ (k - 2 - d))
  refine hcast.trans ((by rw [Finset.sum_const, nsmul_eq_mul, card_levelPoints k d hd_lt] :
      ((2 ^ d : ℕ) : ℝ) * ((2 ^ (k - 2 - d) : ℕ) : ℝ) =
        ∑ _x ∈ levelPoints k d, ((2 ^ (k - 2 - d) : ℕ) : ℝ)).trans_le
    (Finset.sum_le_sum fun x hx ↦ ?_))
  have hxP : x ∈ balancedTreePoints k := levelPoints_subset hd_lt hx
  have herase_ne : ((balancedTreePoints k).erase x).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hxP, card_balancedTreePoints]
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk; norm_num at this; omega
  rw [← balancedTreePoints_eq_biUnion_levelPoints k, nearestNeighborDist_eq_sInf herase_ne]
  refine le_csInf (by rcases herase_ne with ⟨y, hy⟩; exact ⟨dist x y, y, hy, rfl⟩) ?_
  rintro r ⟨y, hy, rfl⟩; exact levelPoints_dist_ge k d hd_lt x hx y hy

/-- **Section 7.1, Theorem `p:mst-sep-lb`**: for every `n ≥ 4`, there exists a `231`-avoiding
point set `P ⊆ [0, 1]^2` of size `n` in general position with
`TSP(P) ≥ (1 / 16) * ⌊log_2 (n + 1)⌋`. -/
theorem exists_avoids231_euclideanTSP_ge {n : ℕ} (hn : 4 ≤ n) :
    ∃ P : Finset Point2, P.card = n ∧ InGeneralPosition P ∧
      (∀ p ∈ P, p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1) ∧
      PointSetAvoidsPattern P pattern231 ∧
      (1 / 16 : ℝ) * ((Nat.log 2 (n + 1) : ℕ) : ℝ) ≤ euclideanTSP P := by
  classical
  set k := Nat.log 2 (n + 1)
  have hk2 : 2 ≤ k := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega : 2 ^ 2 ≤ n + 1)
  have hk_le : 2 ^ k ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  let M := 2 ^ k - 1
  have hMn : M ≤ n := by omega
  let R := n - M
  let scale : ℝ := 1 / ((2 ^ (k + 1) : ℕ) : ℝ); have hscale_pos : 0 < scale := by positivity
  let fScale : Point2 → Point2 := affinePt scale 0 0
  have hfScale_inj : Function.Injective fScale := affinePt_injective (ne_of_gt hscale_pos) 0 0
  let P₀ : Finset Point2 := (balancedTreePoints k).image fScale
  have hP₀_card : P₀.card = M := by
    rw [Finset.card_image_of_injective _ hfScale_inj, card_balancedTreePoints]
  have hP₀_box : ∀ q ∈ P₀, xCoord q ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      yCoord q ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    intro q hq; rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have hpb := balancedTreePoints_bounds k hp; simp only [Set.mem_Icc] at hpb
    have hpow_le : ((2 ^ k - 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
    have hpow_2 : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast (by rw [pow_succ]; ring : 2 ^ (k + 1) = 2 * 2 ^ k)
    have hmul_le : ∀ z : ℝ, z ≤ ((2 ^ k : ℕ) : ℝ) → scale * z ≤ 1 / 2 := fun z hz ↦ by
      dsimp [scale]; rw [hpow_2, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    simp only [fScale, xCoord_affinePt, yCoord_affinePt, zero_add, Set.mem_Icc]
    exact ⟨⟨mul_nonneg (le_of_lt hscale_pos) (by linarith [hpb.1.1]), hmul_le _ (by linarith)⟩,
      ⟨mul_nonneg (le_of_lt hscale_pos) (by linarith [hpb.2.1]), hmul_le _ (by linarith)⟩⟩
  let padPt : Fin R → Point2 := fun i ↦
    let c := (3 / 4 : ℝ) + (1 / 4 : ℝ) * (((i.val + 1 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ))
    mkPoint2 c c
  have hpad_box : ∀ i : Fin R, xCoord (padPt i) ∈ Set.Ioo (3 / 4 : ℝ) 1 ∧
      yCoord (padPt i) = xCoord (padPt i) := fun i ↦ by
    have hden : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) := by positivity
    have hnum : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
    have hlt : ((i.val + 1 : ℕ) : ℝ) < ((R + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by have := i.isLt; omega : i.val + 1 < R + 1)
    have hf1 := div_pos hnum hden; have hf2 := (div_lt_one hden).mpr hlt
    simp only [padPt, xCoord_mkPoint2, yCoord_mkPoint2, Set.mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, trivial⟩
  have hpad_mono : StrictMono (fun i : Fin R ↦ xCoord (padPt i)) := fun i j hij ↦ by
    have hden : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) := by positivity
    have hlt : ((i.val + 1 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ) <
        ((j.val + 1 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hden, Nat.cast_lt]; exact Nat.succ_lt_succ (Fin.lt_def.mp hij)
    simp only [padPt, xCoord_mkPoint2]; linarith
  let P₁ : Finset Point2 := Finset.univ.image padPt
  have hP₁_card : P₁.card = R := by
    rw [Finset.card_image_of_injective _ (fun i j h ↦ hpad_mono.injective (congrArg xCoord h)),
      Finset.card_univ, Fintype.card_fin]
  have hP₁_box : ∀ q ∈ P₁, xCoord q ∈ Set.Ioo (3 / 4 : ℝ) 1 ∧ yCoord q = xCoord q := fun q hq ↦ by
    rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩; exact hpad_box i
  let P : Finset Point2 := P₀ ∪ P₁
  have hdisj : Disjoint P₀ P₁ := by
    rw [Finset.disjoint_left]; intro q hq0 hq1
    linarith [(hP₀_box _ hq0).1.2, (hP₁_box _ hq1).1.1]
  have hPne : P.Nonempty := by
    rw [← Finset.card_pos, Finset.card_union_of_disjoint hdisj, hP₀_card, hP₁_card]; omega
  refine ⟨P, by rw [Finset.card_union_of_disjoint hdisj, hP₀_card, hP₁_card]; omega, ?_, ?_, ?_, ?_⟩
  · have hgp₀ := inGeneralPosition_affinePt (ne_of_gt hscale_pos) 0 0
      (inGeneralPosition_balancedTreePoints k)
    intro p hp q hq hpq
    rcases Finset.mem_union.mp hp with hp0 | hp1 <;> rcases Finset.mem_union.mp hq with hq0 | hq1
    · exact hgp₀ p hp0 q hq0 hpq
    · exact ⟨by linarith [(hP₀_box p hp0).1.2, (hP₁_box q hq1).1.1],
        by linarith [(hP₀_box p hp0).2.2, (hP₁_box q hq1).2, (hP₁_box q hq1).1.1]⟩
    · exact ⟨by linarith [(hP₀_box q hq0).1.2, (hP₁_box p hp1).1.1],
        by linarith [(hP₀_box q hq0).2.2, (hP₁_box p hp1).2, (hP₁_box p hp1).1.1]⟩
    · have hxne : xCoord p ≠ xCoord q := fun h ↦ hpq (point2_ext h
        ((hP₁_box p hp1).2.trans (h.trans (hP₁_box q hq1).2.symm)))
      exact ⟨hxne, by rw [(hP₁_box p hp1).2, (hP₁_box q hq1).2]; exact hxne⟩
  · intro p hp; change xCoord p ∈ Set.Icc (0 : ℝ) 1 ∧ yCoord p ∈ Set.Icc (0 : ℝ) 1
    rcases Finset.mem_union.mp hp with hp0 | hp1
    · exact ⟨⟨(hP₀_box p hp0).1.1, by linarith [(hP₀_box p hp0).1.2]⟩,
        ⟨(hP₀_box p hp0).2.1, by linarith [(hP₀_box p hp0).2.2]⟩⟩
    · exact ⟨⟨by linarith [(hP₁_box p hp1).1.1], le_of_lt (hP₁_box p hp1).1.2⟩,
        ⟨by rw [(hP₁_box p hp1).2]; linarith [(hP₁_box p hp1).1.1],
          by rw [(hP₁_box p hp1).2]; exact le_of_lt (hP₁_box p hp1).1.2⟩⟩
  · have hav₀ := pointSetAvoidsPattern_affinePt hscale_pos 0 0 (avoids231_balancedTreePoints k)
    rintro ⟨f, hfP, hfx, hfy⟩
    have hy20 : yCoord (f 2) < yCoord (f 0) := (hfy 2 0).mpr (by decide)
    have hx02 : xCoord (f 0) < xCoord (f 2) := hfx 0 2 (by decide)
    have hf2_P₀ : f 2 ∈ P₀ := by
      rcases Finset.mem_union.mp (hfP 2) with h2 | h2
      · exact h2
      · rcases Finset.mem_union.mp (hfP 0) with h0 | h0
        · linarith [(hP₀_box _ h0).2.2, (hP₁_box _ h2).1.1, (hP₁_box _ h2).2]
        · linarith [(hP₁_box _ h0).2, (hP₁_box _ h2).2]
    have hf0_P₀ : f 0 ∈ P₀ := (Finset.mem_union.mp (hfP 0)).resolve_right fun h0 ↦ by
      linarith [(hP₀_box _ hf2_P₀).1.2, (hP₁_box _ h0).1.1]
    have hf1_P₀ : f 1 ∈ P₀ := (Finset.mem_union.mp (hfP 1)).resolve_right fun h1 ↦ by
      linarith [(hP₀_box _ hf2_P₀).1.2, (hP₁_box _ h1).1.1, hfx 1 2 (by decide)]
    exact hav₀ ⟨f, fun i ↦ by fin_cases i <;> assumption, hfx, hfy⟩
  · have hnn_P : (1 / 8 : ℝ) * (k : ℝ) ≤ nearestNeighborSum P := by
      have hsub_sum : ∑ q ∈ P₀, nearestNeighborDist P q ≤ nearestNeighborSum P :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun q _ _ ↦
          nearestNeighborDist_nonneg P q
      have hpow_8 : ((2 ^ (k + 1) : ℕ) : ℝ) = 8 * ((2 ^ (k - 2) : ℕ) : ℝ) := by
        exact_mod_cast (by
          have : k + 1 = 3 + (k - 2) := by omega
          rw [this, pow_add]; norm_num : 2 ^ (k + 1) = 8 * 2 ^ (k - 2))
      have hpt_lb : ∀ d < k, ∀ p ∈ levelPoints k d,
          scale * ((2 ^ (k - 2 - d) : ℕ) : ℝ) ≤ nearestNeighborDist P (fScale p) := by
        intro d hd_lt p hp; have hpP : p ∈ balancedTreePoints k := levelPoints_subset hd_lt hp
        have herase_ne : ((balancedTreePoints k).erase p).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hpP, card_balancedTreePoints]
          have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk2
          norm_num at this; omega
        rcases herase_ne with ⟨p', hp'⟩
        have hq'_mem : fScale p' ∈ P.erase (fScale p) := Finset.mem_erase.mpr
          ⟨hfScale_inj.ne (Finset.ne_of_mem_erase hp'),
            Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hp'))⟩
        rw [nearestNeighborDist_eq_sInf ⟨fScale p', hq'_mem⟩]
        refine le_csInf ⟨dist (fScale p) (fScale p'), fScale p', hq'_mem, rfl⟩ ?_
        rintro _ ⟨z, hz, rfl⟩
        rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hz) with hz0 | hz1
        · rcases Finset.mem_image.mp hz0 with ⟨q', hq', rfl⟩
          rw [dist_affinePt (le_of_lt hscale_pos)]
          exact mul_le_mul_of_nonneg_left (levelPoints_dist_ge k d hd_lt p hp q'
            (Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hz (by rw [h]), hq'⟩))
            (le_of_lt hscale_pos)
        · rcases Finset.mem_image.mp hz1 with ⟨i, _, rfl⟩
          have hdz : 1 / 4 ≤ dist (fScale p) (padPt i) := xCoord_sub_le_dist (by
            linarith [(hP₀_box (fScale p) (Finset.mem_image_of_mem _ hpP)).1.2, (hpad_box i).1.1])
          have hsc_le : scale * ((2 ^ (k - 2 - d) : ℕ) : ℝ) ≤ 1 / 8 :=
            (mul_le_mul_of_nonneg_left (pow2_le_cast (Nat.sub_le (k - 2) d))
              (le_of_lt hscale_pos)).trans
              (by dsimp [scale]; rw [hpow_8]; field_simp; exact le_rfl)
          linarith
      have hsum_P₀ : (1 / 8 : ℝ) * (k : ℝ) ≤ ∑ q ∈ P₀, nearestNeighborDist P q := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ hfScale_inj h)]
        nth_rw 1 [balancedTreePoints_eq_biUnion_levelPoints k]
        rw [Finset.sum_biUnion (levelPoints_pairwiseDisjoint k)]
        calc (1 / 8 : ℝ) * (k : ℝ)
          _ = ∑ _d ∈ Finset.range k, scale * ((2 ^ (k - 2) : ℕ) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
              dsimp [scale]; rw [hpow_8]; field_simp
          _ ≤ ∑ d ∈ Finset.range k, ∑ p ∈ levelPoints k d, nearestNeighborDist P (fScale p) := by
              refine Finset.sum_le_sum fun d hd ↦ ?_
              have hd_lt : d < k := Finset.mem_range.mp hd
              have hcast : ((2 ^ (k - 2) : ℕ) : ℝ) ≤
                  ((2 ^ d : ℕ) : ℝ) * ((2 ^ (k - 2 - d) : ℕ) : ℝ) := by
                exact_mod_cast (by
                  rw [← pow_add]; exact Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega) :
                  2 ^ (k - 2) ≤ 2 ^ d * 2 ^ (k - 2 - d))
              calc scale * ((2 ^ (k - 2) : ℕ) : ℝ)
                _ ≤ scale * (((2 ^ d : ℕ) : ℝ) * ((2 ^ (k - 2 - d) : ℕ) : ℝ)) :=
                    mul_le_mul_of_nonneg_left hcast (le_of_lt hscale_pos)
                _ = ∑ _p ∈ levelPoints k d, scale * ((2 ^ (k - 2 - d) : ℕ) : ℝ) := by
                    rw [Finset.sum_const, nsmul_eq_mul, card_levelPoints k d hd_lt]; ring
                _ ≤ ∑ p ∈ levelPoints k d, nearestNeighborDist P (fScale p) :=
                    Finset.sum_le_sum fun p hp ↦ hpt_lb d hd_lt p hp
      exact le_trans hsum_P₀ hsub_sum
    have h1 := half_nearestNeighborSum_le_euclideanMST hPne
    have h2 := euclideanMST_le_euclideanTSP hPne; linarith

/-- Corollary of `exists_avoids231_euclideanTSP_ge` expressed with `Real.log n`. -/
theorem exists_avoids231_euclideanTSP_ge_log {n : ℕ} (hn : 4 ≤ n) :
    ∃ P : Finset Point2, P.card = n ∧ InGeneralPosition P ∧
      (∀ p ∈ P, p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1) ∧
      PointSetAvoidsPattern P pattern231 ∧
      (1 / 32 : ℝ) * (Real.log (n : ℝ) / Real.log 2) ≤ euclideanTSP P := by
  rcases exists_avoids231_euclideanTSP_ge hn with ⟨P, hcard, hgp, h01, hav, hlb⟩
  refine ⟨P, hcard, hgp, h01, hav, ?_⟩
  set k := Nat.log 2 (n + 1)
  have hk2 : 2 ≤ k := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega : 2 ^ 2 ≤ n + 1)
  have hlt_real : (n : ℝ) < ((2 : ℝ) ^ (k + 1)) := by
    have hlog := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n + 1)
    exact_mod_cast (by omega : n < 2 ^ (Nat.log 2 (n + 1) + 1))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hdiv_le : Real.log (n : ℝ) / Real.log 2 ≤ 2 * (k : ℝ) := by
    rw [div_le_iff₀ hlog2_pos]
    calc Real.log (n : ℝ)
      _ ≤ Real.log ((2 : ℝ) ^ (k + 1)) := le_of_lt (Real.log_lt_log (by positivity) hlt_real)
      _ = ((k + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ = ((k : ℝ) + 1) * Real.log 2 := by rw [hk1]
      _ ≤ (2 * (k : ℝ)) * Real.log 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlog2_pos)
  linarith


end Papers.arxiv_2310_04236
