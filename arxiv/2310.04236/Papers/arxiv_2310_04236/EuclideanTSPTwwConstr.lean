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

public import Papers.arxiv_2310_04236.EuclideanTSPLower
import Papers.arxiv_2310_04236.KServerLower
import Papers.arxiv_2310_04236.KServer231Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Grid Inflation Construction and Nearest-Neighbor Steiner Bound (Section 7.2)

Formalization of Section 7.2 (**Lemma `p:mst-tww-constr`** and **Theorem `p:mst-tww-lb`**) of
Berendsohn, Kozma, and Opler (`arXiv:2310.04236v1`), under standard Lean axioms:
- `half_nearestNeighborSum_le_euclideanSteinerTree`: `(1 / 2) * NN(P) ≤ MStT(P)` for every finite
  planar point set `P` with `2 ≤ P.card`, via disjoint half-nearest-neighbor balls.
- `scaledCanonicalGrid` and `gridInflationPoints`: the scaled `d × d` canonical grid
  `G_d ⊆ [0, 1]^2`
  and its `t`-step iterated grid inflation `P^d_t` of size `d^{2t}` and twin-width `d`
  (`pointSetTwinWidth_scaledCanonicalGrid`, `pointSetTwinWidth_gridInflationPoints`).
- **Lemma `p:mst-tww-constr`** (`euclideanSteinerTree_gridInflation_ge`):
  `MStT(P^d_t) ≥ (d / 5) * t` for all `d ≥ 40` and `t ≥ 1`.
- **Theorem `p:mst-tww-lb`** (`exists_twinWidth_euclideanTSP_ge`):
  for all `d ≥ 2` and `n ≥ d^2`, there exists an `n`-point set `P ⊆ [0, 1]^2` in general position
  with `pointSetTwinWidth P = d` and `TSP(P) = Ω((d / log d) * log n)`.
-/

public section

namespace Papers.arxiv_2310_04236

/-! ### 1. Steiner Tree Lower Bound from Nearest-Neighbor Sum (`NN(P) / 2 ≤ MStT(P)`) -/

private theorem sum_interval_lengths_le {α : Type*} (s : Finset α) (a b : α → ℝ) :
    ∀ {L : ℝ}, 0 ≤ L → (∀ i ∈ s, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ L) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) →
      ∑ i ∈ s, (b i - a i) ≤ L := by
  classical
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    intro L hL hab hdisj
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp [hL]
    · rcases Finset.exists_max_image s b hne with ⟨x, hx, hxmax⟩
      let s' := (s.erase x).filter fun i ↦ a i < b i
      have hsub : s' ⊆ s.erase x := Finset.filter_subset _ _
      have hlt : s'.card < n :=
        (Finset.card_le_card hsub).trans_lt (hcard ▸ Finset.card_erase_lt_of_mem hx)
      have hsum : ∑ i ∈ s.erase x, (b i - a i) = ∑ i ∈ s', (b i - a i) :=
        (Finset.sum_subset hsub fun i hi hni ↦ by
          have := hab i (Finset.mem_of_mem_erase hi)
          have : ¬ a i < b i := fun h ↦ hni (Finset.mem_filter.mpr ⟨hi, h⟩)
          linarith).symm
      rw [← Finset.add_sum_erase s (fun i ↦ b i - a i) hx, hsum]
      have hdisj' := fun i hi j hj hij ↦
        hdisj i (Finset.mem_of_mem_erase (hsub hi)) j (Finset.mem_of_mem_erase (hsub hj)) hij
      by_cases hxe : a x = b x
      · rw [hxe, sub_self, zero_add]
        exact ih _ hlt s' rfl hL (fun i hi ↦ hab i (Finset.mem_of_mem_erase (hsub hi))) hdisj'
      · have hs' : ∑ i ∈ s', (b i - a i) ≤ a x := ih _ hlt s' rfl (hab x hx).1 (fun i hi ↦ by
          have hi' := Finset.mem_filter.mp hi; have him := Finset.mem_of_mem_erase hi'.1
          refine ⟨(hab i him).1, (hab i him).2.1, ?_⟩
          by_contra h; push Not at h
          exact Set.disjoint_left.mp (hdisj x hx i him (Finset.ne_of_mem_erase hi'.1).symm)
            (show (max (a x) (a i) + b i) / 2 ∈ Set.Ioo (a x) (b x) from
              ⟨by linarith [le_max_left (a x) (a i), max_lt h hi'.2],
               by linarith [hxmax i him, max_lt h hi'.2]⟩)
            ⟨by linarith [le_max_right (a x) (a i), max_lt h hi'.2], by linarith [max_lt h hi'.2]⟩)
          hdisj'
        linarith [(hab x hx).2.2]

private theorem nnHalfBall_disjoint {P : Finset Point2} {p q : Point2}
    (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q) (z : Point2) :
    ¬ (dist p z < nearestNeighborDist P p / 2 ∧ dist q z < nearestNeighborDist P q / 2) := by
  rintro ⟨hzp, hzq⟩
  have hle : ∀ {a b : Point2}, a ∈ P → b ∈ P → a ≠ b → nearestNeighborDist P a ≤ dist a b :=
    fun {a b} _ hb hab ↦ by
      have hm : b ∈ P.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      rw [nearestNeighborDist_eq_sInf ⟨b, hm⟩]
      exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact dist_nonneg⟩ ⟨b, hm, rfl⟩
  linarith [hle hp hq hpq, hle hq hp hpq.symm, dist_comm p q,
    show dist p q ≤ dist p z + dist q z by simpa [dist_comm q z] using dist_triangle p z q]

/-- Point at affine parameter `s` along segment from `u` to `v`. -/
@[expose] noncomputable def segPt (u v : Point2) (s : ℝ) : Point2 := u + s • (v - u)

theorem segPt_def (u v : Point2) (s : ℝ) : segPt u v s = u + s • (v - u) := rfl

theorem dist_segPt (u v : Point2) (s₁ s₂ : ℝ) :
    dist (segPt u v s₁) (segPt u v s₂) = |s₁ - s₂| * dist u v := by
  have hdiff : segPt u v s₁ - segPt u v s₂ = (s₁ - s₂) • (v - u) := by
    simp only [segPt, add_sub_add_left_eq_sub, ← sub_smul]
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm v u]

private theorem dist_sq_segArc {u v : Point2} {L : ℝ} (hL : L = dist u v) (hLpos : 0 < L)
    (p : Point2) (s : ℝ) :
    let c : ℝ := inner ℝ (u - p) ((1 / L) • (v - u))
    dist p (segPt u v (s / L)) ^ 2 = (s + c) ^ 2 + (dist p u ^ 2 - c ^ 2) := by
  intro c; let e : Point2 := (1 / L) • (v - u)
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hLpos), ← dist_eq_norm,
      dist_comm v u, ← hL, one_div_mul_cancel (ne_of_gt hLpos)]
  have hdiff : segPt u v (s / L) - p = (u - p) + s • e := by
    dsimp only [segPt, e]; rw [smul_smul, mul_one_div, add_sub_right_comm]
  rw [dist_comm, dist_eq_norm, hdiff, norm_add_sq_real, inner_smul_right, norm_smul,
    Real.norm_eq_abs, he, mul_one, sq_abs, ← dist_eq_norm, dist_comm u p]
  dsimp [c, e]; ring

private theorem seg_potential_sum_le {P : Finset Point2} (u v : Point2) :
    ∑ p ∈ P, |min (dist p u) (nearestNeighborDist P p / 2) -
      min (dist p v) (nearestNeighborDist P p / 2)| ≤ dist u v := by
  by_cases huv : u = v
  · subst huv; simp
  · set L : ℝ := dist u v; have hLpos : 0 < L := dist_pos.mpr huv
    let g : ℝ → Point2 := fun s ↦ segPt u v (s / L)
    let r : Point2 → ℝ := fun p ↦ nearestNeighborDist P p / 2
    let c : Point2 → ℝ := fun p ↦ inner ℝ (u - p) ((1 / L) • (v - u))
    let Δ : Point2 → ℝ := fun p ↦ r p ^ 2 - (dist p u ^ 2 - c p ^ 2)
    let δ : Point2 → ℝ := fun p ↦ if 0 < Δ p then Real.sqrt (Δ p) else 0
    let a : Point2 → ℝ := fun p ↦ max 0 (min L (-c p - δ p))
    let b : Point2 → ℝ := fun p ↦ max 0 (min L (-c p + δ p))
    have hr_nn : ∀ p, 0 ≤ r p := fun p ↦ div_nonneg (nearestNeighborDist_nonneg P p) zero_le_two
    have hquad : ∀ p s, dist p (g s) < r p ↔ 0 < Δ p ∧ s ∈ Set.Ioo (-c p - δ p) (-c p + δ p) :=
      fun p s ↦ by
      have hsq := dist_sq_segArc (rfl : L = dist u v) hLpos p s; dsimp only at hsq
      have hlt : dist p (g s) < r p ↔ dist p (g s) ^ 2 < r p ^ 2 :=
        ⟨fun h ↦ sq_lt_sq.mpr (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg (hr_nn p)]),
         fun h ↦ by nlinarith [dist_nonneg (x := p) (y := g s), hr_nn p]⟩
      have hδ_of : 0 < Δ p → δ p = Real.sqrt (Δ p) ∧ 0 < δ p := fun hΔ ↦ by
        have h : δ p = Real.sqrt (Δ p) := by simp [δ, hΔ]
        exact ⟨h, h ▸ Real.sqrt_pos.mpr hΔ⟩
      rw [hlt, hsq]; constructor
      · intro h; have hΔ : 0 < Δ p := by dsimp [Δ]; nlinarith [sq_nonneg (s + c p)]
        rcases hδ_of hΔ with ⟨hδ, hδp⟩
        have habs : |s + c p| < |δ p| :=
          sq_lt_sq.mp (by rw [hδ, Real.sq_sqrt hΔ.le]; dsimp [Δ]; linarith)
        rw [abs_of_pos hδp, abs_lt] at habs; exact ⟨hΔ, by linarith, by linarith⟩
      · rintro ⟨hΔ, hs1, hs2⟩; rcases hδ_of hΔ with ⟨hδ, hδp⟩
        have h1 : (s + c p) ^ 2 < δ p ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_pos hδp, abs_lt]; exact ⟨by linarith, by linarith⟩)
        rw [hδ, Real.sq_sqrt hΔ.le] at h1; dsimp [Δ] at h1; linarith
    have hab : ∀ p, 0 ≤ a p ∧ a p ≤ b p ∧ b p ≤ L := fun p ↦
      ⟨le_max_left 0 _, max_le_max_left 0 (min_le_min_left L (by
        have : 0 ≤ δ p := by dsimp [δ]; split_ifs <;> [exact Real.sqrt_nonneg _; exact le_rfl]
        linarith)), max_le hLpos.le (min_le_left L _)⟩
    have hball : ∀ p {s}, s ∈ Set.Ioo (a p) (b p) → dist p (g s) < r p := fun p {s} ⟨hsa, hsb⟩ ↦ by
      have hΔ : 0 < Δ p := by
        by_contra hle; have hδ0 : δ p = 0 := ite_eq_right_iff.mpr fun h' ↦ absurd h' hle
        have : a p = b p := by simp [a, b, hδ0]
        linarith
      refine (hquad p s).mpr ⟨hΔ, ?_, (lt_min_iff.mp ((lt_max_iff.mp hsb).resolve_left
        (not_lt.mpr (lt_of_le_of_lt (hab p).1 hsa).le))).2⟩
      rcases min_lt_iff.mp (max_lt_iff.mp hsa).2 with h | h
      · linarith [(hab p).2.2]
      · exact h
    let Φ : Point2 → ℝ → ℝ := fun p s ↦ min (dist p (g s)) (r p)
    have hterm : ∀ p, |min (dist p u) (r p) - min (dist p v) (r p)| ≤ b p - a p := fun p ↦ by
      have h0 : Φ p 0 = Φ p (a p) := by
        by_cases ha0 : a p = 0
        · rw [ha0]
        · have ha_le : a p ≤ -c p - δ p := by
            have hap : 0 < a p := lt_of_le_of_ne (hab p).1 (Ne.symm ha0)
            dsimp [a] at hap ⊢
            rw [max_eq_right ((lt_max_iff.mp hap).resolve_left (lt_irrefl 0)).le]
            exact min_le_right L _
          have hcl : ∀ s ≤ -c p - δ p, Φ p s = r p := fun s hs ↦
            min_eq_right (not_lt.mp fun hlt ↦ by linarith [((hquad p s).mp hlt).2.1])
          rw [hcl 0 (by linarith [(hab p).1]), hcl (a p) ha_le]
      have hL_eq : Φ p (b p) = Φ p L := by
        by_cases hbL : b p = L
        · rw [hbL]
        · have hlt : -c p + δ p < L := (min_lt_iff.mp (max_lt_iff.mp
            (lt_of_le_of_ne (hab p).2.2 hbL)).2).resolve_left (lt_irrefl L)
          have hcr : ∀ s, -c p + δ p ≤ s → Φ p s = r p := fun s hs ↦
            min_eq_right (not_lt.mp fun hlt ↦ by linarith [((hquad p s).mp hlt).2.2])
          rw [hcr (b p) (by dsimp [b]; rw [min_eq_right hlt.le]; exact le_max_right 0 _),
            hcr L hlt.le]
      rw [show min (dist p u) (r p) = Φ p 0 by simp [Φ, g, segPt],
        show min (dist p v) (r p) = Φ p L by simp [Φ, g, segPt, div_self (ne_of_gt hLpos)],
        h0, ← hL_eq]
      have hlip : ∀ x y : ℝ, |min x (r p) - min y (r p)| ≤ |x - y| := fun x y ↦ by
        rw [abs_le]; rcases le_total x (r p) with h | h <;> rcases le_total y (r p) with h' | h' <;>
          simp only [min_eq_left, min_eq_right, *] <;> constructor <;>
          linarith [neg_abs_le (x - y), le_abs_self (x - y), abs_nonneg (x - y)]
      calc |Φ p (a p) - Φ p (b p)|
        _ ≤ |dist p (g (a p)) - dist p (g (b p))| := hlip _ _
        _ ≤ dist (g (a p)) (g (b p)) := by
            rw [dist_comm p (g (a p)), dist_comm p (g (b p))]; exact abs_dist_sub_le _ _ p
        _ = b p - a p := by
            dsimp [g]; rw [dist_segPt, ← sub_div, abs_div, abs_of_pos hLpos,
              div_mul_cancel₀ _ (ne_of_gt hLpos), abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr (hab p).2.1)]
    exact (Finset.sum_le_sum fun p _ ↦ hterm p).trans
      (sum_interval_lengths_le P a b hLpos.le (fun p _ ↦ hab p) fun p hp q hq hpq ↦
        Set.disjoint_left.mpr fun s hsp hsq ↦
          nnHalfBall_disjoint hp hq hpq (g s) ⟨hball p hsp, hball q hsq⟩)

private theorem abs_sub_le_walk_edges_sum {V : Type*} {G : SimpleGraph V} (f : V → ℝ) :
    ∀ {a b : V} (w : G.Walk a b),
      |f a - f b| ≤
        (w.edges.map (Sym2.lift ⟨fun x y ↦ |f x - f y|, fun _ _ ↦ abs_sub_comm _ _⟩)).sum
  | _, _, .nil => by simp
  | u, b, @SimpleGraph.Walk.cons _ _ _ v _ _ w => by
      have ih := abs_sub_le_walk_edges_sum f w
      simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, Sym2.lift_mk]
      linarith [abs_sub_le (f u) (f v) (f b)]

/-- For every finite planar point set `P` with `2 ≤ P.card`, the minimum Euclidean Steiner tree
weight is at least half the nearest-neighbor sum: `(1 / 2) * NN(P) ≤ MStT(P)`. -/
theorem half_nearestNeighborSum_le_euclideanSteinerTree {P : Finset Point2} (hP2 : 2 ≤ P.card) :
    (1 / 2 : ℝ) * nearestNeighborSum P ≤ euclideanSteinerTree P := by
  classical
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  have : Nonempty ↥P := hPne.to_subtype
  rcases (SimpleGraph.connected_top (V := ↥P)).exists_isTree_le with ⟨T₀, _, hT₀⟩
  rw [euclideanSteinerTree_def]
  refine le_csInf ⟨euclideanGraphWeight P T₀, P, Finset.Subset.refl P, hPne, T₀, hT₀, rfl⟩ ?_
  rintro w ⟨S, hPS, _, T, hT, rfl⟩
  let _inst : Fintype ↑T.edgeSet :=
    @Subtype.fintype (Sym2 ↥S) (· ∈ T.edgeSet) (Classical.decPred _) inferInstance
  let r : Point2 → ℝ := fun p ↦ nearestNeighborDist P p / 2
  let Φ : Point2 → ↥S → ℝ := fun p x ↦ min (dist p x.val) (r p)
  let edgePot : Point2 → Sym2 ↥S → ℝ := fun p ↦
    Sym2.lift ⟨fun u v ↦ |Φ p u - Φ p v|, fun _ _ ↦ abs_sub_comm _ _⟩
  have hp_le : ∀ p ∈ P, r p ≤ ∑ e ∈ T.edgeFinset, edgePot p e := fun p hp ↦ by
    rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp]; omega) with ⟨q, hq⟩
    have hnn_le : nearestNeighborDist P p ≤ dist p q := by
      rw [nearestNeighborDist_eq_sInf ⟨q, hq⟩]
      exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact dist_nonneg⟩ ⟨q, hq, rfl⟩
    have hr_nn : 0 ≤ r p := div_nonneg (nearestNeighborDist_nonneg P p) zero_le_two
    rcases hT.1 ⟨p, hPS hp⟩ ⟨q, hPS (Finset.mem_of_mem_erase hq)⟩ with ⟨w₀⟩
    let w := w₀.toPath
    have hwalk : r p ≤ (w.1.edges.map (edgePot p)).sum := by
      have h1 := abs_sub_le_walk_edges_sum (Φ p) w.1
      rwa [show Φ p ⟨p, hPS hp⟩ = 0 by simp [Φ, dist_self, min_eq_left hr_nn],
        show Φ p ⟨q, hPS (Finset.mem_of_mem_erase hq)⟩ = r p from
          min_eq_right (by dsimp [r]; linarith [nearestNeighborDist_nonneg P p]),
        zero_sub, abs_neg, abs_of_nonneg hr_nn] at h1
    exact hwalk.trans ((List.sum_toFinset _ w.2.isTrail.edges_nodup).symm.trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ SimpleGraph.mem_edgeFinset.mpr
        (w.1.edges_subset_edgeSet (List.mem_toFinset.mp he))) fun e _ _ ↦ by
        induction e using Sym2.ind with | _ _ _ => exact abs_nonneg _))
  rw [show (1 / 2 : ℝ) * nearestNeighborSum P = ∑ p ∈ P, r p by
      rw [nearestNeighborSum_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [r]; ring, euclideanGraphWeight_def]
  exact (Finset.sum_le_sum hp_le).trans (Finset.sum_comm.trans_le (Finset.sum_le_sum fun e _ ↦ by
    induction e using Sym2.ind with | _ u v => exact seg_potential_sum_le u.val v.val))

/-- Positive homotheties scale the optimum Euclidean Steiner tree weight by at least the scaling
factor: `s * MStT(P) ≤ MStT(affinePt s cx cy '' P)` for `0 < s`. -/
theorem mul_euclideanSteinerTree_le_image_affinePt {P : Finset Point2} (hP : P.Nonempty)
    {s : ℝ} (hs : 0 < s) (cx cy : ℝ) :
    s * euclideanSteinerTree P ≤ euclideanSteinerTree (P.image (affinePt s cx cy)) := by
  classical
  have hImg : (P.image (affinePt s cx cy)).Nonempty := hP.image _
  have : Nonempty ↥(P.image (affinePt s cx cy)) := hImg.to_subtype
  rcases (SimpleGraph.connected_top (V := ↥(P.image (affinePt s cx cy)))).exists_isTree_le with
    ⟨T₀, _, hT₀⟩
  rw [euclideanSteinerTree_def]
  refine le_csInf ⟨euclideanGraphWeight _ T₀, _, Finset.Subset.refl _, hImg, T₀, hT₀, rfl⟩ ?_
  rintro w ⟨S, hPS, hS, T, hT, rfl⟩
  have hP_sub : P ⊆ S.image (affinePt (1 / s) (-cx / s) (-cy / s)) := fun p hp ↦
    Finset.mem_image.mpr ⟨affinePt s cx cy p, hPS (Finset.mem_image_of_mem _ hp), by
      apply point2_ext <;> simp [xCoord_affinePt, yCoord_affinePt] <;> field_simp <;> ring⟩
  rcases exists_tree_image_affine hT (one_div_pos.mpr hs) (-cx / s) (-cy / s) with ⟨T', hT', hwt'⟩
  have hle : euclideanSteinerTree P ≤ euclideanGraphWeight _ T' := by
    rw [euclideanSteinerTree_def]
    exact csInf_le ⟨0, by rintro _ ⟨S', _, _, T', _, rfl⟩; exact euclideanGraphWeight_nonneg S' T'⟩
      ⟨S.image _, hP_sub, hS.image _, T', hT', rfl⟩
  have hmul := mul_le_mul_of_nonneg_left (hle.trans hwt') hs.le
  rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt hs), one_mul] at hmul

private def graphOfEdgeList (V : Finset Point2) (E : List (Point2 × Point2)) : SimpleGraph ↥V where
  Adj x y := x ≠ y ∧ ∃ e ∈ E, (e.1 = x.val ∧ e.2 = y.val) ∨ (e.1 = y.val ∧ e.2 = x.val)
  symm := ⟨fun _ _ ⟨hne, e, he, h⟩ ↦ ⟨hne.symm, e, he, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Undirected reachability along a list of planar line segments. -/
@[expose] def EdgeReach (E : List (Point2 × Point2)) : Point2 → Point2 → Prop :=
  Relation.ReflTransGen fun a b ↦ (a, b) ∈ E ∨ (b, a) ∈ E

theorem EdgeReach.symm {E : List (Point2 × Point2)} {a b : Point2} (h : EdgeReach E a b) :
    EdgeReach E b a := by
  induction h with | refl => exact .refl | tail _ hst ih => exact .trans (.single hst.symm) ih

theorem EdgeReach.mono {E₁ E₂ : List (Point2 × Point2)} (hsub : ∀ e ∈ E₁, e ∈ E₂)
    {a b : Point2} (h : EdgeReach E₁ a b) : EdgeReach E₂ a b := by
  induction h with
  | refl => exact .refl
  | tail _ hst ih => exact ih.tail (hst.imp (hsub _) (hsub _))

theorem EdgeReach.step {E : List (Point2 × Point2)} {a b : Point2} (h : (a, b) ∈ E) :
    EdgeReach E a b := Relation.ReflTransGen.single (Or.inl h)

theorem euclideanSteinerTree_le_of_edgeReach {P : Finset Point2} (hPne : P.Nonempty)
    (E : List (Point2 × Point2)) (hconn : ∀ p ∈ P, ∀ q ∈ P, EdgeReach E p q) :
    euclideanSteinerTree P ≤ (E.map fun e ↦ dist e.1 e.2).sum := by
  classical
  rcases hPne with ⟨p₀, hp₀⟩
  let V : Finset Point2 :=
    (P ∪ E.toFinset.biUnion fun e ↦ {e.1, e.2}).filter fun z ↦ EdgeReach E p₀ z
  have hPV : P ⊆ V := fun p hp ↦
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hp, hconn p₀ hp₀ p hp⟩
  have hVne : V.Nonempty := ⟨p₀, hPV hp₀⟩
  have hGconn : (graphOfEdgeList V E).Connected := by
    have : Nonempty ↥V := hVne.to_subtype
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    suffices hto : ∀ {a b : Point2}, EdgeReach E a b → ∀ (ha : a ∈ V) (hb : b ∈ V),
        (graphOfEdgeList V E).Reachable ⟨a, ha⟩ ⟨b, hb⟩ from
      (hto (Finset.mem_filter.mp x.2).2 (hPV hp₀) x.2).symm.trans
        (hto (Finset.mem_filter.mp y.2).2 (hPV hp₀) y.2)
    intro a b h; induction h with
    | refl => intro _ _; exact SimpleGraph.Reachable.refl _
    | @tail u v _ huv ih =>
      intro ha hv
      have hu : u ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (by
        rcases huv with hm | hm <;>
          exact Finset.mem_biUnion.mpr ⟨_, List.mem_toFinset.mpr hm, by simp⟩),
        (Finset.mem_filter.mp hv).2.trans (.single huv.symm)⟩
      refine (ih ha hu).trans ?_
      by_cases heq : u = v
      · subst heq; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨fun h ↦ heq (congrArg Subtype.val h), by
          rcases huv with hm | hm
          · exact ⟨(u, v), hm, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨(v, u), hm, Or.inr ⟨rfl, rfl⟩⟩⟩
  rcases hGconn.exists_isTree_le with ⟨T, hTG, hT⟩
  have hle : euclideanSteinerTree P ≤ euclideanGraphWeight V T := by
    rw [euclideanSteinerTree_def]
    exact csInf_le ⟨0, by rintro _ ⟨S, _, _, T, _, rfl⟩; exact euclideanGraphWeight_nonneg S T⟩
      ⟨V, hPV, hVne, T, hT, rfl⟩
  refine hle.trans ?_
  rw [euclideanGraphWeight_def]; dsimp only
  let _inst : Fintype ↑T.edgeSet :=
    @Subtype.fintype (Sym2 ↥V) (· ∈ T.edgeSet) (Classical.decPred _) inferInstance
  let toSym2 : Point2 × Point2 → Sym2 Point2 := fun e ↦ s(e.1, e.2)
  let wt2 : Sym2 Point2 → ℝ := Sym2.lift ⟨fun a b ↦ dist a b, fun a b ↦ dist_comm a b⟩
  have hsub : T.edgeFinset.image (Sym2.map Subtype.val) ⊆ (E.map toSym2).toFinset := by
    intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    rw [SimpleGraph.mem_edgeFinset] at he'
    induction e' using Sym2.ind with | _ u v =>
      rcases (hTG he').2 with ⟨edge, hm, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
        exact List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨edge, hm, by simp [toSym2, h1, h2, Sym2.eq_swap]⟩)
  have hlist : ∀ L : List (Point2 × Point2),
      ∑ e ∈ (L.map toSym2).toFinset, wt2 e ≤ (L.map fun e ↦ dist e.1 e.2).sum := fun L ↦ by
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.toFinset_cons, List.sum_cons]
      by_cases hm : toSym2 a ∈ (t.map toSym2).toFinset
      · rw [Finset.insert_eq_of_mem hm]; linarith [dist_nonneg (x := a.1) (y := a.2)]
      · rw [Finset.sum_insert hm]; exact add_le_add le_rfl ih
  calc ∑ e ∈ T.edgeFinset,
        Sym2.lift ⟨fun u v : ↥V ↦ dist u.val v.val, fun u v ↦ dist_comm u.val v.val⟩ e
    _ = ∑ e ∈ T.edgeFinset.image (Sym2.map Subtype.val), wt2 e := by
        rw [Finset.sum_image fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h]
        exact Finset.sum_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ _ _ => rfl
    _ ≤ ∑ e ∈ (E.map toSym2).toFinset, wt2 e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ by
          induction e using Sym2.ind with | _ a b => exact dist_nonneg (x := a) (y := b)
    _ ≤ (E.map fun e ↦ dist e.1 e.2).sum := hlist E

/-! ### 2. Scaled Canonical Grid, Iterated Grid Inflation, and Twin-Width -/

theorem pointSetTwinWidth_image_affinePt {P : Finset Point2} (hP : P.Nonempty)
    {s : ℝ} (hs : 0 < s) (cx cy : ℝ) :
    pointSetTwinWidth (P.image (affinePt s cx cy)) = pointSetTwinWidth P := by
  have hmono : ∀ (Q : Finset Point2) (hQ : Q.Nonempty) {t : ℝ} (ht : 0 < t) (ax ay : ℝ),
      pointSetTwinWidth (Q.image (affinePt t ax ay)) ≤ pointSetTwinWidth Q :=
    fun Q hQ {_} ht ax ay ↦ pointSetTwinWidth_le_of_coordMono hQ
      (fun _ _ _ _ ↦ by
        simp only [xCoord_affinePt, add_lt_add_iff_left]
        exact (mul_lt_mul_iff_of_pos_left ht).symm)
      (fun _ _ _ _ ↦ by
        simp only [yCoord_affinePt, add_lt_add_iff_left]
        exact (mul_lt_mul_iff_of_pos_left ht).symm)
  refine le_antisymm (hmono P hP hs cx cy) ?_
  have hinv : P = (P.image (affinePt s cx cy)).image (affinePt (1 / s) (-cx / s) (-cy / s)) := by
    rw [Finset.image_image]
    exact Finset.image_id.symm.trans (Finset.image_congr fun p _ ↦
      (point2_ext (by simp [xCoord_affinePt]; field_simp; ring)
        (by simp [yCoord_affinePt]; field_simp; ring)).symm)
  conv_lhs => rw [hinv]
  exact hmono _ (hP.image _) (one_div_pos.mpr hs) (-cx / s) (-cy / s)

private theorem mergeChain_lift_boxes {G : Finset Point2} (hGne : G.Nonempty)
    (hGgp : InGeneralPosition G) (B : Point2 → AxisRect)
    (hx : ∀ p ∈ G, ∀ q ∈ G, xCoord p < xCoord q → (B p).xMax < (B q).xMin)
    (hy : ∀ p ∈ G, ∀ q ∈ G, yCoord p < yCoord q → (B p).yMax < (B q).yMin) :
    ∃ Rlast : AxisRect, MergeChain (pointSetTwinWidth G) (G.image B) {Rlast} := by
  classical
  rcases mergeChain_bbox_of_pointSet hGne with ⟨L, fam, h0, hend, hstep, hwide⟩
  let px : ℝ → Point2 := fun x ↦ if h : ∃ p ∈ G, xCoord p = x then h.choose else hGne.choose
  let py : ℝ → Point2 := fun y ↦ if h : ∃ p ∈ G, yCoord p = y then h.choose else hGne.choose
  have hpx : ∀ p ∈ G, px (xCoord p) = p := fun p hp ↦ by
    have h : ∃ q ∈ G, xCoord q = xCoord p := ⟨p, hp, rfl⟩
    simp only [px, h, ↓reduceDIte]
    by_contra hne; exact (hGgp _ h.choose_spec.1 p hp hne).1 h.choose_spec.2
  have hpy : ∀ p ∈ G, py (yCoord p) = p := fun p hp ↦ by
    have h : ∃ q ∈ G, yCoord q = yCoord p := ⟨p, hp, rfl⟩
    simp only [py, h, ↓reduceDIte]
    by_contra hne; exact (hGgp _ h.choose_spec.1 p hp hne).2 h.choose_spec.2
  let lx := fun x ↦ (B (px x)).xMin; let ux := fun x ↦ (B (px x)).xMax
  let ly := fun y ↦ (B (py y)).yMin; let uy := fun y ↦ (B (py y)).yMax
  have hxl : ∀ {a b}, a ∈ G.image xCoord → b ∈ G.image xCoord → a < b → ux a < lx b := by
    rintro a b ha hb hab; rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
    simpa [ux, lx, hpx p hp, hpx q hq] using hx p hp q hq hab
  have hyl : ∀ {a b}, a ∈ G.image yCoord → b ∈ G.image yCoord → a < b → uy a < ly b := by
    rintro a b ha hb hab; rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
    simpa [uy, ly, hpy p hp, hpy q hq] using hy p hp q hq hab
  have hmono : ∀ {S : Finset ℝ} {f : ℝ → ℝ}, (∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) →
      (∀ a ∈ S, ∀ b ∈ S, f (min a b) = min (f a) (f b)) ∧
      (∀ a ∈ S, ∀ b ∈ S, f (max a b) = max (f a) (f b)) ∧
      (∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) := by
    intro S f hf
    refine ⟨fun a ha b hb ↦ ?_, fun a ha b hb ↦ ?_, fun a ha b hb e ↦ ?_⟩
    · rcases lt_trichotomy a b with h | rfl | h
      · rw [min_eq_left h.le, min_eq_left (hf a ha b hb h).le]
      · simp
      · rw [min_eq_right h.le, min_eq_right (hf b hb a ha h).le]
    · rcases lt_trichotomy a b with h | rfl | h
      · rw [max_eq_right h.le, max_eq_right (hf a ha b hb h).le]
      · simp
      · rw [max_eq_left h.le, max_eq_left (hf b hb a ha h).le]
    · rcases lt_trichotomy a b with h | h | h
      · exact absurd e (ne_of_lt (hf a ha b hb h))
      · exact h
      · exact absurd e (ne_of_gt (hf b hb a ha h))
  have hlx := hmono fun a ha b hb h ↦ (B (px a)).hx.trans_lt (hxl ha hb h)
  have hux := hmono fun a ha b hb h ↦ (hxl ha hb h).trans_le (B (px b)).hx
  have hly := hmono fun a ha b hb h ↦ (B (py a)).hy.trans_lt (hyl ha hb h)
  have huy := hmono fun a ha b hb h ↦ (hyl ha hb h).trans_le (B (py b)).hy
  let Good : AxisRect → Prop := fun R ↦ R.xMin ∈ G.image xCoord ∧ R.xMax ∈ G.image xCoord ∧
    R.yMin ∈ G.image yCoord ∧ R.yMax ∈ G.image yCoord
  have hGM : ∀ {R S}, Good R → Good S → Good (R.merge S) := fun {R S} hR hS ↦
    ⟨by rcases min_choice R.xMin S.xMin with h | h <;> simp [h, hR.1, hS.1],
     by rcases max_choice R.xMax S.xMax with h | h <;> simp [h, hR.2.1, hS.2.1],
     by rcases min_choice R.yMin S.yMin with h | h <;> simp [h, hR.2.2.1, hS.2.2.1],
     by rcases max_choice R.yMax S.yMax with h | h <;> simp [h, hR.2.2.2, hS.2.2.2]⟩
  have hgood : ∀ (s : ℕ) (hs : s ≤ L), ∀ R ∈ fam ⟨s, Nat.lt_succ_of_le hs⟩, Good R := by
    intro s; induction s with
    | zero =>
      intro _ R hR; change R ∈ fam 0 at hR; rw [h0] at hR
      rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
      exact ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp,
        Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    | succ s ih =>
      intro hs R hR; rcases hstep s (by omega) with ⟨A, C, hA, hC, _, hnext, _⟩
      rw [hnext, Finset.mem_insert] at hR; rcases hR with rfl | hR'
      · exact hGM (ih (by omega) A hA) (ih (by omega) C hC)
      · exact ih (by omega) R (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hR').1).1
  let lift : AxisRect → AxisRect := fun R ↦
    if h : lx R.xMin ≤ ux R.xMax ∧ ly R.yMin ≤ uy R.yMax then
      ⟨lx R.xMin, ux R.xMax, ly R.yMin, uy R.yMax, h.1, h.2⟩
    else R
  have hlg : ∀ {R}, Good R → (lift R).xMin = lx R.xMin ∧ (lift R).xMax = ux R.xMax ∧
      (lift R).yMin = ly R.yMin ∧ (lift R).yMax = uy R.yMax := fun {R} hG ↦ by
    have hxle : lx R.xMin ≤ ux R.xMax := by
      rcases eq_or_lt_of_le R.hx with h | h
      · rw [h]; exact (B (px R.xMax)).hx
      · exact (B (px R.xMin)).hx.trans ((hxl hG.1 hG.2.1 h).le.trans (B (px R.xMax)).hx)
    have hyle : ly R.yMin ≤ uy R.yMax := by
      rcases eq_or_lt_of_le R.hy with h | h
      · rw [h]; exact (B (py R.yMax)).hy
      · exact (B (py R.yMin)).hy.trans ((hyl hG.2.2.1 hG.2.2.2 h).le.trans (B (py R.yMax)).hy)
    simp [lift, hxle, hyle]
  have hlm : ∀ {R S}, Good R → Good S → lift (R.merge S) = (lift R).merge (lift S) :=
    fun {R S} hR hS ↦ by
    have hM := hlg (hGM hR hS); have hr := hlg hR; have hs := hlg hS
    ext <;> simp only [hM, hr, hs, AxisRect.merge_xMin, AxisRect.merge_xMax, AxisRect.merge_yMin,
      AxisRect.merge_yMax]
    · exact hlx.1 _ hR.1 _ hS.1
    · exact hux.2.1 _ hR.2.1 _ hS.2.1
    · exact hly.1 _ hR.2.2.1 _ hS.2.2.1
    · exact huy.2.1 _ hR.2.2.2 _ hS.2.2.2
  have hli : ∀ {R S}, Good R → Good S → lift R = lift S → R = S := fun {R S} hR hS e ↦ by
    have hr := hlg hR; have hs := hlg hS
    exact AxisRect.ext
      (hlx.2.2 _ hR.1 _ hS.1
        (by change lx R.xMin = lx S.xMin; rw [← hr.1, ← hs.1, e]))
      (hux.2.2 _ hR.2.1 _ hS.2.1 (by rw [← hr.2.1, ← hs.2.1, e]))
      (hly.2.2 _ hR.2.2.1 _ hS.2.2.1
        (by change ly R.yMin = ly S.yMin; rw [← hr.2.2.1, ← hs.2.2.1, e]))
      (huy.2.2 _ hR.2.2.2 _ hS.2.2.2 (by rw [← hr.2.2.2, ← hs.2.2.2, e]))
  have hlh : ∀ {R S}, Good R → Good S → R.IsHomogeneous S → (lift R).IsHomogeneous (lift S) :=
    fun {R S} hR hS ⟨hxH, hyH⟩ ↦ by
    have hr := hlg hR; have hs := hlg hS
    exact ⟨hxH.imp (fun h ↦ by rw [hr.2.1, hs.1]; exact hxl hR.2.1 hS.1 h)
        (fun h ↦ by rw [hs.2.1, hr.1]; exact hxl hS.2.1 hR.1 h),
      hyH.imp (fun h ↦ by rw [hr.2.2.2, hs.2.2.1]; exact hyl hR.2.2.2 hS.2.2.1 h)
        (fun h ↦ by rw [hs.2.2.2, hr.2.2.1]; exact hyl hS.2.2.2 hR.2.2.1 h)⟩
  have hci : ∀ (k : ℕ) (hk : k ≤ L),
      ((fam ⟨k, Nat.lt_succ_of_le hk⟩).image lift).card = (fam ⟨k, Nat.lt_succ_of_le hk⟩).card :=
    fun k hk ↦ Finset.card_image_of_injOn fun A hA C hC e ↦
      hli (hgood k hk A hA) (hgood k hk C hC) e
  refine ⟨lift (AxisRect.bbox G hGne), L, fun s ↦ (fam s).image lift, ?_, by simp [hend], ?_, ?_⟩
  · dsimp only; rw [h0, Finset.image_image]
    refine Finset.image_congr fun p hp ↦ ?_
    have hl := hlg (R := AxisRect.singleton p) ⟨Finset.mem_image_of_mem _ hp,
      Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    ext <;> simp [hl, lx, ux, ly, uy, hpx p hp, hpy p hp]
  · intro s hs; rcases hstep s hs with ⟨R, S, hR, hS, hRS, hnext, hcard⟩
    have hGR := hgood s hs.le R hR; have hGS := hgood s hs.le S hS
    refine ⟨lift R, lift S, Finset.mem_image_of_mem _ hR, Finset.mem_image_of_mem _ hS,
      fun e ↦ hRS (hli hGR hGS e), ?_, by dsimp only; rw [hci (s + 1) hs, hci s hs.le, hcard]⟩
    dsimp only; rw [hnext, Finset.image_insert, hlm hGR hGS]; congr 1
    ext X; simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun ⟨T, ⟨⟨hT, hTR⟩, hTS⟩, hTX⟩ ↦ ⟨⟨⟨T, hT, hTX⟩,
        fun e ↦ hTR (hli (hgood s hs.le T hT) hGR (hTX.trans e))⟩,
        fun e ↦ hTS (hli (hgood s hs.le T hT) hGS (hTX.trans e))⟩,
      fun ⟨⟨⟨T, hT, hTX⟩, hTR⟩, hTS⟩ ↦ ⟨T, ⟨⟨hT, fun e ↦ hTR (hTX ▸ congrArg lift e)⟩,
        fun e ↦ hTS (hTX ▸ congrArg lift e)⟩, hTX⟩⟩
  · intro s X hX; rcases Finset.mem_image.mp hX with ⟨R, hR, rfl⟩
    rw [redGraph_degree_eq]
    refine (Finset.card_le_card (t := ((fam s).filter fun S ↦ S ≠ R ∧ ¬ R.IsHomogeneous S).image
      lift) fun Y hY ↦ ?_).trans_lt (Finset.card_image_le.trans_lt
      (by simpa [redGraph_degree_eq] using hwide s R hR))
    rcases Finset.mem_filter.mp hY with ⟨hYm, hYne, hYnh⟩
    rcases Finset.mem_image.mp hYm with ⟨S, hS, rfl⟩
    exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, fun e ↦ hYne (congrArg lift e),
      fun hh ↦ hYnh (hlh (hgood s.1 (Nat.le_of_lt_succ s.2) R hR)
        (hgood s.1 (Nat.le_of_lt_succ s.2) S hS) hh)⟩, rfl⟩

private theorem mergeChain_biUnion_to_bboxes {ι : Type*} {d : ℕ} (hd : 1 ≤ d)
    (s : Finset ι) (C : ι → Finset Point2) (hCne : ∀ i ∈ s, (C i).Nonempty)
    (hChom : ∀ i (hi : i ∈ s), ∀ j (hj : j ∈ s), i ≠ j →
      (AxisRect.bbox (C i) (hCne i hi)).IsHomogeneous (AxisRect.bbox (C j) (hCne j hj)))
    (hCtww : ∀ i ∈ s, pointSetTwinWidth (C i) ≤ d) :
    MergeChain d ((s.biUnion C).image AxisRect.singleton) (s.image fun i ↦ bboxOpt (C i)) := by
  classical
  have hgen : ∀ (todo done : Finset ι), todo ⊆ s → done ⊆ s → Disjoint todo done →
      MergeChain d ((todo.biUnion C).image AxisRect.singleton ∪ done.image fun i ↦ bboxOpt (C i))
        ((todo ∪ done).image fun i ↦ bboxOpt (C i)) := by
    intro todo; induction todo using Finset.induction_on with
    | empty =>
      intro done _ hdone _
      simp only [Finset.biUnion_empty, Finset.image_empty, Finset.empty_union]
      refine MergeChain.refl fun R hR ↦ ?_
      rw [redGraph_degree_eq]; rcases Finset.mem_image.mp hR with ⟨i, hi, rfl⟩
      rw [show ((done.image fun j ↦ bboxOpt (C j)).filter fun S ↦
          S ≠ bboxOpt (C i) ∧ ¬ (bboxOpt (C i)).IsHomogeneous S) = ∅ from
        Finset.filter_eq_empty_iff.mpr fun S hS ⟨hSne, hnot⟩ ↦ by
          rcases Finset.mem_image.mp hS with ⟨j, hj, rfl⟩
          rw [bboxOpt_of_nonempty (hCne i (hdone hi)),
            bboxOpt_of_nonempty (hCne j (hdone hj))] at hnot
          exact hnot (hChom i (hdone hi) j (hdone hj) fun h ↦ hSne (by rw [h])), Finset.card_empty]
      exact hd
    | @insert x todo hx ih =>
      intro done hsub hdone hdisj
      have hxs : x ∈ s := hsub (Finset.mem_insert_self x todo)
      have hxne : (C x).Nonempty := hCne x hxs
      have hts : todo ⊆ s := (Finset.subset_insert x todo).trans hsub
      have hih := ih (insert x done) hts (Finset.insert_subset hxs hdone)
        (Finset.disjoint_insert_right.mpr ⟨hx, hdisj.mono_left (Finset.subset_insert x todo)⟩)
      let rest := (todo.biUnion C).image AxisRect.singleton ∪ done.image fun i ↦ bboxOpt (C i)
      have hBx_hom : ∀ S ∈ rest, (AxisRect.bbox (C x) hxne).IsHomogeneous S := fun S hS ↦ by
        rcases Finset.mem_union.mp hS with hS1 | hS2
        · rcases Finset.mem_image.mp hS1 with ⟨_, hp, rfl⟩
          rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
          exact AxisRect.isHomogeneous_of_subrect (AxisRect.subrect_refl _)
            (AxisRect.singleton_le_bbox hpj) (hChom x hxs j (hts hj) fun h ↦ hx (h ▸ hj))
        · rcases Finset.mem_image.mp hS2 with ⟨j, hj, rfl⟩
          rw [bboxOpt_of_nonempty (hCne j (hdone hj))]
          exact hChom x hxs j (hdone hj) fun h ↦
            Finset.disjoint_left.mp hdisj (Finset.mem_insert_self x todo) (h ▸ hj)
      have hw_rest : ∀ S (hS : S ∈ rest), (redGraph rest).degree ⟨S, hS⟩ < d := by
        rcases ih done hts hdone (hdisj.mono_left (Finset.subset_insert x todo)) with
          ⟨_, fam, h0, _, _, hwide⟩
        intro S hS; have hw := hwide 0 S (by rw [h0]; exact hS)
        rw [redGraph_degree_eq] at hw ⊢; simpa [h0] using hw
      have hstep1 := MergeChain.union_bounded_left (fun R hR ↦ by
        rcases Finset.mem_image.mp hR with ⟨_, hp, rfl⟩; exact AxisRect.singleton_le_bbox hp)
        hBx_hom hw_rest ((mergeChain_bbox_of_pointSet hxne).mono (hCtww x hxs))
      rw [show ((insert x todo).biUnion C).image AxisRect.singleton ∪
          done.image (fun i ↦ bboxOpt (C i)) = (C x).image AxisRect.singleton ∪ rest by
          simp [rest, Finset.biUnion_insert, Finset.image_union, Finset.union_assoc],
        show insert x todo ∪ done = todo ∪ insert x done by ext; simp]
      exact hstep1.trans ((show ({AxisRect.bbox (C x) hxne} : Finset AxisRect) ∪ rest =
        (todo.biUnion C).image AxisRect.singleton ∪ (insert x done).image fun i ↦ bboxOpt (C i) by
        ext R; simp only [rest, Finset.mem_union, Finset.mem_singleton, Finset.image_insert,
          Finset.mem_insert, bboxOpt_of_nonempty hxne]; tauto) ▸ hih)
  simpa using hgen s ∅ Finset.Subset.rfl (Finset.empty_subset s) (Finset.disjoint_empty_right s)

/-- The `(i, j)` point of the scaled `d × d` canonical grid `G_d ⊆ [0, 1 - 1/d^2]^2`. -/
noncomputable def scaledGridPt (d : ℕ) (i j : Fin d) : Point2 :=
  mkPoint2 (((i.val * d + (d - 1 - j.val) : ℕ) : ℝ) / ((d * d : ℕ) : ℝ))
    (((j.val * d + i.val : ℕ) : ℝ) / ((d * d : ℕ) : ℝ))

theorem scaledGridPt_def (d : ℕ) (i j : Fin d) :
    scaledGridPt d i j =
      mkPoint2 (((i.val * d + (d - 1 - j.val) : ℕ) : ℝ) / ((d * d : ℕ) : ℝ))
        (((j.val * d + i.val : ℕ) : ℝ) / ((d * d : ℕ) : ℝ)) := by rw [scaledGridPt]

@[simp] theorem xCoord_scaledGridPt (d : ℕ) (i j : Fin d) :
    xCoord (scaledGridPt d i j) =
      ((i.val * d + (d - 1 - j.val) : ℕ) : ℝ) / ((d * d : ℕ) : ℝ) := by
  rw [scaledGridPt_def, xCoord_mkPoint2]

@[simp] theorem yCoord_scaledGridPt (d : ℕ) (i j : Fin d) :
    yCoord (scaledGridPt d i j) =
      ((j.val * d + i.val : ℕ) : ℝ) / ((d * d : ℕ) : ℝ) := by
  rw [scaledGridPt_def, yCoord_mkPoint2]

/-- The scaled `d × d` canonical grid `G_d` inside `[0, 1]^2` from Section 7.2. -/
noncomputable def scaledCanonicalGrid (d : ℕ) : Finset Point2 :=
  (Finset.univ : Finset (Fin d × Fin d)).image fun p ↦ scaledGridPt d p.1 p.2

theorem scaledCanonicalGrid_def (d : ℕ) :
    scaledCanonicalGrid d =
      (Finset.univ : Finset (Fin d × Fin d)).image fun p ↦ scaledGridPt d p.1 p.2 := by
  rw [scaledCanonicalGrid]

theorem scaledCanonicalGrid_eq_image_permPointSet {d : ℕ} (hd : 1 ≤ d) :
    let s : ℝ := 1 / ((d * d : ℕ) : ℝ)
    scaledCanonicalGrid d =
      (permPointSet (canonicalGridPerm d d)).image (affinePt s (-s) (-s)) := by
  intro s; have hd2 : (0 : ℝ) < ((d * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd hd
  rw [scaledCanonicalGrid_def, permPointSet_canonicalGridPerm_eq d d, Finset.image_image]
  refine Finset.image_congr fun p _ ↦ point2_ext ?_ ?_ <;>
    (simp only [Function.comp_apply, xCoord_affinePt, yCoord_affinePt, canonicalGridPoint_xCoord,
      canonicalGridPoint_yCoord, xCoord_scaledGridPt, yCoord_scaledGridPt, s]; field_simp; ring)

theorem card_scaledCanonicalGrid {d : ℕ} (hd : 1 ≤ d) :
    (scaledCanonicalGrid d).card = d * d := by
  rw [scaledCanonicalGrid_eq_image_permPointSet hd,
    Finset.card_image_of_injective _ (affinePt_injective (by positivity) _ _), card_permPointSet]

theorem inGeneralPosition_scaledCanonicalGrid {d : ℕ} (hd : 1 ≤ d) :
    InGeneralPosition (scaledCanonicalGrid d) := by
  rw [scaledCanonicalGrid_eq_image_permPointSet hd]
  exact inGeneralPosition_affinePt (by positivity) _ _ (inGeneralPosition_permPointSet _)

theorem scaledCanonicalGrid_bounds {d : ℕ} (hd : 1 ≤ d) {p : Point2}
    (hp : p ∈ scaledCanonicalGrid d) :
    0 ≤ xCoord p ∧ xCoord p ≤ 1 - 1 / ((d * d : ℕ) : ℝ) ∧
    0 ≤ yCoord p ∧ yCoord p ≤ 1 - 1 / ((d * d : ℕ) : ℝ) := by
  rw [scaledCanonicalGrid_def] at hp; rcases Finset.mem_image.mp hp with ⟨⟨i, j⟩, _, rfl⟩
  have hd2 : (0 : ℝ) < ((d * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd hd
  have hle : ∀ a : ℕ, a + 1 ≤ d * d →
      (a : ℝ) / ((d * d : ℕ) : ℝ) ≤ 1 - 1 / ((d * d : ℕ) : ℝ) := fun a ha ↦ by
    have ha' : (a : ℝ) + 1 ≤ ((d * d : ℕ) : ℝ) := by exact_mod_cast ha
    rw [show (1 : ℝ) - 1 / ((d * d : ℕ) : ℝ) = (((d * d : ℕ) : ℝ) - 1) / ((d * d : ℕ) : ℝ) by
      field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hd2.le
  have hi : i.val * d + d ≤ d * d := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right d i.isLt
  have hj : j.val * d + d ≤ d * d := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right d j.isLt
  simp only [xCoord_scaledGridPt, yCoord_scaledGridPt]
  exact ⟨by positivity, hle _ (by have := Nat.sub_le (d - 1) j.val; omega),
    by positivity, hle _ (by have := i.isLt; omega)⟩

theorem scaledCanonicalGrid_coord_gap {d : ℕ} (hd : 1 ≤ d) {p q : Point2}
    (hp : p ∈ scaledCanonicalGrid d) (hq : q ∈ scaledCanonicalGrid d) (hpq : p ≠ q) :
    1 / ((d * d : ℕ) : ℝ) ≤ |xCoord p - xCoord q| ∧
    1 / ((d * d : ℕ) : ℝ) ≤ |yCoord p - yCoord q| := by
  have hd2 : (0 : ℝ) < ((d * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd hd
  rcases inGeneralPosition_scaledCanonicalGrid hd p hp q hq hpq with ⟨hxne, hyne⟩
  rw [scaledCanonicalGrid_def] at hp hq
  rcases Finset.mem_image.mp hp with ⟨⟨i₁, j₁⟩, _, rfl⟩
  rcases Finset.mem_image.mp hq with ⟨⟨i₂, j₂⟩, _, rfl⟩
  simp only [xCoord_scaledGridPt, yCoord_scaledGridPt] at hxne hyne ⊢
  have hgap : ∀ a b : ℕ, ((a : ℝ) / ((d * d : ℕ) : ℝ)) ≠ ((b : ℝ) / ((d * d : ℕ) : ℝ)) →
      1 / ((d * d : ℕ) : ℝ) ≤ |(a : ℝ) / ((d * d : ℕ) : ℝ) - (b : ℝ) / ((d * d : ℕ) : ℝ)| := by
    intro a b hab; have hne : a ≠ b := fun e ↦ hab (by rw [e])
    rw [← sub_div, abs_div, abs_of_pos hd2]; refine div_le_div_of_nonneg_right ?_ hd2.le
    rcases lt_or_gt_of_ne hne with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h.le))]
      have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h.le))]
      have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast h
      linarith
  exact ⟨hgap _ _ hxne, hgap _ _ hyne⟩

theorem scaledCanonicalGrid_dist_ge {d : ℕ} (hd : 2 ≤ d) {p q : Point2}
    (hp : p ∈ scaledCanonicalGrid d) (hq : q ∈ scaledCanonicalGrid d) (hpq : p ≠ q) :
    1 / (d : ℝ) ≤ dist p q := by
  rw [scaledCanonicalGrid_def] at hp hq
  rcases Finset.mem_image.mp hp with ⟨⟨i₁, j₁⟩, _, rfl⟩
  rcases Finset.mem_image.mp hq with ⟨⟨i₂, j₂⟩, _, rfl⟩
  have hd2 : (0 : ℝ) < ((d * d : ℕ) : ℝ) := by positivity
  set Δi : ℤ := (i₁.val : ℤ) - (i₂.val : ℤ); set Δj : ℤ := (j₁.val : ℤ) - (j₂.val : ℤ)
  have hint : (d : ℤ) ≤ |Δi * d - Δj| ∨ (d : ℤ) ≤ |Δj * d + Δi| := by
    have hnot0 : ¬ (Δi = 0 ∧ Δj = 0) := fun ⟨h1, h2⟩ ↦ hpq (by
      dsimp only; congr 1 <;> exact Fin.ext (by omega))
    rcases lt_trichotomy Δi 0 with hi | hi | hi <;> rcases lt_trichotomy Δj 0 with hj | hj | hj
    · exact Or.inr (le_trans (by nlinarith) (neg_le_abs _))
    · exact Or.inl (le_trans (by nlinarith) (neg_le_abs _))
    · exact Or.inl (le_trans (by nlinarith) (neg_le_abs _))
    · exact Or.inr (le_trans (by nlinarith) (neg_le_abs _))
    · exact absurd ⟨hi, hj⟩ hnot0
    · exact Or.inr (le_trans (by nlinarith) (le_abs_self _))
    · exact Or.inl (le_trans (by nlinarith) (le_abs_self _))
    · exact Or.inl (le_trans (by nlinarith) (le_abs_self _))
    · exact Or.inr (le_trans (by nlinarith) (le_abs_self _))
  have h1d : (1 / (d : ℝ)) = (d : ℝ) / ((d * d : ℕ) : ℝ) := by
    have : (d : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  rcases hint with hx | hy
  · refine le_trans ?_ (abs_xCoord_sub_le_dist _ _)
    simp only [xCoord_scaledGridPt, ← sub_div, abs_div, abs_of_pos hd2, h1d]
    refine div_le_div_of_nonneg_right ?_ hd2.le
    have hxe : (((i₁.val * d + (d - 1 - j₁.val) : ℕ) : ℝ) -
        ((i₂.val * d + (d - 1 - j₂.val) : ℕ) : ℝ)) = ((Δi * d - Δj : ℤ) : ℝ) := by
      push_cast [Δi, Δj, Nat.cast_sub (by omega : j₁.val ≤ d - 1),
        Nat.cast_sub (by omega : j₂.val ≤ d - 1)]; ring
    rw [hxe]; exact_mod_cast hx
  · refine le_trans ?_ (abs_yCoord_sub_le_dist _ _)
    simp only [yCoord_scaledGridPt, ← sub_div, abs_div, abs_of_pos hd2, h1d]
    refine div_le_div_of_nonneg_right ?_ hd2.le
    rw [show (((j₁.val * d + i₁.val : ℕ) : ℝ) - ((j₂.val * d + i₂.val : ℕ) : ℝ)) =
      ((Δj * d + Δi : ℤ) : ℝ) by push_cast [Δi, Δj]; ring]; exact_mod_cast hy

/-- The scaled `d × d` canonical grid `G_d` has exact twin-width `d` (`d ≥ 1`). -/
theorem pointSetTwinWidth_scaledCanonicalGrid {d : ℕ} (hd : 1 ≤ d) :
    pointSetTwinWidth (scaledCanonicalGrid d) = d := by
  have hd2 : (0 : ℝ) < ((d * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd hd
  have hPne : (permPointSet (canonicalGridPerm d d)).Nonempty :=
    Finset.card_pos.mp (by rw [card_permPointSet]; exact Nat.mul_pos hd hd)
  rw [scaledCanonicalGrid_eq_image_permPointSet hd,
    pointSetTwinWidth_image_affinePt hPne (one_div_pos.mpr hd2)]
  simpa [permTwinWidth_def] using permTwinWidth_canonicalGridPerm_eq hd hd

/-- Base Steiner tree lower bound for the scaled `d × d` canonical grid:
`MStT(G_d) ≥ d / 2` for `d ≥ 2`. -/
theorem euclideanSteinerTree_scaledCanonicalGrid_ge {d : ℕ} (hd : 2 ≤ d) :
    (d : ℝ) / 2 ≤ euclideanSteinerTree (scaledCanonicalGrid d) := by
  have hcard : (scaledCanonicalGrid d).card = d * d := card_scaledCanonicalGrid (by omega)
  have h2 : 2 ≤ (scaledCanonicalGrid d).card := by rw [hcard]; nlinarith
  have hnn : (d : ℝ) ≤ nearestNeighborSum (scaledCanonicalGrid d) := by
    rw [nearestNeighborSum_def, show (d : ℝ) = ∑ _p ∈ scaledCanonicalGrid d, (1 / (d : ℝ)) by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]; have : (d : ℝ) ≠ 0 := by positivity
      push_cast; field_simp]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have herase : ((scaledCanonicalGrid d).erase p).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hp]; omega
    rw [nearestNeighborDist_eq_sInf herase]
    refine le_csInf (by rcases herase with ⟨q, hq⟩; exact ⟨dist p q, q, hq, rfl⟩) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact scaledCanonicalGrid_dist_ge hd hp (Finset.mem_of_mem_erase hq)
      (Finset.ne_of_mem_erase hq).symm
  linarith [half_nearestNeighborSum_le_euclideanSteinerTree h2]

/-- Iterated grid inflation point set `P^d_t` from Section 7.2:
`P^d_1 = G_d` and `P^d_{t+1} = ⋃_{p ∈ G_d} (p + (1 / d^2) P^d_t)`. -/
noncomputable def gridInflationPoints (d : ℕ) : ℕ → Finset Point2
  | 0 => ∅
  | 1 => scaledCanonicalGrid d
  | t + 2 => (scaledCanonicalGrid d).biUnion fun p ↦
      (gridInflationPoints d (t + 1)).image (affinePt (1 / ((d * d : ℕ) : ℝ)) (xCoord p) (yCoord p))

theorem gridInflationPoints_one (d : ℕ) :
    gridInflationPoints d 1 = scaledCanonicalGrid d := by simp [gridInflationPoints]

theorem gridInflationPoints_succ_of_one_le {d t : ℕ} (ht : 1 ≤ t) :
    gridInflationPoints d (t + 1) = (scaledCanonicalGrid d).biUnion fun p ↦
      (gridInflationPoints d t).image (affinePt (1 / ((d * d : ℕ) : ℝ)) (xCoord p) (yCoord p)) := by
  cases t with | zero => omega | succ k => simp [gridInflationPoints]

theorem gridInflationPoints_bounds {d : ℕ} (hd : 2 ≤ d) :
    ∀ {t : ℕ}, 1 ≤ t → ∀ {q : Point2}, q ∈ gridInflationPoints d t →
      0 ≤ xCoord q ∧ xCoord q ≤ 1 - 1 / ((d : ℝ) ^ (2 * t)) ∧
      0 ≤ yCoord q ∧ yCoord q ≤ 1 - 1 / ((d : ℝ) ^ (2 * t))
  | 0, ht, _, _ => by omega
  | 1, _, q, hq => by
      rw [gridInflationPoints_one] at hq
      have hb := scaledCanonicalGrid_bounds (by omega) hq
      rwa [show ((d * d : ℕ) : ℝ) = (d : ℝ) ^ (2 * 1) by push_cast; ring] at hb
  | t + 2, _, q, hq => by
      rw [gridInflationPoints_succ_of_one_le (by omega)] at hq
      rcases Finset.mem_biUnion.mp hq with ⟨p, hp, hqp⟩
      rcases Finset.mem_image.mp hqp with ⟨r, hr, rfl⟩
      have hpb := scaledCanonicalGrid_bounds (by omega) hp
      have hrb := gridInflationPoints_bounds hd (t := t + 1) (by omega) hr
      have : (0 : ℝ) < 1 / ((d * d : ℕ) : ℝ) := by positivity
      have hstep : (1 - 1 / ((d * d : ℕ) : ℝ)) +
          1 / ((d * d : ℕ) : ℝ) * (1 - 1 / ((d : ℝ) ^ (2 * (t + 1)))) =
          1 - 1 / ((d : ℝ) ^ (2 * (t + 2))) := by
        rw [show (d : ℝ) ^ (2 * (t + 2)) = ((d * d : ℕ) : ℝ) * (d : ℝ) ^ (2 * (t + 1)) by
          push_cast; rw [show 2 * (t + 2) = 2 + 2 * (t + 1) by omega, pow_add]; ring]
        field_simp; ring
      simp only [xCoord_affinePt, yCoord_affinePt]
      exact ⟨by nlinarith [hpb.1, hrb.1], by nlinarith [hpb.2.1, hrb.2.1],
        by nlinarith [hpb.2.2.1, hrb.2.2.1], by nlinarith [hpb.2.2.2, hrb.2.2.2]⟩

theorem gridInflationPoints_subset_unitSquare {d t : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ t)
    {q : Point2} (hq : q ∈ gridInflationPoints d t) :
    q 0 ∈ Set.Icc (0 : ℝ) 1 ∧ q 1 ∈ Set.Icc (0 : ℝ) 1 := by
  have hb := gridInflationPoints_bounds hd ht hq; simp only [xCoord_def, yCoord_def] at hb
  have : (0 : ℝ) ≤ 1 / ((d : ℝ) ^ (2 * t)) := by positivity
  exact ⟨⟨hb.1, by linarith [hb.2.1]⟩, ⟨hb.2.2.1, by linarith [hb.2.2.2]⟩⟩

private theorem gridInflation_copy_bbox_bounds {d t : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ t) (p : Point2)
    (hA : ((gridInflationPoints d t).image
        (affinePt (1 / ((d * d : ℕ) : ℝ)) (xCoord p) (yCoord p))).Nonempty) :
    xCoord p ≤ (AxisRect.bbox _ hA).xMin ∧
    (AxisRect.bbox _ hA).xMax < xCoord p + 1 / ((d * d : ℕ) : ℝ) ∧
    yCoord p ≤ (AxisRect.bbox _ hA).yMin ∧
    (AxisRect.bbox _ hA).yMax < yCoord p + 1 / ((d * d : ℕ) : ℝ) := by
  have : (0 : ℝ) < 1 / ((d * d : ℕ) : ℝ) := by positivity
  have : (0 : ℝ) < 1 / ((d : ℝ) ^ (2 * t)) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [AxisRect.bbox_xMin, AxisRect.bbox_xMax, AxisRect.bbox_yMin, AxisRect.bbox_yMax,
      Finset.le_inf'_iff, Finset.sup'_lt_iff]; intro z hz
     rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩
     have hb := gridInflationPoints_bounds hd ht hq; simp only [xCoord_affinePt, yCoord_affinePt]
     nlinarith [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2])

private theorem gridInflation_copies_hom {d t : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ t)
    {p₁ p₂ : Point2} (hp₁ : p₁ ∈ scaledCanonicalGrid d) (hp₂ : p₂ ∈ scaledCanonicalGrid d)
    (hp12 : p₁ ≠ p₂) (hA₁ : ((gridInflationPoints d t).image
        (affinePt (1 / ((d * d : ℕ) : ℝ)) (xCoord p₁) (yCoord p₁))).Nonempty)
    (hA₂ : ((gridInflationPoints d t).image
        (affinePt (1 / ((d * d : ℕ) : ℝ)) (xCoord p₂) (yCoord p₂))).Nonempty) :
    (AxisRect.bbox _ hA₁).IsHomogeneous (AxisRect.bbox _ hA₂) := by
  have hgap := scaledCanonicalGrid_coord_gap (by omega) hp₁ hp₂ hp12
  have hb1 := gridInflation_copy_bbox_bounds hd ht p₁ hA₁
  have hb2 := gridInflation_copy_bbox_bounds hd ht p₂ hA₂
  have hgp := inGeneralPosition_scaledCanonicalGrid (by omega) p₁ hp₁ p₂ hp₂ hp12
  refine ⟨?_, ?_⟩
  · rcases lt_or_gt_of_ne hgp.1 with hx | hx
    · left; have h1 := hgap.1
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hx)] at h1; linarith [hb1.2.1, hb2.1]
    · right; have h1 := hgap.1
      rw [abs_of_pos (sub_pos.mpr hx)] at h1; linarith [hb2.2.1, hb1.1]
  · rcases lt_or_gt_of_ne hgp.2 with hy | hy
    · left; have h1 := hgap.2
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hy)] at h1; linarith [hb1.2.2.2, hb2.2.2.1]
    · right; have h1 := hgap.2
      rw [abs_of_pos (sub_pos.mpr hy)] at h1; linarith [hb2.2.2.2, hb1.2.2.1]

theorem card_gridInflationPoints {d : ℕ} (hd : 2 ≤ d) :
    ∀ {t : ℕ}, 1 ≤ t → (gridInflationPoints d t).card = d ^ (2 * t)
  | 0, ht => by omega
  | 1, _ => by rw [gridInflationPoints_one, card_scaledCanonicalGrid (by omega)]; ring
  | t + 2, _ => by
      have ih := card_gridInflationPoints hd (t := t + 1) (by omega)
      have hne : (gridInflationPoints d (t + 1)).Nonempty :=
        Finset.card_pos.mp (by rw [ih]; exact pow_pos (by omega) _)
      rw [gridInflationPoints_succ_of_one_le (by omega), Finset.card_biUnion]
      · have hdpos : (0 : ℝ) < 1 / ((d * d : ℕ) : ℝ) := by
          have : 0 < d := by omega
          positivity
        simp only [Finset.card_image_of_injective _ (affinePt_injective hdpos.ne' _ _), ih,
          Finset.sum_const, smul_eq_mul]
        rw [card_scaledCanonicalGrid (by omega), show 2 * (t + 2) = 2 + 2 * (t + 1) by omega,
          pow_add]; ring
      · intro p₁ hp₁ p₂ hp₂ hp12; change Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
        exact AxisRect.not_isHomogeneous_self (AxisRect.singleton z)
          (AxisRect.isHomogeneous_of_subrect (AxisRect.singleton_le_bbox hz1)
            (AxisRect.singleton_le_bbox hz2)
            (gridInflation_copies_hom hd (by omega) hp₁ hp₂ hp12 (hne.image _) (hne.image _)))

theorem inGeneralPosition_gridInflationPoints {d : ℕ} (hd : 2 ≤ d) :
    ∀ {t : ℕ}, 1 ≤ t → InGeneralPosition (gridInflationPoints d t)
  | 0, ht => by omega
  | 1, _ => by rw [gridInflationPoints_one]; exact inGeneralPosition_scaledCanonicalGrid (by omega)
  | t + 2, _ => by
      have ih := inGeneralPosition_gridInflationPoints hd (t := t + 1) (by omega)
      have hne : (gridInflationPoints d (t + 1)).Nonempty :=
        Finset.card_pos.mp (by rw [card_gridInflationPoints hd (by omega)]; positivity)
      intro q₁ hq₁ q₂ hq₂ hq12; rw [gridInflationPoints_succ_of_one_le (by omega)] at hq₁ hq₂
      rcases Finset.mem_biUnion.mp hq₁ with ⟨p₁, hp₁, hz₁⟩
      rcases Finset.mem_biUnion.mp hq₂ with ⟨p₂, hp₂, hz₂⟩
      by_cases hp12 : p₁ = p₂
      · subst hp12; exact inGeneralPosition_affinePt (by positivity) _ _ ih q₁ hz₁ q₂ hz₂ hq12
      · have hhom := AxisRect.isHomogeneous_of_subrect (AxisRect.singleton_le_bbox hz₁)
          (AxisRect.singleton_le_bbox hz₂)
          (gridInflation_copies_hom hd (by omega) hp₁ hp₂ hp12 (hne.image _) (hne.image _))
        simp only [AxisRect.IsHomogeneous_def, AxisRect.singleton_xMax, AxisRect.singleton_xMin,
          AxisRect.singleton_yMax, AxisRect.singleton_yMin] at hhom
        exact ⟨by rcases hhom.1 with h | h <;> linarith, by rcases hhom.2 with h | h <;> linarith⟩

/-- For all `d ≥ 2` and `t ≥ 1`, the iterated grid inflation `P^d_t` has exact twin-width `d`. -/
theorem pointSetTwinWidth_gridInflationPoints {d : ℕ} (hd : 2 ≤ d) :
    ∀ {t : ℕ}, 1 ≤ t → pointSetTwinWidth (gridInflationPoints d t) = d
  | 0, ht => by omega
  | 1, _ => by rw [gridInflationPoints_one]; exact pointSetTwinWidth_scaledCanonicalGrid (by omega)
  | t + 2, _ => by
      have ih := pointSetTwinWidth_gridInflationPoints hd (t := t + 1) (by omega)
      have hne : (gridInflationPoints d (t + 1)).Nonempty :=
        Finset.card_pos.mp (by rw [card_gridInflationPoints hd (by omega)]; positivity)
      have hne2 : (gridInflationPoints d (t + 2)).Nonempty :=
        Finset.card_pos.mp (by rw [card_gridInflationPoints hd (by omega)]; positivity)
      have hGne : (scaledCanonicalGrid d).Nonempty :=
        Finset.card_pos.mp (by rw [card_scaledCanonicalGrid (by omega)]; positivity)
      have hspos : (0 : ℝ) < 1 / ((d * d : ℕ) : ℝ) := by positivity
      let copy : Point2 → Finset Point2 := fun p ↦
        (gridInflationPoints d (t + 1)).image
          (affinePt (1 / ((d * d : ℕ) : ℝ)) (xCoord p) (yCoord p))
      refine le_antisymm ?_ ?_
      · have hmc1 := mergeChain_biUnion_to_bboxes (d := d) (by omega) (scaledCanonicalGrid d) copy
          (fun _ _ ↦ hne.image _)
          (fun p₁ hp₁ p₂ hp₂ hp12 ↦
            gridInflation_copies_hom hd (by omega) hp₁ hp₂ hp12 (hne.image _) (hne.image _))
          (fun _ _ ↦ by rw [pointSetTwinWidth_image_affinePt hne hspos, ih])
        rcases mergeChain_lift_boxes hGne (inGeneralPosition_scaledCanonicalGrid (by omega))
          (fun p ↦ bboxOpt (copy p))
          (fun p₁ hp₁ p₂ hp₂ hx ↦ by
            have hgap := (scaledCanonicalGrid_coord_gap (by omega) hp₁ hp₂
              fun e ↦ ne_of_lt hx (congrArg xCoord e)).1
            rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hx)] at hgap
            simp only [copy, bboxOpt_of_nonempty (hne.image _)]
            linarith [(gridInflation_copy_bbox_bounds hd (t := t + 1) (by omega)
              p₁ (hne.image _)).2.1,
              (gridInflation_copy_bbox_bounds hd (t := t + 1) (by omega) p₂ (hne.image _)).1])
          (fun p₁ hp₁ p₂ hp₂ hy ↦ by
            have hgap := (scaledCanonicalGrid_coord_gap (by omega) hp₁ hp₂
              fun e ↦ ne_of_lt hy (congrArg yCoord e)).2
            rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hy)] at hgap
            simp only [copy, bboxOpt_of_nonempty (hne.image _)]
            linarith [(gridInflation_copy_bbox_bounds hd (t := t + 1) (by omega)
              p₁ (hne.image _)).2.2.2,
              (gridInflation_copy_bbox_bounds hd (t := t + 1) (by omega) p₂ (hne.image _)).2.2.1])
          with ⟨Rlast, hmc2⟩
        rw [pointSetTwinWidth_scaledCanonicalGrid (by omega)] at hmc2
        have hmc : MergeChain d ((gridInflationPoints d (t + 2)).image AxisRect.singleton)
            {Rlast} := by
          rw [gridInflationPoints_succ_of_one_le (by omega)]; exact hmc1.trans hmc2
        exact hmc.to_pointSetTwinWidth hne2
      · rcases hGne with ⟨p₀, hp₀⟩
        calc d = pointSetTwinWidth (gridInflationPoints d (t + 1)) := ih.symm
          _ = pointSetTwinWidth (copy p₀) := (pointSetTwinWidth_image_affinePt hne hspos _ _).symm
          _ ≤ pointSetTwinWidth (gridInflationPoints d (t + 2)) :=
              pointSetTwinWidth_le_of_subset
                (inGeneralPosition_gridInflationPoints hd (t := t + 2) (by omega))
                (by rw [gridInflationPoints_succ_of_one_le (t := t + 1) (by omega)]
                    exact Finset.subset_biUnion_of_mem copy hp₀) (hne.image _)

end Papers.arxiv_2310_04236
