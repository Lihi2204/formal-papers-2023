module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gupta, Marc van Kreveld, Othon
   Michail, Andreas Padalkin, "Collision Detection for Modular Robots -- it is easy to cause
   collisions and hard to avoid them", arXiv:2305.01015, https://arxiv.org/abs/2305.01015.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01015.Model
public import Papers.arxiv_2305_01015.ZonotopeBase
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adjacency Lists, Continuous Expansion-Node Absorption, and Path-Vector Norm Bounds

This module establishes shared structural foundations for the tree and general-graph algorithms of
`arXiv:2305.01015`:

* `AdjList`: adjacency-list representation of a connected grid shape `S` (each list has length
  `≤ 4`);
* `continuous_expNode_reduces_to_orig`: on any connected shape `S`, any continuous-time node
  collision without cycle collision can be perturbed to an overlap between two distinct
  non-contracting original modules;
* `tree_hasCollidingSchedule_iff`: exact zonotope characterization of `HasCollidingSchedule` on a
  tree shape;
* `sum_l1Norm_walkCouplingDelta_le_length`, `isPath_length_le_n_sub_one`,
  `l1Norm_walkCouplingDelta_le_B`: exact Manhattan-norm bounds for coupling vectors along walks and
  simple paths.
-/

namespace Papers.arxiv_2305_01015

public section

/-! ### Adjacency-list representation of grid shapes -/

/-- Adjacency-list representation of a grid shape `S`, giving `O(1)` access to each module's
(at most four) incident edges. -/
@[ext]
structure AdjList (S : Shape) where
  /-- List of neighbors of each module `u`. -/
  nbrs : Fin S.n → List (Fin S.n)
  /-- Each neighbor list has no duplicate entries. -/
  nodup : ∀ u, (nbrs u).Nodup
  /-- Membership in `nbrs u` coincides with adjacency in `S`. -/
  mem_iff : ∀ u v, v ∈ nbrs u ↔ S.adj.Adj u v

/-- Every vertex in an `AdjList` of a grid shape has at most four neighbors. -/
theorem AdjList.length_le_four {S : Shape} (G : AdjList S) (u : Fin S.n) :
    (G.nbrs u).length ≤ 4 := by
  classical
  have h1 : (G.nbrs u).length = (G.nbrs u).toFinset.card :=
    (List.toFinset_card_of_nodup (G.nodup u)).symm
  have h2 : (G.nbrs u).toFinset = Finset.univ.filter (S.adj.Adj u) := by
    ext v
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and, G.mem_iff]
  rw [h1, h2]
  exact S.card_neighbors_le_four u

/-- Construct a canonical `AdjList` from any shape with decidable adjacency. -/
@[expose] def AdjList.ofShape (S : Shape) [DecidableRel S.adj.Adj] : AdjList S where
  nbrs u := (List.finRange S.n).filter (fun v => decide (S.adj.Adj u v))
  nodup u := (List.nodup_finRange S.n).filter _
  mem_iff u v := by simp

/-! ### Continuous expansion-node absorption on any cycle-collision-free shape -/

private theorem exists_lt_one_affine_pos (a b : Fin 8 → ℝ) (h1 : ∀ i, 0 < a i + b i) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∀ i, 0 < a i + b i * lam := by
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i => a i + b i)
  have hm : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => h1 i
  have hmi : ∀ i, m ≤ a i + b i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  let B : ℝ := (∑ i : Fin 8, |b i|) + 1
  have hB_pos : 0 < B := by
    have hsum : 0 ≤ ∑ i : Fin 8, |b i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have hBi : ∀ i : Fin 8, |b i| ≤ B := fun i => by
    have hle : |b i| ≤ ∑ j : Fin 8, |b j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (b j)) (Finset.mem_univ i)
    linarith
  let eps : ℝ := min (1 / 2) (m / (2 * B))
  have heps_pos : 0 < eps := lt_min (by norm_num) (div_pos hm (by linarith))
  have heps_half : eps ≤ 1 / 2 := min_le_left _ _
  have heps_m : eps ≤ m / (2 * B) := min_le_right _ _
  refine ⟨1 - eps, by linarith, by linarith, fun i => ?_⟩
  have h1' : eps * |b i| ≤ m / 2 := by
    calc eps * |b i|
        ≤ (m / (2 * B)) * B := mul_le_mul heps_m (hBi i) (abs_nonneg _) (by positivity)
      _ = m / 2 := by field_simp
  have h2' : b i * eps ≤ eps * |b i| := by
    have := le_abs_self (b i)
    nlinarith
  have h3' : a i + b i * (1 - eps) = (a i + b i) - b i * eps := by ring
  linarith [hmi i]

private def scaledSched {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t lam : ℝ) :
    ContinuousSchedule ops.numCouplings :=
  fun c => -(lam * progress (t₀ c) t)

private theorem progress_scaledSched {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (c : Fin ops.numCouplings) :
    progress (scaledSched ops t₀ t lam c) 0 = lam * progress (t₀ c) t := by
  unfold scaledSched
  rw [progress_eq_max, progress_eq_max]
  have hp0 : 0 ≤ max 0 (min 1 (t - t₀ c)) := le_max_left _ _
  have hp1 : max 0 (min 1 (t - t₀ c)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have hm0 : 0 ≤ lam * max 0 (min 1 (t - t₀ c)) := mul_nonneg h0 hp0
  have hm1 : lam * max 0 (min 1 (t - t₀ c)) ≤ 1 := by nlinarith
  simp only [zero_sub, neg_neg]
  rw [min_eq_right hm1, max_eq_right hm0]

private theorem walkDisp_scaledSched {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {u v : Fin S.n} (p : S.adj.Walk u v) :
    walkDisp ops (scaledSched ops t₀ t lam) 0 p =
      (lam * (walkDisp ops t₀ t p).1, lam * (walkDisp ops t₀ t p).2) := by
  refine Prod.ext ?_ ?_
  · rw [walkDisp_fst, walkDisp_fst, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [progress_scaledSched ops t₀ t lam h0 h1 c, mul_assoc]
  · rw [walkDisp_snd, walkDisp_snd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [progress_scaledSched ops t₀ t lam h0 h1 c, mul_assoc]

private theorem not_hasCycleCollisionAt_scaledSched {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hnc : ¬ HasCycleCollisionAt ops t₀ t) :
    ¬ HasCycleCollisionAt ops (scaledSched ops t₀ t lam) 0 := by
  rintro ⟨u, p, hp⟩
  apply hp
  rw [walkDisp_scaledSched ops t₀ t lam h0 h1 p]
  have hzero : walkDisp ops t₀ t p = (0, 0) := by
    by_contra hne
    exact hnc ⟨u, p, hne⟩
  rw [hzero]
  simp

private theorem nodePosAt_scaledSched {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hnc : ¬ HasCycleCollisionAt ops t₀ t) (v : Fin S.n) :
    nodePosAt ops (scaledSched ops t₀ t lam) 0 S.anchor v =
      (((S.pos v).1 : ℝ) + lam * (walkDisp ops t₀ t (S.connected S.anchor v).some).1,
       ((S.pos v).2 : ℝ) + lam * (walkDisp ops t₀ t (S.connected S.anchor v).some).2) := by
  have hnc' := not_hasCycleCollisionAt_scaledSched ops t₀ t lam h0 h1 hnc
  rw [nodePosAt_eq_of_walk ops _ 0 hnc' S.anchor v (S.connected S.anchor v).some,
    walkDisp_scaledSched ops t₀ t lam h0 h1]

private theorem entityBox_affine {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ)
    (hnc : ¬ HasCycleCollisionAt ops t₀ t) (e : Entity ops) :
    ∃ a1 b1 a2 b2 a3 b3 a4 b4 : ℝ,
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
        entityBox ops (scaledSched ops t₀ t lam) 0 S.anchor e =
          ⟨a1 + b1 * lam, a2 + b2 * lam, a3 + b3 * lam, a4 + b4 * lam⟩ := by
  cases e with
  | orig v =>
    set d := walkDisp ops t₀ t (S.connected S.anchor v).some
    refine ⟨(S.pos v).1, d.1, (S.pos v).1 + 1, d.1, (S.pos v).2, d.2, (S.pos v).2 + 1, d.2,
      fun lam h0 h1 => ?_⟩
    rw [entityBox_orig, nodePosAt_scaledSched ops t₀ t lam h0 h1 hnc v]
    ext <;> simp only [Box.unitSquare_xMin, Box.unitSquare_xMax, Box.unitSquare_yMin,
      Box.unitSquare_yMax] <;> ring
  | exp u v hlt hexp =>
    set du := walkDisp ops t₀ t (S.connected S.anchor u).some
    set dv := walkDisp ops t₀ t (S.connected S.anchor v).some
    by_cases h1 : (S.pos v).1 = (S.pos u).1 + 1
    · refine ⟨(S.pos u).1 + 1, du.1, (S.pos v).1, dv.1, (S.pos u).2, du.2, (S.pos u).2 + 1, du.2,
        fun lam h0 h1' => ?_⟩
      rw [entityBox_exp, nodePosAt_scaledSched ops t₀ t lam h0 h1' hnc u,
        nodePosAt_scaledSched ops t₀ t lam h0 h1' hnc v, expansionBox_eq]
      simp only [h1, ↓reduceIte]
      ext <;> dsimp only <;> ring
    · by_cases h2 : (S.pos u).1 = (S.pos v).1 + 1
      · refine ⟨(S.pos v).1 + 1, dv.1, (S.pos u).1, du.1, (S.pos u).2, du.2, (S.pos u).2 + 1,
          du.2, fun lam h0 h1' => ?_⟩
        rw [entityBox_exp, nodePosAt_scaledSched ops t₀ t lam h0 h1' hnc u,
          nodePosAt_scaledSched ops t₀ t lam h0 h1' hnc v, expansionBox_eq]
        simp only [h1, ↓reduceIte]
        simp only [h2, ↓reduceIte]
        ext <;> dsimp only <;> ring
      · by_cases h3 : (S.pos v).2 = (S.pos u).2 + 1
        · refine ⟨(S.pos u).1, du.1, (S.pos u).1 + 1, du.1, (S.pos u).2 + 1, du.2, (S.pos v).2,
            dv.2, fun lam h0 h1' => ?_⟩
          rw [entityBox_exp, nodePosAt_scaledSched ops t₀ t lam h0 h1' hnc u,
            nodePosAt_scaledSched ops t₀ t lam h0 h1' hnc v, expansionBox_eq]
          simp only [h1, h2, ↓reduceIte]
          simp only [h3, ↓reduceIte]
          ext <;> dsimp only <;> ring
        · refine ⟨(S.pos u).1, du.1, (S.pos u).1 + 1, du.1, (S.pos v).2 + 1, dv.2, (S.pos u).2,
            du.2, fun lam h0 h1' => ?_⟩
          rw [entityBox_exp, nodePosAt_scaledSched ops t₀ t lam h0 h1' hnc u,
            nodePosAt_scaledSched ops t₀ t lam h0 h1' hnc v, expansionBox_eq]
          simp only [h1, h2, h3, ↓reduceIte]
          ext <;> dsimp only <;> ring

private theorem entityBox_scaledSched_one {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ)
    (hnc : ¬ HasCycleCollisionAt ops t₀ t) (e : Entity ops) :
    entityBox ops (scaledSched ops t₀ t 1) 0 S.anchor e =
      entityBox ops t₀ t S.anchor e := by
  have hpos : ∀ v, nodePosAt ops (scaledSched ops t₀ t 1) 0 S.anchor v =
      nodePosAt ops t₀ t S.anchor v := fun v => by
    rw [nodePosAt_scaledSched ops t₀ t 1 (by norm_num) (by norm_num) hnc v,
      nodePosAt_eq_of_walk ops t₀ t hnc S.anchor v (S.connected S.anchor v).some]
    simp
  cases e with
  | orig v => rw [entityBox_orig, entityBox_orig, hpos]
  | exp u v hlt hexp => rw [entityBox_exp, entityBox_exp, hpos, hpos]

private theorem exists_scaledSched_overlaps {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ)
    (hnc : ¬ HasCycleCollisionAt ops t₀ t) {e₁ e₂ : Entity ops}
    (hov : (entityBox ops t₀ t S.anchor e₁).Overlaps (entityBox ops t₀ t S.anchor e₂)) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      (entityBox ops (scaledSched ops t₀ t lam) 0 S.anchor e₁).Overlaps
        (entityBox ops (scaledSched ops t₀ t lam) 0 S.anchor e₂) := by
  rcases entityBox_affine ops t₀ t hnc e₁ with ⟨a1, b1, a2, b2, a3, b3, a4, b4, hB1⟩
  rcases entityBox_affine ops t₀ t hnc e₂ with ⟨c1, d1, c2, d2, c3, d3, c4, d4, hB2⟩
  have h1B1 : entityBox ops t₀ t S.anchor e₁ = ⟨a1 + b1, a2 + b2, a3 + b3, a4 + b4⟩ := by
    rw [← entityBox_scaledSched_one ops t₀ t hnc, hB1 1 (by norm_num) (by norm_num)]
    simp
  have h1B2 : entityBox ops t₀ t S.anchor e₂ = ⟨c1 + d1, c2 + d2, c3 + d3, c4 + d4⟩ := by
    rw [← entityBox_scaledSched_one ops t₀ t hnc, hB2 1 (by norm_num) (by norm_num)]
    simp
  rw [h1B1, h1B2, Box.overlaps_iff] at hov
  let α : Fin 8 → ℝ := ![a2 - a1, c2 - c1, a4 - a3, c4 - c3, c2 - a1, a2 - c1, c4 - a3, a4 - c3]
  let β : Fin 8 → ℝ := ![b2 - b1, d2 - d1, b4 - b3, d4 - d3, d2 - b1, b2 - d1, d4 - b3, b4 - d3]
  have hαβ : ∀ i : Fin 8, 0 < α i + β i := by
    intro i
    fin_cases i <;> dsimp [α, β] <;>
      linarith [hov.1, hov.2.1, hov.2.2.1, hov.2.2.2.1,
        hov.2.2.2.2.1, hov.2.2.2.2.2.1, hov.2.2.2.2.2.2.1, hov.2.2.2.2.2.2.2]
  rcases exists_lt_one_affine_pos α β hαβ with ⟨lam, hl0, hl1, hpos⟩
  refine ⟨lam, hl0, hl1, ?_⟩
  rw [hB1 lam (le_of_lt hl0) (le_of_lt hl1), hB2 lam (le_of_lt hl0) (le_of_lt hl1),
    Box.overlaps_iff]
  have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2; have h3 := hpos 3
  have h4 := hpos 4; have h5 := hpos 5; have h6 := hpos 6; have h7 := hpos 7
  dsimp [α, β] at h0 h1 h2 h3 h4 h5 h6 h7
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

private theorem expBox_endpoints_geom {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ)
    (hnc : ¬ HasCycleCollisionAt ops t₀ t)
    (hlt1 : ∀ c, progress (t₀ c) t < 1)
    {u v : Fin S.n} (hlt : u < v) (hexp : ops.op u v = some .expand) :
    ∃ (a b : Fin S.n) (α : ℝ),
      ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧ 0 ≤ α ∧ α < 1 ∧
      let pa := nodePosAt ops t₀ t S.anchor a
      let pb := nodePosAt ops t₀ t S.anchor b
      ((pb = (pa.1 + 1 + α, pa.2) ∧
          entityBox ops t₀ t S.anchor (.exp u v hlt hexp) =
            ⟨pa.1 + 1, pa.1 + 1 + α, pa.2, pa.2 + 1⟩) ∨
       (pb = (pa.1, pa.2 + 1 + α) ∧
          entityBox ops t₀ t S.anchor (.exp u v hlt hexp) =
            ⟨pa.1, pa.1 + 1, pa.2 + 1, pa.2 + 1 + α⟩)) := by
  have his : (ops.op u v).isSome := by simp [hexp]
  have hadj : S.adj.Adj u v := ops.op_adj u v his
  have hc_is : (ops.coupling u v).isSome := (ops.coupling_isSome_iff u v).mpr his
  rcases Option.isSome_iff_exists.mp hc_is with ⟨c₀, hc₀⟩
  set α : ℝ := progress (t₀ c₀) t
  have hα0 : 0 ≤ α := progress_nonneg _ _
  have hα1 : α < 1 := hlt1 c₀
  have hdisp_uv : walkDisp ops t₀ t (.cons hadj .nil) =
      (α * (((S.pos v).1 - (S.pos u).1 : ℤ) : ℝ),
       α * (((S.pos v).2 - (S.pos u).2 : ℤ) : ℝ)) := by
    refine Prod.ext ?_ ?_
    · rw [walkDisp_fst, Finset.sum_eq_single c₀]
      · simp [OpSystem.couplingEdgeDelta_of_eq hc₀, OpSystem.edgeDelta_of_expand hexp, α]
      · intro c _ hne
        simp [OpSystem.couplingEdgeDelta_eq, hc₀, hne.symm]
      · intro h; exact absurd (Finset.mem_univ c₀) h
    · rw [walkDisp_snd, Finset.sum_eq_single c₀]
      · simp [OpSystem.couplingEdgeDelta_of_eq hc₀, OpSystem.edgeDelta_of_expand hexp, α]
      · intro c _ hne
        simp [OpSystem.couplingEdgeDelta_eq, hc₀, hne.symm]
      · intro h; exact absurd (Finset.mem_univ c₀) h
  have hsub := nodePosAt_sub_eq ops t₀ t hnc S.anchor u v (.cons hadj .nil)
  rw [hdisp_uv] at hsub
  dsimp only at hsub
  rcases gridAdj_cases (S.adj_grid hadj) with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hx' : (((S.pos v).1 - (S.pos u).1 : ℤ) : ℝ) = 1 := by exact_mod_cast hx
    have hy' : (((S.pos v).2 - (S.pos u).2 : ℤ) : ℝ) = 0 := by exact_mod_cast hy
    rw [hx', hy'] at hsub
    refine ⟨u, v, α, Or.inl ⟨rfl, rfl⟩, hα0, hα1, Or.inl ⟨?_, ?_⟩⟩
    · exact Prod.ext (by linarith [hsub.1]) (by linarith [hsub.2])
    · have hcond : (S.pos v).1 = (S.pos u).1 + 1 := by omega
      rw [entityBox_exp, expansionBox_eq]
      simp only [hcond, ↓reduceIte]
      ext <;> dsimp only; linarith [hsub.1]
  · have hx' : (((S.pos v).1 - (S.pos u).1 : ℤ) : ℝ) = -1 := by exact_mod_cast hx
    have hy' : (((S.pos v).2 - (S.pos u).2 : ℤ) : ℝ) = 0 := by exact_mod_cast hy
    rw [hx', hy'] at hsub
    refine ⟨v, u, α, Or.inr ⟨rfl, rfl⟩, hα0, hα1, Or.inl ⟨?_, ?_⟩⟩
    · exact Prod.ext (by linarith [hsub.1]) (by linarith [hsub.2])
    · have hcond1 : ¬ ((S.pos v).1 = (S.pos u).1 + 1) := by omega
      have hcond2 : (S.pos u).1 = (S.pos v).1 + 1 := by omega
      rw [entityBox_exp, expansionBox_eq]
      simp only [hcond1, ↓reduceIte]
      simp only [hcond2, ↓reduceIte]
      ext <;> dsimp only <;> linarith [hsub.1, hsub.2]
  · have hx' : (((S.pos v).1 - (S.pos u).1 : ℤ) : ℝ) = 0 := by exact_mod_cast hx
    have hy' : (((S.pos v).2 - (S.pos u).2 : ℤ) : ℝ) = 1 := by exact_mod_cast hy
    rw [hx', hy'] at hsub
    refine ⟨u, v, α, Or.inl ⟨rfl, rfl⟩, hα0, hα1, Or.inr ⟨?_, ?_⟩⟩
    · exact Prod.ext (by linarith [hsub.1]) (by linarith [hsub.2])
    · have hcond1 : ¬ ((S.pos v).1 = (S.pos u).1 + 1) := by omega
      have hcond2 : ¬ ((S.pos u).1 = (S.pos v).1 + 1) := by omega
      have hcond3 : (S.pos v).2 = (S.pos u).2 + 1 := by omega
      rw [entityBox_exp, expansionBox_eq]
      simp only [hcond1, hcond2, ↓reduceIte]
      simp only [hcond3, ↓reduceIte]
      ext <;> dsimp only; linarith [hsub.2]
  · have hx' : (((S.pos v).1 - (S.pos u).1 : ℤ) : ℝ) = 0 := by exact_mod_cast hx
    have hy' : (((S.pos v).2 - (S.pos u).2 : ℤ) : ℝ) = -1 := by exact_mod_cast hy
    rw [hx', hy'] at hsub
    refine ⟨v, u, α, Or.inr ⟨rfl, rfl⟩, hα0, hα1, Or.inr ⟨?_, ?_⟩⟩
    · exact Prod.ext (by linarith [hsub.1]) (by linarith [hsub.2])
    · have hcond1 : ¬ ((S.pos v).1 = (S.pos u).1 + 1) := by omega
      have hcond2 : ¬ ((S.pos u).1 = (S.pos v).1 + 1) := by omega
      have hcond3 : ¬ ((S.pos v).2 = (S.pos u).2 + 1) := by omega
      rw [entityBox_exp, expansionBox_eq]
      simp only [hcond1, hcond2, hcond3, ↓reduceIte]
      ext <;> dsimp only <;> linarith [hsub.1, hsub.2]

private theorem not_contract_of_expand_endpoint {S : Shape} (ops : OpSystem S)
    {u v a w : Fin S.n} (hexp : ops.op u v = some .expand) (ha : a = u ∨ a = v) :
    ops.op a w ≠ some .contract := by
  intro hcon
  rcases ha with rfl | rfl
  · have hvw : v = w := ops.node_disjoint a v w (by simp [hexp]) (by simp [hcon])
    subst hvw; rw [hexp] at hcon; cases hcon
  · have hvu : ops.op a u = some .expand := by rw [ops.op_symm]; exact hexp
    have huw : u = w := ops.node_disjoint a u w (by simp [hvu]) (by simp [hcon])
    subst huw; rw [hvu] at hcon; cases hcon

private theorem exp_orig_reduce {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ)
    (hnc : ¬ HasCycleCollisionAt ops t₀ t) (hlt1 : ∀ c, progress (t₀ c) t < 1)
    {u v w : Fin S.n} (hlt : u < v) (hexp : ops.op u v = some .expand)
    (hov : (entityBox ops t₀ t S.anchor (.exp u v hlt hexp)).Overlaps
      (entityBox ops t₀ t S.anchor (.orig w))) :
    ∃ a : Fin S.n, a ≠ w ∧ ops.op a w ≠ some .contract ∧
      (Box.unitSquare (nodePosAt ops t₀ t S.anchor a)).Overlaps
        (Box.unitSquare (nodePosAt ops t₀ t S.anchor w)) := by
  rcases expBox_endpoints_geom ops t₀ t hnc hlt1 hlt hexp with
    ⟨a, b, α, hab, hα0, hα1, hgeom⟩
  have ha_mem : a = u ∨ a = v := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hb_mem : b = u ∨ b = v := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  set pa := nodePosAt ops t₀ t S.anchor a
  set pb := nodePosAt ops t₀ t S.anchor b
  set pw := nodePosAt ops t₀ t S.anchor w
  rw [entityBox_orig] at hov
  rcases hgeom with ⟨hpb, hbox⟩ | ⟨hpb, hbox⟩
  · rw [hbox, Box.overlaps_iff] at hov
    simp only [Box.unitSquare_xMin, Box.unitSquare_xMax, Box.unitSquare_yMin,
      Box.unitSquare_yMax] at hov
    have hneq_a : a ≠ w := fun h => by subst h; linarith [hov.2.2.2.2.1]
    have hneq_b : b ≠ w := fun h => by
      subst h
      have : pw.1 = pa.1 + 1 + α := by change pb.1 = _; rw [hpb]
      linarith [hov.2.2.2.2.2.1]
    by_cases hwx : pw.1 < pa.1 + 1
    · refine ⟨a, hneq_a, not_contract_of_expand_endpoint ops hexp ha_mem, ?_⟩
      rw [Box.overlaps_iff]
      simp only [Box.unitSquare_xMin, Box.unitSquare_xMax, Box.unitSquare_yMin, Box.unitSquare_yMax]
      exact ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith [hov.2.2.2.2.1], hwx, hov.2.2.2.2.2.2.1, hov.2.2.2.2.2.2.2⟩
    · refine ⟨b, hneq_b, not_contract_of_expand_endpoint ops hexp hb_mem, ?_⟩
      rw [Box.overlaps_iff]
      simp only [Box.unitSquare_xMin, Box.unitSquare_xMax, Box.unitSquare_yMin, Box.unitSquare_yMax]
      have hbx : pb.1 = pa.1 + 1 + α := by rw [hpb]
      have hby : pb.2 = pa.2 := by rw [hpb]
      exact ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith [hov.2.2.2.2.2.1], by linarith [hov.2.2.2.2.2.1],
        by linarith [hov.2.2.2.2.2.2.1], by linarith [hov.2.2.2.2.2.2.2]⟩
  · rw [hbox, Box.overlaps_iff] at hov
    simp only [Box.unitSquare_xMin, Box.unitSquare_xMax, Box.unitSquare_yMin,
      Box.unitSquare_yMax] at hov
    have hneq_a : a ≠ w := fun h => by subst h; linarith [hov.2.2.2.2.2.2.1]
    have hneq_b : b ≠ w := fun h => by
      subst h
      have : pw.2 = pa.2 + 1 + α := by change pb.2 = _; rw [hpb]
      linarith [hov.2.2.2.2.2.2.2]
    by_cases hwy : pw.2 < pa.2 + 1
    · refine ⟨a, hneq_a, not_contract_of_expand_endpoint ops hexp ha_mem, ?_⟩
      rw [Box.overlaps_iff]
      simp only [Box.unitSquare_xMin, Box.unitSquare_xMax, Box.unitSquare_yMin, Box.unitSquare_yMax]
      exact ⟨by linarith, by linarith, by linarith, by linarith,
        hov.2.2.2.2.1, hov.2.2.2.2.2.1, by linarith [hov.2.2.2.2.2.2.1], hwy⟩
    · refine ⟨b, hneq_b, not_contract_of_expand_endpoint ops hexp hb_mem, ?_⟩
      rw [Box.overlaps_iff]
      simp only [Box.unitSquare_xMin, Box.unitSquare_xMax, Box.unitSquare_yMin, Box.unitSquare_yMax]
      have hbx : pb.1 = pa.1 := by rw [hpb]
      have hby : pb.2 = pa.2 + 1 + α := by rw [hpb]
      exact ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith [hov.2.2.2.2.1], by linarith [hov.2.2.2.2.2.1],
        by linarith [hov.2.2.2.2.2.2.2], by linarith [hov.2.2.2.2.2.2.2]⟩

private theorem exp_endpoints_disjoint {S : Shape} (ops : OpSystem S)
    {u₁ v₁ u₂ v₂ : Fin S.n} (hlt₁ : u₁ < v₁) (hexp₁ : ops.op u₁ v₁ = some .expand)
    (hlt₂ : u₂ < v₂) (hexp₂ : ops.op u₂ v₂ = some .expand)
    (hne : (Entity.exp u₁ v₁ hlt₁ hexp₁) ≠ Entity.exp u₂ v₂ hlt₂ hexp₂)
    {x y : Fin S.n} (hx : x = u₁ ∨ x = v₁) (hy : y = u₂ ∨ y = v₂) : x ≠ y := by
  intro hxy
  have hv₁u₁ : ops.op v₁ u₁ = some .expand := by rw [ops.op_symm]; exact hexp₁
  have hv₂u₂ : ops.op v₂ u₂ = some .expand := by rw [ops.op_symm]; exact hexp₂
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · subst hxy
    have hv : v₁ = v₂ := ops.node_disjoint _ _ _ (by rw [hexp₁]; rfl) (by rw [hexp₂]; rfl)
    subst hv; exact hne rfl
  · subst hxy
    have hv : v₁ = u₂ := ops.node_disjoint _ _ _ (by rw [hexp₁]; rfl) (by rw [hv₂u₂]; rfl)
    exact absurd (lt_trans hlt₂ (hv ▸ hlt₁)) (lt_irrefl _)
  · subst hxy
    have hu : u₁ = v₂ := ops.node_disjoint _ _ _ (by rw [hv₁u₁]; rfl) (by rw [hexp₂]; rfl)
    exact absurd (lt_trans hlt₁ (hu ▸ hlt₂)) (lt_irrefl _)
  · subst hxy
    have hu : u₁ = u₂ := ops.node_disjoint _ _ _ (by rw [hv₁u₁]; rfl) (by rw [hv₂u₂]; rfl)
    subst hu; exact hne rfl

private theorem hv_exp_reduce {a₁ b₁ a₂ b₂ : ℝ × ℝ} {α₁ α₂ : ℝ}
    (hα₁ : α₁ < 1) (hα₂ : α₂ < 1)
    (hb₁ : b₁ = (a₁.1 + 1 + α₁, a₁.2)) (hb₂ : b₂ = (a₂.1, a₂.2 + 1 + α₂))
    (hov : (Box.mk (a₁.1 + 1) (a₁.1 + 1 + α₁) a₁.2 (a₁.2 + 1)).Overlaps
      (Box.mk a₂.1 (a₂.1 + 1) (a₂.2 + 1) (a₂.2 + 1 + α₂))) :
    (Box.unitSquare a₁).Overlaps (Box.unitSquare a₂) ∨
    (Box.unitSquare a₁).Overlaps (Box.unitSquare b₂) ∨
    (Box.unitSquare b₁).Overlaps (Box.unitSquare a₂) ∨
    (Box.unitSquare b₁).Overlaps (Box.unitSquare b₂) := by
  subst hb₁; subst hb₂
  rw [Box.overlaps_iff] at hov
  by_cases hx : a₂.1 < a₁.1 + 1 <;> by_cases hy : a₁.2 < a₂.2 + 1
  · left
    rw [Box.overlaps_iff]
    simp only [Box.unitSquare_xMin, Box.unitSquare_xMax, Box.unitSquare_yMin, Box.unitSquare_yMax]
    exact ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith [hov.2.2.2.2.1], hx, hy, by linarith [hov.2.2.2.2.2.2.2]⟩
  · right; left
    rw [Box.overlaps_iff]
    simp only [Box.unitSquare_xMin, Box.unitSquare_xMax, Box.unitSquare_yMin, Box.unitSquare_yMax]
    exact ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith [hov.2.2.2.2.1], by linarith,
      by linarith [hov.2.2.2.2.2.2.1], by linarith [hov.2.2.2.2.2.2.1]⟩
  · right; right; left
    rw [Box.overlaps_iff]
    simp only [Box.unitSquare_xMin, Box.unitSquare_xMax, Box.unitSquare_yMin, Box.unitSquare_yMax]
    exact ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith [hov.2.2.2.2.2.1], by linarith [hov.2.2.2.2.2.1],
      by linarith, by linarith [hov.2.2.2.2.2.2.2]⟩
  · right; right; right
    rw [Box.overlaps_iff]
    simp only [Box.unitSquare_xMin, Box.unitSquare_xMax, Box.unitSquare_yMin, Box.unitSquare_yMax]
    exact ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith [hov.2.2.2.2.2.1], by linarith [hov.2.2.2.2.2.1],
      by linarith [hov.2.2.2.2.2.2.1], by linarith [hov.2.2.2.2.2.2.1]⟩

/-- **Continuous expansion-node absorption** (works on any connected shape `S`):
whenever a continuous schedule `t₀` causes a node collision at time `t` without a cycle collision,
there is a perturbed schedule `t₀'` with no cycle collision at time `0` at which two distinct
non-contracting original modules overlap. -/
theorem continuous_expNode_reduces_to_orig {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ)
    (hnc : ¬ HasCycleCollisionAt ops t₀ t) (hnode : HasNodeCollisionAt ops t₀ t) :
    ∃ (t₀' : ContinuousSchedule ops.numCouplings) (v w : Fin S.n),
      ¬ HasCycleCollisionAt ops t₀' 0 ∧
      v ≠ w ∧ ops.op v w ≠ some .contract ∧
      (Box.unitSquare (nodePosAt ops t₀' 0 S.anchor v)).Overlaps
        (Box.unitSquare (nodePosAt ops t₀' 0 S.anchor w)) := by
  rcases hnode with ⟨e₁, e₂, hne, hncp, hov⟩
  rcases exists_scaledSched_overlaps ops t₀ t hnc hov with ⟨lam, hl0, hl1, hov'⟩
  let t₀' := scaledSched ops t₀ t lam
  have hnc' : ¬ HasCycleCollisionAt ops t₀' 0 :=
    not_hasCycleCollisionAt_scaledSched ops t₀ t lam (le_of_lt hl0) (le_of_lt hl1) hnc
  have hlt1 : ∀ c, progress (t₀' c) 0 < 1 := fun c => by
    rw [progress_scaledSched ops t₀ t lam (le_of_lt hl0) (le_of_lt hl1) c]
    have hp1 : progress (t₀ c) t ≤ 1 := progress_le_one _ _
    nlinarith
  cases e₁ with
  | orig v =>
    cases e₂ with
    | orig w =>
      rw [entityBox_orig, entityBox_orig] at hov'
      exact ⟨t₀', v, w, hnc', fun h => hne (h ▸ rfl), hncp, hov'⟩
    | exp u₂ v₂ hlt₂ hexp₂ =>
      rcases exp_orig_reduce ops t₀' 0 hnc' hlt1 hlt₂ hexp₂ hov'.symm with
        ⟨a, hne', hcon, hov''⟩
      exact ⟨t₀', a, v, hnc', hne', hcon, hov''⟩
  | exp u₁ v₁ hlt₁ hexp₁ =>
    cases e₂ with
    | orig w =>
      rcases exp_orig_reduce ops t₀' 0 hnc' hlt1 hlt₁ hexp₁ hov' with
        ⟨a, hne', hcon, hov''⟩
      exact ⟨t₀', a, w, hnc', hne', hcon, hov''⟩
    | exp u₂ v₂ hlt₂ hexp₂ =>
      rcases expBox_endpoints_geom ops t₀' 0 hnc' hlt1 hlt₁ hexp₁ with
        ⟨a₁, b₁, α₁, hab₁, _, hα₁, hgeom₁⟩
      rcases expBox_endpoints_geom ops t₀' 0 hnc' hlt1 hlt₂ hexp₂ with
        ⟨a₂, b₂, α₂, hab₂, _, hα₂, hgeom₂⟩
      have ha₁m : a₁ = u₁ ∨ a₁ = v₁ := by rcases hab₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hb₁m : b₁ = u₁ ∨ b₁ = v₁ := by rcases hab₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have ha₂m : a₂ = u₂ ∨ a₂ = v₂ := by rcases hab₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hb₂m : b₂ = u₂ ∨ b₂ = v₂ := by rcases hab₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      rcases hgeom₁ with ⟨hb₁, hbox₁⟩ | ⟨hb₁, hbox₁⟩ <;>
        rcases hgeom₂ with ⟨hb₂, hbox₂⟩ | ⟨hb₂, hbox₂⟩
      · rw [hbox₁, hbox₂, Box.overlaps_iff] at hov'
        refine ⟨t₀', a₁, a₂, hnc', exp_endpoints_disjoint ops hlt₁ hexp₁ hlt₂ hexp₂ hne ha₁m ha₂m,
          not_contract_of_expand_endpoint ops hexp₁ ha₁m, ?_⟩
        rw [Box.overlaps_iff]
        simp only [Box.unitSquare_xMin, Box.unitSquare_xMax, Box.unitSquare_yMin,
          Box.unitSquare_yMax]
        exact ⟨by linarith, by linarith, by linarith, by linarith,
          by linarith [hov'.2.2.2.2.1], by linarith [hov'.2.2.2.2.2.1],
          hov'.2.2.2.2.2.2.1, hov'.2.2.2.2.2.2.2⟩
      · rw [hbox₁, hbox₂] at hov'
        rcases hv_exp_reduce hα₁ hα₂ hb₁ hb₂ hov' with h | h | h | h
        · exact ⟨t₀', a₁, a₂, hnc',
            exp_endpoints_disjoint ops hlt₁ hexp₁ hlt₂ hexp₂ hne ha₁m ha₂m,
            not_contract_of_expand_endpoint ops hexp₁ ha₁m, h⟩
        · exact ⟨t₀', a₁, b₂, hnc',
            exp_endpoints_disjoint ops hlt₁ hexp₁ hlt₂ hexp₂ hne ha₁m hb₂m,
            not_contract_of_expand_endpoint ops hexp₁ ha₁m, h⟩
        · exact ⟨t₀', b₁, a₂, hnc',
            exp_endpoints_disjoint ops hlt₁ hexp₁ hlt₂ hexp₂ hne hb₁m ha₂m,
            not_contract_of_expand_endpoint ops hexp₁ hb₁m, h⟩
        · exact ⟨t₀', b₁, b₂, hnc',
            exp_endpoints_disjoint ops hlt₁ hexp₁ hlt₂ hexp₂ hne hb₁m hb₂m,
            not_contract_of_expand_endpoint ops hexp₁ hb₁m, h⟩
      · rw [hbox₁, hbox₂] at hov'
        rcases hv_exp_reduce hα₂ hα₁ hb₂ hb₁ hov'.symm with h | h | h | h
        · exact ⟨t₀', a₂, a₁, hnc',
            (exp_endpoints_disjoint ops hlt₁ hexp₁ hlt₂ hexp₂ hne ha₁m ha₂m).symm,
            not_contract_of_expand_endpoint ops hexp₂ ha₂m, h⟩
        · exact ⟨t₀', a₂, b₁, hnc',
            (exp_endpoints_disjoint ops hlt₁ hexp₁ hlt₂ hexp₂ hne hb₁m ha₂m).symm,
            not_contract_of_expand_endpoint ops hexp₂ ha₂m, h⟩
        · exact ⟨t₀', b₂, a₁, hnc',
            (exp_endpoints_disjoint ops hlt₁ hexp₁ hlt₂ hexp₂ hne ha₁m hb₂m).symm,
            not_contract_of_expand_endpoint ops hexp₂ hb₂m, h⟩
        · exact ⟨t₀', b₂, b₁, hnc',
            (exp_endpoints_disjoint ops hlt₁ hexp₁ hlt₂ hexp₂ hne hb₁m hb₂m).symm,
            not_contract_of_expand_endpoint ops hexp₂ hb₂m, h⟩
      · rw [hbox₁, hbox₂, Box.overlaps_iff] at hov'
        refine ⟨t₀', a₁, a₂, hnc', exp_endpoints_disjoint ops hlt₁ hexp₁ hlt₂ hexp₂ hne ha₁m ha₂m,
          not_contract_of_expand_endpoint ops hexp₁ ha₁m, ?_⟩
        rw [Box.overlaps_iff]
        simp only [Box.unitSquare_xMin, Box.unitSquare_xMax, Box.unitSquare_yMin,
          Box.unitSquare_yMax]
        exact ⟨by linarith, by linarith, by linarith, by linarith,
          hov'.2.2.2.2.1, hov'.2.2.2.2.2.1,
          by linarith [hov'.2.2.2.2.2.2.1], by linarith [hov'.2.2.2.2.2.2.2]⟩

/-- The coupling path-vector family `Vec(v, w)` along the unique `v`-to-`w` path in a tree `S`. -/
@[expose] noncomputable def treePathVecs {S : Shape} (hT : S.IsTree) (ops : OpSystem S)
    (v w : Fin S.n) : Fin ops.numCouplings → GridPos :=
  fun c => ops.walkCouplingDelta c (S.treePath hT v w)

/-- Evaluation of `treePathVecs` at coupling `c`. -/
@[simp] theorem treePathVecs_apply {S : Shape} (hT : S.IsTree) (ops : OpSystem S)
    (v w : Fin S.n) (c : Fin ops.numCouplings) :
    treePathVecs hT ops v w c = ops.walkCouplingDelta c (S.treePath hT v w) := rfl

/-- Exact zonotope characterization of `HasCollidingSchedule` on a tree shape `S`. -/
theorem tree_hasCollidingSchedule_iff {S : Shape} (hT : S.IsTree) (ops : OpSystem S) :
    HasCollidingSchedule ops ↔
      ∃ v w : Fin S.n, v ≠ w ∧ ops.op v w ≠ some .contract ∧
        ∃ p ∈ zonotopeAt (S.pos w) (treePathVecs hT ops v w),
          |((S.pos v).1 : ℝ) - p.1| < 1 ∧ |((S.pos v).2 : ℝ) - p.2| < 1 := by
  constructor
  · rintro ⟨t₀, t, hcyc | hnode⟩
    · exact absurd hcyc (not_hasCycleCollisionAt_tree hT ops t₀ t)
    · have hnc := not_hasCycleCollisionAt_tree hT ops t₀ t
      rcases continuous_expNode_reduces_to_orig ops t₀ t hnc hnode with
        ⟨t₀', v, w, hnc', hne, hcon, hov⟩
      rw [Box.unitSquare_overlaps_iff] at hov
      have hsub := nodePosAt_sub_eq ops t₀' 0 hnc' S.anchor v w (S.treePath hT v w)
      let p : ℝ × ℝ :=
        (((S.pos w).1 : ℝ) + (walkDisp ops t₀' 0 (S.treePath hT v w)).1,
         ((S.pos w).2 : ℝ) + (walkDisp ops t₀' 0 (S.treePath hT v w)).2)
      refine ⟨v, w, hne, hcon, p,
        ⟨fun c => progress (t₀' c) 0, fun c => ⟨progress_nonneg _ _, progress_le_one _ _⟩,
          rfl, rfl⟩, ?_, ?_⟩
      · have hdx : ((S.pos v).1 : ℝ) - p.1 =
            (nodePosAt ops t₀' 0 S.anchor v).1 - (nodePosAt ops t₀' 0 S.anchor w).1 := by
          dsimp only [p]; push_cast at hsub; linarith [hsub.1]
        rw [hdx]; exact hov.1
      · have hdy : ((S.pos v).2 : ℝ) - p.2 =
            (nodePosAt ops t₀' 0 S.anchor v).2 - (nodePosAt ops t₀' 0 S.anchor w).2 := by
          dsimp only [p]; push_cast at hsub; linarith [hsub.2]
        rw [hdy]; exact hov.2
  · rintro ⟨v, w, hne, hcon, p, ⟨α, hα, hp1, hp2⟩, hdx, hdy⟩
    let t₀ : ContinuousSchedule ops.numCouplings := fun c => -(α c)
    have hprog : ∀ c, progress (t₀ c) 0 = α c := fun c => by
      rw [progress_eq_max]
      simp only [t₀, zero_sub, neg_neg]
      rw [min_eq_right (hα c).2, max_eq_right (hα c).1]
    have hdisp : walkDisp ops t₀ 0 (S.treePath hT v w) =
        (∑ c : Fin ops.numCouplings, α c * ((treePathVecs hT ops v w c).1 : ℝ),
         ∑ c : Fin ops.numCouplings, α c * ((treePathVecs hT ops v w c).2 : ℝ)) := by
      ext <;> simp only [walkDisp_fst, walkDisp_snd, hprog, treePathVecs_apply]
    have hnc := not_hasCycleCollisionAt_tree hT ops t₀ 0
    have hsub := nodePosAt_sub_eq ops t₀ 0 hnc S.anchor v w (S.treePath hT v w)
    rw [hdisp] at hsub
    refine ⟨t₀, 0, Or.inr ⟨.orig v, .orig w, fun h => hne (Entity.orig.inj h), hcon, ?_⟩⟩
    rw [entityBox_orig, entityBox_orig, Box.unitSquare_overlaps_iff]
    have hx : (nodePosAt ops t₀ 0 S.anchor v).1 - (nodePosAt ops t₀ 0 S.anchor w).1 =
        ((S.pos v).1 : ℝ) - p.1 := by
      push_cast at hsub; linarith [hsub.1, hp1]
    have hy : (nodePosAt ops t₀ 0 S.anchor v).2 - (nodePosAt ops t₀ 0 S.anchor w).2 =
        ((S.pos v).2 : ℝ) - p.2 := by
      push_cast at hsub; linarith [hsub.2, hp2]
    rw [hx, hy]
    exact ⟨hdx, hdy⟩

/-! ### Path-vector Manhattan-norm bounds -/

private theorem l1Norm_vecAdd_le (a b : GridPos) : l1Norm (vecAdd a b) ≤ l1Norm a + l1Norm b := by
  rw [l1Norm_eq, l1Norm_eq, l1Norm_eq, vecAdd_fst, vecAdd_snd]
  have h1 := Int.natAbs_add_le a.1 b.1
  have h2 := Int.natAbs_add_le a.2 b.2
  omega

/-- Along any walk `p`, the sum of Manhattan norms of all coupling displacement vectors is at most
`p.length`. -/
theorem sum_l1Norm_walkCouplingDelta_le_length {S : Shape} (ops : OpSystem S)
    {u v : Fin S.n} (p : S.adj.Walk u v) :
    ∑ c : Fin ops.numCouplings, l1Norm (ops.walkCouplingDelta c p) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b d _ rest ih =>
    have hstep : ∑ c : Fin ops.numCouplings, l1Norm (ops.couplingEdgeDelta c a b) ≤ 1 := by
      cases hc : ops.coupling a b with
      | none =>
        simp [OpSystem.couplingEdgeDelta_eq, hc]
      | some c₀ =>
        rw [Finset.sum_eq_single c₀]
        · simpa [OpSystem.couplingEdgeDelta_of_eq hc] using ops.l1Norm_edgeDelta_le_one a b
        · intro c _ hne
          simp [OpSystem.couplingEdgeDelta_eq, hc, hne.symm]
        · intro h; exact absurd (Finset.mem_univ c₀) h
    have htri : ∑ c : Fin ops.numCouplings,
          l1Norm (vecAdd (ops.couplingEdgeDelta c a b) (ops.walkCouplingDelta c rest)) ≤
        (∑ c : Fin ops.numCouplings, l1Norm (ops.couplingEdgeDelta c a b)) +
          ∑ c : Fin ops.numCouplings, l1Norm (ops.walkCouplingDelta c rest) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun c _ => l1Norm_vecAdd_le _ _
    simp only [OpSystem.walkCouplingDelta_cons, SimpleGraph.Walk.length_cons]
    omega

/-- Any simple path in a shape `S` has length at most `S.n - 1`. -/
theorem isPath_length_le_n_sub_one {S : Shape} {u v : Fin S.n} {p : S.adj.Walk u v}
    (hp : p.IsPath) : p.length ≤ S.n - 1 := by
  have hcard : p.support.length ≤ Fintype.card (Fin S.n) := by
    simpa using List.Nodup.length_le_card hp.support_nodup
  rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hcard
  omega

private def walkCanonEdges {S : Shape} :
    ∀ {u v : Fin S.n}, S.adj.Walk u v → List (Fin S.n × Fin S.n)
  | _, _, .nil => []
  | u, _, .cons (v := w) _ rest =>
    (if u < w then (u, w) else (w, u)) :: walkCanonEdges rest

private theorem walkCanonEdges_mem_support {S : Shape} {u v : Fin S.n} (p : S.adj.Walk u v)
    {e : Fin S.n × Fin S.n} (he : e ∈ walkCanonEdges p) :
    e.1 ∈ p.support ∧ e.2 ∈ p.support ∧ e.1 < e.2 := by
  induction p with
  | nil => simp [walkCanonEdges] at he
  | @cons a b d hab rest ih =>
    simp only [walkCanonEdges, List.mem_cons] at he
    rcases he with rfl | he
    · by_cases hlt : a < b
      · simp [hlt, SimpleGraph.Walk.start_mem_support]
      · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) hab.ne.symm
        simp [hlt, hgt, SimpleGraph.Walk.start_mem_support]
    · rcases ih he with ⟨h1, h2, h3⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
      exact ⟨Or.inr h1, Or.inr h2, h3⟩

private theorem walkCanonEdges_nodup {S : Shape} {u v : Fin S.n} {p : S.adj.Walk u v}
    (hp : p.IsPath) : (walkCanonEdges p).Nodup := by
  induction p with
  | nil => simp [walkCanonEdges]
  | @cons a b d hab rest ih =>
    have hnd := hp.support_nodup
    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    have hrest : rest.IsPath := SimpleGraph.Walk.IsPath.of_cons hp
    simp only [walkCanonEdges, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hrest⟩
    rcases walkCanonEdges_mem_support rest hmem with ⟨h1, h2, _⟩
    by_cases hlt : a < b
    · simp only [hlt, ↓reduceIte] at h1; exact hnd.1 h1
    · simp only [hlt, ↓reduceIte] at h2; exact hnd.1 h2

private theorem l1Norm_walkCouplingDelta_le_filter_canon {S : Shape} (ops : OpSystem S)
    (c : Fin ops.numCouplings) {u v : Fin S.n} (p : S.adj.Walk u v) :
    l1Norm (ops.walkCouplingDelta c p) ≤
      ((walkCanonEdges p).filter (fun e => decide (ops.coupling e.1 e.2 = some c))).length := by
  induction p with
  | nil => simp [walkCanonEdges]
  | @cons a b d _ rest ih =>
    simp only [OpSystem.walkCouplingDelta_cons, walkCanonEdges, List.filter_cons]
    have htri := l1Norm_vecAdd_le (ops.couplingEdgeDelta c a b) (ops.walkCouplingDelta c rest)
    have hsym : ops.coupling (if a < b then (a, b) else (b, a)).1
        (if a < b then (a, b) else (b, a)).2 = ops.coupling a b := by
      split_ifs
      · rfl
      · exact ops.coupling_symm b a
    by_cases hc : ops.coupling a b = some c
    · have hcond : decide (ops.coupling (if a < b then (a, b) else (b, a)).1
          (if a < b then (a, b) else (b, a)).2 = some c) = true := by
        rw [hsym]; simp [hc]
      rw [hcond]
      simp only [↓reduceIte, List.length_cons]
      have h1 : l1Norm (ops.couplingEdgeDelta c a b) ≤ 1 := by
        simpa [OpSystem.couplingEdgeDelta_of_eq hc] using ops.l1Norm_edgeDelta_le_one a b
      omega
    · have h0 : ops.couplingEdgeDelta c a b = (0, 0) := OpSystem.couplingEdgeDelta_of_ne hc
      have hcond : decide (ops.coupling (if a < b then (a, b) else (b, a)).1
          (if a < b then (a, b) else (b, a)).2 = some c) = false := by
        rw [hsym]; simp [hc]
      rw [hcond, h0, vecAdd_zero_left]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- Under `CouplingSizeLe B`, every coupling displacement vector along a simple path has
Manhattan norm at most `B`. -/
theorem l1Norm_walkCouplingDelta_le_B {S : Shape} {ops : OpSystem S} {B : ℕ}
    (hB : ops.CouplingSizeLe B) (c : Fin ops.numCouplings)
    {u v : Fin S.n} {p : S.adj.Walk u v} (hp : p.IsPath) :
    l1Norm (ops.walkCouplingDelta c p) ≤ B := by
  let filt := (walkCanonEdges p).filter (fun e => decide (ops.coupling e.1 e.2 = some c))
  have hnd : filt.Nodup := (walkCanonEdges_nodup hp).filter _
  have hsub : filt.toFinset ⊆
      Finset.univ.filter (fun q : Fin S.n × Fin S.n =>
        q.1 < q.2 ∧ ops.coupling q.1 q.2 = some c) := by
    intro e he
    simp only [filt, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(walkCanonEdges_mem_support p he.1).2.2, he.2⟩
  calc l1Norm (ops.walkCouplingDelta c p)
      ≤ filt.length := l1Norm_walkCouplingDelta_le_filter_canon ops c p
    _ = filt.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.univ.filter (fun q : Fin S.n × Fin S.n =>
          q.1 < q.2 ∧ ops.coupling q.1 q.2 = some c)).card := Finset.card_le_card hsub
    _ ≤ B := hB c

end

end Papers.arxiv_2305_01015
