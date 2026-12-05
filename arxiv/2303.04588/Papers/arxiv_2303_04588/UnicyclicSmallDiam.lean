module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianfen Liao, Weijun Liu, "The group vertex
   magicness of unicyclic and bicyclic graphs", arXiv:2303.04588,
   https://arxiv.org/abs/2303.04588. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04588.GeneralizedSun

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Unicyclic Graphs of Diameter at Most Three and Structural Dichotomy (`arXiv:2303.04588v2`)

Formalizes the first half of Section 3 of Qianfen Liao and Weijun Liu, *The group vertex
magicness of unicyclic graphs and bicyclic graphs* (`arXiv:2303.04588v2`), together with reusable
distance, diameter, and iterated pendant-pruning structure theorems for unicyclic graphs:
- Diameter of `cycleGraph k` and exact distance/diameter formulas on `B.attachPendants count`,
- Pendant-free unicyclic characterization (`G ≃g cycleGraph k` for `3 ≤ k`),
- Iterated `deletePendants` structural dichotomy for `(ZMod 2)`-vertex magic unicyclic graphs of
  diameter at most `4` (`unicyclic_zmod_two_diam_le_four_dichotomy`),
- Unicyclic graphs of diameter `1` (`C_3`) and diameter `2` (Theorem 3.1),
- `A`-vertex magic characterization of `G_2(p_1, p_2)` (Proposition 3.2),
- Non-`(ZMod 2)`-magicness of `G_2(p_1, p_2)`, `G_3(p_1, p_2)`, and `G_4(p_1, p_2)`,
- Group vertex magic unicyclic graphs of diameter `3` (Theorem 3.3) together with the pure-cycle
  counterexamples `C_6` and `C_7`.

All results are proved under standard Lean axioms.

## Main declarations

- `diam_cycleGraph`, `dist_attachPendants_inl_inl`, `dist_attachPendants_inr_eq_add_one`,
  `dist_attachPendants_inr_inl`, `dist_attachPendants_inl_inr`,
  `dist_attachPendants_inr_inr_of_ne`, `diam_attachPendants_cycleGraph_of_forall_pos`
- `isUnicyclic_and_forall_not_isPendant_iff_iso_cycleGraph`,
  `unicyclic_zmod_two_diam_le_four_dichotomy`
- `unicyclic_diam_one_iff`, `cycleGraph_three_isGroupVertexMagic`
- `not_isGroupVertexMagic_unicyclicG1Diam2`, `unicyclic_diam_two_iff`,
  `thm_3_1_unicyclic_diam_two_isGroupVertexMagic_iff`
- `prop_3_2_unicyclicG2_isVertexMagic_iff`,
  `not_isVertexMagic_zmod_two_unicyclicG2`, `not_isGroupVertexMagic_unicyclicG2`,
  `not_isVertexMagic_zmod_two_unicyclicG3`, `not_isGroupVertexMagic_unicyclicG3`,
  `not_isVertexMagic_zmod_two_unicyclicG4`, `not_isGroupVertexMagic_unicyclicG4`
- `thm_3_3_counterexample_cycleGraph_six`, `thm_3_3_counterexample_cycleGraph_seven`,
  `diam_unicyclicG1`, `thm_3_3_unicyclic_diam_three_with_pendant_iff`,
  `thm_3_3_unicyclic_diam_three_isGroupVertexMagic_iff`

## Source correspondence

Section 3 (lines 207–272) of
`The-group-vertex-magicness-of-unicyclic-and-bicyclic-graphs.tex`
(`arXiv:2303.04588v2`).

## Formalization Notes

Theorem 3.3 (lines 268–271) omits the pure cycles `cycleGraph 6` and `cycleGraph 7`, both of
which are unicyclic of diameter `3` and `2`-regular (hence group vertex magic); see
`thm_3_3_counterexample_cycleGraph_six`, `thm_3_3_counterexample_cycleGraph_seven`, and
`README.md#formalization-notes`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2303_04588

open SimpleGraph

/-! ### 1. Cycle Diameter and Exact `attachPendants` Distance Formulas -/

section CycleAndAttachPendantsMetric

/-- Graph isomorphisms preserve `ℕ`-valued graph diameter. -/
theorem iso_diam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    H.diam = G.diam := by
  have hed : H.ediam = G.ediam := by
    rw [ediam_def, ediam_def, ← (Equiv.prodCongr e.toEquiv e.toEquiv).surjective.iSup_comp]
    exact iSup_congr fun p ↦ e.edist_eq p.1 p.2
  exact congrArg ENat.toNat hed

/-- A finite connected graph has finite extended diameter. -/
theorem connected_ediam_ne_top {V : Type*} [Finite V] {G : SimpleGraph V}
    (hConn : G.Connected) : G.ediam ≠ ⊤ := by
  have : Nonempty V := hConn.nonempty
  exact connected_iff_ediam_ne_top.mp hConn

/-- For `1 ≤ k`, `cycleGraph k` is connected. -/
theorem connected_cycleGraph_of_pos {k : ℕ} (hk : 1 ≤ k) : (cycleGraph k).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  exact connected_cycleGraph_add_one

private lemma cycleDist_zero_step {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x : Fin n) :
    min (x + 1).val (-(x + 1)).val ≤ min x.val (-x).val + 1 ∧
      min x.val (-x).val ≤ min (x + 1).val (-(x + 1)).val + 1 := by
  have hneg : ∀ y : Fin n, (-y).val = if y.val = 0 then 0 else n - y.val := fun y ↦ by
    rw [Fin.val_neg]; split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (by simp [h1])).elim
    · exact (h1 (Fin.ext h2)).elim
    · rfl
  have hadd : (x + 1).val = if x.val + 1 < n then x.val + 1 else 0 := by
    rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)]
    by_cases h : x.val + 1 < n
    · simp [h, Nat.mod_eq_of_lt h]
    · have hlast : x.val + 1 = n := by omega
      simp [hlast]
  rw [hneg x, hneg (x + 1), hadd]
  by_cases h : x.val + 1 < n
  · simp only [h, show x.val + 1 ≠ 0 by omega, ↓reduceIte]
    by_cases hx0 : x.val = 0 <;> simp only [hx0, ↓reduceIte] <;> omega
  · simp only [h, show x.val ≠ 0 by omega, ↓reduceIte]
    omega

private lemma min_sub_le_walk_length {n : ℕ} (hn : 3 ≤ n) {i j : Fin n}
    (w : (cycleGraph n).Walk i j) : min (j - i).val (i - j).val ≤ w.length := by
  have : NeZero n := ⟨by omega⟩
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    rw [Walk.length_cons]
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · have h := (cycleDist_zero_step hn (c - (a + 1))).1
      rw [show c - (a + 1) + 1 = c - a by abel, show -(c - a) = a - c by abel,
        show -(c - (a + 1)) = a + 1 - c by abel] at h
      exact h.trans (Nat.add_le_add_right ih 1)
    · have h := (cycleDist_zero_step hn (c - (b + 1))).2
      rw [show c - (b + 1) + 1 = c - b by abel, show -(c - b) = b - c by abel,
        show -(c - (b + 1)) = b + 1 - c by abel] at h
      exact h.trans (Nat.add_le_add_right ih 1)

private lemma exists_walk_cycleGraph_add_nat {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ∀ (m : ℕ) (i : Fin n), ∃ w : (cycleGraph n).Walk i (i + Fin.ofNat n m), w.length = m
  | 0, i => ⟨Walk.nil.copy rfl (by ext; simp), by simp⟩
  | m + 1, i => by
    obtain ⟨w', hw'⟩ := exists_walk_cycleGraph_add_nat hn m (i + 1)
    have hEq : i + 1 + Fin.ofNat n m = i + Fin.ofNat n (m + 1) := by
      rw [add_assoc]; congr 1; ext
      simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.add_mod_mod, Nat.add_comm 1 m]
    exact ⟨(Walk.cons (TauCeti.cycleGraph_adj_add_one hn i) w').copy rfl hEq, by simp [hw']⟩

/-- Exact shortest-path distance in `cycleGraph k` (`3 ≤ k`). -/
theorem dist_cycleGraph_eq_min {k : ℕ} (hk : 3 ≤ k) (i j : Fin k) :
    (cycleGraph k).dist i j = min (j - i).val (i - j).val := by
  have : NeZero k := ⟨by omega⟩
  have hstep : ∀ a b : Fin k, (cycleGraph k).edist a b ≤ (b - a).val := fun a b ↦ by
    obtain ⟨w, hw⟩ := exists_walk_cycleGraph_add_nat hk (b - a).val a
    have hEq : a + Fin.ofNat k (b - a).val = b := by
      rw [show Fin.ofNat k (b - a).val = b - a by ext; simp, add_sub_cancel]
    exact (edist_le (w.copy rfl hEq)).trans_eq (by simp [hw])
  have hed : (cycleGraph k).edist i j = ↑(min (j - i).val (i - j).val) :=
    le_antisymm (le_min (hstep i j) ((cycleGraph k).edist_comm ▸ hstep j i))
      (le_iInf fun w ↦ Nat.cast_le.mpr (min_sub_le_walk_length hk w))
  rw [SimpleGraph.dist, hed, ENat.toNat_natCast]

/-- Every pair of vertices in `cycleGraph k` (`3 ≤ k`) has distance at most `k / 2`. -/
theorem dist_cycleGraph_le_half {k : ℕ} (hk : 3 ≤ k) (i j : Fin k) :
    (cycleGraph k).dist i j ≤ k / 2 := by
  rw [dist_cycleGraph_eq_min hk]
  rcases eq_or_ne i j with rfl | hne
  · have : NeZero k := ⟨by omega⟩; simp
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Fin.coe_sub_iff_le.mpr hlt.le; have := Fin.coe_sub_iff_lt.mpr hlt; omega
    · have := Fin.coe_sub_iff_le.mpr hgt.le; have := Fin.coe_sub_iff_lt.mpr hgt; omega

/-- Every vertex `i` of `cycleGraph k` (`3 ≤ k`) has an antipodal vertex at distance `k / 2`. -/
theorem exists_dist_cycleGraph_eq_half {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    ∃ j : Fin k, (cycleGraph k).dist i j = k / 2 := by
  have : NeZero k := ⟨by omega⟩
  refine ⟨i + Fin.ofNat k (k / 2), ?_⟩
  rw [dist_cycleGraph_eq_min hk]
  have h1 : (i + Fin.ofNat k (k / 2) - i).val = k / 2 := by
    rw [add_sub_cancel_left, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [h1, show (i - (i + Fin.ofNat k (k / 2))).val = (-Fin.ofNat k (k / 2)).val by congr 1; abel,
    Fin.val_neg, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  split_ifs with h0
  · have hv := congrArg Fin.val h0
    simp only [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt (by omega : k / 2 < k)] at hv
    omega
  · omega

private def cycleShiftIso {n : ℕ} [NeZero n] (a : Fin n) : cycleGraph n ≃g cycleGraph n where
  toFun i := i - a
  invFun i := i + a
  left_inv i := sub_add_cancel i a
  right_inv i := add_sub_cancel_right i a
  map_rel_iff' {i j} := by simp [cycleGraph_adj', sub_sub_sub_cancel_right]

private lemma edist_proj_le_walk_length_attachPendants {W : Type*} {B : SimpleGraph W}
    {count : W → ℕ} {x y : W ⊕ Σ w : W, Fin (count w)}
    (w : (B.attachPendants count).Walk x y) :
    B.edist (Sum.elim id Sigma.fst x) (Sum.elim id Sigma.fst y) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons u v z hadj w' ih =>
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    rcases u with a | p <;> rcases v with b | q
    · calc B.edist a (Sum.elim id Sigma.fst z)
          ≤ B.edist a b + B.edist b (Sum.elim id Sigma.fst z) := B.edist_triangle
        _ = 1 + B.edist b (Sum.elim id Sigma.fst z) := by
          rw [edist_eq_one_iff_adj.mpr ((attachPendants_adj_inl_inl B count a b).mp hadj)]
        _ ≤ 1 + w'.length := add_le_add_right ih 1
        _ = w'.length + 1 := add_comm _ _
    · obtain rfl : a = q.1 := (attachPendants_adj_inl_inr B count a q).mp hadj
      exact ih.trans le_self_add
    · obtain rfl : b = p.1 := (attachPendants_adj_inr_inl B count p b).mp hadj
      exact ih.trans le_self_add
    · exact False.elim ((attachPendants_adj_inr_inr B count p q).mp hadj)

private lemma edist_attachPendants_inl_inl {W : Type*} (B : SimpleGraph W) (count : W → ℕ)
    (u v : W) :
    (B.attachPendants count).edist (Sum.inl u) (Sum.inl v) = B.edist u v := by
  let inlHom : B →g B.attachPendants count :=
    { toFun := Sum.inl, map_rel' := fun h ↦ (attachPendants_adj_inl_inl B count _ _).mpr h }
  exact le_antisymm (inlHom.edist_le u v)
    (le_iInf fun w ↦ by simpa using edist_proj_le_walk_length_attachPendants w)

private lemma edist_attachPendants_inr_eq {W : Type*} (B : SimpleGraph W) (count : W → ℕ)
    (p : Σ w : W, Fin (count w)) {y : W ⊕ Σ w : W, Fin (count w)} (hy : y ≠ Sum.inr p) :
    (B.attachPendants count).edist (Sum.inr p) y =
      1 + (B.attachPendants count).edist (Sum.inl p.1) y := by
  refine le_antisymm ?_ (le_iInf fun w ↦ ?_)
  · calc (B.attachPendants count).edist (Sum.inr p) y
        ≤ (B.attachPendants count).edist (Sum.inr p) (Sum.inl p.1) +
            (B.attachPendants count).edist (Sum.inl p.1) y :=
          (B.attachPendants count).edist_triangle
      _ = 1 + (B.attachPendants count).edist (Sum.inl p.1) y := by
          rw [edist_eq_one_iff_adj.mpr ((attachPendants_adj_inr_inl B count p p.1).mpr rfl)]
  · cases w with
    | nil => exact (hy rfl).elim
    | @cons _ v _ hadj w' =>
      rcases v with b | q
      · obtain rfl : b = p.1 := (attachPendants_adj_inr_inl B count p b).mp hadj
        simpa [Walk.length_cons, add_comm] using add_le_add_right (edist_le w') 1
      · exact False.elim ((attachPendants_adj_inr_inr B count p q).mp hadj)

/-- Base-to-base distance in `B.attachPendants count` equals distance in `B`. -/
@[simp]
theorem dist_attachPendants_inl_inl {W : Type*} (B : SimpleGraph W) (count : W → ℕ)
    (u v : W) :
    (B.attachPendants count).dist (Sum.inl u) (Sum.inl v) = B.dist u v :=
  congrArg ENat.toNat (edist_attachPendants_inl_inl B count u v)

/-- Distance from an attached pendant `Sum.inr p` to any other vertex `y` in
`B.attachPendants count` equals `1` plus the distance from `Sum.inl p.1` to `y`. -/
theorem dist_attachPendants_inr_eq_add_one {W : Type*} {B : SimpleGraph W} (hConn : B.Connected)
    (count : W → ℕ) (p : Σ w : W, Fin (count w)) {y : W ⊕ Σ w : W, Fin (count w)}
    (hy : y ≠ Sum.inr p) :
    (B.attachPendants count).dist (Sum.inr p) y =
      1 + (B.attachPendants count).dist (Sum.inl p.1) y := by
  have hConn' := (B.connected_attachPendants_iff count).mpr hConn
  have hne := edist_ne_top_iff_reachable.mpr (hConn'.preconnected (Sum.inl p.1) y)
  change ((B.attachPendants count).edist (Sum.inr p) y).toNat =
    1 + ((B.attachPendants count).edist (Sum.inl p.1) y).toNat
  rw [edist_attachPendants_inr_eq B count p hy, ENat.toNat_add ENat.one_ne_top hne,
    ENat.toNat_one]

/-- Distance from an attached pendant `Sum.inr p` to a base vertex `Sum.inl v` in
`B.attachPendants count`. -/
theorem dist_attachPendants_inr_inl {W : Type*} {B : SimpleGraph W} (hConn : B.Connected)
    (count : W → ℕ) (p : Σ w : W, Fin (count w)) (v : W) :
    (B.attachPendants count).dist (Sum.inr p) (Sum.inl v) = 1 + B.dist p.1 v := by
  rw [dist_attachPendants_inr_eq_add_one hConn count p Sum.inl_ne_inr,
    dist_attachPendants_inl_inl]

/-- Distance from a base vertex `Sum.inl u` to an attached pendant `Sum.inr p` in
`B.attachPendants count`. -/
theorem dist_attachPendants_inl_inr {W : Type*} {B : SimpleGraph W} (hConn : B.Connected)
    (count : W → ℕ) (u : W) (p : Σ w : W, Fin (count w)) :
    (B.attachPendants count).dist (Sum.inl u) (Sum.inr p) = B.dist u p.1 + 1 := by
  rw [SimpleGraph.dist_comm, dist_attachPendants_inr_inl hConn count p u,
    SimpleGraph.dist_comm, add_comm]

/-- Distance between distinct attached pendants `Sum.inr p` and `Sum.inr q` in
`B.attachPendants count`. -/
theorem dist_attachPendants_inr_inr_of_ne {W : Type*} {B : SimpleGraph W} (hConn : B.Connected)
    (count : W → ℕ) {p q : Σ w : W, Fin (count w)} (hpq : p ≠ q) :
    (B.attachPendants count).dist (Sum.inr p) (Sum.inr q) = 2 + B.dist p.1 q.1 := by
  rw [dist_attachPendants_inr_eq_add_one hConn count p (Sum.inr_injective.ne hpq.symm),
    dist_attachPendants_inl_inr hConn count p.1 q]
  omega

private lemma diam_le_of_forall_dist_le {V : Type*} {G : SimpleGraph V}
    (hConn : G.Connected) {d : ℕ} (h : ∀ u v : V, G.dist u v ≤ d) : G.diam ≤ d := by
  have : Nonempty V := hConn.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  exact huv ▸ h u v

/-- Every cycle graph `cycleGraph k` with `3 ≤ k` has diameter `k / 2`. -/
theorem diam_cycleGraph {k : ℕ} (hk : 3 ≤ k) : (cycleGraph k).diam = k / 2 := by
  have hConn : (cycleGraph k).Connected := connected_cycleGraph_of_pos (by omega)
  refine le_antisymm (diam_le_of_forall_dist_le hConn (dist_cycleGraph_le_half hk)) ?_
  obtain ⟨a, hda⟩ := exists_dist_cycleGraph_eq_half hk ⟨0, by omega⟩
  exact hda ▸ (cycleGraph k).dist_le_diam (connected_ediam_ne_top hConn)

/-- If every vertex of `cycleGraph k` (`3 ≤ k`) has at least one attached pendant, then
`((cycleGraph k).attachPendants count).diam = k / 2 + 2`. -/
theorem diam_attachPendants_cycleGraph_of_forall_pos {k : ℕ} (hk : 3 ≤ k)
    {count : Fin k → ℕ} (hpos : ∀ i : Fin k, 1 ≤ count i) :
    ((cycleGraph k).attachPendants count).diam = k / 2 + 2 := by
  have hConnB : (cycleGraph k).Connected := connected_cycleGraph_of_pos (by omega)
  have hConn := ((cycleGraph k).connected_attachPendants_iff count).mpr hConnB
  refine le_antisymm (diam_le_of_forall_dist_le hConn fun x y ↦ ?_) ?_
  · rcases x with u | p <;> rcases y with v | q
    · rw [dist_attachPendants_inl_inl]; exact (dist_cycleGraph_le_half hk u v).trans (by omega)
    · rw [dist_attachPendants_inl_inr hConnB]; have := dist_cycleGraph_le_half hk u q.1; omega
    · rw [dist_attachPendants_inr_inl hConnB]; have := dist_cycleGraph_le_half hk p.1 v; omega
    · by_cases hpq : p = q
      · subst hpq; simp [SimpleGraph.dist_self]
      · rw [dist_attachPendants_inr_inr_of_ne hConnB count hpq]
        have := dist_cycleGraph_le_half hk p.1 q.1; omega
  · have : NeZero k := ⟨by omega⟩
    obtain ⟨a, hda⟩ := exists_dist_cycleGraph_eq_half hk 0
    have h0a : (0 : Fin k) ≠ a := fun heq ↦ by
      rw [← heq, SimpleGraph.dist_self] at hda; omega
    let p : Σ w : Fin k, Fin (count w) := ⟨0, ⟨0, hpos 0⟩⟩
    let q : Σ w : Fin k, Fin (count w) := ⟨a, ⟨0, hpos a⟩⟩
    have hpq : p ≠ q := fun h ↦ h0a (congrArg Sigma.fst h)
    have hdist : ((cycleGraph k).attachPendants count).dist (Sum.inr p) (Sum.inr q) =
        k / 2 + 2 := by
      rw [dist_attachPendants_inr_inr_of_ne hConnB count hpq, hda, add_comm]
    exact hdist ▸ ((cycleGraph k).attachPendants count).dist_le_diam
      (connected_ediam_ne_top hConn)

end CycleAndAttachPendantsMetric

/-! ### 2. Pendant-Free Unicyclic Classification and Iterated Pruning Dichotomy -/

section UnicyclicPruningStructure

private lemma exists_adj_of_degree_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : V} (h : 0 < G.degree u) : ∃ v : V, G.Adj u v := by
  classical
  rw [← card_neighborFinset_eq_degree, Finset.card_pos] at h
  obtain ⟨v, hv⟩ := h
  exact ⟨v, (mem_neighborFinset G u v).mp hv⟩

private lemma cycleGraph_isUnicyclic_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    (cycleGraph k).IsUnicyclic := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
  rw [isUnicyclic_iff]
  refine ⟨connected_cycleGraph_add_one, ?_⟩
  have hsum : ∑ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 * (m + 3) := by
    simp [cycleGraph_degree_three_le, mul_comm]
  have h2 := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  rw [Fintype.card_fin]
  omega

private lemma cycleGraph_not_isPendant {k : ℕ} (hk : 3 ≤ k) (v : Fin k) :
    ¬ (cycleGraph k).IsPendant v := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
  rw [isPendant_iff, cycleGraph_degree_three_le]
  omega

/-- A finite simple graph `G` is unicyclic and has no pendant vertices if and only if `G` is
isomorphic to `cycleGraph k` for some `k ≥ 3`. -/
theorem isUnicyclic_and_forall_not_isPendant_iff_iso_cycleGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.IsUnicyclic ∧ (∀ v : V, ¬ G.IsPendant v) ↔
      ∃ k : ℕ, 3 ≤ k ∧ Nonempty (G ≃g cycleGraph k) := by
  classical
  refine ⟨fun ⟨hUni, hnp⟩ ↦ ?_, fun ⟨k, hk, ⟨e⟩⟩ ↦ ?_⟩
  · have hConn : G.Connected := hUni.1
    have hCyc : ¬ G.IsAcyclic := hUni.not_isAcyclic
    have hmin : ∀ v : V, 2 ≤ G.degree v := fun v ↦
      G.two_le_degree_of_mem_nonPendantSet hConn hCyc (mem_nonPendantSet_iff.mpr (hnp v))
    have hsum_deg : ∑ v : V, G.degree v = ∑ _v : V, 2 := by
      have hcard := (isUnicyclic_iff.mp hUni).2
      have h2 := G.sum_degrees_eq_twice_card_edges
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]; omega
    have hdeg2 : ∀ v : V, G.degree v = 2 := fun v ↦
      ((Finset.sum_eq_sum_iff_of_le fun u _ ↦ hmin u).mp hsum_deg.symm v (Finset.mem_univ v)).symm
    obtain ⟨v₀, c, hc⟩ : ∃ (v₀ : V) (c : G.Walk v₀ v₀), c.IsCycle := by
      by_contra hno; push Not at hno; exact hCyc fun v c hc ↦ hno v c hc
    set k := c.length with hk_def
    have hk3 : 3 ≤ k := hc.three_le_length
    let toV : Fin k → V := fun i ↦ c.getVert i.1
    have htoV_inj : Function.Injective toV := by
      have hnd : c.support.tail.Nodup := hc.support_nodup
      have hlen : c.support.tail.length = k := by
        have := c.length_support; simp [List.length_tail, hk_def] at this ⊢
      let idx : Fin k → ℕ := fun i ↦ if i.1 = 0 then k - 1 else i.1 - 1
      have hidx_lt : ∀ i : Fin k, idx i < c.support.tail.length := fun i ↦ by
        dsimp [idx]; split_ifs <;> omega
      have hidx_eq : ∀ i : Fin k, c.support.tail[idx i]'(hidx_lt i) = toV i := by
        intro i
        have hget : ∀ (r : ℕ) (_ : r < k), c.getVert (r + 1) = c.support.tail[r]'(by omega) := by
          intro r hr
          rw [c.getVert_eq_support_getElem (by rw [← hk_def]; omega), List.getElem_tail]
        dsimp [idx, toV]
        split_ifs with hi0
        · rw [← hget (k - 1) (by omega), show k - 1 + 1 = k by omega, c.getVert_length,
            hi0, c.getVert_zero]
        · rw [← hget (i.1 - 1) (by omega), show i.1 - 1 + 1 = i.1 by omega]
      intro i j hij
      have h1 : c.support.tail[idx i]'(hidx_lt i) = c.support.tail[idx j]'(hidx_lt j) := by
        rw [hidx_eq, hidx_eq, hij]
      have heq_idx := (List.Nodup.getElem_inj_iff hnd).mp h1
      dsimp [idx] at heq_idx
      split_ifs at heq_idx <;> (ext; omega)
    have hadj_fwd : ∀ i j : Fin k, (cycleGraph k).Adj i j → G.Adj (toV i) (toV j) := by
      have : NeZero k := ⟨by omega⟩
      have hstep : ∀ i : Fin k, G.Adj (toV i) (toV (i + 1)) := by
        intro i
        have hadj_succ : G.Adj (c.getVert i.1) (c.getVert (i.1 + 1)) := c.adj_getVert_succ i.2
        have h1 : (1 : Fin k).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        dsimp [toV]
        rw [Fin.val_add, h1]
        by_cases hi1 : i.1 + 1 < k
        · rwa [Nat.mod_eq_of_lt hi1]
        · have heq : i.1 + 1 = k := by omega
          rw [heq, Nat.mod_self, c.getVert_zero]
          rwa [heq, c.getVert_length] at hadj_succ
      intro i j hij
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | rfl
      · exact hstep i
      · exact (hstep j).symm
    have hcyc_deg : ∀ i : Fin k, (cycleGraph k).degree i = 2 := by
      have hdeg_aux : ∀ {n : ℕ}, 3 ≤ n → ∀ x : Fin n, (cycleGraph n).degree x = 2 := by
        intro n hn x
        obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
        exact cycleGraph_degree_three_le
      exact hdeg_aux hk3
    have hnb_sub : ∀ i : Fin k, ∀ w : V, G.Adj (toV i) w → w ∈ Set.range toV := by
      intro i w hwi
      let emb : Fin k ↪ V := ⟨toV, htoV_inj⟩
      have hsub : ((cycleGraph k).neighborFinset i).map emb ⊆ G.neighborFinset (toV i) := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
        exact (mem_neighborFinset _ _ _).mpr (hadj_fwd i j ((mem_neighborFinset _ _ _).mp hj))
      have hcard_eq : (((cycleGraph k).neighborFinset i).map emb).card =
          (G.neighborFinset (toV i)).card := by
        rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
          hdeg2 (toV i), hcyc_deg i]
      have heq_nb := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (heq_nb ▸ (mem_neighborFinset _ _ _).mpr hwi)
      exact ⟨j, rfl⟩
    have hwalk_range : ∀ {x y : V}, G.Walk x y → x ∈ Set.range toV → y ∈ Set.range toV := by
      intro x y p; induction p with
      | nil => exact id
      | @cons _ b _ hab _ ih => rintro ⟨i, rfl⟩; exact ih (hnb_sub i b hab)
    have htoV_surj : Function.Surjective toV := fun u ↦ by
      obtain ⟨p⟩ := hConn.preconnected (toV ⟨0, by omega⟩) u
      exact hwalk_range p ⟨⟨0, by omega⟩, rfl⟩
    let eqv : Fin k ≃ V := Equiv.ofBijective toV ⟨htoV_inj, htoV_surj⟩
    let G' : SimpleGraph (Fin k) := G.comap eqv
    have hcard_G' : G'.edgeFinset.card = k := by
      let isoG' : G' ≃g G := { toEquiv := eqv, map_rel_iff' := Iff.rfl }
      rw [isoG'.card_edgeFinset_eq, (isUnicyclic_iff.mp hUni).2, ← Fintype.card_congr eqv,
        Fintype.card_fin]
    have hcard_cyc : (cycleGraph k).edgeFinset.card = k := by
      simpa using (isUnicyclic_iff.mp (cycleGraph_isUnicyclic_of_three_le hk3)).2
    have heq_graph : cycleGraph k = G' :=
      edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le (edgeFinset_mono hadj_fwd)
        (by rw [hcard_G', hcard_cyc]))
    let hIso : cycleGraph k ≃g G :=
      { toEquiv := eqv
        map_rel_iff' := by
          intro i j
          change G'.Adj i j ↔ (cycleGraph k).Adj i j
          rw [heq_graph] }
    exact ⟨k, hk3, ⟨hIso.symm⟩⟩
  · refine ⟨e.isUnicyclic_iff.mpr (cycleGraph_isUnicyclic_of_three_le hk), fun v hp ↦ ?_⟩
    exact cycleGraph_not_isPendant hk (e v) ((e.isPendant_iff v).mpr hp)

private lemma isGeneralizedSun_of_isUnicyclic_of_deletePendants_pendantFree {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hUni : G.IsUnicyclic)
    (hp : ∃ v : V, G.IsPendant v)
    (hnpDel : ∀ u : G.nonPendantSet, ¬ (G.deletePendants).IsPendant u) :
    IsGeneralizedSun G := by
  obtain ⟨k, hk3, ⟨eDel⟩⟩ := isUnicyclic_and_forall_not_isPendant_iff_iso_cycleGraph.mp
    ⟨hUni.deletePendants, hnpDel⟩
  obtain ⟨eAtt⟩ := G.exists_iso_attachPendants_deletePendants hUni.1 hUni.not_isAcyclic
  let count : Fin k → ℕ := fun i ↦
    G.degree (eDel.symm i).1 - (G.deletePendants).degree (eDel.symm i)
  let eTot : G ≃g (cycleGraph k).attachPendants count :=
    eAtt.trans (attachPendantsCongr eDel.symm (fun _ ↦ rfl)).symm
  obtain ⟨v₀, hv₀⟩ := hp
  have hpos : ∃ i : Fin k, 0 < count i := by
    rcases h : eTot v₀ with i | ⟨i, j⟩
    · exfalso
      have hp' : ((cycleGraph k).attachPendants count).IsPendant (Sum.inl i) :=
        h ▸ (eTot.isPendant_iff v₀).mpr hv₀
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
      rw [isPendant_iff, (cycleGraph (m + 3)).degree_attachPendants_inl count i,
        cycleGraph_degree_three_le] at hp'
      omega
    · exact ⟨i, j.pos⟩
  exact isGeneralizedSun_iff_exists_iso_attachPendants.mpr ⟨k, count, hk3, hpos, ⟨eTot⟩⟩

/-- Distance from a pendant vertex `x` adjacent to `u` to any vertex `y ≠ x` in a connected finite
graph `G` equals `1 + G.dist u y`. -/
theorem dist_eq_one_add_of_isPendant {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) {x u y : V} (hx : G.IsPendant x)
    (hxu : G.Adj x u) (hy : y ≠ x) : G.dist x y = 1 + G.dist u y := by
  have hed : G.edist x y = 1 + G.edist u y := by
    refine le_antisymm ?_ (le_iInf fun w ↦ ?_)
    · calc G.edist x y ≤ G.edist x u + G.edist u y := G.edist_triangle
        _ = 1 + G.edist u y := by rw [edist_eq_one_iff_adj.mpr hxu]
    · cases w with
      | nil => exact (hy rfl).elim
      | @cons _ z _ hadj w' =>
        obtain rfl : z = u := hx.existsUnique_adj.unique hadj hxu
        simpa [Walk.length_cons, add_comm] using add_le_add_right (edist_le w') 1
  have hne : G.edist u y ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hConn.preconnected u y)
  change (G.edist x y).toNat = 1 + (G.edist u y).toNat
  rw [hed, ENat.toNat_add ENat.one_ne_top hne, ENat.toNat_one]

private noncomputable def projNonPendant {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) (hCyc : ¬ G.IsAcyclic) (x : V) :
    G.nonPendantSet :=
  if hp : G.IsPendant x then
    ⟨hp.existsUnique_adj.choose,
      G.not_adj_of_isPendant_of_not_isAcyclic hConn hCyc hp hp.existsUnique_adj.choose_spec.1⟩
  else ⟨x, mem_nonPendantSet_iff.mpr hp⟩

private lemma projNonPendant_of_nonPendant {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) (hCyc : ¬ G.IsAcyclic)
    (w : G.nonPendantSet) : projNonPendant hConn hCyc w.1 = w := by
  unfold projNonPendant
  split_ifs with hp
  · exact False.elim (mem_nonPendantSet_iff.mp w.2 hp)
  · rfl

private lemma projNonPendant_of_isPendant {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) (hCyc : ¬ G.IsAcyclic)
    {x : V} (hx : G.IsPendant x) (w : G.nonPendantSet) (hxw : G.Adj x w.1) :
    projNonPendant hConn hCyc x = w := by
  unfold projNonPendant
  split_ifs
  exact Subtype.ext (hx.existsUnique_adj.unique hx.existsUnique_adj.choose_spec.1 hxw)

/-- Deleting pendant vertices from a connected non-acyclic finite graph preserves shortest-path
distances between all non-pendant vertices. -/
theorem dist_deletePendants_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) (hCyc : ¬ G.IsAcyclic)
    (u v : G.nonPendantSet) : (G.deletePendants).dist u v = G.dist u.1 v.1 := by
  have hwalk : ∀ {a b : V} (p : G.Walk a b),
      (G.deletePendants).edist (projNonPendant hConn hCyc a)
        (projNonPendant hConn hCyc b) ≤ p.length := by
    intro a b p; induction p with
    | nil => simp
    | @cons x y z hxy p' ih =>
      rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
      by_cases hx : G.IsPendant x <;> by_cases hy : G.IsPendant y
      · exact False.elim
          (mem_nonPendantSet_iff.mp (G.not_adj_of_isPendant_of_not_isAcyclic hConn hCyc hx hxy) hy)
      · have hpx : projNonPendant hConn hCyc x = ⟨y, mem_nonPendantSet_iff.mpr hy⟩ :=
          projNonPendant_of_isPendant hConn hCyc hx ⟨y, mem_nonPendantSet_iff.mpr hy⟩ hxy
        have hpy : projNonPendant hConn hCyc y = ⟨y, mem_nonPendantSet_iff.mpr hy⟩ :=
          projNonPendant_of_nonPendant hConn hCyc ⟨y, mem_nonPendantSet_iff.mpr hy⟩
        rw [hpx, ← hpy]
        exact ih.trans le_self_add
      · have hpy : projNonPendant hConn hCyc y = ⟨x, mem_nonPendantSet_iff.mpr hx⟩ :=
          projNonPendant_of_isPendant hConn hCyc hy ⟨x, mem_nonPendantSet_iff.mpr hx⟩ hxy.symm
        have hpx : projNonPendant hConn hCyc x = ⟨x, mem_nonPendantSet_iff.mpr hx⟩ :=
          projNonPendant_of_nonPendant hConn hCyc ⟨x, mem_nonPendantSet_iff.mpr hx⟩
        rw [hpy] at ih
        rw [hpx]
        exact ih.trans le_self_add
      · have hpx : projNonPendant hConn hCyc x = ⟨x, mem_nonPendantSet_iff.mpr hx⟩ :=
          projNonPendant_of_nonPendant hConn hCyc ⟨x, mem_nonPendantSet_iff.mpr hx⟩
        have hpy : projNonPendant hConn hCyc y = ⟨y, mem_nonPendantSet_iff.mpr hy⟩ :=
          projNonPendant_of_nonPendant hConn hCyc ⟨y, mem_nonPendantSet_iff.mpr hy⟩
        calc (G.deletePendants).edist (projNonPendant hConn hCyc x)
              (projNonPendant hConn hCyc z)
            ≤ (G.deletePendants).edist (projNonPendant hConn hCyc x)
                (projNonPendant hConn hCyc y) +
              (G.deletePendants).edist (projNonPendant hConn hCyc y)
                (projNonPendant hConn hCyc z) := (G.deletePendants).edist_triangle
          _ = 1 + (G.deletePendants).edist (projNonPendant hConn hCyc y)
                (projNonPendant hConn hCyc z) := by
              rw [hpx, hpy, edist_eq_one_iff_adj.mpr (deletePendants_adj.mpr hxy)]
          _ ≤ 1 + p'.length := add_le_add_right ih 1
          _ = p'.length + 1 := add_comm _ _
  let valHom : G.deletePendants →g G :=
    { toFun := Subtype.val, map_rel' := fun h ↦ deletePendants_adj.mp h }
  have hed : (G.deletePendants).edist u v = G.edist u.1 v.1 :=
    le_antisymm
      (le_iInf fun p ↦ by
        simpa [projNonPendant_of_nonPendant hConn hCyc u,
          projNonPendant_of_nonPendant hConn hCyc v] using hwalk p)
      (valHom.edist_le u v)
  exact congrArg ENat.toNat hed

/-- Every pendant vertex of `G.deletePendants` (in a connected non-acyclic finite graph `G`) is
adjacent in `G` to at least one pendant vertex of `G`. -/
theorem exists_pendant_adj_of_isPendant_deletePendants {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected) (hCyc : ¬ G.IsAcyclic)
    {x : G.nonPendantSet} (hx : (G.deletePendants).IsPendant x) :
    ∃ w : V, G.IsPendant w ∧ G.Adj x.1 w := by
  by_contra hno; push Not at hno
  have hdeg_eq : G.degree x.1 = (G.deletePendants).degree x :=
    (G.degree_eq_degree_deletePendants_iff x).mpr fun w hxw hp ↦ hno w hp hxw
  have := G.two_le_degree_of_mem_nonPendantSet hConn hCyc x.2
  have := isPendant_iff.mp hx
  omega

private lemma unicyclic_pendant_pair_or_deg_two_dist_two :
    ∀ (n : ℕ) {X : Type*} [Fintype X] {U : SimpleGraph X} [DecidableRel U.Adj],
      Fintype.card X = n → U.IsUnicyclic → (∃ y : X, U.IsPendant y) →
        (∃ y₁ y₂ : X, U.IsPendant y₁ ∧ U.IsPendant y₂ ∧ y₁ ≠ y₂) ∨
        (∃ y c : X, U.IsPendant y ∧ U.degree c = 2 ∧ 2 ≤ U.dist y c) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X _ U _ hcard hUni ⟨y, hy⟩
    by_cases hpair : ∃ y₁ y₂ : X, U.IsPendant y₁ ∧ U.IsPendant y₂ ∧ y₁ ≠ y₂
    · exact Or.inl hpair
    · right
      have huniq : ∀ p : X, U.IsPendant p → p = y := fun p hp ↦ by
        by_contra hne; exact hpair ⟨p, y, hp, hy, hne⟩
      have hConn : U.Connected := hUni.1
      have hCyc : ¬ U.IsAcyclic := hUni.not_isAcyclic
      obtain ⟨u₀, hyu₀, _⟩ := hy.existsUnique_adj
      let u : U.nonPendantSet :=
        ⟨u₀, U.not_adj_of_isPendant_of_not_isAcyclic hConn hCyc hy hyu₀⟩
      have hyu : U.Adj y u.1 := hyu₀
      have hdeg_other : ∀ v : U.nonPendantSet, v ≠ u →
          U.degree v.1 = (U.deletePendants).degree v := fun v hvu ↦
        (U.degree_eq_degree_deletePendants_iff v).mpr fun p hvp hp ↦ hvu <| by
          obtain rfl := huniq p hp
          exact Subtype.ext (hy.existsUnique_adj.unique hvp.symm hyu)
      have hlt_card : Fintype.card U.nonPendantSet < n := by
        subst hcard
        exact Fintype.card_subtype_lt fun hmem ↦ (mem_nonPendantSet_iff.mp hmem) hy
      have hUni' : (U.deletePendants).IsUnicyclic := hUni.deletePendants
      by_cases hp' : ∃ z : U.nonPendantSet, (U.deletePendants).IsPendant z
      · have hall_u : ∀ z : U.nonPendantSet, (U.deletePendants).IsPendant z → z = u := by
          intro z hz; by_contra hzu
          have := isPendant_iff.mp hz
          have := U.two_le_degree_of_mem_nonPendantSet hConn hCyc z.2
          have := hdeg_other z hzu; omega
        rcases ih (Fintype.card U.nonPendantSet) hlt_card rfl hUni' hp' with
          ⟨z₁, z₂, hz₁, hz₂, hne⟩ | ⟨z, c, hz, hdegc, hdist⟩
        · exact False.elim (hne ((hall_u z₁ hz₁).trans (hall_u z₂ hz₂).symm))
        · obtain rfl : z = u := hall_u z hz
          have hcu : c ≠ u := fun h ↦ by subst h; rw [SimpleGraph.dist_self] at hdist; omega
          have hcy : c.1 ≠ y := fun hcy ↦ (mem_nonPendantSet_iff.mp c.2) (hcy ▸ hy)
          refine ⟨y, c.1, hy, (hdeg_other c hcu).trans hdegc, ?_⟩
          rw [dist_eq_one_add_of_isPendant hConn hy hyu hcy,
            ← dist_deletePendants_eq hConn hCyc u c]; omega
      · push Not at hp'
        obtain ⟨k, hk3, ⟨eCyc⟩⟩ := isUnicyclic_and_forall_not_isPendant_iff_iso_cycleGraph.mp
          ⟨hUni', hp'⟩
        have hdegU' : ∀ v : U.nonPendantSet, (U.deletePendants).degree v = 2 := by
          obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
          intro v; rw [← eCyc.degree_eq v, cycleGraph_degree_three_le]
        obtain ⟨c, huc⟩ := exists_adj_of_degree_pos
          (by rw [hdegU' u]; omega : 0 < (U.deletePendants).degree u)
        have hcy : c.1 ≠ y := fun hcy ↦ (mem_nonPendantSet_iff.mp c.2) (hcy ▸ hy)
        refine ⟨y, c.1, hy, (hdeg_other c huc.ne').trans (hdegU' c), ?_⟩
        rw [dist_eq_one_add_of_isPendant hConn hy hyu hcy,
          ← dist_deletePendants_eq hConn hCyc u c, dist_eq_one_iff_adj.mpr huc]

private def stemHubCoreIsoAttachPendants_local {n : ℕ} (B : SimpleGraph (Fin n)) (hub : Fin n)
    (k : ℕ) :
    stemHubCore B hub k ≃g B.attachPendants (fun u ↦ if u = hub then k else 0) where
  toFun
    | Sum.inl u => Sum.inl u
    | Sum.inr i => Sum.inr ⟨hub, ⟨i.1, by simp [i.2]⟩⟩
  invFun
    | Sum.inl u => Sum.inl u
    | Sum.inr ⟨u, j⟩ => Sum.inr (by
        by_cases h : u = hub
        · subst h; exact ⟨j.1, by simpa using j.2⟩
        · exfalso; simp [h] at j; exact j.elim0)
  left_inv := by rintro (u | i) <;> simp
  right_inv := by
    rintro (u | ⟨u, j⟩)
    · rfl
    · by_cases h : u = hub
      · subst h; simp
      · exfalso; simp [h] at j; exact j.elim0
  map_rel_iff' := by
    rintro (u | i) (v | j) <;>
      simp [attachPendants_adj_inl_inl, attachPendants_adj_inl_inr,
        attachPendants_adj_inr_inl, attachPendants_adj_inr_inr]

private def singleHubCycleThreeIso {c₂ : Fin 3 → ℕ} (hc1 : c₂ 1 = 0) (hc2 : c₂ 2 = 0) :
    (cycleGraph 3).attachPendants c₂ ≃g stemHubCore (cycleGraph 3) 0 (c₂ 0) :=
  (attachPendantsCongr (Iso.refl (G := cycleGraph 3)) fun w ↦ by
    fin_cases w <;> simp [hc1, hc2]).trans
    (stemHubCoreIsoAttachPendants_local (cycleGraph 3) 0 (c₂ 0)).symm

/-- Structural dichotomy for `(ZMod 2)`-vertex magic unicyclic graphs of diameter at most `4`:
every such graph is either a pure cycle `cycleGraph k` (`3 ≤ k`), a generalized sun graph, or has
diameter `4` and is isomorphic to `unicyclicH2 k_stems q p₁ p₂ p₃` with `1 ≤ k_stems` and
`∀ i, 1 ≤ q i`. -/
theorem unicyclic_zmod_two_diam_le_four_dichotomy {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hUni : G.IsUnicyclic) (hdiam : G.diam ≤ 4) (hZ2 : G.IsVertexMagic (ZMod 2)) :
    (∃ k : ℕ, 3 ≤ k ∧ Nonempty (G ≃g cycleGraph k)) ∨
    IsGeneralizedSun G ∨
    (G.diam = 4 ∧ ∃ (k_stems : ℕ) (q : Fin k_stems → ℕ) (p₁ p₂ p₃ : ℕ),
      1 ≤ k_stems ∧ (∀ i : Fin k_stems, 1 ≤ q i) ∧
        Nonempty (G ≃g unicyclicH2 k_stems q p₁ p₂ p₃)) := by
  classical
  by_cases hp : ∃ v : V, G.IsPendant v
  · by_cases hp1 : ∃ x : G.nonPendantSet, (G.deletePendants).IsPendant x
    · right; right
      have hConn : G.Connected := hUni.1
      have hCyc : ¬ G.IsAcyclic := hUni.not_isAcyclic
      let B₁ := G.deletePendants
      have hUni1 : B₁.IsUnicyclic := hUni.deletePendants
      have hConn1 : B₁.Connected := hUni1.1
      have hCyc1 : ¬ B₁.IsAcyclic := hUni1.not_isAcyclic
      let B₂ := B₁.deletePendants
      have hUni2 : B₂.IsUnicyclic := hUni1.deletePendants
      have hConn2 : B₂.Connected := hUni2.1
      obtain ⟨v_pend, hv_pend⟩ := hp
      have hodd : ∀ z : V, G.degree z % 2 = 1 := fun z ↦ by
        have hpar := isVertexMagic_zmod_two_iff.mp hZ2 z v_pend
        rwa [isPendant_iff.mp hv_pend] at hpar
      have hlift1 : ∀ {x : G.nonPendantSet} (hx : B₁.IsPendant x) {r : B₁.nonPendantSet}
          (hxr : B₁.Adj x r.1), ∃ w : V, G.IsPendant w ∧ G.Adj x.1 w ∧
            ∀ s : B₁.nonPendantSet, G.dist w s.1.1 = 2 + B₂.dist r s := by
        intro x hx r hxr
        obtain ⟨w, hw, hxw⟩ := exists_pendant_adj_of_isPendant_deletePendants hConn hCyc hx
        refine ⟨w, hw, hxw, fun s ↦ ?_⟩
        have hsw : s.1.1 ≠ w := fun h ↦ (mem_nonPendantSet_iff.mp s.1.2) (h ▸ hw)
        have hsx : s.1 ≠ x := fun h ↦ (mem_nonPendantSet_iff.mp s.2) (h ▸ hx)
        rw [dist_eq_one_add_of_isPendant hConn hw hxw.symm hsw,
          ← dist_deletePendants_eq hConn hCyc x s.1,
          dist_eq_one_add_of_isPendant hConn1 hx hxr hsx,
          ← dist_deletePendants_eq hConn1 hCyc1 r s]
        change 1 + (1 + B₂.dist r s) = 2 + B₂.dist r s; omega
      have hlift2_dist : ∀ {x₁ x₂ : G.nonPendantSet} (hx₁ : B₁.IsPendant x₁)
          (hx₂ : B₁.IsPendant x₂) {r₁ r₂ : B₁.nonPendantSet} (hr₁ : B₁.Adj x₁ r₁.1)
          (hr₂ : B₁.Adj x₂ r₂.1) (hne : r₁ ≠ r₂) {w₁ w₂ : V} (hw₁ : G.IsPendant w₁)
          (hw₂ : G.IsPendant w₂) (hxw₁ : G.Adj x₁.1 w₁) (hxw₂ : G.Adj x₂.1 w₂),
          G.dist w₁ w₂ = 4 + B₂.dist r₁ r₂ := by
        intro x₁ x₂ hx₁ hx₂ r₁ r₂ hr₁ hr₂ hne w₁ w₂ hw₁ hw₂ hxw₁ hxw₂
        have hx12 : x₁ ≠ x₂ := fun h ↦ hne (Subtype.ext
          (hx₁.existsUnique_adj.unique hr₁ (h ▸ hr₂)))
        have hw12 : w₂ ≠ w₁ := fun h ↦ hx12 (Subtype.ext
          (hw₁.existsUnique_adj.unique hxw₁.symm (h ▸ hxw₂.symm)))
        have hx1w2 : x₁.1 ≠ w₂ := fun h ↦ (mem_nonPendantSet_iff.mp x₁.2) (h ▸ hw₂)
        have hr1x2 : r₁.1 ≠ x₂ := fun h ↦ (mem_nonPendantSet_iff.mp r₁.2) (h ▸ hx₂)
        rw [dist_eq_one_add_of_isPendant hConn hw₁ hxw₁.symm hw12,
          G.dist_comm (u := x₁.1) (v := w₂),
          dist_eq_one_add_of_isPendant hConn hw₂ hxw₂.symm hx1w2,
          G.dist_comm (u := x₂.1) (v := x₁.1), ← dist_deletePendants_eq hConn hCyc x₁ x₂,
          dist_eq_one_add_of_isPendant hConn1 hx₁ hr₁ hx12.symm,
          B₁.dist_comm (u := r₁.1) (v := x₂),
          dist_eq_one_add_of_isPendant hConn1 hx₂ hr₂ hr1x2,
          B₁.dist_comm (u := r₂.1) (v := r₁.1), ← dist_deletePendants_eq hConn1 hCyc1 r₁ r₂]
        change 1 + (1 + (1 + (1 + B₂.dist r₁ r₂))) = 4 + B₂.dist r₁ r₂; omega
      have hedG := connected_ediam_ne_top hConn
      have hnp2 : ∀ y : B₁.nonPendantSet, ¬ B₂.IsPendant y := by
        by_contra hex2; push Not at hex2
        rcases unicyclic_pendant_pair_or_deg_two_dist_two _ rfl hUni2 hex2 with
          ⟨y₁, y₂, hy₁, hy₂, hy12⟩ | ⟨y, c, hy, hdegc, hdist_yc⟩
        · obtain ⟨x₁, hx₁, hyx₁⟩ := exists_pendant_adj_of_isPendant_deletePendants hConn1 hCyc1 hy₁
          obtain ⟨x₂, hx₂, hyx₂⟩ := exists_pendant_adj_of_isPendant_deletePendants hConn1 hCyc1 hy₂
          obtain ⟨w₁, hw₁, hxw₁⟩ := exists_pendant_adj_of_isPendant_deletePendants hConn hCyc hx₁
          obtain ⟨w₂, hw₂, hxw₂⟩ := exists_pendant_adj_of_isPendant_deletePendants hConn hCyc hx₂
          have hd := hlift2_dist hx₁ hx₂ hyx₁.symm hyx₂.symm hy12 hw₁ hw₂ hxw₁ hxw₂
          have := hConn2.pos_dist_of_ne hy12
          have := G.dist_le_diam hedG (u := w₁) (v := w₂); omega
        · obtain ⟨x, hx, hyx⟩ := exists_pendant_adj_of_isPendant_deletePendants hConn1 hCyc1 hy
          obtain ⟨w, hw, hxw, hdist_w⟩ := hlift1 hx hyx.symm
          have hwc : 4 ≤ G.dist w c.1.1 := by have := hdist_w c; omega
          have hno_G_pend : ∀ p : V, G.Adj c.1.1 p → ¬ G.IsPendant p := fun p hcp hp ↦ by
            have hpw : w ≠ p := fun h ↦ by
              subst h
              exact (mem_nonPendantSet_iff.mp c.2)
                (Subtype.ext (hw.existsUnique_adj.unique hcp.symm hxw.symm) ▸ hx)
            have hd := dist_eq_one_add_of_isPendant hConn hp hcp.symm hpw
            rw [G.dist_comm (u := c.1.1) (v := w)] at hd
            have := G.dist_le_diam hedG (u := p) (v := w); omega
          have hno_B1_pend : ∀ z : G.nonPendantSet, B₁.Adj c.1 z → ¬ B₁.IsPendant z := by
            intro z hcz hz
            obtain ⟨wz, hwz, hzwz⟩ := exists_pendant_adj_of_isPendant_deletePendants hConn hCyc hz
            have hcy : y ≠ c := fun h ↦ by subst h; rw [B₂.dist_self] at hdist_yc; omega
            have hd := hlift2_dist hx hz hyx.symm hcz.symm hcy hw hwz hxw hzwz
            have := G.dist_le_diam hedG (u := w) (v := wz); omega
          have hpar := hodd c.1.1
          rw [(G.degree_eq_degree_deletePendants_iff c.1).mpr hno_G_pend,
            (B₁.degree_eq_degree_deletePendants_iff c).mpr hno_B1_pend, hdegc] at hpar
          omega
      obtain ⟨k, hk3, ⟨e₂⟩⟩ := isUnicyclic_and_forall_not_isPendant_iff_iso_cycleGraph.mp
        ⟨hUni2, hnp2⟩
      obtain ⟨x₀, hx₀⟩ := hp1
      obtain ⟨u_r₀, hxr₀_val, _⟩ := hx₀.existsUnique_adj
      let r₀ : B₁.nonPendantSet :=
        ⟨u_r₀, B₁.not_adj_of_isPendant_of_not_isAcyclic hConn1 hCyc1 hx₀ hxr₀_val⟩
      have hxr₀ : B₁.Adj x₀ r₀.1 := hxr₀_val
      obtain ⟨w₀, hw₀, hxw₀, hdist_w₀⟩ := hlift1 hx₀ hxr₀
      have hdeg_B1_other : ∀ r : B₁.nonPendantSet, r ≠ r₀ → B₁.degree r.1 = B₂.degree r :=
        fun r hrr₀ ↦ (B₁.degree_eq_degree_deletePendants_iff r).mpr fun z hrz hz ↦ by
          obtain ⟨wz, hwz, hzwz⟩ := exists_pendant_adj_of_isPendant_deletePendants hConn hCyc hz
          have hd := hlift2_dist hx₀ hz hxr₀ hrz.symm hrr₀.symm hw₀ hwz hxw₀ hzwz
          have := hConn2.pos_dist_of_ne hrr₀.symm
          have := G.dist_le_diam hedG (u := w₀) (v := wz); omega
      have hdeg_B2 : ∀ r : B₁.nonPendantSet, B₂.degree r = 2 := by
        obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
        intro r; rw [← e₂.degree_eq r, cycleGraph_degree_three_le]
      have hbound_r : ∀ r : B₁.nonPendantSet, r ≠ r₀ → 3 + B₂.dist r₀ r ≤ G.diam := by
        intro r hrr₀
        have hdeg1 : B₁.degree r.1 = 2 := (hdeg_B1_other r hrr₀).trans (hdeg_B2 r)
        have hhas_pend : ∃ wr : V, G.IsPendant wr ∧ G.Adj r.1.1 wr := by
          by_contra hno; push Not at hno
          have hpar := hodd r.1.1
          rw [(G.degree_eq_degree_deletePendants_iff r.1).mpr fun p hrp hp ↦ hno p hp hrp,
            hdeg1] at hpar; omega
        obtain ⟨wr, hwr, hrwr⟩ := hhas_pend
        have hw0_ne : w₀ ≠ wr := fun h ↦ by
          subst h
          exact (mem_nonPendantSet_iff.mp r.2)
            (Subtype.ext (hw₀.existsUnique_adj.unique hrwr.symm hxw₀.symm) ▸ hx₀)
        have hd := dist_eq_one_add_of_isPendant hConn hwr hrwr.symm hw0_ne
        rw [G.dist_comm (u := wr) (v := w₀), G.dist_comm (u := r.1.1) (v := w₀),
          hdist_w₀ r] at hd
        have := G.dist_le_diam hedG (u := w₀) (v := wr); omega
      obtain ⟨r₁, hr₀r₁⟩ := exists_adj_of_degree_pos
        (by rw [hdeg_B2 r₀]; omega : 0 < B₂.degree r₀)
      have hdiam_eq : G.diam = 4 := by
        have hb := hbound_r r₁ hr₀r₁.ne'
        rw [dist_eq_one_iff_adj.mpr hr₀r₁] at hb; omega
      have hk_eq : k = 3 := by
        obtain ⟨a, hda⟩ := exists_dist_cycleGraph_eq_half hk3 (e₂ r₀)
        let r_ant : B₁.nonPendantSet := e₂.symm a
        have hd_ant : B₂.dist r₀ r_ant = k / 2 := by
          rw [← e₂.dist_eq r₀ r_ant, e₂.apply_symm_apply, hda]
        have hne_ant : r_ant ≠ r₀ := fun h ↦ by rw [h, B₂.dist_self] at hd_ant; omega
        have := hbound_r r_ant hne_ant; omega
      subst hk_eq
      let e₂_rot : B₂ ≃g cycleGraph 3 := e₂.trans (cycleShiftIso (e₂ r₀))
      have he₂_r₀ : e₂_rot r₀ = 0 := sub_self (e₂ r₀)
      obtain ⟨eB1⟩ := B₁.exists_iso_attachPendants_deletePendants hConn1 hCyc1
      let c₂ : Fin 3 → ℕ := fun i ↦ B₁.degree (e₂_rot.symm i).1 - B₂.degree (e₂_rot.symm i)
      let eB1' : B₁ ≃g (cycleGraph 3).attachPendants c₂ :=
        eB1.trans (attachPendantsCongr e₂_rot.symm (fun _ ↦ rfl)).symm
      have hc₂_pos : 1 ≤ c₂ 0 := by
        have hsymm0 : e₂_rot.symm 0 = r₀ := by rw [← he₂_r₀, e₂_rot.symm_apply_apply]
        dsimp [c₂]; rw [hsymm0]
        by_contra hle0
        have hdeg_eq : B₁.degree r₀.1 = B₂.degree r₀ := by
          have hb2 : B₂.degree r₀ ≤ B₁.degree r₀.1 := B₁.degree_deletePendants_le r₀
          omega
        exact ((B₁.degree_eq_degree_deletePendants_iff r₀).mp hdeg_eq x₀ hxr₀.symm) hx₀
      have hc₂_zero : ∀ i : Fin 3, i ≠ 0 → c₂ i = 0 := fun i hi0 ↦ by
        have hne : e₂_rot.symm i ≠ r₀ := fun h ↦
          hi0 (by rw [← he₂_r₀, ← h, e₂_rot.apply_symm_apply])
        dsimp [c₂]; rw [hdeg_B1_other (e₂_rot.symm i) hne, Nat.sub_self]
      let k_stems : ℕ := c₂ 0
      let eCore : B₁ ≃g stemHubCore (cycleGraph 3) 0 k_stems :=
        eB1'.trans (singleHubCycleThreeIso (hc₂_zero 1 (by decide)) (hc₂_zero 2 (by decide)))
      obtain ⟨eG⟩ := G.exists_iso_attachPendants_deletePendants hConn hCyc
      let c₁ : Fin 3 ⊕ Fin k_stems → ℕ := fun w ↦
        G.degree (eCore.symm w).1 - B₁.degree (eCore.symm w)
      let q : Fin k_stems → ℕ := fun i ↦ c₁ (Sum.inr i)
      have hc₁_eq : ∀ v : G.nonPendantSet,
          G.degree v.1 - (G.deletePendants).degree v =
            Sum.elim ![c₁ (Sum.inl 0), c₁ (Sum.inl 1), c₁ (Sum.inl 2)] q (eCore v) := by
        intro v
        have hv : v = eCore.symm (eCore v) := (eCore.symm_apply_apply v).symm
        conv_lhs => rw [hv]
        change c₁ (eCore v) = _
        rcases eCore v with u | i
        · fin_cases u <;> rfl
        · rfl
      let eH2 : G ≃g unicyclicH2 k_stems q (c₁ (Sum.inl 0)) (c₁ (Sum.inl 1)) (c₁ (Sum.inl 2)) :=
        eG.trans (attachPendantsCongr eCore hc₁_eq)
      have hq_pos : ∀ i : Fin k_stems, 1 ≤ q i := fun i ↦ by
        dsimp [q, c₁]
        have hnb : (stemHubCore (cycleGraph 3) 0 k_stems).neighborFinset (Sum.inr i) =
            {Sum.inl 0} := by ext x; rcases x with u | j <;> simp
        have hdeg_B1 : B₁.degree (eCore.symm (Sum.inr i)) = 1 := by
          rw [← eCore.degree_eq (eCore.symm (Sum.inr i)), eCore.apply_symm_apply,
            ← card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
        have := G.two_le_degree_of_mem_nonPendantSet hConn hCyc (eCore.symm (Sum.inr i)).2
        omega
      exact ⟨hdiam_eq, k_stems, q, c₁ (Sum.inl 0), c₁ (Sum.inl 1), c₁ (Sum.inl 2),
        hc₂_pos, hq_pos, ⟨eH2⟩⟩
    · push Not at hp1
      exact Or.inr (Or.inl (isGeneralizedSun_of_isUnicyclic_of_deletePendants_pendantFree
        hUni hp hp1))
  · push Not at hp
    exact Or.inl (isUnicyclic_and_forall_not_isPendant_iff_iso_cycleGraph.mp ⟨hUni, hp⟩)

end UnicyclicPruningStructure

/-! ### 3. Unicyclic Graphs of Diameter 1 and Diameter 2 -/

section DiamOneAndTwo

/-- Among unicyclic graphs, `G.diam = 1` holds if and only if `G` is isomorphic to
`cycleGraph 3`. -/
theorem unicyclic_diam_one_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hUni : G.IsUnicyclic) :
    G.diam = 1 ↔ Nonempty (G ≃g cycleGraph 3) := by
  classical
  refine ⟨fun hdiam ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have hcard_ge : 3 ≤ Fintype.card V := three_le_card_of_not_isAcyclic hUni.not_isAcyclic
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have htop : G = ⊤ := diam_eq_one.mp hdiam
    have hdeg_top : ∀ v : V, G.degree v = Fintype.card V - 1 := fun v ↦ by
      subst htop
      have hnb : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
        ext x; simp [eq_comm]
      rw [← card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ]
    have hsum : ∑ v : V, G.degree v = Fintype.card V * (Fintype.card V - 1) := by
      simp [hdeg_top]
    have h2 := G.sum_degrees_eq_twice_card_edges
    rw [(isUnicyclic_iff.mp hUni).2] at h2
    have hsub : Fintype.card V - 1 = 2 := Nat.mul_left_cancel (by omega) (by omega :
      Fintype.card V * (Fintype.card V - 1) = Fintype.card V * 2)
    let eqv : V ≃ Fin 3 := Fintype.equivFinOfCardEq (by omega)
    have hc3_adj : ∀ a b : Fin 3, (cycleGraph 3).Adj a b ↔ a ≠ b := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    refine ⟨{ toEquiv := eqv, map_rel_iff' := ?_ }⟩
    intro u v; subst htop; rw [hc3_adj, top_adj, eqv.injective.ne_iff]
  · rw [← iso_diam_eq e, diam_cycleGraph (by omega)]

/-- The triangle `cycleGraph 3` is group vertex magic. -/
theorem cycleGraph_three_isGroupVertexMagic : (cycleGraph 3).IsGroupVertexMagic :=
  isGroupVertexMagic_cycleGraph (by omega)

/-- For `1 ≤ p`, `unicyclicG1Diam2 p` has diameter `2`. -/
theorem diam_unicyclicG1Diam2 {p : ℕ} (hp : 1 ≤ p) : (unicyclicG1Diam2 p).diam = 2 := by
  have hConnB := connected_cycleGraph_of_pos (by omega : 1 ≤ 3)
  have hConn := ((cycleGraph 3).connected_attachPendants_iff ![p, 0, 0]).mpr hConnB
  have hc3_le : ∀ a b : Fin 3, (cycleGraph 3).dist a b ≤ 1 :=
    dist_cycleGraph_le_half (by omega)
  refine le_antisymm (diam_le_of_forall_dist_le hConn fun x y ↦ ?_) ?_
  · rcases x with u | ⟨w₁, j₁⟩ <;> rcases y with v | ⟨w₂, j₂⟩
    · rw [dist_attachPendants_inl_inl]; exact (hc3_le u v).trans (by omega)
    · rw [dist_attachPendants_inl_inr hConnB]; dsimp only; have := hc3_le u w₂; omega
    · rw [dist_attachPendants_inr_inl hConnB]; dsimp only; have := hc3_le w₁ v; omega
    · by_cases hpq : (⟨w₁, j₁⟩ : Σ w : Fin 3, Fin (![p, 0, 0] w)) = ⟨w₂, j₂⟩
      · rw [hpq, SimpleGraph.dist_self]; omega
      · rw [dist_attachPendants_inr_inr_of_ne hConnB ![p, 0, 0] hpq]
        dsimp only
        fin_cases w₁
        · fin_cases w₂
          · rw [SimpleGraph.dist_self]
          · exact j₂.elim0
          · exact j₂.elim0
        · exact j₁.elim0
        · exact j₁.elim0
  · let p₀ : Σ w : Fin 3, Fin (![p, 0, 0] w) := ⟨0, ⟨0, hp⟩⟩
    have hd : (unicyclicG1Diam2 p).dist (Sum.inr p₀) (Sum.inl 1) = 2 := by
      rw [dist_attachPendants_inr_inl hConnB,
        dist_eq_one_iff_adj.mpr (by decide : (cycleGraph 3).Adj 0 1)]
    exact hd ▸ (unicyclicG1Diam2 p).dist_le_diam (connected_ediam_ne_top hConn)

/-- Classification of all finite unicyclic graphs of diameter `2`: `G` is isomorphic to
`cycleGraph 4`, `cycleGraph 5`, or `unicyclicG1Diam2 p` for some `1 ≤ p`. -/
theorem unicyclic_diam_two_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hUni : G.IsUnicyclic) :
    G.diam = 2 ↔
      Nonempty (G ≃g cycleGraph 4) ∨ Nonempty (G ≃g cycleGraph 5) ∨
        ∃ p : ℕ, 1 ≤ p ∧ Nonempty (G ≃g unicyclicG1Diam2 p) := by
  refine ⟨fun hdiam ↦ ?_, fun h ↦ ?_⟩
  · by_cases hp : ∃ v : V, G.IsPendant v
    · right; right
      have hConn : G.Connected := hUni.1
      have hCyc : ¬ G.IsAcyclic := hUni.not_isAcyclic
      have hnpDel : ∀ x : G.nonPendantSet, ¬ (G.deletePendants).IsPendant x := by
        intro x hx
        have hConn1 := (hUni.deletePendants).1
        have hCyc1 := (hUni.deletePendants).not_isAcyclic
        have hUni2 := hUni.deletePendants.deletePendants
        obtain ⟨r₀, hxr₀_val, _⟩ := hx.existsUnique_adj
        let r : (G.deletePendants).nonPendantSet :=
          ⟨r₀, (G.deletePendants).not_adj_of_isPendant_of_not_isAcyclic hConn1 hCyc1 hx hxr₀_val⟩
        have hcard2 := three_le_card_of_not_isAcyclic hUni2.not_isAcyclic
        have : Nontrivial (G.deletePendants).nonPendantSet :=
          Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨s, hrs⟩ := exists_ne r
        obtain ⟨pWalk⟩ := hUni2.1.preconnected r s
        have hr_adj : ∃ r', ((G.deletePendants).deletePendants).Adj r r' := by
          cases pWalk with
          | nil => exact (hrs rfl).elim
          | @cons _ r' _ hadj _ => exact ⟨r', hadj⟩
        obtain ⟨r', hr'⟩ := hr_adj
        obtain ⟨w, hw, hxw⟩ := exists_pendant_adj_of_isPendant_deletePendants hConn hCyc hx
        have hsw : r'.1.1 ≠ w := fun h ↦ (mem_nonPendantSet_iff.mp r'.1.2) (h ▸ hw)
        have hsx : r'.1 ≠ x := fun h ↦ (mem_nonPendantSet_iff.mp r'.2) (h ▸ hx)
        have hd : G.dist w r'.1.1 = 3 := by
          rw [dist_eq_one_add_of_isPendant hConn hw hxw.symm hsw,
            ← dist_deletePendants_eq hConn hCyc x r'.1,
            dist_eq_one_add_of_isPendant hConn1 hx hxr₀_val hsx,
            ← dist_deletePendants_eq hConn1 hCyc1 r r', dist_eq_one_iff_adj.mpr hr']
        have := G.dist_le_diam (connected_ediam_ne_top hConn) (u := w) (v := r'.1.1); omega
      have hSun := isGeneralizedSun_of_isUnicyclic_of_deletePendants_pendantFree hUni hp hnpDel
      obtain ⟨k, count, hk3, ⟨i₀, hi₀⟩, ⟨e⟩⟩ :=
        isGeneralizedSun_iff_exists_iso_attachPendants.mp hSun
      have hConnB := connected_cycleGraph_of_pos (by omega : 1 ≤ k)
      have hConnAtt := ((cycleGraph k).connected_attachPendants_iff count).mpr hConnB
      have hdiamAtt : ((cycleGraph k).attachPendants count).diam = 2 :=
        (iso_diam_eq e).trans hdiam
      have hk_eq : k = 3 := by
        obtain ⟨a, hda⟩ := exists_dist_cycleGraph_eq_half hk3 i₀
        have hd : ((cycleGraph k).attachPendants count).dist
            (Sum.inr ⟨i₀, ⟨0, hi₀⟩⟩) (Sum.inl a) = 1 + k / 2 := by
          rw [dist_attachPendants_inr_inl hConnB, hda]
        have := ((cycleGraph k).attachPendants count).dist_le_diam
          (connected_ediam_ne_top hConnAtt) (u := Sum.inr ⟨i₀, ⟨0, hi₀⟩⟩) (v := Sum.inl a)
        omega
      subst hk_eq
      have hzero_other : ∀ j : Fin 3, j ≠ i₀ → count j = 0 := fun j hji ↦ by
        by_contra hjpos
        let p₁ : Σ w : Fin 3, Fin (count w) := ⟨i₀, ⟨0, hi₀⟩⟩
        let p₂ : Σ w : Fin 3, Fin (count w) := ⟨j, ⟨0, by omega⟩⟩
        have hpq : p₁ ≠ p₂ := fun h ↦ hji (congrArg Sigma.fst h).symm
        have hd : 3 ≤ ((cycleGraph 3).attachPendants count).dist (Sum.inr p₁) (Sum.inr p₂) := by
          rw [dist_attachPendants_inr_inr_of_ne hConnB count hpq]
          dsimp only [p₁, p₂]
          have := hConnB.pos_dist_of_ne hji.symm; omega
        have := ((cycleGraph 3).attachPendants count).dist_le_diam
          (connected_ediam_ne_top hConnAtt) (u := Sum.inr p₁) (v := Sum.inr p₂); omega
      let rot : cycleGraph 3 ≃g cycleGraph 3 := cycleShiftIso i₀
      have hc_eq : ∀ w : Fin 3, count w = ![count i₀, 0, 0] (rot w) := fun w ↦ by
        by_cases hw : w = i₀
        · subst hw; change count w = ![count w, 0, 0] (w - w); rw [sub_self]; rfl
        · rw [hzero_other w hw]
          have hrot_ne : rot w ≠ 0 := sub_ne_zero.mpr hw
          generalize rot w = rw at hrot_ne ⊢
          fin_cases rw
          · exact (hrot_ne rfl).elim
          · rfl
          · rfl
      exact ⟨count i₀, hi₀, ⟨e.trans (attachPendantsCongr rot hc_eq)⟩⟩
    · push Not at hp
      obtain ⟨k, hk3, ⟨e⟩⟩ := isUnicyclic_and_forall_not_isPendant_iff_iso_cycleGraph.mp ⟨hUni, hp⟩
      have hdk : k / 2 = 2 := by rw [← diam_cycleGraph hk3, iso_diam_eq e, hdiam]
      rcases (by omega : k = 4 ∨ k = 5) with rfl | rfl
      · exact Or.inl ⟨e⟩
      · exact Or.inr (Or.inl ⟨e⟩)
  · rcases h with h4 | h5 | ⟨p, hp, hG1⟩
    · obtain ⟨e⟩ := h4; rw [← iso_diam_eq e, diam_cycleGraph (by omega)]
    · obtain ⟨e⟩ := h5; rw [← iso_diam_eq e, diam_cycleGraph (by omega)]
    · obtain ⟨e⟩ := hG1; rw [← iso_diam_eq e, diam_unicyclicG1Diam2 hp]

/-- For `1 ≤ p`, `unicyclicG1Diam2 p` is not group vertex magic. -/
theorem not_isGroupVertexMagic_unicyclicG1Diam2 {p : ℕ} (hp : 1 ≤ p) :
    ¬ (unicyclicG1Diam2 p).IsGroupVertexMagic := fun hMagic ↦
  Nat.not_odd_zero
    ((attachPendants_cycleGraph_isGroupVertexMagic_iff (by omega) ![p, 0, 0] ⟨0, hp⟩).mp hMagic 1)

/-- Among unicyclic graphs of diameter `2`, `G` is group vertex magic if and only if `G` is
isomorphic to `cycleGraph 4` or `cycleGraph 5`. -/
theorem thm_3_1_unicyclic_diam_two_isGroupVertexMagic_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hUni : G.IsUnicyclic) (hdiam : G.diam = 2) :
    G.IsGroupVertexMagic ↔
      Nonempty (G ≃g cycleGraph 4) ∨ Nonempty (G ≃g cycleGraph 5) := by
  refine ⟨fun hMagic ↦ ?_, fun h ↦ ?_⟩
  · rcases (unicyclic_diam_two_iff hUni).mp hdiam with h4 | h5 | ⟨p, hp, ⟨e⟩⟩
    · exact Or.inl h4
    · exact Or.inr h5
    · exact False.elim
        (not_isGroupVertexMagic_unicyclicG1Diam2 hp (e.isGroupVertexMagic_iff.mp hMagic))
  · rcases h with h4 | h5
    · obtain ⟨e⟩ := h4
      exact e.isGroupVertexMagic_iff.mpr (isGroupVertexMagic_cycleGraph (by omega))
    · obtain ⟨e⟩ := h5
      exact e.isGroupVertexMagic_iff.mpr (isGroupVertexMagic_cycleGraph (by omega))

end DiamOneAndTwo

/-! ### 4. Unicyclic Graphs of Diameter 3 (`G_2(p_1, p_2)`, `G_1(p_1, p_2, p_3)`, `C_6`, `C_7`) -/

section DiamThree

private lemma g2Core_neighborFinset_zero : g2Core.neighborFinset 0 = {1} := by decide
private lemma g2Core_neighborFinset_one : g2Core.neighborFinset 1 = {0, 2, 3} := by decide
private lemma g2Core_neighborFinset_two : g2Core.neighborFinset 2 = {1, 3} := by decide
private lemma g2Core_neighborFinset_three : g2Core.neighborFinset 3 = {1, 2} := by decide

private lemma g2Core_adj_one_of_ne {x : Fin 4} (hx : x ≠ 1) : g2Core.Adj 1 x := by
  fin_cases x <;> first | exact (hx rfl).elim | decide

private lemma connected_g2Core : g2Core.Connected := by
  refine Connected.mk fun u v ↦ ?_
  have hr1 : ∀ x : Fin 4, g2Core.Reachable 1 x := fun x ↦ by
    by_cases hx : x = 1; · subst hx; exact Reachable.refl 1
    · exact (g2Core_adj_one_of_ne hx).reachable
  exact (hr1 u).symm.trans (hr1 v)

/-- For all `p₁ p₂ : ℕ`, `unicyclicG2 p₁ p₂` is unicyclic. -/
theorem isUnicyclic_unicyclicG2 (p₁ p₂ : ℕ) : (unicyclicG2 p₁ p₂).IsUnicyclic := by
  rw [g2Core.isUnicyclic_attachPendants_iff, isUnicyclic_iff]
  exact ⟨connected_g2Core, by decide⟩

/-- For `1 ≤ p₁`, `unicyclicG2 p₁ p₂` has diameter `3`. -/
theorem diam_unicyclicG2 {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) : (unicyclicG2 p₁ p₂).diam = 3 := by
  have hConnB : g2Core.Connected := connected_g2Core
  have hConn := (g2Core.connected_attachPendants_iff ![p₁, p₂, 0, 0]).mpr hConnB
  have hg2_d1 : ∀ v : Fin 4, g2Core.dist 1 v ≤ 1 := fun v ↦ by
    by_cases hv : v = 1; · subst hv; simp [SimpleGraph.dist_self]
    · exact dist_le (g2Core_adj_one_of_ne hv).toWalk
  have hg2_dist : ∀ u v : Fin 4, g2Core.dist u v ≤ 2 := fun u v ↦
    (hConnB.dist_triangle (v := 1)).trans
      (Nat.add_le_add (by rw [g2Core.dist_comm]; exact hg2_d1 u) (hg2_d1 v))
  refine le_antisymm (diam_le_of_forall_dist_le hConn fun x y ↦ ?_) ?_
  · rcases x with u | ⟨w₁, j₁⟩ <;> rcases y with v | ⟨w₂, j₂⟩
    · rw [dist_attachPendants_inl_inl]; exact (hg2_dist u v).trans (by omega)
    · rw [dist_attachPendants_inl_inr hConnB]; dsimp only; have := hg2_dist u w₂; omega
    · rw [dist_attachPendants_inr_inl hConnB]; dsimp only; have := hg2_dist w₁ v; omega
    · by_cases hpq : (⟨w₁, j₁⟩ : Σ w : Fin 4, Fin (![p₁, p₂, 0, 0] w)) = ⟨w₂, j₂⟩
      · rw [hpq, SimpleGraph.dist_self]; omega
      · rw [dist_attachPendants_inr_inr_of_ne hConnB _ hpq]
        dsimp only
        fin_cases w₁ <;> fin_cases w₂
        · rw [SimpleGraph.dist_self]; omega
        · have h01 := hg2_d1 0; rw [g2Core.dist_comm] at h01
          change 2 + g2Core.dist 0 1 ≤ 3; omega
        · exact absurd j₂.2 (by simp)
        · exact absurd j₂.2 (by simp)
        · have h10 := hg2_d1 0; change 2 + g2Core.dist 1 0 ≤ 3; omega
        · rw [SimpleGraph.dist_self]; omega
        · exact absurd j₂.2 (by simp)
        · exact absurd j₂.2 (by simp)
        · exact absurd j₁.2 (by simp)
        · exact absurd j₁.2 (by simp)
        · exact absurd j₁.2 (by simp)
        · exact absurd j₁.2 (by simp)
        · exact absurd j₁.2 (by simp)
        · exact absurd j₁.2 (by simp)
        · exact absurd j₁.2 (by simp)
        · exact absurd j₁.2 (by simp)
  · have hd02 : g2Core.dist 0 2 = 2 := by
      have := hg2_dist 0 2
      have := hConnB.pos_dist_of_ne (by decide : (0 : Fin 4) ≠ 2)
      have : g2Core.dist 0 2 ≠ 1 := fun h1 ↦
        (by decide : ¬ g2Core.Adj 0 2) (dist_eq_one_iff_adj.mp h1)
      omega
    let p₀ : Σ w : Fin 4, Fin (![p₁, p₂, 0, 0] w) := ⟨0, ⟨0, hp₁⟩⟩
    have hd : (unicyclicG2 p₁ p₂).dist (Sum.inr p₀) (Sum.inl 2) = 3 := by
      rw [dist_attachPendants_inr_inl hConnB, hd02]
    exact hd ▸ (unicyclicG2 p₁ p₂).dist_le_diam (connected_ediam_ne_top hConn)

/-- For any finite additive abelian group `A` with `3 ≤ Fintype.card A` and `1 ≤ p₁`,
`unicyclicG2 p₁ p₂` is `A`-vertex magic if and only if `p₂ = 0` and `Even (Fintype.card A)`. -/
theorem prop_3_2_unicyclicG2_isVertexMagic_iff {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : 3 ≤ Fintype.card A) {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) :
    (unicyclicG2 p₁ p₂).IsVertexMagic A ↔ p₂ = 0 ∧ Even (Fintype.card A) := by
  classical
  refine ⟨fun hMagic ↦ ?_, fun ⟨hp₂, hEven⟩ ↦ ?_⟩
  · obtain ⟨ℓ, g, hℓ⟩ := isVertexMagic_iff.mp hMagic
    obtain ⟨hne0, hsum⟩ := isVertexMagicLabeling_iff.mp hℓ
    have hsup0 : (unicyclicG2 p₁ p₂).IsSupportVertex (Sum.inl 0) :=
      isSupportVertex_iff.mpr ⟨Sum.inr ⟨0, ⟨0, hp₁⟩⟩,
        (attachPendants_adj_inl_inr g2Core ![p₁, p₂, 0, 0] 0 _).mpr rfl,
        isLeaf_attachPendants_inr g2Core ![p₁, p₂, 0, 0] _⟩
    have hℓ0 : ℓ (Sum.inl 0) = g := hℓ.apply_eq_of_isSupportVertex hsup0
    have hw2 : ℓ (Sum.inl 1) + ℓ (Sum.inl 3) = g := by
      have hs := hsum (Sum.inl 2)
      rw [neighborSum_attachPendants_inl, neighborSum_def, g2Core_neighborFinset_two] at hs
      have hz : ∑ i : Fin (![p₁, p₂, 0, 0] 2), ℓ (Sum.inr ⟨2, i⟩) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ i.elim0
      rw [hz, add_zero] at hs
      simpa using hs
    have hw3 : ℓ (Sum.inl 1) + ℓ (Sum.inl 2) = g := by
      have hs := hsum (Sum.inl 3)
      rw [neighborSum_attachPendants_inl, neighborSum_def, g2Core_neighborFinset_three] at hs
      have hz : ∑ i : Fin (![p₁, p₂, 0, 0] 3), ℓ (Sum.inr ⟨3, i⟩) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ i.elim0
      rw [hz, add_zero] at hs
      simpa using hs
    have hp₂0 : p₂ = 0 := by
      by_contra hp₂_ne
      have hp₂_pos : 0 < (![p₁, p₂, 0, 0] : Fin 4 → ℕ) 1 := by change 0 < p₂; omega
      have hsup1 : (unicyclicG2 p₁ p₂).IsSupportVertex (Sum.inl 1) :=
        isSupportVertex_iff.mpr ⟨Sum.inr ⟨1, ⟨0, hp₂_pos⟩⟩,
          (attachPendants_adj_inl_inr g2Core ![p₁, p₂, 0, 0] 1 _).mpr rfl,
          isLeaf_attachPendants_inr g2Core ![p₁, p₂, 0, 0] _⟩
      rw [hℓ.apply_eq_of_isSupportVertex hsup1] at hw2
      exact hne0 (Sum.inl 3) (add_left_cancel (hw2.trans (add_zero g).symm))
    subst hp₂0
    have hw1 : ℓ (Sum.inl 0) + (ℓ (Sum.inl 2) + ℓ (Sum.inl 3)) = g := by
      have hs := hsum (Sum.inl 1)
      rw [neighborSum_attachPendants_inl, neighborSum_def, g2Core_neighborFinset_one] at hs
      have hz : ∑ i : Fin (![p₁, 0, 0, 0] 1), ℓ (Sum.inr ⟨1, i⟩) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ i.elim0
      rw [hz, add_zero] at hs
      simpa [add_assoc] using hs
    rw [hℓ0] at hw1
    have hsum23 : ℓ (Sum.inl 2) + ℓ (Sum.inl 3) = 0 :=
      add_left_cancel (hw1.trans (add_zero g).symm)
    have h2_inv : 2 • ℓ (Sum.inl 2) = 0 := by
      rw [two_nsmul]
      have h1 : (ℓ (Sum.inl 1) + ℓ (Sum.inl 3)) + (ℓ (Sum.inl 2) + ℓ (Sum.inl 2)) = g := by
        calc (ℓ (Sum.inl 1) + ℓ (Sum.inl 3)) + (ℓ (Sum.inl 2) + ℓ (Sum.inl 2))
            = (ℓ (Sum.inl 1) + ℓ (Sum.inl 2)) + (ℓ (Sum.inl 2) + ℓ (Sum.inl 3)) := by abel
          _ = g + 0 := congrArg₂ (· + ·) hw3 hsum23
          _ = g := add_zero g
      rw [hw2] at h1
      exact add_left_cancel (h1.trans (add_zero g).symm)
    exact ⟨rfl, exists_isInvolution_iff_even_card.mp
      ⟨ℓ (Sum.inl 2), isInvolution_iff.mpr ⟨hne0 (Sum.inl 2), h2_inv⟩⟩⟩
  · subst hp₂
    obtain ⟨h, hh⟩ := exists_isInvolution_iff_even_card.mpr hEven
    obtain ⟨hh0, h2h⟩ := isInvolution_iff.mp hh
    obtain ⟨a, b, ha0, hb0, hab⟩ := exists_pair_ne_zero_of_three_le_card hA
    obtain ⟨g, hg0, hgh⟩ : ∃ g : A, g ≠ 0 ∧ g ≠ h := by
      by_cases hah : a = h
      · exact ⟨b, hb0, fun hbh ↦ hab (hah.trans hbh.symm)⟩
      · exact ⟨a, ha0, hah⟩
    obtain ⟨fp, hfp_ne, hfp_sum⟩ := lemma_2_4_exists_nonzero_sum_of_one_le hA hh0 hp₁
    let baseLbl : Fin 4 → A := ![g, g - h, h, h]
    let ℓ : (Fin 4 ⊕ Σ w : Fin 4, Fin (![p₁, 0, 0, 0] w)) → A := fun x ↦
      match x with
      | Sum.inl u => baseLbl u
      | Sum.inr ⟨w, j⟩ =>
        if hw : w = 0 then fp (Fin.cast (by simp [hw]) j)
        else False.elim (by fin_cases w <;> simp at hw <;> exact j.elim0)
    refine isVertexMagic_iff.mpr ⟨ℓ, g, isVertexMagicLabeling_iff.mpr ⟨?_, ?_⟩⟩
    · rintro (u | ⟨w, j⟩)
      · fin_cases u
        · exact hg0
        · exact sub_ne_zero.mpr hgh
        · exact hh0
        · exact hh0
      · fin_cases w
        · exact hfp_ne _
        · exact absurd j.2 (by simp)
        · exact absurd j.2 (by simp)
        · exact absurd j.2 (by simp)
    · rintro (u | ⟨w, j⟩)
      · fin_cases u
        · change (unicyclicG2 p₁ 0).neighborSum ℓ (Sum.inl 0) = g
          rw [neighborSum_attachPendants_inl, neighborSum_def, g2Core_neighborFinset_zero,
            Finset.sum_singleton]
          change (g - h) + ∑ j : Fin p₁, fp j = g
          rw [hfp_sum, sub_add_cancel]
        · change (unicyclicG2 p₁ 0).neighborSum ℓ (Sum.inl 1) = g
          rw [neighborSum_attachPendants_inl, neighborSum_def, g2Core_neighborFinset_one]
          have hz : ∑ i : Fin (![p₁, 0, 0, 0] 1), ℓ (Sum.inr ⟨1, i⟩) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ i.elim0
          have hh2 : h + h = 0 := by simpa [two_nsmul] using h2h
          rw [hz, add_zero]
          simp [ℓ, baseLbl, hh2]
        · change (unicyclicG2 p₁ 0).neighborSum ℓ (Sum.inl 2) = g
          rw [neighborSum_attachPendants_inl, neighborSum_def, g2Core_neighborFinset_two]
          have hz : ∑ i : Fin (![p₁, 0, 0, 0] 2), ℓ (Sum.inr ⟨2, i⟩) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ i.elim0
          rw [hz, add_zero]
          simp [ℓ, baseLbl]
        · change (unicyclicG2 p₁ 0).neighborSum ℓ (Sum.inl 3) = g
          rw [neighborSum_attachPendants_inl, neighborSum_def, g2Core_neighborFinset_three]
          have hz : ∑ i : Fin (![p₁, 0, 0, 0] 3), ℓ (Sum.inr ⟨3, i⟩) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ i.elim0
          rw [hz, add_zero]
          simp [ℓ, baseLbl]
      · rw [neighborSum_attachPendants_inr]
        fin_cases w
        · rfl
        · exact absurd j.2 (by simp)
        · exact absurd j.2 (by simp)
        · exact absurd j.2 (by simp)

/-- For all `p₁ p₂ : ℕ`, `unicyclicG2 p₁ p₂` is not `(ZMod 2)`-vertex magic. -/
theorem not_isVertexMagic_zmod_two_unicyclicG2 (p₁ p₂ : ℕ) :
    ¬ (unicyclicG2 p₁ p₂).IsVertexMagic (ZMod 2) := by
  intro hZ2
  have hd2 : (unicyclicG2 p₁ p₂).degree (Sum.inl 2) = 2 := by
    rw [g2Core.degree_attachPendants_inl ![p₁, p₂, 0, 0] 2]
    change g2Core.degree 2 + 0 = 2; decide
  by_cases hp₁ : p₁ = 0
  · subst hp₁
    have hd0 : (unicyclicG2 0 p₂).degree (Sum.inl 0) = 1 := by
      rw [g2Core.degree_attachPendants_inl ![0, p₂, 0, 0] 0]
      change g2Core.degree 0 + 0 = 1; decide
    have hpar := isVertexMagic_zmod_two_iff.mp hZ2 (Sum.inl 0) (Sum.inl 2)
    rw [hd0, hd2] at hpar; omega
  · have hp₁_pos : 0 < (![p₁, p₂, 0, 0] : Fin 4 → ℕ) 0 := by change 0 < p₁; omega
    have hd : (unicyclicG2 p₁ p₂).degree (Sum.inr ⟨0, ⟨0, hp₁_pos⟩⟩) = 1 :=
      g2Core.degree_attachPendants_inr ![p₁, p₂, 0, 0] ⟨0, ⟨0, hp₁_pos⟩⟩
    have hpar := isVertexMagic_zmod_two_iff.mp hZ2 (Sum.inr ⟨0, ⟨0, hp₁_pos⟩⟩) (Sum.inl 2)
    rw [hd, hd2] at hpar; omega

/-- For all `p₁ p₂ : ℕ`, `unicyclicG2 p₁ p₂` is not group vertex magic. -/
theorem not_isGroupVertexMagic_unicyclicG2 (p₁ p₂ : ℕ) :
    ¬ (unicyclicG2 p₁ p₂).IsGroupVertexMagic :=
  fun h ↦ not_isVertexMagic_zmod_two_unicyclicG2 p₁ p₂ (h.isVertexMagic (ZMod 2))

/-- For `0 < p₁ + p₂`, `unicyclicG3 p₁ p₂` is not `(ZMod 2)`-vertex magic. -/
theorem not_isVertexMagic_zmod_two_unicyclicG3 {p₁ p₂ : ℕ} (hp : 0 < p₁ + p₂) :
    ¬ (unicyclicG3 p₁ p₂).IsVertexMagic (ZMod 2) := by
  intro hZ2
  have hd2 : (unicyclicG3 p₁ p₂).degree (Sum.inl 2) = 2 := by
    rw [(cycleGraph 4).degree_attachPendants_inl ![p₁, p₂, 0, 0] 2]
    change (cycleGraph 4).degree 2 + 0 = 2; decide
  rcases (by omega : 0 < p₁ ∨ 0 < p₂) with hp₁ | hp₂
  · have hd : (unicyclicG3 p₁ p₂).degree (Sum.inr ⟨0, ⟨0, hp₁⟩⟩) = 1 :=
      (cycleGraph 4).degree_attachPendants_inr ![p₁, p₂, 0, 0] ⟨0, ⟨0, hp₁⟩⟩
    have hpar := isVertexMagic_zmod_two_iff.mp hZ2 (Sum.inr ⟨0, ⟨0, hp₁⟩⟩) (Sum.inl 2)
    rw [hd, hd2] at hpar; omega
  · have hd : (unicyclicG3 p₁ p₂).degree (Sum.inr ⟨1, ⟨0, hp₂⟩⟩) = 1 :=
      (cycleGraph 4).degree_attachPendants_inr ![p₁, p₂, 0, 0] ⟨1, ⟨0, hp₂⟩⟩
    have hpar := isVertexMagic_zmod_two_iff.mp hZ2 (Sum.inr ⟨1, ⟨0, hp₂⟩⟩) (Sum.inl 2)
    rw [hd, hd2] at hpar; omega

/-- For `0 < p₁ + p₂`, `unicyclicG3 p₁ p₂` is not group vertex magic. -/
theorem not_isGroupVertexMagic_unicyclicG3 {p₁ p₂ : ℕ} (hp : 0 < p₁ + p₂) :
    ¬ (unicyclicG3 p₁ p₂).IsGroupVertexMagic :=
  fun h ↦ not_isVertexMagic_zmod_two_unicyclicG3 hp (h.isVertexMagic (ZMod 2))

/-- For `0 < p₁ + p₂`, `unicyclicG4 p₁ p₂` is not `(ZMod 2)`-vertex magic. -/
theorem not_isVertexMagic_zmod_two_unicyclicG4 {p₁ p₂ : ℕ} (hp : 0 < p₁ + p₂) :
    ¬ (unicyclicG4 p₁ p₂).IsVertexMagic (ZMod 2) := by
  intro hZ2
  have hd2 : (unicyclicG4 p₁ p₂).degree (Sum.inl 2) = 2 := by
    rw [(cycleGraph 5).degree_attachPendants_inl ![p₁, p₂, 0, 0, 0] 2]
    change (cycleGraph 5).degree 2 + 0 = 2; decide
  rcases (by omega : 0 < p₁ ∨ 0 < p₂) with hp₁ | hp₂
  · have hd : (unicyclicG4 p₁ p₂).degree (Sum.inr ⟨0, ⟨0, hp₁⟩⟩) = 1 :=
      (cycleGraph 5).degree_attachPendants_inr ![p₁, p₂, 0, 0, 0] ⟨0, ⟨0, hp₁⟩⟩
    have hpar := isVertexMagic_zmod_two_iff.mp hZ2 (Sum.inr ⟨0, ⟨0, hp₁⟩⟩) (Sum.inl 2)
    rw [hd, hd2] at hpar; omega
  · have hd : (unicyclicG4 p₁ p₂).degree (Sum.inr ⟨1, ⟨0, hp₂⟩⟩) = 1 :=
      (cycleGraph 5).degree_attachPendants_inr ![p₁, p₂, 0, 0, 0] ⟨1, ⟨0, hp₂⟩⟩
    have hpar := isVertexMagic_zmod_two_iff.mp hZ2 (Sum.inr ⟨1, ⟨0, hp₂⟩⟩) (Sum.inl 2)
    rw [hd, hd2] at hpar; omega

/-- For `0 < p₁ + p₂`, `unicyclicG4 p₁ p₂` is not group vertex magic. -/
theorem not_isGroupVertexMagic_unicyclicG4 {p₁ p₂ : ℕ} (hp : 0 < p₁ + p₂) :
    ¬ (unicyclicG4 p₁ p₂).IsGroupVertexMagic :=
  fun h ↦ not_isVertexMagic_zmod_two_unicyclicG4 hp (h.isVertexMagic (ZMod 2))

/-- The pure cycle `cycleGraph 6` is unicyclic of diameter `3` and group vertex magic, yet is not
isomorphic to `unicyclicG1 p₁ p₂ p₃` for any `1 ≤ p₁, p₂, p₃`. -/
theorem thm_3_3_counterexample_cycleGraph_six :
    (cycleGraph 6).IsUnicyclic ∧ (cycleGraph 6).diam = 3 ∧
      (cycleGraph 6).IsGroupVertexMagic ∧
      ¬ ∃ p₁ p₂ p₃ : ℕ, 1 ≤ p₁ ∧ 1 ≤ p₂ ∧ 1 ≤ p₃ ∧
        Nonempty (cycleGraph 6 ≃g unicyclicG1 p₁ p₂ p₃) := by
  refine ⟨cycleGraph_isUnicyclic_of_three_le (by omega), diam_cycleGraph (by omega),
    isGroupVertexMagic_cycleGraph (by omega), ?_⟩
  rintro ⟨p₁, p₂, p₃, hp₁, _, _, ⟨e⟩⟩
  have hp := isPendant_attachPendants_inr (cycleGraph 3) ![p₁, p₂, p₃] ⟨0, ⟨0, hp₁⟩⟩
  exact cycleGraph_not_isPendant (by omega) (e.symm (Sum.inr ⟨0, ⟨0, hp₁⟩⟩))
    ((e.symm.isPendant_iff _).mpr hp)

/-- The pure cycle `cycleGraph 7` is unicyclic of diameter `3` and group vertex magic, yet is not
isomorphic to `unicyclicG1 p₁ p₂ p₃` for any `1 ≤ p₁, p₂, p₃`. -/
theorem thm_3_3_counterexample_cycleGraph_seven :
    (cycleGraph 7).IsUnicyclic ∧ (cycleGraph 7).diam = 3 ∧
      (cycleGraph 7).IsGroupVertexMagic ∧
      ¬ ∃ p₁ p₂ p₃ : ℕ, 1 ≤ p₁ ∧ 1 ≤ p₂ ∧ 1 ≤ p₃ ∧
        Nonempty (cycleGraph 7 ≃g unicyclicG1 p₁ p₂ p₃) := by
  refine ⟨cycleGraph_isUnicyclic_of_three_le (by omega), diam_cycleGraph (by omega),
    isGroupVertexMagic_cycleGraph (by omega), ?_⟩
  rintro ⟨p₁, p₂, p₃, hp₁, _, _, ⟨e⟩⟩
  have hp := isPendant_attachPendants_inr (cycleGraph 3) ![p₁, p₂, p₃] ⟨0, ⟨0, hp₁⟩⟩
  exact cycleGraph_not_isPendant (by omega) (e.symm (Sum.inr ⟨0, ⟨0, hp₁⟩⟩))
    ((e.symm.isPendant_iff _).mpr hp)

/-- For all `p₁ p₂ p₃ : ℕ`, `unicyclicG1 p₁ p₂ p₃` is unicyclic. -/
theorem isUnicyclic_unicyclicG1 (p₁ p₂ p₃ : ℕ) : (unicyclicG1 p₁ p₂ p₃).IsUnicyclic :=
  ((cycleGraph 3).isUnicyclic_attachPendants_iff ![p₁, p₂, p₃]).mpr
    (cycleGraph_isUnicyclic_of_three_le (by omega))

/-- When `1 ≤ p₁`, `1 ≤ p₂`, and `1 ≤ p₃`, `unicyclicG1 p₁ p₂ p₃` has diameter `3`. -/
theorem diam_unicyclicG1 {p₁ p₂ p₃ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hp₃ : 1 ≤ p₃) :
    (unicyclicG1 p₁ p₂ p₃).diam = 3 :=
  diam_attachPendants_cycleGraph_of_forall_pos (by omega) fun i ↦ by fin_cases i <;> assumption

/-- Among unicyclic graphs of diameter `3` possessing at least one pendant vertex, `G` is group
vertex magic if and only if `G` is isomorphic to `unicyclicG1 p₁ p₂ p₃` with `p₁, p₂, p₃` all
odd. -/
theorem thm_3_3_unicyclic_diam_three_with_pendant_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hUni : G.IsUnicyclic) (hdiam : G.diam = 3)
    (hpend : ∃ v : V, G.IsPendant v) :
    G.IsGroupVertexMagic ↔
      ∃ p₁ p₂ p₃ : ℕ, Odd p₁ ∧ Odd p₂ ∧ Odd p₃ ∧ Nonempty (G ≃g unicyclicG1 p₁ p₂ p₃) := by
  refine ⟨fun hMagic ↦ ?_, fun ⟨p₁, p₂, p₃, ho₁, ho₂, ho₃, ⟨e⟩⟩ ↦ ?_⟩
  · rcases unicyclic_zmod_two_diam_le_four_dichotomy hUni (by omega)
        (hMagic.isVertexMagic (ZMod 2)) with ⟨k, hk3, ⟨e⟩⟩ | hSun | ⟨hdiam4, _⟩
    · obtain ⟨v, hv⟩ := hpend
      exact False.elim (cycleGraph_not_isPendant hk3 (e v) ((e.isPendant_iff v).mpr hv))
    · obtain ⟨k, count, hk3, hpos, ⟨e⟩⟩ := isGeneralizedSun_iff_exists_iso_attachPendants.mp hSun
      have hodd : ∀ i : Fin k, Odd (count i) :=
        (attachPendants_cycleGraph_isGroupVertexMagic_iff hk3 count hpos).mp
          (e.isGroupVertexMagic_iff.mp hMagic)
      have hall_pos : ∀ i : Fin k, 1 ≤ count i := fun i ↦ by obtain ⟨r, hr⟩ := hodd i; omega
      have hdk : k / 2 + 2 = 3 := by
        rw [← diam_attachPendants_cycleGraph_of_forall_pos hk3 hall_pos, iso_diam_eq e, hdiam]
      have hk_eq : k = 3 := by omega
      subst hk_eq
      have hc_eq : count = ![count 0, count 1, count 2] := by ext i; fin_cases i <;> rfl
      exact ⟨count 0, count 1, count 2, hodd 0, hodd 1, hodd 2,
        ⟨e.trans (attachPendantsCongr (Iso.refl (G := cycleGraph 3)) fun w ↦ congrFun hc_eq w)⟩⟩
    · omega
  · have hp₁ : 0 < p₁ := by obtain ⟨r, hr⟩ := ho₁; omega
    have hall : ∀ i : Fin 3, Odd (![p₁, p₂, p₃] i) := fun i ↦ by fin_cases i <;> assumption
    exact e.isGroupVertexMagic_iff.mpr
      ((attachPendants_cycleGraph_isGroupVertexMagic_iff (by omega) ![p₁, p₂, p₃] ⟨0, hp₁⟩).mpr
        hall)

/-- Complete characterization of group vertex magic unicyclic graphs of diameter `3`: `G` is group
vertex magic if and only if `G` is isomorphic to `cycleGraph 6`, `cycleGraph 7`, or
`unicyclicG1 p₁ p₂ p₃` with `p₁, p₂, p₃` all odd. -/
theorem thm_3_3_unicyclic_diam_three_isGroupVertexMagic_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hUni : G.IsUnicyclic) (hdiam : G.diam = 3) :
    G.IsGroupVertexMagic ↔
      Nonempty (G ≃g cycleGraph 6) ∨ Nonempty (G ≃g cycleGraph 7) ∨
        ∃ p₁ p₂ p₃ : ℕ, Odd p₁ ∧ Odd p₂ ∧ Odd p₃ ∧ Nonempty (G ≃g unicyclicG1 p₁ p₂ p₃) := by
  by_cases hpend : ∃ v : V, G.IsPendant v
  · rw [thm_3_3_unicyclic_diam_three_with_pendant_iff hUni hdiam hpend]
    obtain ⟨v, hv⟩ := hpend
    refine ⟨fun h ↦ Or.inr (Or.inr h), fun h ↦ ?_⟩
    rcases h with h6 | h7 | hG1
    · obtain ⟨e⟩ := h6
      exact False.elim (cycleGraph_not_isPendant (by omega) (e v) ((e.isPendant_iff v).mpr hv))
    · obtain ⟨e⟩ := h7
      exact False.elim (cycleGraph_not_isPendant (by omega) (e v) ((e.isPendant_iff v).mpr hv))
    · exact hG1
  · push Not at hpend
    obtain ⟨k, hk3, ⟨e⟩⟩ := isUnicyclic_and_forall_not_isPendant_iff_iso_cycleGraph.mp
      ⟨hUni, hpend⟩
    have hdk : k / 2 = 3 := by rw [← diam_cycleGraph hk3, iso_diam_eq e, hdiam]
    rcases (by omega : k = 6 ∨ k = 7) with rfl | rfl
    · exact ⟨fun _ ↦ Or.inl ⟨e⟩,
        fun _ ↦ e.isGroupVertexMagic_iff.mpr (isGroupVertexMagic_cycleGraph (by omega))⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inl ⟨e⟩),
        fun _ ↦ e.isGroupVertexMagic_iff.mpr (isGroupVertexMagic_cycleGraph (by omega))⟩

end DiamThree

end Papers.arxiv_2303_04588
