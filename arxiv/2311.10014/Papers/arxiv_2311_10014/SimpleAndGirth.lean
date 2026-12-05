/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, Elad Tzalik, "On the Number
   of Shortest Paths in Graphs", arXiv:2311.10014, https://arxiv.org/abs/2311.10014. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10014.EntropyBound

/-!
# Simple Graphs, Biclique Blowups, and Extremal Shortest-Path Bounds

This module formalizes the simple-graph bounds (`main.tex:175`), even and odd biclique blowups
(`main.tex:177-179` and Footnote 2), and the extremal simple-graph maximum function
(`main.tex:181-183`) from `arXiv:2311.10014` (*On the Number of Shortest Paths in Graphs* by Itai
Benjamini and Elad Tzalik), under standard Lean axioms. (The large-girth section `main.tex:191`
lives in `Papers.arxiv_2311_10014.LargeGirth`.)

## Main declarations

* `counting_shortest_paths_simple_dist_one`, `counting_shortest_paths_simple_dist_two`,
  `counting_shortest_paths_simple_ge_three` (and `*_ofSimpleGraph_*`): sharpened simple-graph
  bounds at distances `1`, `2`, and `≥ 3`.
* `bicliqueBlowupEven`, `shortestPathCount_bicliqueBlowupEven_antipodal`,
  `exists_bicliqueBlowupEven_gt_claimed_count`: even-`Δ` `C_{2t}` biclique blowup and exact
  `2 * k ^ (t - 1)` antipodal shortest-path count.
* `bicliqueBlowupOdd`, `shortestPathCount_bicliqueBlowupOdd_antipodal`,
  `exists_bicliqueBlowupOdd_gt_claimed_count`, `bicliqueBlowupOdd_lt_claimed_count_eight`:
  odd-`Δ` blowup, exact antipodal shortest-path formula, and Footnote 2 counterexamples.
* `simpleGraphMaxShortestPaths`, `simpleGraphMaxShortestPaths_ge_three_le`,
  `two_mul_pow_le_simpleGraphMaxShortestPaths_even`, `pow_le_simpleGraphMaxShortestPaths_odd`:
  extremal simple-graph maximum shortest-path count and bounds.
-/

public section

namespace Papers.arxiv_2311_10014

open scoped BigOperators
open Graph Set
universe u v

/-! ### Simple Graph Upper Bounds -/
section SimpleGraphUpperBounds

local instance instSimpleOfSimpleGraph {α : Type u} (S : SimpleGraph α) :
    (Graph.ofSimpleGraph S).Simple where
  not_isLoopAt _ x h := by
    rw [← Graph.isLink_self_iff] at h; exact S.loopless.irrefl x (S.mem_edgeSet.mp (h.1 ▸ h.2))
  eq_of_isLink _ _ _ _ he hf := he.1.trans hf.1.symm

/-- Extended degree in `Graph.ofSimpleGraph S` equals `(S.neighborSet v).encard`. -/
theorem eDegree_ofSimpleGraph_eq {α : Type u} (S : SimpleGraph α) (v : α) :
    (Graph.ofSimpleGraph S).eDegree v = (S.neighborSet v).encard := by
  rw [Graph.eDegree_eq_encard_incidenceSet, Graph.incidenceSet_ofSimpleGraph]
  have himg : (fun w : α ↦ s(v, w)) '' S.neighborSet v = S.incidenceSet v := by
    ext e; simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
    refine ⟨fun ⟨w, hvw, he⟩ ↦ he ▸ ⟨S.mem_edgeSet.mpr hvw, Sym2.mem_mk_left v w⟩,
      fun ⟨he, hv⟩ ↦ ?_⟩
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv; exact ⟨w, S.mem_edgeSet.mp he, rfl⟩
  have hinj : Set.InjOn (fun w : α ↦ s(v, w)) (S.neighborSet v) := fun w₁ _ w₂ _ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩; exacts [h2, h2.trans h1]
  rw [← himg, hinj.encard_image]

/-- Reachability in `Graph.ofSimpleGraph S` agrees with `S.Reachable`. -/
theorem reachable_ofSimpleGraph_iff {α : Type u} (S : SimpleGraph α) {x y : α} :
    (Graph.ofSimpleGraph S).Reachable x y ↔ S.Reachable x y := by
  rw [← Graph.edist_ne_top_iff_reachable, Graph.edist_ofSimpleGraph,
    SimpleGraph.edist_ne_top_iff_reachable]

private lemma ncard_le_one_of_subsingleton {γ : Type*} {A : Set γ} (h : A.Subsingleton) :
    A.ncard ≤ 1 := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · rw [show A = {a} from Set.ext fun b ↦ ⟨fun hb ↦ h hb ha, fun hb ↦ hb ▸ ha⟩, Set.ncard_singleton]
private lemma mul_le_pred_of_le_one {a b Δ : ℕ} (ha : a ≤ 1) (h : a + b ≤ Δ) : a * b ≤ Δ - 1 := by
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl; · simp
  simp; omega

/-- Local finiteness and endpoint toward-degree bounds derived from
`∀ v ∈ V(G), G.eDegree v ≤ Δ`. -/
theorem endpoint_and_degree_bounds {α : Type u} {β : Type v} (G : Graph α β) (Δ : ℕ)
    (hdeg : ∀ v ∈ V(G), G.eDegree v ≤ (Δ : ℕ∞)) {x y : α} (hr : G.Reachable x y) :
    (∀ v ∈ V(G), (G.incidenceSet v).Finite) ∧ (∀ v ∈ V(G), G.degree v ≤ Δ) ∧
      towardDegree G y x ≤ Δ ∧ towardDegree G x y ≤ Δ := by
  have hfin : ∀ v ∈ V(G), (G.incidenceSet v).Finite := fun v hv ↦
    (Graph.finite_incidenceSet_iff_eDegree_lt_top G v).mpr
      (lt_of_le_of_lt (hdeg v hv) (ENat.natCast_lt_top Δ))
  have hdeg_le : ∀ v ∈ V(G), G.degree v ≤ Δ := fun v hv ↦
    Nat.cast_le.mp ((Graph.cast_degree_eq (hfin v hv)).trans_le (hdeg v hv))
  refine ⟨hfin, hdeg_le,
    le_add_self.trans ((towardDegree_add_towardDegree_le hr
      (by rw [Graph.edist_self hr.left_mem, zero_add]) (hfin x hr.left_mem)).trans
      (hdeg_le x hr.left_mem)),
    le_self_add.trans ((towardDegree_add_towardDegree_le hr
      (by rw [Graph.edist_self hr.right_mem, add_zero]) (hfin y hr.right_mem)).trans
      (hdeg_le y hr.right_mem))⟩

private lemma real_le_of_sq_le_mul_pow (N Δ A B eA eB : ℕ)
    (hsq : N ^ 2 ≤ Δ ^ 2 * A ^ eA * B ^ eB) :
    (N : ℝ) ≤ (Δ : ℝ) * (A : ℝ) ^ ((eA : ℝ) / 2) * (B : ℝ) ^ ((eB : ℝ) / 2) := by
  have hsq_r : (N : ℝ) ^ 2 ≤ (Δ : ℝ) ^ 2 * (A : ℝ) ^ eA * (B : ℝ) ^ eB := by exact_mod_cast hsq
  set R : ℝ := (Δ : ℝ) * (A : ℝ) ^ ((eA : ℝ) / 2) * (B : ℝ) ^ ((eB : ℝ) / 2)
  have hR_sq : R ^ 2 = (Δ : ℝ) ^ 2 * (A : ℝ) ^ eA * (B : ℝ) ^ eB := by
    dsimp only [R]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((A : ℝ) ^ _) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_natCast ((B : ℝ) ^ _) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
      show (eA : ℝ) / 2 * (2 : ℕ) = (eA : ℝ) by push_cast; ring,
      show (eB : ℝ) / 2 * (2 : ℕ) = (eB : ℝ) by push_cast; ring,
      Real.rpow_natCast, Real.rpow_natCast]
  have hR_nn : 0 ≤ R := mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  nlinarith [sq_nonneg ((N : ℝ) - R), hsq_r, hR_sq]

/-- Converts a squared upper bound on `shortestPathCount G x y` into a real power bound. -/
theorem shortestPathCount_real_le_of_sq_le {α : Type u} {β : Type v} (G : Graph α β) (x y : α)
    (Δ A B eA eB : ℕ) (hsq : shortestPathCount G x y ^ 2 ≤ Δ ^ 2 * A ^ eA * B ^ eB) :
    (shortestPathCount G x y : ℝ) ≤
      (Δ : ℝ) * (A : ℝ) ^ ((eA : ℝ) / 2) * (B : ℝ) ^ ((eB : ℝ) / 2) :=
  real_le_of_sq_le_mul_pow _ Δ A B eA eB hsq
private lemma walkEdge_eq_of_simple {α : Type u} {β : Type v} {G : Graph α β} [G.Simple]
    {x y : α} {p q : G.Walk x y} {i : Fin p.length} {j : Fin q.length}
    (h1 : walkVertex p i.castSucc = walkVertex q j.castSucc)
    (h2 : walkVertex p i.succ = walkVertex q j.succ) : walkEdge p i = walkEdge q j :=
  (h1 ▸ h2 ▸ isLink_walkEdge p i).eq (isLink_walkEdge q j)

/-- In a simple multigraph, a vertex `v` at distance `1` from `x` has `deg_x(v) ≤ 1`. -/
theorem towardDegree_le_one_of_dist_one_simple {α : Type u} {β : Type v} (G : Graph α β)
    [G.Simple] {x v : α} (hr : G.Reachable x v) (hd : G.dist x v = 1) :
    towardDegree G x v ≤ 1 := by
  rw [towardDegree_def]; refine ncard_le_one_of_subsingleton fun e₁ he₁ e₂ he₂ ↦ ?_
  obtain ⟨w₁, hl₁, hlt₁⟩ := mem_towardEdgeSet_iff.mp he₁
  obtain ⟨w₂, hl₂, hlt₂⟩ := mem_towardEdgeSet_iff.mp he₂
  have hedv : G.edist x v = 1 := by rw [← hr.coe_dist_eq_edist, hd, Nat.cast_one]
  rw [hedv] at hlt₁ hlt₂
  have hxw₁ : w₁ = x := ((Graph.edist_eq_zero_iff).mp (Order.lt_one_iff.mp hlt₁)).1.symm
  have hxw₂ : w₂ = x := ((Graph.edist_eq_zero_iff).mp (Order.lt_one_iff.mp hlt₂)).1.symm
  subst hxw₁ hxw₂; exact hl₁.eq hl₂
/-- In a simple multigraph, any reachable pair `x, y` at distance `1` has `1` shortest walk. -/
theorem counting_shortest_paths_simple_dist_one {α : Type u} {β : Type v} (G : Graph α β)
    [G.Simple] {x y : α} (hr : G.Reachable x y) (hd : G.dist x y = 1) :
    shortestPathCount G x y = 1 := by
  obtain ⟨p₀, hp₀⟩ := hr.exists_isGeodesic
  have hset : shortestPathSet G x y = {p₀} := Set.ext fun p ↦ by
    rw [mem_shortestPathSet_iff, Set.mem_singleton_iff]
    refine ⟨fun hp ↦ isGeodesic_eq_of_walkEdge_eq hp hp₀ fun i ↦ ?_, fun h ↦ h ▸ hp₀⟩
    have hi0 : i.1 = 0 := by omega
    exact walkEdge_eq_of_simple
      (by simp [show (i.cast hp.length_eq_dist.symm).castSucc = 0 by ext; simp [hi0],
        show (i.cast hp₀.length_eq_dist.symm).castSucc = 0 by ext; simp [hi0]])
      (by simp [show (i.cast hp.length_eq_dist.symm).succ = Fin.last p.length by
          ext; simp [hi0, hp.length_eq_dist, hd],
        show (i.cast hp₀.length_eq_dist.symm).succ = Fin.last p₀.length by
          ext; simp [hi0, hp₀.length_eq_dist, hd]])
  rw [shortestPathCount_def, hset, Set.ncard_singleton]
/-- Distinct geodesic walks of length `2` in a simple multigraph have distinct midpoints. -/
theorem midpoint_injective_of_dist_two_simple {α : Type u} {β : Type v} (G : Graph α β)
    [G.Simple] {x y : α} (hd : G.dist x y = 2) {p q : G.Walk x y}
    (hp : p.IsGeodesic) (hq : q.IsGeodesic)
    (hmid : walkVertex p ⟨1, by rw [hp.length_eq_dist]; omega⟩ =
      walkVertex q ⟨1, by rw [hq.length_eq_dist]; omega⟩) : p = q := by
  refine isGeodesic_eq_of_walkEdge_eq hp hq fun i ↦ ?_
  rcases (show i.1 = 0 ∨ i.1 = 1 by omega) with hi | hi
  · exact walkEdge_eq_of_simple
      (by simp [show (i.cast hp.length_eq_dist.symm).castSucc = 0 by ext; simp [hi],
        show (i.cast hq.length_eq_dist.symm).castSucc = 0 by ext; simp [hi]])
      (by rw [show (i.cast hp.length_eq_dist.symm).succ = ⟨1, by rw [hp.length_eq_dist]; omega⟩ by
          ext; simp [hi],
        show (i.cast hq.length_eq_dist.symm).succ = ⟨1, by rw [hq.length_eq_dist]; omega⟩ by
          ext; simp [hi], hmid])
  · exact walkEdge_eq_of_simple
      (by rw [show (i.cast hp.length_eq_dist.symm).castSucc = ⟨1, by rw [hp.length_eq_dist]; omega⟩
          by ext; simp [hi],
        show (i.cast hq.length_eq_dist.symm).castSucc = ⟨1, by rw [hq.length_eq_dist]; omega⟩
          by ext; simp [hi], hmid])
      (by simp [show (i.cast hp.length_eq_dist.symm).succ = Fin.last p.length by
          ext; simp [hi, hp.length_eq_dist, hd],
        show (i.cast hq.length_eq_dist.symm).succ = Fin.last q.length by
          ext; simp [hi, hq.length_eq_dist, hd]])
/-- In a simple multigraph of max degree `≤ Δ`, vertices at distance `2` have `≤ Δ` geodesics. -/
theorem counting_shortest_paths_simple_dist_two {α : Type u} {β : Type v} (G : Graph α β)
    [G.Simple] (Δ : ℕ) (hdeg : ∀ v ∈ V(G), G.eDegree v ≤ (Δ : ℕ∞)) {x y : α}
    (hr : G.Reachable x y) (hd : G.dist x y = 2) : shortestPathCount G x y ≤ Δ := by
  obtain ⟨hfin, _, hd₀, hdₜ⟩ := endpoint_and_degree_bounds G Δ hdeg hr
  have hsq := counting_shortest_paths_of_layer_prod_le G x y hr (by omega) hfin Δ Δ
    (fun _ ↦ 1) hd₀ hdₜ fun i p hp ↦ by
      intro v; have hi0 : i.1 = 0 := by omega
      have hdx : G.dist x v = 1 := by
        simpa [v, hi0] using dist_left_walkVertex_of_isGeodesic hp
          ⟨i.1 + 1, by rw [hp.length_eq_dist]; omega⟩
      have hdy : G.dist y v = 1 := by
        rw [Graph.dist_comm]; simpa [v, hi0, hp.length_eq_dist, hd] using
          dist_walkVertex_right_of_isGeodesic hp ⟨i.1 + 1, by rw [hp.length_eq_dist]; omega⟩
      exact Nat.mul_le_mul
        (towardDegree_le_one_of_dist_one_simple G
          (isGeodesic_walkTake hp ⟨i.1 + 1, by rw [hp.length_eq_dist]; omega⟩).reachable hdx)
        (towardDegree_le_one_of_dist_one_simple G
          (isGeodesic_walkDrop hp ⟨i.1 + 1, by rw [hp.length_eq_dist]; omega⟩).reachable.symm hdy)
  simp only [Finset.prod_const_one, mul_one, ← sq] at hsq; nlinarith
/-- Squared upper bound on shortest-path counts in a simple multigraph for distance `t ≥ 3`. -/
theorem counting_shortest_paths_simple_ge_three_sq {α : Type u} {β : Type v} (G : Graph α β)
    [G.Simple] (Δ : ℕ) (hdeg : ∀ v ∈ V(G), G.eDegree v ≤ (Δ : ℕ∞)) {x y : α}
    (hr : G.Reachable x y) (hd : 3 ≤ G.dist x y) :
    shortestPathCount G x y ^ 2 ≤ Δ ^ 2 * (Δ - 1) ^ 2 * (floorCeilProd Δ) ^ (G.dist x y - 3) := by
  obtain ⟨hfin, hdeg_le, hd₀, hdₜ⟩ := endpoint_and_degree_bounds G Δ hdeg hr
  let t := G.dist x y
  let M : Fin (t - 1) → ℕ := fun i ↦ if i.1 = 0 ∨ i.1 = t - 2 then Δ - 1 else floorCeilProd Δ
  have hM : ∀ (i : Fin (t - 1)) (p : G.Walk x y) (hp : p.IsGeodesic),
      let v := walkVertex p ⟨i.1 + 1, by rw [hp.length_eq_dist]; omega⟩
      towardDegree G x v * towardDegree G y v ≤ M i := fun i p hp ↦ by
    intro v; have hv : v ∈ V(G) := walkVertex_mem_vertexSet p hr.left_mem _
    have hsum : towardDegree G x v + towardDegree G y v ≤ Δ :=
      (towardDegree_add_towardDegree_le hr
        (edist_walkVertex_add_of_isGeodesic hp ⟨i.1 + 1, by rw [hp.length_eq_dist]; omega⟩)
        (hfin v hv)).trans (hdeg_le v hv)
    dsimp only [M]; split_ifs with h_end
    · rcases h_end with hi0 | hit
      · have hdx : G.dist x v = 1 := by
          simpa [v, hi0] using dist_left_walkVertex_of_isGeodesic hp
            ⟨i.1 + 1, by rw [hp.length_eq_dist]; omega⟩
        exact mul_le_pred_of_le_one (towardDegree_le_one_of_dist_one_simple G
          (isGeodesic_walkTake hp ⟨i.1 + 1, by rw [hp.length_eq_dist]; omega⟩).reachable hdx) hsum
      · have hdy : G.dist y v = 1 := by
          rw [Graph.dist_comm]
          simpa [v, show p.length - (i.1 + 1) = 1 by rw [hp.length_eq_dist]; omega] using
            dist_walkVertex_right_of_isGeodesic hp ⟨i.1 + 1, by rw [hp.length_eq_dist]; omega⟩
        exact (Nat.mul_comm _ _).trans_le (mul_le_pred_of_le_one
          (towardDegree_le_one_of_dist_one_simple G
            (isGeodesic_walkDrop hp ⟨i.1 + 1, by rw [hp.length_eq_dist]; omega⟩).reachable.symm hdy)
          (by omega))
    · exact mul_le_floorCeilProd hsum
  have hbound := counting_shortest_paths_of_layer_prod_le G x y hr (by omega) hfin Δ Δ M hd₀ hdₜ hM
  have hprod : (∏ i : Fin (t - 1), M i) = (Δ - 1) ^ 2 * (floorCeilProd Δ) ^ (t - 3) := by
    classical
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    set S_end := Finset.univ.filter (fun i : Fin (t - 1) ↦ i.1 = 0 ∨ i.1 = t - 2)
    have hcard_end : S_end.card = 2 := by
      have hS : S_end = {⟨0, by omega⟩, ⟨t - 2, by omega⟩} := by ext j; simp [S_end, Fin.ext_iff]
      rw [hS, Finset.card_pair (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (t - 1)))) (fun i : Fin (t - 1) ↦ i.1 = 0 ∨ i.1 = t - 2)
    change S_end.card + _ = _ at hadd; rw [hcard_end, Finset.card_univ, Fintype.card_fin] at hadd
    rw [hcard_end, show (Finset.univ.filter
      (fun i : Fin (t - 1) ↦ ¬ (i.1 = 0 ∨ i.1 = t - 2))).card = t - 3 by omega]
  rw [hprod] at hbound; simpa only [sq, mul_assoc, t] using hbound
/-- Real-valued sharpened upper bound in a bounded-degree simple multigraph for `t ≥ 3`. -/
theorem counting_shortest_paths_simple_ge_three {α : Type u} {β : Type v} (G : Graph α β)
    [G.Simple] (Δ : ℕ) (hdeg : ∀ v ∈ V(G), G.eDegree v ≤ (Δ : ℕ∞)) {x y : α}
    (hr : G.Reachable x y) (hd : 3 ≤ G.dist x y) :
    (shortestPathCount G x y : ℝ) ≤
      (Δ : ℝ) * ((Δ - 1 : ℕ) : ℝ) * (floorCeilProd Δ : ℝ) ^ (((G.dist x y : ℝ) - 3) / 2) := by
  have h := shortestPathCount_real_le_of_sq_le G x y Δ (Δ - 1) (floorCeilProd Δ) 2 (G.dist x y - 3)
    (counting_shortest_paths_simple_ge_three_sq G Δ hdeg hr hd)
  rwa [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Nat.cast_sub hd] at h
/-- `SimpleGraph` specialization at distance `1`: `n_S(x, y) = 1`. -/
theorem counting_shortest_paths_ofSimpleGraph_dist_one {α : Type u} (S : SimpleGraph α)
    {x y : α} (hr : S.Reachable x y) (hd : S.dist x y = 1) :
    shortestPathCount (Graph.ofSimpleGraph S) x y = 1 :=
  counting_shortest_paths_simple_dist_one (Graph.ofSimpleGraph S)
    ((reachable_ofSimpleGraph_iff S).mpr hr) ((Graph.dist_ofSimpleGraph S x y).trans hd)
/-- `SimpleGraph` specialization at distance `2`: `n_S(x, y) ≤ Δ`. -/
theorem counting_shortest_paths_ofSimpleGraph_dist_two {α : Type u} (S : SimpleGraph α) (Δ : ℕ)
    (hdeg : ∀ v, (S.neighborSet v).encard ≤ (Δ : ℕ∞)) {x y : α}
    (hr : S.Reachable x y) (hd : S.dist x y = 2) :
    shortestPathCount (Graph.ofSimpleGraph S) x y ≤ Δ :=
  counting_shortest_paths_simple_dist_two (Graph.ofSimpleGraph S) Δ
    (fun v _ ↦ (eDegree_ofSimpleGraph_eq S v).trans_le (hdeg v))
    ((reachable_ofSimpleGraph_iff S).mpr hr) ((Graph.dist_ofSimpleGraph S x y).trans hd)
/-- `SimpleGraph` squared upper bound for distance `t ≥ 3`. -/
theorem counting_shortest_paths_ofSimpleGraph_ge_three_sq {α : Type u} (S : SimpleGraph α)
    (Δ : ℕ) (hdeg : ∀ v, (S.neighborSet v).encard ≤ (Δ : ℕ∞)) {x y : α}
    (hr : S.Reachable x y) (hd : 3 ≤ S.dist x y) :
    shortestPathCount (Graph.ofSimpleGraph S) x y ^ 2 ≤
      Δ ^ 2 * (Δ - 1) ^ 2 * (floorCeilProd Δ) ^ (S.dist x y - 3) := by
  have h := counting_shortest_paths_simple_ge_three_sq (Graph.ofSimpleGraph S) Δ
    (fun v _ ↦ (eDegree_ofSimpleGraph_eq S v).trans_le (hdeg v))
    ((reachable_ofSimpleGraph_iff S).mpr hr) (by rwa [Graph.dist_ofSimpleGraph])
  rwa [Graph.dist_ofSimpleGraph] at h
/-- `SimpleGraph` real-valued upper bound for distance `t ≥ 3`. -/
theorem counting_shortest_paths_ofSimpleGraph_ge_three {α : Type u} (S : SimpleGraph α) (Δ : ℕ)
    (hdeg : ∀ v, (S.neighborSet v).encard ≤ (Δ : ℕ∞)) {x y : α}
    (hr : S.Reachable x y) (hd : 3 ≤ S.dist x y) :
    (shortestPathCount (Graph.ofSimpleGraph S) x y : ℝ) ≤
      (Δ : ℝ) * ((Δ - 1 : ℕ) : ℝ) * (floorCeilProd Δ : ℝ) ^ (((S.dist x y : ℝ) - 3) / 2) := by
  have h := counting_shortest_paths_simple_ge_three (Graph.ofSimpleGraph S) Δ
    (fun v _ ↦ (eDegree_ofSimpleGraph_eq S v).trans_le (hdeg v))
    ((reachable_ofSimpleGraph_iff S).mpr hr) (by rwa [Graph.dist_ofSimpleGraph])
  rwa [Graph.dist_ofSimpleGraph] at h
end SimpleGraphUpperBounds

/-! ### Simple-Graph Biclique Blowups -/

section BicliqueBlowups

/-- Undirected cycle adjacency on `Fin n`: distinct indices differing by `1` modulo `n`. -/
def cycAdj (n : ℕ) (i j : Fin n) : Prop :=
  i ≠ j ∧ ((i.1 + 1) % n = j.1 ∨ (j.1 + 1) % n = i.1)

/-- Definitional unfolding of `cycAdj`. -/
theorem cycAdj_def (n : ℕ) (i j : Fin n) :
    cycAdj n i j = (i ≠ j ∧ ((i.1 + 1) % n = j.1 ∨ (j.1 + 1) % n = i.1)) := (rfl)

/-- Logical characterization of `cycAdj`. -/
@[simp] theorem cycAdj_iff {n : ℕ} {i j : Fin n} :
    cycAdj n i j ↔ i ≠ j ∧ ((i.1 + 1) % n = j.1 ∨ (j.1 + 1) % n = i.1) := Iff.rfl

/-- Decidability of cycle adjacency `cycAdj n`. -/
instance instDecidableRelCycAdj (n : ℕ) : DecidableRel (cycAdj n) :=
  fun _ _ ↦ decidable_of_iff _ cycAdj_iff.symm

private lemma pred_mod_eq {n x : ℕ} (hx : x < n) :
    (x + n - 1) % n = if x = 0 then n - 1 else x - 1 := by
  split_ifs with h
  · subst h; rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · rw [show x + n - 1 = (x - 1) + n by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
private lemma mod_succ_pred {n x : ℕ} (hn : 4 ≤ n) (hx : x < n) :
    ((x + 1) % n + n - 1) % n = x ∧ ((x + n - 1) % n + 1) % n = x ∧ (x + 1) % n ≠ x ∧
      (x + n - 1) % n ≠ x ∧ (x + 1) % n ≠ (x + n - 1) % n ∧ ((x + 1) % n + 1) % n ≠ x := by
  by_cases hx0 : x = 0
  · subst hx0; simp only [zero_add]
    rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n),
      show 1 + n - 1 = n by omega, Nat.mod_self, show n - 1 + 1 = n by omega, Nat.mod_self,
      Nat.mod_eq_of_lt (by omega : 2 < n)]; omega
  · by_cases hx1 : x + 1 = n
    · rw [hx1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
        show x + n - 1 = (x - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : x - 1 < n), show x - 1 + 1 = x by omega,
        Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega : 1 < n)]; omega
    · rw [Nat.mod_eq_of_lt (by omega : x + 1 < n), show x + 1 + n - 1 = x + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hx, show x + n - 1 = (x - 1) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : x - 1 < n),
        show x - 1 + 1 = x by omega, Nat.mod_eq_of_lt hx]
      by_cases hx2 : x + 1 + 1 = n <;>
        [rw [hx2, Nat.mod_self]; rw [Nat.mod_eq_of_lt (by omega : x + 1 + 1 < n)]] <;> omega

/-- Successor vertex on the cycle `Fin (2 * t)`. -/
def cycSucc {t : ℕ} (i : Fin (2 * t)) : Fin (2 * t) :=
  ⟨(i.1 + 1) % (2 * t), Nat.mod_lt _ (by have := i.2; omega)⟩
/-- Definitional unfolding of `cycSucc`. -/
theorem cycSucc_def {t : ℕ} (i : Fin (2 * t)) :
    cycSucc i = ⟨(i.1 + 1) % (2 * t), Nat.mod_lt _ (by have := i.2; omega)⟩ := (rfl)
/-- Predecessor vertex on the cycle `Fin (2 * t)`. -/
def cycPred {t : ℕ} (i : Fin (2 * t)) : Fin (2 * t) :=
  ⟨(i.1 + 2 * t - 1) % (2 * t), Nat.mod_lt _ (by have := i.2; omega)⟩
/-- Definitional unfolding of `cycPred`. -/
theorem cycPred_def {t : ℕ} (i : Fin (2 * t)) :
    cycPred i = ⟨(i.1 + 2 * t - 1) % (2 * t), Nat.mod_lt _ (by have := i.2; omega)⟩ := (rfl)
/-- `cycSucc` is left inverse to `cycPred` on `Fin (2 * t)` for `2 ≤ t`. -/
@[simp] theorem cycSucc_cycPred {t : ℕ} (ht : 2 ≤ t) (i : Fin (2 * t)) :
    cycSucc (cycPred i) = i :=
  Fin.ext (mod_succ_pred (by omega : 4 ≤ 2 * t) i.2).2.1
/-- `cycPred` is left inverse to `cycSucc` on `Fin (2 * t)` for `2 ≤ t`. -/
@[simp] theorem cycPred_cycSucc {t : ℕ} (ht : 2 ≤ t) (i : Fin (2 * t)) :
    cycPred (cycSucc i) = i :=
  Fin.ext (mod_succ_pred (by omega : 4 ≤ 2 * t) i.2).1
/-- On `Fin (2 * t)` (`2 ≤ t`), `cycSucc i` and `cycPred i` are distinct. -/
theorem cycSucc_ne_cycPred {t : ℕ} (ht : 2 ≤ t) (i : Fin (2 * t)) : cycSucc i ≠ cycPred i :=
  fun h ↦ (mod_succ_pred (by omega : 4 ≤ 2 * t) i.2).2.2.2.2.1 (congrArg Fin.val h)
/-- In `Fin (2 * t)` (`2 ≤ t`), vertex `i` is adjacent to `j` iff
`j = cycSucc i` or `j = cycPred i`. -/
theorem cycAdj_iff_eq_cycSucc_or_cycPred {t : ℕ} (ht : 2 ≤ t) (i j : Fin (2 * t)) :
    cycAdj (2 * t) i j ↔ j = cycSucc i ∨ j = cycPred i := by
  have hi := mod_succ_pred (by omega : 4 ≤ 2 * t) i.2
  have hj := mod_succ_pred (by omega : 4 ≤ 2 * t) j.2
  simp only [cycAdj_iff, ne_eq, Fin.ext_iff, cycSucc, cycPred]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun h1 ↦ .inl h1.symm)
      (fun h2 ↦ .inr (by rw [← h2]; exact hj.1.symm)),
    fun h ↦ h.elim (fun h1 ↦ ⟨fun he ↦ hi.2.2.1 (h1.symm.trans he.symm), .inl h1.symm⟩)
      (fun h2 ↦ ⟨fun he ↦ hi.2.2.2.1 (h2.symm.trans he.symm), .inr (by rw [h2]; exact hi.2.1)⟩)⟩
/-- Degree formula in a simple graph on `Fin (2 * t) × γ` whose neighbors lie in adjacent
cycle layers `cycSucc i` and `cycPred i`. -/
theorem degree_cyc_prod_eq {t : ℕ} {γ : Type*} [Fintype γ] (ht : 2 ≤ t)
    (S : SimpleGraph (Fin (2 * t) × γ)) [DecidableRel S.Adj] (i : Fin (2 * t)) (a : γ)
    (F₁ F₂ : Finset γ)
    (hiff : ∀ j b, S.Adj (i, a) (j, b) ↔ (j = cycSucc i ∧ b ∈ F₁) ∨ (j = cycPred i ∧ b ∈ F₂)) :
    S.degree (i, a) = F₁.card + F₂.card := by
  classical
  have hmod := mod_succ_pred (by omega : 4 ≤ 2 * t) i.2
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  let S₁ : Finset (Fin (2 * t) × γ) :=
    F₁.map ⟨fun b ↦ (cycSucc i, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let S₂ : Finset (Fin (2 * t) × γ) :=
    F₂.map ⟨fun b ↦ (cycPred i, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hv1; obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hv2
    exact hmod.2.2.2.2.1 (congrArg Fin.val (Prod.mk.inj heq).1.symm)
  have hunion : Finset.univ.filter (S.Adj (i, a)) = S₁ ∪ S₂ := by
    ext ⟨j, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff j b, S₁, S₂,
      Finset.mem_union, Finset.mem_map]
    refine ⟨fun h ↦ h.elim (fun ⟨rfl, hb⟩ ↦ .inl ⟨b, hb, rfl⟩)
      (fun ⟨rfl, hb⟩ ↦ .inr ⟨b, hb, rfl⟩), ?_⟩
    rintro (⟨b', hb, heq⟩ | ⟨b', hb, heq⟩) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    · exact .inl ⟨rfl, hb⟩
    · exact .inr ⟨rfl, hb⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
/-- Constructs a `SimpleGraph.Walk` of length `m` from a sequence `f : Fin (m + 1) → V`
of pairwise adjacent consecutive vertices. -/
def walkOfFin {V : Type*} {S : SimpleGraph V} :
    ∀ (m : ℕ) (f : Fin (m + 1) → V), (∀ i : Fin m, S.Adj (f i.castSucc) (f i.succ)) →
      S.Walk (f ⟨0, Nat.zero_lt_succ m⟩) (f (Fin.last m))
  | 0, _, _ => .nil
  | m + 1, f, hadj =>
    .cons (hadj ⟨0, Nat.zero_lt_succ m⟩) (walkOfFin m (fun i ↦ f i.succ) (fun i ↦ hadj i.succ))
/-- Length of `walkOfFin m f hadj` equals `m`. -/
@[simp] theorem length_walkOfFin {V : Type*} {S : SimpleGraph V} :
    ∀ (m : ℕ) (f : Fin (m + 1) → V) (hadj : ∀ i : Fin m, S.Adj (f i.castSucc) (f i.succ)),
      (walkOfFin m f hadj).length = m
  | 0, _, _ => rfl
  | m + 1, _, hadj => by
    rw [walkOfFin, SimpleGraph.Walk.length_cons, length_walkOfFin m _ (fun i ↦ hadj i.succ)]
/-- The `j`-th vertex of `walkOfFin m f hadj` is `f j`. -/
@[simp] theorem getVert_walkOfFin {V : Type*} {S : SimpleGraph V} :
    ∀ (m : ℕ) (f : Fin (m + 1) → V) (hadj : ∀ i : Fin m, S.Adj (f i.castSucc) (f i.succ))
      (j : Fin (m + 1)), (walkOfFin m f hadj).getVert j.1 = f j
  | 0, f, _, j => by rw [show j = ⟨0, Nat.zero_lt_succ 0⟩ from Fin.ext (by omega)]; rfl
  | m + 1, f, hadj, j => Fin.cases rfl (fun i ↦ by
      rw [walkOfFin, Fin.val_succ, SimpleGraph.Walk.getVert_cons_succ]
      exact getVert_walkOfFin m (fun i ↦ f i.succ) (fun i ↦ hadj i.succ) i) j
/-- Cycle distance from `0` in `C_{2t}`: `min i (2 * t - i)`. -/
def cycDist {t : ℕ} (i : Fin (2 * t)) : ℕ := min i.1 (2 * t - i.1)
/-- Definitional unfolding of `cycDist`. -/
theorem cycDist_def {t : ℕ} (i : Fin (2 * t)) : cycDist i = min i.1 (2 * t - i.1) := (rfl)
/-- Any walk in a simple graph on `Fin (2 * t) × V_f` projecting to `C_{2t}` changes `cycDist`
by at most the walk length. -/
theorem cycDist_le_walk_length {t : ℕ} {V_f : Type*} {S : SimpleGraph (Fin (2 * t) × V_f)}
    (hproj : ∀ ⦃u v⦄, S.Adj u v → cycAdj (2 * t) u.1 v.1)
    {u v : Fin (2 * t) × V_f} (p : S.Walk u v) : cycDist v.1 ≤ cycDist u.1 + p.length := by
  have hstep : ∀ {a b : Fin (2 * t)}, (a.1 + 1) % (2 * t) = b.1 →
      cycDist b ≤ cycDist a + 1 ∧ cycDist a ≤ cycDist b + 1 := fun {a b} hab ↦ by
    have ha := a.2; have hb := b.2; dsimp only [cycDist]
    by_cases ha1 : a.1 + 1 < 2 * t <;>
      [rw [Nat.mod_eq_of_lt ha1] at hab;
        rw [show a.1 + 1 = 2 * t by omega, Nat.mod_self] at hab] <;> omega
  induction p with
  | nil => simp
  | cons hadj _ ih =>
    have hs := (hproj hadj).2.elim (fun h ↦ (hstep h).1) (fun h ↦ (hstep h).2)
    simp only [SimpleGraph.Walk.length_cons]; omega
private lemma reachable_and_dist_eq_of_cycDist {t : ℕ} {V_f : Type*}
    {S : SimpleGraph (Fin (2 * t) × V_f)} (ht : 1 ≤ t)
    (hproj : ∀ ⦃u v⦄, S.Adj u v → cycAdj (2 * t) u.1 v.1)
    {a₀ b₀ : V_f} (p₀ : S.Walk (⟨0, by omega⟩, a₀) (⟨t, by omega⟩, b₀)) (hp₀ : p₀.length = t) :
    S.Reachable (⟨0, by omega⟩, a₀) (⟨t, by omega⟩, b₀) ∧
      S.dist (⟨0, by omega⟩, a₀) (⟨t, by omega⟩, b₀) = t := by
  have hr : S.Reachable (⟨0, by omega⟩, a₀) (⟨t, by omega⟩, b₀) := ⟨p₀⟩
  refine ⟨hr, le_antisymm ((SimpleGraph.dist_le p₀).trans_eq hp₀) ?_⟩
  obtain ⟨q, _, hq⟩ := hr.exists_path_of_dist
  have hcd := cycDist_le_walk_length hproj q
  have hc0 : cycDist (⟨0, by omega⟩ : Fin (2 * t)) = 0 := by simp [cycDist]
  have hct : cycDist (⟨t, by omega⟩ : Fin (2 * t)) = t := by dsimp [cycDist]; omega
  rw [hc0, hct, zero_add, hq] at hcd; exact hcd
private lemma finite_geodesic_walks_of_isRegularOfDegree {V : Type*} [Fintype V]
    (S : SimpleGraph V) [DecidableRel S.Adj] {d : ℕ} (hreg : S.IsRegularOfDegree d)
    (x y : V) (t : ℕ) (hdist : S.dist x y = t) : ({p : S.Walk x y | p.length = t}).Finite := by
  have h1 := Graph.Walk.finite_isGeodesic_of_eDegree_le (Graph.ofSimpleGraph S) d (fun v _ ↦ by
    rw [eDegree_ofSimpleGraph_eq, ← hreg v, SimpleGraph.degree, ← Set.ncard_coe_finset,
      SimpleGraph.coe_neighborFinset, Set.Finite.cast_ncard_eq (Set.toFinite _)]) x y
  refine Set.Finite.of_finite_image (f := SimpleGraph.Walk.toGraph) (h1.subset ?_)
    (fun p _ q _ hpq ↦ by
      have := congrArg Graph.Walk.toSimpleGraph hpq
      rwa [_root_.SimpleGraph.Walk.toSimpleGraph_toGraph,
        _root_.SimpleGraph.Walk.toSimpleGraph_toGraph] at this)
  rintro _ ⟨p, hp, rfl⟩; exact (Graph.Walk.isGeodesic_toGraph_iff p).mpr (hp.trans hdist.symm)
/-- An injection from a finite type `ι` into walks of length `S.dist x y` on a regular finite
simple graph yields `Fintype.card ι ≤ shortestPathCount (Graph.ofSimpleGraph S) x y`. -/
theorem le_shortestPathCount_of_injective_walks {V ι : Type*} [Fintype V] [Fintype ι]
    (S : SimpleGraph V) [DecidableRel S.Adj] {d : ℕ} (hreg : S.IsRegularOfDegree d)
    {x y : V} {t : ℕ} (hdist : S.dist x y = t)
    (emb : ι → S.Walk x y) (hinj : Function.Injective emb) (hlen : ∀ c, (emb c).length = t) :
    Fintype.card ι ≤ shortestPathCount (Graph.ofSimpleGraph S) x y := by
  rw [shortestPathCount_ofSimpleGraph, hdist]
  have hcard : (Set.univ : Set ι).ncard = Fintype.card ι := by simp
  rw [← hcard, ← hinj.injOn.ncard_image]
  refine Set.ncard_le_ncard ?_ (finite_geodesic_walks_of_isRegularOfDegree S hreg x y t hdist)
  rintro _ ⟨c, _, rfl⟩; exact hlen c

/-- Even-degree blowup of `C_{2t}` replacing each edge by `K_{k, k}`. -/
def bicliqueBlowupEven (t k : ℕ) : SimpleGraph (Fin (2 * t) × Fin k) where
  Adj u v := cycAdj (2 * t) u.1 v.1
  symm := ⟨fun _ _ h ↦ cycAdj_iff.mpr ⟨(cycAdj_iff.mp h).1.symm, (cycAdj_iff.mp h).2.symm⟩⟩
  loopless := ⟨fun _ h ↦ (cycAdj_iff.mp h).1 rfl⟩
/-- Definitional unfolding of `bicliqueBlowupEven`. -/
theorem bicliqueBlowupEven_def (t k : ℕ) :
    bicliqueBlowupEven t k = {
      Adj := fun u v ↦ cycAdj (2 * t) u.1 v.1,
      symm := ⟨fun _ _ h ↦ cycAdj_iff.mpr ⟨(cycAdj_iff.mp h).1.symm, (cycAdj_iff.mp h).2.symm⟩⟩,
      loopless := ⟨fun _ h ↦ (cycAdj_iff.mp h).1 rfl⟩ } := (rfl)
/-- Adjacency in `bicliqueBlowupEven t k`. -/
@[simp] theorem bicliqueBlowupEven_adj {t k : ℕ} {u v : Fin (2 * t) × Fin k} :
    (bicliqueBlowupEven t k).Adj u v ↔ cycAdj (2 * t) u.1 v.1 := Iff.rfl
/-- Decidability of adjacency in `bicliqueBlowupEven t k`. -/
instance instDecidableRelBicliqueBlowupEven (t k : ℕ) :
    DecidableRel (bicliqueBlowupEven t k).Adj :=
  fun _ _ ↦ decidable_of_iff _ bicliqueBlowupEven_adj.symm
/-- For `2 ≤ t`, `bicliqueBlowupEven t k` is `(2 * k)`-regular. -/
theorem bicliqueBlowupEven_isRegularOfDegree {t k : ℕ} (ht : 2 ≤ t) :
    (bicliqueBlowupEven t k).IsRegularOfDegree (2 * k) := fun ⟨i, a⟩ ↦ by
  rw [degree_cyc_prod_eq ht (bicliqueBlowupEven t k) i a Finset.univ Finset.univ
    (fun j b ↦ by simp only [bicliqueBlowupEven_adj, cycAdj_iff_eq_cycSucc_or_cycPred ht,
      Finset.mem_univ, and_true]), Finset.card_univ, Fintype.card_fin]; omega

private def blowupBranchSeq (t k : ℕ) (ht : 1 ≤ t) (hk : 1 ≤ k) (fwd : Bool)
    (a : Fin (t - 1) → Fin k) (j : Fin (t + 1)) : Fin (2 * t) × Fin k :=
  (⟨if fwd then j.1 else (2 * t - j.1) % (2 * t), by
      have hj := j.2; cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact Nat.mod_lt _ (by omega)
      · omega⟩,
    if h : j.1 = 0 ∨ j.1 = t then ⟨0, hk⟩ else a ⟨j.1 - 1, by have := j.2; omega⟩)
private lemma blowupBranchSeq_adj {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) (fwd : Bool)
    (h_bwd_t : fwd = false → 2 ≤ t) (a : Fin (t - 1) → Fin k) (i : Fin t) :
    (bicliqueBlowupEven t k).Adj
      (blowupBranchSeq t k ht hk fwd a i.castSucc) (blowupBranchSeq t k ht hk fwd a i.succ) := by
  have hi := i.2; cases fwd
  · have ht2 := h_bwd_t rfl; rw [bicliqueBlowupEven_adj, cycAdj_iff]
    simp only [blowupBranchSeq, Bool.false_eq_true, ↓reduceIte, Fin.val_castSucc, Fin.val_succ,
      ne_eq, Fin.ext_iff]
    refine ⟨fun hv ↦ ?_, Or.inr ?_⟩
    · by_cases hi0 : i.1 = 0
      · simp only [hi0, Nat.sub_zero, Nat.mod_self, zero_add] at hv
        rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · by_cases hi0 : i.1 = 0
      · simp only [hi0, Nat.sub_zero, Nat.mod_self, zero_add]
        rw [Nat.mod_eq_of_lt (by omega : 2 * t - 1 < 2 * t),
          show 2 * t - 1 + 1 = 2 * t by omega, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (by omega : 2 * t - (i.1 + 1) < 2 * t),
          show 2 * t - (i.1 + 1) + 1 = 2 * t - i.1 by omega,
          Nat.mod_eq_of_lt (by omega : 2 * t - i.1 < 2 * t)]
  · rw [bicliqueBlowupEven_adj, cycAdj_iff]
    simp only [blowupBranchSeq, ↓reduceIte, Fin.val_castSucc, Fin.val_succ, ne_eq, Fin.ext_iff]
    exact ⟨by omega, Or.inl (Nat.mod_eq_of_lt (by omega))⟩
/-- Antipodal vertices `(0, 0)` and `(t, 0)` in `bicliqueBlowupEven t k` have distance `t`. -/
theorem dist_bicliqueBlowupEven_antipodal {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) :
    (bicliqueBlowupEven t k).Reachable (⟨0, by omega⟩, ⟨0, hk⟩) (⟨t, by omega⟩, ⟨0, hk⟩) ∧
      (bicliqueBlowupEven t k).dist (⟨0, by omega⟩, ⟨0, hk⟩) (⟨t, by omega⟩, ⟨0, hk⟩) = t :=
  reachable_and_dist_eq_of_cycDist ht (fun _ _ h ↦ bicliqueBlowupEven_adj.mp h)
    ((walkOfFin t (blowupBranchSeq t k ht hk true (fun _ ↦ ⟨0, hk⟩))
      (blowupBranchSeq_adj ht hk true (by simp) _)).copy
      (by simp [blowupBranchSeq]) (by simp [blowupBranchSeq]))
    (by rw [SimpleGraph.Walk.length_copy, length_walkOfFin])
/-- At `t = 1`, `bicliqueBlowupEven 1 k` has `1` shortest path between `(0, 0)` and `(1, 0)`. -/
theorem shortestPathCount_bicliqueBlowupEven_dist_one {k : ℕ} (hk : 1 ≤ k) :
    shortestPathCount (Graph.ofSimpleGraph (bicliqueBlowupEven 1 k))
      ((0 : Fin 2), ⟨0, hk⟩) ((1 : Fin 2), ⟨0, hk⟩) = 1 :=
  counting_shortest_paths_ofSimpleGraph_dist_one (bicliqueBlowupEven 1 k)
    (dist_bicliqueBlowupEven_antipodal (le_refl 1) hk).1
    (dist_bicliqueBlowupEven_antipodal (le_refl 1) hk).2

private lemma cycDist_getVert_eq_of_length_eq_t {t : ℕ} {V_f : Type*}
    {S : SimpleGraph (Fin (2 * t) × V_f)} (ht : 2 ≤ t)
    (hproj : ∀ ⦃u v⦄, S.Adj u v → cycAdj (2 * t) u.1 v.1) {a₀ b₀ : V_f}
    (p : S.Walk (⟨0, by omega⟩, a₀) (⟨t, by omega⟩, b₀)) (hp : p.length = t)
    (s : ℕ) (hs : s ≤ t) : cycDist (p.getVert s).1 = s := by
  have h1 := cycDist_le_walk_length hproj (p.take s)
  have h2 := cycDist_le_walk_length hproj (p.drop s)
  have hc0 : cycDist ((⟨0, by omega⟩, a₀) : Fin (2 * t) × V_f).1 = 0 := by simp [cycDist]
  have hct : cycDist ((⟨t, by omega⟩, b₀) : Fin (2 * t) × V_f).1 = t := by
    dsimp [cycDist]; omega
  rw [hc0, zero_add, show (p.take s).length = s by simp [hp, hs]] at h1
  rw [hct, show (p.drop s).length = t - s by simp [hp]] at h2; omega
private lemma geodesic_branch_dichotomy {t : ℕ} {V_f : Type*}
    {S : SimpleGraph (Fin (2 * t) × V_f)} (ht : 2 ≤ t)
    (hproj : ∀ ⦃u v⦄, S.Adj u v → cycAdj (2 * t) u.1 v.1) {a₀ b₀ : V_f}
    (p : S.Walk (⟨0, by omega⟩, a₀) (⟨t, by omega⟩, b₀)) (hp : p.length = t) :
    (∀ s ≤ t, (p.getVert s).1.1 = s) ∨
      (∀ s ≤ t, (p.getVert s).1.1 = (2 * t - s) % (2 * t)) := by
  have hcd := cycDist_getVert_eq_of_length_eq_t ht hproj p hp
  have hc1 := hcd 1 (by omega); have hv1 := (p.getVert 1).1.2; dsimp only [cycDist] at hc1
  rcases (show (p.getVert 1).1.1 = 1 ∨ (p.getVert 1).1.1 = 2 * t - 1 by omega) with hfwd | hbwd
  · left; intro s hs; induction s with
    | zero => simp
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; exact hfwd
      have hadj := (hproj (p.adj_getVert_succ (i := m) (by rw [hp]; omega))).2
      have hcm := hcd (m + 1) hs; have hvm := (p.getVert (m + 1)).1.2; dsimp only [cycDist] at hcm
      rcases hadj with hstep | hstep
      · rw [ih (by omega), Nat.mod_eq_of_lt (by omega)] at hstep; exact hstep.symm
      · by_cases hlt : (p.getVert (m + 1)).1.1 + 1 < 2 * t
        · rw [Nat.mod_eq_of_lt hlt, ih (by omega)] at hstep; omega
        · rw [show (p.getVert (m + 1)).1.1 + 1 = 2 * t by omega, Nat.mod_self,
            ih (by omega)] at hstep; omega
  · right; intro s hs; induction s with
    | zero => simp
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; rw [hbwd, Nat.mod_eq_of_lt (by omega)]
      have ihm := ih (by omega); rw [Nat.mod_eq_of_lt (by omega)] at ihm ⊢
      have hadj := (hproj (p.adj_getVert_succ (i := m) (by rw [hp]; omega))).2
      have hcm := hcd (m + 1) hs; have hvm := (p.getVert (m + 1)).1.2; dsimp only [cycDist] at hcm
      rcases hadj with hstep | hstep
      · by_cases hm1 : m = 1
        · subst hm1; rw [ihm, show 2 * t - 1 + 1 = 2 * t by omega, Nat.mod_self] at hstep; omega
        · rw [ihm, Nat.mod_eq_of_lt (by omega)] at hstep; omega
      · by_cases hlt : (p.getVert (m + 1)).1.1 + 1 < 2 * t
        · rw [Nat.mod_eq_of_lt hlt, ihm] at hstep; omega
        · rw [show (p.getVert (m + 1)).1.1 + 1 = 2 * t by omega, Nat.mod_self, ihm] at hstep; omega
/-- **Exact antipodal shortest-path count in `bicliqueBlowupEven t k`**: `2 * k ^ (t - 1)`. -/
theorem shortestPathCount_bicliqueBlowupEven_antipodal {t k : ℕ} (ht : 2 ≤ t) (hk : 1 ≤ k) :
    shortestPathCount (Graph.ofSimpleGraph (bicliqueBlowupEven t k))
      (⟨0, by omega⟩, ⟨0, hk⟩) (⟨t, by omega⟩, ⟨0, hk⟩) = 2 * k ^ (t - 1) := by
  let S := bicliqueBlowupEven t k
  let x₀ : Fin (2 * t) × Fin k := (⟨0, by omega⟩, ⟨0, hk⟩)
  let y₀ : Fin (2 * t) × Fin k := (⟨t, by omega⟩, ⟨0, hk⟩)
  have hdist : S.dist x₀ y₀ = t := (dist_bicliqueBlowupEven_antipodal (by omega) hk).2
  rw [shortestPathCount_ofSimpleGraph, hdist, ← Nat.card_coe_set_eq]
  have hstart : ∀ b a, blowupBranchSeq t k (by omega) hk b a ⟨0, Nat.zero_lt_succ t⟩ = x₀ := by
    intro b a; cases b <;> simp [blowupBranchSeq, x₀]
  have hend : ∀ b a, blowupBranchSeq t k (by omega) hk b a (Fin.last t) = y₀ := by
    intro b a; cases b
    · refine Prod.ext (Fin.ext ?_) (by simp [blowupBranchSeq, y₀])
      simp only [blowupBranchSeq, y₀, Bool.false_eq_true, ↓reduceIte, Fin.val_last]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · simp [blowupBranchSeq, y₀]
  let mkWalk : Bool × (Fin (t - 1) → Fin k) → {p : S.Walk x₀ y₀ // p.length = t} := fun ⟨b, a⟩ ↦
    ⟨(walkOfFin t (blowupBranchSeq t k (by omega) hk b a)
      (blowupBranchSeq_adj (by omega) hk b (fun _ ↦ ht) a)).copy (hstart b a) (hend b a),
      by rw [SimpleGraph.Walk.length_copy, length_walkOfFin]⟩
  let unmk : {p : S.Walk x₀ y₀ // p.length = t} → Bool × (Fin (t - 1) → Fin k) :=
    fun ⟨p, _⟩ ↦ (decide ((p.getVert 1).1.1 = 1), fun j ↦ (p.getVert (j.1 + 1)).2)
  have hleft : Function.LeftInverse unmk mkWalk := by
    rintro ⟨b, a⟩; refine Prod.ext ?_ (funext fun j ↦ ?_)
    · dsimp only [unmk, mkWalk]
      rw [SimpleGraph.Walk.getVert_copy, getVert_walkOfFin t _ _ ⟨1, by omega⟩]; cases b
      · simp only [blowupBranchSeq, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · simp [blowupBranchSeq]
    · have hj := j.2; dsimp only [unmk, mkWalk]
      rw [SimpleGraph.Walk.getVert_copy, getVert_walkOfFin t _ _ ⟨j.1 + 1, by omega⟩]
      simp only [blowupBranchSeq, show j.1 + 1 ≠ 0 by omega, show j.1 + 1 ≠ t by omega,
        or_self, ↓reduceDIte]; exact congrArg a (Fin.ext rfl)
  have hright : Function.RightInverse unmk mkWalk := by
    rintro ⟨p, hp⟩
    have hlen_mk : (mkWalk (unmk ⟨p, hp⟩)).1.length = t := (mkWalk (unmk ⟨p, hp⟩)).2
    refine Subtype.ext (SimpleGraph.Walk.ext_support (List.ext_getElem
      (by simp [hlen_mk, hp]) fun n hn1 _ ↦ ?_))
    have hns : n ≤ t := by rw [SimpleGraph.Walk.length_support, hlen_mk] at hn1; omega
    rw [← SimpleGraph.Walk.getVert_eq_support_getElem _ (hlen_mk.symm ▸ hns),
      ← SimpleGraph.Walk.getVert_eq_support_getElem p (hp.symm ▸ hns)]
    dsimp only [mkWalk, unmk]
    rw [SimpleGraph.Walk.getVert_copy, getVert_walkOfFin t _ _ ⟨n, by omega⟩]
    refine Prod.ext (Fin.ext ?_) ?_
    · rcases geodesic_branch_dichotomy ht
          (fun _ _ h ↦ bicliqueBlowupEven_adj.mp h) p hp with hfwd | hbwd
      · simp [blowupBranchSeq, decide_eq_true (hfwd 1 (by omega)), hfwd n hns]
      · have hd1 : decide ((p.getVert 1).1.1 = 1) = false := by
          refine decide_eq_false ?_; rw [hbwd 1 (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        simp [blowupBranchSeq, hd1, hbwd n hns]
    · dsimp only [blowupBranchSeq]; split_ifs with hn_end
      · rcases hn_end with rfl | rfl
        · simp [x₀]
        · have hlast := SimpleGraph.Walk.getVert_length p
          rw [hp] at hlast; exact (congrArg Prod.snd hlast).symm
      · simp [show n - 1 + 1 = n by omega]
  change Nat.card {p : S.Walk x₀ y₀ // p.length = t} = 2 * k ^ (t - 1)
  rw [Nat.card_congr (Equiv.symm ⟨mkWalk, unmk, hleft, hright⟩)]; simp [Nat.card_eq_fintype_card]
/-- Witness at `t ≥ 2, k ≥ 1` that `bicliqueBlowupEven t k` exceeds `k ^ (t - 1)` by factor `2`. -/
theorem exists_bicliqueBlowupEven_gt_claimed_count {t k : ℕ} (ht : 2 ≤ t) (hk : 1 ≤ k) :
    shortestPathCount (Graph.ofSimpleGraph (bicliqueBlowupEven t k))
        (⟨0, by omega⟩, ⟨0, hk⟩) (⟨t, by omega⟩, ⟨0, hk⟩) = 2 * k ^ (t - 1) ∧
      k ^ (t - 1) < shortestPathCount (Graph.ofSimpleGraph (bicliqueBlowupEven t k))
        (⟨0, by omega⟩, ⟨0, hk⟩) (⟨t, by omega⟩, ⟨0, hk⟩) := by
  have heq := shortestPathCount_bicliqueBlowupEven_antipodal ht hk
  have hpos : 0 < k ^ (t - 1) := Nat.pow_pos hk; exact ⟨heq, by omega⟩
/-- Odd-degree blowup of `C_{2t}` (`Δ = 2 * k + 1`) alternating `K_{k+1, k+1}` with `k`-regular
circulant bipartite layers. -/
def bicliqueBlowupOdd (t k : ℕ) : SimpleGraph (Fin (2 * t) × Fin (k + 1)) where
  Adj u v := u.1 ≠ v.1 ∧
    (((u.1.1 + 1) % (2 * t) = v.1.1 ∧ (Even u.1.1 ∨ (v.2 - u.2).1 < k)) ∨
      ((v.1.1 + 1) % (2 * t) = u.1.1 ∧ (Even v.1.1 ∨ (u.2 - v.2).1 < k)))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Definitional unfolding of `bicliqueBlowupOdd`. -/
theorem bicliqueBlowupOdd_def (t k : ℕ) :
    bicliqueBlowupOdd t k = {
      Adj := fun u v ↦ u.1 ≠ v.1 ∧
        (((u.1.1 + 1) % (2 * t) = v.1.1 ∧ (Even u.1.1 ∨ (v.2 - u.2).1 < k)) ∨
          ((v.1.1 + 1) % (2 * t) = u.1.1 ∧ (Even v.1.1 ∨ (u.2 - v.2).1 < k))),
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩,
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := (rfl)
/-- Adjacency characterization for `bicliqueBlowupOdd t k`. -/
@[simp] theorem bicliqueBlowupOdd_adj {t k : ℕ} {u v : Fin (2 * t) × Fin (k + 1)} :
    (bicliqueBlowupOdd t k).Adj u v ↔ u.1 ≠ v.1 ∧
      (((u.1.1 + 1) % (2 * t) = v.1.1 ∧ (Even u.1.1 ∨ (v.2 - u.2).1 < k)) ∨
        ((v.1.1 + 1) % (2 * t) = u.1.1 ∧ (Even v.1.1 ∨ (u.2 - v.2).1 < k))) := Iff.rfl
/-- Decidability of adjacency in `bicliqueBlowupOdd t k`. -/
instance instDecidableRelBicliqueBlowupOdd (t k : ℕ) :
    DecidableRel (bicliqueBlowupOdd t k).Adj :=
  fun _ _ ↦ decidable_of_iff _ bicliqueBlowupOdd_adj.symm
private lemma card_val_lt_k (k : ℕ) :
    (Finset.univ.filter fun c : Fin (k + 1) ↦ c.1 < k).card = k := by
  have hf : (Finset.univ.filter fun c : Fin (k + 1) ↦ c.1 < k) =
      Finset.univ.erase ⟨k, Nat.lt_succ_self k⟩ := by
    ext c; have hc := c.2; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, ne_eq, Fin.ext_iff, and_true]; omega
  rw [hf, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
private lemma card_sub_lt_k_right (k : ℕ) (a : Fin (k + 1)) :
    (Finset.univ.filter fun b : Fin (k + 1) ↦ (b - a).1 < k).card = k :=
  (Finset.card_bij (fun b _ ↦ b - a) (fun b hb ↦ by simpa using hb)
    (fun _ _ _ _ h ↦ sub_left_inj.mp h)
    (fun c hc ↦ ⟨c + a, by simpa using hc, add_sub_cancel_right c a⟩)).trans (card_val_lt_k k)
private lemma card_sub_lt_k_left (k : ℕ) (a : Fin (k + 1)) :
    (Finset.univ.filter fun b : Fin (k + 1) ↦ (a - b).1 < k).card = k :=
  (Finset.card_bij (fun b _ ↦ a - b) (fun b hb ↦ by simpa using hb)
    (fun _ _ _ _ h ↦ sub_right_inj.mp h)
    (fun c hc ↦ ⟨a - c, by simpa using hc, sub_sub_cancel a c⟩)).trans (card_val_lt_k k)
/-- For `2 ≤ t`, `bicliqueBlowupOdd t k` is `(2 * k + 1)`-regular. -/
theorem bicliqueBlowupOdd_isRegularOfDegree {t k : ℕ} (ht : 2 ≤ t) :
    (bicliqueBlowupOdd t k).IsRegularOfDegree (2 * k + 1) := fun ⟨i, a⟩ ↦ by
  have hmod := mod_succ_pred (by omega : 4 ≤ 2 * t) i.2
  let F₁ : Finset (Fin (k + 1)) := Finset.univ.filter fun b ↦ Even i.1 ∨ (b - a).1 < k
  let F₂ : Finset (Fin (k + 1)) := Finset.univ.filter fun b ↦ Even (cycPred i).1 ∨ (a - b).1 < k
  rw [degree_cyc_prod_eq ht (bicliqueBlowupOdd t k) i a F₁ F₂ (fun j b ↦ by
    simp only [bicliqueBlowupOdd_adj, F₁, F₂, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hne, h⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨Fin.ext h1.symm, h2⟩
      · rcases (cycAdj_iff_eq_cycSucc_or_cycPred ht i j).mp ⟨hne, .inr h1⟩ with rfl | rfl
        · exact absurd h1 hmod.2.2.2.2.2
        · exact .inr ⟨rfl, h2⟩
    · rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · exact ⟨fun h ↦ hmod.2.2.1 (congrArg Fin.val h.symm), .inl ⟨rfl, h2⟩⟩
      · exact ⟨fun h ↦ hmod.2.2.2.1 (congrArg Fin.val h.symm), .inr ⟨hmod.2.1, h2⟩⟩)]
  have hpar : Even i.1 ↔ ¬ Even (cycPred i).1 := by
    dsimp only [cycPred]; rw [pred_mod_eq i.2]; split_ifs with hi0
    · rw [hi0]; exact ⟨fun _ ⟨m, hm⟩ ↦ by omega, fun _ ↦ ⟨0, rfl⟩⟩
    · refine ⟨fun ⟨m, hm⟩ ⟨n, hn⟩ ↦ by omega, fun hnot ↦ ?_⟩
      rcases Nat.even_or_odd i.1 with hev | ⟨m, hm⟩; exacts [hev, absurd ⟨m, by omega⟩ hnot]
  by_cases hev : Even i.1
  · have hc1 : F₁.card = k + 1 := by simp [F₁, hev]
    have hc2 : F₂.card = k := by simpa [F₂, hpar.mp hev] using card_sub_lt_k_left k a
    omega
  · have hyes : Even (cycPred i).1 := by tauto
    have hc1 : F₁.card = k := by simpa [F₁, hev] using card_sub_lt_k_right k a
    have hc2 : F₂.card = k + 1 := by simp [F₂, hyes]
    omega

private lemma bicliqueBlowupOdd_fwd_adj {t k : ℕ} (ht : 2 ≤ t) (s : Fin t)
    (a b : Fin (k + 1)) :
    (bicliqueBlowupOdd t k).Adj (⟨s.1, by omega⟩, a) (⟨s.1 + 1, by omega⟩, b) ↔
      Even s.1 ∨ (b - a).1 < k := by
  have hs := s.2
  rw [bicliqueBlowupOdd_adj]
  simp only [ne_eq, Fin.ext_iff, Nat.mod_eq_of_lt (by omega : s.1 + 1 < 2 * t),
    Nat.mod_eq_of_lt (by omega : s.1 + 1 + 1 < 2 * t)]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨fun hne ↦ by omega, Or.inl ⟨trivial, h⟩⟩⟩
  rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact h2
  · omega

private lemma bicliqueBlowupOdd_bwd_adj {t k : ℕ} (ht : 2 ≤ t) (s : Fin t)
    (a b : Fin (k + 1)) :
    (bicliqueBlowupOdd t k).Adj
      (⟨(2 * t - s.1) % (2 * t), Nat.mod_lt _ (by omega)⟩, a)
      (⟨(2 * t - (s.1 + 1)) % (2 * t), Nat.mod_lt _ (by omega)⟩, b) ↔
      Odd s.1 ∨ (a - b).1 < k := by
  have hs := s.2
  have hL1 : (2 * t - (s.1 + 1)) % (2 * t) = 2 * t - (s.1 + 1) := Nat.mod_eq_of_lt (by omega)
  have hpar : Even (2 * t - (s.1 + 1)) ↔ Odd s.1 :=
    ⟨fun ⟨m, hm⟩ ↦ ⟨t - 1 - m, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨t - 1 - m, by omega⟩⟩
  rw [bicliqueBlowupOdd_adj]
  simp only [ne_eq, Fin.ext_iff, hL1]
  by_cases hs0 : s.1 = 0
  · have hno_ev : ¬ Even (2 * t - 1) := by rintro ⟨m, hm⟩; omega
    have h1_ne : 1 ≠ 2 * t - 1 := by omega
    simp only [hs0, Nat.sub_zero, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * t),
      show 2 * t - 1 + 1 = 2 * t by omega, Nat.mod_self, show (0 : ℕ) ≠ 2 * t - 1 by omega,
      not_false_eq_true, true_and, h1_ne, false_and, false_or, Nat.not_odd_zero]
    refine ⟨fun h ↦ h.elim (fun h2 ↦ False.elim (hno_ev h2)) id, fun h ↦ Or.inr h⟩
  · have hL0 : (2 * t - s.1) % (2 * t) = 2 * t - s.1 := Nat.mod_eq_of_lt (by omega)
    rw [hL0]
    by_cases hs1 : s.1 = 1
    · have hev2 : Even (2 * t - 2) := ⟨t - 1, by omega⟩
      have hodd1 : Odd (1 : ℕ) := ⟨0, rfl⟩
      simp only [hs1, show (1 + 1 : ℕ) = 2 by rfl,
        show 2 * t - 1 + 1 = 2 * t by omega, Nat.mod_self,
        show 2 * t - 2 + 1 = 2 * t - 1 by omega,
        Nat.mod_eq_of_lt (by omega : 2 * t - 1 < 2 * t),
        show 2 * t - 1 ≠ 2 * t - 2 by omega, not_false_eq_true, true_and]
      refine ⟨fun _ ↦ .inl hodd1, fun _ ↦ Or.inr (Or.inl hev2)⟩
    · have hs2 : 2 ≤ s.1 := by omega
      simp only [Nat.mod_eq_of_lt (by omega : 2 * t - s.1 + 1 < 2 * t),
        Nat.mod_eq_of_lt (by omega : 2 * t - (s.1 + 1) + 1 < 2 * t)]
      refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨by omega, Or.inr ⟨by omega, h.imp hpar.mpr id⟩⟩⟩
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · omega
      · exact h2.imp hpar.mp id

private def liftFin {k : ℕ} (x : Fin k) : Fin (k + 1) := ⟨x.1, Nat.lt_succ_of_lt x.2⟩

private abbrev OddFwdSeq (t k : ℕ) :=
  {v : Fin (t + 1) → Fin (k + 1) //
    v 0 = 0 ∧ v (Fin.last t) = 0 ∧ ∀ s : Fin t, Even s.1 ∨ (v s.succ - v s.castSucc).1 < k}

private abbrev OddBwdSeq (t k : ℕ) :=
  {v : Fin (t + 1) → Fin (k + 1) //
    v 0 = 0 ∧ v (Fin.last t) = 0 ∧ ∀ s : Fin t, Odd s.1 ∨ (v s.castSucc - v s.succ).1 < k}

private def oddFwdVal {t k : ℕ}
    (d : Fin (t / 2) → Fin k) (e : Fin ((t - 1) / 2) → Fin (k + 1))
    (j : Fin (t + 1)) : Fin (k + 1) :=
  have hj := j.2
  if h0 : j.1 = 0 ∨ j.1 = t then 0
  else if hev : Even j.1 then
    e ⟨(j.1 - 2) / 2, by obtain ⟨m, hm⟩ := hev; omega⟩
  else
    (if h1 : j.1 + 1 = t then 0
      else e ⟨(j.1 - 1) / 2, by
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev; omega⟩) -
      liftFin (d ⟨j.1 / 2, by
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev; omega⟩)

private lemma oddFwdVal_zero {t k : ℕ}
    (d : Fin (t / 2) → Fin k) (e : Fin ((t - 1) / 2) → Fin (k + 1)) :
    oddFwdVal d e 0 = 0 := by
  simp [oddFwdVal]

private lemma oddFwdVal_last {t k : ℕ}
    (d : Fin (t / 2) → Fin k) (e : Fin ((t - 1) / 2) → Fin (k + 1)) :
    oddFwdVal d e (Fin.last t) = 0 := by
  simp [oddFwdVal]

private lemma oddFwdVal_step {t k : ℕ}
    (d : Fin (t / 2) → Fin k) (e : Fin ((t - 1) / 2) → Fin (k + 1)) (s : Fin t) :
    Even s.1 ∨ (oddFwdVal d e s.succ - oddFwdVal d e s.castSucc).1 < k := by
  by_cases hev : Even s.1
  · exact .inl hev
  · refine .inr ?_
    have hs := s.2
    obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev
    have hsucc : oddFwdVal d e s.succ =
        if h1 : s.1 + 1 = t then 0 else e ⟨(s.1 - 1) / 2, by omega⟩ := by
      dsimp only [oddFwdVal, Fin.val_succ]
      by_cases h1 : s.1 + 1 = t
      · simp only [h1, or_true, ↓reduceDIte]
      · have hev1 : Even (s.1 + 1) := Nat.even_add_one.mpr hev
        simp only [hev1, h1, ↓reduceDIte]
        exact congrArg e (Fin.ext (by dsimp only; omega))
    have hcast : oddFwdVal d e s.castSucc =
        (if h1 : s.1 + 1 = t then 0 else e ⟨(s.1 - 1) / 2, by omega⟩) -
          liftFin (d ⟨s.1 / 2, by omega⟩) := by
      dsimp only [oddFwdVal, Fin.val_castSucc]
      simp only [show ¬ (s.1 = 0 ∨ s.1 = t) by omega, hev, ↓reduceDIte]
    rw [hsucc, hcast, sub_sub_cancel]
    exact (d ⟨s.1 / 2, by omega⟩).2

private def oddFwdToFun (t k : ℕ)
    (de : (Fin (t / 2) → Fin k) × (Fin ((t - 1) / 2) → Fin (k + 1))) : OddFwdSeq t k :=
  ⟨oddFwdVal de.1 de.2, oddFwdVal_zero de.1 de.2, oddFwdVal_last de.1 de.2,
    oddFwdVal_step de.1 de.2⟩

private def oddFwdInvFun (t k : ℕ) (v : OddFwdSeq t k) :
    (Fin (t / 2) → Fin k) × (Fin ((t - 1) / 2) → Fin (k + 1)) :=
  (fun i ↦ ⟨(v.1 ⟨2 * i.1 + 2, by omega⟩ - v.1 ⟨2 * i.1 + 1, by omega⟩).1, by
      have h := v.2.2.2 ⟨2 * i.1 + 1, by omega⟩
      rcases h with hev | hlt
      · exact False.elim (Nat.even_add_one.mp hev ⟨i.1, by omega⟩)
      · exact hlt⟩,
    fun i ↦ v.1 ⟨2 * i.1 + 2, by omega⟩)

private def oddFwdEquiv (t k : ℕ) :
    (Fin (t / 2) → Fin k) × (Fin ((t - 1) / 2) → Fin (k + 1)) ≃ OddFwdSeq t k where
  toFun := oddFwdToFun t k
  invFun := oddFwdInvFun t k
  left_inv de := by
    obtain ⟨d, e⟩ := de
    ext i
    · have hi := i.2
      dsimp only [oddFwdInvFun, oddFwdToFun]
      have hval1 : oddFwdVal d e ⟨2 * i.1 + 1, by omega⟩ =
          (if h1 : 2 * i.1 + 2 = t then 0 else e ⟨i.1, by omega⟩) - liftFin (d i) := by
        dsimp only [oddFwdVal]
        have hnot_ev : ¬ Even (2 * i.1 + 1) := by rintro ⟨m, hm⟩; omega
        simp only [show ¬ (2 * i.1 + 1 = 0 ∨ 2 * i.1 + 1 = t) by omega, hnot_ev, ↓reduceDIte]
        have hidx : (⟨(2 * i.1 + 1) / 2, by
            obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hnot_ev; omega⟩ : Fin (t / 2)) = i :=
          Fin.ext (by dsimp only; omega)
        by_cases h1 : 2 * i.1 + 2 = t
        · simp only [show 2 * i.1 + 1 + 1 = t by omega, ↓reduceDIte, hidx]
        · simp only [show 2 * i.1 + 1 + 1 ≠ t by omega, ↓reduceDIte, hidx]
          exact congrArg₂ (· - ·) (congrArg e (Fin.ext (by dsimp only; omega))) rfl
      have hval2 : oddFwdVal d e ⟨2 * i.1 + 2, by omega⟩ =
          if h1 : 2 * i.1 + 2 = t then 0 else e ⟨i.1, by omega⟩ := by
        dsimp only [oddFwdVal]
        by_cases h1 : 2 * i.1 + 2 = t
        · simp only [h1, or_true, ↓reduceDIte]
        · have hev2 : Even (2 * i.1 + 2) := ⟨i.1 + 1, by omega⟩
          simp only [hev2, h1, ↓reduceDIte]
          exact congrArg e (Fin.ext (by dsimp only; omega))
      simp only [hval1, hval2, sub_sub_cancel]; rfl
    · have hi := i.2
      dsimp only [oddFwdInvFun, oddFwdToFun, oddFwdVal]
      have hev2 : Even (2 * i.1 + 2) := ⟨i.1 + 1, by omega⟩
      simp only [show ¬ (2 * i.1 + 2 = 0 ∨ 2 * i.1 + 2 = t) by omega, hev2, ↓reduceDIte]
      exact congrArg (Fin.val ∘ e) (Fin.ext (by dsimp only; omega))
  right_inv v := by
    refine Subtype.ext (funext fun j ↦ ?_)
    have hj := j.2
    dsimp only [oddFwdToFun, oddFwdVal]
    split_ifs with h0 hev h1
    · rcases h0 with h0 | htj
      · rw [show j = 0 from Fin.ext h0, v.2.1]
      · rw [show j = Fin.last t from Fin.ext htj, v.2.2.1]
    · dsimp only [oddFwdInvFun]
      exact congrArg v.1 (Fin.ext (by dsimp only; obtain ⟨m, hm⟩ := hev; omega))
    · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev
      have hspec := sub_sub_cancel (v.1 ⟨j.1 + 1, by omega⟩) (v.1 j)
      have hlast : (0 : Fin (k + 1)) = v.1 ⟨j.1 + 1, by omega⟩ :=
        v.2.2.1.symm.trans (congrArg v.1 (Fin.ext (by simp [h1])))
      have hd : liftFin ((oddFwdInvFun t k v).1 ⟨j.1 / 2, by omega⟩) =
          v.1 ⟨j.1 + 1, by omega⟩ - v.1 j := by
        apply Fin.ext; dsimp only [liftFin, oddFwdInvFun]
        exact congrArg Fin.val (congrArg₂ (· - ·)
          (congrArg v.1 (Fin.ext (by dsimp only; omega)))
          (congrArg v.1 (Fin.ext (by dsimp only; omega))))
      exact (congrArg₂ (· - ·) hlast hd).trans hspec
    · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev
      have hspec := sub_sub_cancel (v.1 ⟨j.1 + 1, by omega⟩) (v.1 j)
      have hev_eq : (oddFwdInvFun t k v).2 ⟨(j.1 - 1) / 2, by omega⟩ =
          v.1 ⟨j.1 + 1, by omega⟩ := by
        dsimp only [oddFwdInvFun]
        exact congrArg v.1 (Fin.ext (by dsimp only; omega))
      have hd : liftFin ((oddFwdInvFun t k v).1 ⟨j.1 / 2, by omega⟩) =
          v.1 ⟨j.1 + 1, by omega⟩ - v.1 j := by
        apply Fin.ext; dsimp only [liftFin, oddFwdInvFun]
        exact congrArg Fin.val (congrArg₂ (· - ·)
          (congrArg v.1 (Fin.ext (by dsimp only; omega)))
          (congrArg v.1 (Fin.ext (by dsimp only; omega))))
      exact (congrArg₂ (· - ·) hev_eq hd).trans hspec

private def oddBwdVal {t k : ℕ}
    (d : Fin ((t + 1) / 2) → Fin k) (e : Fin ((t - 2) / 2) → Fin (k + 1))
    (j : Fin (t + 1)) : Fin (k + 1) :=
  have hj := j.2
  if h0 : j.1 = 0 ∨ j.1 = t then 0
  else if hev : Even j.1 then
    if hlast : j.1 + 1 = t then
      liftFin (d ⟨j.1 / 2, by obtain ⟨m, hm⟩ := hev; omega⟩)
    else e ⟨(j.1 - 2) / 2, by obtain ⟨m, hm⟩ := hev; omega⟩
  else
    (if hprev : j.1 - 1 = 0 then 0
      else e ⟨(j.1 - 3) / 2, by
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev; omega⟩) -
      liftFin (d ⟨(j.1 - 1) / 2, by
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev; omega⟩)

private lemma oddBwdVal_zero {t k : ℕ}
    (d : Fin ((t + 1) / 2) → Fin k) (e : Fin ((t - 2) / 2) → Fin (k + 1)) :
    oddBwdVal d e 0 = 0 := by
  simp [oddBwdVal]

private lemma oddBwdVal_last {t k : ℕ}
    (d : Fin ((t + 1) / 2) → Fin k) (e : Fin ((t - 2) / 2) → Fin (k + 1)) :
    oddBwdVal d e (Fin.last t) = 0 := by
  simp [oddBwdVal]

private lemma oddBwdVal_step {t k : ℕ} (ht : 2 ≤ t)
    (d : Fin ((t + 1) / 2) → Fin k) (e : Fin ((t - 2) / 2) → Fin (k + 1)) (s : Fin t) :
    Odd s.1 ∨ (oddBwdVal d e s.castSucc - oddBwdVal d e s.succ).1 < k := by
  by_cases hodd : Odd s.1
  · exact .inl hodd
  · refine .inr ?_
    have hs := s.2
    have hev : Even s.1 := Nat.not_odd_iff_even.mp hodd
    have ⟨m, hm⟩ := hev
    by_cases hlast : s.1 + 1 = t
    · have hs0 : s.1 ≠ 0 := by omega
      have hcast : oddBwdVal d e s.castSucc = liftFin (d ⟨s.1 / 2, by omega⟩) := by
        dsimp only [oddBwdVal, Fin.val_castSucc]
        simp only [show ¬ (s.1 = 0 ∨ s.1 = t) by omega, hev, hlast, ↓reduceDIte]
      have hsucc : oddBwdVal d e s.succ = 0 := by
        dsimp only [oddBwdVal, Fin.val_succ]
        simp only [hlast, or_true, ↓reduceDIte]
      rw [hcast, hsucc, sub_zero]
      exact (d ⟨s.1 / 2, by omega⟩).2
    · have hs1_odd : ¬ Even (s.1 + 1) := Nat.even_add_one.not.mpr (not_not.mpr hev)
      have hcast : oddBwdVal d e s.castSucc =
          if h0 : s.1 = 0 then 0 else e ⟨(s.1 - 2) / 2, by omega⟩ := by
        dsimp only [oddBwdVal, Fin.val_castSucc]
        by_cases hs0 : s.1 = 0
        · simp [hs0]
        · simp only [show s.1 ≠ t by omega, or_self, hev, hlast, hs0, ↓reduceDIte]
      have hsucc : oddBwdVal d e s.succ =
          (if h0 : s.1 = 0 then 0 else e ⟨(s.1 - 2) / 2, by omega⟩) -
            liftFin (d ⟨s.1 / 2, by omega⟩) := by
        dsimp only [oddBwdVal, Fin.val_succ]
        simp only [show ¬ (s.1 + 1 = 0 ∨ s.1 + 1 = t) by omega, hs1_odd, ↓reduceDIte]
        have hd_idx : (⟨(s.1 + 1 - 1) / 2, by
            obtain ⟨n, hn⟩ := Nat.not_even_iff_odd.mp hs1_odd; omega⟩ : Fin ((t + 1) / 2)) =
            ⟨s.1 / 2, by omega⟩ := Fin.ext (by dsimp only; omega)
        by_cases hs0 : s.1 = 0
        · simp only [hs0, ↓reduceDIte]
        · simp only [show s.1 + 1 - 1 ≠ 0 by omega, hs0, ↓reduceDIte, hd_idx]
          exact congrArg₂ (· - ·) (congrArg e (Fin.ext (by dsimp only; omega))) rfl
      rw [hcast, hsucc, sub_sub_cancel]
      exact (d ⟨s.1 / 2, by omega⟩).2

private def oddBwdToFun (t k : ℕ) (ht : 2 ≤ t)
    (de : (Fin ((t + 1) / 2) → Fin k) × (Fin ((t - 2) / 2) → Fin (k + 1))) : OddBwdSeq t k :=
  ⟨oddBwdVal de.1 de.2, oddBwdVal_zero de.1 de.2, oddBwdVal_last de.1 de.2,
    oddBwdVal_step ht de.1 de.2⟩

private def oddBwdInvFun (t k : ℕ) (v : OddBwdSeq t k) :
    (Fin ((t + 1) / 2) → Fin k) × (Fin ((t - 2) / 2) → Fin (k + 1)) :=
  (fun i ↦ ⟨(v.1 ⟨2 * i.1, by omega⟩ - v.1 ⟨2 * i.1 + 1, by omega⟩).1, by
      have h := v.2.2.2 ⟨2 * i.1, by omega⟩
      rcases h with hodd | hlt
      · exact False.elim ((Nat.not_odd_iff_even.mpr ⟨i.1, by dsimp only; omega⟩) hodd)
      · exact hlt⟩,
    fun i ↦ v.1 ⟨2 * i.1 + 2, by omega⟩)

private def oddBwdEquiv (t k : ℕ) (ht : 2 ≤ t) :
    (Fin ((t + 1) / 2) → Fin k) × (Fin ((t - 2) / 2) → Fin (k + 1)) ≃ OddBwdSeq t k where
  toFun := oddBwdToFun t k ht
  invFun := oddBwdInvFun t k
  left_inv de := by
    obtain ⟨d, e⟩ := de
    ext i
    · have hi := i.2
      dsimp only [oddBwdInvFun, oddBwdToFun]
      by_cases hlast : 2 * i.1 + 1 = t
      · have hi0 : 2 * i.1 ≠ 0 := by omega
        have hev2 : Even (2 * i.1) := ⟨i.1, by omega⟩
        have hval0 : oddBwdVal d e ⟨2 * i.1, by omega⟩ = liftFin (d i) := by
          dsimp only [oddBwdVal]
          simp only [show ¬ (2 * i.1 = 0 ∨ 2 * i.1 = t) by omega, hev2, hlast, ↓reduceDIte]
          exact congrArg (fun j ↦ liftFin (d j)) (Fin.ext (by dsimp only; omega))
        have hval1 : oddBwdVal d e ⟨2 * i.1 + 1, by omega⟩ = 0 := by
          dsimp only [oddBwdVal]
          simp only [hlast, or_true, ↓reduceDIte]
        simp [hval0, hval1]; rfl
      · have hval0 : oddBwdVal d e ⟨2 * i.1, by omega⟩ =
            if h0 : i.1 = 0 then 0 else e ⟨i.1 - 1, by omega⟩ := by
          dsimp only [oddBwdVal]
          by_cases hi0 : i.1 = 0
          · simp [hi0]
          · have hev2 : Even (2 * i.1) := ⟨i.1, by omega⟩
            simp only [show ¬ (2 * i.1 = 0 ∨ 2 * i.1 = t) by omega, hev2, hlast, hi0, ↓reduceDIte]
            exact congrArg e (Fin.ext (by dsimp only; omega))
        have hval1 : oddBwdVal d e ⟨2 * i.1 + 1, by omega⟩ =
            (if h0 : i.1 = 0 then 0 else e ⟨i.1 - 1, by omega⟩) - liftFin (d i) := by
          dsimp only [oddBwdVal]
          have hnot_ev : ¬ Even (2 * i.1 + 1) := by rintro ⟨m, hm⟩; omega
          simp only [show ¬ (2 * i.1 + 1 = 0 ∨ 2 * i.1 + 1 = t) by omega, hnot_ev, ↓reduceDIte]
          have hidx : (⟨(2 * i.1 + 1 - 1) / 2, by
              obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hnot_ev; omega⟩ : Fin ((t + 1) / 2)) =
              i := Fin.ext (by dsimp only; omega)
          by_cases hi0 : i.1 = 0
          · simp only [hi0, ↓reduceDIte]
            exact congrArg₂ (· - ·) rfl (congrArg (fun j ↦ liftFin (d j))
              (Fin.ext (by dsimp only; omega)))
          · simp only [show 2 * i.1 + 1 - 1 ≠ 0 by omega, hi0, ↓reduceDIte, hidx]
            exact congrArg₂ (· - ·) (congrArg e (Fin.ext (by dsimp only; omega))) rfl
        simp only [hval0, hval1, sub_sub_cancel]; rfl
    · have hi := i.2
      dsimp only [oddBwdInvFun, oddBwdToFun, oddBwdVal]
      have hev2 : Even (2 * i.1 + 2) := ⟨i.1 + 1, by omega⟩
      simp only [show ¬ (2 * i.1 + 2 = 0 ∨ 2 * i.1 + 2 = t) by omega, hev2,
        show 2 * i.1 + 2 + 1 ≠ t by omega, ↓reduceDIte]
      exact congrArg (Fin.val ∘ e) (Fin.ext (by dsimp only; omega))
  right_inv v := by
    refine Subtype.ext (funext fun j ↦ ?_)
    have hj := j.2
    dsimp only [oddBwdToFun, oddBwdVal]
    split_ifs with h0 hev hlast hprev
    · rcases h0 with h0 | htj
      · rw [show j = 0 from Fin.ext h0, v.2.1]
      · rw [show j = Fin.last t from Fin.ext htj, v.2.2.1]
    · obtain ⟨m, hm⟩ := hev
      apply Fin.ext; dsimp only [liftFin, oddBwdInvFun]
      have hvlast : v.1 ⟨2 * (j.1 / 2) + 1, by omega⟩ = 0 :=
        (congrArg v.1 (Fin.ext (by dsimp only [Fin.last]; omega))).trans v.2.2.1
      have hvj : v.1 ⟨2 * (j.1 / 2), by omega⟩ = v.1 j :=
        congrArg v.1 (Fin.ext (by dsimp only; omega))
      rw [hvlast, sub_zero, hvj]
    · obtain ⟨m, hm⟩ := hev
      dsimp only [oddBwdInvFun]
      exact congrArg v.1 (Fin.ext (by dsimp only; omega))
    · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev
      have hspec := sub_sub_cancel (v.1 ⟨j.1 - 1, by omega⟩) (v.1 j)
      have h0' : (0 : Fin (k + 1)) = v.1 ⟨j.1 - 1, by omega⟩ :=
        v.2.1.symm.trans (congrArg v.1 (Fin.ext (by dsimp only [Fin.val_zero]; omega)))
      have hd : liftFin ((oddBwdInvFun t k v).1 ⟨(j.1 - 1) / 2, by omega⟩) =
          v.1 ⟨j.1 - 1, by omega⟩ - v.1 j := by
        apply Fin.ext; dsimp only [liftFin, oddBwdInvFun]
        exact congrArg Fin.val (congrArg₂ (· - ·)
          (congrArg v.1 (Fin.ext (by dsimp only; omega)))
          (congrArg v.1 (Fin.ext (by dsimp only; omega))))
      exact (congrArg₂ (· - ·) h0' hd).trans hspec
    · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev
      have hspec := sub_sub_cancel (v.1 ⟨j.1 - 1, by omega⟩) (v.1 j)
      have hev_eq : (oddBwdInvFun t k v).2 ⟨(j.1 - 3) / 2, by omega⟩ =
          v.1 ⟨j.1 - 1, by omega⟩ := by
        dsimp only [oddBwdInvFun]
        exact congrArg v.1 (Fin.ext (by dsimp only; omega))
      have hd : liftFin ((oddBwdInvFun t k v).1 ⟨(j.1 - 1) / 2, by omega⟩) =
          v.1 ⟨j.1 - 1, by omega⟩ - v.1 j := by
        apply Fin.ext; dsimp only [liftFin, oddBwdInvFun]
        exact congrArg Fin.val (congrArg₂ (· - ·)
          (congrArg v.1 (Fin.ext (by dsimp only; omega)))
          (congrArg v.1 (Fin.ext (by dsimp only; omega))))
      exact (congrArg₂ (· - ·) hev_eq hd).trans hspec

private def bicliqueBlowupOddWalkEquiv (t k : ℕ) (ht : 2 ≤ t) :
    {p : (bicliqueBlowupOdd t k).Walk (⟨0, by omega⟩, 0) (⟨t, by omega⟩, 0) // p.length = t} ≃
      OddFwdSeq t k ⊕ OddBwdSeq t k :=
  let S := bicliqueBlowupOdd t k
  let x₀ : Fin (2 * t) × Fin (k + 1) := (⟨0, by omega⟩, 0)
  let y₀ : Fin (2 * t) × Fin (k + 1) := (⟨t, by omega⟩, 0)
  let toFun : {p : S.Walk x₀ y₀ // p.length = t} → OddFwdSeq t k ⊕ OddBwdSeq t k := fun ⟨p, hp⟩ ↦
    let v : Fin (t + 1) → Fin (k + 1) := fun j ↦ (p.getVert j.1).2
    have hv0 : v 0 = 0 := by simp [v, x₀]
    have hvLast : v (Fin.last t) = 0 := by
      have hlast := SimpleGraph.Walk.getVert_length p
      rw [hp] at hlast
      exact congrArg Prod.snd hlast
    if hb : (p.getVert 1).1.1 = 1 then
      have hfwd : ∀ s ≤ t, (p.getVert s).1.1 = s :=
        (geodesic_branch_dichotomy ht (fun _ _ h ↦ let h' := bicliqueBlowupOdd_adj.mp h
          ⟨h'.1, h'.2.imp And.left And.left⟩) p hp).resolve_right
          fun h ↦ by have h1 := h 1 (by omega); rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
      .inl ⟨v, hv0, hvLast, fun s ↦ by
        have hs := s.2
        have hadj := p.adj_getVert_succ (i := s.1) (by rw [hp]; omega)
        have h_eq0 : p.getVert s.1 = (⟨s.1, by omega⟩, v s.castSucc) :=
          Prod.ext (Fin.ext (hfwd s.1 (by omega))) rfl
        have h_eq1 : p.getVert (s.1 + 1) = (⟨s.1 + 1, by omega⟩, v s.succ) :=
          Prod.ext (Fin.ext (hfwd (s.1 + 1) (by omega))) rfl
        rw [h_eq0, h_eq1, bicliqueBlowupOdd_fwd_adj ht s] at hadj
        exact hadj⟩
    else
      have hbwd : ∀ s ≤ t, (p.getVert s).1.1 = (2 * t - s) % (2 * t) :=
        (geodesic_branch_dichotomy ht (fun _ _ h ↦ let h' := bicliqueBlowupOdd_adj.mp h
          ⟨h'.1, h'.2.imp And.left And.left⟩) p hp).resolve_left
          fun h ↦ hb (h 1 (by omega))
      .inr ⟨v, hv0, hvLast, fun s ↦ by
        have hs := s.2
        have hadj := p.adj_getVert_succ (i := s.1) (by rw [hp]; omega)
        have h_eq0 : p.getVert s.1 =
            (⟨(2 * t - s.1) % (2 * t), Nat.mod_lt _ (by omega)⟩, v s.castSucc) :=
          Prod.ext (Fin.ext (hbwd s.1 (by omega))) rfl
        have h_eq1 : p.getVert (s.1 + 1) =
            (⟨(2 * t - (s.1 + 1)) % (2 * t), Nat.mod_lt _ (by omega)⟩, v s.succ) :=
          Prod.ext (Fin.ext (hbwd (s.1 + 1) (by omega))) rfl
        rw [h_eq0, h_eq1, bicliqueBlowupOdd_bwd_adj ht s] at hadj
        exact hadj⟩
  let invFun : OddFwdSeq t k ⊕ OddBwdSeq t k → {p : S.Walk x₀ y₀ // p.length = t} := fun x ↦
    match x with
    | .inl v =>
      let f : Fin (t + 1) → Fin (2 * t) × Fin (k + 1) := fun j ↦ (⟨j.1, by omega⟩, v.1 j)
      ⟨(walkOfFin t f fun s ↦ (bicliqueBlowupOdd_fwd_adj ht s _ _).mpr (v.2.2.2 s)).copy
          (Prod.ext rfl v.2.1) (Prod.ext (Fin.ext rfl) v.2.2.1),
        by rw [SimpleGraph.Walk.length_copy, length_walkOfFin]⟩
    | .inr v =>
      let f : Fin (t + 1) → Fin (2 * t) × Fin (k + 1) := fun j ↦
        (⟨(2 * t - j.1) % (2 * t), Nat.mod_lt _ (by omega)⟩, v.1 j)
      ⟨(walkOfFin t f fun s ↦ (bicliqueBlowupOdd_bwd_adj ht s _ _).mpr (v.2.2.2 s)).copy
          (Prod.ext (Fin.ext (by simp [x₀, f])) v.2.1)
          (Prod.ext (Fin.ext (by
            simp only [y₀, f, Fin.val_last]
            rw [Nat.mod_eq_of_lt (by omega : 2 * t - t < 2 * t)]; omega))
            v.2.2.1),
        by rw [SimpleGraph.Walk.length_copy, length_walkOfFin]⟩
  { toFun := toFun
    invFun := invFun
    left_inv := by
      rintro ⟨p, hp⟩
      dsimp only [toFun]
      split_ifs with hb
      · apply Subtype.ext
        refine SimpleGraph.Walk.ext_support (List.ext_getElem (by
          simp [invFun, hp]) fun n hn1 _ ↦ ?_)
        have hns : n ≤ t := by simp [invFun] at hn1; omega
        rw [← SimpleGraph.Walk.getVert_eq_support_getElem _ (by simp [invFun, hns]),
          ← SimpleGraph.Walk.getVert_eq_support_getElem p (hp.symm ▸ hns)]
        dsimp only [invFun]
        rw [SimpleGraph.Walk.getVert_copy, getVert_walkOfFin t _ _ ⟨n, by omega⟩]
        have hfwd := (geodesic_branch_dichotomy ht (fun _ _ h ↦ let h' := bicliqueBlowupOdd_adj.mp h
          ⟨h'.1, h'.2.imp And.left And.left⟩) p hp).resolve_right
          fun h ↦ by have h1 := h 1 (by omega); rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        exact Prod.ext (Fin.ext (hfwd n hns).symm) rfl
      · apply Subtype.ext
        refine SimpleGraph.Walk.ext_support (List.ext_getElem (by
          simp [invFun, hp]) fun n hn1 _ ↦ ?_)
        have hns : n ≤ t := by simp [invFun] at hn1; omega
        rw [← SimpleGraph.Walk.getVert_eq_support_getElem _ (by simp [invFun, hns]),
          ← SimpleGraph.Walk.getVert_eq_support_getElem p (hp.symm ▸ hns)]
        dsimp only [invFun]
        rw [SimpleGraph.Walk.getVert_copy, getVert_walkOfFin t _ _ ⟨n, by omega⟩]
        have hbwd := (geodesic_branch_dichotomy ht (fun _ _ h ↦ let h' := bicliqueBlowupOdd_adj.mp h
          ⟨h'.1, h'.2.imp And.left And.left⟩) p hp).resolve_left
          fun h ↦ hb (h 1 (by omega))
        exact Prod.ext (Fin.ext (hbwd n hns).symm) rfl
    right_inv := by
      rintro (v | v)
      · dsimp only [invFun, toFun]
        split_ifs with hb
        · congr 1; apply Subtype.ext; funext j; dsimp only
          rw [SimpleGraph.Walk.getVert_copy, getVert_walkOfFin t _ _ j]
        · exfalso; apply hb
          rw [SimpleGraph.Walk.getVert_copy, getVert_walkOfFin t _ _ ⟨1, by omega⟩]
      · dsimp only [invFun, toFun]
        split_ifs with hb
        · exfalso
          rw [SimpleGraph.Walk.getVert_copy, getVert_walkOfFin t _ _ ⟨1, by omega⟩] at hb
          dsimp only at hb
          rw [Nat.mod_eq_of_lt (by omega)] at hb; omega
        · congr 1; apply Subtype.ext; funext j; dsimp only
          rw [SimpleGraph.Walk.getVert_copy, getVert_walkOfFin t _ _ j] }

/-- Antipodal vertices `(0, 0)` and `(t, 0)` in `bicliqueBlowupOdd t k` have distance `t`. -/
theorem dist_bicliqueBlowupOdd_antipodal {t k : ℕ} (ht : 2 ≤ t) (hk : 1 ≤ k) :
    (bicliqueBlowupOdd t k).Reachable (⟨0, by omega⟩, 0) (⟨t, by omega⟩, 0) ∧
      (bicliqueBlowupOdd t k).dist (⟨0, by omega⟩, 0) (⟨t, by omega⟩, 0) = t := by
  let v₀ : OddFwdSeq t k := (oddFwdEquiv t k) (fun _ ↦ ⟨0, hk⟩, fun _ ↦ 0)
  let p₀ := ((bicliqueBlowupOddWalkEquiv t k ht).invFun (.inl v₀))
  exact reachable_and_dist_eq_of_cycDist (by omega)
    (fun _ _ huv ↦ let h := bicliqueBlowupOdd_adj.mp huv; ⟨h.1, h.2.imp And.left And.left⟩)
    p₀.1 p₀.2

/-- **Exact antipodal shortest-path count in `bicliqueBlowupOdd t k`**:
`k^(t/2) * (k + 1)^((t - 1)/2) + k^((t + 1)/2) * (k + 1)^((t - 2)/2)` for `t ≥ 2, k ≥ 1`. -/
theorem shortestPathCount_bicliqueBlowupOdd_antipodal {t k : ℕ} (ht : 2 ≤ t) (hk : 1 ≤ k) :
    shortestPathCount (Graph.ofSimpleGraph (bicliqueBlowupOdd t k))
        (⟨0, by omega⟩, 0) (⟨t, by omega⟩, 0) =
      k ^ (t / 2) * (k + 1) ^ ((t - 1) / 2) + k ^ ((t + 1) / 2) * (k + 1) ^ ((t - 2) / 2) := by
  rw [shortestPathCount_ofSimpleGraph, (dist_bicliqueBlowupOdd_antipodal ht hk).2,
    ← Nat.card_coe_set_eq]
  change Nat.card {p : (bicliqueBlowupOdd t k).Walk (⟨0, by omega⟩, 0) (⟨t, by omega⟩, 0) //
      p.length = t} = _
  let e := (bicliqueBlowupOddWalkEquiv t k ht).trans
    (Equiv.sumCongr (oddFwdEquiv t k).symm (oddBwdEquiv t k ht).symm)
  rw [Nat.card_congr e]; simp [Nat.card_eq_fintype_card]

/-- Exact antipodal shortest-path count in `bicliqueBlowupOdd t k` when `t` is even (`2 ≤ t`):
`2 * k ^ (t / 2) * (k + 1) ^ (t / 2 - 1)`. -/
theorem shortestPathCount_bicliqueBlowupOdd_antipodal_even_t {t k : ℕ} (ht : 2 ≤ t) (hk : 1 ≤ k)
    (heven : Even t) :
    shortestPathCount (Graph.ofSimpleGraph (bicliqueBlowupOdd t k))
        (⟨0, by omega⟩, 0) (⟨t, by omega⟩, 0) =
      2 * k ^ (t / 2) * (k + 1) ^ (t / 2 - 1) := by
  rw [shortestPathCount_bicliqueBlowupOdd_antipodal ht hk]
  obtain ⟨m, hm⟩ := heven
  have h1 : (t - 1) / 2 = t / 2 - 1 := by omega
  have h2 : (t + 1) / 2 = t / 2 := by omega
  have h3 : (t - 2) / 2 = t / 2 - 1 := by omega
  rw [h1, h2, h3]; ring

/-- Exact antipodal shortest-path count in `bicliqueBlowupOdd t k` when `t` is odd (`2 ≤ t`):
`(2 * k + 1) * k ^ (t / 2) * (k + 1) ^ (t / 2 - 1)`. -/
theorem shortestPathCount_bicliqueBlowupOdd_antipodal_odd_t {t k : ℕ} (ht : 2 ≤ t) (hk : 1 ≤ k)
    (hodd : Odd t) :
    shortestPathCount (Graph.ofSimpleGraph (bicliqueBlowupOdd t k))
        (⟨0, by omega⟩, 0) (⟨t, by omega⟩, 0) =
      (2 * k + 1) * k ^ (t / 2) * (k + 1) ^ (t / 2 - 1) := by
  rw [shortestPathCount_bicliqueBlowupOdd_antipodal ht hk]
  obtain ⟨m, hm⟩ := hodd
  have h1 : (t - 1) / 2 = t / 2 := by omega
  have h2 : (t + 1) / 2 = t / 2 + 1 := by omega
  have h3 : (t - 2) / 2 = t / 2 - 1 := by omega
  have hpos : 1 ≤ t / 2 := by omega
  rw [h1, h2, h3,
    show k ^ (t / 2 + 1) = k ^ (t / 2) * k by rw [pow_succ],
    show (k + 1) ^ (t / 2) = (k + 1) ^ (t / 2 - 1) * (k + 1) by
      rw [← pow_succ, Nat.sub_add_cancel hpos]]
  ring

/-- **Antipodal shortest-path lower bound in `bicliqueBlowupOdd t k`**: `≥ k ^ (t - 1)`. -/
theorem shortestPathCount_bicliqueBlowupOdd_antipodal_ge {t k : ℕ} (ht : 2 ≤ t) (hk : 1 ≤ k) :
    k ^ (t - 1) ≤ shortestPathCount (Graph.ofSimpleGraph (bicliqueBlowupOdd t k))
      (⟨0, by omega⟩, 0) (⟨t, by omega⟩, 0) := by
  rw [shortestPathCount_bicliqueBlowupOdd_antipodal ht hk]
  have hexp : t - 1 = t / 2 + (t - 1) / 2 := by omega
  calc k ^ (t - 1) = k ^ (t / 2 + (t - 1) / 2) := congrArg (k ^ ·) hexp
    _ = k ^ (t / 2) * k ^ ((t - 1) / 2) := pow_add k _ _
    _ ≤ k ^ (t / 2) * (k + 1) ^ ((t - 1) / 2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ k) _)
    _ ≤ _ := Nat.le_add_right _ _

/-- **Footnote 2 counterexample (`t = 2`, all `k ≥ 1`)**: at `Δ = 2 * k + 1`,
`bicliqueBlowupOdd 2 k` has `2 * k > (Δ / 2) ^ (2 - 1)` antipodal shortest paths. -/
theorem exists_bicliqueBlowupOdd_gt_claimed_count {k : ℕ} (hk : 1 ≤ k) :
    (((2 * k + 1 : ℕ) : ℝ) / 2) ^ (2 - 1 : ℕ) <
      (shortestPathCount (Graph.ofSimpleGraph (bicliqueBlowupOdd 2 k))
        (⟨0, by omega⟩, 0) (⟨2, by omega⟩, 0) : ℝ) := by
  rw [shortestPathCount_bicliqueBlowupOdd_antipodal_even_t (le_refl 2) hk ⟨1, rfl⟩]
  norm_num
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

/-- **Footnote 2 counterexample (`t = 8, k = 1`, `Δ = 3`)**: `bicliqueBlowupOdd 8 1` has
`16 < (3 / 2) ^ (8 - 1)` antipodal shortest paths, showing `(Δ / 2) ^ (t - 1)` also fails as a
lower bound for large `t`. -/
theorem bicliqueBlowupOdd_lt_claimed_count_eight :
    (shortestPathCount (Graph.ofSimpleGraph (bicliqueBlowupOdd 8 1))
      (⟨0, by omega⟩, 0) (⟨8, by omega⟩, 0) : ℝ) < (((3 : ℕ) : ℝ) / 2) ^ (8 - 1 : ℕ) := by
  rw [shortestPathCount_bicliqueBlowupOdd_antipodal_even_t (by decide) (le_refl 1) ⟨4, rfl⟩]
  norm_num
end BicliqueBlowups

/-! ### Extremal Maximum Over Bounded-Degree Simple Graphs -/
section SimpleGraphExtremalQuestion

/-- Extremal maximum shortest-path count at distance `t` over simple graphs of max degree `≤ Δ`. -/
noncomputable def simpleGraphMaxShortestPaths (Δ t : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ (V : Type) (_ : Fintype V) (S : SimpleGraph V) (x y : V),
    (∀ v, (S.neighborSet v).encard ≤ (Δ : ℕ∞)) ∧ S.Reachable x y ∧ S.dist x y = t ∧
      n = shortestPathCount (Graph.ofSimpleGraph S) x y}
/-- Definitional unfolding of `simpleGraphMaxShortestPaths`. -/
theorem simpleGraphMaxShortestPaths_def (Δ t : ℕ) :
    simpleGraphMaxShortestPaths Δ t =
      sSup {n : ℕ | ∃ (V : Type) (_ : Fintype V) (S : SimpleGraph V) (x y : V),
        (∀ v, (S.neighborSet v).encard ≤ (Δ : ℕ∞)) ∧ S.Reachable x y ∧ S.dist x y = t ∧
          n = shortestPathCount (Graph.ofSimpleGraph S) x y} := (rfl)
/-- Achievable shortest-path counts at distance `t` and maximum degree `Δ` are bounded above. -/
theorem bddAbove_simpleGraphShortestPathCounts (Δ t : ℕ) :
    BddAbove {n : ℕ | ∃ (V : Type) (_ : Fintype V) (S : SimpleGraph V) (x y : V),
      (∀ v, (S.neighborSet v).encard ≤ (Δ : ℕ∞)) ∧ S.Reachable x y ∧ S.dist x y = t ∧
        n = shortestPathCount (Graph.ofSimpleGraph S) x y} := by
  refine ⟨max 1 (2 * Δ ^ t), fun n ⟨V, _, S, x, y, hdeg, _, hdist, hn⟩ ↦ ?_⟩; subst hn
  have h_abs := counting_shortest_paths_abstract (Graph.ofSimpleGraph S) Δ
    (fun v _ ↦ (eDegree_ofSimpleGraph_eq S v).trans_le (hdeg v)) x y
  rw [Graph.dist_ofSimpleGraph, hdist, abstractBound_def] at h_abs
  have hle_pow : ((Δ : ℝ) / 2) ^ t ≤ (Δ : ℝ) ^ t :=
    pow_le_pow_left₀ (by positivity) (by linarith) t
  have hreal : (shortestPathCount (Graph.ofSimpleGraph S) x y : ℝ) ≤ ((2 * Δ ^ t : ℕ) : ℝ) := by
    push_cast; linarith
  exact (Nat.cast_le.mp hreal).trans (le_max_right _ _)
/-- Upper bound on `simpleGraphMaxShortestPaths Δ t` for `3 ≤ t`. -/
theorem simpleGraphMaxShortestPaths_ge_three_le {Δ t : ℕ} (ht : 3 ≤ t) :
    (simpleGraphMaxShortestPaths Δ t : ℝ) ≤
      (Δ : ℝ) * ((Δ - 1 : ℕ) : ℝ) * (floorCeilProd Δ : ℝ) ^ (((t : ℝ) - 3) / 2) := by
  rw [simpleGraphMaxShortestPaths_def]
  set A := {n : ℕ | ∃ (V : Type) (_ : Fintype V) (S : SimpleGraph V) (x y : V),
    (∀ v, (S.neighborSet v).encard ≤ (Δ : ℕ∞)) ∧ S.Reachable x y ∧ S.dist x y = t ∧
      n = shortestPathCount (Graph.ofSimpleGraph S) x y}
  rcases A.eq_empty_or_nonempty with hA | hA
  · rw [hA, csSup_empty, Nat.bot_eq_zero, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · obtain ⟨V, _, S, x, y, hdeg, hr, hdist, heq⟩ :=
      Nat.sSup_mem hA (bddAbove_simpleGraphShortestPathCounts Δ t)
    rw [heq]; have hbound := counting_shortest_paths_ofSimpleGraph_ge_three S Δ hdeg hr
      (hdist.symm ▸ ht)
    rwa [hdist] at hbound
/-- Lower bound on `simpleGraphMaxShortestPaths (2 * k) t` from `bicliqueBlowupEven t k`. -/
theorem two_mul_pow_le_simpleGraphMaxShortestPaths_even {t k : ℕ} (ht : 2 ≤ t) (hk : 1 ≤ k) :
    2 * k ^ (t - 1) ≤ simpleGraphMaxShortestPaths (2 * k) t := by
  rw [simpleGraphMaxShortestPaths_def]
  refine le_csSup (bddAbove_simpleGraphShortestPathCounts (2 * k) t)
    ⟨Fin (2 * t) × Fin k, inferInstance, bicliqueBlowupEven t k,
      (⟨0, by omega⟩, ⟨0, hk⟩), (⟨t, by omega⟩, ⟨0, hk⟩), fun v ↦ ?_,
      (dist_bicliqueBlowupEven_antipodal (by omega) hk).1,
      (dist_bicliqueBlowupEven_antipodal (by omega) hk).2,
      (shortestPathCount_bicliqueBlowupEven_antipodal ht hk).symm⟩
  rw [← bicliqueBlowupEven_isRegularOfDegree ht v, SimpleGraph.degree, ← Set.ncard_coe_finset,
    SimpleGraph.coe_neighborFinset, Set.Finite.cast_ncard_eq (Set.toFinite _)]
/-- Lower bound on `simpleGraphMaxShortestPaths (2 * k + 1) t` from `bicliqueBlowupOdd t k`. -/
theorem pow_le_simpleGraphMaxShortestPaths_odd {t k : ℕ} (ht : 2 ≤ t) (hk : 1 ≤ k) :
    k ^ (t - 1) ≤ simpleGraphMaxShortestPaths (2 * k + 1) t := by
  rw [simpleGraphMaxShortestPaths_def]
  refine (shortestPathCount_bicliqueBlowupOdd_antipodal_ge ht hk).trans
    (le_csSup (bddAbove_simpleGraphShortestPathCounts (2 * k + 1) t)
      ⟨Fin (2 * t) × Fin (k + 1), inferInstance, bicliqueBlowupOdd t k,
        (⟨0, by omega⟩, 0), (⟨t, by omega⟩, 0), fun v ↦ ?_,
        (dist_bicliqueBlowupOdd_antipodal ht hk).1,
        (dist_bicliqueBlowupOdd_antipodal ht hk).2, rfl⟩)
  rw [← bicliqueBlowupOdd_isRegularOfDegree ht v, SimpleGraph.degree, ← Set.ncard_coe_finset,
    SimpleGraph.coe_neighborFinset, Set.Finite.cast_ncard_eq (Set.toFinite _)]
end SimpleGraphExtremalQuestion

end Papers.arxiv_2311_10014

end
