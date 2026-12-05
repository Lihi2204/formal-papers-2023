module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Hosseini, Mehdi Alaeiyan,
   Zohreh Aliannejadi, "Classification of 3-GNDB Graphs", arXiv:2312.14835,
   https://arxiv.org/abs/2312.14835. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_14835.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

/-!
# Structural Theory of `k`-GNDB and `3`-GNDB Graphs (Section 2, Theorem 2.1 – Lemma 2.4)

This module formalizes the structural results in Section 2 of Hosseini, Alaeiyan, and
Aliannejadi (`arXiv:2312.14835`):

* `wienerTransmission` and `wienerTransmission_sub_eq`: exact identity relating the difference
  of total distances across an edge `ab` to `|W_{ab}| - |W_{ba}|`.
* `IsKGNDB.isBipartite` (**Theorem 2.1**): every finite connected `k`-GNDB graph with `k ≥ 2`
  is bipartite (together with `IsThreeGNDB.isBipartite` and absence of odd closed walks).
* `bipartite_closerSet_union`, `IsKGNDB.card_vertices_eq`, `closerSet_eq_singleton_union_layers`,
  and `distLayer_sum_eq_three_mul_add_two` (**Equation (2)**).
* `degree_eq_three_mul_degree_of_consistent` and `degree_eq_three_mul_or_symm_of_diam_eq_two`
  (**Theorem 2.2**).
* `isKGNDB_completeBipartiteGraph`, `diam_completeBipartiteGraph_eq_two`, and
  `isThreeGNDB_and_diam_eq_two_iff` (**Lemma 2.3**, full `↔` characterization via `K_{n, 3n}`).
* `IsKGNDB.diam_le` (**Lemma 2.4**): `G.diam ≤ k * γ` for every finite `k`-GNDB graph.
-/

@[expose] public section

namespace Papers.arxiv_2312_14835

open SimpleGraph

section WienerAndBipartite

variable {V : Type*}

/-- The Wiener transmission (sum of distances from all vertices) of a vertex `u` in `G`. -/
noncomputable def wienerTransmission [Fintype V] (G : SimpleGraph V) (u : V) : ℤ :=
  ∑ x : V, (G.dist x u : ℤ)

theorem ncard_eq_sum_ite [Fintype V] (s : Set V) [DecidablePred (· ∈ s)] :
    (s.ncard : ℤ) = ∑ x : V, (if x ∈ s then (1 : ℤ) else 0) := by
  let fs : Finset V := Finset.univ.filter (· ∈ s)
  have hcoe : (fs : Set V) = s := by
    ext x
    simp [fs]
  have hncard : s.ncard = fs.card := by
    rw [← hcoe, Set.ncard_coe_finset]
  rw [hncard]
  simp [fs]

theorem dist_sub_eq_closer_indicator {G : SimpleGraph V} (hconn : G.Connected)
    {a b : V} (hab : G.Adj a b) (x : V) :
    (G.dist x b : ℤ) - (G.dist x a : ℤ) =
      (if G.dist x a < G.dist x b then (1 : ℤ) else 0) -
        (if G.dist x b < G.dist x a then (1 : ℤ) else 0) := by
  have ht₁ : G.dist x b ≤ G.dist x a + G.dist a b := hconn.dist_triangle
  have ht₂ : G.dist x a ≤ G.dist x b + G.dist b a := hconn.dist_triangle
  rw [dist_eq_one_iff_adj.mpr hab] at ht₁
  rw [dist_eq_one_iff_adj.mpr hab.symm] at ht₂
  by_cases hlt : G.dist x a < G.dist x b
  · have hnot : ¬ G.dist x b < G.dist x a := Nat.not_lt_of_gt hlt
    simp only [hlt, hnot, ↓reduceIte]
    omega
  · by_cases hgt : G.dist x b < G.dist x a
    · simp only [hlt, hgt, ↓reduceIte]
      omega
    · simp only [hlt, hgt, ↓reduceIte]
      omega

/-- Across any edge `ab` of a finite connected graph `G`, the difference of Wiener transmissions
`D(b) - D(a)` equals `|W_{ab}| - |W_{ba}|`. -/
theorem wienerTransmission_sub_eq [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {a b : V} (hab : G.Adj a b) :
    wienerTransmission G b - wienerTransmission G a =
      ((closerSet G a b).ncard : ℤ) - ((closerSet G b a).ncard : ℤ) := by
  classical
  rw [wienerTransmission, wienerTransmission, ← Finset.sum_sub_distrib]
  have hsum :
      (∑ x : V, ((G.dist x b : ℤ) - (G.dist x a : ℤ))) =
        ∑ x : V, ((if G.dist x a < G.dist x b then (1 : ℤ) else 0) -
          (if G.dist x b < G.dist x a then (1 : ℤ) else 0)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact dist_sub_eq_closer_indicator hconn hab x
  rw [hsum, Finset.sum_sub_distrib]
  have h₁ : ((closerSet G a b).ncard : ℤ) =
      ∑ x : V, (if G.dist x a < G.dist x b then (1 : ℤ) else 0) :=
    @ncard_eq_sum_ite V _ (closerSet G a b) (fun x ↦ Nat.decLt (G.dist x a) (G.dist x b))
  have h₂ : ((closerSet G b a).ncard : ℤ) =
      ∑ x : V, (if G.dist x b < G.dist x a then (1 : ℤ) else 0) :=
    @ncard_eq_sum_ite V _ (closerSet G b a) (fun x ↦ Nat.decLt (G.dist x b) (G.dist x a))
  rw [h₁, h₂]

theorem IsKGNDB.wienerTransmission_step [Fintype V] {G : SimpleGraph V} {k γ : ℕ}
    (hG : IsKGNDB G k γ) {a b : V} (hab : G.Adj a b) :
    wienerTransmission G b - wienerTransmission G a = ((k : ℤ) - 1) * (γ : ℤ) ∨
      wienerTransmission G b - wienerTransmission G a = -(((k : ℤ) - 1) * (γ : ℤ)) := by
  rw [wienerTransmission_sub_eq hG.1 hab]
  rcases hG.2.2.2.2 hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · left
    rw [ha, hb]
    push_cast
    ring
  · right
    rw [ha, hb]
    push_cast
    ring

theorem IsKGNDB.dvd_wienerTransmission_sub [Fintype V] {G : SimpleGraph V} {k γ : ℕ}
    (hG : IsKGNDB G k γ) (u v : V) :
    (((k : ℤ) - 1) * (γ : ℤ)) ∣ (wienerTransmission G v - wienerTransmission G u) := by
  obtain ⟨p⟩ := hG.1 u v
  induction p with
  | nil =>
    simp
  | @cons x y z hxy rest ih =>
    have hsplit :
        wienerTransmission G z - wienerTransmission G x =
          (wienerTransmission G z - wienerTransmission G y) +
            (wienerTransmission G y - wienerTransmission G x) := by
      ring
    rw [hsplit]
    refine dvd_add ih ?_
    rcases hG.wienerTransmission_step hxy with hpos | hneg
    · rw [hpos]
    · rw [hneg]
      exact dvd_neg.mpr dvd_rfl

/-- **Theorem 2.1** (`\label{th2.1}` in `JART.tex`): Every finite connected `k`-GNDB graph with
`k ≥ 2` is bipartite. (See `Counterexamples.lean` for `K₃` showing `k ≥ 2` is necessary.) -/
theorem IsKGNDB.isBipartite [Finite V] {G : SimpleGraph V} {k γ : ℕ}
    (hG : IsKGNDB G k γ) (hk : 2 ≤ k) :
    G.IsBipartite := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let v₀ : V := Classical.choice hG.1.nonempty
  let m : ℤ := ((k : ℤ) - 1) * (γ : ℤ)
  have hm_pos : 0 < m := by
    have hk' : 0 < (k : ℤ) - 1 := by omega
    have hγ' : 0 < (γ : ℤ) := Nat.cast_pos.mpr hG.2.2.2.1
    exact mul_pos hk' hγ'
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  let colorFn : V → Fin 2 := fun u ↦
    if Even ((wienerTransmission G u - wienerTransmission G v₀) / m) then 0 else 1
  refine ⟨⟨colorFn, ?_⟩⟩
  intro u v huv
  change colorFn u ≠ colorFn v
  obtain ⟨qu, hqu⟩ := hG.dvd_wienerTransmission_sub v₀ u
  obtain ⟨qv, hqv⟩ := hG.dvd_wienerTransmission_sub v₀ v
  have hdiv_u : (wienerTransmission G u - wienerTransmission G v₀) / m = qu := by
    rw [hqu]
    exact Int.mul_ediv_cancel_left qu hm_ne
  have hdiv_v : (wienerTransmission G v - wienerTransmission G v₀) / m = qv := by
    rw [hqv]
    exact Int.mul_ediv_cancel_left qv hm_ne
  have hdiff : wienerTransmission G v - wienerTransmission G u = m * (qv - qu) := by
    calc
      wienerTransmission G v - wienerTransmission G u =
          (wienerTransmission G v - wienerTransmission G v₀) -
            (wienerTransmission G u - wienerTransmission G v₀) := by ring
      _ = m * qv - m * qu := by rw [hqv, hqu]
      _ = m * (qv - qu) := by ring
  have hstep : qv - qu = 1 ∨ qv - qu = -1 := by
    rcases hG.wienerTransmission_step huv with hpos | hneg
    · left
      have heq : m * (qv - qu) = m * 1 := by
        calc
          m * (qv - qu) = wienerTransmission G v - wienerTransmission G u := hdiff.symm
          _ = m := hpos
          _ = m * 1 := by ring
      exact mul_left_cancel₀ hm_ne heq
    · right
      have heq : m * (qv - qu) = m * (-1) := by
        calc
          m * (qv - qu) = wienerTransmission G v - wienerTransmission G u := hdiff.symm
          _ = -m := hneg
          _ = m * (-1) := by ring
      exact mul_left_cancel₀ hm_ne heq
  dsimp only [colorFn]
  rw [hdiv_u, hdiv_v]
  rcases hstep with h1 | hm1
  · have hqv_eq : qv = qu + 1 := by omega
    by_cases he : Even qu
    · simp [hqv_eq, he]
    · simp [hqv_eq, he]
  · have hqu_eq : qu = qv + 1 := by omega
    by_cases he : Even qv
    · simp [hqu_eq, he]
    · simp [hqu_eq, he]

/-- Specialization of Theorem 2.1 to `3`-GNDB graphs. -/
theorem IsThreeGNDB.isBipartite [Finite V] {G : SimpleGraph V} {γ : ℕ}
    (hG : IsThreeGNDB G γ) :
    G.IsBipartite :=
  IsKGNDB.isBipartite hG (by decide)

theorem coloring_fin2_eq_iff_even_walk {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    {u v : V} (p : G.Walk u v) :
    c u = c v ↔ Even p.length := by
  induction p with
  | nil =>
    simp
  | @cons x y z hxy rest ih =>
    have hne : (c x).val ≠ (c y).val := mt Fin.ext (c.valid hxy)
    have hlt_x : (c x).val < 2 := (c x).isLt
    have hlt_y : (c y).val < 2 := (c y).isLt
    have hlt_z : (c z).val < 2 := (c z).isLt
    rw [Walk.length_cons, Nat.even_add_one, ← ih, Fin.ext_iff, Fin.ext_iff]
    omega

/-- Corollary of Theorem 2.1: A `k`-GNDB graph (`k ≥ 2`) contains no closed walk (hence no cycle)
of odd length. -/
theorem IsKGNDB.not_odd_closed_walk [Finite V] {G : SimpleGraph V} {k γ : ℕ}
    (hG : IsKGNDB G k γ) (hk : 2 ≤ k) (u : V) (p : G.Walk u u) :
    ¬ Odd p.length := by
  obtain ⟨c⟩ := hG.isBipartite hk
  have hev : Even p.length := (coloring_fin2_eq_iff_even_walk c p).mp rfl
  exact Nat.not_odd_iff_even.mpr hev

end WienerAndBipartite

section LayersAndEquationTwo

variable {V : Type*}

theorem coloring_fin2_eq_iff_even_dist {G : SimpleGraph V} (hconn : G.Connected)
    (c : G.Coloring (Fin 2)) (u v : V) :
    c u = c v ↔ Even (G.dist u v) := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  rw [← hp]
  exact coloring_fin2_eq_iff_even_walk c p

theorem bipartite_dist_ne_of_adj {G : SimpleGraph V} (hconn : G.Connected)
    (hbip : G.IsBipartite) {a b : V} (hab : G.Adj a b) (x : V) :
    G.dist x a ≠ G.dist x b := by
  obtain ⟨c⟩ := hbip
  have hne : (c a).val ≠ (c b).val := mt Fin.ext (c.valid hab)
  intro heq
  have h₁ : c x = c a ↔ Even (G.dist x a) := coloring_fin2_eq_iff_even_dist hconn c x a
  have h₂ : c x = c b ↔ Even (G.dist x b) := coloring_fin2_eq_iff_even_dist hconn c x b
  rw [heq] at h₁
  have hiff : (c x).val = (c a).val ↔ (c x).val = (c b).val := by
    rw [← Fin.ext_iff, ← Fin.ext_iff]
    exact h₁.trans h₂.symm
  have hlt_x : (c x).val < 2 := (c x).isLt
  have hlt_a : (c a).val < 2 := (c a).isLt
  have hlt_b : (c b).val < 2 := (c b).isLt
  omega

theorem bipartite_closerSet_union {G : SimpleGraph V} (hconn : G.Connected)
    (hbip : G.IsBipartite) {a b : V} (hab : G.Adj a b) :
    closerSet G a b ∪ closerSet G b a = Set.univ := by
  ext x
  simp only [Set.mem_union, mem_closerSet, Set.mem_univ, iff_true]
  exact lt_or_gt_of_ne (bipartite_dist_ne_of_adj hconn hbip hab x)

theorem bipartite_closerSet_ncard_add [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hbip : G.IsBipartite) {a b : V} (hab : G.Adj a b) :
    (closerSet G a b).ncard + (closerSet G b a).ncard = Nat.card V := by
  have hunion := bipartite_closerSet_union hconn hbip hab
  have hdisj := disjoint_closerSet G a b
  have hcard : (closerSet G a b ∪ closerSet G b a).ncard =
      (closerSet G a b).ncard + (closerSet G b a).ncard :=
    Set.ncard_union_eq hdisj
  rw [← hcard, hunion, Set.ncard_univ]

/-- Every finite `k`-GNDB graph with `k ≥ 2` has `(k + 1) * γ` vertices (`Nat.card V`). -/
theorem IsKGNDB.natCard_vertices_eq [Finite V] {G : SimpleGraph V} {k γ : ℕ}
    (hG : IsKGNDB G k γ) (hk : 2 ≤ k) :
    Nat.card V = (k + 1) * γ := by
  have hbip := hG.isBipartite hk
  obtain ⟨a, b, hab⟩ := exists_adj_of_ne_bot hG.2.1
  have hsum := bipartite_closerSet_ncard_add hG.1 hbip hab
  rcases hG.2.2.2.2 hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · rw [← hsum, ha, hb]
    ring
  · rw [← hsum, ha, hb]
    ring

/-- `Fintype.card` version of `IsKGNDB.natCard_vertices_eq`. -/
theorem IsKGNDB.card_vertices_eq [Fintype V] {G : SimpleGraph V} {k γ : ℕ}
    (hG : IsKGNDB G k γ) (hk : 2 ≤ k) :
    Fintype.card V = (k + 1) * γ := by
  rw [← Nat.card_eq_fintype_card]
  exact hG.natCard_vertices_eq hk

/-- Every finite `3`-GNDB graph with parameter `γ` has `4 * γ` vertices. -/
theorem IsThreeGNDB.natCard_vertices_eq [Finite V] {G : SimpleGraph V} {γ : ℕ}
    (hG : IsThreeGNDB G γ) :
    Nat.card V = 4 * γ := by
  simpa using IsKGNDB.natCard_vertices_eq hG (by decide)

/-- `Fintype.card` version of `IsThreeGNDB.natCard_vertices_eq`. -/
theorem IsThreeGNDB.card_vertices_eq [Fintype V] {G : SimpleGraph V} {γ : ℕ}
    (hG : IsThreeGNDB G γ) :
    Fintype.card V = 4 * γ := by
  rw [← Nat.card_eq_fintype_card]
  exact hG.natCard_vertices_eq

theorem dist_le_diam_of_connected [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (u v : V) :
    G.dist u v ≤ G.diam := by
  have hnt : G.ediam ≠ ⊤ := by
    by_cases hsub : Subsingleton V
    · have : Subsingleton V := hsub
      rw [ediam_eq_zero_of_subsingleton]
      exact ENat.zero_ne_top
    · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
      exact (diam_eq_zero_iff_ediam_eq_top.not).mp ((connected_iff_diam_ne_zero).mp hconn)
  exact dist_le_diam hnt

theorem IsKGNDB.two_le_diam [Finite V] {G : SimpleGraph V} {k γ : ℕ}
    (hG : IsKGNDB G k γ) (hk : 2 ≤ k) :
    2 ≤ G.diam := by
  obtain ⟨u, v, huv⟩ := exists_adj_of_ne_bot hG.2.1
  obtain ⟨a, b, hab, hcard⟩ : ∃ a b : V, G.Adj a b ∧ (closerSet G a b).ncard = k * γ := by
    rcases hG.2.2.2.2 huv with ⟨h₁, _⟩ | ⟨h₁, _⟩
    · exact ⟨u, v, huv, h₁⟩
    · exact ⟨v, u, huv.symm, h₁⟩
  have hge2 : 2 ≤ (closerSet G a b).ncard := by
    have hγ : 1 ≤ γ := hG.2.2.2.1
    calc
      2 = 2 * 1 := by ring
      _ ≤ k * γ := Nat.mul_le_mul hk hγ
      _ = (closerSet G a b).ncard := hcard.symm
  have hex : ∃ x ∈ closerSet G a b, x ≠ a := by
    by_contra hall
    push Not at hall
    have hsub : closerSet G a b ⊆ {a} := fun x hx ↦ Set.mem_singleton_iff.mpr (hall x hx)
    have hle1 : (closerSet G a b).ncard ≤ ({a} : Set V).ncard := Set.ncard_le_ncard hsub
    rw [Set.ncard_singleton] at hle1
    omega
  obtain ⟨x, hx, hxa⟩ := hex
  have hpos : 0 < G.dist x a := hG.1.pos_dist_of_ne hxa
  have hlt : G.dist x a < G.dist x b := hx
  have hxb_ge : 2 ≤ G.dist x b := by omega
  exact hxb_ge.trans (dist_le_diam_of_connected hG.1 x b)

theorem mem_closerSet_iff_dist_eq_succ_of_bipartite {G : SimpleGraph V} (hconn : G.Connected)
    (hbip : G.IsBipartite) {a b : V} (hab : G.Adj a b) (x : V) :
    x ∈ closerSet G a b ↔ G.dist x b = G.dist x a + 1 := by
  have ht₁ : G.dist x b ≤ G.dist x a + G.dist a b := hconn.dist_triangle
  have ht₂ : G.dist x a ≤ G.dist x b + G.dist b a := hconn.dist_triangle
  rw [dist_eq_one_iff_adj.mpr hab] at ht₁
  rw [dist_eq_one_iff_adj.mpr hab.symm] at ht₂
  have hne := bipartite_dist_ne_of_adj hconn hbip hab x
  rw [mem_closerSet]
  omega

/-- Layer decomposition in Section 2 (above Equation (2)):
`W_{ab} = {a} ∪ ⋃_{i=1}^{d-1} D^i_{i+1}(a, b)`. -/
theorem closerSet_eq_singleton_union_layers [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite) {a b : V} (hab : G.Adj a b) :
    closerSet G a b =
      {a} ∪ ⋃ i ∈ Finset.Icc 1 (G.diam - 1), distLayer G i (i + 1) a b := by
  ext x
  rw [mem_closerSet_iff_dist_eq_succ_of_bipartite hconn hbip hab x]
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_Icc, mem_distLayer]
  constructor
  · intro hxb
    by_cases hxa : x = a
    · exact Or.inl hxa
    · right
      have hpos : 1 ≤ G.dist x a := hconn.pos_dist_of_ne hxa
      have hle_diam : G.dist x b ≤ G.diam := dist_le_diam_of_connected hconn x b
      refine ⟨G.dist x a, ⟨hpos, ?_⟩, rfl, hxb⟩
      omega
  · rintro (rfl | ⟨i, _, hi, hxb⟩)
    · simp [dist_eq_one_iff_adj.mpr hab]
    · omega

theorem closerSet_ncard_eq_one_add_sum_layers [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite) {a b : V} (hab : G.Adj a b) :
    (closerSet G a b).ncard =
      1 + ∑ i ∈ Finset.Icc 1 (G.diam - 1), (distLayer G i (i + 1) a b).ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let U : Set V := ⋃ i ∈ Finset.Icc 1 (G.diam - 1), distLayer G i (i + 1) a b
  have hdisj_a : Disjoint ({a} : Set V) U := by
    rw [Set.disjoint_singleton_left]
    simp only [U, Set.mem_iUnion, Finset.mem_Icc, mem_distLayer, dist_self]
    rintro ⟨i, ⟨hi, _⟩, h0, _⟩
    omega
  have hpw : (Finset.Icc 1 (G.diam - 1) : Set ℕ).PairwiseDisjoint
      (fun i ↦ distLayer G i (i + 1) a b) := by
    intro i _ j _ hij
    change Disjoint (distLayer G i (i + 1) a b) (distLayer G j (j + 1) a b)
    rw [Set.disjoint_left]
    intro x hxi hxj
    exact hij (hxi.1.symm.trans hxj.1)
  have hU_card : U.ncard =
      ∑ i ∈ Finset.Icc 1 (G.diam - 1), (distLayer G i (i + 1) a b).ncard := by
    let f : ℕ → Finset V := fun i ↦ Finset.univ.filter (· ∈ distLayer G i (i + 1) a b)
    have hf_disj : (Finset.Icc 1 (G.diam - 1) : Set ℕ).PairwiseDisjoint f := by
      intro i hi j hj hij
      change Disjoint (f i) (f j)
      rw [Finset.disjoint_left]
      intro x hxi hxj
      simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
      exact Set.disjoint_left.mp (hpw hi hj hij) hxi hxj
    let B : Finset V := (Finset.Icc 1 (G.diam - 1)).biUnion f
    have hB_coe : (B : Set V) = U := by
      ext x
      simp [B, U, f]
    rw [← hB_coe, Set.ncard_coe_finset, Finset.card_biUnion hf_disj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfi : ((f i : Set V)).ncard = (f i).card := Set.ncard_coe_finset (f i)
    have hfi_eq : (f i : Set V) = distLayer G i (i + 1) a b := by
      ext x
      simp [f]
    rw [← hfi, hfi_eq]
  rw [closerSet_eq_singleton_union_layers hconn hbip hab]
  change ({a} ∪ U).ncard = 1 + _
  rw [Set.ncard_union_eq hdisj_a, Set.ncard_singleton, hU_card]

/-- **Equation (2)** in Section 2 (`JART.tex`, line 86): For a `3`-GNDB graph `G` and any
consistently oriented edge `(a, b)` (`|W_{ab}| = 3 |W_{ba}|`),
`∑_{i=1}^{d-1} |D^i_{i+1}(a, b)| = 3 ∑_{i=1}^{d-1} |D^{i+1}_i(a, b)| + 2`. -/
theorem distLayer_sum_eq_three_mul_add_two [Finite V] {G : SimpleGraph V} {γ : ℕ}
    (hG : IsThreeGNDB G γ) {a b : V} (hcons : IsThreeConsistentEdge G a b) :
    (∑ i ∈ Finset.Icc 1 (G.diam - 1), (distLayer G i (i + 1) a b).ncard) =
      3 * (∑ i ∈ Finset.Icc 1 (G.diam - 1), (distLayer G (i + 1) i a b).ncard) + 2 := by
  have hbip := hG.isBipartite
  have hab := hcons.1
  have hcard_ab := closerSet_ncard_eq_one_add_sum_layers hG.1 hbip hab
  have hcard_ba := closerSet_ncard_eq_one_add_sum_layers hG.1 hbip hab.symm
  have hswap : ∀ i : ℕ, distLayer G i (i + 1) b a = distLayer G (i + 1) i a b := by
    intro i
    ext x
    simp [and_comm]
  have hsum_swap :
      (∑ i ∈ Finset.Icc 1 (G.diam - 1), (distLayer G i (i + 1) b a).ncard) =
        ∑ i ∈ Finset.Icc 1 (G.diam - 1), (distLayer G (i + 1) i a b).ncard := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hswap i]
  rw [hsum_swap] at hcard_ba
  have hrel := hcons.2
  omega

end LayersAndEquationTwo

section TheoremTwoTwoAndCompleteBipartite

variable {V : Type*}

theorem neighborSet_eq_insert_distLayer_one_two {G : SimpleGraph V} (hconn : G.Connected)
    (hbip : G.IsBipartite) {a b : V} (hab : G.Adj a b) :
    G.neighborSet a = {b} ∪ distLayer G 1 2 a b := by
  ext x
  simp only [mem_neighborSet, Set.mem_union, Set.mem_singleton_iff, mem_distLayer]
  constructor
  · intro hax
    by_cases hxb : x = b
    · exact Or.inl hxb
    · right
      have hd1 : G.dist x a = 1 := dist_eq_one_iff_adj.mpr hax.symm
      have hne_dist := bipartite_dist_ne_of_adj hconn hbip hab x
      have ht : G.dist x b ≤ G.dist x a + G.dist a b := hconn.dist_triangle
      rw [hd1, dist_eq_one_iff_adj.mpr hab] at ht
      have hpos : 1 ≤ G.dist x b := hconn.pos_dist_of_ne hxb
      refine ⟨hd1, ?_⟩
      omega
  · rintro (rfl | ⟨hd1, _⟩)
    · exact hab
    · exact (dist_eq_one_iff_adj.mp hd1).symm

theorem neighborSet_ncard_eq_distLayer_add_one [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite) {a b : V} (hab : G.Adj a b) :
    (G.neighborSet a).ncard = (distLayer G 1 2 a b).ncard + 1 := by
  have hdisj : Disjoint ({b} : Set V) (distLayer G 1 2 a b) := by
    rw [Set.disjoint_singleton_left, mem_distLayer, dist_self]
    rintro ⟨_, h2⟩
    omega
  rw [neighborSet_eq_insert_distLayer_one_two hconn hbip hab,
    Set.ncard_union_eq hdisj, Set.ncard_singleton, add_comm]

theorem degree_eq_neighborSet_ncard [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) :
    G.degree a = (G.neighborSet a).ncard := by
  have hcoe : ((G.neighborFinset a : Set V)).ncard = (G.neighborFinset a).card :=
    Set.ncard_coe_finset (G.neighborFinset a)
  rw [G.coe_neighborFinset a] at hcoe
  rw [← G.card_neighborFinset_eq_degree, hcoe]

/-- **Theorem 2.2** (`\label{th2.2}` in `JART.tex`, consistent edge orientation): If `G` is a
finite `3`-GNDB graph with diameter `2`, then `G.degree a = 3 * G.degree b` for every consistently
oriented edge `(a, b)` (`|W_{ab}| = 3 |W_{ba}|`). -/
theorem degree_eq_three_mul_degree_of_consistent [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {γ : ℕ} (hG : IsThreeGNDB G γ) (hdiam : G.diam = 2)
    {a b : V} (hcons : IsThreeConsistentEdge G a b) :
    G.degree a = 3 * G.degree b := by
  have hbip := hG.isBipartite
  have hab := hcons.1
  have heq2 := distLayer_sum_eq_three_mul_add_two hG hcons
  rw [hdiam] at heq2
  have hicc : Finset.Icc 1 (2 - 1) = ({1} : Finset ℕ) := rfl
  rw [hicc, Finset.sum_singleton, Finset.sum_singleton] at heq2
  change (distLayer G 1 2 a b).ncard = 3 * (distLayer G 2 1 a b).ncard + 2 at heq2
  have hda : G.degree a = (distLayer G 1 2 a b).ncard + 1 := by
    rw [degree_eq_neighborSet_ncard, neighborSet_ncard_eq_distLayer_add_one hG.1 hbip hab]
  have hdb : G.degree b = (distLayer G 2 1 a b).ncard + 1 := by
    have hswap : distLayer G 1 2 b a = distLayer G 2 1 a b := by
      ext x
      simp [and_comm]
    rw [degree_eq_neighborSet_ncard, neighborSet_ncard_eq_distLayer_add_one hG.1 hbip hab.symm,
      hswap]
  omega

/-- **Theorem 2.2** (`\label{th2.2}` in `JART.tex`, unoriented edge form): If `G` is a finite
`3`-GNDB graph with diameter `2`, then for every adjacent pair `a, b`, either
`G.degree a = 3 * G.degree b` or `G.degree b = 3 * G.degree a`. -/
theorem degree_eq_three_mul_or_symm_of_diam_eq_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {γ : ℕ} (hG : IsThreeGNDB G γ) (hdiam : G.diam = 2)
    {a b : V} (hab : G.Adj a b) :
    G.degree a = 3 * G.degree b ∨ G.degree b = 3 * G.degree a := by
  rcases hG.2.2.2.2 hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · left
    exact degree_eq_three_mul_degree_of_consistent hG hdiam ⟨hab, by rw [ha, hb]⟩
  · right
    exact degree_eq_three_mul_degree_of_consistent hG hdiam ⟨hab.symm, by rw [hb, ha]⟩

/-- Decidability-free neighbor-cardinality version of Theorem 2.2. -/
theorem neighborSet_ncard_eq_three_mul_of_consistent [Finite V] {G : SimpleGraph V} {γ : ℕ}
    (hG : IsThreeGNDB G γ) (hdiam : G.diam = 2)
    {a b : V} (hcons : IsThreeConsistentEdge G a b) :
    (G.neighborSet a).ncard = 3 * (G.neighborSet b).ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [← degree_eq_neighborSet_ncard, ← degree_eq_neighborSet_ncard]
  exact degree_eq_three_mul_degree_of_consistent hG hdiam hcons

/-- General isomorphism builder: any graph whose vertex set partitions into disjoint independent
sets `S` (`|S| = m`) and `T` (`|T| = n`) with all cross-edges present is isomorphic to
`completeBipartiteGraph (Fin m) (Fin n)`. -/
theorem iso_completeBipartiteGraph_of_bipartition [Finite V] {G : SimpleGraph V}
    {S T : Set V} {m n : ℕ} (hdisj : Disjoint S T) (hunion : S ∪ T = Set.univ)
    (hm : S.ncard = m) (hn : T.ncard = n)
    (hindS : ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → ¬ G.Adj u v)
    (hindT : ∀ ⦃u v : V⦄, u ∈ T → v ∈ T → ¬ G.Adj u v)
    (hcomp : ∀ ⦃u v : V⦄, u ∈ S → v ∈ T → G.Adj u v) :
    Nonempty (G ≃g completeBipartiteGraph (Fin m) (Fin n)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hScard : Fintype.card S = m := by
    rw [← Nat.card_eq_fintype_card]
    exact hm
  have hTcard : Fintype.card T = n := by
    rw [← Nat.card_eq_fintype_card]
    exact hn
  let eS : S ≃ Fin m := Fintype.equivOfCardEq (by simp [hScard])
  let eT : T ≃ Fin n := Fintype.equivOfCardEq (by simp [hTcard])
  let splitEquiv : V ≃ S ⊕ T :=
    { toFun := fun v ↦
        if hv : v ∈ S then Sum.inl ⟨v, hv⟩
        else Sum.inr ⟨v, by
          have hall : v ∈ S ∪ T := by rw [hunion]; trivial
          rcases hall with hS | hT
          · exact False.elim (hv hS)
          · exact hT⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v ↦ by
        by_cases hv : v ∈ S
        · simp [hv]
        · simp [hv]
      right_inv := fun x ↦ by
        rcases x with ⟨v, hv⟩ | ⟨v, hv⟩
        · simp [hv]
        · have hnotS : v ∉ S := Set.disjoint_right.mp hdisj hv
          simp [hnotS] }
  let totalEquiv : V ≃ Fin m ⊕ Fin n := splitEquiv.trans (Equiv.sumCongr eS eT)
  have hiso_rev : completeBipartiteGraph (Fin m) (Fin n) ≃g G := by
    refine ⟨totalEquiv.symm, ?_⟩
    intro x y
    rcases x with a | b
    · rcases y with a' | b'
      · have h₁ : totalEquiv.symm (Sum.inl a) = (eS.symm a : V) := rfl
        have h₂ : totalEquiv.symm (Sum.inl a') = (eS.symm a' : V) := rfl
        simp [h₁, h₂, hindS (eS.symm a).prop (eS.symm a').prop]
      · have h₁ : totalEquiv.symm (Sum.inl a) = (eS.symm a : V) := rfl
        have h₂ : totalEquiv.symm (Sum.inr b') = (eT.symm b' : V) := rfl
        simp [h₁, h₂, hcomp (eS.symm a).prop (eT.symm b').prop]
    · rcases y with a' | b'
      · have h₁ : totalEquiv.symm (Sum.inr b) = (eT.symm b : V) := rfl
        have h₂ : totalEquiv.symm (Sum.inl a') = (eS.symm a' : V) := rfl
        simp [h₁, h₂, (hcomp (eS.symm a').prop (eT.symm b).prop).symm]
      · have h₁ : totalEquiv.symm (Sum.inr b) = (eT.symm b : V) := rfl
        have h₂ : totalEquiv.symm (Sum.inr b') = (eT.symm b' : V) := rfl
        simp [h₁, h₂, hindT (eT.symm b).prop (eT.symm b').prop]
  exact ⟨hiso_rev.symm⟩

theorem connected_completeBipartiteGraph {α β : Type*} [Nonempty α] [Nonempty β] :
    (completeBipartiteGraph α β).Connected := by
  let a₀ : α := Classical.arbitrary α
  let b₀ : β := Classical.arbitrary β
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨Sum.inl a₀⟩ }
  have reach_a₀ : ∀ x : α ⊕ β, (completeBipartiteGraph α β).Reachable (Sum.inl a₀) x := by
    rintro (a | b)
    · have h₁ : (completeBipartiteGraph α β).Adj (Sum.inl a₀) (Sum.inr b₀) := by simp
      have h₂ : (completeBipartiteGraph α β).Adj (Sum.inr b₀) (Sum.inl a) := by simp
      exact h₁.reachable.trans h₂.reachable
    · have h₁ : (completeBipartiteGraph α β).Adj (Sum.inl a₀) (Sum.inr b) := by simp
      exact h₁.reachable
  exact (reach_a₀ u).symm.trans (reach_a₀ v)

theorem dist_completeBipartiteGraph_inl_inr {α β : Type*} (a : α) (b : β) :
    (completeBipartiteGraph α β).dist (Sum.inl a) (Sum.inr b) = 1 := by
  rw [dist_eq_one_iff_adj]
  simp

theorem dist_completeBipartiteGraph_inr_inl {α β : Type*} (b : β) (a : α) :
    (completeBipartiteGraph α β).dist (Sum.inr b) (Sum.inl a) = 1 := by
  rw [dist_eq_one_iff_adj]
  simp

theorem dist_completeBipartiteGraph_inl_inl {α β : Type*} [Nonempty β]
    {a₁ a₂ : α} (hne : a₁ ≠ a₂) :
    (completeBipartiteGraph α β).dist (Sum.inl a₁) (Sum.inl a₂) = 2 := by
  have hconn : (completeBipartiteGraph α β).Connected :=
    @connected_completeBipartiteGraph α β ⟨a₁⟩ _
  let b₀ : β := Classical.arbitrary β
  have hw : (completeBipartiteGraph α β).dist (Sum.inl a₁) (Sum.inl a₂) ≤ 2 := by
    have h₁ : (completeBipartiteGraph α β).Adj (Sum.inl a₁) (Sum.inr b₀) := by simp
    have h₂ : (completeBipartiteGraph α β).Adj (Sum.inr b₀) (Sum.inl a₂) := by simp
    exact dist_le (Walk.cons h₁ (Walk.cons h₂ Walk.nil))
  have hgt1 : 1 < (completeBipartiteGraph α β).dist (Sum.inl a₁) (Sum.inl a₂) := by
    refine hconn.one_lt_dist_of_ne_of_not_adj ?_ (by simp)
    intro heq
    exact hne (Sum.inl.inj heq)
  omega

theorem dist_completeBipartiteGraph_inr_inr {α β : Type*} [Nonempty α]
    {b₁ b₂ : β} (hne : b₁ ≠ b₂) :
    (completeBipartiteGraph α β).dist (Sum.inr b₁) (Sum.inr b₂) = 2 := by
  have hconn : (completeBipartiteGraph α β).Connected :=
    @connected_completeBipartiteGraph α β _ ⟨b₁⟩
  let a₀ : α := Classical.arbitrary α
  have hw : (completeBipartiteGraph α β).dist (Sum.inr b₁) (Sum.inr b₂) ≤ 2 := by
    have h₁ : (completeBipartiteGraph α β).Adj (Sum.inr b₁) (Sum.inl a₀) := by simp
    have h₂ : (completeBipartiteGraph α β).Adj (Sum.inl a₀) (Sum.inr b₂) := by simp
    exact dist_le (Walk.cons h₁ (Walk.cons h₂ Walk.nil))
  have hgt1 : 1 < (completeBipartiteGraph α β).dist (Sum.inr b₁) (Sum.inr b₂) := by
    refine hconn.one_lt_dist_of_ne_of_not_adj ?_ (by simp)
    intro heq
    exact hne (Sum.inr.inj heq)
  omega

theorem closerSet_completeBipartiteGraph_inl_inr {α β : Type*} [Nonempty α] [Nonempty β]
    (a : α) (b : β) :
    closerSet (completeBipartiteGraph α β) (Sum.inl a) (Sum.inr b) =
      {Sum.inl a} ∪ Sum.inr '' {b' : β | b' ≠ b} := by
  ext x
  rcases x with a' | b'
  · simp only [mem_closerSet, Set.mem_union, Set.mem_singleton_iff, Sum.inl.injEq,
      Set.mem_image, reduceCtorEq, and_false, exists_false, or_false]
    by_cases ha : a' = a
    · subst ha
      simp [dist_completeBipartiteGraph_inl_inr]
    · rw [dist_completeBipartiteGraph_inl_inl ha, dist_completeBipartiteGraph_inl_inr]
      simp [ha]
  · simp only [mem_closerSet, Set.mem_union, Set.mem_singleton_iff, reduceCtorEq,
      Set.mem_image, Set.mem_ofPred_eq, Sum.inr.injEq, exists_eq_right, false_or]
    by_cases hb : b' = b
    · subst hb
      simp [dist_completeBipartiteGraph_inr_inl]
    · rw [dist_completeBipartiteGraph_inr_inl, dist_completeBipartiteGraph_inr_inr hb]
      simp [hb]

theorem closerSet_completeBipartiteGraph_inr_inl {α β : Type*} [Nonempty α] [Nonempty β]
    (b : β) (a : α) :
    closerSet (completeBipartiteGraph α β) (Sum.inr b) (Sum.inl a) =
      {Sum.inr b} ∪ Sum.inl '' {a' : α | a' ≠ a} := by
  ext x
  rcases x with a' | b'
  · simp only [mem_closerSet, Set.mem_union, Set.mem_singleton_iff, reduceCtorEq,
      Set.mem_image, Set.mem_ofPred_eq, Sum.inl.injEq, exists_eq_right, false_or]
    by_cases ha : a' = a
    · subst ha
      simp [dist_completeBipartiteGraph_inl_inr]
    · rw [dist_completeBipartiteGraph_inl_inr, dist_completeBipartiteGraph_inl_inl ha]
      simp [ha]
  · simp only [mem_closerSet, Set.mem_union, Set.mem_singleton_iff, Sum.inr.injEq,
      Set.mem_image, reduceCtorEq, and_false, exists_false, or_false]
    by_cases hb : b' = b
    · subst hb
      simp [dist_completeBipartiteGraph_inr_inl]
    · rw [dist_completeBipartiteGraph_inr_inr hb, dist_completeBipartiteGraph_inr_inl]
      simp [hb]

theorem closerSet_ncard_completeBipartiteGraph_inl_inr {α β : Type*} [Fintype β]
    [Nonempty α] [Nonempty β] (a : α) (b : β) :
    (closerSet (completeBipartiteGraph α β) (Sum.inl a) (Sum.inr b)).ncard =
      Fintype.card β := by
  have hdisj : Disjoint ({Sum.inl a} : Set (α ⊕ β)) (Sum.inr '' {b' : β | b' ≠ b}) := by
    rw [Set.disjoint_singleton_left]
    simp
  rw [closerSet_completeBipartiteGraph_inl_inr a b, Set.ncard_union_eq hdisj,
    Set.ncard_singleton, Set.ncard_image_of_injective _ Sum.inr_injective]
  have hcompl : {b' : β | b' ≠ b} = ({b} : Set β)ᶜ := by
    ext b'
    simp
  rw [hcompl, Set.ncard_compl, Set.ncard_singleton]
  have hpos : 1 ≤ Fintype.card β := Fintype.card_pos
  have hnat : Nat.card β = Fintype.card β := Nat.card_eq_fintype_card
  omega

theorem closerSet_ncard_completeBipartiteGraph_inr_inl {α β : Type*} [Fintype α]
    [Nonempty α] [Nonempty β] (b : β) (a : α) :
    (closerSet (completeBipartiteGraph α β) (Sum.inr b) (Sum.inl a)).ncard =
      Fintype.card α := by
  have hdisj : Disjoint ({Sum.inr b} : Set (α ⊕ β)) (Sum.inl '' {a' : α | a' ≠ a}) := by
    rw [Set.disjoint_singleton_left]
    simp
  rw [closerSet_completeBipartiteGraph_inr_inl b a, Set.ncard_union_eq hdisj,
    Set.ncard_singleton, Set.ncard_image_of_injective _ Sum.inl_injective]
  have hcompl : {a' : α | a' ≠ a} = ({a} : Set α)ᶜ := by
    ext a'
    simp
  rw [hcompl, Set.ncard_compl, Set.ncard_singleton]
  have hpos : 1 ≤ Fintype.card α := Fintype.card_pos
  have hnat : Nat.card α = Fintype.card α := Nat.card_eq_fintype_card
  omega

/-- Every complete bipartite graph `K_{n, k*n}` (`n ≥ 1`, `k ≥ 1`) is `k`-GNDB with `γ = n`. -/
theorem isKGNDB_completeBipartiteGraph {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    IsKGNDB (completeBipartiteGraph (Fin n) (Fin (k * n))) k n := by
  have hneL : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hneR : Nonempty (Fin (k * n)) := ⟨⟨0, Nat.mul_pos hk hn⟩⟩
  have hconn := @connected_completeBipartiteGraph (Fin n) (Fin (k * n)) hneL hneR
  have hnt : Nontrivial (Fin n ⊕ Fin (k * n)) :=
    ⟨⟨Sum.inl ⟨0, hn⟩, Sum.inr ⟨0, Nat.mul_pos hk hn⟩, by simp⟩⟩
  have hne_bot := ne_bot_of_connected_nontrivial hconn
  refine ⟨hconn, hne_bot, hk, hn, ?_⟩
  intro u v huv
  rcases u with a | b
  · rcases v with a' | b'
    · simp at huv
    · left
      rw [closerSet_ncard_completeBipartiteGraph_inl_inr,
        closerSet_ncard_completeBipartiteGraph_inr_inl]
      simp
  · rcases v with a' | b'
    · right
      rw [closerSet_ncard_completeBipartiteGraph_inl_inr,
        closerSet_ncard_completeBipartiteGraph_inr_inl]
      simp
    · simp at huv

/-- In particular, for every `n ≥ 1`, `K_{n, 3n}` is a `3`-GNDB graph with `γ = n`. -/
theorem isThreeGNDB_completeBipartiteGraph {n : ℕ} (hn : 0 < n) :
    IsThreeGNDB (completeBipartiteGraph (Fin n) (Fin (3 * n))) n :=
  isKGNDB_completeBipartiteGraph (by decide) hn

/-- For every `k ≥ 2` and `n ≥ 1`, `K_{n, k*n}` has diameter `2`. -/
theorem diam_completeBipartiteGraph_eq_two {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) :
    (completeBipartiteGraph (Fin n) (Fin (k * n))).diam = 2 := by
  have hneL : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hkn : 2 ≤ k * n := by
    calc
      2 = 2 * 1 := by ring
      _ ≤ k * n := Nat.mul_le_mul hk hn
  let b₀ : Fin (k * n) := ⟨0, by omega⟩
  let b₁ : Fin (k * n) := ⟨1, by omega⟩
  have hconn : (completeBipartiteGraph (Fin n) (Fin (k * n))).Connected :=
    @connected_completeBipartiteGraph (Fin n) (Fin (k * n)) hneL ⟨b₀⟩
  have hge2 : 2 ≤ (completeBipartiteGraph (Fin n) (Fin (k * n))).diam := by
    have hb_ne : b₀ ≠ b₁ := by
      intro h
      have hv : b₀.val = b₁.val := congrArg Fin.val h
      simp [b₀, b₁] at hv
    have hd2 : (completeBipartiteGraph (Fin n) (Fin (k * n))).dist (Sum.inr b₀) (Sum.inr b₁) = 2 :=
      dist_completeBipartiteGraph_inr_inr hb_ne
    rw [← hd2]
    exact dist_le_diam_of_connected hconn (Sum.inr b₀) (Sum.inr b₁)
  have hle2 : (completeBipartiteGraph (Fin n) (Fin (k * n))).diam ≤ 2 := by
    have hediam : (completeBipartiteGraph (Fin n) (Fin (k * n))).ediam ≤ 2 := by
      rw [ediam_le_iff]
      intro x y
      rw [← (hconn x y).coe_dist_eq_edist]
      suffices h : (completeBipartiteGraph (Fin n) (Fin (k * n))).dist x y ≤ 2 by
        exact_mod_cast h
      rcases x with a₁ | r₁
      · rcases y with a₂ | r₂
        · by_cases heq : a₁ = a₂
          · subst heq
            simp
          · have hd := @dist_completeBipartiteGraph_inl_inl (Fin n) (Fin (k * n)) ⟨b₀⟩ a₁ a₂ heq
            omega
        · rw [dist_completeBipartiteGraph_inl_inr]
          omega
      · rcases y with a₂ | r₂
        · rw [dist_completeBipartiteGraph_inr_inl]
          omega
        · by_cases heq : r₁ = r₂
          · subst heq
            simp
          · rw [dist_completeBipartiteGraph_inr_inr heq]
    have htop : ((2 : ℕ) : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top 2
    exact ENat.toNat_le_toNat hediam htop
  omega

/-- **Lemma 2.3** (`\label{lem2.3}` in `JART.tex`, full `↔` characterization with fixed `γ`):
A finite graph `G` is `3`-GNDB with parameter `γ` and diameter `2` if and only if `γ > 0` and
`G` is isomorphic to `K_{γ, 3γ}` (`completeBipartiteGraph (Fin γ) (Fin (3 * γ))`). -/
theorem isThreeGNDB_and_diam_eq_two_iff [Finite V] {G : SimpleGraph V} {γ : ℕ} :
    (IsThreeGNDB G γ ∧ G.diam = 2) ↔
      (0 < γ ∧ Nonempty (G ≃g completeBipartiteGraph (Fin γ) (Fin (3 * γ)))) := by
  constructor
  · rintro ⟨hG, hdiam⟩
    refine ⟨hG.2.2.2.1, ?_⟩
    have hbip := hG.isBipartite
    obtain ⟨c⟩ := hbip
    obtain ⟨u₀, v₀, huv₀⟩ := exists_adj_of_ne_bot hG.2.1
    obtain ⟨a₀, b₀, hcons⟩ : ∃ a₀ b₀ : V, IsThreeConsistentEdge G a₀ b₀ := by
      rcases hG.2.2.2.2 huv₀ with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact ⟨u₀, v₀, huv₀, by rw [ha, hb]⟩
      · exact ⟨v₀, u₀, huv₀.symm, by rw [hb, ha]⟩
    let S : Set V := {x : V | c x = c b₀}
    let T : Set V := {x : V | c x = c a₀}
    have hne_col : c a₀ ≠ c b₀ := c.valid hcons.1
    have hdisj : Disjoint S T := by
      rw [Set.disjoint_left]
      intro x hxS hxT
      exact hne_col (hxT.symm.trans hxS)
    have hunion : S ∪ T = Set.univ := by
      ext x
      simp only [S, T, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, Fin.ext_iff]
      have hne_val : (c a₀).val ≠ (c b₀).val := mt Fin.ext hne_col
      have hx_lt : (c x).val < 2 := (c x).isLt
      have ha_lt : (c a₀).val < 2 := (c a₀).isLt
      have hb_lt : (c b₀).val < 2 := (c b₀).isLt
      omega
    have hindS : ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → ¬ G.Adj u v := by
      intro u v hu hv hadj
      exact c.valid hadj (hu.trans hv.symm)
    have hindT : ∀ ⦃u v : V⦄, u ∈ T → v ∈ T → ¬ G.Adj u v := by
      intro u v hu hv hadj
      exact c.valid hadj (hu.trans hv.symm)
    have hcomp : ∀ ⦃u v : V⦄, u ∈ S → v ∈ T → G.Adj u v := by
      intro u v hu hv
      have hcu_ne : c u ≠ c v := by
        rw [hu, hv]
        exact hne_col.symm
      have hnot_even : ¬ Even (G.dist u v) := by
        rw [← coloring_fin2_eq_iff_even_dist hG.1 c u v]
        exact hcu_ne
      rw [Nat.not_even_iff_odd] at hnot_even
      obtain ⟨t, ht⟩ := hnot_even
      have hle2 : G.dist u v ≤ 2 := by
        rw [← hdiam]
        exact dist_le_diam_of_connected hG.1 u v
      have hd1 : G.dist u v = 1 := by omega
      exact dist_eq_one_iff_adj.mp hd1
    have hnb_a₀ : G.neighborSet a₀ = S := by
      ext x
      simp only [mem_neighborSet]
      constructor
      · intro hadj
        have hx_mem : x ∈ S ∪ T := by rw [hunion]; trivial
        rcases hx_mem with hxS | hxT
        · exact hxS
        · exact False.elim (hindT (show a₀ ∈ T from rfl) hxT hadj)
      · intro hxS
        exact (hcomp hxS (show a₀ ∈ T from rfl)).symm
    have hnb_b₀ : G.neighborSet b₀ = T := by
      ext x
      simp only [mem_neighborSet]
      constructor
      · intro hadj
        have hx_mem : x ∈ S ∪ T := by rw [hunion]; trivial
        rcases hx_mem with hxS | hxT
        · exact False.elim (hindS (show b₀ ∈ S from rfl) hxS hadj)
        · exact hxT
      · intro hxT
        exact hcomp (show b₀ ∈ S from rfl) hxT
    have hdeg_rel := neighborSet_ncard_eq_three_mul_of_consistent hG hdiam hcons
    rw [hnb_a₀, hnb_b₀] at hdeg_rel
    have hsum_ST : S.ncard + T.ncard = 4 * γ := by
      rw [← Set.ncard_union_eq hdisj, hunion, Set.ncard_univ, hG.natCard_vertices_eq]
    have hT_eq : T.ncard = γ := by omega
    have hS_eq : S.ncard = 3 * γ := by omega
    have hunion_TS : T ∪ S = Set.univ := by
      rw [Set.union_comm]
      exact hunion
    exact iso_completeBipartiteGraph_of_bipartition hdisj.symm hunion_TS hT_eq hS_eq hindT hindS
      (fun u v hu hv ↦ (hcomp hv hu).symm)
  · rintro ⟨hγ, ⟨e⟩⟩
    have hK := isThreeGNDB_completeBipartiteGraph hγ
    have hdK := diam_completeBipartiteGraph_eq_two (k := 3) (by decide) hγ
    exact ⟨(iso_isKGNDB_iff e).mpr hK, (iso_diam_eq e).trans hdK⟩

/-- Existential form of **Lemma 2.3**: `G` is `3`-GNDB of diameter `2` for some
`γ` if and only if `G ≃g K_{n, 3n}` for some `n > 0`. -/
theorem exists_isThreeGNDB_and_diam_eq_two_iff [Finite V] {G : SimpleGraph V} :
    (∃ γ : ℕ, IsThreeGNDB G γ ∧ G.diam = 2) ↔
      ∃ n : ℕ, 0 < n ∧ Nonempty (G ≃g completeBipartiteGraph (Fin n) (Fin (3 * n))) := by
  constructor
  · rintro ⟨γ, h⟩
    exact ⟨γ, (isThreeGNDB_and_diam_eq_two_iff (G := G) (γ := γ)).mp h⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, (isThreeGNDB_and_diam_eq_two_iff (G := G) (γ := n)).mpr hn⟩

end TheoremTwoTwoAndCompleteBipartite

section LemmaTwoFour

variable {V : Type*}

theorem walk_dist_getVert_le {G : SimpleGraph V} :
    ∀ {u w : V} (p : G.Walk u w) (i : ℕ), G.dist u (p.getVert i) ≤ i
  | _, _, Walk.nil, i => by
    simp
  | u, w, Walk.cons hadj rest, 0 => by
    simp
  | u, w, Walk.cons hadj rest, i + 1 => by
    have ih := walk_dist_getVert_le rest i
    have ht : G.dist u (rest.getVert i) ≤ G.dist u _ + G.dist _ (rest.getVert i) :=
      hadj.reachable.dist_triangle_left (rest.getVert i)
    rw [dist_eq_one_iff_adj.mpr hadj] at ht
    simp only [Walk.getVert_cons_succ]
    omega

theorem walk_dist_getVert_end_le {G : SimpleGraph V} :
    ∀ {u w : V} (p : G.Walk u w) (i : ℕ), i ≤ p.length → G.dist (p.getVert i) w ≤ p.length - i
  | _, _, Walk.nil, i, hi => by
    simp
  | u, w, Walk.cons hadj rest, 0, _ => by
    simpa using dist_le (Walk.cons hadj rest)
  | u, w, Walk.cons hadj rest, i + 1, hi => by
    simp only [Walk.length_cons] at hi
    simp only [Walk.getVert_cons_succ, Walk.length_cons, Nat.add_sub_add_right]
    exact walk_dist_getVert_end_le rest i (by omega)

/-- **Lemma 2.4** (`\label{lem2.4}` in `JART.tex`): For every finite connected `k`-GNDB graph `G`
with parameter `γ` and diameter `d = G.diam`, `d ≤ k * γ`. -/
theorem IsKGNDB.diam_le [Finite V] {G : SimpleGraph V} {k γ : ℕ}
    (hG : IsKGNDB G k γ) :
    G.diam ≤ k * γ := by
  have hnt : Nontrivial V := nontrivial_of_ne_bot hG.2.1
  have hne : Nonempty V := hG.1.nonempty
  have hd_pos : 0 < G.diam :=
    Nat.pos_of_ne_zero ((connected_iff_diam_ne_zero).mp hG.1)
  obtain ⟨x₀, xd, hxd⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hG.1.exists_walk_length_eq_dist x₀ xd
  rw [hxd] at hp
  cases p with
  | nil =>
    simp at hp
    omega
  | @cons _ x₁ _ hadj tail =>
    simp only [Walk.length_cons] at hp
    let f : Fin G.diam → V := fun j ↦ tail.getVert j.val
    have hf_dist_x₀ : ∀ j : Fin G.diam, G.dist (f j) x₀ = j.val + 1 := by
      intro j
      have hj_le : j.val ≤ tail.length := by omega
      have hd_x₁ : G.dist (f j) x₁ ≤ j.val := by
        rw [dist_comm]
        exact walk_dist_getVert_le tail j.val
      have hd_end : G.dist (f j) xd ≤ tail.length - j.val :=
        walk_dist_getVert_end_le tail j.val hj_le
      have htri_up : G.dist (f j) x₀ ≤ G.dist (f j) x₁ + G.dist x₁ x₀ := hG.1.dist_triangle
      rw [dist_eq_one_iff_adj.mpr hadj.symm] at htri_up
      have htri_low : G.dist x₀ xd ≤ G.dist x₀ (f j) + G.dist (f j) xd := hG.1.dist_triangle
      rw [hxd, dist_comm (u := x₀) (v := f j)] at htri_low
      omega
    have hf_mem : Set.range f ⊆ closerSet G x₁ x₀ := by
      rintro _ ⟨j, rfl⟩
      rw [mem_closerSet, hf_dist_x₀ j, dist_comm (u := f j) (v := x₁)]
      have hd_x₁ : G.dist x₁ (f j) ≤ j.val := walk_dist_getVert_le tail j.val
      omega
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ heq
      have h₁ := hf_dist_x₀ j₁
      have h₂ := hf_dist_x₀ j₂
      rw [heq] at h₁
      exact Fin.ext (by omega)
    have hcard_range : (Set.range f).ncard = G.diam := by
      rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hcard_le : G.diam ≤ (closerSet G x₁ x₀).ncard := by
      rw [← hcard_range]
      exact Set.ncard_le_ncard hf_mem
    have hk_ge1 : 1 ≤ k := hG.2.2.1
    have hγ_le : γ ≤ k * γ := Nat.le_mul_of_pos_left γ hk_ge1
    rcases hG.2.2.2.2 hadj with ⟨_, h₁⟩ | ⟨h₁, _⟩
    · omega
    · omega

/-- Specialization of Lemma 2.4 to `3`-GNDB graphs: `G.diam ≤ 3 * γ`. -/
theorem IsThreeGNDB.diam_le [Finite V] {G : SimpleGraph V} {γ : ℕ}
    (hG : IsThreeGNDB G γ) :
    G.diam ≤ 3 * γ :=
  IsKGNDB.diam_le hG

end LemmaTwoFour

end Papers.arxiv_2312_14835
