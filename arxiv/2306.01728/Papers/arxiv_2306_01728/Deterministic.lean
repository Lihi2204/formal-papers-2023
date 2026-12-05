module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Arag\~ao, Maur\'icio Collares,
   Gabriel Dahia, Jo\~ao Pedro Marciano, "The diameter of randomly twisted hypercubes",
   arXiv:2306.01728 (v2), https://arxiv.org/abs/2306.01728v2 (DOI:
   https://doi.org/10.1016/j.ejc.2024.104078). Original paper copyright (c) 2023-2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2306_01728.Subcubes

import Mathlib.Tactic.Positivity

/-!
# Deterministic Structural, Regularity, Greedy Walk, and Subcube Bounds for Twisted Hypercubes

Deterministic structural theory for twisted hypercubes `SimpleGraph.IsTwistedHypercube`,
establishing: the $Q_n$ specialization, a non-bipartite $3$-dimensional witness not isomorphic to
$Q_3$ via `SimpleGraph.twistedThreeCube`, the matching involution and $n$-regularity properties of
`Papers.arxiv_2306_01728.flipPartner`, greedy path bounds and diameter finiteness, and exact
subcube cardinalities (`\eqref{eq:size-of-subcube}`). Closed metric ball bounds and
deterministic diameter lower/upper bounds are developed in
`Papers.arxiv_2306_01728.BallBounds`.

## Main declarations

* **Structural witnesses and $Q_n$ specialization**:
  `Papers.arxiv_2306_01728.hypercubeGraph_succ_eq_twistJoin`,
  `Papers.arxiv_2306_01728.isTwistedHypercube_hypercubeGraph`,
  `Papers.arxiv_2306_01728.twistedCubeThreeNonBipartite`,
  `Papers.arxiv_2306_01728.twistedCubeThreeNonBipartite_def`,
  `Papers.arxiv_2306_01728.twistedCubeThreeNonBipartite_isTwistedHypercube`,
  `Papers.arxiv_2306_01728.not_isBipartite_twistedCubeThreeNonBipartite`,
  `Papers.arxiv_2306_01728.not_iso_twistedCubeThreeNonBipartite_hypercubeGraph`.
* **Matching involution, adjacency, and $n$-regularity**:
  `Papers.arxiv_2306_01728.flipPartner_twistJoin_castSucc_false`,
  `Papers.arxiv_2306_01728.flipPartner_twistJoin_castSucc_true`,
  `Papers.arxiv_2306_01728.IsTwistedHypercube.flipPartner_involutive`,
  `Papers.arxiv_2306_01728.IsTwistedHypercube.flipPartner_injective`,
  `Papers.arxiv_2306_01728.IsTwistedHypercube.flipPartner_coord_injective`,
  `Papers.arxiv_2306_01728.IsTwistedHypercube.adj_iff_exists_flipPartner`,
  `Papers.arxiv_2306_01728.IsTwistedHypercube.neighborFinset_eq_univ_image_flipPartner`,
  `Papers.arxiv_2306_01728.IsTwistedHypercube.degree_eq`,
  `Papers.arxiv_2306_01728.IsTwistedHypercube.isRegularOfDegree`,
  `Papers.arxiv_2306_01728.IsTwistedHypercube.maxDiffCoord_flipPartner_self`,
  `Papers.arxiv_2306_01728.IsTwistedHypercube.maxDiffCoord_flipPartner_le`,
  `Papers.arxiv_2306_01728.IsTwistedHypercube.maxDiffCoord_flipPartner_lt`.
* **Greedy walk bound and diameter finiteness**:
  `Papers.arxiv_2306_01728.IsTwistedHypercube.edist_le_maxDiffCoord`,
  `Papers.arxiv_2306_01728.IsTwistedHypercube.ediam_ne_top`,
  `Papers.arxiv_2306_01728.IsTwistedHypercube.connected`,
  `Papers.arxiv_2306_01728.IsTwistedHypercube.dist_le_maxDiffCoord`,
  `Papers.arxiv_2306_01728.IsTwistedHypercube.diam_le`.
* **Subcube cardinality (`\eqref{eq:size-of-subcube}`)**:
  `Papers.arxiv_2306_01728.card_filter_maxDiffCoord_le`,
  `Papers.arxiv_2306_01728.card_filter_maxDiffCoord_le_real`.

## Source correspondence

* `arXiv:2306.01728v2` (`main.tex`, Section 1 & Section 2):
  * $n$-regularity and matching maps $\eta_k$ (Section 1, lines 73, 87; Section 2, lines 155–161):
    `Papers.arxiv_2306_01728.IsTwistedHypercube.flipPartner_involutive`,
    `Papers.arxiv_2306_01728.IsTwistedHypercube.adj_iff_exists_flipPartner`,
    `Papers.arxiv_2306_01728.IsTwistedHypercube.degree_eq`,
    `Papers.arxiv_2306_01728.IsTwistedHypercube.isRegularOfDegree`.
  * Greedy walk bound $d(u, v) \le \alpha(u, v) \le n$ (Section 1, lines 111–115; Section 2,
    lines 171–173): `Papers.arxiv_2306_01728.IsTwistedHypercube.edist_le_maxDiffCoord`,
    `Papers.arxiv_2306_01728.IsTwistedHypercube.dist_le_maxDiffCoord`,
    `Papers.arxiv_2306_01728.IsTwistedHypercube.diam_le`.
  * Equation `\eqref{eq:size-of-subcube}` (Section 2, lines 215–217):
    `Papers.arxiv_2306_01728.card_filter_maxDiffCoord_le`,
    `Papers.arxiv_2306_01728.card_filter_maxDiffCoord_le_real`.
-/

public section

namespace SimpleGraph
export PaperLib.SimpleGraph (twistedThreeCube)
end SimpleGraph

namespace Papers.arxiv_2306_01728

open Finset Function SimpleGraph

/-! ### 1. Structural witnesses and hypercube specialization -/

section Witnesses

/-- The $(n + 1)$-dimensional hypercube $Q_{n + 1}$ is the twisted gluing of two copies of $Q_n$
via the identity matching permutation `Equiv.refl _`. -/
theorem hypercubeGraph_succ_eq_twistJoin (n : ℕ) :
    hypercubeGraph (n + 1) =
      twistJoin (hypercubeGraph n) (hypercubeGraph n) (Equiv.refl _) :=
  (PaperLib.SimpleGraph.twistJoin_refl_hypercubeGraph n).symm

/-- Every $n$-dimensional hypercube graph $Q_n$ is a deterministic twisted hypercube. -/
theorem isTwistedHypercube_hypercubeGraph (n : ℕ) : IsTwistedHypercube (hypercubeGraph n) :=
  PaperLib.SimpleGraph.isTwistedHypercube_hypercubeGraph n

/-- A non-bipartite $3$-dimensional twisted hypercube (`SimpleGraph.twistedThreeCube`). -/
abbrev twistedCubeThreeNonBipartite : SimpleGraph (Fin 3 → Bool) := SimpleGraph.twistedThreeCube

/-- Definitional expansion of `Papers.arxiv_2306_01728.twistedCubeThreeNonBipartite`. -/
theorem twistedCubeThreeNonBipartite_def :
    twistedCubeThreeNonBipartite = SimpleGraph.twistedThreeCube := (rfl)

/-- `Papers.arxiv_2306_01728.twistedCubeThreeNonBipartite` satisfies `IsTwistedHypercube`. -/
theorem twistedCubeThreeNonBipartite_isTwistedHypercube :
    IsTwistedHypercube twistedCubeThreeNonBipartite :=
  PaperLib.SimpleGraph.isTwistedHypercube_twistedThreeCube

/-- `Papers.arxiv_2306_01728.twistedCubeThreeNonBipartite` is not bipartite because it contains
a $5$-cycle. -/
theorem not_isBipartite_twistedCubeThreeNonBipartite :
    ¬ twistedCubeThreeNonBipartite.IsBipartite :=
  PaperLib.SimpleGraph.not_isBipartite_twistedThreeCube

/-- `Papers.arxiv_2306_01728.twistedCubeThreeNonBipartite` is not isomorphic to
`hypercubeGraph 3`. -/
theorem not_iso_twistedCubeThreeNonBipartite_hypercubeGraph :
    ¬ Nonempty (twistedCubeThreeNonBipartite ≃g hypercubeGraph 3) :=
  fun ⟨e⟩ ↦ PaperLib.SimpleGraph.isEmpty_iso_twistedThreeCube_hypercubeGraph.false e

end Witnesses

/-! ### 2. Matching involution, adjacency characterization, and $n$-regularity -/

section MatchingAndRegularity

/-- At coordinate `k.castSucc`, `flipPartner` inside the `false`-half of a `SimpleGraph.twistJoin`
reduces to `flipPartner G₀ k` whenever `G₀` is a twisted hypercube. -/
theorem flipPartner_twistJoin_castSucc_false {n : ℕ}
    (G₀ G₁ : SimpleGraph (Fin n → Bool)) (μ : (Fin n → Bool) ≃ (Fin n → Bool))
    (h₀ : IsTwistedHypercube G₀) (k : Fin n) (x : Fin n → Bool) :
    flipPartner (twistJoin G₀ G₁ μ) k.castSucc (Fin.snoc x false) =
      Fin.snoc (flipPartner G₀ k x) false := by
  have hklt : k.castSucc < Fin.last n := k.castSucc_lt_last
  have hprop :
      (twistJoin G₀ G₁ μ).Adj (Fin.snoc x false) (Fin.snoc (flipPartner G₀ k x) false) ∧
        (Fin.snoc (flipPartner G₀ k x) false : Fin (n + 1) → Bool) k.castSucc =
          !((Fin.snoc x false : Fin (n + 1) → Bool) k.castSucc) ∧
        ∀ j : Fin (n + 1), k.castSucc < j →
          (Fin.snoc (flipPartner G₀ k x) false : Fin (n + 1) → Bool) j =
            (Fin.snoc x false : Fin (n + 1) → Bool) j := by
    refine ⟨?_, ?_, ?_⟩
    · rw [PaperLib.SimpleGraph.twistJoin_adj_snoc_false]
      exact adj_flipPartner h₀ k x
    · simp [flipPartner_self h₀]
    · intro j hj
      induction j using Fin.lastCases with
      | last => simp
      | cast j₀ =>
        simp only [Fin.snoc_castSucc]
        exact flipPartner_of_lt h₀ (Fin.castSucc_lt_castSucc_iff.mp hj) x
  refine flipPartner_eq_of_existsUnique ⟨Fin.snoc (flipPartner G₀ k x) false, hprop, ?_⟩ hprop
  rintro w ⟨hadj, hwk, hwgt⟩
  have hw0 : w (Fin.last n) = false := by
    simpa using hwgt (Fin.last n) hklt
  rw [← Fin.snoc_init_self w, hw0, PaperLib.SimpleGraph.twistJoin_adj_snoc_false] at hadj
  have hinit : flipPartner G₀ k x = Fin.init w := by
    refine (flipPartner_eq_iff h₀ k x (Fin.init w)).mpr ⟨hadj, ?_, ?_⟩
    · simpa [Fin.init] using hwk
    · intro j₀ hj₀
      simpa [Fin.init] using hwgt j₀.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj₀)
  rw [← Fin.snoc_init_self w, hw0, hinit]

/-- At coordinate `k.castSucc`, `flipPartner` inside the `true`-half of a `SimpleGraph.twistJoin`
reduces to `flipPartner G₁ k` whenever `G₁` is a twisted hypercube. -/
theorem flipPartner_twistJoin_castSucc_true {n : ℕ}
    (G₀ G₁ : SimpleGraph (Fin n → Bool)) (μ : (Fin n → Bool) ≃ (Fin n → Bool))
    (h₁ : IsTwistedHypercube G₁) (k : Fin n) (x : Fin n → Bool) :
    flipPartner (twistJoin G₀ G₁ μ) k.castSucc (Fin.snoc x true) =
      Fin.snoc (flipPartner G₁ k x) true := by
  have hklt : k.castSucc < Fin.last n := k.castSucc_lt_last
  have hprop :
      (twistJoin G₀ G₁ μ).Adj (Fin.snoc x true) (Fin.snoc (flipPartner G₁ k x) true) ∧
        (Fin.snoc (flipPartner G₁ k x) true : Fin (n + 1) → Bool) k.castSucc =
          !((Fin.snoc x true : Fin (n + 1) → Bool) k.castSucc) ∧
        ∀ j : Fin (n + 1), k.castSucc < j →
          (Fin.snoc (flipPartner G₁ k x) true : Fin (n + 1) → Bool) j =
            (Fin.snoc x true : Fin (n + 1) → Bool) j := by
    refine ⟨?_, ?_, ?_⟩
    · rw [PaperLib.SimpleGraph.twistJoin_adj_snoc_true]
      exact adj_flipPartner h₁ k x
    · simp [flipPartner_self h₁]
    · intro j hj
      induction j using Fin.lastCases with
      | last => simp
      | cast j₀ =>
        simp only [Fin.snoc_castSucc]
        exact flipPartner_of_lt h₁ (Fin.castSucc_lt_castSucc_iff.mp hj) x
  refine flipPartner_eq_of_existsUnique ⟨Fin.snoc (flipPartner G₁ k x) true, hprop, ?_⟩ hprop
  rintro w ⟨hadj, hwk, hwgt⟩
  have hw1 : w (Fin.last n) = true := by
    simpa using hwgt (Fin.last n) hklt
  rw [← Fin.snoc_init_self w, hw1, PaperLib.SimpleGraph.twistJoin_adj_snoc_true] at hadj
  have hinit : flipPartner G₁ k x = Fin.init w := by
    refine (flipPartner_eq_iff h₁ k x (Fin.init w)).mpr ⟨hadj, ?_, ?_⟩
    · simpa [Fin.init] using hwk
    · intro j₀ hj₀
      simpa [Fin.init] using hwgt j₀.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj₀)
  rw [← Fin.snoc_init_self w, hw1, hinit]

/-- In any twisted hypercube, `flipPartner G k` is an involution. -/
theorem IsTwistedHypercube.flipPartner_involutive {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (hG : IsTwistedHypercube G) (k : Fin n) : Function.Involutive (flipPartner G k) := by
  intro v
  refine (flipPartner_eq_iff hG k (flipPartner G k v) v).mpr
    ⟨(adj_flipPartner hG k v).symm, ?_, ?_⟩
  · rw [flipPartner_self hG k v, Bool.not_not]
  · intro j hj
    exact (flipPartner_of_lt hG hj v).symm

/-- In any twisted hypercube, `flipPartner G k` is injective on vertices. -/
theorem IsTwistedHypercube.flipPartner_injective {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (hG : IsTwistedHypercube G) (k : Fin n) : Function.Injective (flipPartner G k) :=
  (IsTwistedHypercube.flipPartner_involutive hG k).injective

/-- In any twisted hypercube, `fun k ↦ flipPartner G k v` is injective on coordinate indices. -/
theorem IsTwistedHypercube.flipPartner_coord_injective {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (hG : IsTwistedHypercube G) (v : Fin n → Bool) :
    Function.Injective fun k : Fin n ↦ flipPartner G k v := by
  intro k₁ k₂ h
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hk := congrFun h k₂
    dsimp only at hk
    rw [flipPartner_of_lt hG hlt v, flipPartner_self hG k₂ v] at hk
    exact absurd hk (Bool.not_ne_self (v k₂)).symm
  · rfl
  · have hk := congrFun h k₁
    dsimp only at hk
    rw [flipPartner_self hG k₁ v, flipPartner_of_lt hG hgt v] at hk
    exact absurd hk (Bool.not_ne_self (v k₁))

/-- Two vertices in a twisted hypercube are adjacent iff one is a `flipPartner` of the other. -/
theorem IsTwistedHypercube.adj_iff_exists_flipPartner {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (hG : IsTwistedHypercube G) {u v : Fin n → Bool} :
    G.Adj u v ↔ ∃ k : Fin n, flipPartner G k u = v := by
  constructor
  · intro hadj
    have hpos : 0 < maxDiffCoord u v := (maxDiffCoord_pos_iff u v).mpr hadj.ne
    let k : Fin n := ⟨maxDiffCoord u v - 1,
      Nat.lt_of_lt_of_le (Nat.sub_lt hpos Nat.zero_lt_one) (maxDiffCoord_le u v)⟩
    have hk1 : k.1 + 1 = maxDiffCoord u v := Nat.sub_add_cancel hpos
    refine ⟨k, (flipPartner_eq_iff hG k u v).mpr ⟨hadj, ?_, ?_⟩⟩
    · have hne : u k ≠ v k := ne_of_succ_val_eq_maxDiffCoord hk1
      cases huk : u k <;> cases hvk : v k <;> simp_all
    · intro j hj
      have hge : maxDiffCoord u v ≤ j.1 := by
        have hlt : k.1 < j.1 := hj
        omega
      exact (eq_of_maxDiffCoord_le le_rfl hge).symm
  · rintro ⟨k, rfl⟩
    exact adj_flipPartner hG k u

/-- In a twisted hypercube, the neighbor finset of `v` is the image of `Finset.univ` under
`fun k ↦ flipPartner G k v`. -/
theorem IsTwistedHypercube.neighborFinset_eq_univ_image_flipPartner {n : ℕ}
    {G : SimpleGraph (Fin n → Bool)} (hG : IsTwistedHypercube G) (v : Fin n → Bool)
    [Fintype (G.neighborSet v)] :
    G.neighborFinset v = Finset.univ.image fun k : Fin n ↦ flipPartner G k v := by
  ext w
  simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact IsTwistedHypercube.adj_iff_exists_flipPartner hG

/-- Every vertex in an `n`-dimensional twisted hypercube has degree `n`. -/
theorem IsTwistedHypercube.degree_eq {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (hG : IsTwistedHypercube G) (v : Fin n → Bool) [Fintype (G.neighborSet v)] :
    G.degree v = n := by
  rw [← card_neighborFinset_eq_degree,
    IsTwistedHypercube.neighborFinset_eq_univ_image_flipPartner hG v,
    Finset.card_image_of_injective _ (IsTwistedHypercube.flipPartner_coord_injective hG v),
    Finset.card_univ, Fintype.card_fin]

/-- Every `n`-dimensional twisted hypercube is regular of degree `n`. -/
theorem IsTwistedHypercube.isRegularOfDegree {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    [G.LocallyFinite] (hG : IsTwistedHypercube G) : G.IsRegularOfDegree n :=
  PaperLib.SimpleGraph.IsTwistedHypercube.isRegularOfDegree hG

/-- `flipPartner G k v` and `v` have largest differing coordinate `k.1 + 1`. -/
theorem IsTwistedHypercube.maxDiffCoord_flipPartner_self {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (hG : IsTwistedHypercube G) (k : Fin n) (v : Fin n → Bool) :
    maxDiffCoord (flipPartner G k v) v = k.1 + 1 := by
  rw [maxDiffCoord_eq_succ_iff]
  refine ⟨?_, fun j hj ↦ flipPartner_of_lt hG hj v⟩
  rw [flipPartner_self hG]
  exact Bool.not_ne_self (v k)

/-- Flipping coordinate `k` keeps `maxDiffCoord (flipPartner G k u) v` bounded by
`max (k.1 + 1) (maxDiffCoord u v)`. -/
theorem IsTwistedHypercube.maxDiffCoord_flipPartner_le {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (hG : IsTwistedHypercube G) (k : Fin n) (u v : Fin n → Bool) :
    maxDiffCoord (flipPartner G k u) v ≤ max (k.1 + 1) (maxDiffCoord u v) := by
  rw [maxDiffCoord_le_iff]
  intro j hj
  have hkj : k < j := Nat.lt_of_succ_le (le_trans (le_max_left _ _) hj)
  have huv : maxDiffCoord u v ≤ j.1 := le_trans (le_max_right _ _) hj
  exact (flipPartner_of_lt hG hkj u).trans (eq_of_maxDiffCoord_le le_rfl huv)

/-- Flipping coordinate `k` when `maxDiffCoord u v = k.1 + 1` strictly decreases `maxDiffCoord`. -/
theorem IsTwistedHypercube.maxDiffCoord_flipPartner_lt {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (hG : IsTwistedHypercube G) {k : Fin n} {u v : Fin n → Bool}
    (h : maxDiffCoord u v = k.1 + 1) :
    maxDiffCoord (flipPartner G k u) v < maxDiffCoord u v := by
  have hle : maxDiffCoord (flipPartner G k u) v ≤ k.1 := by
    rw [maxDiffCoord_le_iff]
    intro j hj
    rcases eq_or_lt_of_le (show k.1 ≤ j.1 from hj) with hjk | hkj
    · have hj_eq : j = k := Fin.ext hjk.symm
      subst hj_eq
      rw [flipPartner_self hG]
      have hne : u j ≠ v j := ne_of_succ_val_eq_maxDiffCoord h.symm
      cases huj : u j <;> cases hvj : v j <;> simp_all
    · have hlt : k < j := hkj
      have hge : maxDiffCoord u v ≤ j.1 := by
        have hlt' : k.1 < j.1 := hlt
        omega
      exact (flipPartner_of_lt hG hlt u).trans (eq_of_maxDiffCoord_le le_rfl hge)
  omega

end MatchingAndRegularity

/-! ### 3. Greedy walk bound and diameter finiteness -/

section GreedyBound

/-- Greedy bound: in any twisted hypercube, `G.edist u v ≤ maxDiffCoord u v`. -/
theorem IsTwistedHypercube.edist_le_maxDiffCoord {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (hG : IsTwistedHypercube G) (u v : Fin n → Bool) :
    G.edist u v ≤ maxDiffCoord u v := by
  have hbound : ∀ (m : ℕ) (u v : Fin n → Bool), maxDiffCoord u v ≤ m → G.edist u v ≤ m := by
    intro m
    induction m with
    | zero =>
      intro u v hm
      have huv : u = v := (maxDiffCoord_eq_zero_iff u v).mp (Nat.le_zero.mp hm)
      subst huv
      simp
    | succ m ih =>
      intro u v hm
      rcases Nat.lt_or_eq_of_le hm with hlt | heq
      · exact (ih u v (Nat.lt_succ_iff.mp hlt)).trans (Nat.cast_le.mpr (Nat.le_succ m))
      · let k : Fin n := ⟨m, by have := maxDiffCoord_le u v; omega⟩
        have hlt : maxDiffCoord (flipPartner G k u) v < maxDiffCoord u v :=
          IsTwistedHypercube.maxDiffCoord_flipPartner_lt hG (k := k) heq
        have ih_step : G.edist (flipPartner G k u) v ≤ m :=
          ih (flipPartner G k u) v (by omega)
        have hadj : G.edist u (flipPartner G k u) ≤ 1 :=
          (edist_eq_one_iff_adj.mpr (adj_flipPartner hG k u)).le
        calc G.edist u v
            ≤ G.edist u (flipPartner G k u) + G.edist (flipPartner G k u) v := G.edist_triangle
          _ ≤ 1 + (m : ℕ∞) := add_le_add hadj ih_step
          _ = ((m + 1 : ℕ) : ℕ∞) := by push_cast; ring
  exact hbound (maxDiffCoord u v) u v le_rfl

/-- Every twisted hypercube has finite extended diameter (`G.ediam ≠ ⊤`). -/
theorem IsTwistedHypercube.ediam_ne_top {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (hG : IsTwistedHypercube G) : G.ediam ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENat.natCast_ne_top n) (ediam_le_of_edist_le fun u v ↦ ?_)
  exact (IsTwistedHypercube.edist_le_maxDiffCoord hG u v).trans
    (Nat.cast_le.mpr (maxDiffCoord_le u v))

/-- Every twisted hypercube is connected. -/
theorem IsTwistedHypercube.connected {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (hG : IsTwistedHypercube G) : G.Connected :=
  PaperLib.SimpleGraph.IsTwistedHypercube.connected hG

/-- In any twisted hypercube, `G.dist u v ≤ maxDiffCoord u v`. -/
theorem IsTwistedHypercube.dist_le_maxDiffCoord {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (hG : IsTwistedHypercube G) (u v : Fin n → Bool) :
    G.dist u v ≤ maxDiffCoord u v :=
  ENat.toNat_le_of_le_natCast (IsTwistedHypercube.edist_le_maxDiffCoord hG u v)

/-- Every `n`-dimensional twisted hypercube has diameter at most `n`. -/
theorem IsTwistedHypercube.diam_le {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (hG : IsTwistedHypercube G) : G.diam ≤ n := by
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  rw [← huv]
  exact (IsTwistedHypercube.dist_le_maxDiffCoord hG u v).trans (maxDiffCoord_le u v)

end GreedyBound

/-! ### 4. Subcube cardinality (`\eqref{eq:size-of-subcube}`) -/

section SubcubeSize

/-- For any `m ≤ n` and `v : Fin n → Bool`, exactly `2 ^ m` vertices `w` satisfy
`maxDiffCoord w v ≤ m`. -/
theorem card_filter_maxDiffCoord_le (n m : ℕ) (hm : m ≤ n) (v : Fin n → Bool) :
    (Finset.univ.filter fun w : Fin n → Bool ↦ maxDiffCoord w v ≤ m).card = 2 ^ m := by
  classical
  have heq : (Finset.univ.filter fun w : Fin n → Bool ↦ maxDiffCoord w v ≤ m) =
      Finset.univ.image (subcubeEmbed hm v) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [← mem_subcubeVerts_iff_maxDiffCoord_le, ← range_subcubeEmbed hm v, Set.mem_range]
  rw [heq, Finset.card_image_of_injective _ (subcubeEmbed_injective hm v), Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Real-threshold version of `Papers.arxiv_2306_01728.card_filter_maxDiffCoord_le`. -/
theorem card_filter_maxDiffCoord_le_real (n : ℕ) (r : ℝ) (hr : 0 ≤ r) (hrn : Nat.floor r ≤ n)
    (v : Fin n → Bool) :
    (Finset.univ.filter fun w : Fin n → Bool ↦ (maxDiffCoord w v : ℝ) ≤ r).card =
      2 ^ Nat.floor r := by
  have heq : (Finset.univ.filter fun w : Fin n → Bool ↦ (maxDiffCoord w v : ℝ) ≤ r) =
      Finset.univ.filter fun w : Fin n → Bool ↦ maxDiffCoord w v ≤ Nat.floor r := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_floor_iff hr]
  rw [heq]
  exact card_filter_maxDiffCoord_le n (Nat.floor r) hrn v

end SubcubeSize

end Papers.arxiv_2306_01728
