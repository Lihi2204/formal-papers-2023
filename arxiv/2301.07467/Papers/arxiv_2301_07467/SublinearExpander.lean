module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Jun Gao, Hong Liu, "Many
   Hamiltonian subsets in large graphs with given density", arXiv:2301.07467
   (arXiv:2301.07467v1), https://arxiv.org/abs/2301.07467,
   DOI: https://doi.org/10.1017/s0963548323000317. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Combinatorics.SimpleGraph.Spanner.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# Sublinear Expanders, Robust Balls, Short Paths, and Depth-First Search (`arXiv:2301.07467v1`)

This module develops under standard Lean axioms the sublinear expander preliminaries and the
depth-first search invariant for `arXiv:2301.07467v1`:
1. Finite external neighborhoods `extNeighborFinset` and closed set metric balls `setBallFinset`
   built on canonical `SimpleGraph.metricBallFinset`.
2. Komlós–Szemerédi `(ε₁, k)`-sublinear expanders (`sublinearEps`, `IsSublinearExpander`) and
   existence of dense expander subgraphs with minimum degree at least half their average degree.
3. Short paths avoiding small vertex sets when `ε₁ ≤ 1` (`exists_short_path_avoiding`) and a
   counterexample on `Fin 100` when `ε₁ = 3 > 1`.
4. Robust balls of size `≥ n / 10` (`exists_large_ball_induce_compl`) and prescribed-size connected
   subballs (`exists_connected_subset_metricBallFinset`).
5. Depth-first search invariant (`DFSState`, `DFSStep`, `DFSValid`, `dfsSteps_le_two_mul_card`).

## Main declarations

- `Papers.«arxiv-2301.07467».extNeighborFinset`, `Papers.«arxiv-2301.07467».setBallFinset`,
  `Papers.«arxiv-2301.07467».IsSublinearExpander`
- `Papers.«arxiv-2301.07467».exists_isSublinearExpander_subgraph`,
  `Papers.«arxiv-2301.07467».exists_isSublinearExpander_simpleGraph_subgraph`
- `Papers.«arxiv-2301.07467».exists_short_path_avoiding`,
  `Papers.«arxiv-2301.07467».not_forall_avoidW_short_path_of_one_lt_eps`
- `Papers.«arxiv-2301.07467».exists_large_ball_induce_compl`,
  `Papers.«arxiv-2301.07467».exists_connected_subset_metricBallFinset`
- `Papers.«arxiv-2301.07467».DFSState`, `Papers.«arxiv-2301.07467».DFSValid`,
  `Papers.«arxiv-2301.07467».dfsSteps_le_two_mul_card`

## Source correspondence

- Section 2.1 (`main.tex`, `arXiv:2301.07467v1`, lines 142–191, Definition 2.1, Lemmas 2.2–2.5
  `\label{lem:existence_expander}`, `\label{lem:Balln/10}`, `\label{lem:subgraphBall}`,
  `\label{lem:avoidWshortpath}`).
- Section 2.4 (`main.tex`, `arXiv:2301.07467v1`, lines 323–337, Depth-First Search).

## Formalization notes

In Lemma 2.5 (`main.tex`, `arXiv:2301.07467v1`, line 188, `\label{lem:avoidWshortpath}`), the upper
bound `ε₁ ≤ 1` (stated in `\label{lem:Balln/10}` on line 175 and standing in Section 3 on line 345)
is omitted; for `ε₁ = 3` on `Fin 100`, `7` isolated vertices plus `K_{93}` gives an explicit
counterexample (`not_forall_avoidW_short_path_of_one_lt_eps`).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2301_07467

section NeighborhoodAndBalls

variable {V W : Type*}

/-- The external vertex neighborhood `N_G(X)` of a vertex set `X` in a finite graph `G`:
all vertices in `V \ X` adjacent in `G` to at least one vertex of `X`. -/
noncomputable def extNeighborFinset [Fintype V] (G : SimpleGraph V) (X : Finset V) : Finset V := by
  classical exact (Finset.univ \ X).filter fun v ↦ ∃ u ∈ X, G.Adj u v

/-- Definitional expansion of `extNeighborFinset`. -/
theorem extNeighborFinset_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) :
    extNeighborFinset G X = (Finset.univ \ X).filter fun v ↦ ∃ u ∈ X, G.Adj u v := by
  classical rw [extNeighborFinset]; ext v; simp

/-- Membership characterization of `extNeighborFinset`. -/
@[simp, grind =]
theorem mem_extNeighborFinset [Fintype V] {G : SimpleGraph V} {X : Finset V} {v : V} :
    v ∈ extNeighborFinset G X ↔ v ∉ X ∧ ∃ u ∈ X, G.Adj u v := by
  classical simp [extNeighborFinset]

/-- The external vertex neighborhood of the empty set is empty. -/
@[simp]
theorem extNeighborFinset_empty [Fintype V] (G : SimpleGraph V) : extNeighborFinset G ∅ = ∅ := by
  ext v; simp

/-- Every set `X` is disjoint from its external vertex neighborhood `extNeighborFinset G X`. -/
theorem disjoint_extNeighborFinset [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    Disjoint X (extNeighborFinset G X) :=
  Finset.disjoint_left.mpr fun _ hvX hvN ↦ (mem_extNeighborFinset.mp hvN).1 hvX

/-- Graph isomorphisms transport `extNeighborFinset` on mapped finsets. -/
theorem Iso.map_extNeighborFinset [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (X : Finset V) :
    (extNeighborFinset G X).map e.toEquiv.toEmbedding =
      extNeighborFinset H (X.map e.toEquiv.toEmbedding) := by
  ext w; simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_extNeighborFinset]
  refine ⟨fun ⟨v, ⟨hvX, u, huX, huv⟩, hvw⟩ ↦ ?_, fun ⟨hwX, _, ⟨u, huX, rfl⟩, hu'w⟩ ↦ ?_⟩
  · subst hvw; exact ⟨fun ⟨v', hv'X, hv'eq⟩ ↦ hvX (e.injective hv'eq ▸ hv'X),
      e u, ⟨u, huX, rfl⟩, e.map_adj_iff.mpr huv⟩
  · exact ⟨e.symm w, ⟨fun hmem ↦ hwX ⟨e.symm w, hmem, e.apply_symm_apply w⟩,
      u, huX, e.map_adj_iff.mp (by simpa using hu'w)⟩, e.apply_symm_apply w⟩

/-- Deleting `W` disjoint from `X` reduces `#(extNeighborFinset G X)` by at most `#W`. -/
theorem card_extNeighborFinset_induce_compl_ge [Fintype V] (G : SimpleGraph V)
    {W X : Finset V} [Fintype (Wᶜ : Set V)] {X' : Finset (Wᶜ : Set V)}
    (hXW : (X : Set V) ⊆ (Wᶜ : Set V)) (hX' : ∀ x : (Wᶜ : Set V), x ∈ X' ↔ (x : V) ∈ X) :
    #(extNeighborFinset G X) - #W ≤ #(extNeighborFinset (G.induce (Wᶜ : Set V)) X') := by
  classical
  have hsub : extNeighborFinset G X \ W ⊆
      (extNeighborFinset (G.induce (Wᶜ : Set V)) X').map (Function.Embedding.subtype _) := by
    intro v hv; obtain ⟨hvN, hvW⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hvX, u, huX, huv⟩ := mem_extNeighborFinset.mp hvN
    exact Finset.mem_map.mpr ⟨⟨v, by simpa using hvW⟩,
      mem_extNeighborFinset.mpr ⟨(hX' _).not.mpr hvX, ⟨u, hXW huX⟩, (hX' _).mpr huX, huv⟩, rfl⟩
  exact (Finset.le_card_sdiff W (extNeighborFinset G X)).trans
    ((Finset.card_le_card hsub).trans_eq (Finset.card_map _))

private lemma metricBallFinset_zero [Fintype V] (G : SimpleGraph V) (v : V) :
    G.metricBallFinset v 0 = {v} := by
  ext u; rw [← Finset.mem_coe, G.metricBallFinset_def, SimpleGraph.metricBall_zero]; simp

private lemma mem_metricBallFinset_iff_exists_walk [Fintype V] {G : SimpleGraph V} {v u : V}
    {r : ℕ} : u ∈ G.metricBallFinset v r ↔ ∃ p : G.Walk v u, p.length ≤ r := by
  rw [← Finset.mem_coe, G.metricBallFinset_def, SimpleGraph.mem_metricBall_iff_exists_walk]

/-- The closed metric ball `B_G^r(X)` around a vertex subset `X` of radius `r`. -/
noncomputable def setBallFinset [Fintype V] (G : SimpleGraph V) (X : Finset V) (r : ℕ) :
    Finset V := by classical exact X.biUnion fun v ↦ G.metricBallFinset v r

/-- Definitional expansion of `setBallFinset`. -/
theorem setBallFinset_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (X : Finset V) (r : ℕ) :
    setBallFinset G X r = X.biUnion fun v ↦ G.metricBallFinset v r := by
  classical rw [setBallFinset]; ext u; simp

/-- Membership characterization of `setBallFinset`. -/
@[simp, grind =]
theorem mem_setBallFinset [Fintype V] {G : SimpleGraph V} {X : Finset V} {u : V} {r : ℕ} :
    u ∈ setBallFinset G X r ↔ ∃ v ∈ X, G.edist v u ≤ r := by classical simp [setBallFinset]

/-- Walk-length characterization of `setBallFinset`. -/
theorem mem_setBallFinset_iff_exists_walk [Fintype V] {G : SimpleGraph V} {X : Finset V} {u : V}
    {r : ℕ} : u ∈ setBallFinset G X r ↔ ∃ v ∈ X, ∃ p : G.Walk v u, p.length ≤ r := by
  simp [mem_setBallFinset, ← SimpleGraph.mem_metricBall_iff,
    SimpleGraph.mem_metricBall_iff_exists_walk]

/-- The closed set ball of radius `0` around `X` is `X` itself. -/
@[simp]
theorem setBallFinset_zero [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    setBallFinset G X 0 = X := by ext u; simp [SimpleGraph.edist_eq_zero_iff]

/-- Singleton set balls agree with `SimpleGraph.metricBallFinset`. -/
@[simp]
theorem setBallFinset_singleton [Fintype V] (G : SimpleGraph V) (v : V) (r : ℕ) :
    setBallFinset G {v} r = G.metricBallFinset v r := by ext u; simp

/-- Every set `X` is contained in `setBallFinset G X r`. -/
theorem subset_setBallFinset [Fintype V] (G : SimpleGraph V) (X : Finset V) (r : ℕ) :
    X ⊆ setBallFinset G X r := fun v hv ↦ mem_setBallFinset.mpr ⟨v, hv, by simp⟩

/-- Set balls are monotone in the radius. -/
theorem setBallFinset_mono [Fintype V] {G : SimpleGraph V} {X : Finset V} {r₁ r₂ : ℕ}
    (h : r₁ ≤ r₂) : setBallFinset G X r₁ ⊆ setBallFinset G X r₂ := fun _ hu ↦
  let ⟨v, hv, hvu⟩ := mem_setBallFinset.mp hu
  mem_setBallFinset.mpr ⟨v, hv, le_trans hvu (Nat.cast_le.mpr h)⟩

/-- Step decomposition of set metric balls: `B^{r+1}(X) = B^r(X) ∪ N_G(B^r(X))`. -/
theorem setBallFinset_succ [Fintype V] [DecidableEq V] (G : SimpleGraph V) (X : Finset V) (r : ℕ) :
    setBallFinset G X (r + 1) =
      setBallFinset G X r ∪ extNeighborFinset G (setBallFinset G X r) := by
  ext u; simp only [Finset.mem_union, mem_extNeighborFinset]
  refine ⟨fun hu ↦ ?_, ?_⟩
  · by_cases hmem : u ∈ setBallFinset G X r
    · exact Or.inl hmem
    · obtain ⟨v, hvX, p, hp⟩ := mem_setBallFinset_iff_exists_walk.mp hu
      have hnp : ¬ p.Nil := fun hnil ↦ by cases hnil; exact hmem (subset_setBallFinset G X r hvX)
      have hlen : p.dropLast.length ≤ r := by have := SimpleGraph.Walk.length_dropLast p; omega
      exact Or.inr ⟨hmem, p.penultimate,
        mem_setBallFinset_iff_exists_walk.mpr ⟨v, hvX, p.dropLast, hlen⟩, p.adj_penultimate hnp⟩
  · rintro (hu | ⟨_, w, hw, hwu⟩)
    · exact setBallFinset_mono (Nat.le_succ r) hu
    · obtain ⟨v, hvX, hvw⟩ := mem_setBallFinset.mp hw
      exact mem_setBallFinset.mpr ⟨v, hvX, SimpleGraph.adj_mem_metricBall_succ hvw hwu⟩

/-- Cardinality step identity for set metric balls. -/
theorem card_setBallFinset_succ [Fintype V] (G : SimpleGraph V) (X : Finset V) (r : ℕ) :
    #(setBallFinset G X (r + 1)) =
      #(setBallFinset G X r) + #(extNeighborFinset G (setBallFinset G X r)) := by
  classical rw [setBallFinset_succ, Finset.card_union_of_disjoint (disjoint_extNeighborFinset G _)]

end NeighborhoodAndBalls

/-! ### 2. Komlós–Szemerédi Sublinear Expanders -/

section SublinearExpanderDefs

variable {V W : Type*}

/-- The Komlós–Szemerédi logarithmic expansion profile
`ε(x, ε₁, k) = 0` for `x < k / 5` and `ε₁ / (log (15 * x / k)) ^ 2` for `x ≥ k / 5`. -/
noncomputable def sublinearEps (x ε₁ k : ℝ) : ℝ :=
  if x < k / 5 then 0 else ε₁ / (Real.log (15 * x / k)) ^ 2

/-- Definitional expansion of `sublinearEps`. -/
theorem sublinearEps_def (x ε₁ k : ℝ) :
    sublinearEps x ε₁ k = if x < k / 5 then 0 else ε₁ / (Real.log (15 * x / k)) ^ 2 := rfl

/-- Value of `sublinearEps` below the threshold `k / 5`. -/
@[simp]
theorem sublinearEps_of_lt {x ε₁ k : ℝ} (hx : x < k / 5) : sublinearEps x ε₁ k = 0 :=
  ite_eq_left hx

/-- Value of `sublinearEps` at or above the threshold `k / 5`. -/
theorem sublinearEps_of_ge {x ε₁ k : ℝ} (hx : k / 5 ≤ x) :
    sublinearEps x ε₁ k = ε₁ / (Real.log (15 * x / k)) ^ 2 := ite_eq_right (not_lt.mpr hx)

/-- Nonnegativity of `sublinearEps` when `0 ≤ ε₁`. -/
theorem sublinearEps_nonneg {x ε₁ k : ℝ} (hε₁ : 0 ≤ ε₁) : 0 ≤ sublinearEps x ε₁ k := by
  rw [sublinearEps_def]; split_ifs <;> positivity

/-- A finite graph `G` is an `(ε₁, k)`-sublinear expander if every vertex subset `X` with
`k / 2 ≤ #X ≤ |V| / 2` satisfies `sublinearEps #X ε₁ k * #X ≤ #(extNeighborFinset G X)`. -/
def IsSublinearExpander [Fintype V] (G : SimpleGraph V) (ε₁ k : ℝ) : Prop :=
  ∀ X : Finset V, k / 2 ≤ (#X : ℝ) → (#X : ℝ) ≤ (Fintype.card V : ℝ) / 2 →
    sublinearEps (#X : ℝ) ε₁ k * (#X : ℝ) ≤ (#(extNeighborFinset G X) : ℝ)

/-- Definitional expansion of `IsSublinearExpander`. -/
theorem isSublinearExpander_def [Fintype V] (G : SimpleGraph V) (ε₁ k : ℝ) :
    IsSublinearExpander G ε₁ k =
      (∀ X : Finset V, k / 2 ≤ (#X : ℝ) → (#X : ℝ) ≤ (Fintype.card V : ℝ) / 2 →
        sublinearEps (#X : ℝ) ε₁ k * (#X : ℝ) ≤ (#(extNeighborFinset G X) : ℝ)) := rfl

/-- Equivalence unfolding of `IsSublinearExpander`. -/
theorem isSublinearExpander_iff [Fintype V] {G : SimpleGraph V} {ε₁ k : ℝ} :
    IsSublinearExpander G ε₁ k ↔
      ∀ X : Finset V, k / 2 ≤ (#X : ℝ) → (#X : ℝ) ≤ (Fintype.card V : ℝ) / 2 →
        sublinearEps (#X : ℝ) ε₁ k * (#X : ℝ) ≤ (#(extNeighborFinset G X) : ℝ) := Iff.rfl

private theorem isSublinearExpander_of_iso [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {ε₁ k : ℝ}
    (hG : IsSublinearExpander G ε₁ k) : IsSublinearExpander H ε₁ k := by
  intro Y hYlo hYhi
  let X := Y.map e.symm.toEquiv.toEmbedding
  have hcardX : #X = #Y := Finset.card_map _
  have hcardVW : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hmap : X.map e.toEquiv.toEmbedding = Y := by
    ext b; simp only [X, Finset.mem_map, Equiv.toEmbedding_apply]
    refine ⟨?_, fun hb ↦ ⟨e.symm b, ⟨b, hb, rfl⟩, e.apply_symm_apply b⟩⟩
    rintro ⟨_, ⟨b', hb', rfl⟩, hab⟩; exact (by simpa using hab : b' = b) ▸ hb'
  have hN : #(extNeighborFinset G X) = #(extNeighborFinset H Y) := by
    rw [← hmap, ← Iso.map_extNeighborFinset e X, Finset.card_map]
  simpa [hcardX, hN] using hG X (by simpa [hcardX] using hYlo)
    (by simpa [hcardX, hcardVW] using hYhi)

/-- Graph isomorphisms preserve the `(ε₁, k)`-sublinear expander property. -/
theorem Iso.isSublinearExpander_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {ε₁ k : ℝ} :
    IsSublinearExpander G ε₁ k ↔ IsSublinearExpander H ε₁ k :=
  ⟨isSublinearExpander_of_iso e, isSublinearExpander_of_iso e.symm⟩

end SublinearExpanderDefs

/-! ### 3. Elementary Logarithmic Inequalities -/

section LogInequalities

private lemma log_two_gt_half : (1 : ℝ) / 2 < Real.log 2 :=
  lt_trans (by norm_num) Real.log_two_gt_d9

private lemma exp_two_lt_seven_point_five : Real.exp 2 < (15 : ℝ) / 2 := by
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
  nlinarith [(Real.exp_pos 1).le]

private lemma two_lt_log_of_seven_point_five_le {u : ℝ} (hu : (15 : ℝ) / 2 ≤ u) :
    2 < Real.log u :=
  lt_of_lt_of_le ((Real.lt_log_iff_exp_lt (by norm_num)).mpr exp_two_lt_seven_point_five)
    (Real.log_le_log (by norm_num) hu)

private lemma div_log_mono {u w : ℝ} (hu : Real.exp 1 ≤ u) (huw : u ≤ w) :
    u / Real.log u ≤ w / Real.log w := by
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu
  have hw_pos : 0 < w := lt_of_lt_of_le hu_pos huw
  have hlogu : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu_pos).mpr hu
  have hlogw : 1 ≤ Real.log w := hlogu.trans (Real.log_le_log hu_pos huw)
  have hanti := (div_le_div_iff₀ hw_pos hu_pos).mp
    (Real.log_div_self_antitoneOn hu (hu.trans huw) huw)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith

private lemma div_log_sq_mono {u w : ℝ} (hu : Real.exp 2 ≤ u) (huw : u ≤ w) :
    u / (Real.log u) ^ 2 ≤ w / (Real.log w) ^ 2 := by
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 2) hu
  have hw_pos : 0 < w := lt_of_lt_of_le hu_pos huw
  have hlogu : 2 ≤ Real.log u := (Real.le_log_iff_exp_le hu_pos).mpr hu
  have hlogw : 2 ≤ Real.log w := hlogu.trans (Real.log_le_log hu_pos huw)
  have h2 : (Real.log w / √w) ^ 2 ≤ (Real.log u / √u) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (Real.log_div_sqrt_antitoneOn hu (hu.trans huw) huw) 2
  rw [div_pow, div_pow, Real.sq_sqrt hu_pos.le, Real.sq_sqrt hw_pos.le,
    div_le_div_iff₀ hw_pos hu_pos] at h2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith

private lemma log_cube_step_bound {s ε₁ : ℝ} (hs : 8 ≤ s) (hε₀ : 0 < ε₁) (hε₁ : ε₁ ≤ 1) :
    (Real.log s) ^ 3 + (17 : ℝ) / 10 * ε₁ ≤
      (Real.log (s * (1 + (2 / 3) * ε₁ / (Real.log s) ^ 2))) ^ 3 := by
  have hs_pos : 0 < s := by linarith
  have hlogs : 2 < Real.log s := two_lt_log_of_seven_point_five_le (by linarith)
  let c : ℝ := (2 / 3) * ε₁ / (Real.log s) ^ 2
  have hc_pos : 0 < c := by positivity
  have hc_le : c ≤ 1 / 6 := by
    have hsq : (4 : ℝ) ≤ (Real.log s) ^ 2 := by nlinarith
    calc c ≤ (2 / 3) * 1 / 4 := div_le_div₀ (by norm_num) (by linarith) (by norm_num) hsq
      _ = 1 / 6 := by norm_num
  have hlog1c : (12 : ℝ) / 13 * c ≤ Real.log (1 + c) :=
    le_trans (by rw [le_div_iff₀ (by linarith)]; nlinarith)
      (Real.le_log_one_add_of_nonneg hc_pos.le)
  have hd_nonneg : 0 ≤ Real.log (1 + c) := Real.log_nonneg (by linarith)
  have hcube : (Real.log s) ^ 3 + 3 * (Real.log s) ^ 2 * Real.log (1 + c) ≤
      (Real.log s + Real.log (1 + c)) ^ 3 := by
    linarith [show (Real.log s + Real.log (1 + c)) ^ 3 -
        ((Real.log s) ^ 3 + 3 * (Real.log s) ^ 2 * Real.log (1 + c)) =
        3 * Real.log s * (Real.log (1 + c)) ^ 2 + (Real.log (1 + c)) ^ 3 by ring,
      show 0 ≤ 3 * Real.log s * (Real.log (1 + c)) ^ 2 + (Real.log (1 + c)) ^ 3 by positivity]
  have hprod : (24 : ℝ) / 13 * ε₁ ≤ 3 * (Real.log s) ^ 2 * Real.log (1 + c) := by
    calc (24 : ℝ) / 13 * ε₁
        = 3 * (Real.log s) ^ 2 * ((12 / 13) * c) := by dsimp [c]; field_simp [hlogs.ne']; ring
      _ ≤ 3 * (Real.log s) ^ 2 * Real.log (1 + c) :=
            mul_le_mul_of_nonneg_left hlog1c (by positivity)
  rw [Real.log_mul hs_pos.ne' (by linarith)]; linarith

end LogInequalities

/-! ### 4. Existence of Sublinear Expander Subgraphs -/

section ExpanderSubgraphExistence

variable {V : Type*}

private noncomputable def komlosPsi (C ε₁ k t : ℝ) : ℝ :=
  if t ≤ k / 5 then 1
  else 1 + C * ε₁ / Real.log 3 - C * ε₁ / Real.log (15 * t / k)

private lemma komlosPsi_ge_one {C ε₁ k t : ℝ} (hC : 0 ≤ C) (hε₁ : 0 ≤ ε₁) (hk : 0 < k) :
    1 ≤ komlosPsi C ε₁ k t := by
  rw [komlosPsi]; split_ifs with ht
  · exact le_rfl
  · push Not at ht
    have h3lt : 3 < 15 * t / k := by rw [lt_div_iff₀ hk]; linarith
    linarith [div_le_div_of_nonneg_left (show 0 ≤ C * ε₁ by positivity)
      (Real.log_pos (by norm_num)) (Real.log_lt_log (by norm_num) h3lt).le]

private lemma komlosPsi_lt {C ε₁ k t : ℝ} (hC : 0 < C) (hε₁ : 0 < ε₁) (hk : 0 < k) :
    komlosPsi C ε₁ k t < 1 + C * ε₁ / Real.log 3 := by
  rw [komlosPsi]; split_ifs with ht
  · linarith [div_pos (mul_pos hC hε₁) (Real.log_pos (by norm_num : (1 : ℝ) < 3))]
  · push Not at ht
    have h3lt : 3 < 15 * t / k := by rw [lt_div_iff₀ hk]; linarith
    linarith [div_pos (mul_pos hC hε₁) (Real.log_pos (by linarith))]

private lemma komlosPsi_mono {C ε₁ k : ℝ} (hC : 0 ≤ C) (hε₁ : 0 ≤ ε₁) (hk : 0 < k) :
    Monotone (komlosPsi C ε₁ k) := by
  intro t₁ t₂ ht₁₂
  by_cases h1 : t₁ ≤ k / 5
  · rw [komlosPsi, ite_eq_left h1]; exact komlosPsi_ge_one hC hε₁ hk
  · push Not at h1
    rw [komlosPsi, komlosPsi, ite_eq_right (not_le.mpr h1),
      ite_eq_right (not_le.mpr (lt_of_lt_of_le h1 ht₁₂))]
    have h3lt1 : 3 < 15 * t₁ / k := by rw [lt_div_iff₀ hk]; linarith
    have hle12 : 15 * t₁ / k ≤ 15 * t₂ / k := div_le_div_of_nonneg_right (by linarith) hk.le
    linarith [div_le_div_of_nonneg_left (show 0 ≤ C * ε₁ by positivity)
      (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hle12)]

private lemma komlos_split_ineq {C ε₁ k x y m : ℝ}
    (hC : 30 < C) (hε₀ : 0 < ε₁) (hε₁ : ε₁ ≤ 1 / (10 * C)) (hk : 0 < k)
    (hx_lo : k / 2 ≤ x) (hx_hi : x ≤ m / 2) (hy_nonneg : 0 ≤ y)
    (hy_lt : y < sublinearEps x ε₁ k * x) :
    (x + y) * komlosPsi C ε₁ k (x + y) + (m - x) * komlosPsi C ε₁ k (m - x) <
      m * komlosPsi C ε₁ k m := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_lo
  let δ := C * ε₁ / Real.log 3
  let A := C * ε₁
  rw [komlosPsi, komlosPsi, komlosPsi, ite_eq_right (not_le.mpr (by linarith)),
    ite_eq_right (not_le.mpr (by linarith)), ite_eq_right (not_le.mpr (by linarith))]
  let u := 15 * x / k
  let v := 15 * y / k
  let M := 15 * m / k
  have hu_ge : (15 : ℝ) / 2 ≤ u := by dsimp [u]; rw [le_div_iff₀ hk]; linarith
  have hu_pos : 0 < u := by linarith
  have hv_nonneg : 0 ≤ v := by dsimp [v]; positivity
  have hM_ge : 2 * u ≤ M := by
    dsimp [u, M]; rw [← mul_div_assoc, div_le_div_iff_of_pos_right hk]; linarith
  have hlogu_gt2 : 2 < Real.log u := two_lt_log_of_seven_point_five_le hu_ge
  have hlogu_pos : 0 < Real.log u := by linarith
  have hv_lt : v < ε₁ * u / (Real.log u) ^ 2 := by
    dsimp [v, u]
    have hmul : 15 * y / k < 15 * (sublinearEps x ε₁ k * x) / k :=
      div_lt_div_of_pos_right (by linarith) hk
    rw [sublinearEps_of_ge (by linarith)] at hmul
    exact lt_of_lt_of_eq hmul (by ring)
  have huv_div : u / Real.log u ≤ (u + v) / Real.log (u + v) :=
    div_log_mono (le_trans Real.exp_one_lt_three.le (by linarith)) (by linarith)
  have hlog_Mu_pos : 0 < Real.log (M - u) :=
    lt_of_lt_of_le hlogu_pos (Real.log_le_log hu_pos (by linarith))
  have hlog_2u_pos : 0 < Real.log (2 * u) :=
    lt_of_lt_of_le hlogu_pos (Real.log_le_log hu_pos (by linarith))
  have hMu_div : (M - u) / Real.log M ≤ (M - u) / Real.log (M - u) :=
    div_le_div_of_nonneg_left (by linarith) hlog_Mu_pos
      (Real.log_le_log (by linarith) (by linarith))
  have h2u_div : u / Real.log M ≤ u / Real.log (2 * u) :=
    div_le_div_of_nonneg_left (by linarith) hlog_2u_pos (Real.log_le_log (by linarith) hM_ge)
  have hlog2u : Real.log (2 * u) = Real.log 2 + Real.log u :=
    Real.log_mul (by norm_num) hu_pos.ne'
  have hgap_u : u * Real.log 2 / (Real.log u * Real.log (2 * u)) =
      u / Real.log u - u / Real.log (2 * u) := by
    rw [div_sub_div _ _ hlogu_pos.ne' hlog_2u_pos.ne', hlog2u]; ring
  have hcomb_u : u * Real.log 2 / (Real.log u * Real.log (2 * u)) ≤
      (u + v) / Real.log (u + v) + (M - u) / Real.log (M - u) - M / Real.log M := by
    rw [hgap_u, show M / Real.log M = u / Real.log M + (M - u) / Real.log M by ring]; linarith
  have hA_le : A ≤ (1 : ℝ) / 10 := by dsimp [A]; rw [le_div_iff₀ (by linarith)] at hε₁; nlinarith
  have hδ_lt : 1 + δ < (11 : ℝ) / 5 := by
    dsimp [δ]; have hlog3 : (1 : ℝ) < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
    linarith [div_le_div_of_nonneg_left (show 0 ≤ C * ε₁ by positivity) zero_lt_one hlog3.le]
  have hC_ratio : (11 : ℝ) / 5 * v < A * (u * Real.log 2 / (Real.log u * Real.log (2 * u))) := by
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := log_two_gt_half
    have h2u_lt : Real.log (2 * u) < (3 : ℝ) / 2 * Real.log u := by
      rw [hlog2u]; linarith [lt_trans Real.log_two_lt_d9 (by norm_num : (0.6931471808 : ℝ) < 1)]
    have h1 : (11 : ℝ) / 5 * v < (11 : ℝ) / 5 * (ε₁ * u / (Real.log u) ^ 2) := by gcongr
    have h3 : 10 * (ε₁ * u / (Real.log u) ^ 2) <
        C * ε₁ * (u * (1 / 2) / (Real.log u * ((3 / 2) * Real.log u))) := by
      rw [show C * ε₁ * (u * (1 / 2) / (Real.log u * ((3 / 2) * Real.log u))) =
        (C / 3) * (ε₁ * u / (Real.log u) ^ 2) by field_simp [hlogu_pos.ne']]
      nlinarith [show 0 < ε₁ * u / (Real.log u) ^ 2 by positivity]
    have h4 : C * ε₁ * (u * (1 / 2) / (Real.log u * ((3 / 2) * Real.log u))) ≤
        A * (u * Real.log 2 / (Real.log u * Real.log (2 * u))) := by
      dsimp [A]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2.le hu_pos.le) (by positivity))
        (div_le_div_of_nonneg_left (by positivity) (mul_pos hlogu_pos hlog_2u_pos)
          (mul_le_mul_of_nonneg_left h2u_lt.le hlogu_pos.le))
    linarith [show 0 ≤ ε₁ * u / (Real.log u) ^ 2 by positivity]
  have hmain_u : (1 + δ) * v <
      A * ((u + v) / Real.log (u + v) + (M - u) / Real.log (M - u) - M / Real.log M) := by
    linarith [mul_le_mul_of_nonneg_right hδ_lt.le hv_nonneg,
      mul_le_mul_of_nonneg_left hcomb_u (show 0 ≤ A by dsimp [A]; positivity)]
  have hscaled := mul_lt_mul_of_pos_left hmain_u (show 0 < k / 15 by positivity)
  have hx_sc : k / 15 * (u + v) = x + y := by dsimp [u, v]; field_simp [hk.ne']
  have hmx_sc : k / 15 * (M - u) = m - x := by dsimp [M, u]; field_simp [hk.ne']
  have hm_sc : k / 15 * M = m := by dsimp [M]; field_simp [hk.ne']
  rw [show 15 * (x + y) / k = u + v by dsimp [u, v]; ring,
    show 15 * (m - x) / k = M - u by dsimp [M, u]; ring, show 15 * m / k = M from rfl]
  rw [show k / 15 * ((1 + δ) * v) = (1 + δ) * y by dsimp [v]; field_simp [hk.ne'],
    show k / 15 *
      (A * ((u + v) / Real.log (u + v) + (M - u) / Real.log (M - u) - M / Real.log M)) =
      (x + y) * (A / Real.log (u + v)) + (m - x) * (A / Real.log (M - u)) -
        m * (A / Real.log M) by rw [← hx_sc, ← hmx_sc, ← hm_sc]; ring] at hscaled
  linarith

private def finsetSubtypeMapEquiv {S : Finset V} (X : Finset S) :
    X ≃ X.map (Function.Embedding.subtype _) where
  toFun a := ⟨a.1.1, Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩
  invFun b := ⟨⟨b.1, by obtain ⟨a, _, ha⟩ := Finset.mem_map.mp b.2; exact ha ▸ a.2⟩, by
    obtain ⟨a, haX, ha⟩ := Finset.mem_map.mp b.2
    have hval : (a : V) = b.1 := ha
    exact (Subtype.ext hval : a = ⟨b.1, _⟩) ▸ haX⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma one_sub_komlosDelta_nonneg {C ε₁ : ℝ} (hC : 30 < C) (hε₀ : 0 < ε₁)
    (hε₁ : ε₁ ≤ 1 / (10 * C)) : 0 ≤ 1 - C * ε₁ / Real.log 3 := by
  have hlog3 : (1 : ℝ) < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
  have hCE : C * ε₁ ≤ 1 / 10 := by rw [le_div_iff₀ (by linarith)] at hε₁; nlinarith
  linarith [div_le_div_of_nonneg_left (show 0 ≤ C * ε₁ by positivity) zero_lt_one hlog3.le]

private lemma averageDegree_induce_compl_singleton_gt [Fintype V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v : V)
    (hpos : 0 < H.averageDegree) (hdeg : (H.degree v : ℝ) < H.averageDegree / 2) :
    (∃ u : V, u ≠ v) ∧
      ∀ [Fintype {u : V // u ≠ v}] [DecidableRel (H.induce {u : V | u ≠ v}).Adj],
        H.averageDegree < (H.induce {u : V | u ≠ v}).averageDegree := by
  classical
  have hex : ∃ u : V, u ≠ v := by
    by_contra! hall
    have hedg : H.edgeFinset = ∅ := by
      ext e; induction e using Sym2.ind with | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.notMem_empty,
          iff_false]; exact fun hab ↦ hab.ne (by rw [hall a, hall b])
    rw [SimpleGraph.averageDegree_def, hedg] at hpos; norm_num at hpos
  refine ⟨hex, fun {instF} {instD} ↦ ?_⟩
  obtain ⟨u₀, hu₀⟩ := hex
  have _ : Nonempty {u : V // u ≠ v} := ⟨⟨u₀, hu₀⟩⟩
  let S : Finset V := Finset.univ.erase v
  have hcardS : Fintype.card {u : V // u ≠ v} = Fintype.card V - 1 := by
    rw [Fintype.card_congr {
        toFun := fun x ↦ (⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩ : S)
        invFun := fun y ↦ ⟨y.1, (Finset.mem_erase.mp y.2).1⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl },
      Fintype.card_coe S, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hcardV_ge2 : 2 ≤ Fintype.card V := by
    have := Fintype.one_lt_card_iff.mpr ⟨u₀, v, hu₀⟩; omega
  have hsub_edges : #H.edgeFinset ≤ #(H.induce {u : V | u ≠ v}).edgeFinset + H.degree v := by
    let incV : Finset (Sym2 V) := (H.neighborFinset v).image fun w ↦ s(v, w)
    let remE : Finset (Sym2 V) := (H.induce {u : V | u ≠ v}).edgeFinset.image (Sym2.map Subtype.val)
    have hcov : H.edgeFinset ⊆ remE ∪ incV := fun e he ↦ by
      induction e using Sym2.ind with | _ a b =>
        have hab : H.Adj a b := SimpleGraph.mem_edgeFinset.mp he
        by_cases ha : a = v
        · subst ha; exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨b, (H.mem_neighborFinset a b).mpr hab, rfl⟩)
        · by_cases hb : b = v
          · subst hb; exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨a, (H.mem_neighborFinset b a).mpr hab.symm, Sym2.eq_swap⟩)
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨s(⟨a, ha⟩, ⟨b, hb⟩), (H.induce {u : V | u ≠ v}).mem_edgeFinset.mpr hab, rfl⟩)
    exact (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
      (H.card_neighborFinset_eq_degree v ▸
        Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  have h2E := H.averageDegree_mul_card_eq_two_mul_card_edgeFinset
  have h2E' : (H.induce {u : V | u ≠ v}).averageDegree * (Fintype.card {u : V // u ≠ v} : ℝ) =
      2 * (#(H.induce {u : V | u ≠ v}).edgeFinset : ℝ) :=
    (H.induce {u : V | u ≠ v}).averageDegree_mul_card_eq_two_mul_card_edgeFinset
  rw [hcardS, Nat.cast_sub (by omega), Nat.cast_one] at h2E'
  have hcast_edges : (#H.edgeFinset : ℝ) ≤
      (#(H.induce {u : V | u ≠ v}).edgeFinset : ℝ) + (H.degree v : ℝ) := by
    exact_mod_cast hsub_edges
  have hsub_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ Fintype.card V by exact_mod_cast hcardV_ge2]
  exact lt_of_mul_lt_mul_right (by linarith) hsub_pos.le

/-- Komlós–Szemerédi expander subgraph theorem (`SimpleGraph` on a nonempty `Finset V` form):
every finite graph `G` with `G.averageDegree = d > 0` contains a nonempty `S : Finset V` and
`H ≤ G.induce S` that is an `(ε₁, k)`-sublinear expander with average degree at least
`(1 - C * ε₁ / log 3) * d` and minimum degree at least `H.averageDegree / 2`. -/
theorem exists_isSublinearExpander_simpleGraph_subgraph [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {C ε₁ k d : ℝ}
    (hC : 30 < C) (hε₀ : 0 < ε₁) (hε₁ : ε₁ ≤ 1 / (10 * C)) (hk : 0 < k) (hd : 0 < d)
    (hdG : G.averageDegree = d) :
    ∃ (S : Finset V), S.Nonempty ∧ ∃ (H : SimpleGraph S) (_ : DecidableRel H.Adj),
      H ≤ G.induce (S : Set V) ∧ IsSublinearExpander H ε₁ k ∧
      (1 - C * ε₁ / Real.log 3) * d ≤ H.averageDegree ∧
      (∀ v : S, H.averageDegree / 2 ≤ (H.degree v : ℝ)) ∧ 0 < H.averageDegree := by
  classical
  have _ : Nonempty V := by
    by_contra hempty; have := not_nonempty_iff.mp hempty
    rw [SimpleGraph.averageDegree_eq_zero_of_isEmpty] at hdG; linarith
  let Cand := {p : Σ S : Finset V, SimpleGraph S // p.1.Nonempty ∧ p.2 ≤ G.induce (p.1 : Set V)}
  let _ : Fintype Cand := Fintype.ofFinite Cand
  let score : Cand → ℝ := fun p ↦ p.1.2.averageDegree / komlosPsi C ε₁ k (#p.1.1 : ℝ)
  let topCand : Cand := ⟨⟨Finset.univ, G.induce ((Finset.univ : Finset V) : Set V)⟩,
    Finset.univ_nonempty, le_rfl⟩
  obtain ⟨pStar, _, hpMax⟩ := Finset.exists_max_image Finset.univ score ⟨topCand, Finset.mem_univ _⟩
  let S := pStar.1.1; let H := pStar.1.2
  have hS : S.Nonempty := pStar.2.1; have hH_le : H ≤ G.induce (S : Set V) := pStar.2.2
  have hpsi_ge1 : ∀ t : ℝ, 1 ≤ komlosPsi C ε₁ k t :=
    fun _ ↦ komlosPsi_ge_one (by linarith) hε₀.le hk
  have hpsi_pos : ∀ t : ℝ, 0 < komlosPsi C ε₁ k t :=
    fun t ↦ lt_of_lt_of_le zero_lt_one (hpsi_ge1 t)
  have htop_avg : @SimpleGraph.averageDegree topCand.1.1 _ topCand.1.2
      (Classical.decRel topCand.1.2.Adj) = d := by
    let _ : DecidableRel topCand.1.2.Adj := Classical.decRel topCand.1.2.Adj
    have hiso : topCand.1.2 ≃g G := by
      change G.induce ((Finset.univ : Finset V) : Set V) ≃g G
      rw [Finset.coe_univ]; exact G.induceUnivIso
    exact hiso.averageDegree_eq.trans hdG
  let δ := C * ε₁ / Real.log 3
  have hδ_pos : 0 < δ := div_pos (mul_pos (by linarith) hε₀) (Real.log_pos (by norm_num))
  have hδ_lt_one : δ < 1 := by
    dsimp [δ]; have hlog3 : (1 : ℝ) < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
    have hCE : C * ε₁ ≤ 1 / 10 := by rw [le_div_iff₀ (by linarith)] at hε₁; nlinarith
    linarith [div_le_div_of_nonneg_left (show 0 ≤ C * ε₁ by positivity) zero_lt_one hlog3.le]
  have hscore_top : (1 - δ) * d < score topCand := by
    rw [show score topCand = d / komlosPsi C ε₁ k (#topCand.1.1 : ℝ) from
      congrArg (· / komlosPsi C ε₁ k (#topCand.1.1 : ℝ)) htop_avg,
      lt_div_iff₀ (hpsi_pos (#topCand.1.1 : ℝ))]
    have h1 := mul_lt_mul_of_pos_left
      (komlosPsi_lt (by linarith : 0 < C) hε₀ hk (t := (#topCand.1.1 : ℝ)))
      (mul_pos (show 0 < 1 - δ by linarith) hd)
    nlinarith [show 0 < δ ^ 2 * d by positivity]
  have hscore_star : (1 - δ) * d < score pStar :=
    lt_of_lt_of_le hscore_top (hpMax topCand (Finset.mem_univ _))
  have hscore_pos : 0 < score pStar := lt_trans (mul_pos (by linarith) hd) hscore_star
  have hH_avg_ge_score : score pStar ≤ H.averageDegree := by
    dsimp [score, H, S]; rw [div_le_iff₀ (hpsi_pos (#S : ℝ))]
    exact le_mul_of_one_le_right H.averageDegree_nonneg (hpsi_ge1 (#S : ℝ))
  have hH_avg_pos : 0 < H.averageDegree := lt_of_lt_of_le hscore_pos hH_avg_ge_score
  have hmin_deg : ∀ v : S, H.averageDegree / 2 ≤ (H.degree v : ℝ) := by
    intro v; by_contra! hlt
    have _ : Nonempty S := hS.to_subtype
    obtain ⟨⟨u₀, hu₀⟩, hstrict⟩ := averageDegree_induce_compl_singleton_gt H v hH_avg_pos hlt
    let S' : Finset V := S.erase v.1
    have hS'_ne : S'.Nonempty := ⟨u₀.1, Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hu₀, u₀.2⟩⟩
    let eSub : S' ≃ {u : S // u ≠ v} :=
      { toFun := fun x ↦ ⟨⟨x.1, Finset.mem_of_mem_erase x.2⟩,
          fun h ↦ (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h)⟩
        invFun := fun y ↦ ⟨y.1.1, Finset.mem_erase.mpr ⟨fun h ↦ y.2 (Subtype.ext h), y.1.2⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let H' : SimpleGraph S' := (H.induce {u : S | u ≠ v}).comap eSub
    have hiso' : H' ≃g H.induce {u : S | u ≠ v} := ⟨eSub, Iff.rfl⟩
    let p' : Cand := ⟨⟨S', H'⟩, hS'_ne, fun _ _ hab ↦ hH_le hab⟩
    have hpsi_le : komlosPsi C ε₁ k (#S' : ℝ) ≤ komlosPsi C ε₁ k (#S : ℝ) :=
      komlosPsi_mono (by linarith) hε₀.le hk
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset v.1 S)))
    exact not_lt_of_ge (hpMax p' (Finset.mem_univ _)) (lt_of_le_of_lt
      (div_le_div_of_nonneg_left hH_avg_pos.le (hpsi_pos (#S' : ℝ)) hpsi_le)
      (div_lt_div_of_pos_right (hiso'.averageDegree_eq.symm ▸ hstrict) (hpsi_pos (#S' : ℝ))))
  have hexp : IsSublinearExpander H ε₁ k := by
    intro X hX_lo hX_hi; by_contra! hN_lt
    let N := extNeighborFinset H X
    let X₁ : Finset S := X ∪ N; let X₂ : Finset S := Finset.univ \ X
    have hcardS_eq : Fintype.card S = #S := Fintype.card_coe S
    have hX₁_ne : X₁.Nonempty := (Finset.card_pos.mp
      (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hX_lo))).mono Finset.subset_union_left
    have hX₂_card : #X₂ = #S - #X := by
      change #(Finset.univ \ X) = #S - #X
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, hcardS_eq]
    rw [hcardS_eq] at hX_hi
    have hX_lt_S : #X < #S := Nat.cast_lt.mp (show (#X : ℝ) < (#S : ℝ) by linarith)
    have hX₂_ne : X₂.Nonempty := Finset.card_pos.mp (by rw [hX₂_card]; omega)
    let S₁ : Finset V := X₁.map (Function.Embedding.subtype _)
    let S₂ : Finset V := X₂.map (Function.Embedding.subtype _)
    let H₁ : SimpleGraph S₁ := (H.induce (X₁ : Set S)).comap (finsetSubtypeMapEquiv X₁).symm
    let H₂ : SimpleGraph S₂ := (H.induce (X₂ : Set S)).comap (finsetSubtypeMapEquiv X₂).symm
    have hiso₁ : H.induce (X₁ : Set S) ≃g H₁ := ⟨finsetSubtypeMapEquiv X₁, by simp [H₁]⟩
    have hiso₂ : H.induce (X₂ : Set S) ≃g H₂ := ⟨finsetSubtypeMapEquiv X₂, by simp [H₂]⟩
    let p₁ : Cand := ⟨⟨S₁, H₁⟩, hX₁_ne.map, fun _ _ hab ↦ hH_le hab⟩
    let p₂ : Cand := ⟨⟨S₂, H₂⟩, hX₂_ne.map, fun _ _ hab ↦ hH_le hab⟩
    have hedg_cov : #H.edgeFinset ≤
        #(H.induce (X₁ : Set S)).edgeFinset + #(H.induce (X₂ : Set S)).edgeFinset := by
      let E₁ := (H.induce (X₁ : Set S)).edgeFinset.image (Sym2.map Subtype.val)
      let E₂ := (H.induce (X₂ : Set S)).edgeFinset.image (Sym2.map Subtype.val)
      have hsub : H.edgeFinset ⊆ E₁ ∪ E₂ := fun e he ↦ by
        induction e using Sym2.ind with | _ a b =>
          have hab : H.Adj a b := SimpleGraph.mem_edgeFinset.mp he
          by_cases haX : a ∈ X
          · have hbX₁ : b ∈ X₁ := if hbX : b ∈ X then Finset.mem_union_left _ hbX
              else Finset.mem_union_right _ (mem_extNeighborFinset.mpr ⟨hbX, a, haX, hab⟩)
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s(⟨a, Finset.mem_union_left _ haX⟩,
              ⟨b, hbX₁⟩), (H.induce (X₁ : Set S)).mem_edgeFinset.mpr hab, rfl⟩)
          · by_cases hbX : b ∈ X
            · have haX₁ : a ∈ X₁ :=
                Finset.mem_union_right _ (mem_extNeighborFinset.mpr ⟨haX, b, hbX, hab.symm⟩)
              exact Finset.mem_union_left _ (Finset.mem_image.mpr
                ⟨s(⟨a, haX₁⟩, ⟨b, Finset.mem_union_left _ hbX⟩),
                 (H.induce (X₁ : Set S)).mem_edgeFinset.mpr hab, rfl⟩)
            · exact Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨s(⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haX⟩⟩,
                   ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbX⟩⟩),
                 (H.induce (X₂ : Set S)).mem_edgeFinset.mpr hab, rfl⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
    have _ : Nonempty S := hS.to_subtype
    have _ : Nonempty S₁ := hX₁_ne.map.to_subtype; have _ : Nonempty S₂ := hX₂_ne.map.to_subtype
    have havg_sum : (#S : ℝ) * H.averageDegree ≤
        (#S₁ : ℝ) * H₁.averageDegree + (#S₂ : ℝ) * H₂.averageDegree := by
      have h0 := H.averageDegree_mul_card_eq_two_mul_card_edgeFinset
      have h1 := H₁.averageDegree_mul_card_eq_two_mul_card_edgeFinset
      have h2 := H₂.averageDegree_mul_card_eq_two_mul_card_edgeFinset
      rw [hcardS_eq] at h0; rw [Fintype.card_coe S₁, ← hiso₁.card_edgeFinset_eq] at h1
      rw [Fintype.card_coe S₂, ← hiso₂.card_edgeFinset_eq] at h2
      have hedg_real : (#H.edgeFinset : ℝ) ≤ (#(H.induce (X₁ : Set S)).edgeFinset : ℝ) +
          (#(H.induce (X₂ : Set S)).edgeFinset : ℝ) := by exact_mod_cast hedg_cov
      linarith
    have hH₁_le_sc : H₁.averageDegree ≤ score pStar * komlosPsi C ε₁ k (#S₁ : ℝ) :=
      (div_le_iff₀ (hpsi_pos (#S₁ : ℝ))).mp (hpMax p₁ (Finset.mem_univ _))
    have hH₂_le_sc : H₂.averageDegree ≤ score pStar * komlosPsi C ε₁ k (#S₂ : ℝ) :=
      (div_le_iff₀ (hpsi_pos (#S₂ : ℝ))).mp (hpMax p₂ (Finset.mem_univ _))
    have hF_le : (#S : ℝ) * komlosPsi C ε₁ k (#S : ℝ) ≤
        (#S₁ : ℝ) * komlosPsi C ε₁ k (#S₁ : ℝ) + (#S₂ : ℝ) * komlosPsi C ε₁ k (#S₂ : ℝ) := by
      refine le_of_mul_le_mul_left ?_ hscore_pos
      have h1' := mul_le_mul_of_nonneg_left hH₁_le_sc (Nat.cast_nonneg #S₁)
      have h2' := mul_le_mul_of_nonneg_left hH₂_le_sc (Nat.cast_nonneg #S₂)
      rw [show H.averageDegree = score pStar * komlosPsi C ε₁ k (#S : ℝ) from
        (div_mul_cancel₀ _ (hpsi_pos (#S : ℝ)).ne').symm] at havg_sum
      linarith
    rw [show (#S₁ : ℝ) = (#X : ℝ) + (#N : ℝ) by
        dsimp [S₁, X₁]; rw [Finset.card_map,
          Finset.card_union_of_disjoint (disjoint_extNeighborFinset H X), Nat.cast_add],
      show (#S₂ : ℝ) = (#S : ℝ) - (#X : ℝ) by
        dsimp [S₂]; rw [Finset.card_map, hX₂_card, Nat.cast_sub hX_lt_S.le]] at hF_le
    linarith [komlos_split_ineq hC hε₀ hε₁ hk hX_lo hX_hi (Nat.cast_nonneg #N) hN_lt]
  exact ⟨S, hS, H, inferInstance, hH_le, hexp, le_trans hscore_star.le hH_avg_ge_score,
    hmin_deg, hH_avg_pos⟩

/-- Lower-bound corollary of `exists_isSublinearExpander_simpleGraph_subgraph` when
`d ≤ G.averageDegree`. -/
theorem exists_isSublinearExpander_simpleGraph_subgraph_of_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {C ε₁ k d : ℝ}
    (hC : 30 < C) (hε₀ : 0 < ε₁) (hε₁ : ε₁ ≤ 1 / (10 * C)) (hk : 0 < k) (hd : 0 < d)
    (hdG : d ≤ G.averageDegree) :
    ∃ (S : Finset V), S.Nonempty ∧ ∃ (H : SimpleGraph S) (_ : DecidableRel H.Adj),
      H ≤ G.induce (S : Set V) ∧ IsSublinearExpander H ε₁ k ∧
      (1 - C * ε₁ / Real.log 3) * d ≤ H.averageDegree ∧
      (∀ v : S, H.averageDegree / 2 ≤ (H.degree v : ℝ)) ∧ 0 < H.averageDegree := by
  obtain ⟨S, hS, H, instD, hle, hexp, havg, hmin, hpos⟩ :=
    exists_isSublinearExpander_simpleGraph_subgraph G hC hε₀ hε₁ hk (lt_of_lt_of_le hd hdG) rfl
  exact ⟨S, hS, H, instD, hle, hexp,
    le_trans (mul_le_mul_of_nonneg_left hdG (one_sub_komlosDelta_nonneg hC hε₀ hε₁)) havg,
    hmin, hpos⟩

/-- Komlós–Szemerédi expander subgraph theorem (`G.Subgraph` form):
every finite graph `G` with `G.averageDegree = d > 0` contains a nonempty subgraph `H : G.Subgraph`
whose coerced graph `H.coe` is an `(ε₁, k)`-sublinear expander with average degree at least
`(1 - C * ε₁ / log 3) * d` and minimum degree at least `H.coe.averageDegree / 2`. -/
theorem exists_isSublinearExpander_subgraph [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {C ε₁ k d : ℝ}
    (hC : 30 < C) (hε₀ : 0 < ε₁) (hε₁ : ε₁ ≤ 1 / (10 * C)) (hk : 0 < k) (hd : 0 < d)
    (hdG : G.averageDegree = d) :
    ∃ (H : G.Subgraph) (_ : Fintype H.verts) (_ : DecidableRel H.Adj),
      H.verts.Nonempty ∧ IsSublinearExpander H.coe ε₁ k ∧
      (1 - C * ε₁ / Real.log 3) * d ≤ H.coe.averageDegree ∧
      (∀ v : H.verts, H.coe.averageDegree / 2 ≤ (H.coe.degree v : ℝ)) ∧
      0 < H.coe.averageDegree := by
  classical
  obtain ⟨S, hS, H₀, _, hH₀_le, hexp, havg, hmin, hpos⟩ :=
    exists_isSublinearExpander_simpleGraph_subgraph G hC hε₀ hε₁ hk hd hdG
  let H : G.Subgraph :=
    { verts := (S : Set V)
      Adj := fun u v ↦ ∃ (hu : u ∈ S) (hv : v ∈ S), H₀.Adj ⟨u, hu⟩ ⟨v, hv⟩
      adj_sub := fun ⟨_, _, hadj⟩ ↦ hH₀_le hadj
      edge_vert := fun ⟨hu, _, _⟩ ↦ hu
      symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩⟩ }
  let instFV : Fintype H.verts := Finset.Subtype.fintype S
  let instDA : DecidableRel H.Adj := Classical.decRel H.Adj
  have hiso : H.coe ≃g H₀ :=
    ⟨Equiv.refl (S : Set V), fun {a b} ↦ ⟨fun h ↦ ⟨a.2, b.2, h⟩, fun ⟨_, _, h⟩ ↦ h⟩⟩
  have havg_eq : @SimpleGraph.averageDegree H.verts instFV H.coe
      (inferInstanceAs (DecidableRel H.coe.Adj)) = H₀.averageDegree := hiso.averageDegree_eq
  refine ⟨H, instFV, instDA, hS, (Iso.isSublinearExpander_iff hiso).mpr hexp, ?_, fun v ↦ ?_, ?_⟩
  · rw [havg_eq]; exact havg
  · rw [havg_eq]
    have hdeg_eq : @SimpleGraph.degree H.verts H.coe v
        (SimpleGraph.Subgraph.coeFiniteAt v) = H₀.degree (hiso v) :=
      (congrArg (@SimpleGraph.degree H.verts H.coe v) (Subsingleton.elim _ _)).trans
        (hiso.degree_eq v).symm
    exact le_trans (hmin (hiso v)) (Nat.cast_le.mpr hdeg_eq.symm.le)
  · rw [havg_eq]; exact hpos

/-- Lower-bound corollary of `exists_isSublinearExpander_subgraph` when `d ≤ G.averageDegree`. -/
theorem exists_isSublinearExpander_subgraph_of_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {C ε₁ k d : ℝ}
    (hC : 30 < C) (hε₀ : 0 < ε₁) (hε₁ : ε₁ ≤ 1 / (10 * C)) (hk : 0 < k) (hd : 0 < d)
    (hdG : d ≤ G.averageDegree) :
    ∃ (H : G.Subgraph) (_ : Fintype H.verts) (_ : DecidableRel H.Adj),
      H.verts.Nonempty ∧ IsSublinearExpander H.coe ε₁ k ∧
      (1 - C * ε₁ / Real.log 3) * d ≤ H.coe.averageDegree ∧
      (∀ v : H.verts, H.coe.averageDegree / 2 ≤ (H.coe.degree v : ℝ)) ∧
      0 < H.coe.averageDegree := by
  obtain ⟨H, instF, instD, hne, hexp, havg, hmin, hpos⟩ :=
    exists_isSublinearExpander_subgraph G hC hε₀ hε₁ hk (lt_of_lt_of_le hd hdG) rfl
  exact ⟨H, instF, instD, hne, hexp,
    le_trans (mul_le_mul_of_nonneg_left hdG (one_sub_komlosDelta_nonneg hC hε₀ hε₁)) havg,
    hmin, hpos⟩

end ExpanderSubgraphExistence

/-! ### 5. Short Paths Avoiding Small Vertex Sets and Sharpness -/

section ShortPathAvoiding

variable {V : Type*}

private lemma setBallFinset_induce_compl_gt_half [Fintype V] {H : SimpleGraph V}
    {ε₁ x : ℝ} {X W : Finset V} [Fintype (Wᶜ : Set V)] {X₀ : Finset (Wᶜ : Set V)}
    (hε₀ : 0 < ε₁) (hε₁ : ε₁ ≤ 1) (hexp : IsSublinearExpander H ε₁ 15)
    (hx8 : 8 ≤ x) (hxX : x ≤ (#X : ℝ))
    (hW : (#W : ℝ) ≤ (1 / 4) * sublinearEps x ε₁ 15 * x)
    (hX₀ : ∀ u : (Wᶜ : Set V), u ∈ X₀ ↔ (u : V) ∈ X) :
    let K : ℕ := ⌊(1 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3⌋₊
    (Fintype.card V : ℝ) / 2 < (#(setBallFinset (H.induce (Wᶜ : Set V)) X₀ K) : ℝ) := by
  classical
  intro K
  have hn_real : (8 : ℝ) ≤ (Fintype.card V : ℝ) :=
    le_trans hx8 (le_trans hxX (Nat.cast_le.mpr (Finset.card_le_univ X)))
  have hW_bound : (#W : ℝ) ≤ (1 / 4) * ε₁ * (x / (Real.log x) ^ 2) := by
    rw [sublinearEps_of_ge (by linarith), show 15 * x / 15 = x by ring] at hW
    linarith [show (1 / 4) * (ε₁ / (Real.log x) ^ 2) * x =
      (1 / 4) * ε₁ * (x / (Real.log x) ^ 2) by ring]
  have hX₀_card : #X₀ = #(X \ W) := Finset.card_bij (fun u _ ↦ u.1)
    (fun u hu ↦ Finset.mem_sdiff.mpr ⟨(hX₀ u).mp hu, fun hw ↦ u.2 hw⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, fun hw ↦ (Finset.mem_sdiff.mp hv).2 hw⟩,
      (hX₀ _).mpr (Finset.mem_sdiff.mp hv).1, rfl⟩)
  have hlogx_gt2 : 2 < Real.log x := two_lt_log_of_seven_point_five_le (by linarith)
  have hsq_gt4 : (4 : ℝ) < (Real.log x) ^ 2 := by nlinarith
  have hW_le_x16 : (#W : ℝ) ≤ (1 / 16) * x := by
    have : x / (Real.log x) ^ 2 ≤ x / 4 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) hsq_gt4.le
    nlinarith [show 0 ≤ x / (Real.log x) ^ 2 by positivity]
  have hX₀_ge_34x : (3 / 4) * x ≤ (#X₀ : ℝ) := by
    have hW_le_nat : #W ≤ #X := by exact_mod_cast (show (#W : ℝ) ≤ (#X : ℝ) by linarith)
    have hcast : (#X : ℝ) - (#W : ℝ) ≤ (#(X \ W) : ℝ) := by
      rw [← Nat.cast_sub hW_le_nat]; exact Nat.cast_le.mpr (Finset.le_card_sdiff W X)
    rw [hX₀_card]; linarith
  have hX₀_ge8 : (8 : ℝ) ≤ (#X₀ : ℝ) := by
    by_cases hx_lt : x < 32 / 3
    · have hW0 : W = ∅ := Finset.card_eq_zero.mp (by
        have : #W < 1 := by exact_mod_cast (show (#W : ℝ) < 1 by linarith)
        omega)
      rw [hX₀_card, hW0, Finset.sdiff_empty]; linarith
    · linarith
  let H' := H.induce (Wᶜ : Set V)
  by_contra! hle_half
  have hpot : ∀ r ≤ K, (Real.log 8) ^ 3 + (17 / 10) * (r : ℝ) * ε₁ ≤
      (Real.log (#(setBallFinset H' X₀ r) : ℝ)) ^ 3 := by
    intro r hrK; induction r with
    | zero =>
      simp only [setBallFinset_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      exact pow_le_pow_left₀ (Real.log_nonneg (by norm_num))
        (Real.log_le_log (by norm_num) hX₀_ge8) 3
    | succ r ih =>
      have hr_le : r ≤ K := Nat.le_of_succ_le hrK
      let B_r := setBallFinset H' X₀ r
      have hBr_ge_X₀ : (#X₀ : ℝ) ≤ (#B_r : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (subset_setBallFinset H' X₀ r))
      have hBr_ge8 : (8 : ℝ) ≤ (#B_r : ℝ) := le_trans hX₀_ge8 hBr_ge_X₀
      have hBr_le_half : (#B_r : ℝ) ≤ (Fintype.card V : ℝ) / 2 :=
        le_trans (Nat.cast_le.mpr (Finset.card_le_card (setBallFinset_mono hr_le))) hle_half
      let B_V : Finset V := B_r.map (Function.Embedding.subtype _)
      have hBV_card : #B_V = #B_r := Finset.card_map _
      have hBV_sub : (B_V : Set V) ⊆ (Wᶜ : Set V) := fun v hv ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv; exact u.2
      have hBV_iff : ∀ u : (Wᶜ : Set V), u ∈ B_r ↔ (u : V) ∈ B_V := fun u ↦
        ⟨fun hu ↦ Finset.mem_map.mpr ⟨u, hu, rfl⟩,
          fun hu ↦ by obtain ⟨u', hu', hval⟩ := Finset.mem_map.mp hu; exact Subtype.ext hval ▸ hu'⟩
      have hN_ind : #(extNeighborFinset H B_V) ≤ #(extNeighborFinset H' B_r) + #W := by
        have := card_extNeighborFinset_induce_compl_ge H hBV_sub hBV_iff; dsimp [H']; omega
      have hN_H := hexp B_V (by rw [hBV_card]; linarith) (by rw [hBV_card]; exact hBr_le_half)
      rw [hBV_card, sublinearEps_of_ge (by linarith),
        show 15 * (#B_r : ℝ) / 15 = (#B_r : ℝ) by ring] at hN_H
      have hW_le_third : (#W : ℝ) ≤ (1 / 3) * ε₁ * ((#B_r : ℝ) / (Real.log (#B_r : ℝ)) ^ 2) := by
        by_cases hx_le_Br : x ≤ (#B_r : ℝ)
        · have hmono := div_log_sq_mono (le_trans exp_two_lt_seven_point_five.le (by linarith))
            hx_le_Br
          have h1 := mul_le_mul_of_nonneg_left hmono (show 0 ≤ (1 / 4) * ε₁ by positivity)
          linarith [show 0 ≤ ε₁ * ((#B_r : ℝ) / (Real.log (#B_r : ℝ)) ^ 2) by positivity]
        · push Not at hx_le_Br
          have hlogBr_pos : 0 < Real.log (#B_r : ℝ) :=
            lt_trans zero_lt_two (two_lt_log_of_seven_point_five_le (by linarith))
          have hsq_le : (Real.log (#B_r : ℝ)) ^ 2 ≤ (Real.log x) ^ 2 :=
            pow_le_pow_left₀ hlogBr_pos.le (Real.log_le_log (by linarith) hx_le_Br.le) 2
          have hdiv : x / (Real.log x) ^ 2 ≤ ((4 / 3) * (#B_r : ℝ)) / (Real.log (#B_r : ℝ)) ^ 2 :=
            le_trans (div_le_div_of_nonneg_left (by linarith) (by positivity) hsq_le)
              (div_le_div_of_nonneg_right (by linarith) (by positivity))
          have hmul43 := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ (1 / 4) * ε₁ by positivity)
          linarith [show (1 / 4) * ε₁ * (((4 / 3) * (#B_r : ℝ)) / (Real.log (#B_r : ℝ)) ^ 2) =
            (1 / 3) * ε₁ * ((#B_r : ℝ) / (Real.log (#B_r : ℝ)) ^ 2) by ring]
      have hN'_ge : (2 / 3) * ε₁ * ((#B_r : ℝ) / (Real.log (#B_r : ℝ)) ^ 2) ≤
          (#(extNeighborFinset H' B_r) : ℝ) := by
        rw [show ε₁ / (Real.log (#B_r : ℝ)) ^ 2 * (#B_r : ℝ) =
          ε₁ * ((#B_r : ℝ) / (Real.log (#B_r : ℝ)) ^ 2) by ring] at hN_H
        have hcast : (#(extNeighborFinset H B_V) : ℝ) ≤
            (#(extNeighborFinset H' B_r) : ℝ) + (#W : ℝ) := by exact_mod_cast hN_ind
        linarith
      have hnext_card : (#B_r : ℝ) * (1 + (2 / 3) * ε₁ / (Real.log (#B_r : ℝ)) ^ 2) ≤
          (#(setBallFinset H' X₀ (r + 1)) : ℝ) := by
        have hstep_real : (#(setBallFinset H' X₀ (r + 1)) : ℝ) =
            (#B_r : ℝ) + (#(extNeighborFinset H' B_r) : ℝ) := by
          exact_mod_cast card_setBallFinset_succ H' X₀ r
        linarith [show (#B_r : ℝ) * (1 + (2 / 3) * ε₁ / (Real.log (#B_r : ℝ)) ^ 2) =
          (#B_r : ℝ) + (2 / 3) * ε₁ * ((#B_r : ℝ) / (Real.log (#B_r : ℝ)) ^ 2) by ring]
      have h1_le_lhs : 1 ≤ (#B_r : ℝ) * (1 + (2 / 3) * ε₁ / (Real.log (#B_r : ℝ)) ^ 2) := by
        linarith [show 0 ≤ (#B_r : ℝ) * ((2 / 3) * ε₁ / (Real.log (#B_r : ℝ)) ^ 2) by positivity]
      have hlog_mono := pow_le_pow_left₀ (Real.log_nonneg h1_le_lhs)
        (Real.log_le_log (by linarith) hnext_card) 3
      push_cast; linarith [ih hr_le, log_cube_step_bound hBr_ge8 hε₀ hε₁]
  have hpot_K := hpot K le_rfl
  have hBK_ge8 : (8 : ℝ) ≤ (#(setBallFinset H' X₀ K) : ℝ) :=
    le_trans hX₀_ge8 (Nat.cast_le.mpr (Finset.card_le_card (subset_setBallFinset H' X₀ K)))
  have hlog_BK_le := pow_le_pow_left₀ (Real.log_nonneg (by linarith))
    (Real.log_le_log (by linarith) (show (#(setBallFinset H' X₀ K) : ℝ) ≤ Fintype.card V by
      linarith)) 3
  have hKε_gt : (Real.log (Fintype.card V : ℝ)) ^ 3 - ε₁ < (K : ℝ) * ε₁ := by
    have hK_gt : (1 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3 - 1 < (K : ℝ) := by
      linarith [Nat.lt_floor_add_one ((1 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3)]
    have hmul := mul_lt_mul_of_pos_right hK_gt hε₀
    linarith [show ((1 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3 - 1) * ε₁ =
      (Real.log (Fintype.card V : ℝ)) ^ 3 - ε₁ by field_simp [hε₀.ne']]
  have hlog8_cube : (8 : ℝ) < (Real.log 8) ^ 3 := by
    have h23 := pow_lt_pow_left₀ (two_lt_log_of_seven_point_five_le (u := 8) (by norm_num))
      (by norm_num) (by decide : 3 ≠ 0)
    norm_num at h23; exact h23
  have hlogn_cube_nonneg : 0 ≤ (Real.log (Fintype.card V : ℝ)) ^ 3 :=
    pow_nonneg (Real.log_nonneg (by linarith)) 3
  linarith [show (17 / 10) * ((Real.log (Fintype.card V : ℝ)) ^ 3 - ε₁) <
    (17 / 10) * (K : ℝ) * ε₁ by linarith]

/-- Short path avoiding a vertex set `W` in an `(ε₁, 15)`-sublinear expander when `0 < ε₁ ≤ 1`:
for any vertex subsets `X, X', W` with `8 ≤ x ≤ #X`, `x ≤ #X'`, and
`#W ≤ (1 / 4) * sublinearEps x ε₁ 15 * x`, there exist `u ∈ X \ W`, `v ∈ X' \ W`, and a simple path
in `H.induce (Wᶜ : Set V)` between them of length at most `(2 / ε₁) * (log |V|) ^ 3`. -/
theorem exists_short_path_avoiding [Fintype V] {H : SimpleGraph V}
    {ε₁ x : ℝ} {X X' W : Finset V}
    (hε₀ : 0 < ε₁) (hε₁ : ε₁ ≤ 1)
    (hexp : IsSublinearExpander H ε₁ 15)
    (hx8 : 8 ≤ x) (hxX : x ≤ (#X : ℝ)) (hxX' : x ≤ (#X' : ℝ))
    (hW : (#W : ℝ) ≤ (1 / 4) * sublinearEps x ε₁ 15 * x) :
    ∃ (u : (Wᶜ : Set V)) (v : (Wᶜ : Set V)) (p : (H.induce (Wᶜ : Set V)).Walk u v),
      (u : V) ∈ X ∧ (v : V) ∈ X' ∧ p.IsPath ∧
      (p.length : ℝ) ≤ (2 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3 := by
  classical
  let H' := H.induce (Wᶜ : Set V)
  let X₀ : Finset (Wᶜ : Set V) := Finset.univ.filter fun u ↦ (u : V) ∈ X
  let X'₀ : Finset (Wᶜ : Set V) := Finset.univ.filter fun u ↦ (u : V) ∈ X'
  let K : ℕ := ⌊(1 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3⌋₊
  have hB₁ := setBallFinset_induce_compl_gt_half hε₀ hε₁ hexp hx8 hxX hW
    (X₀ := X₀) (fun _ ↦ Finset.mem_filter_univ _)
  have hB₂ := setBallFinset_induce_compl_gt_half hε₀ hε₁ hexp hx8 hxX' hW
    (X₀ := X'₀) (fun _ ↦ Finset.mem_filter_univ _)
  let B₁ := setBallFinset H' X₀ K
  let B₂ := setBallFinset H' X'₀ K
  have hcard_Wc : (Fintype.card (Wᶜ : Set V) : ℝ) ≤ (Fintype.card V : ℝ) :=
    Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
  have hsum_gt : Fintype.card (Wᶜ : Set V) < #B₁ + #B₂ := by
    have : (Fintype.card (Wᶜ : Set V) : ℝ) < (#B₁ : ℝ) + (#B₂ : ℝ) := by
      change (Fintype.card V : ℝ) / 2 < (#B₁ : ℝ) at hB₁
      change (Fintype.card V : ℝ) / 2 < (#B₂ : ℝ) at hB₂; linarith
    exact_mod_cast this
  have hinter_ne : (B₁ ∩ B₂).Nonempty := by
    by_contra hemp
    have hdisj := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
    have hunion_le : #(B₁ ∪ B₂) ≤ Fintype.card (Wᶜ : Set V) := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj] at hunion_le; omega
  obtain ⟨z, hz⟩ := hinter_ne
  obtain ⟨u, hu₀, p₁, hp₁⟩ := mem_setBallFinset_iff_exists_walk.mp (Finset.mem_inter.mp hz).1
  obtain ⟨v, hv₀, p₂, hp₂⟩ := mem_setBallFinset_iff_exists_walk.mp (Finset.mem_inter.mp hz).2
  let w := p₁.append p₂.reverse
  let p : H'.Walk u v := w.bypass
  have hp_len_nat : p.length ≤ 2 * K := by
    calc p.length ≤ w.length := w.length_bypass_le_length
      _ = p₁.length + p₂.length := by rw [SimpleGraph.Walk.length_append,
          SimpleGraph.Walk.length_reverse]
      _ ≤ 2 * K := by omega
  have hn_ge1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) :=
    le_trans (by norm_num) (le_trans hx8 (le_trans hxX (Nat.cast_le.mpr (Finset.card_le_univ X))))
  have hK_le : (K : ℝ) ≤ (1 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3 :=
    Nat.floor_le (mul_nonneg (by positivity) (pow_nonneg (Real.log_nonneg hn_ge1) 3))
  have hp_len : (p.length : ℝ) ≤ (2 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3 := by
    have hcast : (p.length : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hp_len_nat
    linarith [show 2 * ((1 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3) =
      (2 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3 by ring]
  exact ⟨u, v, p, (Finset.mem_filter.mp hu₀).2, (Finset.mem_filter.mp hv₀).2,
    w.bypass_isPath, hp_len⟩

/-- Explicit counterexample on `Fin 100` showing that the upper bound `ε₁ ≤ 1` in
`exists_short_path_avoiding` cannot be omitted: for `ε₁ = 3`, the disjoint union of `7` isolated
vertices `{0, …, 6}` and the `93`-clique on `{7, …, 99}` is a `(3, 15)`-sublinear expander, yet
`X = {0, …, 7}`, `X' = {8, …, 15}`, `x = 8`, and `W = {7}` satisfy `#X = #X' = 8` and
`#W = 1 ≤ (1 / 4) * sublinearEps 8 3 15 * 8` while no walk in `H - W` connects `X \ W` to
`X' \ W`. -/
theorem not_forall_avoidW_short_path_of_one_lt_eps :
    ∃ (H : SimpleGraph (Fin 100)) (ε₁ x : ℝ) (X X' W : Finset (Fin 100)),
      0 < ε₁ ∧
      IsSublinearExpander H ε₁ 15 ∧
      8 ≤ x ∧ x ≤ (#X : ℝ) ∧ x ≤ (#X' : ℝ) ∧
      (#W : ℝ) ≤ (1 / 4) * sublinearEps x ε₁ 15 * x ∧
      ¬ ∃ (u : (Wᶜ : Set (Fin 100))) (v : (Wᶜ : Set (Fin 100)))
          (_ : (H.induce (Wᶜ : Set (Fin 100))).Walk u v),
          (u : Fin 100) ∈ X ∧ (v : Fin 100) ∈ X' := by
  let H : SimpleGraph (Fin 100) :=
    { Adj := fun i j ↦ i ≠ j ∧ 7 ≤ i.val ∧ 7 ≤ j.val
      symm := ⟨fun _ _ ⟨hne, hi, hj⟩ ↦ ⟨hne.symm, hj, hi⟩⟩
      loopless := ⟨fun _ ⟨hne, _, _⟩ ↦ hne rfl⟩ }
  let X : Finset (Fin 100) := Finset.univ.filter fun i ↦ i.val < 8
  let X' : Finset (Fin 100) := Finset.univ.filter fun i ↦ 8 ≤ i.val ∧ i.val < 16
  let W : Finset (Fin 100) := {⟨7, by omega⟩}
  refine ⟨H, 3, 8, X, X', W, by norm_num, ?_, le_rfl, ?_, ?_, ?_, ?_⟩
  · intro S hS_lo hS_hi
    rw [Fintype.card_fin 100] at hS_hi
    have hS_ge8_nat : 8 ≤ #S := by
      by_contra! hlt8; have : (#S : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ hlt8
      linarith
    have hS_le50_nat : #S ≤ 50 := by exact_mod_cast (show (#S : ℝ) ≤ 50 by linarith)
    let iso7 : Finset (Fin 100) := Finset.univ.filter fun i ↦ i.val < 7
    have hiso7_card : #iso7 = 7 := by decide
    obtain ⟨u₀, hu₀S, hu₀_not⟩ := Finset.not_subset.mp
      (fun hsub : S ⊆ iso7 ↦ by have := Finset.card_le_card hsub; omega)
    have hu₀_ge7 : 7 ≤ u₀.val := by simpa [iso7] using hu₀_not
    let clq : Finset (Fin 100) := Finset.univ.filter fun i ↦ 7 ≤ i.val
    have hclq_card : #clq = 93 := by decide
    have hclq_sub : clq \ S ⊆ extNeighborFinset H S := fun v hv ↦ by
      obtain ⟨hv_clq, hv_notS⟩ := Finset.mem_sdiff.mp hv
      exact mem_extNeighborFinset.mpr ⟨hv_notS, u₀, hu₀S,
        ⟨fun heq ↦ hv_notS (heq ▸ hu₀S), hu₀_ge7, (Finset.mem_filter.mp hv_clq).2⟩⟩
    have hN_ge43 : 43 ≤ #(extNeighborFinset H S) := by
      have h1 : 93 - #S ≤ #(clq \ S) := hclq_card ▸ Finset.le_card_sdiff S clq
      have h2 := Finset.card_le_card hclq_sub; omega
    rw [sublinearEps_of_ge (by linarith), show 15 * (#S : ℝ) / 15 = (#S : ℝ) by ring]
    have hlogS_gt2 : 2 < Real.log (#S : ℝ) := two_lt_log_of_seven_point_five_le
      (by linarith [show (8 : ℝ) ≤ #S by exact_mod_cast hS_ge8_nat])
    have hsq_gt4 : (4 : ℝ) < (Real.log (#S : ℝ)) ^ 2 := by nlinarith
    have hS_le50_real : (#S : ℝ) ≤ 50 := by exact_mod_cast hS_le50_nat
    have hlhs_le : 3 / (Real.log (#S : ℝ)) ^ 2 * (#S : ℝ) ≤ 3 / 4 * 50 :=
      le_trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq_gt4.le) (Nat.cast_nonneg _))
        (by linarith)
    linarith [show (43 : ℝ) ≤ #(extNeighborFinset H S) by exact_mod_cast hN_ge43]
  · rw [show #X = 8 by decide]; norm_num
  · rw [show #X' = 8 by decide]; norm_num
  · rw [Finset.card_singleton, Nat.cast_one, sublinearEps_of_ge (by norm_num),
      show (15 : ℝ) * 8 / 15 = 8 by norm_num]
    have hlog8 : Real.log 8 < 2.1 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
      have h2 := Real.log_two_lt_d9; norm_num at h2 ⊢; linarith
    have hlog8_pos : 0 < Real.log 8 := Real.log_pos (by norm_num)
    rw [show (1 / 4) * (3 / (Real.log 8) ^ 2) * 8 = 6 / (Real.log 8) ^ 2 by ring,
      le_div_iff₀ (by positivity)]
    nlinarith
  · rintro ⟨u, v, p, huX, hvX'⟩
    have hu_lt8 : u.1.val < 8 := (Finset.mem_filter.mp huX).2
    have hu_ne7 : u.1.val ≠ 7 := fun h7 ↦
      u.2 (by change u.1 ∈ W; simp only [W, Finset.mem_singleton]; exact Fin.ext h7)
    have hv_ge8 : 8 ≤ v.1.val := ((Finset.mem_filter.mp hvX').2).1
    cases p with
    | nil => omega
    | cons hadj _ => have : 7 ≤ u.1.val := hadj.2.1; omega

end ShortPathAvoiding

/-! ### 6. Robust Linear-Size Balls and Connected Prescribed-Size Subsets -/

section RobustBallsAndConnectedSubsets

variable {V : Type*}

private lemma card_extNeighborFinset_union_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) [Fintype (Uᶜ : Set V)] (S : Finset (Uᶜ : Set V)) :
    #(extNeighborFinset G (U ∪ S.map (Function.Embedding.subtype _))) ≤
      #(extNeighborFinset G U) + #(extNeighborFinset (G.induce (Uᶜ : Set V)) S) := by
  classical
  let SV : Finset V := S.map (Function.Embedding.subtype _)
  let NS : Finset V :=
    (extNeighborFinset (G.induce (Uᶜ : Set V)) S).map (Function.Embedding.subtype _)
  have hsub : extNeighborFinset G (U ∪ SV) ⊆ extNeighborFinset G U ∪ NS := fun x hx ↦ by
    obtain ⟨hxUS, y, hyUS, hyx⟩ := mem_extNeighborFinset.mp hx
    have hxU : x ∉ U := fun h ↦ hxUS (Finset.mem_union_left _ h)
    have hxSV : x ∉ SV := fun h ↦ hxUS (Finset.mem_union_right _ h)
    rcases Finset.mem_union.mp hyUS with hyU | hySV
    · exact Finset.mem_union_left _ (mem_extNeighborFinset.mpr ⟨hxU, y, hyU, hyx⟩)
    · obtain ⟨y', hy'S, rfl⟩ := Finset.mem_map.mp hySV
      have hx'S : (⟨x, hxU⟩ : (Uᶜ : Set V)) ∉ S := fun h ↦
        hxSV (Finset.mem_map.mpr ⟨⟨x, hxU⟩, h, rfl⟩)
      exact Finset.mem_union_right _ (Finset.mem_map.mpr
        ⟨⟨x, hxU⟩, mem_extNeighborFinset.mpr ⟨hx'S, y', hy'S, hyx⟩, rfl⟩)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans_eq (by rw [Finset.card_map]))

/-- Existence of a linear-size ball of polylogarithmic radius after deleting a small vertex set:
in an `(ε₁, 15)`-sublinear expander `H` on `n ≥ 60` vertices with `0 < ε₁ ≤ 1` and
`#W ≤ ε₁ * n / (20 * (log n) ^ 2)`, there exist `v ∈ Wᶜ` and `r : ℕ` with
`(r : ℝ) ≤ (20 / ε₁) * (log n) ^ 3` such that
`#((H.induce Wᶜ).metricBallFinset v r) ≥ n / 10`. -/
theorem exists_large_ball_induce_compl [Fintype V] {H : SimpleGraph V} {ε₁ : ℝ} {W : Finset V}
    [Fintype (Wᶜ : Set V)] (hε₀ : 0 < ε₁) (hε₁ : ε₁ ≤ 1) (hexp : IsSublinearExpander H ε₁ 15)
    (hn : 60 ≤ Fintype.card V)
    (hW : (#W : ℝ) ≤ ε₁ * (Fintype.card V : ℝ) / (20 * (Real.log (Fintype.card V : ℝ)) ^ 2)) :
    ∃ (v : (Wᶜ : Set V)) (r : ℕ),
      (r : ℝ) ≤ (20 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3 ∧
      (Fintype.card V : ℝ) / 10 ≤ (#((H.induce (Wᶜ : Set V)).metricBallFinset v r) : ℝ) := by
  classical
  let n : ℝ := Fintype.card V
  have hn60 : (60 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hlogn_gt4 : 4 < Real.log n := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [show Real.exp 4 = (Real.exp 1) ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
    linarith [pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide : 4 ≠ 0),
      show (2.72 : ℝ) ^ 4 < 60 by norm_num]
  have hlogn_pos : 0 < Real.log n := by linarith
  let c : ℝ := ε₁ / (2 * (Real.log n) ^ 2)
  have hc_pos : 0 < c := by positivity
  have hc_le : c ≤ 1 / 32 := by
    dsimp [c]; have hsq : (16 : ℝ) ≤ (Real.log n) ^ 2 := by nlinarith
    calc ε₁ / (2 * (Real.log n) ^ 2) ≤ 1 / (2 * 16) :=
          div_le_div₀ zero_le_one hε₁ (by norm_num) (by linarith)
      _ = 1 / 32 := by norm_num
  have hW_c : (#W : ℝ) ≤ (1 / 10) * c * n := by
    linarith [show ε₁ * n / (20 * (Real.log n) ^ 2) = (1 / 10) * c * n by dsimp [c]; ring]
  have hW_le_n20 : (#W : ℝ) ≤ n / 20 := by
    linarith [mul_le_mul_of_nonneg_right hc_le (show 0 ≤ n by linarith)]
  let DefSet : Finset (Finset (Wᶜ : Set V)) := Finset.univ.filter fun U ↦
    (#U : ℝ) ≤ n / 2 ∧ (#(extNeighborFinset (H.induce (Wᶜ : Set V)) U) : ℝ) ≤ c * (#U : ℝ)
  obtain ⟨U, hU_mem, hU_max⟩ := Finset.exists_max_image DefSet Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; linarith, by simp⟩⟩
  obtain ⟨hU_le_half, hU_def⟩ := (Finset.mem_filter.mp hU_mem).2
  have hU_lt_n5 : (#U : ℝ) < n / 5 := by
    by_contra! hU_ge
    let UV : Finset V := U.map (Function.Embedding.subtype _)
    have hUV_card : #UV = #U := Finset.card_map _
    have hUV_sub : (UV : Set V) ⊆ (Wᶜ : Set V) := fun w hw ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hw; exact u.2
    have hUV_iff : ∀ u : (Wᶜ : Set V), u ∈ U ↔ (u : V) ∈ UV := fun u ↦
      ⟨fun hu ↦ Finset.mem_map.mpr ⟨u, hu, rfl⟩,
        fun hu ↦ by obtain ⟨u', hu', hval⟩ := Finset.mem_map.mp hu; exact Subtype.ext hval ▸ hu'⟩
    have hN_ind : #(extNeighborFinset H UV) ≤
        #(extNeighborFinset (H.induce (Wᶜ : Set V)) U) + #W := by
      have := card_extNeighborFinset_induce_compl_ge H hUV_sub hUV_iff; omega
    have hN_H := hexp UV (by rw [hUV_card]; linarith) (by rw [hUV_card]; exact hU_le_half)
    rw [hUV_card, sublinearEps_of_ge (by linarith),
      show 15 * (#U : ℝ) / 15 = (#U : ℝ) by ring] at hN_H
    have hlogU_pos : 0 < Real.log (#U : ℝ) := Real.log_pos (by linarith)
    have hsq_lt : (Real.log (#U : ℝ)) ^ 2 < (Real.log n) ^ 2 :=
      pow_lt_pow_left₀ (Real.log_lt_log (by linarith) (by linarith)) hlogU_pos.le (by decide)
    have h2c_lt : 2 * c * (#U : ℝ) < ε₁ / (Real.log (#U : ℝ)) ^ 2 * (#U : ℝ) := by
      rw [show 2 * c = ε₁ / (Real.log n) ^ 2 by dsimp [c]; ring]
      exact mul_lt_mul_of_pos_right
        (div_lt_div_of_pos_left hε₀ (by positivity) hsq_lt) (by linarith)
    have hcast : (#(extNeighborFinset H UV) : ℝ) ≤
        (#(extNeighborFinset (H.induce (Wᶜ : Set V)) U) : ℝ) + (#W : ℝ) := by exact_mod_cast hN_ind
    linarith [lt_of_mul_lt_mul_left (by linarith : c * (#U : ℝ) < c * (n / 10)) hc_pos.le]
  have hcard_Wc : (4 / 5) * n ≤ (Fintype.card (Wᶜ : Set V) : ℝ) := by
    let complFin : Finset V := Finset.univ \ W
    rw [Fintype.card_congr {
        toFun := fun u : (Wᶜ : Set V) ↦
          (⟨u.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hw ↦ u.2 hw⟩⟩ : complFin)
        invFun := fun u ↦ ⟨u.1, fun hw ↦ (Finset.mem_sdiff.mp u.2).2 hw⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl },
      Fintype.card_coe complFin, Finset.card_sdiff_of_subset (Finset.subset_univ W),
      Finset.card_univ, Nat.cast_sub (Finset.card_le_univ W)]
    linarith
  obtain ⟨v₀, hv₀_sdiff⟩ : (Finset.univ \ U).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ]
    have hlt : #U < Fintype.card (Wᶜ : Set V) :=
      Nat.cast_lt.mp (show (#U : ℝ) < Fintype.card (Wᶜ : Set V) by linarith)
    omega)
  let v : (Uᶜ : Set (Wᶜ : Set V)) := ⟨v₀, fun h ↦ (Finset.mem_sdiff.mp hv₀_sdiff).2 h⟩
  let H' := H.induce (Wᶜ : Set V)
  let H'' := H'.induce (Uᶜ : Set (Wᶜ : Set V))
  let R : ℕ := ⌊(20 / ε₁) * (Real.log n) ^ 3⌋₊
  have hR_le : (R : ℝ) ≤ (20 / ε₁) * (Real.log n) ^ 3 := Nat.floor_le (by positivity)
  have hball_sub : #(H''.metricBallFinset v R) ≤ #(H'.metricBallFinset v₀ R) := by
    refine (Finset.card_map (Function.Embedding.subtype _)).symm.trans_le (Finset.card_le_card ?_)
    intro w hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨p, hp⟩ := mem_metricBallFinset_iff_exists_walk.mp hu
    exact mem_metricBallFinset_iff_exists_walk.mpr
      ⟨p.map ⟨Subtype.val, fun hadj ↦ hadj⟩, by simpa using hp⟩
  refine ⟨v₀, R, hR_le, le_trans ?_ (Nat.cast_le.mpr hball_sub)⟩
  by_contra! hBR_lt
  have hpow_growth : ∀ r ≤ R, (1 + c) ^ r ≤ (#(H''.metricBallFinset v r) : ℝ) := by
    intro r hr; induction r with
    | zero => rw [metricBallFinset_zero]; simp
    | succ r ih =>
      have hr_le : r ≤ R := Nat.le_of_succ_le hr
      let Br := H''.metricBallFinset v r
      have hBr_lt : (#Br : ℝ) < n / 10 := lt_of_le_of_lt
        (Nat.cast_le.mpr (Finset.card_le_card (SimpleGraph.metricBallFinset_mono hr_le))) hBR_lt
      let Br_sub : Finset (Wᶜ : Set V) := Br.map (Function.Embedding.subtype _)
      have hdisj : Disjoint U Br_sub := Finset.disjoint_right.mpr fun x hx ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx; exact u.2
      have hcard_union : #(U ∪ Br_sub) = #U + #Br := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
      have hBr_pos : 1 ≤ #Br := Finset.card_pos.mpr ⟨v, H''.self_mem_metricBallFinset v r⟩
      have hnot_mem : U ∪ Br_sub ∉ DefSet := fun hmem ↦ by have := hU_max _ hmem; omega
      have hnot_def : c * (#(U ∪ Br_sub) : ℝ) < (#(extNeighborFinset H' (U ∪ Br_sub)) : ℝ) := by
        simp only [DefSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le]
          at hnot_mem
        exact hnot_mem.resolve_left (by rw [hcard_union, Nat.cast_add]; linarith)
      have hsub_add : (#(extNeighborFinset H' (U ∪ Br_sub)) : ℝ) ≤
          (#(extNeighborFinset H' U) : ℝ) + (#(extNeighborFinset H'' Br) : ℝ) := by
        exact_mod_cast card_extNeighborFinset_union_le H' U Br
      have hN''_gt : c * (#Br : ℝ) < (#(extNeighborFinset H'' Br) : ℝ) := by
        rw [hcard_union, Nat.cast_add] at hnot_def; linarith
      have hstep : (#(H''.metricBallFinset v (r + 1)) : ℝ) =
          (#Br : ℝ) + (#(extNeighborFinset H'' Br) : ℝ) := by
        have : #(H''.metricBallFinset v (r + 1)) = #Br + #(extNeighborFinset H'' Br) := by
          dsimp [Br]; rw [← setBallFinset_singleton, ← setBallFinset_singleton,
            card_setBallFinset_succ]
        exact_mod_cast this
      calc (1 + c) ^ (r + 1) = (1 + c) ^ r * (1 + c) := pow_succ (1 + c) r
        _ ≤ (#Br : ℝ) * (1 + c) := mul_le_mul_of_nonneg_right (ih hr_le) (by positivity)
        _ ≤ (#(H''.metricBallFinset v (r + 1)) : ℝ) := by linarith
  have hpow_R := hpow_growth R le_rfl
  have hlog1c : (1 / 2) * c ≤ Real.log (1 + c) :=
    le_trans (by rw [le_div_iff₀ (by linarith)]; nlinarith)
      (Real.le_log_one_add_of_nonneg hc_pos.le)
  have hR_gt : (19 / ε₁) * (Real.log n) ^ 3 < (R : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((20 / ε₁) * (Real.log n) ^ 3)
    have h43 := pow_lt_pow_left₀ hlogn_gt4 (by norm_num) (by decide : 3 ≠ 0)
    norm_num at h43
    have h64 : (1 : ℝ) < (1 / ε₁) * (Real.log n) ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right (one_le_one_div hε₀ hε₁)
        (show 0 ≤ (Real.log n) ^ 3 by positivity)]
    linarith [show (20 / ε₁) * (Real.log n) ^ 3 =
      (19 / ε₁) * (Real.log n) ^ 3 + (1 / ε₁) * (Real.log n) ^ 3 by ring]
  have hRlog_gt : Real.log n < (R : ℝ) * Real.log (1 + c) := by
    have h1 := mul_lt_mul_of_pos_right hR_gt (show 0 < (1 / 2) * c by positivity)
    have h2 := mul_le_mul_of_nonneg_left hlog1c (Nat.cast_nonneg R)
    linarith [show ((19 / ε₁) * (Real.log n) ^ 3) * ((1 / 2) * c) = (19 / 4) * Real.log n by
      dsimp [c]; field_simp [hε₀.ne', hlogn_pos.ne']; ring]
  have hlog_pow : (R : ℝ) * Real.log (1 + c) ≤ Real.log (#(H''.metricBallFinset v R) : ℝ) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow_R
  linarith [Real.log_lt_log (lt_of_lt_of_le (by positivity) hpow_R) (by linarith : _ < n)]

/-- Every closed ball `G.metricBallFinset v r` contains a vertex subset `T` of any prescribed
cardinality `1 ≤ m' ≤ #(G.metricBallFinset v r)` containing `v` whose induced subgraph `G.induce T`
is connected and has radius at most `r` from `v`. -/
theorem exists_connected_subset_metricBallFinset [Fintype V] (G : SimpleGraph V) (v : V)
    (r m' : ℕ) (hm₁ : 1 ≤ m') (hm₂ : m' ≤ #(G.metricBallFinset v r)) :
    ∃ (T : Finset V) (hvT : v ∈ T), T ⊆ G.metricBallFinset v r ∧ #T = m' ∧
      (G.induce (T : Set V)).Connected ∧
      ∀ u : (T : Set V), (G.induce (T : Set V)).edist ⟨v, hvT⟩ u ≤ r := by
  classical
  induction m' with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have hv0 : v ∈ ({v} : Finset V) := Finset.mem_singleton_self v
      refine ⟨{v}, hv0, Finset.singleton_subset_iff.mpr (G.self_mem_metricBallFinset v r),
        Finset.card_singleton v, @SimpleGraph.Connected.mk _ _ (fun a b ↦ ?_) ⟨⟨v, hv0⟩⟩,
        fun u ↦ ?_⟩
      · have ha : a = ⟨v, hv0⟩ := Subtype.ext (Finset.mem_singleton.mp a.2)
        have hb : b = ⟨v, hv0⟩ := Subtype.ext (Finset.mem_singleton.mp b.2)
        rw [ha, hb]
      · have hu : u = ⟨v, hv0⟩ := Subtype.ext (Finset.mem_singleton.mp u.2)
        rw [hu]; simp
    · obtain ⟨T, hvT, hTsub, hTcard, _, hTrad⟩ := ih (by omega) (by omega)
      have hnot_sub : ¬ G.metricBallFinset v r ⊆ T := fun hsub ↦ by
        have := Finset.card_le_card hsub; omega
      obtain ⟨y, hyB, hy_notT⟩ := Finset.not_subset.mp hnot_sub
      obtain ⟨p, hp_len⟩ := mem_metricBallFinset_iff_exists_walk.mp hyB
      have hexit : ∀ {u z : V} (huT : u ∈ T) (q : G.Walk u z), z ∉ T →
          ∃ (x : V) (hxT : x ∈ T) (w : V) (_ : w ∉ T)
            (qT : (G.induce (T : Set V)).Walk ⟨u, huT⟩ ⟨x, hxT⟩),
            G.Adj x w ∧ qT.length + 1 ≤ q.length := by
        intro u z huT q hz_notT; induction q with
        | nil => exact absurd huT hz_notT
        | @cons a b _ hab q' ihq =>
          by_cases hbT : b ∈ T
          · obtain ⟨x, hxT, w, hw_notT, qT, hxw, hlen⟩ := ihq hbT hz_notT
            have hab' : (G.induce (T : Set V)).Adj ⟨a, huT⟩ ⟨b, hbT⟩ := hab
            exact ⟨x, hxT, w, hw_notT, SimpleGraph.Walk.cons hab' qT, hxw,
              by simpa using Nat.succ_le_succ hlen⟩
          · exact ⟨a, huT, b, hbT, SimpleGraph.Walk.nil, hab, by simp⟩
      obtain ⟨x, hxT, w, hw_notT, qT, hxw, hqT_len⟩ := hexit hvT p hy_notT
      let T' := insert w T
      have hvT' : v ∈ T' := Finset.mem_insert_of_mem hvT
      have hlen_w : qT.length + 1 ≤ r := le_trans hqT_len hp_len
      have hwB : w ∈ G.metricBallFinset v r :=
        mem_metricBallFinset_iff_exists_walk.mpr
          ⟨(qT.map ⟨Subtype.val, fun h ↦ h⟩).concat hxw, by simp [hlen_w]⟩
      let ι : G.induce (T : Set V) →g G.induce (T' : Set V) :=
        ⟨fun a ↦ ⟨a.1, Finset.mem_insert_of_mem a.2⟩, fun h ↦ h⟩
      have hrad_T' : ∀ u : (T' : Set V), (G.induce (T' : Set V)).edist ⟨v, hvT'⟩ u ≤ r := by
        intro ⟨u_val, hu_mem⟩
        rcases Finset.mem_insert.mp hu_mem with rfl | huT
        · have hxw' : (G.induce (T' : Set V)).Adj (ι ⟨x, hxT⟩) ⟨u_val, hu_mem⟩ := hxw
          let pw' := (qT.map ι).concat hxw'
          exact le_trans (SimpleGraph.edist_le pw') (Nat.cast_le.mpr (by simp [pw', hlen_w]))
        · have h1 := hTrad ⟨u_val, huT⟩
          rw [← SimpleGraph.mem_metricBall_iff, SimpleGraph.mem_metricBall_iff_exists_walk] at h1 ⊢
          obtain ⟨pu, hpu⟩ := h1; exact ⟨pu.map ι, by simpa using hpu⟩
      have hreach_v : ∀ a : (T' : Set V), (G.induce (T' : Set V)).Reachable ⟨v, hvT'⟩ a := by
        intro a; have := hrad_T' a
        rw [← SimpleGraph.mem_metricBall_iff, SimpleGraph.mem_metricBall_iff_exists_walk] at this
        obtain ⟨pa, _⟩ := this; exact pa.reachable
      exact ⟨T', hvT', Finset.insert_subset hwB hTsub,
        by rw [Finset.card_insert_of_notMem hw_notT, hTcard],
        @SimpleGraph.Connected.mk _ _ (fun a b ↦ (hreach_v a).symm.trans (hreach_v b)) ⟨⟨v, hvT'⟩⟩,
        hrad_T'⟩

end RobustBallsAndConnectedSubsets

/-! ### 7. Depth-First Search Invariant and Linear Step Bound -/

section DFSInvariant

variable {V : Type*}

/-- State of the standard depth-first search process on a finite graph `G`:
`explored` (`S`), `stack` (`P`, top-first), and `unexplored` (`T`). -/
structure DFSState (V : Type*) where
  /-- Popped vertices whose neighborhoods in `unexplored` are exhausted. -/
  explored : Finset V
  /-- Active stack (head = most recently pushed vertex). -/
  stack : List V
  /-- Unvisited vertices. -/
  unexplored : Finset V

/-- Initial DFS state `(∅, [], Finset.univ)` before any vertex is visited. -/
def DFSState.init [Fintype V] : DFSState V := ⟨∅, [], Finset.univ⟩

/-- Structural invariant of the DFS process on `G`: partition into `explored`, `stack`, and
`unexplored` with `stack.Nodup`, `stack.IsChain G.Adj`, and no cross-edges between `explored` and
`unexplored`. -/
structure DFSValid [Fintype V] [DecidableEq V] (G : SimpleGraph V) (st : DFSState V) : Prop where
  /-- Active stack has no duplicate vertices. -/
  nodup_stack : st.stack.Nodup
  /-- `explored` and `unexplored` are disjoint. -/
  disjoint_explored_unexplored : Disjoint st.explored st.unexplored
  /-- `explored` and `stack.toFinset` are disjoint. -/
  disjoint_explored_stack : Disjoint st.explored st.stack.toFinset
  /-- `stack.toFinset` and `unexplored` are disjoint. -/
  disjoint_stack_unexplored : Disjoint st.stack.toFinset st.unexplored
  /-- Every vertex of `V` lies in `explored ∪ stack.toFinset ∪ unexplored`. -/
  partition_univ : st.explored ∪ st.stack.toFinset ∪ st.unexplored = Finset.univ
  /-- Consecutive vertices on `stack` are adjacent in `G` (`stack` is a simple path in `G`). -/
  isChain_stack : st.stack.IsChain G.Adj
  /-- Crucial DFS property: no edge in `G` joins `explored` (`S`) to `unexplored` (`T`). -/
  no_cross_edges : ∀ u ∈ st.explored, ∀ w ∈ st.unexplored, ¬ G.Adj u w

/-- One transition step of the DFS algorithm on `G` (`start`, `push`, or `pop`). -/
inductive DFSStep [DecidableEq V] (G : SimpleGraph V) : DFSState V → DFSState V → Prop
  | start {explored unexplored : Finset V} (v : V) (hv : v ∈ unexplored) :
      DFSStep G ⟨explored, [], unexplored⟩ ⟨explored, [v], unexplored.erase v⟩
  | push {explored unexplored : Finset V} {u : V} {rest : List V} (v : V)
      (hv : v ∈ unexplored) (hadj : G.Adj v u) :
      DFSStep G ⟨explored, u :: rest, unexplored⟩ ⟨explored, v :: u :: rest, unexplored.erase v⟩
  | pop {explored unexplored : Finset V} (u : V) (rest : List V)
      (hnone : ∀ w ∈ unexplored, ¬ G.Adj u w) :
      DFSStep G ⟨explored, u :: rest, unexplored⟩ ⟨insert u explored, rest, unexplored⟩

/-- The initial DFS state `(∅, [], Finset.univ)` satisfies `DFSValid`. -/
theorem dfsValid_init [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    DFSValid G DFSState.init :=
  ⟨List.nodup_nil, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
    by simp [DFSState.init], by simp [DFSState.init], List.isChain_nil, by simp [DFSState.init]⟩

/-- Every `DFSStep` preserves `DFSValid`. -/
theorem DFSStep.preserves_valid [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {s₁ s₂ : DFSState V} (hstep : DFSStep G s₁ s₂) (hval : DFSValid G s₁) :
    DFSValid G s₂ := by
  cases hstep with
  | @start explored unexplored v hv =>
    have hv_not_exp : v ∉ explored :=
      Finset.disjoint_right.mp hval.disjoint_explored_unexplored hv
    refine ⟨List.nodup_singleton v,
      hval.disjoint_explored_unexplored.mono_right (Finset.erase_subset v unexplored),
      by simp [hv_not_exp], by simp, ?_, List.isChain_singleton v,
      fun u hu w hw ↦ hval.no_cross_edges u hu w (Finset.mem_of_mem_erase hw)⟩
    have hp := hval.partition_univ; simp only [List.toFinset_nil, Finset.union_empty] at hp
    ext x; simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_erase, ← hp]
    by_cases hxv : x = v <;> simp [hxv, hv]
  | @push explored unexplored u rest v hv hadj =>
    have hv_not_exp : v ∉ explored :=
      Finset.disjoint_right.mp hval.disjoint_explored_unexplored hv
    have hv_not_stack : v ∉ (u :: rest) := fun hmem ↦
      Finset.disjoint_right.mp hval.disjoint_stack_unexplored hv (List.mem_toFinset.mpr hmem)
    refine ⟨List.nodup_cons.mpr ⟨hv_not_stack, hval.nodup_stack⟩,
      hval.disjoint_explored_unexplored.mono_right (Finset.erase_subset v unexplored),
      by rw [List.toFinset_cons, Finset.disjoint_insert_right];
         exact ⟨hv_not_exp, hval.disjoint_explored_stack⟩,
      by rw [List.toFinset_cons, Finset.disjoint_insert_left];
         exact ⟨Finset.notMem_erase v unexplored,
           hval.disjoint_stack_unexplored.mono_right (Finset.erase_subset v unexplored)⟩,
      ?_, List.isChain_cons_cons.mpr ⟨hadj, hval.isChain_stack⟩,
      fun a ha w hw ↦ hval.no_cross_edges a ha w (Finset.mem_of_mem_erase hw)⟩
    have hp := hval.partition_univ; ext x; rw [← hp]
    simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    by_cases hxv : x = v
    · subst hxv; simp [hv]
    · simp [hxv]
  | @pop explored unexplored u rest hnone =>
    have hu_not_unexp : u ∉ unexplored := fun huU ↦
      Finset.disjoint_left.mp hval.disjoint_stack_unexplored
        (List.mem_toFinset.mpr List.mem_cons_self) huU
    have hu_not_rest : u ∉ rest := (List.nodup_cons.mp hval.nodup_stack).1
    refine ⟨(List.nodup_cons.mp hval.nodup_stack).2,
      Finset.disjoint_insert_left.mpr ⟨hu_not_unexp, hval.disjoint_explored_unexplored⟩,
      Finset.disjoint_insert_left.mpr ⟨List.mem_toFinset.not.mpr hu_not_rest,
        hval.disjoint_explored_stack.mono_right (by simp)⟩,
      hval.disjoint_stack_unexplored.mono_left (by simp),
      by have hp := hval.partition_univ; ext x; rw [← hp];
         simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]; tauto,
      by cases rest with
         | nil => exact List.isChain_nil
         | cons _ _ => exact (List.isChain_cons_cons.mp hval.isChain_stack).2,
      fun a ha w hw ↦ (Finset.mem_insert.mp ha).elim (fun h ↦ h ▸ hnone w hw)
        fun haE ↦ hval.no_cross_edges a haE w hw⟩

/-- Potential function `2 * #explored + stack.length`: increases by `1` at every `DFSStep`. -/
def DFSState.potential (st : DFSState V) : ℕ := 2 * #st.explored + st.stack.length

/-- Every `DFSStep` from a valid state strictly increases `DFSState.potential` by `1`. -/
theorem DFSStep.potential_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {s₁ s₂ : DFSState V} (hstep : DFSStep G s₁ s₂) (hval : DFSValid G s₁) :
    s₂.potential = s₁.potential + 1 := by
  cases hstep with
  | start v hv => simp [DFSState.potential]
  | push v hv hadj => simp [DFSState.potential, Nat.add_assoc]
  | @pop explored unexplored u rest hnone =>
    have hu_not_exp : u ∉ explored := fun huE ↦
      Finset.disjoint_left.mp hval.disjoint_explored_stack huE
        (List.mem_toFinset.mpr List.mem_cons_self)
    simp only [DFSState.potential, Finset.card_insert_of_notMem hu_not_exp, List.length_cons]; omega

/-- On any `DFSValid` state, `DFSState.potential` is at most `2 * Fintype.card V`. -/
theorem DFSValid.potential_le_two_mul_card [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {st : DFSState V} (hval : DFSValid G st) : st.potential ≤ 2 * Fintype.card V := by
  have hsum : #st.explored + #st.stack.toFinset ≤ Fintype.card V :=
    (Finset.card_union_of_disjoint hval.disjoint_explored_stack) ▸ Finset.card_le_univ _
  rw [DFSState.potential, ← List.toFinset_card_of_nodup hval.nodup_stack]; omega

/-- From any nonterminal `DFSValid` state (`stack ≠ []` or `unexplored ≠ ∅`), a `DFSStep` exists. -/
theorem DFSValid.exists_step_of_nonterminal [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {st : DFSState V} (_ : DFSValid G st) (hne : st.stack ≠ [] ∨ st.unexplored.Nonempty) :
    ∃ st', DFSStep G st st' := by
  classical
  rcases st with ⟨explored, stack, unexplored⟩
  cases stack with
  | nil =>
    rcases hne with hnil | ⟨v, hv⟩
    · exact absurd rfl hnil
    · exact ⟨_, DFSStep.start v hv⟩
  | cons u rest =>
    by_cases hex : ∃ v ∈ unexplored, G.Adj v u
    · obtain ⟨v, hv, hadj⟩ := hex; exact ⟨_, DFSStep.push v hv hadj⟩
    · push Not at hex; exact ⟨_, DFSStep.pop u rest fun w hw hadj ↦ hex w hw hadj.symm⟩

/-- Any sequence of `t` valid DFS steps starting from `DFSState.init` satisfies `DFSValid` and has
length `t ≤ 2 * Fintype.card V`. -/
theorem dfsSteps_le_two_mul_card [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (seq : ℕ → DFSState V) (h0 : seq 0 = DFSState.init)
    {t : ℕ} (hsteps : ∀ i < t, DFSStep G (seq i) (seq (i + 1))) :
    DFSValid G (seq t) ∧ (seq t).potential = t ∧ t ≤ 2 * Fintype.card V := by
  have hind : ∀ k ≤ t, DFSValid G (seq k) ∧ (seq k).potential = k := by
    intro k hk; induction k with
    | zero => rw [h0]; exact ⟨dfsValid_init G, by simp [DFSState.init, DFSState.potential]⟩
    | succ k ih =>
      obtain ⟨hvk, hpk⟩ := ih (Nat.le_of_succ_le hk)
      exact ⟨(hsteps k (Nat.lt_of_succ_le hk)).preserves_valid hvk,
        ((hsteps k (Nat.lt_of_succ_le hk)).potential_eq hvk).trans (congrArg (· + 1) hpk)⟩
  obtain ⟨hvt, hpt⟩ := hind t le_rfl
  exact ⟨hvt, hpt, hpt ▸ hvt.potential_le_two_mul_card⟩

/-- When `stack` is non-empty on a `DFSValid` state, `st.stack` is the vertex support of a simple
path in `G`. -/
theorem DFSValid.exists_isPath_support_eq_stack [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {st : DFSState V} (hval : DFSValid G st) (hne : st.stack ≠ []) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.support = st.stack := by
  have haux : ∀ (a : V) (rest : List V), (a :: rest).Nodup → (a :: rest).IsChain G.Adj →
      ∃ (v : V) (p : G.Walk a v), p.IsPath ∧ p.support = a :: rest := by
    intro a rest; induction rest generalizing a with
    | nil => exact fun _ _ ↦ ⟨a, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
    | cons b rest' ih =>
      intro hnodup hchain; obtain ⟨hadj, hchain'⟩ := List.isChain_cons_cons.mp hchain
      obtain ⟨v, p', _, hp'_sup⟩ := ih b (List.nodup_cons.mp hnodup).2 hchain'
      have hp_sup : (SimpleGraph.Walk.cons hadj p').support = a :: b :: rest' := by simp [hp'_sup]
      exact ⟨v, SimpleGraph.Walk.cons hadj p',
        SimpleGraph.Walk.IsPath.mk' (hp_sup ▸ hnodup), hp_sup⟩
  cases hs : st.stack with
  | nil => exact absurd hs hne
  | cons a rest =>
    obtain ⟨v, p, hp, hsup⟩ := haux a rest (hs ▸ hval.nodup_stack) (hs ▸ hval.isChain_stack)
    exact ⟨a, v, p, hp, hsup⟩

end DFSInvariant

end Papers.arxiv_2301_07467
