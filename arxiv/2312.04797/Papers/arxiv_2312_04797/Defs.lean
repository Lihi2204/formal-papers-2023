module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Distribution of
   signless Laplacian eigenvalues and graph invariants", arXiv:2312.04797,
   https://arxiv.org/abs/2312.04797, DOI: https://doi.org/10.1016/j.laa.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Fintype.EquivFin

/-!
# Extremal Diameter Graphs, Longest Paths, and Diametral Paths

This module formalizes the extremal graph families, path invariants, and edge-deletion
decompositions underlying `arXiv:2312.04797` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_04797.completeGraphMinusEdge`: complete graph on `Fin m` minus `{0, 1}`,
  with isomorphisms from arbitrary single-edge deletions of complete graphs.
* `Papers.arxiv_2312_04797.graphGndra`: extremal graph family $G_{n, d, r, a}$ on `Fin n`, with
  reversal symmetry, connectedness, diameter, and edge-deletion decompositions.
* `Papers.arxiv_2312_04797.graphGndt`: extremal graph family $G_{n, d, t}$ on `Fin n`, with
  reversal symmetry, connectedness, diameter, edge-deletion decompositions, and spanning bounds.
* `Papers.arxiv_2312_04797.longestPathLength`: maximum simple-path length, attainment,
  comparison with `G.diam`, and spanning path-forest subgraph realization.
* `Papers.arxiv_2312_04797.IsDiametralPath`,
  `Papers.arxiv_2312_04797.exists_diametral_path`: geodesic paths of length `G.diam`, induced
  path-graph isomorphism, endpoint degree bounds, and external neighbor window bounds.

## Source correspondence

* Extremal graph $G_{n, d, r, a}$: `main.tex` line 148, `\label{dia3}`.
* Extremal graph $G_{n, d, t}$: `main.tex` line 264, `\label{dia3}`.
* Longest path length: `main.tex` lines 493–507.
* Diametral paths and neighbor windows: `main.tex` lines 82–85,
  261–263, 527–601.

## Formalization Notes

None for the definitions and combinatorial decompositions in this module.
-/

public section

namespace Papers.arxiv_2312_04797

open SimpleGraph

/-! ### Complete graph minus one edge -/

/-- The complete graph on `Fin m` with the single edge between `0` and `1` removed (when `2 ≤ m`).
On `m < 2` vertices it coincides with `⊤`. -/
def completeGraphMinusEdge (m : ℕ) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ ¬((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0))
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem completeGraphMinusEdge_def (m : ℕ) :
    (completeGraphMinusEdge m).Adj =
      fun u v ↦ u ≠ v ∧ ¬((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)) := by rfl

@[simp]
theorem completeGraphMinusEdge_adj (m : ℕ) (u v : Fin m) :
    (completeGraphMinusEdge m).Adj u v ↔
      u ≠ v ∧ ¬((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)) := by rfl

instance instDecidableRelCompleteGraphMinusEdgeAdj (m : ℕ) :
    DecidableRel (completeGraphMinusEdge m).Adj :=
  fun u v ↦ decidable_of_iff _ (completeGraphMinusEdge_adj m u v).symm

/-- When `2 ≤ m`, `completeGraphMinusEdge m` is `⊤` minus the edge `{0, 1}`. -/
theorem completeGraphMinusEdge_eq_deleteEdges {m : ℕ} (hm : 2 ≤ m) :
    completeGraphMinusEdge m =
      (⊤ : SimpleGraph (Fin m)).deleteEdges {s(⟨0, by omega⟩, ⟨1, by omega⟩)} := by
  ext u v
  simp only [completeGraphMinusEdge_adj, deleteEdges_adj, top_adj, Set.mem_singleton_iff,
    Sym2.eq_iff, Fin.ext_iff]

/-- Deleting any single edge `{u, v}` (`u ≠ v`) from `⊤ : SimpleGraph (Fin m)` yields a graph
isomorphic to `completeGraphMinusEdge m`. -/
def deleteOneEdgeTopIso {m : ℕ} {u v : Fin m} (huv : u ≠ v) :
    (⊤ : SimpleGraph (Fin m)).deleteEdges {s(u, v)} ≃g completeGraphMinusEdge m := by
  have hm : 2 ≤ m := by omega
  let u₀ : Fin m := ⟨0, by omega⟩
  let v₀ : Fin m := ⟨1, by omega⟩
  let σ₁ : Equiv.Perm (Fin m) := Equiv.swap u u₀
  let σ₂ : Equiv.Perm (Fin m) := Equiv.swap (σ₁ v) v₀
  have hvu₀ : σ₁ v ≠ u₀ := fun h ↦ huv (σ₁.injective (by simpa [σ₁] using h.symm))
  have hσu : σ₂ (σ₁ u) = u₀ := by
    rw [show σ₁ u = u₀ from Equiv.swap_apply_left u u₀]
    exact Equiv.swap_apply_of_ne_of_ne hvu₀.symm (by simp [u₀, v₀])
  have hσv : σ₂ (σ₁ v) = v₀ := Equiv.swap_apply_left (σ₁ v) v₀
  refine { toEquiv := σ₁.trans σ₂, map_rel_iff' := fun {x y} ↦ ?_ }
  simp only [completeGraphMinusEdge_adj, deleteEdges_adj, top_adj, Set.mem_singleton_iff,
    Sym2.eq_iff, Equiv.trans_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  have h0 (z : Fin m) : (σ₂ (σ₁ z)).val = 0 ↔ z = u := by
    rw [← Fin.ext_iff (a := σ₂ (σ₁ z)) (b := u₀), ← hσu, σ₂.injective.eq_iff, σ₁.injective.eq_iff]
  have h1 (z : Fin m) : (σ₂ (σ₁ z)).val = 1 ↔ z = v := by
    rw [← Fin.ext_iff (a := σ₂ (σ₁ z)) (b := v₀), ← hσv, σ₂.injective.eq_iff, σ₁.injective.eq_iff]
  rw [h0 x, h1 y, h1 x, h0 y]

/-! ### Private combinatorial helpers -/

private lemma walk_lipschitz_le {V : Type*} {G : SimpleGraph V} (φ : V → ℕ)
    (hφ : ∀ x y, G.Adj x y → φ y ≤ φ x + 1) :
    ∀ {u v : V} (w : G.Walk u v), φ v ≤ φ u + w.length
  | _, _, .nil => by simp
  | _, _, .cons hadj w => by
    have ih := walk_lipschitz_le φ hφ w; have hstep := hφ _ _ hadj
    simp only [Walk.length_cons]; omega

private lemma dist_ge_of_lipschitz {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (φ : V → ℕ) (hφ : ∀ x y, G.Adj x y → φ y ≤ φ x + 1) (u v : V) :
    φ v - φ u ≤ G.dist u v := by
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist u v
  have hle := walk_lipschitz_le φ hφ w; omega

private lemma fin_path_walk {n d : ℕ} {G : SimpleGraph (Fin n)} (hdn : d < n)
    (hstep : ∀ i : ℕ, (hi : i < d) → G.Adj ⟨i, by omega⟩ ⟨i + 1, by omega⟩) :
    ∀ {a k : ℕ} (_ : a + k ≤ d), ∃ w : G.Walk ⟨a, by omega⟩ ⟨a + k, by omega⟩, w.length = k
  | _, 0, _ => ⟨.nil, rfl⟩
  | a, k + 1, _ => by
    obtain ⟨w, hw⟩ := fin_path_walk hdn hstep (a := a) (k := k) (by omega)
    exact ⟨w.concat (hstep (a + k) (by omega)), by simp [hw]⟩

private lemma fin_path_dist_le {n d : ℕ} {G : SimpleGraph (Fin n)} (hdn : d < n)
    (hstep : ∀ i : ℕ, (hi : i < d) → G.Adj ⟨i, by omega⟩ ⟨i + 1, by omega⟩)
    {i j : Fin n} (hi : i.val ≤ d) (hj : j.val ≤ d) :
    G.dist i j ≤ Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by
  by_cases hij : i.val ≤ j.val
  · obtain ⟨w, hw⟩ := fin_path_walk hdn hstep (a := i.val) (k := j.val - i.val) (by omega)
    have hle := SimpleGraph.dist_le
      (w.copy (show _ = i from Fin.ext rfl) (show _ = j from Fin.ext (by dsimp; omega)))
    rw [Walk.length_copy, hw] at hle; omega
  · obtain ⟨w, hw⟩ := fin_path_walk hdn hstep (a := j.val) (k := i.val - j.val) (by omega)
    have hle := SimpleGraph.dist_le
      (w.copy (show _ = j from Fin.ext rfl) (show _ = i from Fin.ext (by dsimp; omega))).reverse
    rw [Walk.length_reverse, Walk.length_copy, hw] at hle; omega

private def deleteEdgesSumTwoIso {A B V : Type*} {G : SimpleGraph V} {S : Set (Sym2 V)}
    {G₁ : SimpleGraph A} {G₂ : SimpleGraph B} (e : A ⊕ B ≃ V)
    (hll : ∀ x y : A, G₁.Adj x y ↔ G.Adj (e (.inl x)) (e (.inl y)) ∧
      s(e (.inl x), e (.inl y)) ∉ S)
    (hlr : ∀ (x : A) (y : B), G.Adj (e (.inl x)) (e (.inr y)) → s(e (.inl x), e (.inr y)) ∈ S)
    (hrr : ∀ x y : B, G₂.Adj x y ↔ G.Adj (e (.inr x)) (e (.inr y)) ∧
      s(e (.inr x), e (.inr y)) ∉ S) :
    G.deleteEdges S ≃g G₁ ⊕g G₂ where
  toEquiv := e.symm
  map_rel_iff' {u v} := by
    obtain ⟨p, rfl⟩ := e.surjective u; obtain ⟨q, rfl⟩ := e.surjective v
    simp only [Equiv.symm_apply_apply]
    rcases p with x | x <;> rcases q with y | y
    · rw [sum_adj_inl, deleteEdges_adj]; exact hll x y
    · simp only [not_adj_sum_inl_inr, deleteEdges_adj, false_iff, not_and, not_not]; exact hlr x y
    · rw [SimpleGraph.adj_comm (G₁ ⊕g G₂), SimpleGraph.adj_comm (G.deleteEdges S)]
      simp only [not_adj_sum_inl_inr, deleteEdges_adj, false_iff, not_and, not_not]; exact hlr y x
    · rw [sum_adj_inr, deleteEdges_adj]; exact hrr x y

private def deleteEdgesSumThreeIso {A B C V : Type*} {G : SimpleGraph V} {S : Set (Sym2 V)}
    {G₁ : SimpleGraph A} {G₂ : SimpleGraph B} {G₃ : SimpleGraph C} (e : (A ⊕ B) ⊕ C ≃ V)
    (h11 : ∀ x y : A, G₁.Adj x y ↔ G.Adj (e (.inl (.inl x))) (e (.inl (.inl y))) ∧
      s(e (.inl (.inl x)), e (.inl (.inl y))) ∉ S)
    (h22 : ∀ x y : B, G₂.Adj x y ↔ G.Adj (e (.inl (.inr x))) (e (.inl (.inr y))) ∧
      s(e (.inl (.inr x)), e (.inl (.inr y))) ∉ S)
    (h33 : ∀ x y : C, G₃.Adj x y ↔ G.Adj (e (.inr x)) (e (.inr y)) ∧
      s(e (.inr x), e (.inr y)) ∉ S)
    (h12 : ∀ (x : A) (y : B), G.Adj (e (.inl (.inl x))) (e (.inl (.inr y))) →
      s(e (.inl (.inl x)), e (.inl (.inr y))) ∈ S)
    (h13 : ∀ (x : A) (y : C), ¬G.Adj (e (.inl (.inl x))) (e (.inr y)))
    (h23 : ∀ (x : B) (y : C), G.Adj (e (.inl (.inr x))) (e (.inr y)) →
      s(e (.inl (.inr x)), e (.inr y)) ∈ S) :
    G.deleteEdges S ≃g (G₁ ⊕g G₂) ⊕g G₃ :=
  deleteEdgesSumTwoIso e
    (fun p q ↦ by
      rcases p with x | x <;> rcases q with y | y
      · rw [sum_adj_inl]; exact h11 x y
      · simp only [not_adj_sum_inl_inr, false_iff, not_and, not_not]; exact h12 x y
      · rw [SimpleGraph.adj_comm (G₁ ⊕g G₂), SimpleGraph.adj_comm G, Sym2.eq_swap]
        simp only [not_adj_sum_inl_inr, false_iff, not_and, not_not]; exact h12 y x
      · rw [sum_adj_inr]; exact h22 x y)
    (fun p y ↦ by rcases p with x | x; exacts [fun h ↦ (h13 x y h).elim, h23 x y])
    h33

private noncomputable def splitTwoEquiv (n d k m r : ℕ) (hk : k ≤ d + 1) (hdn : d < n)
    (hm : m = n - d + k - 1) (hr : r = d + 1 - k) : Fin m ⊕ Fin r ≃ Fin n :=
  let f : Fin m ⊕ Fin r → Fin n
    | .inl x => if hx : x.val < k then ⟨x.val, by omega⟩ else ⟨x.val + (d + 1 - k), by omega⟩
    | .inr y => ⟨k + y.val, by omega⟩
  Equiv.ofBijective f <| (Fintype.bijective_iff_injective_and_card f).mpr ⟨fun p q hpq ↦ by
    rcases p with x | x <;> rcases q with y | y <;> dsimp only [f] at hpq
    · split_ifs at hpq <;> simp only [Fin.ext_iff] at hpq <;>
        exact congrArg Sum.inl (Fin.ext (by omega))
    · split_ifs at hpq <;> simp only [Fin.ext_iff] at hpq <;> omega
    · split_ifs at hpq <;> simp only [Fin.ext_iff] at hpq <;> omega
    · simp only [Fin.ext_iff] at hpq; exact congrArg Sum.inr (Fin.ext (by omega)), by simp; omega⟩

private lemma val_splitTwoEquiv_inl {n d k m r : ℕ} (hk : k ≤ d + 1) (hdn : d < n)
    (hm : m = n - d + k - 1) (hr : r = d + 1 - k) (x : Fin m) :
    (splitTwoEquiv n d k m r hk hdn hm hr (.inl x)).val =
      if x.val < k then x.val else d + 1 + (x.val - k) := by
  simp only [splitTwoEquiv, Equiv.ofBijective_apply]; split_ifs <;> dsimp; omega

private lemma val_splitTwoEquiv_inr {n d k m r : ℕ} (hk : k ≤ d + 1) (hdn : d < n)
    (hm : m = n - d + k - 1) (hr : r = d + 1 - k) (y : Fin r) :
    (splitTwoEquiv n d k m r hk hdn hm hr (.inr y)).val = k + y.val := by simp [splitTwoEquiv]

private noncomputable def splitThreeEquiv (n d s w m r : ℕ) (hsw : s + w ≤ d + 1) (hdn : d < n)
    (hm : m = n - d + w - 1) (hr : r = d + 1 - (s + w)) : (Fin s ⊕ Fin m) ⊕ Fin r ≃ Fin n :=
  let f : (Fin s ⊕ Fin m) ⊕ Fin r → Fin n
    | .inl (.inl i) => ⟨i.val, by omega⟩
    | .inl (.inr x) => if hx : x.val < w then ⟨s + x.val, by omega⟩
        else ⟨d + 1 + (x.val - w), by omega⟩
    | .inr j => ⟨s + w + j.val, by omega⟩
  Equiv.ofBijective f <| (Fintype.bijective_iff_injective_and_card f).mpr ⟨fun p q hpq ↦ by
    rcases p with (x | x) | x <;> rcases q with (y | y) | y <;> dsimp only [f] at hpq
    · simp only [Fin.ext_iff] at hpq; exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext hpq)
    · split_ifs at hpq <;> simp only [Fin.ext_iff] at hpq <;> omega
    · simp only [Fin.ext_iff] at hpq; omega
    · split_ifs at hpq <;> simp only [Fin.ext_iff] at hpq <;> omega
    · split_ifs at hpq <;> simp only [Fin.ext_iff] at hpq <;>
        exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by omega))
    · split_ifs at hpq <;> simp only [Fin.ext_iff] at hpq <;> omega
    · simp only [Fin.ext_iff] at hpq; omega
    · split_ifs at hpq <;> simp only [Fin.ext_iff] at hpq <;> omega
    · simp only [Fin.ext_iff] at hpq; exact congrArg Sum.inr (Fin.ext (by omega)), by simp; omega⟩

private lemma val_splitThreeEquiv_ll {n d s w m r : ℕ} (hsw : s + w ≤ d + 1) (hdn : d < n)
    (hm : m = n - d + w - 1) (hr : r = d + 1 - (s + w)) (i : Fin s) :
    (splitThreeEquiv n d s w m r hsw hdn hm hr (.inl (.inl i))).val = i.val := by
  simp [splitThreeEquiv]

private lemma val_splitThreeEquiv_lr {n d s w m r : ℕ} (hsw : s + w ≤ d + 1) (hdn : d < n)
    (hm : m = n - d + w - 1) (hr : r = d + 1 - (s + w)) (x : Fin m) :
    (splitThreeEquiv n d s w m r hsw hdn hm hr (.inl (.inr x))).val =
      if x.val < w then s + x.val else d + 1 + (x.val - w) := by
  simp only [splitThreeEquiv, Equiv.ofBijective_apply]; split_ifs <;> rfl

private lemma val_splitThreeEquiv_r {n d s w m r : ℕ} (hsw : s + w ≤ d + 1) (hdn : d < n)
    (hm : m = n - d + w - 1) (hr : r = d + 1 - (s + w)) (j : Fin r) :
    (splitThreeEquiv n d s w m r hsw hdn hm hr (.inr j)).val = s + w + j.val := by
  simp [splitThreeEquiv]

private lemma not_mem_pair_of_ne {n : ℕ} {u v a₁ b₁ a₂ b₂ : Fin n}
    (h1 : ¬((u.val = a₁.val ∧ v.val = b₁.val) ∨ (u.val = b₁.val ∧ v.val = a₁.val)))
    (h2 : ¬((u.val = a₂.val ∧ v.val = b₂.val) ∨ (u.val = b₂.val ∧ v.val = a₂.val))) :
    s(u, v) ∉ ({s(a₁, b₁), s(a₂, b₂)} : Set (Sym2 (Fin n))) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff]; tauto

/-! ### Extremal graph family $G_{n, d, r, a}$ (`graphGndra`) -/

/-- The extremal graph $G_{n, d, r, a}$ on `Fin n`: vertices `0..d` form $P_{d+1}$, vertices
`d + 1..n - 1` form $K_{n-d-1}$, the first `a` clique vertices (`d + 1 ≤ q < d + 1 + a`) connect
to path vertices `p ≤ d` with `r ≤ p + 2 ∧ p ≤ r` ($v_{r-1}, v_r, v_{r+1}$), and the remaining
clique vertices (`d + 1 + a ≤ q`) connect to `p ≤ d` with `r ≤ p + 1 ∧ p ≤ r + 1`
($v_r, v_{r+1}, v_{r+2}$). -/
def graphGndra (n d r a : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    (u.val ≤ d ∧ v.val ≤ d ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
    (u ≠ v ∧ d + 1 ≤ u.val ∧ d + 1 ≤ v.val) ∨
    (u.val ≤ d ∧ d + 1 ≤ v.val ∧ v.val < d + 1 + a ∧ r ≤ u.val + 2 ∧ u.val ≤ r) ∨
    (v.val ≤ d ∧ d + 1 ≤ u.val ∧ u.val < d + 1 + a ∧ r ≤ v.val + 2 ∧ v.val ≤ r) ∨
    (u.val ≤ d ∧ d + 1 + a ≤ v.val ∧ r ≤ u.val + 1 ∧ u.val ≤ r + 1) ∨
    (v.val ≤ d ∧ d + 1 + a ≤ u.val ∧ r ≤ v.val + 1 ∧ v.val ≤ r + 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hu, hv, hp⟩ | ⟨hne, hu, hv⟩ | h1 | h2 | h3 | h4
    exacts [.inl ⟨hv, hu, hp.symm⟩, .inr (.inl ⟨hne.symm, hv, hu⟩),
      .inr (.inr (.inr (.inl h1))), .inr (.inr (.inl h2)),
      .inr (.inr (.inr (.inr (.inr h3)))), .inr (.inr (.inr (.inr (.inl h4))))]⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, _⟩ | ⟨hne, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
      ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> first | exact hne rfl | omega⟩

theorem graphGndra_def (n d r a : ℕ) :
    (graphGndra n d r a).Adj = fun u v ↦
      (u.val ≤ d ∧ v.val ≤ d ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
      (u ≠ v ∧ d + 1 ≤ u.val ∧ d + 1 ≤ v.val) ∨
      (u.val ≤ d ∧ d + 1 ≤ v.val ∧ v.val < d + 1 + a ∧ r ≤ u.val + 2 ∧ u.val ≤ r) ∨
      (v.val ≤ d ∧ d + 1 ≤ u.val ∧ u.val < d + 1 + a ∧ r ≤ v.val + 2 ∧ v.val ≤ r) ∨
      (u.val ≤ d ∧ d + 1 + a ≤ v.val ∧ r ≤ u.val + 1 ∧ u.val ≤ r + 1) ∨
      (v.val ≤ d ∧ d + 1 + a ≤ u.val ∧ r ≤ v.val + 1 ∧ v.val ≤ r + 1) := by rfl

@[simp]
theorem graphGndra_adj (n d r a : ℕ) (u v : Fin n) :
    (graphGndra n d r a).Adj u v ↔
      (u.val ≤ d ∧ v.val ≤ d ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
      (u ≠ v ∧ d + 1 ≤ u.val ∧ d + 1 ≤ v.val) ∨
      (u.val ≤ d ∧ d + 1 ≤ v.val ∧ v.val < d + 1 + a ∧ r ≤ u.val + 2 ∧ u.val ≤ r) ∨
      (v.val ≤ d ∧ d + 1 ≤ u.val ∧ u.val < d + 1 + a ∧ r ≤ v.val + 2 ∧ v.val ≤ r) ∨
      (u.val ≤ d ∧ d + 1 + a ≤ v.val ∧ r ≤ u.val + 1 ∧ u.val ≤ r + 1) ∨
      (v.val ≤ d ∧ d + 1 + a ≤ u.val ∧ r ≤ v.val + 1 ∧ v.val ≤ r + 1) := by rfl

instance instDecidableRelGraphGndraAdj (n d r a : ℕ) :
    DecidableRel (graphGndra n d r a).Adj :=
  fun u v ↦ decidable_of_iff _ (graphGndra_adj n d r a u v).symm

/-- Adjacency between two path vertices (`≤ d`) in $G_{n, d, r, a}$. -/
theorem graphGndra_adj_of_le_le {n d r a : ℕ} {u v : Fin n} (hu : u.val ≤ d) (hv : v.val ≤ d) :
    (graphGndra n d r a).Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val := by
  refine ⟨fun h ↦ ?_, fun h ↦ .inl ⟨hu, hv, h⟩⟩
  rcases h with ⟨_, _, hp⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
    ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> first | exact hp | omega

/-- Adjacency between two clique vertices (`≥ d + 1`) in $G_{n, d, r, a}$. -/
theorem graphGndra_adj_of_gt_gt {n d r a : ℕ} {u v : Fin n}
    (hu : d + 1 ≤ u.val) (hv : d + 1 ≤ v.val) :
    (graphGndra n d r a).Adj u v ↔ u ≠ v :=
  ⟨fun h ↦ h.ne, fun hne ↦ .inr (.inl ⟨hne, hu, hv⟩)⟩

/-- Adjacency between a path vertex (`≤ d`) and a clique vertex (`≥ d + 1`) in
$G_{n, d, r, a}$. -/
theorem graphGndra_adj_of_le_gt {n d r a : ℕ} {u v : Fin n}
    (hu : u.val ≤ d) (hv : d + 1 ≤ v.val) :
    (graphGndra n d r a).Adj u v ↔
      (v.val < d + 1 + a ∧ r ≤ u.val + 2 ∧ u.val ≤ r) ∨
      (d + 1 + a ≤ v.val ∧ r ≤ u.val + 1 ∧ u.val ≤ r + 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, h1, h2, h3⟩ | ⟨_, _, _, _, _⟩ |
      ⟨_, h1, h2, h3⟩ | ⟨_, _, _, _⟩ <;>
      first | exact .inl ⟨h1, h2, h3⟩ | exact .inr ⟨h1, h2, h3⟩ | omega
  · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    exacts [.inr (.inr (.inl ⟨hu, hv, h1, h2, h3⟩)),
      .inr (.inr (.inr (.inr (.inl ⟨hu, h1, h2, h3⟩))))]

/-- Equivalence of path-to-clique adjacency in $G_{n, d, r, a}$ with 1-indexed integer
membership in $\{r - 1, r, r + 1\}$ and $\{r, r + 1, r + 2\}$. -/
theorem graphGndra_adj_path_clique_int_iff {n d r a : ℕ} {u v : Fin n}
    (hu : u.val ≤ d) (hv : d + 1 ≤ v.val) :
    (graphGndra n d r a).Adj u v ↔
      (v.val < d + 1 + a ∧
        (u.val : ℤ) + 1 ∈ ({(r : ℤ) - 1, (r : ℤ), (r : ℤ) + 1} : Set ℤ)) ∨
      (d + 1 + a ≤ v.val ∧
        (u.val : ℤ) + 1 ∈ ({(r : ℤ), (r : ℤ) + 1, (r : ℤ) + 2} : Set ℤ)) := by
  rw [graphGndra_adj_of_le_gt hu hv]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hva : v.val < d + 1 + a <;>
    simp [hva, show d + 1 + a ≤ v.val ↔ ¬v.val < d + 1 + a by omega] <;> omega

/-- Path- and clique-reversal isomorphism between $G_{n, d, d + 1 - r, n - d - 1 - a}$ and
$G_{n, d, r, a}$, reversing `0..d` via `i ↦ d - i` and `d + 1..n - 1` via `q ↦ n + d - q`. -/
def graphGndraRevIso {n d r a : ℕ} (hdn : d < n) (hr1 : 1 ≤ r) (hr2 : r ≤ d) :
    graphGndra n d (d + 1 - r) (n - d - 1 - a) ≃g graphGndra n d r a :=
  let rev : Fin n → Fin n := fun i ↦
    if hi : i.val ≤ d then ⟨d - i.val, by omega⟩ else ⟨n + d - i.val, by omega⟩
  have hval (i : Fin n) : (rev i).val = if i.val ≤ d then d - i.val else n + d - i.val := by
    dsimp only [rev]; split_ifs <;> rfl
  have hinv : Function.Involutive rev := fun i ↦ Fin.ext <| by
    have h1 := hval i; have h2 := hval (rev i); split_ifs at h1 h2 <;> omega
  { toEquiv := ⟨rev, rev, hinv, hinv⟩
    map_rel_iff' := fun {u v} ↦ by
      change (graphGndra n d r a).Adj (rev u) (rev v) ↔ _
      have hcross : ∀ {p q : Fin n} (hp : p.val ≤ d) (hq : ¬q.val ≤ d),
          (graphGndra n d r a).Adj (rev p) (rev q) ↔
            (graphGndra n d (d + 1 - r) (n - d - 1 - a)).Adj p q := by
        intro p q hp hq
        have hp0 := hval p; have hq0 := hval q; simp only [hp, hq, ↓reduceIte] at hp0 hq0
        rw [graphGndra_adj_of_le_gt (by omega) (by omega), graphGndra_adj_of_le_gt hp (by omega)]
        constructor <;> rintro (⟨_, _, _⟩ | ⟨_, _, _⟩)
        exacts [.inr ⟨by omega, by omega, by omega⟩, .inl ⟨by omega, by omega, by omega⟩,
          .inr ⟨by omega, by omega, by omega⟩, .inl ⟨by omega, by omega, by omega⟩]
      have hu0 := hval u; have hv0 := hval v
      by_cases hu : u.val ≤ d <;> by_cases hv : v.val ≤ d
      · simp only [hu, hv, ↓reduceIte] at hu0 hv0
        rw [graphGndra_adj_of_le_le (by omega) (by omega), graphGndra_adj_of_le_le hu hv]; omega
      · exact hcross hu hv
      · rw [SimpleGraph.adj_comm (graphGndra n d r a),
          SimpleGraph.adj_comm (graphGndra n d (d + 1 - r) (n - d - 1 - a))]
        exact hcross hv hu
      · simp only [hu, hv, ↓reduceIte] at hu0 hv0
        rw [graphGndra_adj_of_gt_gt (by omega) (by omega),
          graphGndra_adj_of_gt_gt (by omega) (by omega), ne_eq, Fin.ext_iff, ne_eq, Fin.ext_iff]
        omega }

@[simp]
theorem graphGndraRevIso_apply {n d r a : ℕ} (hdn : d < n) (hr1 : 1 ≤ r) (hr2 : r ≤ d)
    (i : Fin n) :
    graphGndraRevIso (a := a) hdn hr1 hr2 i =
      if hi : i.val ≤ d then ⟨d - i.val, by omega⟩ else ⟨n + d - i.val, by omega⟩ := by rfl

@[simp]
theorem graphGndraRevIso_symm_apply {n d r a : ℕ} (hdn : d < n) (hr1 : 1 ≤ r) (hr2 : r ≤ d)
    (i : Fin n) :
    (graphGndraRevIso (a := a) hdn hr1 hr2).symm i =
      if hi : i.val ≤ d then ⟨d - i.val, by omega⟩ else ⟨n + d - i.val, by omega⟩ := by rfl

private lemma graphGndra_step {n d r a : ℕ} (hdn : d < n) (i : ℕ) (hi : i < d) :
    (graphGndra n d r a).Adj ⟨i, by omega⟩ ⟨i + 1, by omega⟩ :=
  (graphGndra_adj_of_le_le (by dsimp; omega) (by dsimp; omega)).mpr (.inl rfl)

private lemma graphGndra_adj_clique_both {n d r a : ℕ} (hr1 : 2 ≤ r) (hr2 : r ≤ d)
    {p : Fin n} (hp : p.val = r - 1 ∨ p.val = r) {v : Fin n} (hv : ¬v.val ≤ d) :
    (graphGndra n d r a).Adj p v := by
  rw [graphGndra_adj_of_le_gt (by omega) (by omega)]
  by_cases hva : v.val < d + 1 + a
  · exact .inl ⟨hva, by omega, by omega⟩
  · exact .inr ⟨by omega, by omega, by omega⟩

/-- The extremal graph $G_{n, d, r, a}$ is connected whenever `d < n` and `2 ≤ r ≤ d`. -/
theorem graphGndra_connected {n d r a : ℕ} (hdn : d < n) (hr1 : 2 ≤ r) (hr2 : r ≤ d) :
    (graphGndra n d r a).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hr : ∀ u : Fin n, (graphGndra n d r a).Reachable ⟨0, by omega⟩ u := fun u ↦ by
    by_cases hu : u.val ≤ d
    · obtain ⟨w, _⟩ := fin_path_walk hdn (graphGndra_step (r := r) (a := a) hdn)
        (a := 0) (k := u.val) (by omega)
      exact (w.copy rfl (by ext; simp)).reachable
    · obtain ⟨w, _⟩ := fin_path_walk hdn (graphGndra_step (r := r) (a := a) hdn)
        (a := 0) (k := r - 1) (by omega)
      exact w.reachable.trans (graphGndra_adj_clique_both hr1 hr2 (.inl (by simp)) hu).reachable
  exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩

/-- The diameter of $G_{n, d, r, a}$ equals `d` whenever `d < n` and `2 ≤ r ≤ d`. -/
theorem graphGndra_diam {n d r a : ℕ} (hdn : d < n) (hr1 : 2 ≤ r) (hr2 : r ≤ d) :
    (graphGndra n d r a).diam = d := by
  have hconn : (graphGndra n d r a).Connected := graphGndra_connected hdn hr1 hr2
  have : Nonempty (Fin n) := hconn.nonempty
  have hediam : (graphGndra n d r a).ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  let φ : Fin n → ℕ := fun x ↦
    if x.val ≤ d then x.val else if x.val < d + 1 + a then r - 1 else r
  have hφ : ∀ x y, (graphGndra n d r a).Adj x y → φ y ≤ φ x + 1 := by
    intro x y hadj
    rcases hadj with ⟨hx, hy, _⟩ | ⟨_, hx, hy⟩ | ⟨hx, hy, hya, _, _⟩ |
      ⟨hy, hx, hxa, _, _⟩ | ⟨hx, hya, _, _⟩ | ⟨hy, hxa, _, _⟩ <;>
      simp only [φ] <;> split_ifs <;> omega
  have h0d : d ≤ (graphGndra n d r a).dist ⟨0, by omega⟩ ⟨d, by omega⟩ := by
    simpa [φ] using dist_ge_of_lipschitz hconn φ hφ ⟨0, by omega⟩ ⟨d, by omega⟩
  have hlow : d ≤ (graphGndra n d r a).diam := h0d.trans (SimpleGraph.dist_le_diam hediam)
  have hpc : ∀ {u v : Fin n}, u.val ≤ d → ¬v.val ≤ d → (graphGndra n d r a).dist u v ≤ d := by
    intro u v hu hv
    let p₀ : Fin n := if u.val < r then ⟨r - 1, by omega⟩ else ⟨r, by omega⟩
    have hp₀ : p₀.val = if u.val < r then r - 1 else r := by dsimp [p₀]; split_ifs <;> rfl
    have hadj := graphGndra_adj_clique_both (a := a) hr1 hr2
      (p := p₀) (by split_ifs at hp₀ <;> omega) hv
    have h1 := fin_path_dist_le hdn (graphGndra_step (r := r) (a := a) hdn) hu
      (j := p₀) (by split_ifs at hp₀ <;> omega)
    have htri := hconn.dist_triangle (u := u) (v := p₀) (w := v)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at htri; split_ifs at hp₀ <;> omega
  have hupp : ∀ u v : Fin n, (graphGndra n d r a).dist u v ≤ d := fun u v ↦ by
    by_cases hu : u.val ≤ d <;> by_cases hv : v.val ≤ d
    · have h := fin_path_dist_le hdn (graphGndra_step (r := r) (a := a) hdn) hu hv; omega
    · exact hpc hu hv
    · exact SimpleGraph.dist_comm.trans_le (hpc hv hu)
    · by_cases huv : u = v
      · simp [huv]
      · rw [SimpleGraph.dist_eq_one_iff_adj.mpr
          ((graphGndra_adj_of_gt_gt (by omega) (by omega)).mpr huv)]; omega
  obtain ⟨u, v, huv⟩ := SimpleGraph.exists_dist_eq_diam (G := graphGndra n d r a)
  exact le_antisymm (huv ▸ hupp u v) hlow

private lemma gndra_core_adj_iff {n d r a : ℕ} (hr1 : 2 ≤ r) (hr2 : r + 1 ≤ d)
    {f : Fin (n - d + 3) → Fin n}
    (hf : ∀ z, (f z).val = if z.val < 4 then (r - 2) + z.val else d + 1 + (z.val - 4))
    (x y : Fin (n - d + 3)) :
    (graphGndra (n - d + 3) 3 2 a).Adj x y ↔ (graphGndra n d r a).Adj (f x) (f y) := by
  have hcross : ∀ {p q : Fin (n - d + 3)} (hp : p.val < 4) (hq : ¬q.val < 4),
      (graphGndra (n - d + 3) 3 2 a).Adj p q ↔ (graphGndra n d r a).Adj (f p) (f q) := by
    intro p q hp hq
    have hfp := hf p; have hfq := hf q; simp only [hp, hq, ↓reduceIte] at hfp hfq
    rw [graphGndra_adj_of_le_gt (by omega) (by omega),
      graphGndra_adj_of_le_gt (by omega) (by omega)]
    constructor <;> rintro (⟨_, _, _⟩ | ⟨_, _, _⟩)
    exacts [.inl ⟨by omega, by omega, by omega⟩, .inr ⟨by omega, by omega, by omega⟩,
      .inl ⟨by omega, by omega, by omega⟩, .inr ⟨by omega, by omega, by omega⟩]
  have hfx := hf x; have hfy := hf y
  by_cases hx : x.val < 4 <;> by_cases hy : y.val < 4
  · simp only [hx, hy, ↓reduceIte] at hfx hfy
    rw [graphGndra_adj_of_le_le (by omega) (by omega),
      graphGndra_adj_of_le_le (by omega) (by omega)]; omega
  · exact hcross hx hy
  · rw [SimpleGraph.adj_comm (graphGndra (n - d + 3) 3 2 a),
      SimpleGraph.adj_comm (graphGndra n d r a)]; exact hcross hy hx
  · simp only [hx, hy, ↓reduceIte] at hfx hfy
    rw [graphGndra_adj_of_gt_gt (by omega) (by omega),
      graphGndra_adj_of_gt_gt (by omega) (by omega), ne_eq, Fin.ext_iff, ne_eq, Fin.ext_iff]
    omega

/-- Deleting edge $v_4 v_5$ (`{3, 4}`) from $G_{n, d, 2, a}$ (`4 ≤ d ≤ n - 3`) decomposes the
graph into $G_{n - d + 3, 3, 2, a} \sqcup P_{d - 3}$. -/
theorem graphGndra_deleteEdge_two_iso {n d a : ℕ} (hd : 4 ≤ d) (hdn : d ≤ n - 3) :
    Nonempty (((graphGndra n d 2 a).deleteEdges {s(⟨3, by omega⟩, ⟨4, by omega⟩)}) ≃g
      (graphGndra (n - d + 3) 3 2 a ⊕g SimpleGraph.pathGraph (d - 3))) := by
  have hlt : d < n := by omega
  let e := splitTwoEquiv n d 4 (n - d + 3) (d - 3) (by omega) hlt (by omega) (by omega)
  have hinl (z) :
      (e (.inl z)).val = if z.val < 4 then (2 - 2) + z.val else d + 1 + (z.val - 4) := by
    simpa [e] using val_splitTwoEquiv_inl (by omega) hlt (by omega) (by omega) z
  have hinr (z) : (e (.inr z)).val = 4 + z.val :=
    val_splitTwoEquiv_inr (by omega) hlt (by omega) (by omega) z
  refine ⟨deleteEdgesSumTwoIso e (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_)⟩
  · have hcore := gndra_core_adj_iff (n := n) (d := d) (r := 2) (a := a)
      (by omega) (by omega) hinl x y
    have hnot : s(e (.inl x), e (.inl y)) ∉ ({s(⟨3, by omega⟩, ⟨4, by omega⟩)} : Set _) := by
      simp only [Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff, hinl]; split_ifs <;> omega
    exact ⟨fun h ↦ ⟨hcore.mp h, hnot⟩, fun ⟨h, _⟩ ↦ hcore.mpr h⟩
  · have hx := hinl x; have hy := hinr y
    simp only [Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff, hx, hy]
    by_cases hxl : x.val < 4 <;> simp only [hxl, ↓reduceIte] at hx ⊢
    · rw [graphGndra_adj_of_le_le (by omega) (by omega)]; omega
    · rw [SimpleGraph.adj_comm (graphGndra n d 2 a),
        graphGndra_adj_of_le_gt (by omega) (by omega)]
      rintro (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> omega
  · have hx := hinr x; have hy := hinr y
    simp only [pathGraph_adj, Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff, hx, hy]
    rw [graphGndra_adj_of_le_le (by omega) (by omega)]; omega

/-- Deleting edges $v_{t-2} v_{t-1}$ and $v_{t+2} v_{t+3}$ from $G_{n, d, t, a}$
(`3 ≤ t ≤ d - 2`, `d ≤ n - 3`) decomposes the graph into
$(P_{t - 2} \sqcup G_{n - d + 3, 3, 2, a}) \sqcup P_{d - t - 1}$. -/
theorem graphGndra_deleteTwoEdges_iso {n d t a : ℕ} (ht1 : 3 ≤ t) (ht2 : t ≤ d - 2)
    (hdn : d ≤ n - 3) :
    Nonempty (((graphGndra n d t a).deleteEdges
        {s(⟨t - 3, by omega⟩, ⟨t - 2, by omega⟩), s(⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩)}) ≃g
      ((SimpleGraph.pathGraph (t - 2) ⊕g graphGndra (n - d + 3) 3 2 a) ⊕g
        SimpleGraph.pathGraph (d - t - 1))) := by
  have hlt : d < n := by omega
  let e := splitThreeEquiv n d (t - 2) 4 (n - d + 3) (d - t - 1) (by omega) hlt
    (by omega) (by omega)
  have hll (z) : (e (.inl (.inl z))).val = z.val :=
    val_splitThreeEquiv_ll (by omega) hlt (by omega) (by omega) z
  have hlr (z) : (e (.inl (.inr z))).val =
      if z.val < 4 then (t - 2) + z.val else d + 1 + (z.val - 4) :=
    val_splitThreeEquiv_lr (by omega) hlt (by omega) (by omega) z
  have hrr (z) : (e (.inr z)).val = (t - 2) + 4 + z.val :=
    val_splitThreeEquiv_r (by omega) hlt (by omega) (by omega) z
  refine ⟨deleteEdgesSumThreeIso e (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_)
    (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_)⟩
  · have hx := hll x; have hy := hll y
    rw [pathGraph_adj, graphGndra_adj_of_le_le (by omega) (by omega)]
    exact ⟨fun h ↦ ⟨by omega, not_mem_pair_of_ne (by dsimp; omega) (by dsimp; omega)⟩,
      fun ⟨h, _⟩ ↦ by omega⟩
  · have hcore := gndra_core_adj_iff (n := n) (d := d) (r := t) (a := a)
      (by omega) (by omega) hlr x y
    have hx := hlr x; have hy := hlr y
    have hne : s(e (.inl (.inr x)), e (.inl (.inr y))) ∉
        ({s(⟨t - 3, by omega⟩, ⟨t - 2, by omega⟩),
          s(⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩)} : Set _) := by
      refine not_mem_pair_of_ne ?_ ?_ <;> (dsimp only; split_ifs at hx hy <;> omega)
    exact ⟨fun h ↦ ⟨hcore.mp h, hne⟩, fun ⟨h, _⟩ ↦ hcore.mpr h⟩
  · have hx := hrr x; have hy := hrr y
    rw [pathGraph_adj, graphGndra_adj_of_le_le (by omega) (by omega)]
    exact ⟨fun h ↦ ⟨by omega, not_mem_pair_of_ne (by dsimp; omega) (by dsimp; omega)⟩,
      fun ⟨h, _⟩ ↦ by omega⟩
  · have hx := hll x; have hy := hlr y
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff, hx, hy]
    by_cases hyl : y.val < 4 <;> simp only [hyl, ↓reduceIte] at hy ⊢
    · rw [graphGndra_adj_of_le_le (by omega) (by omega)]; omega
    · rw [graphGndra_adj_of_le_gt (by omega) (by omega)]
      rintro (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> omega
  · have hx := hll x; have hy := hrr y
    rw [graphGndra_adj_of_le_le (by omega) (by omega)]; omega
  · have hx := hlr x; have hy := hrr y
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff, hx, hy]
    by_cases hxl : x.val < 4 <;> simp only [hxl, ↓reduceIte] at hx ⊢
    · rw [graphGndra_adj_of_le_le (by omega) (by omega)]; omega
    · rw [SimpleGraph.adj_comm (graphGndra n d t a),
        graphGndra_adj_of_le_gt (by omega) (by omega)]
      rintro (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> omega

/-! ### Extremal graph family $G_{n, d, t}$ (`graphGndt`) -/

/-- The extremal graph $G_{n, d, t}$ on `Fin n`: vertices `0..d` form a path $P_{d+1}$
representing $v_1, \dots, v_{d+1}$, vertices `d + 1..n - 1` form a clique $K_{n-d-1}$, and every
clique vertex is adjacent to the path vertices `p ≤ d` satisfying `t ≤ p + 2 ∧ p ≤ t`
(1-indexed $v_{t-1}, v_t, v_{t+1}$). -/
def graphGndt (n d t : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    (u.val ≤ d ∧ v.val ≤ d ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
    (u ≠ v ∧ d + 1 ≤ u.val ∧ d + 1 ≤ v.val) ∨
    (u.val ≤ d ∧ d + 1 ≤ v.val ∧ t ≤ u.val + 2 ∧ u.val ≤ t) ∨
    (v.val ≤ d ∧ d + 1 ≤ u.val ∧ t ≤ v.val + 2 ∧ v.val ≤ t)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hu, hv, hp⟩ | ⟨hne, hu, hv⟩ | h1 | h2
    exacts [.inl ⟨hv, hu, hp.symm⟩, .inr (.inl ⟨hne.symm, hv, hu⟩),
      .inr (.inr (.inr h1)), .inr (.inr (.inl h2))]⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, _⟩ | ⟨hne, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
      first | exact hne rfl | omega⟩

theorem graphGndt_def (n d t : ℕ) :
    (graphGndt n d t).Adj = fun u v ↦
      (u.val ≤ d ∧ v.val ≤ d ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
      (u ≠ v ∧ d + 1 ≤ u.val ∧ d + 1 ≤ v.val) ∨
      (u.val ≤ d ∧ d + 1 ≤ v.val ∧ t ≤ u.val + 2 ∧ u.val ≤ t) ∨
      (v.val ≤ d ∧ d + 1 ≤ u.val ∧ t ≤ v.val + 2 ∧ v.val ≤ t) := by rfl

@[simp]
theorem graphGndt_adj (n d t : ℕ) (u v : Fin n) :
    (graphGndt n d t).Adj u v ↔
      (u.val ≤ d ∧ v.val ≤ d ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
      (u ≠ v ∧ d + 1 ≤ u.val ∧ d + 1 ≤ v.val) ∨
      (u.val ≤ d ∧ d + 1 ≤ v.val ∧ t ≤ u.val + 2 ∧ u.val ≤ t) ∨
      (v.val ≤ d ∧ d + 1 ≤ u.val ∧ t ≤ v.val + 2 ∧ v.val ≤ t) := by rfl

instance instDecidableRelGraphGndtAdj (n d t : ℕ) : DecidableRel (graphGndt n d t).Adj :=
  fun u v ↦ decidable_of_iff _ (graphGndt_adj n d t u v).symm

/-- $G_{n, d, t}$ coincides with $G_{n, d, t, n}$ (where the second clique block is empty). -/
theorem graphGndt_eq_graphGndra (n d t : ℕ) : graphGndt n d t = graphGndra n d t n := by
  ext u v
  simp only [graphGndt_adj, graphGndra_adj, show v.val < d + 1 + n by omega,
    show u.val < d + 1 + n by omega, show ¬d + 1 + n ≤ v.val by omega,
    show ¬d + 1 + n ≤ u.val by omega, true_and, false_and, and_false, or_false]

/-- Adjacency between two path vertices (`≤ d`) in $G_{n, d, t}$. -/
theorem graphGndt_adj_of_le_le {n d t : ℕ} {u v : Fin n} (hu : u.val ≤ d) (hv : v.val ≤ d) :
    (graphGndt n d t).Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val := by
  rw [graphGndt_eq_graphGndra, graphGndra_adj_of_le_le hu hv]

/-- Adjacency between two clique vertices (`≥ d + 1`) in $G_{n, d, t}$. -/
theorem graphGndt_adj_of_gt_gt {n d t : ℕ} {u v : Fin n}
    (hu : d + 1 ≤ u.val) (hv : d + 1 ≤ v.val) :
    (graphGndt n d t).Adj u v ↔ u ≠ v := by
  rw [graphGndt_eq_graphGndra, graphGndra_adj_of_gt_gt hu hv]

/-- Adjacency between a path vertex (`≤ d`) and a clique vertex (`≥ d + 1`) in $G_{n, d, t}$. -/
theorem graphGndt_adj_of_le_gt {n d t : ℕ} {u v : Fin n}
    (hu : u.val ≤ d) (hv : d + 1 ≤ v.val) :
    (graphGndt n d t).Adj u v ↔ t ≤ u.val + 2 ∧ u.val ≤ t := by
  rw [graphGndt_eq_graphGndra, graphGndra_adj_of_le_gt hu hv]
  simp [show v.val < d + 1 + n by omega, show ¬d + 1 + n ≤ v.val by omega]

/-- Equivalence between `t ≤ p + 2 ∧ p ≤ t` and 1-indexed integer membership
`(p : ℤ) + 1 ∈ {t - 1, t, t + 1}`. -/
theorem graphGndt_adj_path_clique_int_iff {n d t : ℕ} {u v : Fin n}
    (hu : u.val ≤ d) (hv : d + 1 ≤ v.val) :
    (graphGndt n d t).Adj u v ↔
      ((u.val : ℤ) + 1 ∈ ({(t : ℤ) - 1, (t : ℤ), (t : ℤ) + 1} : Set ℤ)) := by
  rw [graphGndt_adj_of_le_gt hu hv]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- Path-reversal isomorphism between $G_{n, d, d + 2 - t}$ and $G_{n, d, t}$, reversing `0..d`
via `i ↦ d - i` and fixing `d + 1..n - 1`. -/
def graphGndtRevIso {n d t : ℕ} (hd : d ≤ n - 1) (ht : t ≤ d) :
    graphGndt n d (d + 2 - t) ≃g graphGndt n d t :=
  let rev : Fin n → Fin n := fun i ↦ if hi : i.val ≤ d then ⟨d - i.val, by omega⟩ else i
  have hval (i : Fin n) : (rev i).val = if i.val ≤ d then d - i.val else i.val := by
    dsimp only [rev]; split_ifs <;> rfl
  have hinv : Function.Involutive rev := fun i ↦ Fin.ext <| by
    have h1 := hval i; have h2 := hval (rev i); split_ifs at h1 h2 <;> omega
  { toEquiv := ⟨rev, rev, hinv, hinv⟩
    map_rel_iff' := fun {u v} ↦ by
      change (graphGndt n d t).Adj (rev u) (rev v) ↔ _
      have hu0 := hval u; have hv0 := hval v
      by_cases hu : u.val ≤ d <;> by_cases hv : v.val ≤ d <;>
        simp only [hu, hv, ↓reduceIte] at hu0 hv0
      · rw [graphGndt_adj_of_le_le (by omega) (by omega), graphGndt_adj_of_le_le hu hv]; omega
      · rw [graphGndt_adj_of_le_gt (by omega) (by omega),
          graphGndt_adj_of_le_gt hu (by omega)]; omega
      · rw [SimpleGraph.adj_comm (graphGndt n d t),
          SimpleGraph.adj_comm (graphGndt n d (d + 2 - t)),
          graphGndt_adj_of_le_gt (by omega) (by omega),
          graphGndt_adj_of_le_gt hv (by omega)]; omega
      · rw [graphGndt_adj_of_gt_gt (by omega) (by omega),
          graphGndt_adj_of_gt_gt (by omega) (by omega), ne_eq, Fin.ext_iff, ne_eq, Fin.ext_iff]
        omega }

@[simp]
theorem graphGndtRevIso_apply {n d t : ℕ} (hd : d ≤ n - 1) (ht : t ≤ d) (i : Fin n) :
    graphGndtRevIso hd ht i = if hi : i.val ≤ d then ⟨d - i.val, by omega⟩ else i := by rfl

@[simp]
theorem graphGndtRevIso_symm_apply {n d t : ℕ} (hd : d ≤ n - 1) (ht : t ≤ d) (i : Fin n) :
    (graphGndtRevIso hd ht).symm i =
      if hi : i.val ≤ d then ⟨d - i.val, by omega⟩ else i := by rfl

/-- The extremal graph $G_{n, d, t}$ is connected whenever `d < n` and `2 ≤ t ≤ d`. -/
theorem graphGndt_connected {n d t : ℕ} (hdn : d < n) (ht1 : 2 ≤ t) (ht2 : t ≤ d) :
    (graphGndt n d t).Connected := by
  rw [graphGndt_eq_graphGndra]; exact graphGndra_connected hdn ht1 ht2

/-- The diameter of $G_{n, d, t}$ equals `d` whenever `d < n` and `2 ≤ t ≤ d`. -/
theorem graphGndt_diam {n d t : ℕ} (hdn : d < n) (ht1 : 2 ≤ t) (ht2 : t ≤ d) :
    (graphGndt n d t).diam = d := by
  rw [graphGndt_eq_graphGndra]; exact graphGndra_diam hdn ht1 ht2

/-- Connectedness of $G_{n, 3, 2}$ for `7 ≤ n`. -/
theorem graphGndt_three_two_connected {n : ℕ} (hn : 7 ≤ n) : (graphGndt n 3 2).Connected :=
  graphGndt_connected (by omega) (by omega) (by omega)

/-- The diameter of $G_{n, 3, 2}$ is `3` for `7 ≤ n`. -/
theorem graphGndt_three_two_diam {n : ℕ} (hn : 7 ≤ n) : (graphGndt n 3 2).diam = 3 :=
  graphGndt_diam (by omega) (by omega) (by omega)

/-- For `3 ≤ n`, $G_{n, 2, 2}$ is the complete graph `⊤` on `Fin n` minus `{0, 2}`. -/
theorem graphGndt_two_two_eq {n : ℕ} (hn : 3 ≤ n) :
    graphGndt n 2 2 =
      (⊤ : SimpleGraph (Fin n)).deleteEdges {s(⟨0, by omega⟩, ⟨2, by omega⟩)} := by
  ext u v
  simp only [deleteEdges_adj, top_adj, Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff]
  by_cases hu : u.val ≤ 2 <;> by_cases hv : v.val ≤ 2
  · rw [graphGndt_adj_of_le_le hu hv]; simp only [ne_eq, Fin.ext_iff]; omega
  · rw [graphGndt_adj_of_le_gt hu (by omega)]; simp only [ne_eq, Fin.ext_iff]; omega
  · rw [SimpleGraph.adj_comm (graphGndt n 2 2), graphGndt_adj_of_le_gt hv (by omega)]
    simp only [ne_eq, Fin.ext_iff]; omega
  · rw [graphGndt_adj_of_gt_gt (by omega) (by omega)]; simp only [ne_eq, Fin.ext_iff]; omega

/-- For `4 ≤ n`, $G_{n, 2, 2}$ is isomorphic to the complete graph on `Fin n` minus `{0, 2}`. -/
theorem graphGndt_two_two_iso {n : ℕ} (hn : 4 ≤ n) :
    Nonempty (graphGndt n 2 2 ≃g
      (⊤ : SimpleGraph (Fin n)).deleteEdges {s(⟨0, by omega⟩, ⟨2, by omega⟩)}) :=
  ⟨graphGndt_two_two_eq (n := n) (by omega) ▸ SimpleGraph.Iso.refl⟩

private lemma gndt_core_adj_iff {n d t : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ d) (hdn : d < n)
    {f : Fin (n - d + 2) → Fin n}
    (hf : ∀ z, (f z).val = if z.val < 3 then (t - 2) + z.val else d + 1 + (z.val - 3))
    (x y : Fin (n - d + 2)) :
    ((⊤ : SimpleGraph (Fin (n - d + 2))).deleteEdges {s(⟨0, by omega⟩, ⟨2, by omega⟩)}).Adj x y ↔
      (graphGndt n d t).Adj (f x) (f y) := by
  simp only [deleteEdges_adj, top_adj, Set.mem_singleton_iff, Sym2.eq_iff, ne_eq, Fin.ext_iff]
  have hfx := hf x; have hfy := hf y
  by_cases hx : x.val < 3 <;> by_cases hy : y.val < 3 <;>
    simp only [hx, hy, ↓reduceIte] at hfx hfy
  · rw [graphGndt_adj_of_le_le (by omega) (by omega)]; omega
  · rw [graphGndt_adj_of_le_gt (by omega) (by omega)]; omega
  · rw [SimpleGraph.adj_comm (graphGndt n d t),
      graphGndt_adj_of_le_gt (by omega) (by omega)]; omega
  · rw [graphGndt_adj_of_gt_gt (by omega) (by omega), ne_eq, Fin.ext_iff]; omega

/-- Deleting edge $v_3 v_4$ (`{2, 3}`) from $G_{n, d, 2}$ (`3 ≤ d ≤ n - 3`) decomposes the graph
into $(K_{n - d + 2} - e) \sqcup P_{d - 2}$. -/
theorem graphGndt_deleteEdge_two_iso {n d : ℕ} (hd : 3 ≤ d) (hdn : d ≤ n - 3) :
    Nonempty (((graphGndt n d 2).deleteEdges {s(⟨2, by omega⟩, ⟨3, by omega⟩)}) ≃g
      ((⊤ : SimpleGraph (Fin (n - d + 2))).deleteEdges {s(⟨0, by omega⟩, ⟨2, by omega⟩)} ⊕g
        SimpleGraph.pathGraph (d - 2))) := by
  have hlt : d < n := by omega
  let e := splitTwoEquiv n d 3 (n - d + 2) (d - 2) (by omega) hlt (by omega) (by omega)
  have hinl (z) :
      (e (.inl z)).val = if z.val < 3 then (2 - 2) + z.val else d + 1 + (z.val - 3) := by
    simpa [e] using val_splitTwoEquiv_inl (by omega) hlt (by omega) (by omega) z
  have hinr (z) : (e (.inr z)).val = 3 + z.val :=
    val_splitTwoEquiv_inr (by omega) hlt (by omega) (by omega) z
  refine ⟨deleteEdgesSumTwoIso e (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_)⟩
  · have hcore := gndt_core_adj_iff (n := n) (d := d) (t := 2)
      (by omega) (by omega) hlt hinl x y
    have hnot : s(e (.inl x), e (.inl y)) ∉ ({s(⟨2, by omega⟩, ⟨3, by omega⟩)} : Set _) := by
      simp only [Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff, hinl]; split_ifs <;> omega
    exact ⟨fun h ↦ ⟨hcore.mp h, hnot⟩, fun ⟨h, _⟩ ↦ hcore.mpr h⟩
  · have hx := hinl x; have hy := hinr y
    simp only [Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff, hx, hy]
    by_cases hxl : x.val < 3 <;> simp only [hxl, ↓reduceIte] at hx ⊢
    · rw [graphGndt_adj_of_le_le (by omega) (by omega)]; omega
    · rw [SimpleGraph.adj_comm (graphGndt n d 2),
        graphGndt_adj_of_le_gt (by omega) (by omega)]; omega
  · have hx := hinr x; have hy := hinr y
    simp only [pathGraph_adj, Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff, hx, hy]
    rw [graphGndt_adj_of_le_le (by omega) (by omega)]; omega

/-- Deleting edges $v_{t-2} v_{t-1}$ and $v_{t+1} v_{t+2}$ from $G_{n, d, t}$ (`3 ≤ t ≤ d - 1`,
`d ≤ n - 3`) decomposes it into $(P_{t - 2} \sqcup (K_{n - d + 2} - e)) \sqcup P_{d - t}$. -/
theorem graphGndt_deleteTwoEdges_iso {n d t : ℕ} (ht1 : 3 ≤ t) (ht2 : t ≤ d - 1)
    (hdn : d ≤ n - 3) :
    Nonempty (((graphGndt n d t).deleteEdges
        {s(⟨t - 3, by omega⟩, ⟨t - 2, by omega⟩), s(⟨t, by omega⟩, ⟨t + 1, by omega⟩)}) ≃g
      ((SimpleGraph.pathGraph (t - 2) ⊕g
        (⊤ : SimpleGraph (Fin (n - d + 2))).deleteEdges {s(⟨0, by omega⟩, ⟨2, by omega⟩)}) ⊕g
          SimpleGraph.pathGraph (d - t))) := by
  have hlt : d < n := by omega
  let e := splitThreeEquiv n d (t - 2) 3 (n - d + 2) (d - t) (by omega) hlt (by omega) (by omega)
  have hll (z) : (e (.inl (.inl z))).val = z.val :=
    val_splitThreeEquiv_ll (by omega) hlt (by omega) (by omega) z
  have hlr (z) : (e (.inl (.inr z))).val =
      if z.val < 3 then (t - 2) + z.val else d + 1 + (z.val - 3) :=
    val_splitThreeEquiv_lr (by omega) hlt (by omega) (by omega) z
  have hrr (z) : (e (.inr z)).val = (t - 2) + 3 + z.val :=
    val_splitThreeEquiv_r (by omega) hlt (by omega) (by omega) z
  refine ⟨deleteEdgesSumThreeIso e (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_)
    (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_)⟩
  · have hx := hll x; have hy := hll y
    rw [pathGraph_adj, graphGndt_adj_of_le_le (by omega) (by omega)]
    exact ⟨fun h ↦ ⟨by omega, not_mem_pair_of_ne (by dsimp; omega) (by dsimp; omega)⟩,
      fun ⟨h, _⟩ ↦ by omega⟩
  · have hcore := gndt_core_adj_iff (n := n) (d := d) (t := t)
      (by omega) (by omega) hlt hlr x y
    have hx := hlr x; have hy := hlr y
    have hne : s(e (.inl (.inr x)), e (.inl (.inr y))) ∉
        ({s(⟨t - 3, by omega⟩, ⟨t - 2, by omega⟩),
          s(⟨t, by omega⟩, ⟨t + 1, by omega⟩)} : Set _) := by
      refine not_mem_pair_of_ne ?_ ?_ <;> (dsimp only; split_ifs at hx hy <;> omega)
    exact ⟨fun h ↦ ⟨hcore.mp h, hne⟩, fun ⟨h, _⟩ ↦ hcore.mpr h⟩
  · have hx := hrr x; have hy := hrr y
    rw [pathGraph_adj, graphGndt_adj_of_le_le (by omega) (by omega)]
    exact ⟨fun h ↦ ⟨by omega, not_mem_pair_of_ne (by dsimp; omega) (by dsimp; omega)⟩,
      fun ⟨h, _⟩ ↦ by omega⟩
  · have hx := hll x; have hy := hlr y
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff, hx, hy]
    by_cases hyl : y.val < 3 <;> simp only [hyl, ↓reduceIte] at hy ⊢
    · rw [graphGndt_adj_of_le_le (by omega) (by omega)]; omega
    · rw [graphGndt_adj_of_le_gt (by omega) (by omega)]; omega
  · have hx := hll x; have hy := hrr y
    rw [graphGndt_adj_of_le_le (by omega) (by omega)]; omega
  · have hx := hlr x; have hy := hrr y
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff, hx, hy]
    by_cases hxl : x.val < 3 <;> simp only [hxl, ↓reduceIte] at hx ⊢
    · rw [graphGndt_adj_of_le_le (by omega) (by omega)]; omega
    · rw [SimpleGraph.adj_comm (graphGndt n d t),
        graphGndt_adj_of_le_gt (by omega) (by omega)]; omega

/-- Whenever `d ≤ t`, $G_{n, d, t, a}$ is a spanning subgraph of $G_{n, d, d}$. -/
theorem graphGndra_le_graphGndt_of_le {n d t a : ℕ} (hdt : d ≤ t) :
    graphGndra n d t a ≤ graphGndt n d d := by
  intro u v hadj
  rcases hadj with ⟨hu, hv, hp⟩ | ⟨hne, hu, hv⟩ | ⟨hu, hv, _, h1, _⟩ | ⟨hv, hu, _, h1, _⟩ |
    ⟨hu, hv, h1, _⟩ | ⟨hv, hu, h1, _⟩
  exacts [.inl ⟨hu, hv, hp⟩, .inr (.inl ⟨hne, hu, hv⟩),
    .inr (.inr (.inl ⟨hu, hv, by omega, hu⟩)), .inr (.inr (.inr ⟨hv, hu, by omega, hv⟩)),
    .inr (.inr (.inl ⟨hu, by omega, by omega, hu⟩)),
    .inr (.inr (.inr ⟨hv, by omega, by omega, hv⟩))]

/-- Degenerate `n - 3 ≤ t` spanning bound: $G_{n, n - 3, t, 1}$ is a spanning subgraph of
$G_{n, n - 3, n - 3}$. -/
theorem graphGndra_sub_three_le_graphGndt {n t : ℕ} (ht : n - 3 ≤ t) :
    graphGndra n (n - 3) t 1 ≤ graphGndt n (n - 3) (n - 3) :=
  graphGndra_le_graphGndt_of_le ht

/-! ### Longest path length and spanning path-forest subgraph -/

/-- Maximum length (number of edges) of a simple path in `G`. -/
noncomputable def longestPathLength {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {ℓ : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = ℓ}

theorem longestPathLength_def {V : Type*} (G : SimpleGraph V) :
    longestPathLength G =
      sSup {ℓ : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = ℓ} := by rfl

private lemma bddAbove_pathLengths {V : Type*} [Finite V] (G : SimpleGraph V) :
    BddAbove {ℓ : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = ℓ} := by
  cases nonempty_fintype V
  exact ⟨Fintype.card V, fun _ ⟨_, _, _, hp, hlen⟩ ↦ hlen ▸ hp.length_lt.le⟩

/-- Every simple path in a finite graph has length at most `longestPathLength G`. -/
theorem length_le_longestPathLength {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p.length ≤ longestPathLength G :=
  le_csSup (bddAbove_pathLengths G) ⟨u, v, p, hp, rfl⟩

/-- Every nonempty finite graph `G` has a simple path of length `longestPathLength G`. -/
theorem exists_isPath_length_eq_longestPathLength {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = longestPathLength G := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hne : {ℓ : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = ℓ}.Nonempty :=
    ⟨0, u₀, u₀, .nil, Walk.IsPath.nil, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_pathLengths G)

/-- On any nonempty finite graph `G`, `longestPathLength G < Fintype.card V`. -/
theorem longestPathLength_lt_card {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    longestPathLength G < Fintype.card V := by
  obtain ⟨_, _, _, hp, hlen⟩ := exists_isPath_length_eq_longestPathLength G
  exact hlen ▸ hp.length_lt

/-- The diameter of any connected finite graph is at most its longest path length. -/
theorem diam_le_longestPathLength {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.diam ≤ longestPathLength G := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, v, huv⟩ := SimpleGraph.exists_dist_eq_diam (G := G)
  obtain ⟨_, hp, hlen⟩ := hconn.exists_path_of_dist u v
  exact (huv.symm.trans hlen.symm) ▸ length_le_longestPathLength hp

/-- Any simple path `p` in a finite graph `G` yields a spanning subgraph `H ≤ G` isomorphic to
the disjoint union of `pathGraph (p.length + 1)` and isolated vertices. -/
theorem exists_spanning_pathGraph_sum_bot_of_isPath {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    ∃ H : SimpleGraph V, H ≤ G ∧
      Nonempty (H ≃g SimpleGraph.pathGraph (p.length + 1) ⊕g
        (⊥ : SimpleGraph (Fin (Fintype.card V - (p.length + 1))))) := by
  classical
  have hlt := hp.length_lt
  let f : Fin (p.length + 1) ↪ V :=
    ⟨fun i ↦ p.getVert i.val, fun _ _ hij ↦
      Fin.ext (hp.getVert_injOn (by simp; omega) (by simp; omega) hij)⟩
  let s : Finset V := Finset.univ.map f
  let eCompl : Fin (Fintype.card V - (p.length + 1)) ≃ {x : V // x ∈ sᶜ} :=
    (sᶜ.equivFinOfCardEq (by simp [s, Finset.card_compl])).symm
  let g : Fin (p.length + 1) ⊕ Fin (Fintype.card V - (p.length + 1)) → V :=
    Sum.elim f fun j ↦ (eCompl j).val
  have hg_inj : Function.Injective g := fun q₁ q₂ hq ↦ by
    rcases q₁ with i | i <;> rcases q₂ with j | j <;>
      simp only [g, Sum.elim_inl, Sum.elim_inr] at hq
    · exact congrArg Sum.inl (f.injective hq)
    · exact (Finset.mem_compl.mp (eCompl j).property
        (hq ▸ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)).elim
    · exact (Finset.mem_compl.mp (eCompl i).property
        (hq.symm ▸ Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)).elim
    · exact congrArg Sum.inr (eCompl.injective (Subtype.ext hq))
  let α := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg_inj, by simp; omega⟩)
  let G₀ := SimpleGraph.pathGraph (p.length + 1) ⊕g
    (⊥ : SimpleGraph (Fin (Fintype.card V - (p.length + 1))))
  refine ⟨G₀.map α.toEmbedding, fun x y hxy ↦ ?_, ⟨(SimpleGraph.Iso.map α G₀).symm⟩⟩
  rw [SimpleGraph.map_adj] at hxy
  obtain ⟨a, b, hab, rfl, rfl⟩ := hxy
  rcases a with i | i <;> rcases b with j | j
  · simp only [G₀, sum_adj_inl, pathGraph_adj] at hab
    change G.Adj (p.getVert i.val) (p.getVert j.val)
    rcases hab with hij | hji
    · rw [← hij]; exact p.adj_getVert_succ (by omega)
    · rw [← hji]; exact (p.adj_getVert_succ (by omega)).symm
  · exact (not_adj_sum_inl_inr _ _ hab).elim
  · exact (not_adj_sum_inl_inr _ _ hab.symm).elim
  · simp [G₀] at hab

/-! ### Diametral paths, endpoint degree bounds, and external neighbor windows -/

/-- An embedding `v : Fin (G.diam + 1) ↪ V` is a *diametral path* of `G` if graph distances
between its vertices equal index distances `|i - j|`. -/
def IsDiametralPath {V : Type*} (G : SimpleGraph V) (v : Fin (G.diam + 1) ↪ V) : Prop :=
  ∀ i j : Fin (G.diam + 1), G.dist (v i) (v j) = Int.natAbs ((i.val : ℤ) - (j.val : ℤ))

theorem isDiametralPath_def {V : Type*} (G : SimpleGraph V) (v : Fin (G.diam + 1) ↪ V) :
    IsDiametralPath G v =
      ∀ i j : Fin (G.diam + 1), G.dist (v i) (v j) = Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by
  rfl

@[simp]
theorem isDiametralPath_iff {V : Type*} (G : SimpleGraph V) (v : Fin (G.diam + 1) ↪ V) :
    IsDiametralPath G v ↔
      ∀ i j : Fin (G.diam + 1), G.dist (v i) (v j) = Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by
  rfl

/-- Two vertices of a diametral path are adjacent in `G` iff their indices differ by `1`. -/
theorem IsDiametralPath.adj_iff {V : Type*} {G : SimpleGraph V} {v : Fin (G.diam + 1) ↪ V}
    (hv : IsDiametralPath G v) (i j : Fin (G.diam + 1)) :
    G.Adj (v i) (v j) ↔ Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = 1 := by
  rw [← G.dist_eq_one_iff_adj, hv i j]

/-- A diametral path induces a subgraph isomorphic to `SimpleGraph.pathGraph (G.diam + 1)`. -/
noncomputable def diametralPathInduceIso {V : Type*} {G : SimpleGraph V}
    {v : Fin (G.diam + 1) ↪ V} (hv : IsDiametralPath G v) :
    SimpleGraph.pathGraph (G.diam + 1) ≃g G.induce (Set.range v) where
  toEquiv := Equiv.ofInjective v v.injective
  map_rel_iff' {i j} := by
    simp only [Equiv.ofInjective_apply, induce_adj, hv.adj_iff, pathGraph_adj]; omega

@[simp]
theorem diametralPathInduceIso_apply_coe {V : Type*} {G : SimpleGraph V}
    {v : Fin (G.diam + 1) ↪ V} (hv : IsDiametralPath G v) (i : Fin (G.diam + 1)) :
    (diametralPathInduceIso hv i : V) = v i := by rfl

/-- Endpoint degree bound along a diametral path: `G.degree (v 0) ≤ Fintype.card V - G.diam`. -/
theorem IsDiametralPath.degree_zero_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : Fin (G.diam + 1) ↪ V} (hv : IsDiametralPath G v) :
    G.degree (v 0) ≤ Fintype.card V - G.diam := by
  classical
  by_cases hd : G.diam = 0
  · have hlt := G.degree_lt_card_verts (v 0); omega
  · let nonNbrs : Finset V := (Finset.univ.erase (⟨1, by omega⟩ : Fin (G.diam + 1))).map v
    have hdisj : Disjoint (G.neighborFinset (v 0)) nonNbrs :=
      Finset.disjoint_right.mpr fun x hx hadj ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
        have hi1 : i.val ≠ 1 := fun h1 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h1)
        rw [G.mem_neighborFinset (v 0), hv.adj_iff, Fin.val_zero] at hadj; omega
    have hle : (G.neighborFinset (v 0) ∪ nonNbrs).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree] at hle
    simp only [nonNbrs, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin] at hle
    omega

/-- Any vertex `z` in a connected graph `G` can be adjacent to vertices on a diametral path
at index distance at most `2` (`|i - j| ≤ 2`). -/
theorem IsDiametralPath.natAbs_sub_le_two_of_adj {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {v : Fin (G.diam + 1) ↪ V} (hv : IsDiametralPath G v)
    {z : V} {i j : Fin (G.diam + 1)} (hi : G.Adj z (v i)) (hj : G.Adj z (v j)) :
    Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ 2 := by
  have htri : G.dist (v i) (v j) ≤ G.dist (v i) z + G.dist z (v j) := hconn.dist_triangle
  rwa [hv i j, SimpleGraph.dist_eq_one_iff_adj.mpr hi.symm,
    SimpleGraph.dist_eq_one_iff_adj.mpr hj] at htri

/-- When `2 ≤ G.diam`, the neighbors of any vertex `z` on a diametral path lie in a window of
three consecutive path indices `r ≤ i + 2 ∧ i ≤ r` with `2 ≤ r ≤ G.diam`. -/
theorem IsDiametralPath.exists_neighbor_window {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {v : Fin (G.diam + 1) ↪ V} (hv : IsDiametralPath G v)
    (hd : 2 ≤ G.diam) (z : V) :
    ∃ r : ℕ, 2 ≤ r ∧ r ≤ G.diam ∧
      ∀ i : Fin (G.diam + 1), G.Adj z (v i) → r ≤ i.val + 2 ∧ i.val ≤ r := by
  classical
  let S : Finset (Fin (G.diam + 1)) := Finset.univ.filter fun i ↦ G.Adj z (v i)
  by_cases hS : S.Nonempty
  · let i₀ := S.min' hS
    have hi₀_adj : G.Adj z (v i₀) := (Finset.mem_filter.mp (S.min'_mem hS)).2
    refine ⟨min G.diam (max 2 (i₀.val + 2)), by omega, Nat.min_le_left _ _, fun i hadj ↦ ?_⟩
    have hle : i₀.val ≤ i.val := S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hadj⟩)
    have hdiff := hv.natAbs_sub_le_two_of_adj hconn hi₀_adj hadj; omega
  · exact ⟨2, le_rfl, hd, fun i hadj ↦
      (hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hadj⟩⟩).elim⟩

/-- External-neighbor intersection bound along a diametral path (`G.diam + 4 ≤ Fintype.card V`):
any two path indices `i, j` each having at least `Fintype.card V - G.diam - 2` neighbors outside
`Set.range v` satisfy `|i - j| ≤ 2` and share at least `Fintype.card V - G.diam - 3` external
neighbors. -/
theorem IsDiametralPath.external_neighbors_inter_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {v : Fin (G.diam + 1) ↪ V} (hv : IsDiametralPath G v)
    (hdn : G.diam + 4 ≤ Fintype.card V) {i j : Fin (G.diam + 1)}
    (hi : Fintype.card V - G.diam - 2 ≤ (G.neighborFinset (v i) \ Finset.univ.map v).card)
    (hj : Fintype.card V - G.diam - 2 ≤ (G.neighborFinset (v j) \ Finset.univ.map v).card) :
    Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ 2 ∧
      Fintype.card V - G.diam - 3 ≤
        ((G.neighborFinset (v i) \ Finset.univ.map v) ∩
          (G.neighborFinset (v j) \ Finset.univ.map v)).card := by
  have hsub : (G.neighborFinset (v i) \ Finset.univ.map v) ∪
      (G.neighborFinset (v j) \ Finset.univ.map v) ⊆ (Finset.univ.map v)ᶜ := fun z hz ↦
    Finset.mem_compl.mpr <| by
      rcases Finset.mem_union.mp hz with hzi | hzj
      exacts [(Finset.mem_sdiff.mp hzi).2, (Finset.mem_sdiff.mp hzj).2]
  have hunion_le : ((G.neighborFinset (v i) \ Finset.univ.map v) ∪
      (G.neighborFinset (v j) \ Finset.univ.map v)).card ≤ Fintype.card V - (G.diam + 1) := by
    simpa [Finset.card_compl] using Finset.card_le_card hsub
  have hsum := Finset.card_union_add_card_inter
    (G.neighborFinset (v i) \ Finset.univ.map v) (G.neighborFinset (v j) \ Finset.univ.map v)
  have hinter : Fintype.card V - G.diam - 3 ≤
      ((G.neighborFinset (v i) \ Finset.univ.map v) ∩
        (G.neighborFinset (v j) \ Finset.univ.map v)).card := by omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < _ from lt_of_lt_of_le (by omega) hinter)
  have hzi : G.Adj z (v i) :=
    ((G.mem_neighborFinset (v i) z).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).1).1).symm
  have hzj : G.Adj z (v j) :=
    ((G.mem_neighborFinset (v j) z).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).2).1).symm
  exact ⟨hv.natAbs_sub_le_two_of_adj hconn hzi hzj, hinter⟩

private lemma walk_dist_getVert_le {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u w : V} (p : G.Walk u w) :
    ∀ {a k : ℕ} (_ : a + k ≤ p.length), G.dist (p.getVert a) (p.getVert (a + k)) ≤ k
  | _, 0, _ => by simp
  | a, k + 1, _ => by
    have ih := walk_dist_getVert_le hconn p (a := a) (k := k) (by omega)
    have h1 : G.dist (p.getVert (a + k)) (p.getVert (a + k + 1)) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr (p.adj_getVert_succ (by omega))
    have htri : G.dist (p.getVert a) (p.getVert (a + (k + 1))) ≤
        G.dist (p.getVert a) (p.getVert (a + k)) +
          G.dist (p.getVert (a + k)) (p.getVert (a + k + 1)) := by
      simpa [Nat.add_assoc] using hconn.dist_triangle
    omega

/-- Every connected simple graph admits a geodesic path `v : Fin (G.diam + 1) ↪ V` of length
`G.diam`. -/
theorem exists_isDiametralPath {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) :
    ∃ v : Fin (G.diam + 1) ↪ V, IsDiametralPath G v := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, w, huw⟩ := SimpleGraph.exists_dist_eq_diam (G := G)
  obtain ⟨p, hp, hplen⟩ := hconn.exists_path_of_dist u w
  have hd : p.length = G.diam := hplen.trans huw
  let v : Fin (G.diam + 1) ↪ V :=
    ⟨fun i ↦ p.getVert i.val, fun _ _ hij ↦
      Fin.ext (hp.getVert_injOn (by simp; omega) (by simp; omega) hij)⟩
  refine ⟨v, fun i j ↦ ?_⟩
  have hle_case : ∀ a b : Fin (G.diam + 1), a.val ≤ b.val →
      G.dist (v a) (v b) = b.val - a.val := fun a b hab ↦ by
    have h1 : G.dist u (p.getVert a.val) ≤ a.val := by
      simpa using walk_dist_getVert_le hconn p (a := 0) (k := a.val) (by omega)
    have h2 : G.dist (p.getVert a.val) (p.getVert b.val) ≤ b.val - a.val := by
      simpa [Nat.add_sub_of_le hab] using
        walk_dist_getVert_le hconn p (a := a.val) (k := b.val - a.val) (by omega)
    have h3 : G.dist (p.getVert b.val) w ≤ p.length - b.val := by
      simpa [Nat.add_sub_of_le (show b.val ≤ p.length by omega)] using
        walk_dist_getVert_le hconn p (a := b.val) (k := p.length - b.val) (by omega)
    have htri1 : G.dist u w ≤ G.dist u (p.getVert a.val) + G.dist (p.getVert a.val) w :=
      hconn.dist_triangle
    have htri2 : G.dist (p.getVert a.val) w ≤
        G.dist (p.getVert a.val) (p.getVert b.val) + G.dist (p.getVert b.val) w :=
      hconn.dist_triangle
    change G.dist (p.getVert a.val) (p.getVert b.val) = b.val - a.val; omega
  by_cases hij : i.val ≤ j.val
  · rw [hle_case i j hij]; omega
  · rw [SimpleGraph.dist_comm, hle_case j i (by omega)]; omega

/-- Combined existence of a diametral path with induced-path adjacency, endpoint degree bounds,
and the 3-consecutive-neighbors bound. -/
theorem exists_diametral_path {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) :
    ∃ v : Fin (G.diam + 1) ↪ V,
      (∀ i j : Fin (G.diam + 1), G.dist (v i) (v j) = Int.natAbs ((i.val : ℤ) - (j.val : ℤ))) ∧
      (∀ i j : Fin (G.diam + 1),
        G.Adj (v i) (v j) ↔ Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = 1) ∧
      G.minDegree ≤ G.degree (v 0) ∧
      G.degree (v 0) ≤ Fintype.card V - G.diam ∧
      ∀ (z : V) (i j : Fin (G.diam + 1)),
        G.Adj z (v i) → G.Adj z (v j) → Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ 2 := by
  obtain ⟨v, hv⟩ := exists_isDiametralPath hconn
  exact ⟨v, hv, hv.adj_iff, G.minDegree_le_degree (v 0), hv.degree_zero_le,
    fun _ _ _ hi hj ↦ hv.natAbs_sub_le_two_of_adj hconn hi hj⟩

end Papers.arxiv_2312_04797
