module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Frieze, Wesley Pegden, "The Bright
   Side of Simple Heuristics for the TSP", arXiv:2310.03222, https://arxiv.org/abs/2310.03222v2,
   DOI: https://doi.org/10.37236/12651. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03222.Defs

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card

/-!
# Greedy TSP Heuristic, Tour Existence, and Property `(\star)`

Formalization of the Greedy Traveling Salesperson heuristic (`greedyPrefixGraph`,
`GreedyAvailable`, `IsGreedyExecution`, `IsGreedyTour`), its disjoint-ball separation property
`(\star)` (`IsGreedyTour.star_property`), and existence of greedy tours (`exists_isGreedyTour`)
for `arXiv:2310.03222v2` (*"The Bright Side of Simple Heuristics for the TSP"* by Alan Frieze and
Wesley Pegden).

## Main declarations

* `Papers.arxiv_2310_03222.greedyPrefixGraph`, `Papers.arxiv_2310_03222.greedyPrefixGraph_adj`
* `Papers.arxiv_2310_03222.GreedyAvailable`,
  `Papers.arxiv_2310_03222.greedyAvailable_iff_degree`
* `Papers.arxiv_2310_03222.IsGreedyExecution`, `Papers.arxiv_2310_03222.IsGreedyTour`
* `Papers.arxiv_2310_03222.IsGreedyTour.star_property`,
  `Papers.arxiv_2310_03222.exists_isGreedyTour`

## Source correspondence

* `main.tex:154, 173, 219-225` (`arXiv:2310.03222v2`): `greedyPrefixGraph`, `GreedyAvailable`,
  `IsGreedyExecution`, `IsGreedyTour`, `IsGreedyTour.star_property`, `exists_isGreedyTour`.

## Formalization Notes

None in this module. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_03222

/-! ### 1. Greedy Prefix Graphs, Edge Availability, and Greedy Tours -/

/-- Graph on `Fin n` formed by the first `s` edges selected in a greedy tour execution with tour
order `σ` and edge-selection order `step`. -/
def greedyPrefixGraph {n : ℕ} (σ step : Equiv.Perm (Fin n)) (s : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ k : Fin n, k.1 < s ∧
    (u = σ (step k) ∧ v = σ (cyclicSucc (step k)) ∨ v = σ (step k) ∧ u = σ (cyclicSucc (step k)))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨k, hk, hp⟩ := h.2; ⟨k, hk, hp.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `greedyPrefixGraph`. -/
@[simp, grind =]
theorem greedyPrefixGraph_adj {n : ℕ} (σ step : Equiv.Perm (Fin n)) (s : ℕ) (u v : Fin n) :
    (greedyPrefixGraph σ step s).Adj u v ↔ u ≠ v ∧ ∃ k : Fin n, k.1 < s ∧
      (u = σ (step k) ∧ v = σ (cyclicSucc (step k)) ∨
        v = σ (step k) ∧ u = σ (cyclicSucc (step k))) := by
  rfl

/-- Availability of candidate edge `{u, v}` at step `s` of the greedy TSP heuristic on graph `G`:
`u` and `v` are distinct non-adjacent vertices whose neighbor sets in `G` have cardinality at most
`1`, and adding `{u, v}` does not close a cycle when `s + 1 < n`. -/
def GreedyAvailable {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) (s : ℕ) : Prop :=
  u ≠ v ∧ ¬ G.Adj u v ∧ (G.neighborSet u).ncard ≤ 1 ∧ (G.neighborSet v).ncard ≤ 1 ∧
    (s + 1 < n → ¬ G.Reachable u v)

/-- Definitional unfolding of `GreedyAvailable`. -/
theorem greedyAvailable_def {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) (s : ℕ) :
    GreedyAvailable G u v s = (u ≠ v ∧ ¬ G.Adj u v ∧ (G.neighborSet u).ncard ≤ 1 ∧
      (G.neighborSet v).ncard ≤ 1 ∧ (s + 1 < n → ¬ G.Reachable u v)) := by
  rfl

/-- Characterization of `GreedyAvailable` via neighbor-set cardinalities and reachability. -/
@[simp, grind =]
theorem greedyAvailable_iff {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} {s : ℕ} :
    GreedyAvailable G u v s ↔ u ≠ v ∧ ¬ G.Adj u v ∧ (G.neighborSet u).ncard ≤ 1 ∧
      (G.neighborSet v).ncard ≤ 1 ∧ (s + 1 < n → ¬ G.Reachable u v) := by
  rfl

private lemma ncard_neighborSet_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V) : (G.neighborSet w).ncard = G.degree w := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
  exact congrArg Set.ncard (SimpleGraph.coe_neighborFinset G w).symm

/-- Equivalence between `GreedyAvailable` and vertex-degree bounds `G.degree u ≤ 1` and
`G.degree v ≤ 1` when adjacency in `G` is decidable. -/
theorem greedyAvailable_iff_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) (s : ℕ) :
    GreedyAvailable G u v s ↔ u ≠ v ∧ ¬ G.Adj u v ∧ G.degree u ≤ 1 ∧ G.degree v ≤ 1 ∧
      (s + 1 < n → ¬ G.Reachable u v) := by
  rw [greedyAvailable_iff, ncard_neighborSet_eq_degree G u, ncard_neighborSet_eq_degree G v]

/-- Symmetry of `GreedyAvailable` in its two endpoint vertices. -/
theorem GreedyAvailable.symm {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} {s : ℕ}
    (h : GreedyAvailable G u v s) : GreedyAvailable G v u s := by
  rw [greedyAvailable_iff] at h ⊢
  exact ⟨h.1.symm, fun hadj ↦ h.2.1 hadj.symm, h.2.2.2.1, h.2.2.1,
    fun hs hreach ↦ h.2.2.2.2 hs hreach.symm⟩

/-- Tour `σ` paired with edge-selection permutation `step` is a greedy TSP execution on `pts` if
at every step `s`, the selected tour edge `{σ (step s), σ (cyclicSucc (step s))}` is available in
`greedyPrefixGraph σ step s.1` and minimizes endpoint distance among all available pairs. -/
def IsGreedyExecution {M : Type*} [PseudoMetricSpace M] {n : ℕ} (pts : Fin n → M)
    (σ step : Equiv.Perm (Fin n)) : Prop :=
  ∀ (s : Fin n),
    GreedyAvailable (greedyPrefixGraph σ step s.1) (σ (step s)) (σ (cyclicSucc (step s))) s.1 ∧
      ∀ (u v : Fin n), GreedyAvailable (greedyPrefixGraph σ step s.1) u v s.1 →
        dist (pts (σ (step s))) (pts (σ (cyclicSucc (step s)))) ≤ dist (pts u) (pts v)

/-- Definitional unfolding of `IsGreedyExecution`. -/
theorem isGreedyExecution_def {M : Type*} [PseudoMetricSpace M] {n : ℕ} (pts : Fin n → M)
    (σ step : Equiv.Perm (Fin n)) :
    IsGreedyExecution pts σ step = ∀ (s : Fin n),
      GreedyAvailable (greedyPrefixGraph σ step s.1) (σ (step s)) (σ (cyclicSucc (step s))) s.1 ∧
        ∀ (u v : Fin n), GreedyAvailable (greedyPrefixGraph σ step s.1) u v s.1 →
          dist (pts (σ (step s))) (pts (σ (cyclicSucc (step s)))) ≤ dist (pts u) (pts v) := by
  rfl

/-- Characterization of `IsGreedyExecution`. -/
@[simp, grind =]
theorem isGreedyExecution_iff {M : Type*} [PseudoMetricSpace M] {n : ℕ} {pts : Fin n → M}
    {σ step : Equiv.Perm (Fin n)} :
    IsGreedyExecution pts σ step ↔ ∀ (s : Fin n),
      GreedyAvailable (greedyPrefixGraph σ step s.1) (σ (step s)) (σ (cyclicSucc (step s))) s.1 ∧
        ∀ (u v : Fin n), GreedyAvailable (greedyPrefixGraph σ step s.1) u v s.1 →
          dist (pts (σ (step s))) (pts (σ (cyclicSucc (step s)))) ≤ dist (pts u) (pts v) := by
  rfl

/-- Visit order `σ : Equiv.Perm (Fin n)` is a *Greedy tour* on `pts : Fin n → M` if its `n` tour
edges admit a greedy selection order `step : Equiv.Perm (Fin n)`. -/
def IsGreedyTour {M : Type*} [PseudoMetricSpace M] {n : ℕ} (pts : Fin n → M)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ step : Equiv.Perm (Fin n), IsGreedyExecution pts σ step

/-- Definitional unfolding of `IsGreedyTour`. -/
theorem isGreedyTour_def {M : Type*} [PseudoMetricSpace M] {n : ℕ} (pts : Fin n → M)
    (σ : Equiv.Perm (Fin n)) :
    IsGreedyTour pts σ = ∃ step : Equiv.Perm (Fin n), IsGreedyExecution pts σ step := by
  rfl

/-- Characterization of `IsGreedyTour`. -/
@[simp, grind =]
theorem isGreedyTour_iff {M : Type*} [PseudoMetricSpace M] {n : ℕ} {pts : Fin n → M}
    {σ : Equiv.Perm (Fin n)} :
    IsGreedyTour pts σ ↔ ∃ step : Equiv.Perm (Fin n), IsGreedyExecution pts σ step := by
  rfl

/-! ### 2. Property `(\star)` for Greedy Tours -/

private lemma reachable_imp_mem_of_adj_closed {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ ⦃x y : V⦄, x ∈ S → G.Adj x y → y ∈ S) {u v : V}
    (hu : u ∈ S) (hreach : G.Reachable u v) : v ∈ S := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hclosed hu hadj)

private def arcDist {n : ℕ} (i x : Fin n) : ℕ := (x.1 + n - (cyclicSucc i).1) % n

private lemma arcDist_lt {n : ℕ} (i x : Fin n) : arcDist i x < n :=
  Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt x.2)

private lemma arcDist_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : arcDist i i = n - 1 := by
  dsimp [arcDist]; rw [cyclicSucc_val]
  have hi := i.2
  by_cases hlt : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlt, show i.1 + n - (i.1 + 1) = n - 1 by omega,
      Nat.mod_eq_of_lt (by omega)]
  · rw [show i.1 + 1 = n by omega, Nat.mod_self, Nat.sub_zero,
      show i.1 + n = (n - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma arcDist_injective {n : ℕ} (i : Fin n) : Function.Injective (arcDist i) := by
  intro x y hxy
  have hc := (cyclicSucc i).2
  have hinv : ∀ z : Fin n, (arcDist i z + (cyclicSucc i).1) % n = z.1 := fun z ↦ by
    dsimp [arcDist]
    rw [Nat.mod_add_mod, show z.1 + n - (cyclicSucc i).1 + (cyclicSucc i).1 = z.1 + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt z.2]
  ext; rw [← hinv x, ← hinv y, hxy]

private lemma arcDist_cyclicSucc_of_ne {n : ℕ} (hn : 3 ≤ n) {i m : Fin n} (hmi : m ≠ i) :
    arcDist i (cyclicSucc m) = arcDist i m + 1 := by
  have hne : arcDist i m ≠ n - 1 := by
    rw [← arcDist_self hn i]; exact fun h ↦ hmi (arcDist_injective i h)
  have hlt1 : arcDist i m + 1 < n := by have := arcDist_lt i m; omega
  have hc := (cyclicSucc i).2
  dsimp [arcDist]
  rw [cyclicSucc_val,
    show (m.1 + 1) % n + n - (cyclicSucc i).1 = (m.1 + 1) % n + (n - (cyclicSucc i).1) by omega,
    Nat.mod_add_mod,
    show m.1 + 1 + (n - (cyclicSucc i).1) = (m.1 + n - (cyclicSucc i).1) + 1 by omega,
    ← Nat.mod_add_mod (m.1 + n - (cyclicSucc i).1) n 1]
  exact Nat.mod_eq_of_lt hlt1

private lemma step_ne_of_lt_symm {n : ℕ} (step : Equiv.Perm (Fin n)) {k m : Fin n}
    (hk : k.1 < (step.symm m).1) : step k ≠ m := fun h ↦ by
  have : step.symm m = k := by rw [← h, step.symm_apply_apply]
  omega

private lemma ncard_neighborSet_greedyPrefixGraph_le_one {n : ℕ} (σ step : Equiv.Perm (Fin n))
    (s : ℕ) {m : Fin n} (hm : s ≤ (step.symm m).1) :
    ((greedyPrefixGraph σ step s).neighborSet (σ m)).ncard ≤ 1 := by
  have hsub : (greedyPrefixGraph σ step s).neighborSet (σ m) ⊆
      {σ ((cyclicSuccEquiv n).symm m)} := by
    intro w hw
    rcases (greedyPrefixGraph_adj σ step s (σ m) w).mp hw with ⟨-, k, hk, ⟨h1, _⟩ | ⟨hw_eq, h2⟩⟩
    · exact (step_ne_of_lt_symm step (lt_of_lt_of_le hk hm) (σ.injective h1).symm).elim
    · rw [Set.mem_singleton_iff, hw_eq, ← (cyclicSuccEquiv n).symm_apply_apply (step k),
        cyclicSuccEquiv_apply, ← σ.injective h2]
  exact (Set.ncard_le_ncard hsub).trans (by simp)

private lemma star_property_of_step_lt {M : Type*} [PseudoMetricSpace M] {n : ℕ} (hn : 3 ≤ n)
    {pts : Fin n → M} {σ step : Equiv.Perm (Fin n)} (hexec : IsGreedyExecution pts σ step)
    {i j : Fin n} (hij : i ≠ j) (hlt : (step.symm i).1 < (step.symm j).1) :
    pts (σ j) ∉ Metric.ball (pts (σ i)) (dist (pts (σ i)) (pts (σ (cyclicSucc i)))) := by
  rw [Metric.mem_ball, dist_comm, not_lt]
  let si : Fin n := step.symm i
  have hmin := (hexec si).2 (σ i) (σ j)
  rw [step.apply_symm_apply i] at hmin
  refine hmin (greedyAvailable_iff.mpr ⟨σ.injective.ne hij, ?_,
    ncard_neighborSet_greedyPrefixGraph_le_one σ step si.1 le_rfl,
    ncard_neighborSet_greedyPrefixGraph_le_one σ step si.1 hlt.le, ?_⟩)
  · rintro ⟨-, k, hk, ⟨h1, _⟩ | ⟨h1, _⟩⟩
    · exact step_ne_of_lt_symm step hk (σ.injective h1).symm
    · exact step_ne_of_lt_symm step (hk.trans hlt) (σ.injective h1).symm
  · intro _ hreach
    let L : Set (Fin n) := {a : Fin n | arcDist i (σ.symm a) ≤ arcDist i j}
    have hi_notMem : σ i ∉ L := by
      simp only [L, Set.mem_ofPred_eq, σ.symm_apply_apply, arcDist_self hn i, not_le]
      have hne_dj : arcDist i j ≠ n - 1 := by
        rw [← arcDist_self hn i]; exact fun h ↦ hij (arcDist_injective i h).symm
      have := arcDist_lt i j; omega
    have hclosed : ∀ ⦃x y : Fin n⦄, x ∈ L → (greedyPrefixGraph σ step si.1).Adj x y → y ∈ L := by
      intro x y hx hadj
      rcases (greedyPrefixGraph_adj σ step si.1 x y).mp hadj with
        ⟨-, k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hki : step k ≠ i := step_ne_of_lt_symm step hk
        have hne_dk : arcDist i (step k) ≠ arcDist i j :=
          fun h ↦ step_ne_of_lt_symm step (hk.trans hlt) (arcDist_injective i h)
        simp only [L, Set.mem_ofPred_eq, σ.symm_apply_apply] at hx ⊢
        rw [arcDist_cyclicSucc_of_ne hn hki]; omega
      · have hki : step k ≠ i := step_ne_of_lt_symm step hk
        simp only [L, Set.mem_ofPred_eq, σ.symm_apply_apply] at hx ⊢
        rw [arcDist_cyclicSucc_of_ne hn hki] at hx; omega
    exact hi_notMem (reachable_imp_mem_of_adj_closed hclosed (by simp [L]) hreach.symm)

/-- Property `(\star)` for Greedy tours: for `3 ≤ n` and any distinct tour indices `i ≠ j`, either
`pts (σ j)` does not lie in the open ball around `pts (σ i)` of radius
`dist (pts (σ i)) (pts (σ (cyclicSucc i)))` or `pts (σ i)` does not lie in the open ball around
`pts (σ j)` of radius `dist (pts (σ j)) (pts (σ (cyclicSucc j)))`. -/
theorem IsGreedyTour.star_property {M : Type*} [PseudoMetricSpace M] {n : ℕ} (hn : 3 ≤ n)
    {pts : Fin n → M} {σ : Equiv.Perm (Fin n)} (hgr : IsGreedyTour pts σ) {i j : Fin n}
    (hij : i ≠ j) :
    pts (σ j) ∉ Metric.ball (pts (σ i)) (dist (pts (σ i)) (pts (σ (cyclicSucc i)))) ∨
      pts (σ i) ∉ Metric.ball (pts (σ j)) (dist (pts (σ j)) (pts (σ (cyclicSucc j)))) := by
  obtain ⟨step, hexec⟩ := isGreedyTour_iff.mp hgr
  rcases lt_or_gt_of_ne (fun h : (step.symm i).1 = (step.symm j).1 ↦
      hij (step.symm.injective (Fin.ext h))) with hlt | hgt
  · exact Or.inl (star_property_of_step_lt hn hexec hij hlt)
  · exact Or.inr (star_property_of_step_lt hn hexec hij.symm hgt)

/-! ### 3. Existence of Greedy Tours -/

private def pairPrefixGraph {n s : ℕ} (f : Fin s → Fin n × Fin n) (k : ℕ) :
    SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ t : Fin s, t.1 < k ∧ s(u, v) = s((f t).1, (f t).2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨t, ht, hp⟩ := h.2; ⟨t, ht, Sym2.eq_swap.trans hp⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma pairPrefixGraph_zero {n : ℕ} (f : Fin 0 → Fin n × Fin n) :
    pairPrefixGraph f 0 = ⊥ := by ext u v; simp [pairPrefixGraph]

private lemma pairPrefixGraph_snoc_of_le {n s : ℕ} (f : Fin s → Fin n × Fin n)
    (p : Fin n × Fin n) {k : ℕ} (hk : k ≤ s) :
    pairPrefixGraph (Fin.snoc f p) k = pairPrefixGraph f k := by
  ext u v
  simp only [pairPrefixGraph, and_congr_right_iff]
  refine fun _ ↦ ⟨fun ⟨t, htk, hp⟩ ↦ ?_, fun ⟨t₀, ht₀, hp⟩ ↦ ?_⟩
  · let t₀ : Fin s := ⟨t.1, lt_of_lt_of_le htk hk⟩
    have ht_eq : t = t₀.castSucc := rfl
    rw [ht_eq, Fin.snoc_castSucc] at hp; exact ⟨t₀, htk, hp⟩
  · exact ⟨t₀.castSucc, by simpa only [Fin.val_castSucc] using ht₀,
      by simpa only [Fin.snoc_castSucc] using hp⟩

private lemma pairPrefixGraph_snoc_self {n s : ℕ} (f : Fin s → Fin n × Fin n) (p : Fin n × Fin n) :
    pairPrefixGraph (Fin.snoc f p) (s + 1) = pairPrefixGraph f s ⊔ SimpleGraph.edge p.1 p.2 := by
  ext u v
  simp only [pairPrefixGraph, SimpleGraph.sup_adj, SimpleGraph.adj_edge]
  refine ⟨fun ⟨huv, t, _, hp⟩ ↦ ?_, ?_⟩
  · induction t using Fin.lastCases with
    | last => simp only [Fin.snoc_last] at hp; exact Or.inr ⟨hp.symm, huv⟩
    | cast t₀ => simp only [Fin.snoc_castSucc] at hp; exact Or.inl ⟨huv, t₀, t₀.2, hp⟩
  · rintro (⟨huv, t₀, _, hp⟩ | ⟨hp, huv⟩)
    · exact ⟨huv, t₀.castSucc, by simp, by simpa only [Fin.snoc_castSucc] using hp⟩
    · exact ⟨huv, Fin.last s, by simp, by simpa only [Fin.snoc_last] using hp.symm⟩

private lemma exists_leaf_in_component {n : ℕ} {G : SimpleGraph (Fin n)} (hacyc : G.IsAcyclic)
    (c : G.ConnectedComponent) : ∃ u : Fin n, u ∈ c ∧ (G.neighborSet u).ncard ≤ 1 := by
  classical
  have htree : c.toSimpleGraph.IsTree := hacyc.isTree_connectedComponent c
  by_cases hsub : Subsingleton c
  · refine ⟨c.out, c.out_eq, ?_⟩
    have hempty : G.neighborSet c.out = ∅ := by
      ext w; simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hadj
      have heq : (⟨w, c.mem_supp_of_adj_mem_supp c.out_eq hadj⟩ : c) = ⟨c.out, c.out_eq⟩ :=
        hsub.elim _ _
      exact G.ne_of_adj hadj (congrArg Subtype.val heq).symm
    simp [hempty]
  · have : Nontrivial c := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨u, hdeg⟩ := htree.exists_vert_degree_one_of_nontrivial
    have himg : Subtype.val '' (c.toSimpleGraph.neighborSet u) = G.neighborSet u.1 := by
      ext w; simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
      exact ⟨fun ⟨⟨x, hx⟩, hadj, hxw⟩ ↦ hxw ▸ (c.toSimpleGraph_adj u.2 hx).mp hadj,
        fun hadj ↦ ⟨⟨w, c.mem_supp_of_adj_mem_supp u.2 hadj⟩,
          (c.toSimpleGraph_adj u.2 _).mpr hadj, rfl⟩⟩
    refine ⟨u.1, u.2, ?_⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective,
      ncard_neighborSet_eq_degree c.toSimpleGraph u, hdeg]

private lemma exists_greedyAvailable_of_lt {n s : ℕ} (hs : s + 1 < n) {G : SimpleGraph (Fin n)}
    (hacyc : G.IsAcyclic) (hcard : G.edgeSet.ncard = s) :
    ∃ u v : Fin n, GreedyAvailable G u v s := by
  have hsum := hacyc.ncard_edgeSet_add_card_connectedComponent
  rw [hcard, Nat.card_fin] at hsum
  have : Nontrivial G.ConnectedComponent := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c₁, c₂, hc_ne⟩ := exists_pair_ne G.ConnectedComponent
  obtain ⟨u, hu_mem, hdu⟩ := exists_leaf_in_component hacyc c₁
  obtain ⟨v, hv_mem, hdv⟩ := exists_leaf_in_component hacyc c₂
  have hnreach : ¬ G.Reachable u v := fun hreach ↦ by
    have heq := SimpleGraph.ConnectedComponent.eq.mpr hreach
    rw [(SimpleGraph.ConnectedComponent.mem_supp_iff c₁ u).mp hu_mem,
      (SimpleGraph.ConnectedComponent.mem_supp_iff c₂ v).mp hv_mem] at heq
    exact hc_ne heq
  exact ⟨u, v, greedyAvailable_iff.mpr ⟨fun h ↦ hnreach (h ▸ SimpleGraph.Reachable.refl u),
    fun hadj ↦ hnreach hadj.reachable, hdu, hdv, fun _ ↦ hnreach⟩⟩

private lemma exists_min_greedyAvailable {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (pts : Fin n → M) {G : SimpleGraph (Fin n)} {s : ℕ}
    (hne : ∃ u v : Fin n, GreedyAvailable G u v s) :
    ∃ p : Fin n × Fin n, GreedyAvailable G p.1 p.2 s ∧
      ∀ u v : Fin n, GreedyAvailable G u v s → dist (pts p.1) (pts p.2) ≤ dist (pts u) (pts v) := by
  classical
  obtain ⟨u₀, v₀, huv₀⟩ := hne
  let avail : Finset (Fin n × Fin n) := Finset.univ.filter fun q ↦ GreedyAvailable G q.1 q.2 s
  obtain ⟨p, hp_mem, hp_min⟩ := avail.exists_min_image (fun q ↦ dist (pts q.1) (pts q.2))
    ⟨(u₀, v₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv₀⟩⟩
  exact ⟨p, (Finset.mem_filter.mp hp_mem).2, fun u v huv ↦
    hp_min (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)⟩

private lemma ncard_edgeSet_sup_edge {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (G ⊔ SimpleGraph.edge u v).edgeSet.ncard = G.edgeSet.ncard + 1 := by
  have hset : (G ⊔ SimpleGraph.edge u v).edgeSet = insert s(u, v) G.edgeSet := by
    rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge_of_ne hne, Set.union_singleton]
  have hnotMem : s(u, v) ∉ G.edgeSet := by rwa [SimpleGraph.mem_edgeSet]
  rw [hset, Set.ncard_insert_of_notMem hnotMem]

private lemma ncard_neighborSet_sup_edge_left {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hdu : (G.neighborSet u).ncard ≤ 1) :
    ((G ⊔ SimpleGraph.edge u v).neighborSet u).ncard ≤ 2 := by
  have hsub : (G ⊔ SimpleGraph.edge u v).neighborSet u ⊆ insert v (G.neighborSet u) := by
    intro x hx
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hx
    rcases hx with hx | ⟨⟨_, hxv⟩ | ⟨_, hxu⟩, hne⟩
    · exact Set.mem_insert_of_mem v hx
    · rw [hxv]; exact Set.mem_insert v _
    · exact (hne hxu.symm).elim
  exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_insert_le v _).trans (by omega))

private lemma ncard_neighborSet_sup_edge_le_two {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hdeg : ∀ w : Fin n, (G.neighborSet w).ncard ≤ 2)
    (hdu : (G.neighborSet u).ncard ≤ 1) (hdv : (G.neighborSet v).ncard ≤ 1) (w : Fin n) :
    ((G ⊔ SimpleGraph.edge u v).neighborSet w).ncard ≤ 2 := by
  by_cases hwu : w = u
  · subst hwu; exact ncard_neighborSet_sup_edge_left hdu
  · by_cases hwv : w = v
    · subst hwv; rw [SimpleGraph.edge_comm]; exact ncard_neighborSet_sup_edge_left hdv
    · have heq : (G ⊔ SimpleGraph.edge u v).neighborSet w = G.neighborSet w := by
        ext x; simp only [SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
        refine ⟨fun hx ↦ ?_, Or.inl⟩
        rcases hx with hx | ⟨⟨hw1, _⟩ | ⟨hw2, _⟩, _⟩
        · exact hx
        · exact (hwu hw1).elim
        · exact (hwv hw2).elim
      rw [heq]; exact hdeg w

private lemma exists_greedy_forest {M : Type*} [PseudoMetricSpace M] {n : ℕ} (pts : Fin n → M) :
    ∀ s : ℕ, s ≤ n - 1 → ∃ f : Fin s → Fin n × Fin n,
      (pairPrefixGraph f s).IsAcyclic ∧ (pairPrefixGraph f s).edgeSet.ncard = s ∧
        (∀ w : Fin n, ((pairPrefixGraph f s).neighborSet w).ncard ≤ 2) ∧
        ∀ t : Fin s, GreedyAvailable (pairPrefixGraph f t.1) (f t).1 (f t).2 t.1 ∧
          ∀ u v : Fin n, GreedyAvailable (pairPrefixGraph f t.1) u v t.1 →
            dist (pts (f t).1) (pts (f t).2) ≤ dist (pts u) (pts v) := by
  intro s
  induction s with
  | zero =>
    intro _; refine ⟨Fin.elim0, ?_, ?_, ?_, fun t ↦ t.elim0⟩ <;> simp [pairPrefixGraph_zero]
  | succ s ih =>
    intro hs
    have hs_lt : s + 1 < n := by omega
    obtain ⟨f, hacyc, hcard, hdeg, hsteps⟩ := ih (by omega)
    obtain ⟨p, hp_avail, hp_min⟩ :=
      exists_min_greedyAvailable pts (exists_greedyAvailable_of_lt hs_lt hacyc hcard)
    rcases greedyAvailable_iff.mp hp_avail with ⟨hne, hnadj, hdp1, hdp2, hnreach_imp⟩
    let f' : Fin (s + 1) → Fin n × Fin n := Fin.snoc f p
    have hf'_top := pairPrefixGraph_snoc_self f p
    refine ⟨f', ?_, ?_, ?_, ?_⟩
    · rw [hf'_top]; exact hacyc.sup_edge_of_not_reachable (hnreach_imp hs_lt)
    · rw [hf'_top, ncard_edgeSet_sup_edge hne hnadj, hcard]
    · intro w; rw [hf'_top]; exact ncard_neighborSet_sup_edge_le_two hdeg hdp1 hdp2 w
    · intro t
      induction t using Fin.lastCases with
      | last =>
        rw [pairPrefixGraph_snoc_of_le f p (by simp)]
        simpa only [f', Fin.snoc_last, Fin.val_last] using ⟨hp_avail, hp_min⟩
      | cast t₀ =>
        rw [pairPrefixGraph_snoc_of_le f p (by simp [t₀.2.le])]
        simpa only [f', Fin.snoc_castSucc, Fin.val_castSucc] using hsteps t₀

private lemma exists_greedyAvailable_last {n : ℕ} (hn : 3 ≤ n) {G : SimpleGraph (Fin n)}
    (htree : G.IsTree) : ∃ u v : Fin n, GreedyAvailable G u v (n - 1) := by
  classical
  have : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega)⟩
  obtain ⟨u, v, hne, hdu_deg, hdv_deg⟩ := htree.exists_ne_and_degree_eq_one
  have hdu : (G.neighborSet u).ncard ≤ 1 := by rw [ncard_neighborSet_eq_degree G u, hdu_deg]
  have hdv : (G.neighborSet v).ncard ≤ 1 := by rw [ncard_neighborSet_eq_degree G v, hdv_deg]
  have hdu' := hdu; rw [Set.ncard_le_one] at hdu'
  have hdv' := hdv; rw [Set.ncard_le_one] at hdv'
  have hnadj : ¬ G.Adj u v := fun hadj ↦ by
    let S : Set (Fin n) := {u, v}
    have hclosed : ∀ ⦃x y : Fin n⦄, x ∈ S → G.Adj x y → y ∈ S := by
      rintro x y (rfl | rfl) hxy
      · exact Or.inr (hdu' y hxy v hadj)
      · exact Or.inl (hdv' y hxy u hadj.symm)
    have huniv : (Set.univ : Set (Fin n)) ⊆ S := fun w _ ↦
      reachable_imp_mem_of_adj_closed hclosed (Or.inl rfl) (htree.connected u w)
    have hcard_univ : (Set.univ : Set (Fin n)).ncard = n := by simp
    have hcard_S : S.ncard ≤ 2 := (Set.ncard_insert_le u {v}).trans (by simp)
    have := Set.ncard_le_ncard huniv; omega
  exact ⟨u, v, greedyAvailable_iff.mpr ⟨hne, hnadj, hdu, hdv, fun _ ↦ by omega⟩⟩

private lemma exists_two_adj_mem_support_of_isPath {V : Type*} {G : SimpleGraph V}
    {a b w : V} {p : G.Walk a b} (hp : p.IsPath) (hw : w ∈ p.support)
    (hwa : w ≠ a) (hwb : w ≠ b) :
    ∃ y₁ y₂ : V, y₁ ≠ y₂ ∧ y₁ ∈ p.support ∧ y₂ ∈ p.support ∧ G.Adj w y₁ ∧ G.Adj w y₂ := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact (hwa hw).elim
  | @cons u c b hadj q ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hwq
    · exact (hwa rfl).elim
    · by_cases hwc : w = c
      · subst hwc
        cases q with
        | nil => exact (hwb rfl).elim
        | @cons _ d _ hadj2 r =>
          have hnodup := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
          have hud : u ≠ d := fun h ↦ hnodup.1 (Or.inr (h ▸ r.start_mem_support))
          exact ⟨u, d, hud, by simp, by simp [r.start_mem_support], hadj.symm, hadj2⟩
      · obtain ⟨y₁, y₂, hne, hy₁, hy₂, ha₁, ha₂⟩ := ih hp.of_cons hwq hwc hwb
        exact ⟨y₁, y₂, hne, List.mem_cons_of_mem u hy₁, List.mem_cons_of_mem u hy₂, ha₁, ha₂⟩

private lemma adj_mem_support_of_end_le_one {n : ℕ} {G : SimpleGraph (Fin n)}
    {a b : Fin n} (hab : a ≠ b) (hda : (G.neighborSet a).ncard ≤ 1)
    {p : G.Walk a b} {z : Fin n} (hadj : G.Adj a z) : z ∈ p.support := by
  cases p with
  | nil => exact (hab rfl).elim
  | @cons _ c _ hadj0 _ =>
    rw [Set.ncard_le_one] at hda
    have hzc : z = c := hda z hadj c hadj0; subst hzc; simp

private lemma mem_support_of_tree_path {n : ℕ} {G : SimpleGraph (Fin n)} (htree : G.IsTree)
    (hdeg : ∀ w : Fin n, (G.neighborSet w).ncard ≤ 2) {a b : Fin n} (hab : a ≠ b)
    (hda : (G.neighborSet a).ncard ≤ 1) (hdb : (G.neighborSet b).ncard ≤ 1)
    {p : G.Walk a b} (hp : p.IsPath) (x : Fin n) : x ∈ p.support := by
  let S : Set (Fin n) := {w : Fin n | w ∈ p.support}
  have hclosed : ∀ ⦃w z : Fin n⦄, w ∈ S → G.Adj w z → z ∈ S := by
    intro w z hw hadj; change z ∈ p.support
    by_cases hwa : w = a
    · subst hwa; exact adj_mem_support_of_end_le_one hab hda hadj
    · by_cases hwb : w = b
      · subst hwb
        have hrev := adj_mem_support_of_end_le_one hab.symm hdb (p := p.reverse) hadj
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hrev
      · obtain ⟨y₁, y₂, hne, hy₁, hy₂, ha₁, ha₂⟩ :=
          exists_two_adj_mem_support_of_isPath hp hw hwa hwb
        by_cases hzy : z ∈ ({y₁, y₂} : Set (Fin n))
        · rcases hzy with rfl | rfl <;> assumption
        · exfalso
          have hsub : insert z ({y₁, y₂} : Set (Fin n)) ⊆ G.neighborSet w := by
            rintro t (rfl | rfl | rfl) <;> assumption
          have hcard3 : (insert z ({y₁, y₂} : Set (Fin n))).ncard = 3 := by
            rw [Set.ncard_insert_of_notMem hzy, Set.ncard_pair hne]
          have := (Set.ncard_le_ncard hsub).trans (hdeg w); omega
  exact reachable_imp_mem_of_adj_closed hclosed p.start_mem_support (htree.connected a x)

private lemma tourEdge_injective {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun i : Fin n ↦ s(σ i, σ (cyclicSucc i))) := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact σ.injective h1
  · exfalso
    have hj_eq : cyclicSucc (cyclicSucc j) = j := by rw [← σ.injective h1]; exact σ.injective h2
    have hval := congrArg Fin.val hj_eq
    simp only [cyclicSucc_val] at hval; rw [Nat.mod_add_mod] at hval
    have hj2 := j.2
    by_cases hlt : j.1 + 2 < n
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · rw [show j.1 + 1 + 1 = (j.1 + 2 - n) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega

/-- Existence of a Greedy tour on any configuration `pts : Fin n → M` of `n ≥ 3` points in a
pseudometric space. -/
theorem exists_isGreedyTour {M : Type*} [PseudoMetricSpace M] {n : ℕ} (hn : 3 ≤ n)
    (pts : Fin n → M) : ∃ σ : Equiv.Perm (Fin n), IsGreedyTour pts σ := by
  classical
  obtain ⟨f, hacyc, hcard, hdeg, hsteps⟩ := exists_greedy_forest pts (n - 1) le_rfl
  let G := pairPrefixGraph f (n - 1)
  have htree : G.IsTree := by
    rw [SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card, Nat.card_fin]
    exact ⟨hacyc, by dsimp [G]; omega⟩
  obtain ⟨pLast, hpLast_avail, hpLast_min⟩ :=
    exists_min_greedyAvailable pts (exists_greedyAvailable_last hn htree)
  rcases greedyAvailable_iff.mp hpLast_avail with ⟨hne_last, hnadj_last, hdu_last, hdv_last, -⟩
  obtain ⟨p, hp_path, -⟩ := htree.existsUnique_path pLast.2 pLast.1
  have hp_supp_len : p.support.length = n := by
    have hp_univ : p.support.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦
      List.mem_toFinset.mpr
        (mem_support_of_tree_path htree hdeg hne_last.symm hdv_last hdu_last hp_path x)
    rw [← List.toFinset_card_of_nodup hp_path.support_nodup, hp_univ,
      Finset.card_univ, Fintype.card_fin]
  have hp_len : p.length = n - 1 := by have := p.length_support; omega
  let σ₀ : Fin n → Fin n := fun i ↦ p.getVert i.1
  have hσ₀_inj : Function.Injective σ₀ := fun i j hij ↦ by
    let i' : Fin p.support.length := i.cast hp_supp_len.symm
    let j' : Fin p.support.length := j.cast hp_supp_len.symm
    change (p.getVert ∘ Fin.val) i' = (p.getVert ∘ Fin.val) j' at hij
    rw [congrFun p.getVert_comp_val_eq_get_support i',
      congrFun p.getVert_comp_val_eq_get_support j'] at hij
    exact Fin.ext (congrArg (·.1) ((p.isPath_iff_injective_get_support.mp hp_path) hij))
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σ₀ hσ₀_inj.bijective_of_finite
  have hσ_apply : ∀ i : Fin n, σ i = p.getVert i.1 := fun _ ↦ rfl
  let tourEdge : Fin n → Sym2 (Fin n) := fun i ↦ s(σ i, σ (cyclicSucc i))
  let pathIdx : Fin (n - 1) → Fin n := fun i ↦ ⟨i.1, by omega⟩
  have hpathIdx_inj : Function.Injective pathIdx := fun a b h ↦ Fin.ext (congrArg (·.1) h)
  let pathImgs : Finset (Sym2 (Fin n)) := Finset.univ.image (tourEdge ∘ pathIdx)
  have hpathImgs_eq : pathImgs = G.edgeFinset := by
    refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) ?_
    · rcases Finset.mem_image.mp he with ⟨i, -, rfl⟩
      rw [SimpleGraph.mem_edgeFinset]; dsimp [tourEdge, pathIdx]; rw [SimpleGraph.mem_edgeSet]
      have hi_lt : (⟨i.1, by omega⟩ : Fin n).1 + 1 < n := by dsimp; omega
      rw [cyclicSucc_of_lt hi_lt, hσ_apply, hσ_apply]
      exact p.adj_getVert_succ (by omega)
    · have hcard_G : G.edgeFinset.card = n - 1 := by
        rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]; exact hcard
      rw [hcard_G, Finset.card_image_of_injective _ ((tourEdge_injective hn σ).comp hpathIdx_inj),
        Finset.card_univ, Fintype.card_fin]
  let fAll : Fin n → Fin n × Fin n := fun k ↦ if hk : k.1 < n - 1 then f ⟨k.1, hk⟩ else pLast
  let chosenEdge : Fin n → Sym2 (Fin n) := fun k ↦ s((fAll k).1, (fAll k).2)
  have hchosen_in_G : ∀ t : Fin (n - 1), s((f t).1, (f t).2) ∈ G.edgeFinset := fun t ↦ by
    have ht_avail := greedyAvailable_iff.mp (hsteps t).1
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact ⟨ht_avail.1, t, t.2, rfl⟩
  have hnot_last : ∀ t : Fin (n - 1), s((f t).1, (f t).2) ≠ s(pLast.1, pLast.2) :=
    fun t heq ↦ hnadj_last (by
      have hmem := hchosen_in_G t
      rwa [heq, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem)
  have hchosen_inj : Function.Injective chosenEdge := by
    intro k₁ k₂ hk; dsimp [chosenEdge, fAll] at hk
    by_cases hk₁ : k₁.1 < n - 1 <;> by_cases hk₂ : k₂.1 < n - 1 <;>
      simp only [hk₁, hk₂, ↓reduceDIte] at hk
    · by_contra hne_k
      rcases lt_or_gt_of_ne (fun h : k₁.1 = k₂.1 ↦ hne_k (Fin.ext h)) with hlt | hgt
      · have hav := greedyAvailable_iff.mp (hsteps ⟨k₂.1, hk₂⟩).1
        exact hav.2.1 ⟨hav.1, ⟨k₁.1, hk₁⟩, hlt, hk.symm⟩
      · have hav := greedyAvailable_iff.mp (hsteps ⟨k₁.1, hk₁⟩).1
        exact hav.2.1 ⟨hav.1, ⟨k₂.1, hk₂⟩, hgt, hk⟩
    · exact (hnot_last ⟨k₁.1, hk₁⟩ hk).elim
    · exact (hnot_last ⟨k₂.1, hk₂⟩ hk.symm).elim
    · ext; omega
  have hchosen_mem_range : ∀ k : Fin n, ∃ i : Fin n, tourEdge i = chosenEdge k := fun k ↦ by
    dsimp [chosenEdge, fAll]
    by_cases hk : k.1 < n - 1
    · simp only [hk, ↓reduceDIte]
      rcases Finset.mem_image.mp (hpathImgs_eq.symm ▸ hchosen_in_G ⟨k.1, hk⟩) with ⟨i, -, hi⟩
      exact ⟨pathIdx i, hi⟩
    · simp only [hk, ↓reduceDIte]
      refine ⟨⟨n - 1, by omega⟩, ?_⟩
      dsimp [tourEdge]
      have hcyc_last : cyclicSucc (⟨n - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := by
        ext; simp only [cyclicSucc_val]; rw [show n - 1 + 1 = n by omega, Nat.mod_self]
      rw [hcyc_last, hσ_apply, hσ_apply, p.getVert_zero,
        show (⟨n - 1, by omega⟩ : Fin n).1 = p.length by dsimp; omega,
        p.getVert_length, Sym2.eq_swap]
  let step₀ : Fin n → Fin n := fun k ↦ (hchosen_mem_range k).choose
  have hstep₀_spec : ∀ k : Fin n, tourEdge (step₀ k) = chosenEdge k :=
    fun k ↦ (hchosen_mem_range k).choose_spec
  have hstep₀_inj : Function.Injective step₀ := fun k₁ k₂ h ↦
    hchosen_inj ((hstep₀_spec k₁).symm.trans ((congrArg tourEdge h).trans (hstep₀_spec k₂)))
  let step : Equiv.Perm (Fin n) := Equiv.ofBijective step₀ hstep₀_inj.bijective_of_finite
  have hprefix_eq : ∀ s : Fin n, greedyPrefixGraph σ step s.1 = pairPrefixGraph f s.1 := by
    intro s; ext u v
    simp only [greedyPrefixGraph_adj, pairPrefixGraph, and_congr_right_iff]
    intro _
    have pair_iff : ∀ a b : Fin n, (u = a ∧ v = b ∨ v = a ∧ u = b) ↔ s(u, v) = s(a, b) :=
      fun a b ↦ by rw [Sym2.eq_iff]; tauto
    constructor
    · rintro ⟨k, hk, hp⟩
      have hk_lt : k.1 < n - 1 := by omega
      have hspec : tourEdge (step k) = chosenEdge k := hstep₀_spec k
      dsimp [tourEdge, chosenEdge, fAll] at hspec; simp only [hk_lt, ↓reduceDIte] at hspec
      exact ⟨⟨k.1, hk_lt⟩, hk, ((pair_iff _ _).mp hp).trans hspec⟩
    · rintro ⟨t, ht, hp⟩
      let k : Fin n := ⟨t.1, by omega⟩
      have hk_lt : k.1 < n - 1 := t.2
      have hspec : tourEdge (step k) = chosenEdge k := hstep₀_spec k
      dsimp [tourEdge, chosenEdge, fAll] at hspec; simp only [hk_lt, ↓reduceDIte] at hspec
      exact ⟨k, ht, (pair_iff _ _).mpr (hp.trans hspec.symm)⟩
  refine ⟨σ, isGreedyTour_iff.mpr ⟨step, isGreedyExecution_iff.mpr fun s ↦ ?_⟩⟩
  rw [hprefix_eq s]
  have hs_avail_min : GreedyAvailable (pairPrefixGraph f s.1) (fAll s).1 (fAll s).2 s.1 ∧
      ∀ u v : Fin n, GreedyAvailable (pairPrefixGraph f s.1) u v s.1 →
        dist (pts (fAll s).1) (pts (fAll s).2) ≤ dist (pts u) (pts v) := by
    by_cases hs_lt : s.1 < n - 1
    · simpa only [fAll, hs_lt, ↓reduceDIte] using hsteps ⟨s.1, hs_lt⟩
    · have hs_eq : s.1 = n - 1 := by omega
      simp only [fAll, hs_lt, ↓reduceDIte]; rw [hs_eq]; exact ⟨hpLast_avail, hpLast_min⟩
  have hs_sym2 : s(σ (step s), σ (cyclicSucc (step s))) = s((fAll s).1, (fAll s).2) :=
    hstep₀_spec s
  rcases Sym2.eq_iff.mp hs_sym2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact hs_avail_min
  · rw [h1, h2, dist_comm]; exact ⟨hs_avail_min.1.symm, hs_avail_min.2⟩

end Papers.arxiv_2310_03222

end
