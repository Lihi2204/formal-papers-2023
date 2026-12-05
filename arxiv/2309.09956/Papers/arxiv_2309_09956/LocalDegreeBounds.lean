module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, Mehdi Mhalla, Simon
   Perdrix, "Small k-pairable states", arXiv:2309.09956, https://arxiv.org/abs/2309.09956.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09956.LocalComplementation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local sets, local minimum degree, and vertex-minor universality bounds

Formalizes local sets, the Perdrix (2006) local minimum degree characterization, the
Cattaneo–Perdrix (2015) vertex-cover bound, and both upper bounds on `k`-vertex-minor universality
from Nathan Claudet, Mehdi Mhalla, and Simon Perdrix, *Small $k$-pairable states*
(`arXiv:2309.09956`, Sections 3 and 5).

## Main definitions

* `Papers.arxiv_2309_09956.oddNeighborhood`: `Odd_G(D) = {v ∈ V | |N_G(v) ∩ D| is odd}`.
* `Papers.arxiv_2309_09956.localSet`: `D ∪ Odd_G(D)`.
* `Papers.arxiv_2309_09956.IsLocalSet`: nonempty local sets of `G`.
* `Papers.arxiv_2309_09956.minDegree`, `Papers.arxiv_2309_09956.localMinDegree`:
  `δ(G)` and `δ_loc(G) = min_{H ≡_LC G} δ(H)`.

## Main results

* `Papers.arxiv_2309_09956.isLocalSet_localComplement_iff`: local sets are invariant under local
  complementation (`main.tex:516`).
* `Papers.arxiv_2309_09956.exists_isLocalSet_card_eq_localMinDegree_succ` and
  `Papers.arxiv_2309_09956.localMinDegree_succ_le_card_of_isLocalSet`: minimum nonempty local
  set size equals `δ_loc(G) + 1` (`main.tex:251, 261`).
* `Papers.arxiv_2309_09956.two_mul_localMinDegree_le_vertexCoverNum_add_logb`:
  `2 * δ_loc(G) ≤ τ(G) + log₂(τ(G))` for `τ(G) ≠ 1` (`main.tex:279`).
* `Papers.arxiv_2309_09956.lt_localMinDegree_add_two_of_isVertexMinorUniversal`:
  Proposition 6 (`prop:deltaloc_vmu`, `main.tex:503-512`), `k < δ_loc(G) + 2`.
* `Papers.arxiv_2309_09956.localMinDegree_k3_eq_one` and
  `Papers.arxiv_2309_09956.localMinDegree_k3_ne_two`: `δ_loc(K₃) = 1` (resolving Table 1,
  `main.tex:539`).
-/

public section

namespace Papers.arxiv_2309_09956

open SimpleGraph Finset

section LocalSetsAndDeltaLoc

variable {V : Type*} [Fintype V]

/-- The odd neighborhood `Odd_G(D) = {v ∈ V | |N_G(v) ∩ D| is odd}` (`main.tex:260`). -/
noncomputable def oddNeighborhood (G : SimpleGraph V) (D : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => Odd (D.filter (G.Adj v)).card

/-- Membership in `oddNeighborhood G D` characterized via `Set.ncard`. -/
theorem mem_oddNeighborhood_iff (G : SimpleGraph V) (D : Finset V) (v : V) :
    v ∈ oddNeighborhood G D ↔ Odd ((D : Set V) ∩ G.neighborSet v).ncard := by
  classical
  simp only [oddNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard : (D.filter (G.Adj v)).card = ((D : Set V) ∩ G.neighborSet v).ncard := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborSet]
  rw [hcard]

/-- Internal helper equating `(D.filter (G.Adj v)).card` with `ncard` for decidable adjacency. -/
private theorem mem_oddNeighborhood_iff_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) (v : V) :
    v ∈ oddNeighborhood G D ↔ Odd (D.filter (G.Adj v)).card := by
  rw [mem_oddNeighborhood_iff]
  have hcard : (D.filter (G.Adj v)).card = ((D : Set V) ∩ G.neighborSet v).ncard := by
    classical
    rw [Set.ncard_eq_toFinset_card']
    congr 1; ext w; simp [SimpleGraph.mem_neighborSet]
  rw [hcard]

/-- The local set `L_G(D) = D ∪ Odd_G(D)` associated to `D ⊆ V` (`main.tex:261`). -/
noncomputable def localSet (G : SimpleGraph V) (D : Finset V) : Finset V := by
  classical
  exact D ∪ oddNeighborhood G D

/-- Every subset `D` is contained in its local set `localSet G D`. -/
theorem subset_localSet (G : SimpleGraph V) (D : Finset V) : D ⊆ localSet G D := by
  classical
  exact Finset.subset_union_left

/-- Membership in `localSet G D` is equivalent to membership in `D` or `oddNeighborhood G D`. -/
theorem mem_localSet_iff (G : SimpleGraph V) (D : Finset V) (v : V) :
    v ∈ localSet G D ↔ v ∈ D ∨ v ∈ oddNeighborhood G D := by
  classical
  simp [localSet]

/-- A nonempty local set of `G` is a subset of the form `D ∪ Odd_G(D)` with `D ≠ ∅`
(`main.tex:261`). -/
def IsLocalSet (G : SimpleGraph V) (L : Finset V) : Prop :=
  ∃ D : Finset V, D.Nonempty ∧ localSet G D = L

theorem isLocalSet_iff (G : SimpleGraph V) (L : Finset V) :
    IsLocalSet G L ↔ ∃ D : Finset V, D.Nonempty ∧ localSet G D = L := by rfl

/-- Every local set is nonempty. -/
theorem IsLocalSet.nonempty {G : SimpleGraph V} {L : Finset V} (h : IsLocalSet G L) :
    L.Nonempty := by
  classical
  rcases h with ⟨D, ⟨u, hu⟩, rfl⟩
  exact ⟨u, Finset.mem_union_left _ hu⟩

/-- Membership in `localSet G {v}` is equivalent to `w = v ∨ G.Adj v w`. -/
theorem mem_localSet_singleton (G : SimpleGraph V) (v w : V) :
    w ∈ localSet G {v} ↔ w = v ∨ G.Adj v w := by
  classical
  simp only [localSet, Finset.mem_union, Finset.mem_singleton, mem_oddNeighborhood_iff_filter]
  have hodd : Odd (({v} : Finset V).filter (G.Adj w)).card ↔ G.Adj v w := by
    by_cases hadj : G.Adj w v
    · have hcard : (({v} : Finset V).filter (G.Adj w)).card = 1 := by
        simp only [Finset.filter_singleton, hadj, ↓reduceIte, Finset.card_singleton]
      rw [hcard]
      exact ⟨fun _ => (G.adj_comm _ _).mp hadj, fun _ => odd_one⟩
    · have hcard : (({v} : Finset V).filter (G.Adj w)).card = 0 := by
        simp only [Finset.filter_singleton, hadj, ↓reduceIte, Finset.card_empty]
      rw [hcard]
      exact ⟨fun h => absurd h Nat.not_odd_zero, fun h => absurd ((G.adj_comm _ _).mp h) hadj⟩
  rw [hodd]

/-- Cardinality of `localSet G {v}` equals `deg_G(v) + 1`. -/
theorem card_localSet_singleton (G : SimpleGraph V) (v : V) :
    (localSet G {v}).card = (G.neighborSet v).ncard + 1 := by
  classical
  have hEq : localSet G {v} = insert v (G.neighborFinset v) := by
    ext w
    rw [mem_localSet_singleton, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
  rw [hEq, Finset.card_insert_of_notMem (by simp), SimpleGraph.neighborFinset,
    Set.ncard_eq_toFinset_card']

/-- Key parity formula for `Odd_{G ⋆ u}(D)` at a vertex `v ∈ N_G(u)`. -/
private theorem odd_card_filter_localComplement_of_adj (G : SimpleGraph V)
    (D : Finset V) {u v : V} (huv : G.Adj u v) :
    v ∈ oddNeighborhood (localComplement G u) D ↔
      ¬ (v ∈ oddNeighborhood G D ↔ ¬ (u ∈ oddNeighborhood G D ↔ v ∈ D)) := by
  classical
  rw [mem_oddNeighborhood_iff_filter, mem_oddNeighborhood_iff_filter,
    mem_oddNeighborhood_iff_filter]
  let A := D.filter (G.Adj v)
  let B := (D.filter (G.Adj u)).erase v
  have hfilter : D.filter ((localComplement G u).Adj v) = symmDiff A B := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_erase, localComplement_adj,
      A, B]
    by_cases hwD : w ∈ D
    · simp only [hwD, true_and]
      by_cases hvw : v = w
      · subst hvw; simp
      · have hne : w ≠ v := Ne.symm hvw
        simp only [hvw, ne_eq, not_false_eq_true, true_and, hne, huv]
        by_cases h1 : G.Adj v w <;> by_cases h2 : G.Adj u w <;> simp [h1, h2]
    · simp [hwD]
  rw [hfilter]
  have hsd : Odd (symmDiff A B).card ↔ ¬ (Odd A.card ↔ Odd B.card) := by
    have hcard : (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
      have h1 := Finset.card_sdiff_add_card_inter A B
      have h2 := Finset.card_sdiff_add_card_inter B A
      have h3 : (symmDiff A B).card = (A \ B).card + (B \ A).card := by
        rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
      rw [Finset.inter_comm B A] at h2
      omega
    have heq : Odd (symmDiff A B).card ↔ Odd (A.card + B.card) := by
      rw [← hcard, Nat.odd_add]; simp
    rw [heq, Nat.odd_add, ← Nat.not_odd_iff_even]
    by_cases ha : Odd A.card <;> by_cases hb : Odd B.card <;> simp [ha, hb]
  rw [hsd]
  have hB : Odd B.card ↔ ¬ (Odd (D.filter (G.Adj u)).card ↔ v ∈ D) := by
    by_cases hvD : v ∈ D
    · have hvmem : v ∈ D.filter (G.Adj u) := Finset.mem_filter.mpr ⟨hvD, huv⟩
      have hBc : B.card + 1 = (D.filter (G.Adj u)).card := Finset.card_erase_add_one hvmem
      have hparity : Odd B.card ↔ ¬ Odd (D.filter (G.Adj u)).card := by
        rw [← hBc, Nat.odd_add]; simp
      rw [hparity]; simp [hvD]
    · have hvnot : v ∉ D.filter (G.Adj u) := fun h => hvD (Finset.mem_filter.mp h).1
      have hBeq : B = D.filter (G.Adj u) := Finset.erase_eq_of_notMem hvnot
      rw [hBeq]; simp [hvD]
  rw [hB]

/-- Parity change of `Odd_G` when toggling a single vertex `u` in `D`. -/
private theorem mem_oddNeighborhood_symmDiff_singleton [DecidableEq V] (G : SimpleGraph V)
    (D : Finset V) (u v : V) :
    v ∈ oddNeighborhood G (symmDiff D {u}) ↔ ¬ (v ∈ oddNeighborhood G D ↔ G.Adj v u) := by
  classical
  rw [mem_oddNeighborhood_iff_filter, mem_oddNeighborhood_iff_filter]
  by_cases hadj : G.Adj v u
  · by_cases huD : u ∈ D
    · have hsub : (symmDiff D {u}).filter (G.Adj v) = (D.filter (G.Adj v)).erase u := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        by_cases hwu : w = u
        · subst hwu; simp [huD]
        · simp [hwu]
      rw [hsub]
      have hmem : u ∈ D.filter (G.Adj v) := Finset.mem_filter.mpr ⟨huD, hadj⟩
      have hc := Finset.card_erase_add_one hmem
      have hpar : Odd ((D.filter (G.Adj v)).erase u).card ↔ ¬ Odd (D.filter (G.Adj v)).card := by
        rw [← hc, Nat.odd_add]; simp
      rw [hpar]; simp [hadj]
    · have hadd : (symmDiff D {u}).filter (G.Adj v) = insert u (D.filter (G.Adj v)) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        by_cases hwu : w = u
        · subst hwu; simp [huD, hadj]
        · simp [hwu]
      rw [hadd]
      have hnot : u ∉ D.filter (G.Adj v) := fun h => huD (Finset.mem_filter.mp h).1
      rw [Finset.card_insert_of_notMem hnot, Nat.odd_add]
      simp [hadj]
  · have heq : (symmDiff D {u}).filter (G.Adj v) = D.filter (G.Adj v) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton]
      by_cases hwu : w = u
      · subst hwu; simp [hadj]
      · simp [hwu]
    rw [heq]; simp [hadj]

/-- Local complementation at `u` preserves `localSet G D` (with `D` unchanged if `u ∉ Odd_G(D)`,
and `D Δ {u}` if `u ∈ Odd_G(D)`). -/
theorem localSet_localComplement_eq [DecidableEq V] (G : SimpleGraph V) (D : Finset V) (u : V) :
    localSet (localComplement G u)
      (if u ∈ oddNeighborhood G D then symmDiff D {u} else D) = localSet G D := by
  classical
  by_cases hu : u ∈ oddNeighborhood G D
  · simp only [hu, ↓reduceIte]
    ext v
    simp only [localSet, Finset.mem_union]
    by_cases hvu : v = u
    · subst hvu
      have h1 : v ∈ oddNeighborhood (localComplement G v) (symmDiff D {v}) := by
        rw [mem_oddNeighborhood_iff_filter]
        have heq : (symmDiff D {v}).filter ((localComplement G v).Adj v) =
            D.filter (G.Adj v) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton,
            localComplement_adj_self_left]
          by_cases hwv : w = v
          · subst hwv; simp
          · simp [hwv]
        rw [heq]
        exact (mem_oddNeighborhood_iff_filter G D v).mp hu
      simp [h1, hu]
    · have hD : v ∈ symmDiff D {u} ↔ v ∈ D := by
        simp [Finset.mem_symmDiff, hvu]
      rw [hD]
      by_cases huv : G.Adj u v
      · have hstep1 := mem_oddNeighborhood_symmDiff_singleton (localComplement G u) D u v
        have hadj_vu : G.Adj v u := (G.adj_comm _ _).mp huv
        have hstep2 := odd_card_filter_localComplement_of_adj G D huv
        rw [hstep1, hstep2]
        by_cases hvD : v ∈ D <;> by_cases hvO : v ∈ oddNeighborhood G D <;>
          simp [hvD, hvO, hu, hadj_vu]
      · have hiff : v ∈ oddNeighborhood (localComplement G u) (symmDiff D {u}) ↔
            v ∈ oddNeighborhood G D := by
          rw [mem_oddNeighborhood_iff_filter, mem_oddNeighborhood_iff_filter]
          have hfilter : (symmDiff D {u}).filter ((localComplement G u).Adj v) =
              D.filter (G.Adj v) := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton,
              localComplement_adj_of_not_adj G huv]
            by_cases hwu : w = u
            · subst hwu
              have hvu' : ¬ G.Adj v w := fun h => huv ((G.adj_comm _ _).mp h)
              simp [hvu']
            · simp [hwu]
          rw [hfilter]
        rw [hiff]
  · simp only [hu, ↓reduceIte]
    ext v
    simp only [localSet, Finset.mem_union]
    by_cases huv : G.Adj u v
    · have hstep := odd_card_filter_localComplement_of_adj G D huv
      rw [hstep]
      by_cases hvD : v ∈ D <;> by_cases hvO : v ∈ oddNeighborhood G D <;>
        simp [hvD, hvO, hu]
    · have hiff : v ∈ oddNeighborhood (localComplement G u) D ↔ v ∈ oddNeighborhood G D := by
        rw [mem_oddNeighborhood_iff_filter, mem_oddNeighborhood_iff_filter]
        have hfilter : D.filter ((localComplement G u).Adj v) = D.filter (G.Adj v) := by
          ext w
          simp only [Finset.mem_filter, localComplement_adj_of_not_adj G huv]
        rw [hfilter]
      rw [hiff]

/-- Nonempty local sets are invariant under local complementation (`main.tex:516`). -/
theorem isLocalSet_localComplement_iff (G : SimpleGraph V) (u : V) (L : Finset V) :
    IsLocalSet (localComplement G u) L ↔ IsLocalSet G L := by
  classical
  suffices hfwd : ∀ (G₀ : SimpleGraph V), IsLocalSet G₀ L →
      IsLocalSet (localComplement G₀ u) L by
    refine ⟨fun h => ?_, hfwd G⟩
    simpa only [localComplement_involutive] using hfwd (localComplement G u) h
  intro G₀ ⟨D, hDne, hDL⟩
  let D' := if u ∈ oddNeighborhood G₀ D then symmDiff D {u} else D
  have hD'L : localSet (localComplement G₀ u) D' = L := by
    have h := localSet_localComplement_eq G₀ D u
    simpa only [D', hDL] using h
  have hD'ne : D'.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hLempty : L = ∅ := by
      rw [← hD'L, hEmpty]
      ext w
      simp [localSet, mem_oddNeighborhood_iff_filter]
    obtain ⟨x, hx⟩ := hDne
    have : x ∈ L := by rw [← hDL]; exact Finset.mem_union_left _ hx
    rw [hLempty] at this
    exact Finset.notMem_empty x this
  exact ⟨D', hD'ne, hD'L⟩

/-- Nonempty local sets are invariant under local equivalence. -/
theorem isLocalSet_of_lcEquiv {G H : SimpleGraph V} (h : IsLCEquiv G H)
    (L : Finset V) : IsLocalSet G L ↔ IsLocalSet H L :=
  h.ind (P := fun K => IsLocalSet G L ↔ IsLocalSet K L) Iff.rfl
    (fun K u _ ih => ih.trans (isLocalSet_localComplement_iff K u L).symm)

/-- Minimum degree `δ(G)` of a finite simple graph (`0` if `V` is empty). -/
noncomputable def minDegree (G : SimpleGraph V) : ℕ := by
  classical
  exact if h : (Finset.univ : Finset V).Nonempty then
    Finset.univ.inf' h fun v => (G.neighborSet v).ncard
  else 0

/-- For every vertex `v`, `minDegree G ≤ deg_G(v)`. -/
theorem minDegree_le_degree (G : SimpleGraph V) (v : V) :
    minDegree G ≤ (G.neighborSet v).ncard := by
  classical
  have hne : (Finset.univ : Finset V).Nonempty := ⟨v, Finset.mem_univ v⟩
  simp only [minDegree, hne, ↓reduceDIte]
  exact Finset.inf'_le _ (Finset.mem_univ v)

/-- On a nonempty graph, `minDegree G` is attained at some vertex `v`. -/
theorem exists_degree_eq_minDegree [Nonempty V] (G : SimpleGraph V) :
    ∃ v : V, (G.neighborSet v).ncard = minDegree G := by
  classical
  have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' hne fun v => (G.neighborSet v).ncard
  exact ⟨v, by simp only [minDegree, hne, ↓reduceDIte]; exact hv.symm⟩

/-- Local minimum degree `δ_loc(G) = min_{H ≡_LC G} δ(H)` (`main.tex:250`). -/
noncomputable def localMinDegree (G : SimpleGraph V) : ℕ :=
  sInf { d : ℕ | ∃ H : SimpleGraph V, IsLCEquiv G H ∧ minDegree H = d }

/-- `localMinDegree G` is attained by some graph `H` locally equivalent to `G`. -/
theorem exists_lcEquiv_minDegree_eq_localMinDegree (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, IsLCEquiv G H ∧ minDegree H = localMinDegree G :=
  Nat.sInf_mem (s := { d : ℕ | ∃ H : SimpleGraph V, IsLCEquiv G H ∧ minDegree H = d })
    ⟨minDegree G, G, .refl G, rfl⟩

/-- For any `H ≡_LC G`, `localMinDegree G ≤ minDegree H`. -/
theorem localMinDegree_le_minDegree_of_lcEquiv {G H : SimpleGraph V} (h : IsLCEquiv G H) :
    localMinDegree G ≤ minDegree H :=
  Nat.sInf_le ⟨H, h, rfl⟩

/-- `localMinDegree G ≤ minDegree G`. -/
theorem localMinDegree_le_minDegree (G : SimpleGraph V) :
    localMinDegree G ≤ minDegree G :=
  localMinDegree_le_minDegree_of_lcEquiv (.refl G)

/-- Local minimum degree is invariant under local equivalence. -/
theorem localMinDegree_of_lcEquiv {G H : SimpleGraph V} (h : IsLCEquiv G H) :
    localMinDegree G = localMinDegree H := by
  have hset : { d : ℕ | ∃ K : SimpleGraph V, IsLCEquiv G K ∧ minDegree K = d } =
      { d : ℕ | ∃ K : SimpleGraph V, IsLCEquiv H K ∧ minDegree K = d } := by
    ext d
    exact ⟨fun ⟨K, hGK, hd⟩ => ⟨K, h.symm.trans hGK, hd⟩,
           fun ⟨K, hHK, hd⟩ => ⟨K, h.trans hHK, hd⟩⟩
  simp only [localMinDegree, hset]

/-- Existence of a nonempty local set of size `δ_loc(G) + 1` (Perdrix 2006, upper bound;
`main.tex:251, 261, 515`). -/
theorem exists_isLocalSet_card_eq_localMinDegree_succ [Nonempty V] (G : SimpleGraph V) :
    ∃ L : Finset V, IsLocalSet G L ∧ L.card = localMinDegree G + 1 := by
  obtain ⟨H, hGH, hHmin⟩ := exists_lcEquiv_minDegree_eq_localMinDegree G
  obtain ⟨v, hv⟩ := exists_degree_eq_minDegree H
  let L := localSet H {v}
  have hLH : IsLocalSet H L := ⟨{v}, Finset.singleton_nonempty v, rfl⟩
  have hLG : IsLocalSet G L := (isLocalSet_of_lcEquiv hGH L).mpr hLH
  refine ⟨L, hLG, ?_⟩
  rw [card_localSet_singleton, hv, hHmin]

/-- Every nonempty local set `L` of `G` has size at least `δ_loc(G) + 1` (Perdrix 2006, lower
bound; `main.tex:251, 261`). -/
theorem localMinDegree_succ_le_card_of_isLocalSet {G : SimpleGraph V}
    {L : Finset V} (hL : IsLocalSet G L) : localMinDegree G + 1 ≤ L.card := by
  classical
  suffices hstrong : ∀ (n : ℕ) (G₀ : SimpleGraph V) (D : Finset V),
      D.card = n → D.Nonempty → localSet G₀ D = L → localMinDegree G₀ + 1 ≤ L.card by
    rcases hL with ⟨D, hDne, hDL⟩
    exact hstrong D.card G D rfl hDne hDL
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G₀ D hDn hDne hDL
    by_cases h1 : D.card = 1
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
      rw [← hDL, card_localSet_singleton]
      exact Nat.add_le_add_right ((localMinDegree_le_minDegree G₀).trans
        (minDegree_le_degree G₀ u)) 1
    · have hDge2 : 2 ≤ D.card := by
        have := Finset.card_pos.mpr hDne; omega
      by_cases hcase1 : ∃ u ∈ D, u ∈ oddNeighborhood G₀ D
      · obtain ⟨u, huD, huO⟩ := hcase1
        have hstep := localSet_localComplement_eq G₀ D u
        simp only [huO, ↓reduceIte, hDL] at hstep
        have hD'eq : symmDiff D {u} = D.erase u := by
          ext w
          simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
          by_cases hwu : w = u
          · subst hwu; simp [huD]
          · simp [hwu]
        rw [hD'eq] at hstep
        have hcard' : (D.erase u).card = n - 1 := by
          rw [Finset.card_erase_of_mem huD, hDn]
        have hne' : (D.erase u).Nonempty := Finset.card_pos.mp (by omega)
        rw [localMinDegree_of_lcEquiv (.step G₀ u)]
        exact ih (n - 1) (by omega) (localComplement G₀ u) (D.erase u) hcard' hne' hstep
      · push Not at hcase1
        by_cases hcase2 : ∃ u ∈ D, ∃ v ∈ D, G₀.Adj u v
        · obtain ⟨u, huD, v, hvD, huv⟩ := hcase2
          let G₁ := localComplement G₀ u
          have hDL₁ : localSet G₁ D = L := by
            have h := localSet_localComplement_eq G₀ D u
            simpa only [hcase1 u huD, ↓reduceIte, hDL] using h
          have hvO₁ : v ∈ oddNeighborhood G₁ D := by
            rw [odd_card_filter_localComplement_of_adj G₀ D huv]
            simp [hcase1 v hvD, hcase1 u huD, hvD]
          have hstep2 := localSet_localComplement_eq G₁ D v
          simp only [hvO₁, ↓reduceIte, hDL₁] at hstep2
          have hD'eq : symmDiff D {v} = D.erase v := by
            ext w
            simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
            by_cases hwv : w = v
            · subst hwv; simp [hvD]
            · simp [hwv]
          rw [hD'eq] at hstep2
          have hcard' : (D.erase v).card = n - 1 := by
            rw [Finset.card_erase_of_mem hvD, hDn]
          have hne' : (D.erase v).Nonempty := Finset.card_pos.mp (by omega)
          rw [localMinDegree_of_lcEquiv ((IsLCEquiv.step G₀ u).trans (IsLCEquiv.step G₁ v))]
          exact ih (n - 1) (by omega) (localComplement G₁ v) (D.erase v) hcard' hne' hstep2
        · push Not at hcase2
          obtain ⟨u, huD⟩ := hDne
          by_cases hcase3 : ∃ w : V, G₀.Adj u w ∧ w ∉ L
          · obtain ⟨w, huw, hwL⟩ := hcase3
            have hwO : w ∉ oddNeighborhood G₀ D := fun h =>
              hwL (by rw [← hDL]; exact Finset.mem_union_right _ h)
            let G₁ := localComplement G₀ w
            have hDL₁ : localSet G₁ D = L := by
              have h := localSet_localComplement_eq G₀ D w
              simpa only [hwO, ↓reduceIte, hDL] using h
            have huO₁ : u ∈ oddNeighborhood G₁ D := by
              rw [odd_card_filter_localComplement_of_adj G₀ D ((G₀.adj_comm _ _).mp huw)]
              simp [hcase1 u huD, hwO, huD]
            have hstep2 := localSet_localComplement_eq G₁ D u
            simp only [huO₁, ↓reduceIte, hDL₁] at hstep2
            have hD'eq : symmDiff D {u} = D.erase u := by
              ext x
              simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
              by_cases hxu : x = u
              · subst hxu; simp [huD]
              · simp [hxu]
            rw [hD'eq] at hstep2
            have hcard' : (D.erase u).card = n - 1 := by
              rw [Finset.card_erase_of_mem huD, hDn]
            have hne' : (D.erase u).Nonempty := Finset.card_pos.mp (by omega)
            rw [localMinDegree_of_lcEquiv ((IsLCEquiv.step G₀ w).trans (IsLCEquiv.step G₁ u))]
            exact ih (n - 1) (by omega) (localComplement G₁ u) (D.erase u) hcard' hne' hstep2
          · push Not at hcase3
            have hsub : insert u (G₀.neighborFinset u) ⊆ L := by
              intro x hx
              simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hx
              rcases hx with rfl | hux
              · rw [← hDL]; exact Finset.mem_union_left _ huD
              · exact hcase3 x hux
            have hunot : u ∉ G₀.neighborFinset u := by simp
            have hle : (G₀.neighborSet u).ncard + 1 ≤ L.card := by
              calc (G₀.neighborSet u).ncard + 1
                  = (insert u (G₀.neighborFinset u)).card := by
                    rw [Finset.card_insert_of_notMem hunot, SimpleGraph.neighborFinset,
                      Set.ncard_eq_toFinset_card']
                _ ≤ L.card := Finset.card_le_card hsub
            exact le_trans (Nat.add_le_add_right ((localMinDegree_le_minDegree G₀).trans
              (minDegree_le_degree G₀ u)) 1) hle

/-- **Quantum Singleton bound for local sets**: every finite graph on `n` vertices satisfies
`δ_loc(G) ≤ ⌊n / 2⌋`. -/
theorem localMinDegree_le_card_div_two (G : SimpleGraph V) :
    localMinDegree G ≤ Fintype.card V / 2 := by
  classical
  by_cases hEmpty : IsEmpty V
  · have : localMinDegree G = 0 := by
      have hle := localMinDegree_le_minDegree G
      have h0 : minDegree G = 0 := by
        simp [minDegree, Finset.univ_eq_empty]
      omega
    omega
  · have hne : Nonempty V := not_isEmpty_iff.mp hEmpty
    let n := Fintype.card V
    let b := (n - 1) / 2
    have hbn : b ≤ n := by omega
    obtain ⟨B, _, hBcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
      (by simpa [n] using hbn)
    let φ : (V → ZMod 2) → (B → ZMod 2) × (B → ZMod 2) := fun x =>
      (fun v => x v.1, fun v => ∑ w ∈ Finset.univ.filter (G.Adj v.1), x w)
    have hcard_lt : Fintype.card ((B → ZMod 2) × (B → ZMod 2)) < Fintype.card (V → ZMod 2) := by
      simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_coe, hBcard]
      rw [← pow_add]
      have hn : 0 < n := Fintype.card_pos_iff.mpr hne
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    obtain ⟨x₁, x₂, hxne12, hφeq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt
    let x : V → ZMod 2 := fun v => x₁ v + x₂ v
    have hadd_eq_zero : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := fun a b =>
      ⟨fun h => sub_eq_zero.mp (by
          have h2 : (2 : ZMod 2) = 0 := rfl
          linear_combination h - h2 * b),
       fun h => by subst h; exact CharTwo.add_self_eq_zero a⟩
    have hDne : (Finset.univ.filter fun v => x v ≠ 0).Nonempty := by
      have : ∃ v, x v ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hxne12 (funext fun v => (hadd_eq_zero (x₁ v) (x₂ v)).mp (hall v))
      obtain ⟨v, hv⟩ := this
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    let D : Finset V := Finset.univ.filter fun v => x v ≠ 0
    have hdisj : Disjoint (localSet G D) B := by
      rw [Finset.disjoint_left]
      intro v hvL hvB
      have hfst12 : x₁ v = x₂ v := congrFun (congrArg Prod.fst hφeq) ⟨v, hvB⟩
      have hfst : x v = 0 := (hadd_eq_zero (x₁ v) (x₂ v)).mpr hfst12
      have hsnd12 : ∑ w ∈ Finset.univ.filter (G.Adj v), x₁ w =
          ∑ w ∈ Finset.univ.filter (G.Adj v), x₂ w :=
        congrFun (congrArg Prod.snd hφeq) ⟨v, hvB⟩
      have hsnd : ∑ w ∈ Finset.univ.filter (G.Adj v), x w = 0 := by
        change ∑ w ∈ Finset.univ.filter (G.Adj v), (x₁ w + x₂ w) = 0
        rw [Finset.sum_add_distrib, hsnd12]
        exact (hadd_eq_zero _ _).mpr rfl
      simp only [localSet, Finset.mem_union] at hvL
      rcases hvL with hvD | hvO
      · exact (Finset.mem_filter.mp hvD).2 hfst
      · rw [mem_oddNeighborhood_iff_filter] at hvO
        have hsum_eq : ∑ w ∈ Finset.univ.filter (G.Adj v), x w =
            ((D.filter (G.Adj v)).card : ZMod 2) := by
          have h1 : ∀ w : V, x w = if x w ≠ 0 then (1 : ZMod 2) else 0 := fun w => by
            by_cases h0 : x w = 0
            · simp [h0]
            · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]
              have hval : (x w).val = 1 := by
                have hlt := ZMod.val_lt (x w)
                have hne0 : (x w).val ≠ 0 := fun hv =>
                  h0 (by simpa using congrArg (Nat.cast (R := ZMod 2)) hv)
                omega
              simpa [hval] using (ZMod.natCast_zmod_val (x w)).symm
          calc ∑ w ∈ Finset.univ.filter (G.Adj v), x w
              = ∑ w ∈ Finset.univ.filter (G.Adj v), if x w ≠ 0 then (1 : ZMod 2) else 0 :=
                Finset.sum_congr rfl fun w _ => h1 w
            _ = ∑ w ∈ (Finset.univ.filter (G.Adj v)).filter (fun w => x w ≠ 0), (1 : ZMod 2) := by
                rw [← Finset.sum_filter]
            _ = ((D.filter (G.Adj v)).card : ZMod 2) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                congr 2; ext w; simp [D, and_comm]
        rw [hsum_eq] at hsnd
        have heven : Even (D.filter (G.Adj v)).card :=
          (ZMod.natCast_eq_zero_iff_even).mp hsnd
        exact (Nat.not_odd_iff_even.mpr heven) hvO
    have hLcard : (localSet G D).card ≤ n - b := by
      have hsub : localSet G D ⊆ Finset.univ \ B :=
        Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdisj⟩
      calc (localSet G D).card ≤ (Finset.univ \ B).card := Finset.card_le_card hsub
        _ = n - b := by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hBcard]
    have hlb := localMinDegree_succ_le_card_of_isLocalSet (G := G) ⟨D, hDne, rfl⟩
    have hn : 0 < n := Fintype.card_pos_iff.mpr hne
    omega

/-- Auxiliary real inequality for the Cattaneo–Perdrix bound: for `α ∈ [1/2, 1]`,
`α - log₂(α) ≤ 3/2`. -/
private theorem sub_logb_two_le_three_halves {α : ℝ} (hα1 : 1 / 2 ≤ α) (hα2 : α ≤ 1) :
    α - Real.logb 2 α ≤ 3 / 2 := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hαpos : (0 : ℝ) < α := by linarith
  have h2αpos : (0 : ℝ) < 2 * α := by linarith
  have hinv := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 * α)⁻¹ by positivity)
  rw [Real.log_inv] at hinv
  have hlog2α : 1 - (2 * α)⁻¹ ≤ Real.log (2 * α) := by linarith
  have hmul : (α - 1 / 2) * Real.log 2 ≤ 1 - (2 * α)⁻¹ := by
    have h1 : (2 * α - 1) * (α * Real.log 2) ≤ (2 * α - 1) * 1 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have h2 : (α - 1 / 2) * Real.log 2 * (2 * α) = (2 * α - 1) * (α * Real.log 2) := by ring
    have h3 : (1 - (2 * α)⁻¹) * (2 * α) = 2 * α - 1 := by
      field_simp [ne_of_gt h2αpos]
    nlinarith
  have hlog2α_eq : Real.log (2 * α) = Real.log 2 + Real.log α :=
    Real.log_mul (by norm_num) (ne_of_gt hαpos)
  have hstep : (α - 3 / 2) * Real.log 2 ≤ Real.log α := by linarith
  have hdiv : α - 3 / 2 ≤ Real.logb 2 α := by
    rw [Real.logb, le_div_iff₀ hlog2pos]
    exact hstep
  linarith

/-- Averaging lemma over nonempty subsets of an independent subset `I₀` disjoint from a vertex
cover `S`. -/
private theorem exists_localSet_avg_bound (G : SimpleGraph V)
    {S I₀ : Finset V} (hS : G.IsVertexCover (S : Set V)) (hdisj : Disjoint S I₀)
    (hI₀ : I₀.Nonempty) :
    ∃ D : Finset V, D.Nonempty ∧
      (localSet G D).card * (2 ^ I₀.card - 1) ≤ (I₀.card + S.card) * 2 ^ (I₀.card - 1) := by
  classical
  have hodd_sub : ∀ D ⊆ I₀, oddNeighborhood G D ⊆ S := by
    intro D hD v hv
    rw [mem_oddNeighborhood_iff_filter] at hv
    have hne : (D.filter (G.Adj v)).Nonempty :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hv; exact Nat.not_odd_zero hv)
    obtain ⟨w, hw⟩ := hne
    have hwD := (Finset.mem_filter.mp hw).1
    have hvw := (Finset.mem_filter.mp hw).2
    rcases hS hvw with hvS | hwS
    · exact hvS
    · exact absurd hwS (Finset.disjoint_right.mp hdisj (hD hwD))
  have hcard_eq : ∀ D ⊆ I₀, (localSet G D).card = D.card + (oddNeighborhood G D).card := by
    intro D hD
    rw [localSet, Finset.card_union_of_disjoint]
    exact Disjoint.mono hD (hodd_sub D hD) hdisj.symm
  let P := I₀.powerset.erase ∅
  have hPcard : P.card = 2 ^ I₀.card - 1 := by
    rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset I₀), Finset.card_powerset]
  have hPne : P.Nonempty := by
    obtain ⟨u, hu⟩ := hI₀
    exact ⟨{u}, Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty u,
      Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hu)⟩⟩
  have hsumD : ∑ D ∈ I₀.powerset, D.card = I₀.card * 2 ^ (I₀.card - 1) := by
    have h1 : ∑ D ∈ I₀.powerset, D.card =
        ∑ u ∈ I₀, (I₀.powerset.filter (fun D => u ∈ D)).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun D hD => ?_
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hD)]
    rw [h1]
    have hterm : ∀ u ∈ I₀, (I₀.powerset.filter (fun D => u ∈ D)).card = 2 ^ (I₀.card - 1) := by
      intro u hu
      have hbij : (I₀.powerset.filter (fun D => u ∈ D)).card = (I₀.erase u).powerset.card := by
        refine Finset.card_bij (fun D _ => D.erase u) ?_ ?_ ?_
        · intro D hD
          rw [Finset.mem_powerset]
          exact Finset.erase_subset_erase u (Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1)
        · intro D₁ hD₁ D₂ hD₂ heq
          have h1 := (Finset.mem_filter.mp hD₁).2
          have h2 := (Finset.mem_filter.mp hD₂).2
          rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
        · intro E hE
          have hEsub := Finset.mem_powerset.mp hE
          have huE : u ∉ E := fun h => (Finset.notMem_erase u I₀) (hEsub h)
          refine ⟨insert u E, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
            Finset.mem_insert_self u E⟩, Finset.erase_insert huE⟩
          exact Finset.insert_subset hu (hEsub.trans (Finset.erase_subset u I₀))
      rw [hbij, Finset.card_powerset, Finset.card_erase_of_mem hu]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hsumOdd : ∑ D ∈ I₀.powerset, (oddNeighborhood G D).card ≤ S.card * 2 ^ (I₀.card - 1) := by
    have h1 : ∑ D ∈ I₀.powerset, (oddNeighborhood G D).card =
        ∑ s ∈ S, (I₀.powerset.filter (fun D => s ∈ oddNeighborhood G D)).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun D hD => ?_
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hodd_sub D (Finset.mem_powerset.mp hD))]
    rw [h1]
    calc ∑ s ∈ S, (I₀.powerset.filter (fun D => s ∈ oddNeighborhood G D)).card
        ≤ ∑ _s ∈ S, 2 ^ (I₀.card - 1) := by
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases hnbr : ∃ u ∈ I₀, G.Adj s u
          · obtain ⟨u, huI, hsu⟩ := hnbr
            let A := I₀.powerset.filter fun D => s ∈ oddNeighborhood G D
            let B := I₀.powerset.filter fun D => s ∉ oddNeighborhood G D
            have hAB : A.card + B.card = 2 ^ I₀.card := by
              rw [← Finset.card_union_of_disjoint, Finset.filter_union_filter_not_eq,
                Finset.card_powerset]
              exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
            have hbij : A.card = B.card := by
              refine Finset.card_bij (fun D _ => symmDiff D {u}) ?_ ?_ ?_
              · intro D hD
                have hDsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
                have hDs := (Finset.mem_filter.mp hD).2
                refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
                · intro x hx
                  rw [Finset.mem_symmDiff, Finset.mem_singleton] at hx
                  rcases hx with ⟨hxD, _⟩ | ⟨rfl, _⟩
                  · exact hDsub hxD
                  · exact huI
                · rw [mem_oddNeighborhood_symmDiff_singleton]
                  simp [hDs, hsu]
              · intro D₁ _ D₂ _ heq
                have := congrArg (fun E => symmDiff E {u}) heq
                simpa using this
              · intro E hE
                have hEsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
                have hEs := (Finset.mem_filter.mp hE).2
                refine ⟨symmDiff E {u}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩,
                  by simp⟩
                · intro x hx
                  rw [Finset.mem_symmDiff, Finset.mem_singleton] at hx
                  rcases hx with ⟨hxE, _⟩ | ⟨rfl, _⟩
                  · exact hEsub hxE
                  · exact huI
                · rw [mem_oddNeighborhood_symmDiff_singleton]
                  simp [hEs, hsu]
            have hpos : 1 ≤ I₀.card := Finset.card_pos.mpr hI₀
            have hpow : 2 ^ I₀.card = 2 * 2 ^ (I₀.card - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
            change A.card ≤ 2 ^ (I₀.card - 1)
            omega
          · push Not at hnbr
            have hzero : (I₀.powerset.filter fun D => s ∈ oddNeighborhood G D).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro D hD hmem
              rw [mem_oddNeighborhood_iff_filter] at hmem
              have hfilt : D.filter (G.Adj s) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro w hw
                exact hnbr w (Finset.mem_powerset.mp hD hw)
              rw [hfilt, Finset.card_empty] at hmem
              exact Nat.not_odd_zero hmem
            rw [hzero]
            exact Nat.zero_le _
      _ = S.card * 2 ^ (I₀.card - 1) := by simp
  have hsumP : ∑ D ∈ P, (localSet G D).card ≤ (I₀.card + S.card) * 2 ^ (I₀.card - 1) := by
    have hPeq : ∑ D ∈ P, (localSet G D).card = ∑ D ∈ I₀.powerset, (localSet G D).card := by
      have h0 : (localSet G ∅).card = 0 := by
        have : localSet G ∅ = ∅ := by
          ext w; simp [localSet, mem_oddNeighborhood_iff_filter]
        simp [this]
      rw [← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset I₀), h0, add_zero]
    rw [hPeq]
    calc ∑ D ∈ I₀.powerset, (localSet G D).card
        = ∑ D ∈ I₀.powerset, (D.card + (oddNeighborhood G D).card) :=
          Finset.sum_congr rfl fun D hD => hcard_eq D (Finset.mem_powerset.mp hD)
      _ = ∑ D ∈ I₀.powerset, D.card + ∑ D ∈ I₀.powerset, (oddNeighborhood G D).card :=
          Finset.sum_add_distrib
      _ ≤ I₀.card * 2 ^ (I₀.card - 1) + S.card * 2 ^ (I₀.card - 1) :=
          Nat.add_le_add (le_of_eq hsumD) hsumOdd
      _ = (I₀.card + S.card) * 2 ^ (I₀.card - 1) := by ring
  obtain ⟨D, hDP, hDmin⟩ := Finset.exists_min_image P (fun D => (localSet G D).card) hPne
  have hDne : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hDP).1
  refine ⟨D, hDne, ?_⟩
  calc (localSet G D).card * (2 ^ I₀.card - 1)
      = P.card * (localSet G D).card := by rw [hPcard, mul_comm]
    _ = ∑ _E ∈ P, (localSet G D).card := by simp
    _ ≤ ∑ E ∈ P, (localSet G E).card := Finset.sum_le_sum fun E hE => hDmin E hE
    _ ≤ (I₀.card + S.card) * 2 ^ (I₀.card - 1) := hsumP

/-- **Cattaneo–Perdrix (2015) bound** (`main.tex:279`): for any finite graph `G` with vertex cover
number `τ = τ(G) ≠ 1`, `2 * δ_loc(G) ≤ τ + log₂(τ)`. -/
theorem two_mul_localMinDegree_le_vertexCoverNum_add_logb (G : SimpleGraph V)
    (hτ : G.vertexCoverNum.toNat ≠ 1) :
    2 * (localMinDegree G : ℝ) ≤
      (G.vertexCoverNum.toNat : ℝ) + Real.logb 2 (G.vertexCoverNum.toNat : ℝ) := by
  classical
  set t := G.vertexCoverNum.toNat
  by_cases ht0 : t = 0
  · have hv0 : G.vertexCoverNum = 0 := by
      have hne : G.vertexCoverNum ≠ ⊤ := SimpleGraph.vertexCoverNum_ne_top_of_finite
      cases hvc : G.vertexCoverNum with
      | top => exact absurd hvc hne
      | coe m =>
        have hm : m = 0 := by simpa [t, hvc] using ht0
        simp [hm]
    have hbot : G = ⊥ := SimpleGraph.vertexCoverNum_eq_zero.mp hv0
    have hd0 : localMinDegree G = 0 := by
      have hle := localMinDegree_le_minDegree G
      have hm0 : minDegree G = 0 := by
        by_cases hne : (Finset.univ : Finset V).Nonempty
        · obtain ⟨v, _⟩ := hne
          have hdeg0 : (G.neighborSet v).ncard = 0 := by simp [hbot]
          have := minDegree_le_degree G v
          omega
        · simp [minDegree, hne]
      omega
    simp [hd0, ht0]
  · have ht2 : 2 ≤ t := by omega
    obtain ⟨s, hsCard, hsCov⟩ := SimpleGraph.vertexCoverNum_exists G
    let S : Finset V := s.toFinset
    have hScard : S.card = t := by
      have h1 : (S.card : ℕ∞) = G.vertexCoverNum := by
        rw [← hsCard, ← Set.encard_coe_eq_coe_finsetCard]
        simp [S]
      exact (ENat.toNat_natCast S.card).symm.trans (congrArg ENat.toNat h1)
    have hSCov : G.IsVertexCover (S : Set V) := by
      simpa [S] using hsCov
    let I : Finset V := Finset.univ \ S
    have hIcard : I.card + t = Fintype.card V := by
      rw [← hScard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      exact Nat.sub_add_cancel (Finset.card_le_univ S)
    let k := Nat.log 2 t + 1
    have hk_ge2 : 2 ≤ k := by
      have : 1 ≤ Nat.log 2 t := Nat.le_log_of_pow_le (by norm_num) (by omega)
      omega
    have hpow_lo : 2 ^ (k - 1) ≤ t := by
      simpa [k] using Nat.pow_log_le_self 2 (by omega : t ≠ 0)
    have hpow_hi : t < 2 ^ k := by
      simpa [k] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) t
    have hlog_ge : ((k - 1 : ℕ) : ℝ) ≤ Real.logb 2 (t : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)]
      rw [Real.rpow_natCast]
      exact_mod_cast hpow_lo
    by_cases hIlt : I.card < k
    · have h1 : (Fintype.card V : ℝ) ≤ (t : ℝ) + Real.logb 2 (t : ℝ) := by
        have hIk : (I.card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show I.card ≤ k - 1 by omega)
        have hV : (Fintype.card V : ℝ) = (I.card : ℝ) + (t : ℝ) := by exact_mod_cast hIcard.symm
        linarith
      have hsing : 2 * localMinDegree G ≤ Fintype.card V := by
        have := localMinDegree_le_card_div_two G; omega
      have hsingR : 2 * (localMinDegree G : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hsing
      linarith
    · push Not at hIlt
      obtain ⟨I₀, hI₀sub, hI₀card⟩ := Finset.exists_subset_card_eq hIlt
      have hdisj : Disjoint S I₀ :=
        Finset.disjoint_of_subset_right hI₀sub disjoint_sdiff_self_right
      have hI₀ne : I₀.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨D, hDne, hDbound⟩ := exists_localSet_avg_bound G hSCov hdisj hI₀ne
      rw [hI₀card, hScard] at hDbound
      have hlb := localMinDegree_succ_le_card_of_isLocalSet (G := G) ⟨D, hDne, rfl⟩
      have hbound_d : (localMinDegree G + 1) * (2 ^ k - 1) ≤ (k + t) * 2 ^ (k - 1) :=
        (Nat.mul_le_mul_right _ hlb).trans hDbound
      by_cases ht8 : t < 8
      · have hsmall : t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
        rcases hsmall with ht | ht | ht | ht | ht | ht
        · have hk2 : k = 2 := by simp only [k, ht]; decide
          rw [hk2, ht] at hbound_d
          have hd : localMinDegree G ≤ 1 := by omega
          have hlog : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
          have hdR : (localMinDegree G : ℝ) ≤ 1 := by exact_mod_cast hd
          rw [ht]; push_cast; rw [hlog]; linarith
        · have hk2 : k = 2 := by simp only [k, ht]; decide
          rw [hk2, ht] at hbound_d
          have hd : localMinDegree G ≤ 2 := by omega
          have hlog : (1 : ℝ) ≤ Real.logb 2 (3 : ℝ) := by
            rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num
          have hdR : (localMinDegree G : ℝ) ≤ 2 := by exact_mod_cast hd
          rw [ht]; push_cast; linarith
        · have hk3 : k = 3 := by simp only [k, ht]; decide
          rw [hk3, ht] at hbound_d
          have hd : localMinDegree G ≤ 3 := by omega
          have hlog : (2 : ℝ) ≤ Real.logb 2 (4 : ℝ) := by
            rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num
          have hdR : (localMinDegree G : ℝ) ≤ 3 := by exact_mod_cast hd
          rw [ht]; push_cast; linarith
        · have hk3 : k = 3 := by simp only [k, ht]; decide
          rw [hk3, ht] at hbound_d
          have hd : localMinDegree G ≤ 3 := by omega
          have hlog : (2 : ℝ) ≤ Real.logb 2 (5 : ℝ) := by
            rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num
          have hdR : (localMinDegree G : ℝ) ≤ 3 := by exact_mod_cast hd
          rw [ht]; push_cast; linarith
        · have hk3 : k = 3 := by simp only [k, ht]; decide
          rw [hk3, ht] at hbound_d
          have hd : localMinDegree G ≤ 4 := by omega
          have hlog : (2 : ℝ) ≤ Real.logb 2 (6 : ℝ) := by
            rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num
          have hdR : (localMinDegree G : ℝ) ≤ 4 := by exact_mod_cast hd
          rw [ht]; push_cast; linarith
        · have hk3 : k = 3 := by simp only [k, ht]; decide
          rw [hk3, ht] at hbound_d
          have hd : localMinDegree G ≤ 4 := by omega
          have hlog : (2 : ℝ) ≤ Real.logb 2 (7 : ℝ) := by
            rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num
          have hdR : (localMinDegree G : ℝ) ≤ 4 := by exact_mod_cast hd
          rw [ht]; push_cast; linarith
      · push Not at ht8
        have hk4 : 4 ≤ k := by
          have : 3 ≤ Nat.log 2 t := Nat.le_log_of_pow_le (by norm_num) ht8
          omega
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k - 1 := by
          have : (1 : ℝ) < (2 : ℝ) ^ k := one_lt_pow₀ (by norm_num) (by omega)
          linarith
        have hpow_eq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
        have hbdR : ((localMinDegree G : ℝ) + 1) * ((2 : ℝ) ^ k - 1) ≤
            ((k : ℝ) + (t : ℝ)) * (2 : ℝ) ^ (k - 1) := by
          have h2 : (((localMinDegree G + 1) * (2 ^ k - 1) : ℕ) : ℝ) ≤
              (((k + t) * 2 ^ (k - 1) : ℕ) : ℝ) := by exact_mod_cast hbound_d
          have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hpow1] at h2
          simpa using h2
        have h2d : 2 * (localMinDegree G : ℝ) ≤
            (t : ℝ) + (k : ℝ) - 2 + ((k : ℝ) + (t : ℝ)) / ((2 : ℝ) ^ k - 1) := by
          have hstep : (2 * (localMinDegree G : ℝ) + 2) * ((2 : ℝ) ^ k - 1) ≤
              ((k : ℝ) + (t : ℝ)) * (2 : ℝ) ^ k := by nlinarith
          have hstep2 : 2 * (localMinDegree G : ℝ) * ((2 : ℝ) ^ k - 1) ≤
              ((t : ℝ) + (k : ℝ) - 2) * ((2 : ℝ) ^ k - 1) + ((k : ℝ) + (t : ℝ)) := by linarith
          rw [← le_div_iff₀ h2k_pos] at hstep2
          have hdiv : (((t : ℝ) + (k : ℝ) - 2) * ((2 : ℝ) ^ k - 1) + ((k : ℝ) + (t : ℝ))) /
              ((2 : ℝ) ^ k - 1) =
              (t : ℝ) + (k : ℝ) - 2 + ((k : ℝ) + (t : ℝ)) / ((2 : ℝ) ^ k - 1) := by
            rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt h2k_pos)]
          linarith
        let α : ℝ := (t : ℝ) / (2 : ℝ) ^ k
        have h2k_gt0 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hα1 : 1 / 2 ≤ α := by
          dsimp only [α]
          rw [div_le_div_iff₀ (by norm_num) h2k_gt0, one_mul]
          have hloR : (2 : ℝ) ^ (k - 1) ≤ (t : ℝ) := by exact_mod_cast hpow_lo
          linarith
        have hα2 : α ≤ 1 := by
          dsimp only [α]
          rw [div_le_one h2k_gt0]
          exact_mod_cast le_of_lt hpow_hi
        have hlogα : Real.logb 2 α = Real.logb 2 (t : ℝ) - (k : ℝ) := by
          dsimp only [α]
          rw [Real.logb_div (by positivity) (ne_of_gt h2k_gt0), Real.logb_pow,
            Real.logb_self_eq_one (by norm_num), mul_one]
        have hsub32 : α - Real.logb 2 α ≤ 3 / 2 := sub_logb_two_le_three_halves hα1 hα2
        have h2k_ge : 2 * k + 3 ≤ 2 ^ k := by
          have hall : ∀ m, 4 ≤ m → 2 * m + 3 ≤ 2 ^ m := fun m hm => by
            induction m, hm using Nat.le_induction with
            | base => decide
            | succ j _ ih => rw [pow_succ']; omega
          exact hall k hk4
        have hfrac : ((k : ℝ) + (t : ℝ)) / ((2 : ℝ) ^ k - 1) ≤ α + 1 / 2 := by
          have ht_eq : (t : ℝ) = α * (2 : ℝ) ^ k := by
            dsimp only [α]; field_simp [ne_of_gt h2k_gt0]
          rw [div_le_iff₀ h2k_pos, ht_eq]
          have h2kR : 2 * (k : ℝ) + 3 ≤ (2 : ℝ) ^ k := by exact_mod_cast h2k_ge
          nlinarith
        linarith

/-- For `τ(G) = 1`, `δ_loc(G) ≤ 1` (`main.tex:279`). -/
theorem localMinDegree_le_one_of_vertexCoverNum_eq_one (G : SimpleGraph V)
    (hτ : G.vertexCoverNum.toNat = 1) : localMinDegree G ≤ 1 := by
  classical
  obtain ⟨s, hsCard, hsCov⟩ := SimpleGraph.vertexCoverNum_exists G
  let S : Finset V := s.toFinset
  have hScard : S.card = 1 := by
    have h1 : (S.card : ℕ∞) = G.vertexCoverNum := by
      rw [← hsCard, ← Set.encard_coe_eq_coe_finsetCard]
      simp [S]
    exact (ENat.toNat_natCast S.card).symm.trans (congrArg ENat.toNat h1) |>.trans hτ
  have hSCov : G.IsVertexCover (S : Set V) := by simpa [S] using hsCov
  by_cases hIempty : (Finset.univ \ S).Nonempty
  · obtain ⟨u, hu⟩ := hIempty
    have huS : u ∉ S := (Finset.mem_sdiff.mp hu).2
    have hsub : G.neighborFinset u ⊆ S := by
      intro w hw
      have hadj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp hw
      exact (hSCov hadj).resolve_left huS
    have hdeg : (G.neighborSet u).ncard ≤ 1 := by
      rw [← hScard]
      calc (G.neighborSet u).ncard = (G.neighborFinset u).card := by
            rw [SimpleGraph.neighborFinset, Set.ncard_eq_toFinset_card']
        _ ≤ S.card := Finset.card_le_card hsub
    exact (localMinDegree_le_minDegree G).trans ((minDegree_le_degree G u).trans hdeg)
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hIempty
    have hV : Fintype.card V ≤ 1 := by
      calc Fintype.card V = (Finset.univ : Finset V).card := rfl
        _ ≤ S.card := Finset.card_le_card hIempty
        _ = 1 := hScard
    have := localMinDegree_le_card_div_two G
    omega

/-- **Proposition 6 (`prop:deltaloc_vmu`, `main.tex:503-512`)**: If a graph `G` is `k`-vertex-minor
universal, then `k < δ_loc(G) + 2`. -/
theorem lt_localMinDegree_add_two_of_isVertexMinorUniversal
    (G : SimpleGraph V) (k : ℕ) (h : IsVertexMinorUniversal G k) :
    k < localMinDegree G + 2 := by
  classical
  by_cases hEmpty : IsEmpty V
  · have hcard0 : Fintype.card V = 0 := Fintype.card_eq_zero
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero (hcard0 ▸ h.le_card)
    omega
  · have hne : Nonempty V := not_isEmpty_iff.mp hEmpty
    by_contra hge
    push Not at hge
    obtain ⟨L, hLG, hLcard⟩ := @exists_isLocalSet_card_eq_localMinDegree_succ V _ hne G
    have hLlt : L.card < Fintype.card V := by
      have : localMinDegree G + 2 ≤ Fintype.card V := hge.trans h.le_card
      omega
    have hcomp_ne : (Finset.univ \ L).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega)
    obtain ⟨v, hv⟩ := hcomp_ne
    have hvL : v ∉ L := (Finset.mem_sdiff.mp hv).2
    obtain ⟨u, huL⟩ := hLG.nonempty
    have huv : u ≠ v := fun hEq => hvL (hEq ▸ huL)
    let K := insert v L
    have hKcard : K.card = localMinDegree G + 2 := by
      rw [Finset.card_insert_of_notMem hvL, hLcard]
    let H : SimpleGraph K := {
      Adj := fun x y => (x.1 = u ∧ y.1 = v) ∨ (x.1 = v ∧ y.1 = u)
      symm := ⟨fun _ _ h => by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩⟩
      loopless := ⟨fun _ h => by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact huv (h1.symm.trans h2)
        · exact huv (h2.symm.trans h1)⟩
    }
    have hvm : IsVertexMinorOn G K H := (h.mono hge).isVertexMinorOn K hKcard H
    rcases (isVertexMinorOn_iff G K H).mp hvm with ⟨G', hGG', hG'ind⟩
    have hLG' : IsLocalSet G' L := (isLocalSet_of_lcEquiv hGG' L).mp hLG
    rcases hLG' with ⟨D', _, hD'L⟩
    have hD'sub : D' ⊆ L := by rw [← hD'L]; exact Finset.subset_union_left
    have hG'adj : ∀ (x y : V) (hx : x ∈ K) (hy : y ∈ K),
        G'.Adj x y ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
      intro x y hx hy
      have : (G'.induce (K : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ ↔ H.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
        rw [hG'ind]
      simpa [H] using this
    by_cases huD' : u ∈ D'
    · have hfilt : D'.filter (G'.Adj v) = {u} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hwD', hvw⟩
          have hwK : w ∈ K := Finset.mem_insert_of_mem (hD'sub hwD')
          have hvK : v ∈ K := Finset.mem_insert_self v L
          rcases (hG'adj v w hvK hwK).mp hvw with ⟨hvu, _⟩ | ⟨_, hwu⟩
          · exact absurd hvu.symm huv
          · exact hwu
        · intro hwu
          rw [hwu]
          refine ⟨huD', (hG'adj v u (Finset.mem_insert_self v L)
            (Finset.mem_insert_of_mem huL)).mpr (Or.inr ⟨rfl, rfl⟩)⟩
      have hvO : v ∈ oddNeighborhood G' D' := by
        rw [mem_oddNeighborhood_iff_filter, hfilt, Finset.card_singleton]
        exact odd_one
      have : v ∈ L := by rw [← hD'L]; exact Finset.mem_union_right _ hvO
      exact hvL this
    · have huO : u ∈ oddNeighborhood G' D' := by
        have : u ∈ D' ∪ oddNeighborhood G' D' := by
          rw [← hD'L] at huL; exact huL
        exact (Finset.mem_union.mp this).resolve_left huD'
      have hfilt : D'.filter (G'.Adj u) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w hwD' huw
        have hwK : w ∈ K := Finset.mem_insert_of_mem (hD'sub hwD')
        have huK : u ∈ K := Finset.mem_insert_of_mem huL
        rcases (hG'adj u w huK hwK).mp huw with ⟨_, hwv⟩ | ⟨huv', _⟩
        · exact hvL (hwv ▸ hD'sub hwD')
        · exact huv huv'
      rw [mem_oddNeighborhood_iff_filter, hfilt, Finset.card_empty] at huO
      exact Nat.not_odd_zero huO

end LocalSetsAndDeltaLoc

section SmallDeltaLocExamples

/-- `δ_loc(K₂) = 1` (Table 1, `main.tex:538`). -/
theorem localMinDegree_k2_eq_one : localMinDegree (⊤ : SimpleGraph (Fin 2)) = 1 := by
  obtain ⟨H, hH, hmin⟩ := exists_lcEquiv_minDegree_eq_localMinDegree (⊤ : SimpleGraph (Fin 2))
  rw [eq_top_of_lcEquiv_k2 hH] at hmin
  obtain ⟨v, hv⟩ := exists_degree_eq_minDegree (⊤ : SimpleGraph (Fin 2))
  have h1 : ∀ w : Fin 2, ((⊤ : SimpleGraph (Fin 2)).neighborSet w).ncard = 1 := by
    intro w
    fin_cases w
    · change ((⊤ : SimpleGraph (Fin 2)).neighborSet 0).ncard = 1
      have : (⊤ : SimpleGraph (Fin 2)).neighborSet 0 = {1} := by ext x; fin_cases x <;> decide
      rw [this, Set.ncard_singleton]
    · change ((⊤ : SimpleGraph (Fin 2)).neighborSet 1).ncard = 1
      have : (⊤ : SimpleGraph (Fin 2)).neighborSet 1 = {0} := by ext x; fin_cases x <;> decide
      rw [this, Set.ncard_singleton]
  rw [← hmin, ← hv, h1 v]

/-- `δ_loc(K₃) = 1` (note: Table 1 at `main.tex:539` lists `2`; `K₃ ⋆ 0` is the path `P₃` with
minimum degree `1`). -/
theorem localMinDegree_k3_eq_one : localMinDegree (⊤ : SimpleGraph (Fin 3)) = 1 := by
  have hle : localMinDegree (⊤ : SimpleGraph (Fin 3)) ≤ 1 := by
    have := localMinDegree_le_card_div_two (⊤ : SimpleGraph (Fin 3))
    simpa using this
  have hge : 1 ≤ localMinDegree (⊤ : SimpleGraph (Fin 3)) := by
    by_contra h0
    have hd0 : localMinDegree (⊤ : SimpleGraph (Fin 3)) = 0 := by omega
    obtain ⟨L, hL, hLcard⟩ := exists_isLocalSet_card_eq_localMinDegree_succ
      (⊤ : SimpleGraph (Fin 3))
    rw [hd0] at hLcard
    obtain ⟨D, hDne, hDL⟩ := hL
    have hD1 : D.card = 1 := by
      have hsub : D ⊆ L := by rw [← hDL]; exact subset_localSet _ D
      have h1 : D.card ≤ L.card := Finset.card_le_card hsub
      have h2 := Finset.card_pos.mpr hDne
      omega
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hD1
    have hcard3 : L.card = 3 := by
      rw [← hDL, card_localSet_singleton]
      have hdeg : ((⊤ : SimpleGraph (Fin 3)).neighborSet u).ncard = 2 := by
        fin_cases u
        · change ((⊤ : SimpleGraph (Fin 3)).neighborSet 0).ncard = 2
          have : (⊤ : SimpleGraph (Fin 3)).neighborSet 0 = {1, 2} := by
            ext x; fin_cases x <;> decide
          rw [this, Set.ncard_pair (by decide)]
        · change ((⊤ : SimpleGraph (Fin 3)).neighborSet 1).ncard = 2
          have : (⊤ : SimpleGraph (Fin 3)).neighborSet 1 = {0, 2} := by
            ext x; fin_cases x <;> decide
          rw [this, Set.ncard_pair (by decide)]
        · change ((⊤ : SimpleGraph (Fin 3)).neighborSet 2).ncard = 2
          have : (⊤ : SimpleGraph (Fin 3)).neighborSet 2 = {0, 1} := by
            ext x; fin_cases x <;> decide
          rw [this, Set.ncard_pair (by decide)]
      omega
    omega
  omega

/-- Disproof of the literal Table 1 entry `δ_loc(K₃) = 2` (`main.tex:539`). -/
theorem localMinDegree_k3_ne_two : localMinDegree (⊤ : SimpleGraph (Fin 3)) ≠ 2 := by
  rw [localMinDegree_k3_eq_one]
  decide

/-- `K₃` is not `3`-vertex-minor universal (Table 1, `main.tex:539, 547`). -/
theorem not_isVertexMinorUniversal_k3_three :
    ¬ IsVertexMinorUniversal (⊤ : SimpleGraph (Fin 3)) 3 := by
  intro h
  have hlt := lt_localMinDegree_add_two_of_isVertexMinorUniversal _ 3 h
  rw [localMinDegree_k3_eq_one] at hlt
  omega

end SmallDeltaLocExamples

end Papers.arxiv_2309_09956
