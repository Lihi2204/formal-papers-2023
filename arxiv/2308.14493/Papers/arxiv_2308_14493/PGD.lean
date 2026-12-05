module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hriday G, Pranav Saikiran Sista, Apurba
   Das, "Efficient Batch Dynamic Graphlet Counting", arXiv:2308.14493,
   https://arxiv.org/abs/2308.14493. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14493.Graphlets

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Static Exact 4-Node Graphlet Counting (PGD) and Baseline `PGDN`

This module formalizes the static **PGD** (Parameterized Graphlet Decomposition) 4-node graphlet
counting algorithm (Ahmed, Neville, Rossi, and Duffield, ICDM 2015) used as the exact static
counting subroutine throughout Section 3 (`main.tex:166-168`), Section 4.1 (`PGDN`,
`main.tex:183-185`), Algorithm 1 (`main.tex:240-241`), and Algorithm 2 (`main.tex:303-304`) of
Hriday G, Pranav Saikiran Sista, and Apurba Das, *"Efficient Batch Dynamic Graphlet Counting"*
(`arXiv:2308.14493`).

## Main definitions

- `Papers.arxiv_2308_14493.commonNeighbors`, `leftOnlyNeighbors`, `rightOnlyNeighbors`: per-edge
  neighborhood partition $T_e = N(u) \cap N(v)$, $S_u = N(u) \setminus (N(v) \cup \{v\})$, and
  $S_v = N(v) \setminus (N(u) \cup \{u\})$.
- `Papers.arxiv_2308_14493.pgd`: computable edge-iteration algorithm deriving exact counts of all
  six connected 4-node graphlets from the six PGD combinatorial equations.
- `Papers.arxiv_2308_14493.pgdn`: the baseline recompute-from-scratch algorithm (`PGDN`,
  Section 4.1, `main.tex:185`).

## Main results

- `Papers.arxiv_2308_14493.pgdClique4Sum_eq` through `pgdPathSum_eq`: the six exact
  combinatorial identities relating edge-local sums to global induced 4-graphlet counts.
- `Papers.arxiv_2308_14493.pgd_eq_graphlet4Freq`: exactness of `pgd` on every finite simple
  graph (`pgd G = graphlet4Freq G`).
- `Papers.arxiv_2308_14493.pgdn_correct`: correctness of the baseline algorithm `PGDN`.
-/

public section

namespace Papers.arxiv_2308_14493

open SimpleGraph

section PerEdgeDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Common neighbors $T_e = N(u) \cap N(v)$ of vertices `u` and `v`. -/
@[expose]
def commonNeighbors (u v : V) : Finset V :=
  G.neighborFinset u ∩ G.neighborFinset v

/-- Neighbors of `u` outside $N(v) \cup \{v\}$: $S_u = N(u) \setminus (N(v) \cup \{v\})$. -/
@[expose]
def leftOnlyNeighbors (u v : V) : Finset V :=
  (G.neighborFinset u \ G.neighborFinset v).erase v

/-- Neighbors of `v` outside $N(u) \cup \{u\}$: $S_v = N(v) \setminus (N(u) \cup \{u\})$. -/
@[expose]
def rightOnlyNeighbors (u v : V) : Finset V :=
  (G.neighborFinset v \ G.neighborFinset u).erase u

/-- Membership characterization for `commonNeighbors`. -/
theorem mem_commonNeighbors {u v w : V} :
    w ∈ commonNeighbors G u v ↔ G.Adj u w ∧ G.Adj v w := by
  simp [commonNeighbors, SimpleGraph.mem_neighborFinset]

/-- Membership characterization for `leftOnlyNeighbors`. -/
theorem mem_leftOnlyNeighbors {u v w : V} :
    w ∈ leftOnlyNeighbors G u v ↔ w ≠ v ∧ G.Adj u w ∧ ¬G.Adj v w := by
  simp [leftOnlyNeighbors, SimpleGraph.mem_neighborFinset]

/-- Membership characterization for `rightOnlyNeighbors`. -/
theorem mem_rightOnlyNeighbors {u v w : V} :
    w ∈ rightOnlyNeighbors G u v ↔ w ≠ u ∧ G.Adj v w ∧ ¬G.Adj u w := by
  simp [rightOnlyNeighbors, SimpleGraph.mem_neighborFinset]

/-- PGD 4-clique edge sum: counts ordered quadruples $(u, v, w_1, w_2)$ with `u ~ v`,
`w₁, w₂ ∈ T(u, v)`, and `w₁ ~ w₂` (equals $24 \cdot \#K_4$). -/
@[expose]
def pgdClique4Sum : ℕ :=
  ∑ u : V, ∑ v ∈ G.neighborFinset u,
    ∑ w₁ ∈ commonNeighbors G u v, ((commonNeighbors G u v).filter (G.Adj w₁)).card

/-- PGD 4-cycle edge sum: counts ordered quadruples $(u, v, w_1, w_2)$ with `u ~ v`,
`w₁ ∈ S_u`, `w₂ ∈ S_v`, and `w₁ ~ w₂` (equals $8 \cdot \#C_4$). -/
@[expose]
def pgdCycle4Sum : ℕ :=
  ∑ u : V, ∑ v ∈ G.neighborFinset u,
    ∑ w₁ ∈ leftOnlyNeighbors G u v, ((rightOnlyNeighbors G u v).filter (G.Adj w₁)).card

/-- PGD common-neighbor pair sum: $\sum_{u \sim v} |T(u,v)|(|T(u,v)| - 1)$
(equals $4 \cdot \#\mathrm{diamond} + 24 \cdot \#K_4$). -/
@[expose]
def pgdTriPairSum : ℕ :=
  ∑ u : V, ∑ v ∈ G.neighborFinset u,
    (commonNeighbors G u v).card * ((commonNeighbors G u v).card - 1)

/-- PGD triangle-star sum: $\sum_{u \sim v} |T(u,v)| \cdot |S_u|$
(equals $2 \cdot \#\mathrm{paw} + 4 \cdot \#\mathrm{diamond}$). -/
@[expose]
def pgdTriStarSum : ℕ :=
  ∑ u : V, ∑ v ∈ G.neighborFinset u,
    (commonNeighbors G u v).card * (leftOnlyNeighbors G u v).card

/-- PGD star-pair sum: $\sum_{u \sim v} |S_u|(|S_u| - 1)$
(equals $6 \cdot \#K_{1,3} + 2 \cdot \#\mathrm{paw}$). -/
@[expose]
def pgdStarPairSum : ℕ :=
  ∑ u : V, ∑ v ∈ G.neighborFinset u,
    (leftOnlyNeighbors G u v).card * ((leftOnlyNeighbors G u v).card - 1)

/-- PGD path sum: $\sum_{u \sim v} |S_u| \cdot |S_v|$
(equals $2 \cdot \#P_4 + 8 \cdot \#C_4$). -/
@[expose]
def pgdPathSum : ℕ :=
  ∑ u : V, ∑ v ∈ G.neighborFinset u,
    (leftOnlyNeighbors G u v).card * (rightOnlyNeighbors G u v).card

/-- The static **PGD** 4-node graphlet counting algorithm (`main.tex:166-168`):
computes all six induced 4-node graphlet frequencies via edge-local counts and
combinatorial equations. -/
@[expose]
def pgd : Graphlet4 → ℕ
  | .clique4 => pgdClique4Sum G / 24
  | .cycle4 => pgdCycle4Sum G / 8
  | .diamond => (pgdTriPairSum G - pgdClique4Sum G) / 4
  | .tailedTriangle => (pgdTriStarSum G - (pgdTriPairSum G - pgdClique4Sum G)) / 2
  | .star3 =>
      (pgdStarPairSum G - (pgdTriStarSum G - (pgdTriPairSum G - pgdClique4Sum G))) / 6
  | .path3 => (pgdPathSum G - pgdCycle4Sum G) / 2

/-- Integer-valued output of `pgd` for signed delta updates. -/
@[expose]
def pgdInt : Graphlet4 → ℤ :=
  fun g ↦ (pgd G g : ℤ)

/-- Baseline algorithm `PGDN` (Section 4.1, `main.tex:185`): recomputes global 4-node graphlet
counts from scratch on the updated graph using `pgd`. -/
@[expose]
def pgdn (G' : SimpleGraph V) [DecidableRel G'.Adj] : Graphlet4 → ℕ :=
  pgd G'

end PerEdgeDefs

/-! ### Double-Counting Master Theorem for 4-Vertex Quadruple Patterns -/

section DoubleCounting

private lemma card_quad_filter_eq_sum_graphlet4 {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    (P : V → V → V → V → Prop) [DecidablePred fun q : V × V × V × V ↦ P q.1 q.2.1 q.2.2.1 q.2.2.2]
    (Pfin : SimpleGraph (Fin 4) → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Prop)
    [∀ g : Graphlet4, DecidablePred fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
      Pfin g.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2]
    (hdist : ∀ a b c d, P a b c d → a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (hconn : ∀ a b c d, P a b c d → (G.induce ({a, b, c, d} : Set V)).Connected)
    (hiso : ∀ {S : Finset V} {g : Graphlet4} (e : g.toSimpleGraph ≃g G.induce (S : Set V))
      (x₁ x₂ x₃ x₄ : Fin 4),
      Pfin g.toSimpleGraph x₁ x₂ x₃ x₄ ↔ P (e x₁).1 (e x₂).1 (e x₃).1 (e x₄).1) :
    (Finset.univ.filter fun q : V × V × V × V ↦ P q.1 q.2.1 q.2.2.1 q.2.2.2).card =
      ∑ g : Graphlet4,
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          Pfin g.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card * graphlet4Freq G g := by
  classical
  let Q : Finset (V × V × V × V) :=
    Finset.univ.filter fun q ↦ P q.1 q.2.1 q.2.2.1 q.2.2.2
  let supp : V × V × V × V → Finset V := fun q ↦ {q.1, q.2.1, q.2.2.1, q.2.2.2}
  let conn4 : Finset (Finset V) :=
    Finset.univ.filter fun S : Finset V ↦ S.card = 4 ∧ (G.induce (S : Set V)).Connected
  have hsupp_mem : ∀ q ∈ Q, supp q ∈ conn4 := by
    intro ⟨a, b, c, d⟩ hq
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hdist a b c d hq
    simp only [conn4, supp, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · simp [Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]
    · have hcoe : (({a, b, c, d} : Finset V) : Set V) = {a, b, c, d} := by simp
      rw [hcoe]
      exact hconn a b c d hq
  have hfib_sum : Q.card = ∑ S ∈ conn4, (Q.filter fun q ↦ supp q = S).card :=
    Finset.card_eq_sum_card_fiberwise hsupp_mem
  have hfiber_card : ∀ S ∈ conn4, ∀ g : Graphlet4,
      Nonempty (g.toSimpleGraph ≃g G.induce (S : Set V)) →
      (Q.filter fun q ↦ supp q = S).card =
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          Pfin g.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card := by
    intro S hS g ⟨e⟩
    simp only [conn4, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    let mapQ : Fin 4 × Fin 4 × Fin 4 × Fin 4 → V × V × V × V :=
      fun x ↦ ((e x.1).1, (e x.2.1).1, (e x.2.2.1).1, (e x.2.2.2).1)
    symm
    refine Finset.card_bij (fun x _ ↦ mapQ x) ?_ ?_ ?_
    · intro ⟨x₁, x₂, x₃, x₄⟩ hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hP : P (e x₁).1 (e x₂).1 (e x₃).1 (e x₄).1 := (hiso e x₁ x₂ x₃ x₄).mp hx
      obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hdist _ _ _ _ hP
      simp only [Q, mapQ, supp, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hP, Finset.eq_of_subset_of_card_le ?_ ?_⟩
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact (e x₁).2
        · exact (e x₂).2
        · exact (e x₃).2
        · exact (e x₄).2
      · rw [hS.1]
        simp [Finset.card_insert_of_notMem, h12, h13, h14, h23, h24, h34]
    · intro ⟨x₁, x₂, x₃, x₄⟩ _ ⟨y₁, y₂, y₃, y₄⟩ _ hEq
      simp only [mapQ, Prod.mk.injEq] at hEq
      have h1 : x₁ = y₁ := e.injective (Subtype.ext hEq.1)
      have h2 : x₂ = y₂ := e.injective (Subtype.ext hEq.2.1)
      have h3 : x₃ = y₃ := e.injective (Subtype.ext hEq.2.2.1)
      have h4 : x₄ = y₄ := e.injective (Subtype.ext hEq.2.2.2)
      subst h1; subst h2; subst h3; subst h4; rfl
    · intro ⟨a, b, c, d⟩ hq
      simp only [Q, supp, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have ha : a ∈ S := by rw [← hq.2]; simp
      have hb : b ∈ S := by rw [← hq.2]; simp
      have hc : c ∈ S := by rw [← hq.2]; simp
      have hd : d ∈ S := by rw [← hq.2]; simp
      refine ⟨(e.symm ⟨a, ha⟩, e.symm ⟨b, hb⟩, e.symm ⟨c, hc⟩, e.symm ⟨d, hd⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hiso e]
        simp only [RelIso.apply_symm_apply]
        exact hq.1
      · simp [mapQ]
  let cls (g : Graphlet4) : Finset (Finset V) :=
    Finset.univ.filter fun S : Finset V ↦ Nonempty (g.toSimpleGraph ≃g G.induce (S : Set V))
  have hconn4_eq : conn4 = Finset.univ.biUnion cls := by
    ext S
    simp only [conn4, cls, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hcard, hconnS⟩
      have hcard' : Fintype.card (S : Set V) = 4 := by
        simpa [Fintype.card_coe] using hcard
      obtain ⟨g, hg, _⟩ := existsUnique_graphlet4_iso (G.induce (S : Set V)) hcard' hconnS
      exact ⟨g, hg⟩
    · rintro ⟨g, ⟨e⟩⟩
      refine ⟨?_, ?_⟩
      · have hcard := Fintype.card_congr e.toEquiv
        simpa [Fintype.card_coe] using hcard.symm
      · exact e.connected_iff.mp g.connected
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset Graphlet4) cls := by
    intro g₁ _ g₂ _ hne
    change Disjoint (cls g₁) (cls g₂)
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
    obtain ⟨e₁⟩ := hS₁
    obtain ⟨e₂⟩ := hS₂
    exact (Graphlet4.not_iso_of_ne hne).false (e₁.trans e₂.symm)
  calc
    Q.card = ∑ S ∈ conn4, (Q.filter fun q ↦ supp q = S).card := hfib_sum
    _ = ∑ g : Graphlet4, ∑ S ∈ cls g, (Q.filter fun q ↦ supp q = S).card := by
      rw [hconn4_eq, Finset.sum_biUnion hdisj]
    _ = ∑ g : Graphlet4,
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          Pfin g.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card * graphlet4Freq G g := by
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hconst : ∀ S ∈ cls g, (Q.filter fun q ↦ supp q = S).card =
          (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
            Pfin g.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card := by
        intro S hS
        have hSconn : S ∈ conn4 := by
          rw [hconn4_eq]
          exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, hS⟩
        simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        exact hfiber_card S hSconn g hS
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm,
        graphlet4Freq_eq_inducedCopyCount, inducedCopyCount_eq_card_finset]

private lemma connected_induce_quad {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hc : G.Adj a c ∨ G.Adj b c) (hd : G.Adj a d ∨ G.Adj b d) :
    (G.induce ({a, b, c, d} : Set V)).Connected := by
  let S : Set V := {a, b, c, d}
  have haS : a ∈ S := by simp [S]
  have hbS : b ∈ S := by simp [S]
  have habS : (G.induce S).Adj ⟨a, haS⟩ ⟨b, hbS⟩ := hab
  have hreach : ∀ x : S, (G.induce S).Reachable ⟨a, haS⟩ x := by
    intro ⟨x, hx⟩
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact .rfl
    · exact habS.reachable
    · rcases hc with hac | hbc
      · exact (show (G.induce S).Adj ⟨a, haS⟩ ⟨x, hx⟩ from hac).reachable
      · exact habS.reachable.trans (show (G.induce S).Adj ⟨b, hbS⟩ ⟨x, hx⟩ from hbc).reachable
    · rcases hd with had | hbd
      · exact (show (G.induce S).Adj ⟨a, haS⟩ ⟨x, hx⟩ from had).reachable
      · exact habS.reachable.trans (show (G.induce S).Adj ⟨b, hbS⟩ ⟨x, hx⟩ from hbd).reachable
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

private lemma sum_nested_filter_eq_quad_card {V : Type*} [Fintype V]
    (s₁ : V → Finset V) (s₂ : V → V → Finset V) (s₃ : V → V → V → Finset V)
    (P : V → V → V → V → Prop) [DecidablePred fun q : V × V × V × V ↦ P q.1 q.2.1 q.2.2.1 q.2.2.2]
    (hiff : ∀ a b c d, P a b c d ↔ b ∈ s₁ a ∧ c ∈ s₂ a b ∧ d ∈ s₃ a b c) :
    (∑ a : V, ∑ b ∈ s₁ a, ∑ c ∈ s₂ a b, (s₃ a b c).card) =
      (Finset.univ.filter fun q : V × V × V × V ↦ P q.1 q.2.1 q.2.2.1 q.2.2.2).card := by
  classical
  rw [Finset.card_filter]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  calc
    ∑ b ∈ s₁ a, ∑ c ∈ s₂ a b, (s₃ a b c).card
        = ∑ b : V, if b ∈ s₁ a then ∑ c ∈ s₂ a b, (s₃ a b c).card else 0 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ b : V, ∑ c : V, ∑ d : V, if P a b c d then 1 else 0 := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hb : b ∈ s₁ a
      · simp only [hb, ite_true]
        calc
          ∑ c ∈ s₂ a b, (s₃ a b c).card
              = ∑ c : V, if c ∈ s₂ a b then (s₃ a b c).card else 0 := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ = ∑ c : V, ∑ d : V, if P a b c d then 1 else 0 := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            by_cases hc : c ∈ s₂ a b
            · simp only [hc, ite_true]
              calc
                (s₃ a b c).card = ∑ d : V, if d ∈ s₃ a b c then 1 else 0 := by
                  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
                _ = ∑ d : V, if P a b c d then 1 else 0 := by
                  refine Finset.sum_congr rfl fun d _ ↦ ?_
                  simp only [hiff, hb, hc, true_and]
            · simp only [hc, ite_false]
              symm
              refine Finset.sum_eq_zero fun d _ ↦ ?_
              simp only [hiff, hb, hc, false_and, and_false, ite_false]
      · simp only [hb, ite_false]
        symm
        refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
        simp only [hiff, hb, false_and, ite_false]
    _ = _ := by
      refine Finset.sum_congr rfl fun x _ ↦
        Finset.sum_congr rfl fun y _ ↦
          Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases h : P a x y z <;> simp [h]

private lemma card_mul_card_sub_one_eq_sum_erase {α : Type*} [DecidableEq α] (s : Finset α) :
    s.card * (s.card - 1) = ∑ x ∈ s, (s.erase x).card := by
  have hconst : ∀ x ∈ s, (s.erase x).card = s.card - 1 := fun x hx ↦ Finset.card_erase_of_mem hx
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

private lemma card_mul_card_eq_sum_card {α : Type*} (s t : Finset α) :
    s.card * t.card = ∑ _x ∈ s, t.card := by
  simp

private lemma sum_graphlet4_eq (f : Graphlet4 → ℕ) :
    ∑ g : Graphlet4, f g =
      f .path3 + f .star3 + f .cycle4 + f .tailedTriangle + f .diamond + f .clique4 := by
  change (Finset.univ : Finset Graphlet4).sum f = _
  have huniv : (Finset.univ : Finset Graphlet4) =
      {.path3, .star3, .cycle4, .tailedTriangle, .diamond, .clique4} := rfl
  rw [huniv]
  simp [Finset.sum_insert, add_assoc]

private lemma iso_val_eq_iff {V : Type*} {G : SimpleGraph V} {S : Finset V} {g : Graphlet4}
    (e : g.toSimpleGraph ≃g G.induce (S : Set V)) (u v : Fin 4) :
    (e u).1 = (e v).1 ↔ u = v :=
  ⟨fun h ↦ e.injective (Subtype.ext h), fun h ↦ by rw [h]⟩

private lemma iso_adj_iff {V : Type*} {G : SimpleGraph V} {S : Finset V} {g : Graphlet4}
    (e : g.toSimpleGraph ≃g G.induce (S : Set V)) (u v : Fin 4) :
    G.Adj (e u).1 (e v).1 ↔ g.toSimpleGraph.Adj u v :=
  e.map_rel_iff

/-! ### Exact PGD Combinatorial Identities -/

section Identities

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def qClique4 {X : Type*} (H : SimpleGraph X) (a b c d : X) : Prop :=
  H.Adj a b ∧ H.Adj a c ∧ H.Adj b c ∧ H.Adj a d ∧ H.Adj b d ∧ H.Adj c d

private def qCycle4 {X : Type*} (H : SimpleGraph X) (a b c d : X) : Prop :=
  H.Adj a b ∧ (c ≠ b ∧ H.Adj a c ∧ ¬H.Adj b c) ∧
    (d ≠ a ∧ H.Adj b d ∧ ¬H.Adj a d) ∧ H.Adj c d

private def qTriPair {X : Type*} (H : SimpleGraph X) (a b c d : X) : Prop :=
  H.Adj a b ∧ (H.Adj a c ∧ H.Adj b c) ∧ (H.Adj a d ∧ H.Adj b d) ∧ d ≠ c

private def qTriStar {X : Type*} (H : SimpleGraph X) (a b c d : X) : Prop :=
  H.Adj a b ∧ (H.Adj a c ∧ H.Adj b c) ∧ (d ≠ b ∧ H.Adj a d ∧ ¬H.Adj b d)

private def qStarPair {X : Type*} (H : SimpleGraph X) (a b c d : X) : Prop :=
  H.Adj a b ∧ (c ≠ b ∧ H.Adj a c ∧ ¬H.Adj b c) ∧
    (d ≠ b ∧ H.Adj a d ∧ ¬H.Adj b d) ∧ d ≠ c

private def qPath {X : Type*} (H : SimpleGraph X) (a b c d : X) : Prop :=
  H.Adj a b ∧ (c ≠ b ∧ H.Adj a c ∧ ¬H.Adj b c) ∧ (d ≠ a ∧ H.Adj b d ∧ ¬H.Adj a d)

private instance instDecQClique4 {X : Type*} (H : SimpleGraph X) [DecidableRel H.Adj]
    (a b c d : X) : Decidable (qClique4 H a b c d) := by
  unfold qClique4; infer_instance

private instance instDecQCycle4 {X : Type*} [DecidableEq X] (H : SimpleGraph X)
    [DecidableRel H.Adj] (a b c d : X) : Decidable (qCycle4 H a b c d) := by
  unfold qCycle4; infer_instance

private instance instDecQTriPair {X : Type*} [DecidableEq X] (H : SimpleGraph X)
    [DecidableRel H.Adj] (a b c d : X) : Decidable (qTriPair H a b c d) := by
  unfold qTriPair; infer_instance

private instance instDecQTriStar {X : Type*} [DecidableEq X] (H : SimpleGraph X)
    [DecidableRel H.Adj] (a b c d : X) : Decidable (qTriStar H a b c d) := by
  unfold qTriStar; infer_instance

private instance instDecQStarPair {X : Type*} [DecidableEq X] (H : SimpleGraph X)
    [DecidableRel H.Adj] (a b c d : X) : Decidable (qStarPair H a b c d) := by
  unfold qStarPair; infer_instance

private instance instDecQPath {X : Type*} [DecidableEq X] (H : SimpleGraph X)
    [DecidableRel H.Adj] (a b c d : X) : Decidable (qPath H a b c d) := by
  unfold qPath; infer_instance

/-- **PGD 4-clique identity**: `pgdClique4Sum G = 24 * graphlet4Freq G .clique4`. -/
theorem pgdClique4Sum_eq :
    pgdClique4Sum G = 24 * graphlet4Freq G .clique4 := by
  have hsum : pgdClique4Sum G =
      (Finset.univ.filter fun q : V × V × V × V ↦
        qClique4 G q.1 q.2.1 q.2.2.1 q.2.2.2).card := by
    refine sum_nested_filter_eq_quad_card (fun u ↦ G.neighborFinset u) (commonNeighbors G)
      (fun u v w₁ ↦ (commonNeighbors G u v).filter (G.Adj w₁)) (qClique4 G) ?_
    intro a b c d
    simp only [qClique4, SimpleGraph.mem_neighborFinset, mem_commonNeighbors, Finset.mem_filter]
    tauto
  rw [hsum, card_quad_filter_eq_sum_graphlet4 G (qClique4 G) qClique4]
  · rw [sum_graphlet4_eq]
    have hmult :
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qClique4 Graphlet4.path3.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qClique4 Graphlet4.star3.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qClique4 Graphlet4.cycle4.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qClique4 Graphlet4.tailedTriangle.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qClique4 Graphlet4.diamond.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qClique4 Graphlet4.clique4.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 24 := by
      decide
    rw [hmult.1, hmult.2.1, hmult.2.2.1, hmult.2.2.2.1, hmult.2.2.2.2.1, hmult.2.2.2.2.2]
    omega
  · intro a b c d ⟨hab, hac, hbc, had, hbd, hcd⟩
    exact ⟨hab.ne, hac.ne, had.ne, hbc.ne, hbd.ne, hcd.ne⟩
  · intro a b c d ⟨hab, hac, _, had, _, _⟩
    exact connected_induce_quad hab (Or.inl hac) (Or.inl had)
  · intro S g e x₁ x₂ x₃ x₄
    simp only [qClique4, iso_adj_iff]

/-- **PGD 4-cycle identity**: `pgdCycle4Sum G = 8 * graphlet4Freq G .cycle4`. -/
theorem pgdCycle4Sum_eq :
    pgdCycle4Sum G = 8 * graphlet4Freq G .cycle4 := by
  have hsum : pgdCycle4Sum G =
      (Finset.univ.filter fun q : V × V × V × V ↦
        qCycle4 G q.1 q.2.1 q.2.2.1 q.2.2.2).card := by
    refine sum_nested_filter_eq_quad_card (fun u ↦ G.neighborFinset u) (leftOnlyNeighbors G)
      (fun u v w₁ ↦ (rightOnlyNeighbors G u v).filter (G.Adj w₁)) (qCycle4 G) ?_
    intro a b c d
    simp only [qCycle4, SimpleGraph.mem_neighborFinset, mem_leftOnlyNeighbors,
      mem_rightOnlyNeighbors, Finset.mem_filter]
  rw [hsum, card_quad_filter_eq_sum_graphlet4 G (qCycle4 G) qCycle4]
  · rw [sum_graphlet4_eq]
    have hmult :
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qCycle4 Graphlet4.path3.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qCycle4 Graphlet4.star3.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qCycle4 Graphlet4.cycle4.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 8 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qCycle4 Graphlet4.tailedTriangle.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qCycle4 Graphlet4.diamond.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qCycle4 Graphlet4.clique4.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 := by
      decide
    rw [hmult.1, hmult.2.1, hmult.2.2.1, hmult.2.2.2.1, hmult.2.2.2.2.1, hmult.2.2.2.2.2]
    omega
  · intro a b c d ⟨hab, ⟨hcb, hac, _⟩, ⟨hda, hbd, _⟩, hcd⟩
    exact ⟨hab.ne, hac.ne, hda.symm, hcb.symm, hbd.ne, hcd.ne⟩
  · intro a b c d ⟨hab, ⟨_, hac, _⟩, ⟨_, hbd, _⟩, _⟩
    exact connected_induce_quad hab (Or.inl hac) (Or.inr hbd)
  · intro S g e x₁ x₂ x₃ x₄
    simp only [qCycle4, iso_adj_iff, ne_eq, iso_val_eq_iff]

/-- **PGD common-neighbor pair identity**:
`pgdTriPairSum G = 4 * graphlet4Freq G .diamond + 24 * graphlet4Freq G .clique4`. -/
theorem pgdTriPairSum_eq :
    pgdTriPairSum G = 4 * graphlet4Freq G .diamond + 24 * graphlet4Freq G .clique4 := by
  have hsum : pgdTriPairSum G =
      (Finset.univ.filter fun q : V × V × V × V ↦
        qTriPair G q.1 q.2.1 q.2.2.1 q.2.2.2).card := by
    have hrew : pgdTriPairSum G =
        ∑ u : V, ∑ v ∈ G.neighborFinset u,
          ∑ w₁ ∈ commonNeighbors G u v, ((commonNeighbors G u v).erase w₁).card := by
      unfold pgdTriPairSum
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      exact card_mul_card_sub_one_eq_sum_erase (commonNeighbors G u v)
    rw [hrew]
    refine sum_nested_filter_eq_quad_card (fun u ↦ G.neighborFinset u) (commonNeighbors G)
      (fun u v w₁ ↦ (commonNeighbors G u v).erase w₁) (qTriPair G) ?_
    intro a b c d
    simp only [qTriPair, SimpleGraph.mem_neighborFinset, mem_commonNeighbors, Finset.mem_erase]
    tauto
  rw [hsum, card_quad_filter_eq_sum_graphlet4 G (qTriPair G) qTriPair]
  · rw [sum_graphlet4_eq]
    have hmult :
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qTriPair Graphlet4.path3.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qTriPair Graphlet4.star3.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qTriPair Graphlet4.cycle4.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qTriPair Graphlet4.tailedTriangle.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qTriPair Graphlet4.diamond.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 4 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qTriPair Graphlet4.clique4.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 24 := by
      decide
    rw [hmult.1, hmult.2.1, hmult.2.2.1, hmult.2.2.2.1, hmult.2.2.2.2.1, hmult.2.2.2.2.2]
    omega
  · intro a b c d ⟨hab, ⟨hac, hbc⟩, ⟨had, hbd⟩, hdc⟩
    exact ⟨hab.ne, hac.ne, had.ne, hbc.ne, hbd.ne, hdc.symm⟩
  · intro a b c d ⟨hab, ⟨hac, _⟩, ⟨had, _⟩, _⟩
    exact connected_induce_quad hab (Or.inl hac) (Or.inl had)
  · intro S g e x₁ x₂ x₃ x₄
    simp only [qTriPair, iso_adj_iff, ne_eq, iso_val_eq_iff]

/-- **PGD triangle-star identity**:
`pgdTriStarSum G = 2 * graphlet4Freq G .tailedTriangle + 4 * graphlet4Freq G .diamond`. -/
theorem pgdTriStarSum_eq :
    pgdTriStarSum G = 2 * graphlet4Freq G .tailedTriangle + 4 * graphlet4Freq G .diamond := by
  have hsum : pgdTriStarSum G =
      (Finset.univ.filter fun q : V × V × V × V ↦
        qTriStar G q.1 q.2.1 q.2.2.1 q.2.2.2).card := by
    have hrew : pgdTriStarSum G =
        ∑ u : V, ∑ v ∈ G.neighborFinset u,
          ∑ _w₁ ∈ commonNeighbors G u v, (leftOnlyNeighbors G u v).card := by
      unfold pgdTriStarSum
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      exact card_mul_card_eq_sum_card (commonNeighbors G u v) (leftOnlyNeighbors G u v)
    rw [hrew]
    refine sum_nested_filter_eq_quad_card (fun u ↦ G.neighborFinset u) (commonNeighbors G)
      (fun u v _ ↦ leftOnlyNeighbors G u v) (qTriStar G) ?_
    intro a b c d
    simp only [qTriStar, SimpleGraph.mem_neighborFinset, mem_commonNeighbors, mem_leftOnlyNeighbors]
  rw [hsum, card_quad_filter_eq_sum_graphlet4 G (qTriStar G) qTriStar]
  · rw [sum_graphlet4_eq]
    have hmult :
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qTriStar Graphlet4.path3.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qTriStar Graphlet4.star3.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qTriStar Graphlet4.cycle4.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qTriStar Graphlet4.tailedTriangle.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 2 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qTriStar Graphlet4.diamond.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 4 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qTriStar Graphlet4.clique4.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 := by
      decide
    rw [hmult.1, hmult.2.1, hmult.2.2.1, hmult.2.2.2.1, hmult.2.2.2.2.1, hmult.2.2.2.2.2]
    omega
  · intro a b c d ⟨hab, ⟨hac, hbc⟩, ⟨hdb, had, hnbd⟩⟩
    exact ⟨hab.ne, hac.ne, had.ne, hbc.ne, hdb.symm, fun hcd ↦ hnbd (hcd ▸ hbc)⟩
  · intro a b c d ⟨hab, ⟨hac, _⟩, ⟨_, had, _⟩⟩
    exact connected_induce_quad hab (Or.inl hac) (Or.inl had)
  · intro S g e x₁ x₂ x₃ x₄
    simp only [qTriStar, iso_adj_iff, ne_eq, iso_val_eq_iff]

/-- **PGD star-pair identity**:
`pgdStarPairSum G = 6 * graphlet4Freq G .star3 + 2 * graphlet4Freq G .tailedTriangle`. -/
theorem pgdStarPairSum_eq :
    pgdStarPairSum G = 6 * graphlet4Freq G .star3 + 2 * graphlet4Freq G .tailedTriangle := by
  have hsum : pgdStarPairSum G =
      (Finset.univ.filter fun q : V × V × V × V ↦
        qStarPair G q.1 q.2.1 q.2.2.1 q.2.2.2).card := by
    have hrew : pgdStarPairSum G =
        ∑ u : V, ∑ v ∈ G.neighborFinset u,
          ∑ w₁ ∈ leftOnlyNeighbors G u v, ((leftOnlyNeighbors G u v).erase w₁).card := by
      unfold pgdStarPairSum
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      exact card_mul_card_sub_one_eq_sum_erase (leftOnlyNeighbors G u v)
    rw [hrew]
    refine sum_nested_filter_eq_quad_card (fun u ↦ G.neighborFinset u) (leftOnlyNeighbors G)
      (fun u v w₁ ↦ (leftOnlyNeighbors G u v).erase w₁) (qStarPair G) ?_
    intro a b c d
    simp only [qStarPair, SimpleGraph.mem_neighborFinset, mem_leftOnlyNeighbors, Finset.mem_erase]
    tauto
  rw [hsum, card_quad_filter_eq_sum_graphlet4 G (qStarPair G) qStarPair]
  · rw [sum_graphlet4_eq]
    have hmult :
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qStarPair Graphlet4.path3.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qStarPair Graphlet4.star3.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 6 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qStarPair Graphlet4.cycle4.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qStarPair Graphlet4.tailedTriangle.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 2 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qStarPair Graphlet4.diamond.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qStarPair Graphlet4.clique4.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 := by
      decide
    rw [hmult.1, hmult.2.1, hmult.2.2.1, hmult.2.2.2.1, hmult.2.2.2.2.1, hmult.2.2.2.2.2]
    omega
  · intro a b c d ⟨hab, ⟨hcb, hac, _⟩, ⟨hdb, had, _⟩, hdc⟩
    exact ⟨hab.ne, hac.ne, had.ne, hcb.symm, hdb.symm, hdc.symm⟩
  · intro a b c d ⟨hab, ⟨_, hac, _⟩, ⟨_, had, _⟩, _⟩
    exact connected_induce_quad hab (Or.inl hac) (Or.inl had)
  · intro S g e x₁ x₂ x₃ x₄
    simp only [qStarPair, iso_adj_iff, ne_eq, iso_val_eq_iff]

/-- **PGD path identity**:
`pgdPathSum G = 2 * graphlet4Freq G .path3 + 8 * graphlet4Freq G .cycle4`. -/
theorem pgdPathSum_eq :
    pgdPathSum G = 2 * graphlet4Freq G .path3 + 8 * graphlet4Freq G .cycle4 := by
  have hsum : pgdPathSum G =
      (Finset.univ.filter fun q : V × V × V × V ↦
        qPath G q.1 q.2.1 q.2.2.1 q.2.2.2).card := by
    have hrew : pgdPathSum G =
        ∑ u : V, ∑ v ∈ G.neighborFinset u,
          ∑ _w₁ ∈ leftOnlyNeighbors G u v, (rightOnlyNeighbors G u v).card := by
      unfold pgdPathSum
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      exact card_mul_card_eq_sum_card (leftOnlyNeighbors G u v) (rightOnlyNeighbors G u v)
    rw [hrew]
    refine sum_nested_filter_eq_quad_card (fun u ↦ G.neighborFinset u) (leftOnlyNeighbors G)
      (fun u v _ ↦ rightOnlyNeighbors G u v) (qPath G) ?_
    intro a b c d
    simp only [qPath, SimpleGraph.mem_neighborFinset, mem_leftOnlyNeighbors, mem_rightOnlyNeighbors]
  rw [hsum, card_quad_filter_eq_sum_graphlet4 G (qPath G) qPath]
  · rw [sum_graphlet4_eq]
    have hmult :
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qPath Graphlet4.path3.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 2 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qPath Graphlet4.star3.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qPath Graphlet4.cycle4.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 8 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qPath Graphlet4.tailedTriangle.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qPath Graphlet4.diamond.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 ∧
        (Finset.univ.filter fun q : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦
          qPath Graphlet4.clique4.toSimpleGraph q.1 q.2.1 q.2.2.1 q.2.2.2).card = 0 := by
      decide
    rw [hmult.1, hmult.2.1, hmult.2.2.1, hmult.2.2.2.1, hmult.2.2.2.2.1, hmult.2.2.2.2.2]
    omega
  · intro a b c d ⟨hab, ⟨hcb, hac, hnbc⟩, ⟨hda, hbd, _⟩⟩
    exact ⟨hab.ne, hac.ne, hda.symm, hcb.symm, hbd.ne, fun hcd ↦ hnbc (hcd ▸ hbd)⟩
  · intro a b c d ⟨hab, ⟨_, hac, _⟩, ⟨_, hbd, _⟩⟩
    exact connected_induce_quad hab (Or.inl hac) (Or.inr hbd)
  · intro S g e x₁ x₂ x₃ x₄
    simp only [qPath, iso_adj_iff, ne_eq, iso_val_eq_iff]

/-- **Exactness of static PGD** (`main.tex:166-168`): for every finite simple graph `G` and every
connected 4-node graphlet `g`, `pgd G g = graphlet4Freq G g`. -/
theorem pgd_eq_graphlet4Freq (g : Graphlet4) :
    pgd G g = graphlet4Freq G g := by
  have h1 := pgdClique4Sum_eq G
  have h2 := pgdCycle4Sum_eq G
  have h3 := pgdTriPairSum_eq G
  have h4 := pgdTriStarSum_eq G
  have h5 := pgdStarPairSum_eq G
  have h6 := pgdPathSum_eq G
  cases g <;> simp only [pgd] <;> omega

/-- Integer-valued exactness of static PGD. -/
theorem pgdInt_eq_graphlet4FreqInt (g : Graphlet4) :
    pgdInt G g = graphlet4FreqInt G g := by
  rw [pgdInt, graphlet4FreqInt_eq, pgd_eq_graphlet4Freq]

/-- **Correctness of baseline `PGDN`** (Section 4.1, `main.tex:185`): recomputing from scratch on
any updated graph `G'` yields the exact global 4-node graphlet frequency vector. -/
theorem pgdn_correct (G' : SimpleGraph V) [DecidableRel G'.Adj] (g : Graphlet4) :
    pgdn G' g = graphlet4Freq G' g :=
  pgd_eq_graphlet4Freq G' g

end Identities

end DoubleCounting

end Papers.arxiv_2308_14493
