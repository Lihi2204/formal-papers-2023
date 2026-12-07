module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00501.FeedbackEdgeNum

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Section 6: Disproof & Sharp Repair of Lemma 17 (`lm:v3`) and Linear Kernel Bound

Establishes the maximal-chain decomposition underlying the Section 6 linear and quadratic kernels
(Propositions 21, 23, and 25 of `arXiv:2308.00501`):
1. **Lemma 17 (`lm:v3`, `main.tex:849–854`)**:
   - Public counterexample `lemma_v3_counterexample` on $C_3$ (`⊤ : SimpleGraph (Fin 3)`):
     minimum degree is 2 and $\mathrm{fen}(C_3) = 1$, yet $C_3$ has $1 > 3 \cdot 1 - 3 = 0$ maximal
     cycles.
   - Sharp repair `lemma_v3_repaired`: for every finite graph with minimum degree $\ge 2$,
     $|V_{\ge 3}| \le 2\,\mathrm{fen}(G) - 2$ (when nonempty), the number of maximal paths and
     cycles is at most $3\,\mathrm{fen}(G) - 3$ whenever $\mathrm{fen}(G) \ge 2$, and at most
     $3\,\mathrm{fen}(G)$ unconditionally.
2. Linear size bound `card_le_of_no_long_deg2_path`: any finite graph of minimum degree $\ge 2$
   containing no inner-degree-2 path on $L + 2$ vertices ($L \ge 3$) satisfies
   $|V| \le |E| \le 3 (L + 1) \cdot \mathrm{fen}(G)$.

## Main definitions

* `Papers.«arxiv-2308.00501».maximalChainSetoid`, `MaximalChain`: canonical equivalence relation
  on `G.edgeFinset` partitioning edges into maximal paths and maximal cycles (`main.tex:845–846`).

## Main results

* `Papers.«arxiv-2308.00501».lemma_v3_counterexample`: counterexample to the literal bound of
  `lm:v3` on $C_3$.
* `Papers.«arxiv-2308.00501».lemma_v3_repaired`: sharp repaired **Lemma 17**.
* `Papers.«arxiv-2308.00501».card_le_of_no_long_deg2_path`: linear $|V|, |E|$ kernel bound.
-/

public section

namespace Papers.arxiv_2308_00501

open SimpleGraph

variable {V : Type*}

/-! ### Degree-sum identity, maximal paths & cycles, and Lemma 17 (`lm:v3`) -/

/-- Exact degree-excess identity for graphs with minimum degree at least 2:
`∑ v, (deg(v) - 2) + 2 * ω(G) = 2 * SimpleGraph.fesNum G`. -/
theorem sum_degree_sub_two_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 2 ≤ G.degree v) :
    (∑ v : V, (G.degree v - 2)) + 2 * Nat.card G.ConnectedComponent = 2 * SimpleGraph.fesNum G := by
  have hsum : (∑ v : V, (G.degree v - 2)) + 2 * Fintype.card V = 2 * G.edgeFinset.card := by
    have h1 : ∑ v : V, ((G.degree v - 2) + 2) = ∑ v : V, G.degree v :=
      Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hmin v)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
      G.sum_degrees_eq_twice_card_edges] at h1
    exact h1
  have hcyc := SimpleGraph.fesNum_add_card_verts G
  omega

/-- First part of Lemma 17 (`lm:v3`, `main.tex:852`): in any nonempty graph with minimum degree
at least 2, `|V_{≥3}| ≤ 2 * SimpleGraph.fesNum G - 2` (and `1 ≤ SimpleGraph.fesNum G`). -/
theorem card_deg_ge_three_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 2 ≤ G.degree v) :
    (Finset.univ.filter fun v : V => 3 ≤ G.degree v).card ≤ 2 * SimpleGraph.fesNum G ∧
    (Nonempty V →
      (Finset.univ.filter fun v : V => 3 ≤ G.degree v).card ≤ 2 * SimpleGraph.fesNum G - 2 ∧
      1 ≤ SimpleGraph.fesNum G) := by
  have hsum := sum_degree_sub_two_eq G hmin
  have hle : (Finset.univ.filter fun v : V => 3 ≤ G.degree v).card ≤ ∑ v : V, (G.degree v - 2) := by
    calc (Finset.univ.filter fun v : V => 3 ≤ G.degree v).card
        = ∑ _v ∈ Finset.univ.filter (fun v : V => 3 ≤ G.degree v), 1 := by simp
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v : V => 3 ≤ G.degree v), (G.degree v - 2) := by
          refine Finset.sum_le_sum fun v hv => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv; omega
      _ ≤ ∑ v : V, (G.degree v - 2) := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  refine ⟨by omega, fun hne => ?_⟩
  have hcc_pos : 1 ≤ Nat.card G.ConnectedComponent := by
    have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk (Classical.arbitrary V)⟩
    have : Finite G.ConnectedComponent :=
      Finite.of_surjective _ (fun c => c.ind fun v => ⟨v, rfl⟩)
    exact Nat.card_pos
  exact ⟨by omega, by omega⟩

/-- Two edges of `G` are immediately chained if they share a degree-2 vertex. -/
def ShareDegTwo [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e₁ e₂ : G.edgeFinset) : Prop :=
  ∃ v : V, G.degree v = 2 ∧ v ∈ e₁.1 ∧ v ∈ e₂.1

/-- Equivalence relation on `G.edgeFinset` generated by sharing a degree-2 vertex: its equivalence
classes are precisely the maximal paths and maximal cycles of `G` (`main.tex:845–846`). -/
def maximalChainSetoid [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Setoid G.edgeFinset where
  r := Relation.EqvGen (ShareDegTwo G)
  iseqv := Relation.EqvGen.is_equivalence _

/-- The type of maximal paths and maximal cycles of `G` (`main.tex:845–846`). -/
abbrev MaximalChain [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :=
  Quotient (maximalChainSetoid G)

/-- **Counterexample to the literal statement of Lemma 17 (`lm:v3`, `main.tex:849–854`)**:
The triangle $C_3$ (`⊤ : SimpleGraph (Fin 3)`) has minimum degree $2$ and
$\mathrm{fen}(C_3) = 1$, yet possesses $1$ maximal cycle while $3\,\mathrm{fen}(C_3) - 3 = 0$. -/
theorem lemma_v3_counterexample :
    let G : SimpleGraph (Fin 3) := ⊤
    (∀ v : Fin 3, 2 ≤ G.degree v) ∧
    SimpleGraph.fesNum G = 1 ∧
    Nat.card (MaximalChain G) = 1 ∧
    3 * SimpleGraph.fesNum G - 3 < Nat.card (MaximalChain G) := by
  let G : SimpleGraph (Fin 3) := ⊤
  have hdeg : ∀ v : Fin 3, G.degree v = 2 := fun v => by fin_cases v <;> decide
  have hfen : SimpleGraph.fesNum G = 1 := by
    have hcyc := SimpleGraph.fesNum_add_card_verts G
    have hE : G.edgeFinset.card = 3 := by decide
    have hCC : Nat.card G.ConnectedComponent = 1 := by
      have : Subsingleton G.ConnectedComponent :=
        ⟨fun a b => a.ind fun x => b.ind fun y => ConnectedComponent.sound <| by
          by_cases h : x = y
          · rw [h]
          · exact (show G.Adj x y from h).reachable⟩
      have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk 0⟩
      exact Nat.card_unique
    have hV : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
    omega
  have hcard1 : Nat.card (MaximalChain G) = 1 := by
    have : Subsingleton (MaximalChain G) := by
      refine ⟨fun a b => Quotient.inductionOn₂ a b fun e1 e2 => Quotient.sound ?_⟩
      -- Any two edges in `K_3` share a vertex of `Fin 3`, and every vertex has degree 2!
      rcases e1 with ⟨e1, he1⟩; rcases e2 with ⟨e2, he2⟩
      induction e1 using Sym2.ind with
      | _ u1 v1 =>
        induction e2 using Sym2.ind with
        | _ u2 v2 =>
          have hne1 : u1 ≠ v1 := G.ne_of_adj (mem_edgeFinset.mp he1)
          have hne2 : u2 ≠ v2 := G.ne_of_adj (mem_edgeFinset.mp he2)
          have hshare : ∃ w : Fin 3, w ∈ s(u1, v1) ∧ w ∈ s(u2, v2) := by
            fin_cases u1 <;> fin_cases v1 <;> fin_cases u2 <;> fin_cases v2
            all_goals first
              | exact (hne1 rfl).elim
              | exact (hne2 rfl).elim
              | exact ⟨0, by decide, by decide⟩
              | exact ⟨1, by decide, by decide⟩
              | exact ⟨2, by decide, by decide⟩
          obtain ⟨w, hw1, hw2⟩ := hshare
          exact Relation.EqvGen.rel _ _ ⟨w, hdeg w, hw1, hw2⟩
    have : Nonempty (MaximalChain G) :=
      ⟨Quotient.mk _ ⟨s((0 : Fin 3), 1), mem_edgeFinset.mpr (by decide)⟩⟩
    exact Nat.card_unique
  dsimp only [G] at hfen hcard1
  refine ⟨fun v => (hdeg v).ge, hfen, hcard1, by omega⟩

/-- Helper: at any vertex `v` of degree 2 with neighbor `u`, there is a unique other neighbor. -/
private lemma exists_other_neighbor_of_deg_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v u : V} (hdeg : G.degree v = 2) (hadj : G.Adj v u) :
    ∃ w : V, G.Adj v w ∧ w ≠ u ∧ G.neighborSet v = {u, w} := by
  classical
  have hu : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj
  have hcard : (G.neighborFinset v \ {u}).card = 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hu)
    rw [Finset.card_singleton, card_neighborFinset_eq_degree, hdeg] at h1; omega
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard
  have hw_mem : w ∈ G.neighborFinset v \ {u} := by rw [hw_eq]; exact Finset.mem_singleton_self w
  have hw_adj : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_sdiff.mp hw_mem).1
  have hwu : w ≠ u := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hw_mem).2
  refine ⟨w, hw_adj, hwu, ?_⟩
  ext x
  simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    by_cases hxu : x = u
    · exact Or.inl hxu
    · right
      have hxm : x ∈ G.neighborFinset v \ {u} :=
        Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v x).mpr hx, Finset.notMem_singleton.mpr hxu⟩
      rw [hw_eq] at hxm; exact Finset.mem_singleton.mp hxm
  · rintro (rfl | rfl)
    · exact hadj
    · exact hw_adj

/-- Deterministic traversal along degree-2 vertices starting from directed edge `(v₀, v₁)`. -/
private noncomputable def degTwoStep [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : V × V) : V × V :=
  if h : G.degree p.2 = 2 ∧ G.Adj p.2 p.1 then
    (p.2, Classical.choose (exists_other_neighbor_of_deg_two h.1 h.2))
  else p

/-- Fundamental chain-walk structure lemma: starting from an edge `e₀ = s(v₀, v₁)` of a class `K`
(choosing `v₀ ∈ V_{≥3}` if `K` touches `V_{≥3}`), the deterministic degree-2 walk traces a simple
sequence `v 0, v 1, ..., v k` (`1 ≤ k`) whose edges cover ALL of `K` (`s(v i, v (i + 1))`),
such that `v 0, ..., v (k - 1)` are pairwise distinct, every `v i` (`0 < i < k`) has degree 2 with
neighborhood `{v (i - 1), v (i + 1)}`, and either:
- `v 0` and `v k` both have degree `≥ 3` (and `(v 0, s(v 0, v 1)) ≠ (v k, s(v (k-1), v k))`), OR
- `v k = v 0` and every vertex on the walk has degree 2! -/
private lemma maximalChain_walk [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hmin : ∀ v : V, 2 ≤ G.degree v)
    (v₀ v₁ : V) (hadj0 : G.Adj v₀ v₁)
    (hstart : 3 ≤ G.degree v₀ ∨
      ∀ e : G.edgeFinset,
        Relation.EqvGen (ShareDegTwo G) ⟨s(v₀, v₁), mem_edgeFinset.mpr hadj0⟩ e →
        ∀ x ∈ e.1, G.degree x = 2) :
    ∃ (k : ℕ) (v : ℕ → V), 1 ≤ k ∧ v 0 = v₀ ∧ v 1 = v₁ ∧
      (∀ i < k, G.Adj (v i) (v (i + 1))) ∧
      (∀ i, 0 < i → i < k → G.degree (v i) = 2 ∧ G.neighborSet (v i) = {v (i - 1), v (i + 1)}) ∧
      (∀ i < k, ∀ j < k, v i = v j → i = j) ∧
      (∀ e : G.edgeFinset,
        Relation.EqvGen (ShareDegTwo G) ⟨s(v₀, v₁), mem_edgeFinset.mpr hadj0⟩ e →
        ∃ i < k, e.1 = s(v i, v (i + 1))) ∧
      ((3 ≤ G.degree (v 0) ∧ 3 ≤ G.degree (v k) ∧
          (v 0, s(v 0, v 1)) ≠ (v k, s(v (k - 1), v k))) ∨
       (v k = v 0 ∧ ∀ i < k, G.degree (v i) = 2)) := by
  classical
  -- Define infinite sequence `seq n := (degTwoStep G)^[n] (v₀, v₁)`
  let seq : ℕ → V × V := fun n => (degTwoStep G)^[n] (v₀, v₁)
  let vert : ℕ → V := fun i => if i = 0 then v₀ else (seq (i - 1)).2
  have hseq0 : seq 0 = (v₀, v₁) := rfl
  have hseq_succ : ∀ n, seq (n + 1) = degTwoStep G (seq n) := fun n =>
    Function.iterate_succ_apply' (degTwoStep G) n (v₀, v₁)
  have hvert0 : vert 0 = v₀ := rfl
  have hvert1 : vert 1 = v₁ := rfl
  -- Predicate: `AllDeg2Before n` means for all `1 ≤ i ≤ n`, `G.degree (vert i) = 2` and `vert i ≠
  -- v₀`
  -- Wait: simply find the smallest `k ≥ 1` where `3 ≤ G.degree (vert k) ∨ vert k = v₀`!
  -- First prove by induction on `n` that while `∀ i ∈ [1, n], G.degree (vert i) = 2`,
  -- `seq n = (vert n, vert (n + 1))` and `G.Adj (vert n) (vert (n + 1))` and `vert (n + 1) ≠ vert
  -- (n - 1)`.
  have hstep_prop : ∀ n, (∀ i, 0 < i → i ≤ n → G.degree (vert i) = 2) →
      seq n = (vert n, vert (n + 1)) ∧ G.Adj (vert n) (vert (n + 1)) ∧
      (∀ i, 0 < i → i ≤ n → G.neighborSet (vert i) = {vert (i - 1), vert (i + 1)} ∧
        vert (i + 1) ≠ vert (i - 1)) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨rfl, hadj0, fun i h0 hle => by omega⟩
    | succ m ih =>
      intro hall
      obtain ⟨hseqm, hadjm, hnbrm⟩ := ih (fun i h0 hle => hall i h0 (by omega))
      have hdeg_m1 : G.degree (vert (m + 1)) = 2 := hall (m + 1) (by omega) le_rfl
      have hcond : G.degree (seq m).2 = 2 ∧ G.Adj (seq m).2 (seq m).1 := by
        rw [hseqm]; exact ⟨hdeg_m1, hadjm.symm⟩
      set w := Classical.choose (exists_other_neighbor_of_deg_two hcond.1 hcond.2)
      have hstep : seq (m + 1) = ((seq m).2, w) := by
        rw [hseq_succ]; dsimp only [degTwoStep]; split_ifs; rfl
      have hspec : G.Adj (seq m).2 w ∧ w ≠ (seq m).1 ∧ G.neighborSet (seq m).2 = {(seq m).1, w} :=
        Classical.choose_spec (exists_other_neighbor_of_deg_two hcond.1 hcond.2)
      have hseqm1 : (seq m).1 = vert m := congrArg Prod.fst hseqm
      have hseqm2 : (seq m).2 = vert (m + 1) := by rw [hseqm]
      have hv_m2 : vert (m + 2) = w := by
        dsimp only [vert]
        have hne0 : m + 2 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte, show m + 2 - 1 = m + 1 by omega, hstep]
      have hseq_m1 : seq (m + 1) = (vert (m + 1), vert (m + 2)) := by
        rw [hstep, hv_m2, hseqm2]
      refine ⟨hseq_m1, ?_, fun i hi0 hile => ?_⟩
      · rw [hv_m2, ← hseqm2]; exact hspec.1
      · by_cases him : i ≤ m
        · exact hnbrm i hi0 him
        · have hieq : i = m + 1 := by omega
          subst hieq
          have h1 := hspec.2.2; have h2 := hspec.2.1
          rw [hseqm1, hseqm2, ← hv_m2] at h1
          rw [hseqm1, ← hv_m2] at h2
          exact ⟨by simpa using h1, by simpa using h2⟩
  -- Next prove: if `∀ i ∈ [1, m], deg(vert i) = 2 ∧ vert i ≠ v₀`, then `vert 0, ..., vert m` are
  -- pairwise distinct!
  have hdistinct : ∀ m, (∀ i, 0 < i → i ≤ m → G.degree (vert i) = 2 ∧ vert i ≠ v₀) →
      ∀ i ≤ m, ∀ j ≤ m, vert i = vert j → i = j := by
    intro m hm
    by_contra hnot
    push Not at hnot
    -- Take the minimum `j ≤ m` such that `∃ i < j, vert i = vert j`
    have hex : ∃ j : ℕ, j ≤ m ∧ ∃ i < j, vert i = vert j := by
      obtain ⟨i, hi, j, hj, heq, hne⟩ := hnot
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨j, hj, i, hlt, heq⟩
      · exact ⟨i, hi, j, hgt, heq.symm⟩
    let j := Nat.find hex
    obtain ⟨hjm, i, hij, heq⟩ := Nat.find_spec hex
    have hmin_j : ∀ j' < j, ∀ i' < j', vert i' ≠ vert j' := fun j' hj' i' hi' h =>
      Nat.find_min hex hj' ⟨by omega, i', hi', h⟩
    by_cases hi0 : i = 0
    · subst hi0
      have hneq0 := (hm j (by omega) hjm).2
      exact hneq0 (heq.symm.trans hvert0)
    · -- `0 < i < j ≤ m`, so `deg (vert i) = 2` and `neighborSet = {vert (i - 1), vert (i + 1)}`
      obtain ⟨_, hadjm, hnbrm⟩ := hstep_prop m (fun t ht0 htm => (hm t ht0 htm).1)
      have hnbi := (hnbrm i (by omega) (by omega)).1
      have hne_step := (hnbrm i (by omega) (by omega)).2
      -- `vert (j - 1)` is adjacent to `vert j = vert i`!
      have hadj_j1 : G.Adj (vert (j - 1)) (vert j) := by
        obtain ⟨_, hadj', _⟩ := hstep_prop (j - 1) (fun t ht0 htm => (hm t ht0 (by omega)).1)
        have : j - 1 + 1 = j := by omega
        rwa [this] at hadj'
      have hmem : vert (j - 1) ∈ G.neighborSet (vert i) := by
        rw [mem_neighborSet, heq]; exact hadj_j1.symm
      rw [hnbi] at hmem
      rcases hmem with hprev | hnext
      · -- `vert (j - 1) = vert (i - 1)`
        have hlt : i - 1 < j - 1 := by omega
        exact hmin_j (j - 1) (by omega) (i - 1) hlt hprev.symm
      · -- `vert (j - 1) = vert (i + 1)`
        by_cases hj1 : j - 1 = i + 1
        · -- Then `j = i + 2`, so `vert (i + 2) = vert i`!
          have hjm1 : j = i + 2 := by omega
          have hstep_i1 := (hnbrm (i + 1) (by omega) (by omega)).2
          have : i + 1 - 1 = i := by omega
          rw [this, show i + 1 + 1 = j by omega] at hstep_i1
          exact hstep_i1 heq.symm
        · by_cases hji : j - 1 = i
          · exact (hadj_j1.ne (by rw [← heq, hji])).elim
          · have hlt : i + 1 < j - 1 := by omega
            exact hmin_j (j - 1) (by omega) (i + 1) hlt hnext.symm
  -- Therefore the stopping predicate `∃ k ≥ 1, 3 ≤ G.degree (vert k) ∨ vert k = v₀` holds!
  have hstop_ex : ∃ k : ℕ, 1 ≤ k ∧ (3 ≤ G.degree (vert k) ∨ vert k = v₀) := by
    by_contra hno
    push Not at hno
    have hall : ∀ i, 0 < i → i ≤ Fintype.card V → G.degree (vert i) = 2 ∧ vert i ≠ v₀ := by
      intro i hi0 _
      have ⟨hlt3, hne0⟩ := hno i hi0
      have hge2 := hmin (vert i)
      exact ⟨by omega, hne0⟩
    have hinj : Function.Injective (fun i : Fin (Fintype.card V + 1) => vert i.1) := by
      intro a b hab
      exact Fin.ext (hdistinct (Fintype.card V) hall a.1 (by omega) b.1 (by omega) hab)
    have hcard := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin] at hcard; omega
  let k := Nat.find hstop_ex
  obtain ⟨hk1, hkstop⟩ := Nat.find_spec hstop_ex
  have hk_inner : ∀ i, 0 < i → i < k → G.degree (vert i) = 2 ∧ vert i ≠ v₀ := by
    intro i hi0 hik
    have hnot := Nat.find_min hstop_ex hik
    push Not at hnot
    have ⟨hlt3, hne0⟩ := hnot hi0
    have hge2 := hmin (vert i)
    exact ⟨by omega, hne0⟩
  obtain ⟨_, _, hnbrm⟩ := hstep_prop (k - 1) (fun i hi0 hile => (hk_inner i hi0 (by omega)).1)
  have hadj_all : ∀ i < k, G.Adj (vert i) (vert (i + 1)) := by
    intro i hik
    exact (hstep_prop i (fun t ht0 hti => (hk_inner t ht0 (by omega)).1)).2.1
  have hnbr_all : ∀ i, 0 < i → i < k →
      G.degree (vert i) = 2 ∧ G.neighborSet (vert i) = {vert (i - 1), vert (i + 1)} := by
    intro i hi0 hik
    exact ⟨(hk_inner i hi0 hik).1, (hnbrm i hi0 (by omega)).1⟩
  have hdist_all : ∀ i < k, ∀ j < k, vert i = vert j → i = j :=
    fun i hi j hj heq =>
      hdistinct (k - 1) (fun t ht0 htm => hk_inner t ht0 (by omega)) i (by omega) j (by omega) heq
  -- Verify `W := { s(vert i, vert (i + 1)) | i < k }` is closed under `ShareDegTwo G`!
  have hW_closed : ∀ e1 e2 : G.edgeFinset, ShareDegTwo G e1 e2 →
      (∃ i < k, e1.1 = s(vert i, vert (i + 1))) →
      (∃ j < k, e2.1 = s(vert j, vert (j + 1))) := by
    rintro e1 e2 ⟨w, hwdeg, hw1, hw2⟩ ⟨i, hik, hi_eq⟩
    rw [hi_eq, Sym2.mem_iff] at hw1
    -- Express `e2.1 = s(w, u)` with `G.Adj w u`
    obtain ⟨u, he2_eq⟩ : ∃ u, e2.1 = s(w, u) := by
      rcases e2 with ⟨e2, _⟩; induction e2 using Sym2.ind with
      | _ a b =>
        rw [Sym2.mem_iff] at hw2
        rcases hw2 with rfl | rfl
        · exact ⟨b, rfl⟩
        · exact ⟨a, Sym2.eq_swap⟩
    have hadj_wu : G.Adj w u := by
      have hm := mem_edgeFinset.mp e2.2; rw [he2_eq] at hm; exact hm
    have hclose_at : ∀ t, 0 < t → t < k → w = vert t →
        ∃ j < k, e2.1 = s(vert j, vert (j + 1)) := by
      intro t ht0 htk hwt
      subst hwt
      have humem : u ∈ G.neighborSet (vert t) := hadj_wu
      rw [(hnbr_all t ht0 htk).2] at humem
      rcases humem with rfl | rfl
      · exact ⟨t - 1, by omega, by rw [he2_eq, Sym2.eq_swap, show t - 1 + 1 = t by omega]⟩
      · exact ⟨t, htk, he2_eq⟩
    rcases hw1 with rfl | rfl
    · by_cases hi0 : i = 0
      · subst hi0
        -- `w = vert 0 = v₀` has degree 2! So `hstart` must be the right disjunct!
        have hpure : ∀ e : G.edgeFinset,
            Relation.EqvGen (ShareDegTwo G) ⟨s(v₀, v₁), mem_edgeFinset.mpr hadj0⟩ e →
            ∀ x ∈ e.1, G.degree x = 2 := by
          rcases hstart with hge3 | hpure
          · exfalso; rw [hvert0] at hwdeg; omega
          · exact hpure
        -- Moreover, EVERY `s(vert t, vert (t + 1))` (`t < k`) is in the same equivalence class as
        -- `e0`!
        have hin_class : ∀ t (ht : t < k),
            Relation.EqvGen (ShareDegTwo G) ⟨s(v₀, v₁), mem_edgeFinset.mpr hadj0⟩
              ⟨s(vert t, vert (t + 1)), mem_edgeFinset.mpr (hadj_all t ht)⟩ := by
          intro t ht; induction t with
          | zero => exact Relation.EqvGen.refl _
          | succ m ih =>
            refine Relation.EqvGen.trans _ _ _ (ih (by omega)) ?_
            exact Relation.EqvGen.rel _ _ ⟨vert (m + 1), (hk_inner (m + 1) (by omega) ht).1,
              by simp, by simp⟩
        have hvk_deg : G.degree (vert k) = 2 := by
          have hk_cls := hin_class (k - 1) (by omega)
          have h := hpure _ hk_cls (vert k) (by dsimp only; rw [show k - 1 + 1 = k by omega]; simp)
          exact h
        have hvk0 : vert k = v₀ := by
          change 3 ≤ G.degree (vert k) ∨ vert k = v₀ at hkstop
          rcases hkstop with hge3 | h0
          · omega
          · exact h0
        -- Since `vert 0 = v₀ = vert k` has degree 2, its two neighbors are `vert 1` and `vert
        -- (k-1)`!
        have hne1k : vert (k - 1) ≠ vert 1 := by
          intro h
          have hk_ge2 : 2 ≤ k := by
            by_contra hklt
            have hk1' : k = 1 := by omega
            rw [hk1', hvert1] at hvk0
            exact hadj0.ne hvk0.symm
          have heq_idx := hdist_all (k - 1) (by omega) 1 (by omega) h
          -- So `k = 2`, meaning `vert 2 = vert 0`!
          have hk2 : k = 2 := by omega
          have hne2 := (hnbrm 1 (by omega) (by omega)).2
          rw [show 1 + 1 = k by omega, show 1 - 1 = 0 by omega, hvert0] at hne2
          exact hne2 hvk0
        have hnb0 : G.neighborSet (vert 0) = {vert 1, vert (k - 1)} := by
          have hsub : ({vert 1, vert (k - 1)} : Finset V) ⊆ G.neighborFinset (vert 0) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact (G.mem_neighborFinset _ _).mpr (hadj_all 0 (by omega))
            · have ha := hadj_all (k - 1) (by omega)
              rw [show k - 1 + 1 = k by omega, hvk0, ← hvert0] at ha
              exact (G.mem_neighborFinset _ _).mpr ha.symm
          have hcard : ({vert 1, vert (k - 1)} : Finset V).card =
            (G.neighborFinset (vert 0)).card := by
            rw [Finset.card_pair hne1k.symm, card_neighborFinset_eq_degree, hwdeg]
          have hEq := Finset.eq_of_subset_of_card_le hsub hcard.ge
          ext x
          have h1 : x ∈ G.neighborFinset (vert 0) ↔ x ∈ ({vert 1, vert (k - 1)} : Finset V) := by
            rw [hEq]
          simpa [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton] using h1
        have humem : u ∈ G.neighborSet (vert 0) := hadj_wu
        rw [hnb0] at humem
        rcases humem with rfl | rfl
        · exact ⟨0, by omega, he2_eq⟩
        · exact ⟨k - 1, by omega, by rw [he2_eq, Sym2.eq_swap, show k - 1 + 1 =
          k by omega, hvk0, ← hvert0]⟩
      · exact hclose_at i (by omega) hik rfl
    · by_cases hi1 : i + 1 < k
      · exact hclose_at (i + 1) (by omega) hi1 rfl
      · -- `i + 1 = k`, so `w = vert k` has degree 2 → `vert k = v₀ = vert 0`!
        have hik_eq : i + 1 = k := by omega
        rw [hik_eq] at hwdeg hadj_wu he2_eq
        have hvk0 : vert k = v₀ := by
          change 3 ≤ G.degree (vert k) ∨ vert k = v₀ at hkstop
          rcases hkstop with hge3 | h0
          · omega
          · exact h0
        -- Same as `w = vert 0`!
        have hne1k : vert (k - 1) ≠ vert 1 := by
          intro h
          have hk_ge2 : 2 ≤ k := by
            by_contra hklt
            have hk1' : k = 1 := by omega
            rw [hk1', hvert1] at hvk0
            exact hadj0.ne hvk0.symm
          have heq_idx := hdist_all (k - 1) (by omega) 1 (by omega) h
          have hk2 : k = 2 := by omega
          have hne2 := (hnbrm 1 (by omega) (by omega)).2
          rw [show 1 + 1 = k by omega, show 1 - 1 = 0 by omega, hvert0] at hne2
          exact hne2 hvk0
        have hnb0 : G.neighborSet (vert k) = {vert 1, vert (k - 1)} := by
          have hsub : ({vert 1, vert (k - 1)} : Finset V) ⊆ G.neighborFinset (vert k) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · rw [hvk0, ← hvert0]; exact (G.mem_neighborFinset _ _).mpr (hadj_all 0 (by omega))
            · have ha := hadj_all (k - 1) (by omega)
              rw [show k - 1 + 1 = k by omega] at ha
              exact (G.mem_neighborFinset _ _).mpr ha.symm
          have hcard : ({vert 1, vert (k - 1)} : Finset V).card =
            (G.neighborFinset (vert k)).card := by
            rw [Finset.card_pair hne1k.symm, card_neighborFinset_eq_degree, hwdeg]
          have hEq := Finset.eq_of_subset_of_card_le hsub hcard.ge
          ext x
          have h1 : x ∈ G.neighborFinset (vert k) ↔ x ∈ ({vert 1, vert (k - 1)} : Finset V) := by
            rw [hEq]
          simpa [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton] using h1
        have humem : u ∈ G.neighborSet (vert k) := hadj_wu
        rw [hnb0] at humem
        rcases humem with rfl | rfl
        · exact ⟨0, by omega, by rw [he2_eq, hvk0, ← hvert0]; rfl⟩
        · exact ⟨k - 1, by omega, by rw [he2_eq, Sym2.eq_swap, show k - 1 + 1 = k by omega]⟩
  have hcover : ∀ e : G.edgeFinset,
      Relation.EqvGen (ShareDegTwo G) ⟨s(v₀, v₁), mem_edgeFinset.mpr hadj0⟩ e →
      ∃ i < k, e.1 = s(vert i, vert (i + 1)) := by
    intro e he
    suffices ∀ e1 e2, Relation.EqvGen (ShareDegTwo G) e1 e2 →
        ((∃ i < k, e1.1 = s(vert i, vert (i + 1))) ↔
         (∃ i < k, e2.1 = s(vert i, vert (i + 1)))) from
      (this _ _ he).mp ⟨0, by omega, rfl⟩
    intro e1 e2 hrel
    induction hrel with
    | rel a b hab =>
      exact ⟨hW_closed a b hab, hW_closed b a (by
        obtain ⟨w, h1, h2, h3⟩ := hab; exact ⟨w, h1, h3, h2⟩)⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  refine ⟨k, vert, hk1, hvert0, hvert1, hadj_all, hnbr_all, hdist_all, hcover, ?_⟩
  rcases hstart with hge3 | hpure
  · left
    have hvk3 : 3 ≤ G.degree (vert k) := by
      rcases hkstop with h3 | h0
      · exact h3
      · rw [h0]; exact hge3
    refine ⟨by rwa [hvert0], hvk3, ?_⟩
    intro hpair
    have hv_eq : vert 0 = vert k := congrArg Prod.fst hpair
    have he_eq : s(vert 0, vert 1) = s(vert (k - 1), vert k) := congrArg Prod.snd hpair
    by_cases hk1' : k = 1
    · rw [hk1', hvert0, hvert1] at hv_eq
      exact hadj0.ne hv_eq
    · -- `k ≥ 2`, so `vert (k - 1)` has degree 2, while `vert 0` has degree `≥ 3`!
      have hdeg_km1 := (hk_inner (k - 1) (by omega) (by omega)).1
      rw [Sym2.eq_iff] at he_eq
      rcases he_eq with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [hvert0] at h1; rw [← h1] at hdeg_km1; omega
      · -- `vert 1 = vert (k - 1)` → `k = 2`, and `vert 2 = vert 0`!
        have heq_idx := hdist_all 1 (by omega) (k - 1) (by omega) h2
        have hk2 : k = 2 := by omega
        have hne2 := (hnbrm 1 (by omega) (by omega)).2
        rw [show 1 + 1 = k by omega, show 1 - 1 = 0 by omega] at hne2
        exact hne2 hv_eq.symm
  · right
    have hin_class : ∀ t (ht : t < k),
        Relation.EqvGen (ShareDegTwo G) ⟨s(v₀, v₁), mem_edgeFinset.mpr hadj0⟩
          ⟨s(vert t, vert (t + 1)), mem_edgeFinset.mpr (hadj_all t ht)⟩ := by
      intro t ht; induction t with
      | zero => exact Relation.EqvGen.refl _
      | succ m ih =>
        refine Relation.EqvGen.trans _ _ _ (ih (by omega)) ?_
        exact Relation.EqvGen.rel _ _ ⟨vert (m + 1), (hk_inner (m + 1) (by omega) ht).1,
          by simp, by simp⟩
    have hvk_deg : G.degree (vert k) = 2 :=
      hpure _ (hin_class (k - 1) (by omega)) (vert k)
        (by dsimp only; rw [show k - 1 + 1 = k by omega]; simp)
    have hvk0 : vert k = v₀ := by
      change 3 ≤ G.degree (vert k) ∨ vert k = v₀ at hkstop
      rcases hkstop with h3 | h0
      · omega
      · exact h0
    refine ⟨hvk0, fun i hik => ?_⟩
    exact hpure _ (hin_class i hik) (vert i) (by simp)

/-- **Sharp Repaired Lemma 17 (`lm:v3`, `main.tex:849–854`)**:
For every finite simple graph $G$ in which every vertex has degree at least $2$:
1. $|V_{\ge 3}| \le 2\,\mathrm{fen}(G) - 2$ (when $V$ is nonempty), and $|V_{\ge 3}| \le
2\,\mathrm{fen}(G)$ always.
2. The number of maximal paths and cycles `Nat.card (MaximalChain G)` is at most
   $3\,\mathrm{fen}(G)$ unconditionally, and at most $3\,\mathrm{fen}(G) - 3$ whenever
   $2 \le \mathrm{fen}(G)$. -/
theorem lemma_v3_repaired [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 2 ≤ G.degree v) :
    (Nonempty V → (Finset.univ.filter fun v : V => 3 ≤ G.degree v).card ≤
      2 * SimpleGraph.fesNum G - 2) ∧
    Nat.card (MaximalChain G) ≤ 3 * SimpleGraph.fesNum G ∧
    (2 ≤ SimpleGraph.fesNum G → Nat.card (MaximalChain G) ≤ 3 * SimpleGraph.fesNum G - 3) := by
  classical
  have hV3 := card_deg_ge_three_le G hmin
  refine ⟨fun hne => (hV3.2 hne).1, ?_⟩
  let _ : Fintype (MaximalChain G) := Quotient.fintype (maximalChainSetoid G)
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  let V3 : Finset V := Finset.univ.filter fun v : V => 3 ≤ G.degree v
  -- Partition `MaximalChain G` into chains touching `V3` (`C3`) and pure degree-2 chains (`C2`)!
  let TouchesV3 (q : MaximalChain G) : Prop :=
    ∃ e : G.edgeFinset, Quotient.mk (maximalChainSetoid G) e = q ∧ ∃ v ∈ e.1, 3 ≤ G.degree v
  let C3 : Finset (MaximalChain G) := Finset.univ.filter TouchesV3
  let C2 : Finset (MaximalChain G) := Finset.univ.filter fun q => ¬ TouchesV3 q
  have hC_split : Fintype.card (MaximalChain G) = C3.card + C2.card := by
    have := Finset.card_filter_add_card_filter_not (s :=
      (Finset.univ : Finset (MaximalChain G)))
      (p := TouchesV3)
    simpa [C3, C2] using this.symm
  -- Partition connected components into those touching `V3` (`Comp3`) and pure deg-2 components
  -- (`Comp2`)!
  let CompTouchesV3 (c : G.ConnectedComponent) : Prop := ∃ v ∈ c.supp, 3 ≤ G.degree v
  let Comp3 : Finset G.ConnectedComponent := Finset.univ.filter CompTouchesV3
  let Comp2 : Finset G.ConnectedComponent := Finset.univ.filter fun c => ¬ CompTouchesV3 c
  have hComp_split : Nat.card G.ConnectedComponent = Comp3.card + Comp2.card := by
    rw [Nat.card_eq_fintype_card]
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset G.ConnectedComponent)) (p := CompTouchesV3)
    simpa [Comp3, Comp2] using this.symm
  -- Bound 1: `2 * C3.card ≤ ∑ v ∈ V3, G.degree v` via two distinct V3-darts per chain in `C3`!
  let Darts : Finset (V × G.edgeFinset) :=
    Finset.univ.filter fun p => p.1 ∈ V3 ∧ p.1 ∈ p.2.1
  have hDarts_card : Darts.card = ∑ v ∈ V3, G.degree v := by
    have h1 : Darts.card = ∑ v ∈ V3, (Finset.univ.filter fun e : G.edgeFinset => v ∈ e.1).card := by
      have hpart : Darts = V3.biUnion fun v =>
          (Finset.univ.filter fun e : G.edgeFinset => v ∈ e.1).image fun e => (v, e) := by
        ext ⟨v, e⟩; simp [Darts]
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun v _ =>
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro v1 _ v2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp hp2
        exact hne (Prod.mk.inj h).1.symm
    rw [h1]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij
      (fun u hu => ⟨s(v, u), mem_edgeFinset.mpr ((G.mem_neighborFinset v u).mp hu)⟩)
      (fun u _ => by simp) (fun u1 _ u2 _ h => ?_) (fun e he => ?_)
    · have hs := congrArg Subtype.val h; dsimp only at hs
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨_, rfl⟩ | ⟨h1, h2⟩
      · rfl
      · exact h2.trans h1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases e with ⟨e, hedge⟩; induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.mem_iff] at he
        rcases he with rfl | rfl
        · exact ⟨b, (G.mem_neighborFinset _ _).mpr (mem_edgeFinset.mp hedge), rfl⟩
        · exact ⟨a, (G.mem_neighborFinset _ _).mpr ((mem_edgeFinset.mp hedge).symm),
            Subtype.ext Sym2.eq_swap⟩
  have hC3_bound : 2 * C3.card ≤ Darts.card := by
    -- Every `q ∈ C3` contributes at least 2 distinct darts `(v, e) ∈ Darts` with `⟦e⟧ = q`!
    have htwo : ∀ q ∈ C3, 2 ≤ (Darts.filter fun p => Quotient.mk (maximalChainSetoid G) p.2 =
      q).card := by
      intro q hq
      simp only [C3, Finset.mem_filter, Finset.mem_univ, true_and, TouchesV3] at hq
      obtain ⟨e0, rfl, v0, hv0e, hv0deg⟩ := hq
      obtain ⟨v1, he0_eq⟩ : ∃ v1, e0.1 = s(v0, v1) := by
        rcases e0 with ⟨e, _⟩; induction e using Sym2.ind with
        | _ a b =>
          rw [Sym2.mem_iff] at hv0e
          rcases hv0e with rfl | rfl
          · exact ⟨b, rfl⟩
          · exact ⟨a, Sym2.eq_swap⟩
      have hadj0 : G.Adj v0 v1 := by have := mem_edgeFinset.mp e0.2; rw [he0_eq] at this; exact this
      obtain ⟨k, v, hk1, hv0, hv1, hadj_all, hnbr_all, _, _, hterm⟩ :=
        maximalChain_walk G hmin v0 v1 hadj0 (Or.inl hv0deg)
      have hterm3 : 3 ≤ G.degree (v 0) ∧ 3 ≤ G.degree (v k) ∧
          (v 0, s(v 0, v 1)) ≠ (v k, s(v (k - 1), v k)) := by
        rcases hterm with h | ⟨_, h2⟩
        · exact h
        · have := h2 0 (by omega); rw [hv0] at this; omega
      let eStart : G.edgeFinset := ⟨s(v 0, v 1), mem_edgeFinset.mpr (hadj_all 0 (by omega))⟩
      let eEnd : G.edgeFinset :=
        ⟨s(v (k - 1), v k), mem_edgeFinset.mpr (by
          have hk' : k - 1 + 1 = k := by omega
          rw [← hk']; exact hadj_all (k - 1) (by omega))⟩
      have heStart_eq : eStart = e0 := Subtype.ext (by dsimp only [eStart]; rw [hv0, hv1, he0_eq])
      have heEnd_rel : Relation.EqvGen (ShareDegTwo G) eStart eEnd := by
        have hstep : ∀ t (ht : t < k), Relation.EqvGen (ShareDegTwo G) eStart
            ⟨s(v t, v (t + 1)), mem_edgeFinset.mpr (hadj_all t ht)⟩ := by
          intro t ht; induction t with
          | zero => exact Relation.EqvGen.refl _
          | succ m ih =>
            refine Relation.EqvGen.trans _ _ _ (ih (by omega)) ?_
            exact Relation.EqvGen.rel _ _ ⟨v (m + 1), (hnbr_all (m +
              1) (by omega) ht).1, by simp, by simp⟩
        have h := hstep (k - 1) (by omega)
        have heq : (⟨s(v (k - 1), v (k - 1 +
          1)), mem_edgeFinset.mpr (hadj_all (k - 1) (by omega))⟩ :
            G.edgeFinset) = eEnd :=
              Subtype.ext (by dsimp only [eEnd]; rw [show k - 1 + 1 = k by omega])
        rwa [heq] at h
      have hne_dart : (v 0, eStart) ≠ (v k, eEnd) := fun h => by
        have h1 : v 0 = v k := congrArg Prod.fst h
        have h2 : s(v 0, v 1) = s(v (k - 1), v k) :=
          congrArg (fun x : V × G.edgeFinset => x.2.1) h
        exact hterm3.2.2 (Prod.ext h1 h2)
      have hsub : ({(v 0, eStart), (v k, eEnd)} : Finset (V × G.edgeFinset)) ⊆
          Darts.filter fun p => Quotient.mk (maximalChainSetoid G) p.2 = Quotient.mk _ e0 := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · simp only [Finset.mem_filter, Darts, Finset.mem_univ, true_and, V3, eStart]
          exact ⟨⟨hterm3.1, by simp⟩, congrArg (Quotient.mk _) heStart_eq⟩
        · simp only [Finset.mem_filter, Darts, Finset.mem_univ, true_and, V3, eEnd]
          refine ⟨⟨hterm3.2.1, by simp⟩, ?_⟩
          rw [← heStart_eq]; exact Quotient.sound heEnd_rel.symm
      calc 2 = ({(v 0, eStart), (v k, eEnd)} : Finset (V × G.edgeFinset)).card :=
            (Finset.card_pair hne_dart).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hsum_le : ∑ q ∈ C3, 2 ≤
        ∑ q ∈ C3, (Darts.filter fun p => Quotient.mk (maximalChainSetoid G) p.2 = q).card :=
      Finset.sum_le_sum htwo
    have hpart_le : (∑ q ∈ C3,
        (Darts.filter fun p => Quotient.mk (maximalChainSetoid G) p.2 = q).card) ≤ Darts.card := by
      rw [← Finset.card_biUnion]
      · exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
      · intro q1 _ q2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [Finset.mem_filter] at hp1 hp2
        exact hne (hp1.2.symm.trans hp2.2)
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hsum_le.trans hpart_le
  -- Bound 2: `C2.card ≤ Comp2.card` via injective map `C2 → Comp2` (every pure deg-2 component has
  -- all its edges in a single chain!).
  have hC2_bound : C2.card ≤ Comp2.card := by
    have hout_mem : ∀ e : Sym2 V, (Quot.out e).1 ∈ e := fun e =>
      Eq.subst (motive := fun x => (Quot.out e).1 ∈ x) (Quot.out_eq e) (Sym2.mem_mk_left _ _)
    let chainComp : MaximalChain G → G.ConnectedComponent := fun q =>
      Quotient.liftOn q (fun e => G.connectedComponentMk (Quot.out e.1).1) (fun e1 e2 h => by
        suffices ∀ a b, Relation.EqvGen (ShareDegTwo G) a b →
            G.connectedComponentMk (Quot.out a.1).1 = G.connectedComponentMk (Quot.out b.1).1 from
          this e1 e2 h
        intro a b hrel; induction hrel with
        | rel x y hxy =>
          obtain ⟨w, _, hwx, hwy⟩ := hxy
          have hr1 : G.Reachable (Quot.out x.1).1 w := by
            have _hmem : (Quot.out x.1).1 ∈ x.1 := hout_mem x.1
            have hsym := Quot.out_eq x.1
            have hadj : G.Adj (Quot.out x.1).1 (Quot.out x.1).2 := by
              have hm := mem_edgeFinset.mp x.2; rw [← hsym] at hm; exact hm
            rw [← hsym, Sym2.mem_iff] at hwx
            rcases hwx with rfl | rfl
            · rfl
            · exact hadj.reachable
          have hr2 : G.Reachable (Quot.out y.1).1 w := by
            have hsym := Quot.out_eq y.1
            have hadj : G.Adj (Quot.out y.1).1 (Quot.out y.1).2 := by
              have hm := mem_edgeFinset.mp y.2; rw [← hsym] at hm; exact hm
            rw [← hsym, Sym2.mem_iff] at hwy
            rcases hwy with rfl | rfl
            · rfl
            · exact hadj.reachable
          exact ConnectedComponent.sound (hr1.trans hr2.symm)
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
    refine Finset.card_le_card_of_injOn chainComp (fun q hq => ?_) (fun q1 hq1 q2 hq2 heq => ?_)
    · simp only [Finset.mem_coe, C2, Finset.mem_filter, Finset.mem_univ, true_and, TouchesV3,
        not_exists, not_and] at hq
      simp only [Finset.mem_coe, Comp2, Finset.mem_filter, Finset.mem_univ, true_and,
        CompTouchesV3, not_exists, not_and]
      -- Walk from `q`'s representative edge: every reachable vertex has degree 2!
      induction q using Quotient.ind with
      | _ e =>
        dsimp only [chainComp]
        intro v hv hdeg3
        have hreach : G.Reachable (Quot.out e.1).1 v := ConnectedComponent.exact hv.symm
        -- Every edge along a walk from `(Quot.out e.1).1` to `v` stays in `q` by induction!
        have hwalk_in : ∀ {x y : V} (w : G.Walk x y),
            (∃ e' : G.edgeFinset, Quotient.mk (maximalChainSetoid G) e' = Quotient.mk _ e ∧
              x ∈ e'.1) →
            G.degree y = 2 ∧
              ∃ e'' : G.edgeFinset, Quotient.mk (maximalChainSetoid G) e'' = Quotient.mk _ e ∧
                y ∈ e''.1 := by
          intro x y w
          induction w with
          | @nil u =>
            rintro ⟨e', he'q, hxe'⟩
            have hlt3 := hq e' he'q u hxe'
            exact ⟨by have := hmin u; omega, e', he'q, hxe'⟩
          | @cons a b c hab _ ih =>
            rintro ⟨e', he'q, hae'⟩
            have ha_deg : G.degree a = 2 := by have := hq e' he'q a hae'; have := hmin a; omega
            let eab : G.edgeFinset := ⟨s(a, b), mem_edgeFinset.mpr hab⟩
            have hrel : Quotient.mk (maximalChainSetoid G) eab = Quotient.mk _ e := by
              rw [← he'q]
              exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨a, ha_deg, by simp [eab], hae'⟩)
            exact ih ⟨eab, hrel, by simp [eab]⟩
        obtain ⟨w⟩ := hreach
        have hdeg_v := (hwalk_in w ⟨e, rfl, hout_mem e.1⟩).1
        omega
    · -- Injectivity on `C2`: two chains in `C2` in the same connected component are equal!
      simp only [Finset.mem_coe, C2, Finset.mem_filter, Finset.mem_univ, true_and, TouchesV3,
        not_exists, not_and] at hq1 hq2
      induction q1 using Quotient.ind with
      | _ e1 =>
        induction q2 using Quotient.ind with
        | _ e2 =>
          dsimp only [chainComp] at heq
          have hreach : G.Reachable (Quot.out e1.1).1 (Quot.out e2.1).1 :=
            ConnectedComponent.exact heq
          obtain ⟨w⟩ := hreach
          have hwalk_eq : ∀ {x y : V} (w : G.Walk x y),
              ∀ e' : G.edgeFinset, Quotient.mk (maximalChainSetoid G) e' = Quotient.mk _ e1 →
              x ∈ e'.1 → ∃ e'' : G.edgeFinset,
                Quotient.mk (maximalChainSetoid G) e'' = Quotient.mk _ e1 ∧ y ∈ e''.1 := by
            intro x y w
            induction w with
            | nil => intro e' he' hxe'; exact ⟨e', he', hxe'⟩
            | @cons a b c hab _ ih =>
              intro e' he' hae'
              have ha_deg : G.degree a = 2 := by
                have := hq1 e' he' a hae'; have := hmin a; omega
              let eab : G.edgeFinset := ⟨s(a, b), mem_edgeFinset.mpr hab⟩
              have hrel : Quotient.mk (maximalChainSetoid G) eab = Quotient.mk _ e1 := by
                rw [← he']
                exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨a, ha_deg, by simp [eab], hae'⟩)
              exact ih eab hrel (by simp [eab])
          obtain ⟨e', he'q, hy_mem⟩ := hwalk_eq w e1 rfl (hout_mem e1.1)
          have hy_deg : G.degree (Quot.out e2.1).1 = 2 := by
            have := hq1 e' he'q _ hy_mem; have := hmin (Quot.out e2.1).1; omega
          have he2_mem : (Quot.out e2.1).1 ∈ e2.1 := hout_mem e2.1
          rw [← he'q]
          exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨_, hy_deg, hy_mem, he2_mem⟩)
  -- Combine Bound 1, Bound 2, and `sum_degree_sub_two_eq`!
  have hsum := sum_degree_sub_two_eq G hmin
  have hDarts_eq : Darts.card = (∑ v : V, (G.degree v - 2)) + 2 * V3.card := by
    rw [hDarts_card]
    have hV3sum : ∑ v ∈ V3, (G.degree v - 2) = ∑ v : V, (G.degree v - 2) := by
      refine (Finset.sum_subset (Finset.subset_univ V3) fun v _ hv => ?_)
      simp only [V3, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have := hmin v; omega
    rw [← hV3sum]
    have h1 : ∑ v ∈ V3, G.degree v = ∑ v ∈ V3, ((G.degree v - 2) + 2) :=
      Finset.sum_congr rfl fun v _ => (Nat.sub_add_cancel (hmin v)).symm
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hV3_le_excess : V3.card ≤ ∑ v : V, (G.degree v - 2) := by
    calc V3.card = ∑ _v ∈ V3, 1 := by simp
      _ ≤ ∑ v ∈ V3, (G.degree v - 2) := Finset.sum_le_sum fun v hv => by
          simp only [V3, Finset.mem_filter, Finset.mem_univ, true_and] at hv; omega
      _ ≤ ∑ v : V, (G.degree v - 2) := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  -- Hence `2 * C3.card ≤ 3 * (2 * fen - 2 * Comp3.card - 2 * Comp2.card)`
  -- i.e. `C3.card + 3 * Comp3.card + 3 * Comp2.card ≤ 3 * fen`, and `C2.card ≤ Comp2.card`
  -- so `C3.card + C2.card + 3 * Comp3.card + 2 * Comp2.card ≤ 3 * fen`!
  have hmain_ineq : Fintype.card (MaximalChain G) + 3 * Comp3.card + 2 * Comp2.card ≤
      3 * SimpleGraph.fesNum G := by
    rw [hC_split]; omega
  rw [Nat.card_eq_fintype_card]
  refine ⟨by omega, fun hfen2 => ?_⟩
  -- If `2 ≤ SimpleGraph.fesNum G`, we cannot have `Comp3.card = 0` AND `Comp2.card ≤ 1`!
  have hcomp_ge : 3 ≤ 3 * Comp3.card + 2 * Comp2.card := by
    by_contra hlt
    have h30 : Comp3.card = 0 := by omega
    have h2le1 : Comp2.card ≤ 1 := by omega
    -- If `Comp3.card = 0`, then EVERY vertex has degree 2 (`V3 = ∅`)!
    have hall2 : ∀ v : V, G.degree v = 2 := by
      intro v
      by_contra hne
      have hge3 : 3 ≤ G.degree v := by have := hmin v; omega
      have hmem : G.connectedComponentMk v ∈ Comp3 := by
        simp only [Comp3, Finset.mem_filter, Finset.mem_univ, true_and, CompTouchesV3]
        exact ⟨v, rfl, hge3⟩
      have hpos : 0 < Comp3.card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    have hzero : ∑ v : V, (G.degree v - 2) = 0 :=
      Finset.sum_eq_zero fun v _ => by rw [hall2 v]; rfl
    omega
  omega

/-- **Linear size bound from Lemma 17 (`main.tex:975–978`, `main.tex:1043–1048`)**:
If every vertex of a finite graph $G$ has degree at least $2$ and $G$ contains no inner-degree-2
path on $L + 2$ vertices ($L \ge 3$), then $|V(G)| \le |E(G)| \le 3 (L + 1)\,\mathrm{fen}(G)$. -/
theorem card_le_of_no_long_deg2_path [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hmin : ∀ v : V, 2 ≤ G.degree v)
    {L : ℕ} (hL : 3 ≤ L) (hno : ∀ p : Fin (L + 2) ↪ V, ¬ IsInnerDegTwoPath G (L + 2) p) :
    Fintype.card V ≤ G.edgeFinset.card ∧
      G.edgeFinset.card ≤ 3 * (L + 1) * SimpleGraph.fesNum G := by
  classical
  -- First, `2 * |V| ≤ ∑ deg = 2 * |E|`, so `|V| ≤ |E|`.
  have hV_le_E : Fintype.card V ≤ G.edgeFinset.card := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have h1 : 2 * Fintype.card V ≤ ∑ v : V, G.degree v := by
      calc 2 * Fintype.card V = ∑ _v : V, 2 := by simp [mul_comm]
        _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ => hmin v
    omega
  refine ⟨hV_le_E, ?_⟩
  let _ : Fintype (MaximalChain G) := Quotient.fintype (maximalChainSetoid G)
  -- Each equivalence class of `maximalChainSetoid G` has cardinality at most `L + 1`!
  have hclass_le : ∀ q : MaximalChain G,
      (Finset.univ.filter fun e : G.edgeFinset =>
        Quotient.mk (maximalChainSetoid G) e = q).card ≤ L + 1 := by
    intro q
    -- Choose a starting directed edge `(v₀, v₁)` in `q` satisfying `hstart` of `maximalChain_walk`.
    have hex_start : ∃ (v₀ v₁ : V) (hadj0 : G.Adj v₀ v₁),
        Quotient.mk (maximalChainSetoid G) ⟨s(v₀, v₁), mem_edgeFinset.mpr hadj0⟩ = q ∧
        (3 ≤ G.degree v₀ ∨
          ∀ e : G.edgeFinset,
            Relation.EqvGen (ShareDegTwo G) ⟨s(v₀, v₁), mem_edgeFinset.mpr hadj0⟩ e →
            ∀ x ∈ e.1, G.degree x = 2) := by
      by_cases h3 : ∃ e : G.edgeFinset, Quotient.mk (maximalChainSetoid G) e = q ∧
          ∃ x ∈ e.1, 3 ≤ G.degree x
      · obtain ⟨e0, rfl, v0, hv0e, hv0deg⟩ := h3
        obtain ⟨v1, he0_eq⟩ : ∃ v1, e0.1 = s(v0, v1) := by
          rcases e0 with ⟨e, _⟩; induction e using Sym2.ind with
          | _ a b =>
            rw [Sym2.mem_iff] at hv0e
            rcases hv0e with rfl | rfl
            · exact ⟨b, rfl⟩
            · exact ⟨a, Sym2.eq_swap⟩
        have hadj0 : G.Adj v0 v1 := by
          have := mem_edgeFinset.mp e0.2; rw [he0_eq] at this; exact this
        exact ⟨v0, v1, hadj0, congrArg (Quotient.mk _) (Subtype.ext he0_eq.symm), Or.inl hv0deg⟩
      · push Not at h3
        induction q using Quotient.ind with
        | _ e0 =>
          obtain ⟨v0, v1, he0_eq⟩ : ∃ v0 v1, e0.1 = s(v0, v1) := by
            rcases e0 with ⟨e, _⟩; induction e using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
          have hadj0 : G.Adj v0 v1 := by
            have := mem_edgeFinset.mp e0.2; rw [he0_eq] at this; exact this
          have hqeq : Quotient.mk (maximalChainSetoid G) ⟨s(v0, v1), mem_edgeFinset.mpr hadj0⟩ =
              Quotient.mk _ e0 := congrArg (Quotient.mk _) (Subtype.ext he0_eq.symm)
          refine ⟨v0, v1, hadj0, hqeq, Or.inr fun e hrel x hxe => ?_⟩
          have heq : Quotient.mk (maximalChainSetoid G) e = Quotient.mk _ e0 :=
            (Quotient.sound hrel.symm).trans hqeq
          have hlt3 := h3 e heq x hxe
          have hge2 := hmin x; omega
    obtain ⟨v₀, v₁, hadj0, hqeq, hstart⟩ := hex_start
    obtain ⟨k, v, _, _, _, hadj_all, hnbr_all, hdist_all, hcover, _⟩ :=
      maximalChain_walk G hmin v₀ v₁ hadj0 hstart
    -- First show `k ≤ L + 1` (otherwise `v 0, ..., v (L + 1)` forms an `IsInnerDegTwoPath G (L +
    -- 2)`)!
    have hk_le : k ≤ L + 1 := by
      by_contra hgt
      have hkge : L + 2 ≤ k := by omega
      let p : Fin (L + 2) ↪ V :=
        ⟨fun i => v i.1, fun a b hab => Fin.ext (hdist_all a.1 (by omega) b.1 (by omega) hab)⟩
      refine hno p (isInnerDegTwoPath_iff.mpr ⟨by omega, fun i hi => hadj_all i.1 (by omega),
        fun i hi0 hi1 => ?_⟩)
      exact (hnbr_all i.1 hi0 (by omega)).2
    -- Every edge in the class `q` equals `s(v i, v (i + 1))` for some `i < k`, hence card `≤ k ≤ L
    -- + 1`.
    have hsub : (Finset.univ.filter fun e : G.edgeFinset =>
          Quotient.mk (maximalChainSetoid G) e = q).image Subtype.val ⊆
        (Finset.univ : Finset (Fin k)).image fun i => s(v i.1, v (i.1 + 1)) := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hrel : Relation.EqvGen (ShareDegTwo G) ⟨s(v₀, v₁), mem_edgeFinset.mpr hadj0⟩ e :=
        Quotient.exact (hqeq.trans he.symm)
      obtain ⟨i, hik, hi_eq⟩ := hcover e hrel
      exact Finset.mem_image.mpr ⟨⟨i, hik⟩, Finset.mem_univ _, hi_eq.symm⟩
    calc (Finset.univ.filter fun e : G.edgeFinset =>
            Quotient.mk (maximalChainSetoid G) e = q).card
        = ((Finset.univ.filter fun e : G.edgeFinset =>
            Quotient.mk (maximalChainSetoid G) e = q).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ ((Finset.univ : Finset (Fin k)).image fun i => s(v i.1, v (i.1 + 1))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
      _ ≤ L + 1 := hk_le
  -- Sum over all `q : MaximalChain G` and apply `lemma_v3_repaired`!
  have hpart : G.edgeFinset.card =
      ∑ q : MaximalChain G,
        (Finset.univ.filter fun e : G.edgeFinset =>
          Quotient.mk (maximalChainSetoid G) e = q).card := by
    have h1 : (Finset.univ : Finset G.edgeFinset) =
        Finset.univ.biUnion fun q : MaximalChain G =>
          Finset.univ.filter fun e : G.edgeFinset => Quotient.mk (maximalChainSetoid G) e = q := by
      ext e; simp
    have h2 : Fintype.card G.edgeFinset =
        ∑ q : MaximalChain G,
          (Finset.univ.filter fun e : G.edgeFinset =>
            Quotient.mk (maximalChainSetoid G) e = q).card := by
      conv_lhs => rw [← Finset.card_univ, h1]
      rw [Finset.card_biUnion]
      intro q1 _ q2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro e he1 he2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
      exact hne (he1.symm.trans he2)
    rw [Fintype.card_coe] at h2; exact h2
  have hbound : G.edgeFinset.card ≤ (L + 1) * Fintype.card (MaximalChain G) := by
    rw [hpart]
    calc _ ≤ ∑ _q : MaximalChain G, (L + 1) := Finset.sum_le_sum fun q _ => hclass_le q
      _ = Fintype.card (MaximalChain G) * (L + 1) := by simp
      _ = (L + 1) * Fintype.card (MaximalChain G) := Nat.mul_comm _ _
  have hv3 := (lemma_v3_repaired G hmin).2.1
  rw [Nat.card_eq_fintype_card] at hv3
  calc G.edgeFinset.card
      ≤ (L + 1) * Fintype.card (MaximalChain G) := hbound
    _ ≤ (L + 1) * (3 * SimpleGraph.fesNum G) := Nat.mul_le_mul_left _ hv3
    _ = 3 * (L + 1) * SimpleGraph.fesNum G := by ring

end Papers.arxiv_2308_00501
