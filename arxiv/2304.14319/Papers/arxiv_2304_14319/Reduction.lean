module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Hahn, Michalis Xefteris, "The
   Covering Canadian Traveller Problem Revisited", arXiv:2304.14319,
   https://arxiv.org/abs/2304.14319. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2304_14319.ShortCut
import Mathlib.Tactic.Linarith

/-!
# Solving `k`-CCTP via Online Graph Exploration (`Compress` and `CompressAndExplore`)

This module formalizes Algorithm 3 (`Compress`), Algorithm 1 (`CompressAndExplore`), and
Theorem 1 from Section 4 of Niklas Hahn and Michalis Xefteris,
*The Covering Canadian Traveller Problem Revisited* (`arXiv:2304.14319`):

* `knownGraph`, `compressedGraph`, `compressedWeight`, `compressedInstance`: Algorithm 3
  (`Compress`), contracting the known-unblocked region into shortest-path edges on `U_s`.
* `opt_compressedInstance_le`: proves `|OPT_{G'}| ≤ |OPT_G|`.
* `expandEdge`, `expandWalk`: expands a tour of `G'` back into `G \ B` with identical cost.
* `compressAndExplore`: Algorithm 1 (`CompressAndExplore`), proved to be a genuine causal
  `OnlineCCTPAlg` independent of `k`.
* `compressAndExplore_isCompetitive` and `reduction`: Theorem 1, proving
  that an `f(k)`-competitive exploration algorithm on graphs with at most `k + 1` vertices and an
  `α`-approximation for metric TSP yield an `(f(k) + 2α)`-competitive algorithm for `k`-CCTP
  (allowing `k ≥ n - 1` whenever the unblocked graph remains connected, per the Remark after
  Algorithm 3).
-/

public section

namespace Papers.arxiv_2304_14319

open SimpleGraph

/-! ### Algorithm 3: `Compress` -/

/-- The known-unblocked subgraph `H = (V, (E \ E_b) \ E')` containing all unblocked edges with at
least one endpoint outside `U_s` (i.e., already visited during `ShortCut`). -/
@[expose] def knownGraph {n : ℕ} (I : CCTPInstance (Fin n)) (U_s : Finset (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u v := I.unblockedGraph.Adj u v ∧ ¬ (u ∈ U_s ∧ v ∈ U_s)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun ⟨hv, hu⟩ ↦ h.2 ⟨hu, hv⟩⟩⟩
  loopless := ⟨fun _ h ↦ I.unblockedGraph.loopless.irrefl _ h.1⟩

theorem knownGraph_le_unblocked {n : ℕ} (I : CCTPInstance (Fin n)) (U_s : Finset (Fin n)) :
    knownGraph I U_s ≤ I.unblockedGraph :=
  fun _ _ h ↦ h.1

theorem knownGraph_eq_of_agrees {n : ℕ} {I₁ I₂ : CCTPInstance (Fin n)} {U_s : Finset (Fin n)}
    (h : ∀ u, u ∉ U_s → ∀ v, I₁.blocked.Adj u v ↔ I₂.blocked.Adj u v) :
    knownGraph I₁ U_s = knownGraph I₂ U_s := by
  ext u v
  change ((u ≠ v ∧ ¬ I₁.blocked.Adj u v) ∧ ¬ (u ∈ U_s ∧ v ∈ U_s)) ↔
    ((u ≠ v ∧ ¬ I₂.blocked.Adj u v) ∧ ¬ (u ∈ U_s ∧ v ∈ U_s))
  constructor <;> rintro ⟨⟨hne, hnb⟩, hnot⟩
  · refine ⟨⟨hne, ?_⟩, hnot⟩
    by_cases hu : u ∈ U_s
    · have hv : v ∉ U_s := fun hv ↦ hnot ⟨hu, hv⟩
      rw [SimpleGraph.adj_comm, ← h v hv u, SimpleGraph.adj_comm]
      exact hnb
    · rw [← h u hu v]
      exact hnb
  · refine ⟨⟨hne, ?_⟩, hnot⟩
    by_cases hu : u ∈ U_s
    · have hv : v ∉ U_s := fun hv ↦ hnot ⟨hu, hv⟩
      rw [SimpleGraph.adj_comm, h v hv u, SimpleGraph.adj_comm]
      exact hnb
    · rw [h u hu v]
      exact hnb

/-- Vertex in `Fin n` corresponding to compressed index `x : Fin U_s.card`. -/
@[expose] def unvisitedVal {n : ℕ} (U_s : Finset (Fin n)) (x : Fin U_s.card) : Fin n :=
  (U_s.orderIsoOfFin rfl x).1

theorem unvisitedVal_mem {n : ℕ} (U_s : Finset (Fin n)) (x : Fin U_s.card) :
    unvisitedVal U_s x ∈ U_s :=
  (U_s.orderIsoOfFin rfl x).2

theorem unvisitedVal_injective {n : ℕ} (U_s : Finset (Fin n)) :
    Function.Injective (unvisitedVal U_s) :=
  fun _ _ h ↦ (U_s.orderIsoOfFin rfl).injective (Subtype.ext h)

/-- The compressed simple graph `G'` on `Fin U_s.card`. Two vertices of `U_s` are adjacent in `G'`
iff either their direct edge is unblocked in `I`, or they are connected by a path in
`knownGraph I U_s`. -/
@[expose] def compressedGraph {n : ℕ} (I : CCTPInstance (Fin n)) (U_s : Finset (Fin n)) :
    SimpleGraph (Fin U_s.card) where
  Adj x y :=
    I.unblockedGraph.Adj (unvisitedVal U_s x) (unvisitedVal U_s y) ∨
      (x ≠ y ∧ (knownGraph I U_s).Reachable (unvisitedVal U_s x) (unvisitedVal U_s y))
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨hne, hr⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm, hr.symm⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with h | ⟨hne, -⟩
    · exact I.unblockedGraph.loopless.irrefl _ h
    · exact hne rfl⟩

/-- Edge weights on the compressed graph `G'`: direct unblocked edges retain their metric cost,
while blocked pairs reachable in `knownGraph I U_s` receive their shortest-path distance in
`knownGraph I U_s`. -/
noncomputable def compressedWeight {n : ℕ} (I : CCTPInstance (Fin n)) (U_s : Finset (Fin n)) :
    Sym2 (Fin U_s.card) → ℝ := by
  classical
  exact Sym2.lift ⟨fun x y ↦
    if I.unblockedGraph.Adj (unvisitedVal U_s x) (unvisitedVal U_s y) then
      I.metric.cost (unvisitedVal U_s x) (unvisitedVal U_s y)
    else
      vertexDist (knownGraph I U_s) I.edgeWeight (unvisitedVal U_s x) (unvisitedVal U_s y), by
    intro x y
    dsimp only
    by_cases h : I.unblockedGraph.Adj (unvisitedVal U_s x) (unvisitedVal U_s y)
    · rw [ite_eq_left h, ite_eq_left h.symm, I.metric.cost_symm]
    · have h' : ¬ I.unblockedGraph.Adj (unvisitedVal U_s y) (unvisitedVal U_s x) :=
        fun h2 ↦ h h2.symm
      rw [ite_eq_right h, ite_eq_right h', vertexDist_comm]⟩

theorem compressedWeight_of_adj {n : ℕ} (I : CCTPInstance (Fin n)) (U_s : Finset (Fin n))
    {x y : Fin U_s.card}
    (h : I.unblockedGraph.Adj (unvisitedVal U_s x) (unvisitedVal U_s y)) :
    compressedWeight I U_s s(x, y) = I.metric.cost (unvisitedVal U_s x) (unvisitedVal U_s y) := by
  unfold compressedWeight
  exact ite_eq_left h

theorem compressedWeight_of_not_adj {n : ℕ} (I : CCTPInstance (Fin n)) (U_s : Finset (Fin n))
    {x y : Fin U_s.card}
    (h : ¬ I.unblockedGraph.Adj (unvisitedVal U_s x) (unvisitedVal U_s y)) :
    compressedWeight I U_s s(x, y) =
      vertexDist (knownGraph I U_s) I.edgeWeight (unvisitedVal U_s x) (unvisitedVal U_s y) := by
  unfold compressedWeight
  exact ite_eq_right h

theorem compressedWeight_nonneg {n : ℕ} (I : CCTPInstance (Fin n)) (U_s : Finset (Fin n))
    ⦃x y : Fin U_s.card⦄ (_ : (compressedGraph I U_s).Adj x y) :
    0 ≤ compressedWeight I U_s s(x, y) := by
  by_cases h : I.unblockedGraph.Adj (unvisitedVal U_s x) (unvisitedVal U_s y)
  · rw [compressedWeight_of_adj I U_s h]
    exact I.metric.cost_nonneg _ _
  · rw [compressedWeight_of_not_adj I U_s h]
    exact vertexDist_nonneg (fun _ _ _ ↦ I.metric.cost_nonneg _ _) _ _

/-- Any walk in a subgraph of a complete metric graph has length at least the direct metric cost
between its endpoints. -/
theorem cost_le_walkLength {V : Type*} (M : CompleteMetricGraph V) {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) :
    M.cost u v ≤ walkLength M.edgeWeight p := by
  induction p with
  | nil => simp [M.cost_self]
  | @cons a b c _ q ih =>
    rw [walkLength_cons, CompleteMetricGraph.edgeWeight_mk]
    linarith [M.cost_triangle a b c]

theorem compressedWeight_le_vertexDist {n : ℕ} (I : CCTPInstance (Fin n)) (U_s : Finset (Fin n))
    {x y : Fin U_s.card}
    (hr : (knownGraph I U_s).Reachable (unvisitedVal U_s x) (unvisitedVal U_s y)) :
    compressedWeight I U_s s(x, y) ≤
      vertexDist (knownGraph I U_s) I.edgeWeight (unvisitedVal U_s x) (unvisitedVal U_s y) := by
  by_cases h : I.unblockedGraph.Adj (unvisitedVal U_s x) (unvisitedVal U_s y)
  · rw [compressedWeight_of_adj I U_s h]
    obtain ⟨p, -, hp⟩ := exists_isPath_walkLength_eq_vertexDist
      (w := I.edgeWeight) (fun _ _ _ ↦ I.metric.edgeWeight_nonneg _) hr
    rw [← hp]
    exact cost_le_walkLength I.metric p
  · rw [compressedWeight_of_not_adj I U_s h]

/-- Lift a walk whose internal vertices avoid `U_s` into `knownGraph I U_s`. -/
private def liftAvoidWalk {n : ℕ} (I : CCTPInstance (Fin n)) (U_s : Finset (Fin n)) :
    ∀ {u v : Fin n} (p : I.unblockedGraph.Walk u v),
      (∀ z ∈ p.support.tail.dropLast, z ∉ U_s) → (u ∉ U_s ∨ v ∉ U_s ∨ 2 ≤ p.length) →
      (knownGraph I U_s).Walk u v
  | _, _, Walk.nil, _, _ => Walk.nil
  | u, v, Walk.cons h Walk.nil, _, hlen =>
    have huv : ¬ (u ∈ U_s ∧ v ∈ U_s) := by
      rintro ⟨hu, hv⟩
      rcases hlen with h1 | h2 | h3
      · exact h1 hu
      · exact h2 hv
      · simp at h3
    Walk.cons ⟨h, huv⟩ Walk.nil
  | u, _, Walk.cons (v := b) h (Walk.cons h2 q'), hint, _ =>
    have hb_not : b ∉ U_s := by
      apply hint b
      simp [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q')]
    have huv : ¬ (u ∈ U_s ∧ b ∈ U_s) := fun ⟨_, hb⟩ ↦ hb_not hb
    have hint' : ∀ z ∈ (Walk.cons h2 q').support.tail.dropLast, z ∉ U_s := by
      intro z hz
      apply hint z
      simp only [Walk.support_cons, List.tail_cons] at hz ⊢
      rw [List.dropLast_cons_of_ne_nil (by simp)]
      exact List.mem_cons_of_mem b hz
    have hadj : (knownGraph I U_s).Adj u b := ⟨h, huv⟩
    Walk.cons hadj (liftAvoidWalk I U_s (Walk.cons h2 q') hint' (Or.inl hb_not))

private theorem walkLength_liftAvoidWalk {n : ℕ} (I : CCTPInstance (Fin n)) (U_s : Finset (Fin n)) :
    ∀ {u v : Fin n} (p : I.unblockedGraph.Walk u v)
      (hint : ∀ z ∈ p.support.tail.dropLast, z ∉ U_s)
      (hlen : u ∉ U_s ∨ v ∉ U_s ∨ 2 ≤ p.length),
      walkLength I.edgeWeight (liftAvoidWalk I U_s p hint hlen) = walkLength I.edgeWeight p
  | _, _, Walk.nil, _, _ => rfl
  | _, _, Walk.cons _ Walk.nil, _, _ => rfl
  | _, _, Walk.cons (v := b) h (Walk.cons h2 q'), hint, hlen => by
    have ih := walkLength_liftAvoidWalk I U_s (Walk.cons h2 q')
      (fun z hz ↦ hint z (by
        simp only [Walk.support_cons, List.tail_cons] at hz ⊢
        rw [List.dropLast_cons_of_ne_nil (by simp)]
        exact List.mem_cons_of_mem b hz))
      (Or.inl (hint b (by
        simp [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q')])))
    exact congrArg (I.edgeWeight s(_, b) + ·) ih

/-- Split a nonempty walk `W` from `u` to `v ∈ U_s` at the first vertex after `u` in `U_s`. -/
private theorem split_first_mem {n : ℕ} {G : SimpleGraph (Fin n)} (U_s : Finset (Fin n)) :
    ∀ {u v : Fin n} (W : G.Walk u v), 0 < W.length → v ∈ U_s →
      ∃ (w : Fin n) (_ : w ∈ U_s) (p₁ : G.Walk u w) (p₂ : G.Walk w v),
        W = p₁.append p₂ ∧ 0 < p₁.length ∧
        ∀ z ∈ p₁.support.tail.dropLast, z ∉ U_s
  | _, _, Walk.nil, hpos, _ => by simp at hpos
  | _, _, Walk.cons (v := b) h q, _, hv => by
    by_cases hb : b ∈ U_s
    · refine ⟨b, hb, h.toWalk, q, rfl, by simp, ?_⟩
      intro z hz
      simp at hz
    · have hqpos : 0 < q.length := by
        cases q with
        | nil => exact absurd hv hb
        | cons _ _ => simp
      obtain ⟨w, hw, p₁, p₂, rfl, hp₁pos, hint⟩ := split_first_mem U_s q hqpos hv
      refine ⟨w, hw, Walk.cons h p₁, p₂, rfl, by simp, ?_⟩
      intro z hz
      simp only [Walk.support_cons, List.tail_cons] at hz
      cases p₁ with
      | nil => simp at hp₁pos
      | cons h1 q1 =>
        simp only [Walk.support_cons] at hz hint
        rw [List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q1)] at hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hb
        · exact hint z hz'

private theorem exists_compressed_walk_aux {n : ℕ} (I : CCTPInstance (Fin n))
    (U_s : Finset (Fin n)) :
    ∀ (m : ℕ) {x y : Fin U_s.card} {u v : Fin n}
      (W : I.unblockedGraph.Walk u v), u = unvisitedVal U_s x → v = unvisitedVal U_s y →
      W.length ≤ m →
      ∃ W' : (compressedGraph I U_s).Walk x y,
        walkLength (compressedWeight I U_s) W' ≤ walkLength I.edgeWeight W ∧
        ∀ z : Fin U_s.card, unvisitedVal U_s z ∈ W.support → z ∈ W'.support
  | 0, x, y, _, _, W, hu, hv, hlen => by
    cases W with
    | nil =>
      have hxy : x = y := unvisitedVal_injective U_s (hu.symm.trans hv)
      subst hxy
      refine ⟨Walk.nil, le_rfl, fun z hz ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact (unvisitedVal_injective U_s (hz.trans hu)) ▸ Walk.start_mem_support _
    | cons _ _ => simp at hlen
  | m + 1, x, y, _, _, W, hu, hv, hlen => by
    cases W with
    | nil =>
      have hxy : x = y := unvisitedVal_injective U_s (hu.symm.trans hv)
      subst hxy
      refine ⟨Walk.nil, le_rfl, fun z hz ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact (unvisitedVal_injective U_s (hz.trans hu)) ▸ Walk.start_mem_support _
    | @cons _ b _ h q =>
      subst hu; subst hv
      obtain ⟨w, hw, p₁, p₂, heq, hp₁pos, hint⟩ :=
        split_first_mem U_s (Walk.cons h q) (by simp) (unvisitedVal_mem U_s y)
      let wIdx : Fin U_s.card := (U_s.orderIsoOfFin rfl).symm ⟨w, hw⟩
      have hwIdx : w = unvisitedVal U_s wIdx := by simp [wIdx, unvisitedVal]
      have hp₂_len : p₂.length ≤ m := by
        have hsum := congrArg Walk.length heq
        rw [Walk.length_append] at hsum
        omega
      obtain ⟨W₂', hW₂'_cost, hW₂'_cov⟩ :=
        exists_compressed_walk_aux I U_s m p₂ hwIdx rfl hp₂_len
      have hp₁_sup : ∀ z : Fin U_s.card, unvisitedVal U_s z ∈ p₁.support → z = x ∨ z = wIdx := by
        intro z hz
        cases p₁ with
        | nil => simp at hp₁pos
        | @cons _ d _ h1 q1 =>
          simp only [Walk.support_cons, List.mem_cons] at hz
          rcases hz with hzx | hz'
          · exact Or.inl (unvisitedVal_injective U_s hzx)
          · have hne : q1.support ≠ [] := Walk.support_ne_nil q1
            rw [← List.dropLast_append_getLast hne, List.mem_append, List.mem_singleton] at hz'
            rcases hz' with hdrop | hlast
            · exact absurd (unvisitedVal_mem U_s z)
                (hint _ (by simpa [Walk.support_cons] using hdrop))
            · exact Or.inr (unvisitedVal_injective U_s
                ((hlast.trans (Walk.getLast_support q1)).trans hwIdx))
      have hW_cost : walkLength I.edgeWeight (Walk.cons h q) =
          walkLength I.edgeWeight p₁ + walkLength I.edgeWeight p₂ := by
        rw [heq, walkLength_append]
      have hW_sup : ∀ z : Fin U_s.card, unvisitedVal U_s z ∈ (Walk.cons h q).support →
          z = x ∨ z ∈ W₂'.support := by
        intro z hz
        rw [heq, Walk.mem_support_append_iff] at hz
        rcases hz with hz1 | hz2
        · rcases hp₁_sup z hz1 with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr W₂'.start_mem_support
        · exact Or.inr (hW₂'_cov z hz2)
      by_cases hxw : x = wIdx
      · subst hxw
        refine ⟨W₂', ?_, fun z hz ↦ ?_⟩
        · have hp₁_nn : 0 ≤ walkLength I.edgeWeight p₁ :=
            walkLength_nonneg _ (fun _ _ _ ↦ I.metric.edgeWeight_nonneg _) p₁
          linarith
        · rcases hW_sup z hz with rfl | hz2
          · exact W₂'.start_mem_support
          · exact hz2
      · have hadj : (compressedGraph I U_s).Adj x wIdx ∧
            compressedWeight I U_s s(x, wIdx) ≤ walkLength I.edgeWeight p₁ := by
          cases p₁ with
          | nil => simp at hp₁pos
          | @cons _ d _ h1 q1 =>
            cases q1 with
            | nil =>
              have hd : I.unblockedGraph.Adj (unvisitedVal U_s x) (unvisitedVal U_s wIdx) :=
                hwIdx ▸ h1
              refine ⟨Or.inl hd, ?_⟩
              rw [compressedWeight_of_adj I U_s hd, walkLength_cons, walkLength_nil, add_zero,
                CCTPInstance.edgeWeight_mk, hwIdx]
            | @cons _ e _ h2 q2 =>
              have hlen2 : 2 ≤ (Walk.cons h1 (Walk.cons h2 q2)).length := by simp
              let pH := liftAvoidWalk I U_s (Walk.cons h1 (Walk.cons h2 q2)) hint
                (Or.inr (Or.inr hlen2))
              have hr : (knownGraph I U_s).Reachable
                  (unvisitedVal U_s x) (unvisitedVal U_s wIdx) :=
                ⟨pH.copy rfl hwIdx⟩
              refine ⟨Or.inr ⟨hxw, hr⟩, ?_⟩
              calc compressedWeight I U_s s(x, wIdx)
                  ≤ vertexDist (knownGraph I U_s) I.edgeWeight
                      (unvisitedVal U_s x) (unvisitedVal U_s wIdx) :=
                    compressedWeight_le_vertexDist I U_s hr
                _ ≤ walkLength I.edgeWeight (pH.copy rfl hwIdx) :=
                    vertexDist_le (fun _ _ _ ↦ I.metric.edgeWeight_nonneg _) _
                _ = walkLength I.edgeWeight (Walk.cons h1 (Walk.cons h2 q2)) := by
                    rw [walkLength_copy, walkLength_liftAvoidWalk]
        refine ⟨Walk.cons hadj.1 W₂', ?_, fun z hz ↦ ?_⟩
        · rw [walkLength_cons, hW_cost]
          linarith
        · rcases hW_sup z hz with rfl | hz2
          · exact Walk.start_mem_support _
          · exact List.mem_cons_of_mem _ hz2

/-- **Compression lemma**: every walk `W` in `I.unblockedGraph` between vertices of `U_s`
compresses to a walk `W'` in `compressedGraph I U_s` with `walkLength W' ≤ walkLength W`,
visiting every vertex of `U_s` visited by `W`. -/
theorem exists_compressed_walk {n : ℕ} (I : CCTPInstance (Fin n)) (U_s : Finset (Fin n))
    {x y : Fin U_s.card}
    (W : I.unblockedGraph.Walk (unvisitedVal U_s x) (unvisitedVal U_s y)) :
    ∃ W' : (compressedGraph I U_s).Walk x y,
      walkLength (compressedWeight I U_s) W' ≤ walkLength I.edgeWeight W ∧
      ∀ z : Fin U_s.card, unvisitedVal U_s z ∈ W.support → z ∈ W'.support :=
  exists_compressed_walk_aux I U_s W.length W rfl rfl le_rfl

theorem compressedGraph_connected {n : ℕ} (I : CCTPInstance (Fin n)) (U_s : Finset (Fin n))
    (hU : U_s.Nonempty) :
    (compressedGraph I U_s).Connected := by
  have hcard : 0 < U_s.card := Finset.card_pos.mpr hU
  have : Nonempty (Fin U_s.card) := ⟨⟨0, hcard⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨W⟩ := I.unblocked_connected (unvisitedVal U_s x) (unvisitedVal U_s y)
  obtain ⟨W', -, -⟩ := exists_compressed_walk I U_s W
  exact ⟨W'⟩

/-- The compressed Online Graph Exploration instance `G'` on `Fin U_s.card` produced by
Algorithm 3 (`Compress`). -/
@[expose] noncomputable def compressedInstance {n : ℕ} (I : CCTPInstance (Fin n))
    (U_s : Finset (Fin n)) (hstart : I.start ∈ U_s) : ExplorationInstance (Fin U_s.card) where
  graph := compressedGraph I U_s
  weight := compressedWeight I U_s
  weight_nonneg := compressedWeight_nonneg I U_s
  connected := compressedGraph_connected I U_s ⟨I.start, hstart⟩
  start := (U_s.orderIsoOfFin rfl).symm ⟨I.start, hstart⟩

/-- **Optimal tour bound for `Compress`**: `|OPT_{G'}| ≤ |OPT_G|`. -/
theorem opt_compressedInstance_le {n : ℕ} (I : CCTPInstance (Fin n)) (U_s : Finset (Fin n))
    (hstart : I.start ∈ U_s) :
    (compressedInstance I U_s hstart).opt ≤ I.opt := by
  refine le_optTourCost I.unblocked_connected fun W hW ↦ ?_
  set sIdx := (U_s.orderIsoOfFin rfl).symm ⟨I.start, hstart⟩
  have hsIdx : unvisitedVal U_s sIdx = I.start := by simp [sIdx, unvisitedVal]
  let W'₀ : I.unblockedGraph.Walk I.start I.start := W
  let W_copy : I.unblockedGraph.Walk (unvisitedVal U_s sIdx) (unvisitedVal U_s sIdx) :=
    W'₀.copy hsIdx.symm hsIdx.symm
  obtain ⟨W', hW'_len, hW'_cov⟩ := exists_compressed_walk I U_s W_copy
  have hW'_isCov : IsCoveringWalk (compressedGraph I U_s) sIdx W' := fun z ↦ by
    apply hW'_cov z
    dsimp only [W_copy]
    rw [Walk.support_copy]
    exact hW _
  exact (optTourCost_le (compressedWeight_nonneg I U_s) hW'_isCov).trans
    (hW'_len.trans_eq (walkLength_copy _ W'₀ _ _))

/-! ### Expanding compressed walks back into `G \ B` -/

/-- Deterministically select a shortest simple path in `H` depending only on `(H, w, u, v)`. -/
private noncomputable def shortestPathIn {n : ℕ} (H : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (hw : ∀ ⦃a b : Fin n⦄, H.Adj a b → 0 ≤ w s(a, b)) {u v : Fin n} (hr : H.Reachable u v) :
    H.Walk u v :=
  Classical.choose (exists_isPath_walkLength_eq_vertexDist hw hr)

private theorem walkLength_shortestPathIn {n : ℕ} (H : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (hw : ∀ ⦃a b : Fin n⦄, H.Adj a b → 0 ≤ w s(a, b)) {u v : Fin n} (hr : H.Reachable u v) :
    walkLength w (shortestPathIn H w hw hr) = vertexDist H w u v :=
  (Classical.choose_spec (exists_isPath_walkLength_eq_vertexDist hw hr)).2

/-- Expand a single edge of `compressedGraph I U_s` into a walk in `I.unblockedGraph` of exact
equal cost: direct unblocked edges become single steps, and shortest-path edges expand along
`shortestPathIn (knownGraph I U_s)`. -/
noncomputable def expandEdge {n : ℕ} (I : CCTPInstance (Fin n)) (U_s : Finset (Fin n))
    {x y : Fin U_s.card} (h : (compressedGraph I U_s).Adj x y) :
    I.unblockedGraph.Walk (unvisitedVal U_s x) (unvisitedVal U_s y) := by
  classical
  exact if hdir : I.unblockedGraph.Adj (unvisitedVal U_s x) (unvisitedVal U_s y) then
    hdir.toWalk
  else
    have hr : (knownGraph I U_s).Reachable (unvisitedVal U_s x) (unvisitedVal U_s y) := by
      rcases h with h1 | ⟨-, hr⟩
      · exact absurd h1 hdir
      · exact hr
    (shortestPathIn (knownGraph I U_s) I.edgeWeight
      (fun a b _ ↦ I.metric.edgeWeight_nonneg s(a, b)) hr).mapLe (knownGraph_le_unblocked I U_s)

private theorem expandEdge_of_adj {n : ℕ} (I : CCTPInstance (Fin n)) (U_s : Finset (Fin n))
    {x y : Fin U_s.card} (h : (compressedGraph I U_s).Adj x y)
    (hdir : I.unblockedGraph.Adj (unvisitedVal U_s x) (unvisitedVal U_s y)) :
    expandEdge I U_s h = hdir.toWalk := by
  unfold expandEdge
  exact dite_eq_left hdir

private theorem expandEdge_of_not_adj {n : ℕ} (I : CCTPInstance (Fin n)) (U_s : Finset (Fin n))
    {x y : Fin U_s.card} (h : (compressedGraph I U_s).Adj x y)
    (hdir : ¬ I.unblockedGraph.Adj (unvisitedVal U_s x) (unvisitedVal U_s y)) :
    ∃ hr : (knownGraph I U_s).Reachable (unvisitedVal U_s x) (unvisitedVal U_s y),
      expandEdge I U_s h =
        (shortestPathIn (knownGraph I U_s) I.edgeWeight
          (fun a b _ ↦ I.metric.edgeWeight_nonneg s(a, b)) hr).mapLe
            (knownGraph_le_unblocked I U_s) := by
  have hr : (knownGraph I U_s).Reachable (unvisitedVal U_s x) (unvisitedVal U_s y) := by
    rcases h with h1 | ⟨-, hr⟩
    · exact absurd h1 hdir
    · exact hr
  refine ⟨hr, ?_⟩
  unfold expandEdge
  exact dite_eq_right hdir

theorem walkLength_expandEdge {n : ℕ} (I : CCTPInstance (Fin n)) (U_s : Finset (Fin n))
    {x y : Fin U_s.card} (h : (compressedGraph I U_s).Adj x y) :
    walkLength I.edgeWeight (expandEdge I U_s h) = compressedWeight I U_s s(x, y) := by
  by_cases hdir : I.unblockedGraph.Adj (unvisitedVal U_s x) (unvisitedVal U_s y)
  · rw [expandEdge_of_adj I U_s h hdir, compressedWeight_of_adj I U_s hdir, walkLength_toWalk,
      CCTPInstance.edgeWeight_mk]
  · obtain ⟨hr, heq⟩ := expandEdge_of_not_adj I U_s h hdir
    rw [heq, compressedWeight_of_not_adj I U_s hdir, walkLength_mapLe]
    exact walkLength_shortestPathIn (knownGraph I U_s) I.edgeWeight
      (fun a b _ ↦ I.metric.edgeWeight_nonneg s(a, b)) hr

/-- Expand an entire walk in `compressedGraph I U_s` into a walk in `I.unblockedGraph`. -/
noncomputable def expandWalk {n : ℕ} (I : CCTPInstance (Fin n)) (U_s : Finset (Fin n)) :
    ∀ {x y : Fin U_s.card}, (compressedGraph I U_s).Walk x y →
      I.unblockedGraph.Walk (unvisitedVal U_s x) (unvisitedVal U_s y)
  | _, _, Walk.nil => Walk.nil
  | _, _, Walk.cons h q => (expandEdge I U_s h).append (expandWalk I U_s q)

theorem walkLength_expandWalk {n : ℕ} (I : CCTPInstance (Fin n)) (U_s : Finset (Fin n))
    {x y : Fin U_s.card} (W : (compressedGraph I U_s).Walk x y) :
    walkLength I.edgeWeight (expandWalk I U_s W) = walkLength (compressedWeight I U_s) W := by
  induction W with
  | nil => rfl
  | cons h q ih =>
    rw [expandWalk, walkLength_append, walkLength_expandEdge, walkLength_cons, ih]

theorem mem_support_expandWalk {n : ℕ} (I : CCTPInstance (Fin n)) (U_s : Finset (Fin n))
    {x y : Fin U_s.card} (W : (compressedGraph I U_s).Walk x y) {z : Fin U_s.card}
    (hz : z ∈ W.support) :
    unvisitedVal U_s z ∈ (expandWalk I U_s W).support := by
  induction W with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact Walk.start_mem_support _
  | cons h q ih =>
    rw [expandWalk, Walk.mem_support_append_iff]
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact Or.inl (Walk.start_mem_support _)
    · exact Or.inr (ih hz')

private theorem expandEdge_length_pos {n : ℕ} (I : CCTPInstance (Fin n)) (U_s : Finset (Fin n))
    {x y : Fin U_s.card} (h : (compressedGraph I U_s).Adj x y) :
    0 < (expandEdge I U_s h).length := by
  by_cases hdir : I.unblockedGraph.Adj (unvisitedVal U_s x) (unvisitedVal U_s y)
  · rw [expandEdge_of_adj I U_s h hdir]; simp
  · obtain ⟨hr, heq⟩ := expandEdge_of_not_adj I U_s h hdir
    rw [heq, Walk.length_mapLe]
    have hne : unvisitedVal U_s x ≠ unvisitedVal U_s y :=
      fun hxy ↦ (compressedGraph I U_s).ne_of_adj h (unvisitedVal_injective U_s hxy)
    have hpos : ∀ {u v : Fin n} (p : (knownGraph I U_s).Walk u v), u ≠ v → 0 < p.length := by
      intro u v p huv
      cases p with
      | nil => exact absurd rfl huv
      | cons _ _ => simp
    exact hpos _ hne

private theorem shortestPathIn_support_congr {n : ℕ} {H₁ H₂ : SimpleGraph (Fin n)}
    {w₁ w₂ : Sym2 (Fin n) → ℝ}
    (hw₁ : ∀ ⦃a b : Fin n⦄, H₁.Adj a b → 0 ≤ w₁ s(a, b))
    (hw₂ : ∀ ⦃a b : Fin n⦄, H₂.Adj a b → 0 ≤ w₂ s(a, b))
    {u v : Fin n} (hr₁ : H₁.Reachable u v) (hr₂ : H₂.Reachable u v)
    (hH : H₁ = H₂) (hw : w₁ = w₂) :
    (shortestPathIn H₁ w₁ hw₁ hr₁).support = (shortestPathIn H₂ w₂ hw₂ hr₂).support := by
  subst hH; subst hw; rfl

private theorem expandEdge_support_eq {n : ℕ} {I₁ I₂ : CCTPInstance (Fin n)}
    {U_s : Finset (Fin n)} (hmet : I₁.metric = I₂.metric)
    (hH : knownGraph I₁ U_s = knownGraph I₂ U_s)
    {x y : Fin U_s.card}
    (h₁ : (compressedGraph I₁ U_s).Adj x y) (h₂ : (compressedGraph I₂ U_s).Adj x y)
    (hblk : I₁.blocked.Adj (unvisitedVal U_s x) (unvisitedVal U_s y) ↔
      I₂.blocked.Adj (unvisitedVal U_s x) (unvisitedVal U_s y)) :
    (expandEdge I₁ U_s h₁).support = (expandEdge I₂ U_s h₂).support := by
  have hdir_iff :
      I₁.unblockedGraph.Adj (unvisitedVal U_s x) (unvisitedVal U_s y) ↔
      I₂.unblockedGraph.Adj (unvisitedVal U_s x) (unvisitedVal U_s y) := by
    simp only [CCTPInstance.unblockedGraph_adj_iff, hblk]
  by_cases hd1 : I₁.unblockedGraph.Adj (unvisitedVal U_s x) (unvisitedVal U_s y)
  · have hd2 := hdir_iff.mp hd1
    rw [expandEdge_of_adj I₁ U_s h₁ hd1, expandEdge_of_adj I₂ U_s h₂ hd2]
    rfl
  · have hd2 := mt hdir_iff.mpr hd1
    obtain ⟨hr1, heq1⟩ := expandEdge_of_not_adj I₁ U_s h₁ hd1
    obtain ⟨hr2, heq2⟩ := expandEdge_of_not_adj I₂ U_s h₂ hd2
    rw [heq1, heq2, Walk.mapLe, Walk.mapLe, Walk.support_map, Walk.support_map]
    have hmap1 : ∀ l : List (Fin n),
        l.map (Hom.ofLE (knownGraph_le_unblocked I₁ U_s)) = l := fun l ↦ List.map_id l
    have hmap2 : ∀ l : List (Fin n),
        l.map (Hom.ofLE (knownGraph_le_unblocked I₂ U_s)) = l := fun l ↦ List.map_id l
    rw [hmap1, hmap2]
    exact shortestPathIn_support_congr _ _ hr1 hr2 hH
      (by rw [I₁.edgeWeight_eq_metric, I₂.edgeWeight_eq_metric, hmet])

private theorem expandWalk_support_take_eq {n : ℕ} {I₁ I₂ : CCTPInstance (Fin n)}
    {U_s : Finset (Fin n)} (hmet : I₁.metric = I₂.metric)
    (hH : knownGraph I₁ U_s = knownGraph I₂ U_s) :
    ∀ {a b₁ b₂ : Fin U_s.card}
      (p₁ : (compressedGraph I₁ U_s).Walk a b₁) (p₂ : (compressedGraph I₂ U_s).Walk a b₂)
      (k : ℕ),
      (∀ r : ℕ,
        p₁.support.take (r + 1) = p₂.support.take (r + 1) →
        (∀ z ∈ p₁.support.take (r + 1), ∀ v,
          I₁.blocked.Adj (unvisitedVal U_s z) v ↔ I₂.blocked.Adj (unvisitedVal U_s z) v) →
        p₁.support.take (r + 2) = p₂.support.take (r + 2)) →
      (expandWalk I₁ U_s p₁).support.take (k + 1) =
        (expandWalk I₂ U_s p₂).support.take (k + 1) →
      (∀ u ∈ (expandWalk I₁ U_s p₁).support.take (k + 1), ∀ v,
        I₁.blocked.Adj u v ↔ I₂.blocked.Adj u v) →
      (expandWalk I₁ U_s p₁).support.take (k + 2) =
        (expandWalk I₂ U_s p₂).support.take (k + 2)
  | a, _, _, Walk.nil, p₂, k, hcausal, _, hagr => by
    have h0 : (Walk.nil : (compressedGraph I₁ U_s).Walk a a).support.take 1 =
        p₂.support.take 1 := by
      cases p₂ <;> rfl
    have hagr0 : ∀ z ∈ (Walk.nil : (compressedGraph I₁ U_s).Walk a a).support.take 1, ∀ v,
        I₁.blocked.Adj (unvisitedVal U_s z) v ↔ I₂.blocked.Adj (unvisitedVal U_s z) v := by
      intro z hz v
      simp only [Walk.support_nil, List.take_succ_cons, List.take_nil, List.mem_singleton] at hz
      subst hz
      exact hagr _ (by simp [expandWalk]) v
    have hnext := hcausal 0 h0 hagr0
    cases p₂ with
    | nil => rfl
    | cons _ _ => simp [Walk.support_cons] at hnext
  | a, _, _, Walk.cons (v := x) h₁ q₁, p₂, k, hcausal, hpre, hagr => by
    have h0 : (Walk.cons h₁ q₁).support.take 1 = p₂.support.take 1 := by
      cases p₂ <;> rfl
    have ha_mem : unvisitedVal U_s a ∈
        (expandWalk I₁ U_s (Walk.cons h₁ q₁)).support.take (k + 1) := by
      have hne := Walk.support_ne_nil (expandWalk I₁ U_s (Walk.cons h₁ q₁))
      have hhd : (expandWalk I₁ U_s (Walk.cons h₁ q₁)).support.head hne =
          unvisitedVal U_s a := Walk.head_support _
      cases hL : (expandWalk I₁ U_s (Walk.cons h₁ q₁)).support with
      | nil => exact absurd hL hne
      | cons u L =>
        simp only [hL, List.head_cons] at hhd
        subst hhd
        simp
    have hagr0 : ∀ z ∈ (Walk.cons h₁ q₁).support.take 1, ∀ v,
        I₁.blocked.Adj (unvisitedVal U_s z) v ↔ I₂.blocked.Adj (unvisitedVal U_s z) v := by
      intro z hz v
      simp only [Walk.support_cons, List.take_succ_cons, List.take_zero, List.mem_singleton] at hz
      subst hz
      exact hagr _ ha_mem v
    have hnext := hcausal 0 h0 hagr0
    cases p₂ with
    | nil => simp [Walk.support_cons] at hnext
    | @cons _ y _ h₂ q₂ =>
      have hxy : x = y := by
        cases q₁ <;> cases q₂ <;> simpa [Walk.support_cons] using hnext
      subst hxy
      have hedg : (expandEdge I₁ U_s h₁).support = (expandEdge I₂ U_s h₂).support :=
        expandEdge_support_eq hmet hH h₁ h₂ (hagr _ ha_mem _)
      have hsup1 : (expandWalk I₁ U_s (Walk.cons h₁ q₁)).support =
          (expandEdge I₁ U_s h₁).support.dropLast ++ (expandWalk I₁ U_s q₁).support :=
        support_append_eq_dropLast_append _ _
      have hsup2 : (expandWalk I₂ U_s (Walk.cons h₂ q₂)).support =
          (expandEdge I₂ U_s h₂).support.dropLast ++ (expandWalk I₂ U_s q₂).support :=
        support_append_eq_dropLast_append _ _
      set L := (expandEdge I₁ U_s h₁).support.dropLast
      have hL2 : (expandEdge I₂ U_s h₂).support.dropLast = L := by simp [L, hedg]
      rw [hsup1] at hpre hagr ⊢
      rw [hsup2, hL2] at hpre ⊢
      by_cases hk : k + 1 < L.length
      · rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
      · push Not at hk
        by_cases hk' : k + 1 = L.length
        · rw [List.take_append, List.take_append, show k + 2 - L.length = 1 by omega]
          congr 1
          have hne1 := Walk.support_ne_nil (expandWalk I₁ U_s q₁)
          have hne2 := Walk.support_ne_nil (expandWalk I₂ U_s q₂)
          have hh1 : (expandWalk I₁ U_s q₁).support.head hne1 =
              unvisitedVal U_s x := Walk.head_support _
          have hh2 : (expandWalk I₂ U_s q₂).support.head hne2 =
              unvisitedVal U_s x := Walk.head_support _
          cases hA : (expandWalk I₁ U_s q₁).support with
          | nil => exact absurd hA hne1
          | cons u1 r1 =>
            cases hB : (expandWalk I₂ U_s q₂).support with
            | nil => exact absurd hB hne2
            | cons u2 r2 =>
              simp only [hA, List.head_cons] at hh1
              simp only [hB, List.head_cons] at hh2
              simp [hh1, hh2]
        · set k' := k - L.length
          have hk1 : k + 1 = L.length + (k' + 1) := by omega
          have hk2 : k + 2 = L.length + (k' + 2) := by omega
          have hLtake : L.take (L.length + (k' + 1)) = L := List.take_of_length_le (by omega)
          rw [hk1, List.take_append, List.take_append, hLtake, Nat.add_sub_cancel_left] at hpre
          rw [hk1, List.take_append, hLtake, Nat.add_sub_cancel_left] at hagr
          have hpre_q : (expandWalk I₁ U_s q₁).support.take (k' + 1) =
              (expandWalk I₂ U_s q₂).support.take (k' + 1) :=
            List.append_cancel_left hpre
          have hagr_q : ∀ u ∈ (expandWalk I₁ U_s q₁).support.take (k' + 1), ∀ v,
              I₁.blocked.Adj u v ↔ I₂.blocked.Adj u v :=
            fun u hu v ↦ hagr u (List.mem_append_right _ hu) v
          have ha_in_L : unvisitedVal U_s a ∈ L := by
            have hpos := expandEdge_length_pos I₁ U_s h₁
            have hlen_gt : 1 < (expandEdge I₁ U_s h₁).support.length := by
              rw [Walk.length_support]; omega
            cases hE : (expandEdge I₁ U_s h₁).support with
            | nil => simp [hE] at hlen_gt
            | cons u0 r0 =>
              have hhd : (expandEdge I₁ U_s h₁).support.head (Walk.support_ne_nil _) =
                  unvisitedVal U_s a := Walk.head_support _
              simp only [hE, List.head_cons] at hhd
              have hr0 : r0 ≠ [] := by intro hnil; simp [hE, hnil] at hlen_gt
              simp [L, hE, List.dropLast_cons_of_ne_nil hr0, hhd]
          have hcausal_q : ∀ r : ℕ,
              q₁.support.take (r + 1) = q₂.support.take (r + 1) →
              (∀ z ∈ q₁.support.take (r + 1), ∀ v,
                I₁.blocked.Adj (unvisitedVal U_s z) v ↔ I₂.blocked.Adj (unvisitedVal U_s z) v) →
              q₁.support.take (r + 2) = q₂.support.take (r + 2) := by
            intro r hr hagr_r
            have hstep := hcausal (r + 1)
              (by simpa [Walk.support_cons, List.take_succ_cons] using hr)
              (by
                intro z hz v
                simp only [Walk.support_cons, List.take_succ_cons, List.mem_cons] at hz
                rcases hz with rfl | hz'
                · exact hagr _ (List.mem_append_left _ ha_in_L) v
                · exact hagr_r z hz' v)
            simp only [Walk.support_cons, List.take_succ_cons, List.cons.injEq, true_and] at hstep
            exact hstep
          rw [hk2, List.take_append, List.take_append, Nat.add_sub_cancel_left]
          congr 1
          exact expandWalk_support_take_eq hmet hH q₁ q₂ k' hcausal_q hpre_q hagr_q

/-! ### Algorithm 1: `CompressAndExplore` and Theorem 1 -/

/-- The closed walk executed by `CompressAndExplore` on a CCTP instance `I` given subroutines
`algoTSP` and `algoExp`. -/
noncomputable def compressAndExploreWalk (algoTSP : MetricTSPAlg)
    (algoExp : OnlineExplorationAlg) {n : ℕ} (I : CCTPInstance (Fin n)) :
    I.unblockedGraph.Walk I.start I.start :=
  let P := algoTSP.tour I.metric I.start
  let tail := P.tail
  let P₁ := shortCutWalk I tail
  let U_s := shortCutUnvisited I tail
  let hstart : I.start ∈ U_s := start_mem_shortCutUnvisited I tail
  let G' := compressedInstance I U_s hstart
  let W₂ : (compressedGraph I U_s).Walk G'.start G'.start := algoExp.run G'
  let hs : unvisitedVal U_s G'.start = I.start := by simp [G', compressedInstance, unvisitedVal]
  let P₂ : I.unblockedGraph.Walk I.start I.start := (expandWalk I U_s W₂).copy hs hs
  P₁.append P₂

private theorem compressAndExploreWalk_support_eq (algoTSP : MetricTSPAlg)
    (algoExp : OnlineExplorationAlg) {n : ℕ} (I : CCTPInstance (Fin n)) :
    let tail := (algoTSP.tour I.metric I.start).tail
    let U_s := shortCutUnvisited I tail
    (compressAndExploreWalk algoTSP algoExp I).support =
      (shortCutWalk I tail).support.dropLast ++
        (expandWalk I U_s (algoExp.run (compressedInstance I U_s
          (start_mem_shortCutUnvisited I tail)))).support := by
  dsimp only [compressAndExploreWalk]
  rw [support_append_eq_dropLast_append, Walk.support_copy]

private theorem fwd_isPrefix_compressAndExploreWalk (algoTSP : MetricTSPAlg)
    (algoExp : OnlineExplorationAlg) {n : ℕ} (I : CCTPInstance (Fin n)) :
    let tail := (algoTSP.tour I.metric I.start).tail
    ∃ R, (compressAndExploreWalk algoTSP algoExp I).support =
      (shortCutScan I I.start Walk.nil tail).1.2.support ++ R := by
  classical
  set tail := (algoTSP.tour I.metric I.start).tail
  set fwd := (shortCutScan I I.start Walk.nil tail).1
  set U_s := shortCutUnvisited I tail
  set E := expandWalk I U_s (algoExp.run (compressedInstance I U_s
    (start_mem_shortCutUnvisited I tail)))
  rw [compressAndExploreWalk_support_eq, shortCutWalk_support_dropLast]
  dsimp only
  by_cases h : I.unblockedGraph.Adj fwd.1 I.start
  · rw [ite_eq_left h]
    exact ⟨E.support, rfl⟩
  · rw [ite_eq_right h]
    have hne := Walk.support_ne_nil fwd.2
    have hrev_ne : fwd.2.support.reverse ≠ [] := by simp [hne]
    have hlast : fwd.2.support.getLast hne = fwd.1 := Walk.getLast_support _
    have hhead : fwd.2.support.reverse.head hrev_ne = fwd.1 := by
      rw [List.head_reverse]; exact hlast
    cases hr : fwd.2.support.reverse with
    | nil => exact absurd hr hrev_ne
    | cons a rs =>
      have ha : a = fwd.1 := by simpa [hr] using hhead
      cases rs with
      | nil =>
        have hlen1 : fwd.2.support.length = 1 := by
          have := congrArg List.length hr
          simpa [List.length_reverse] using this
        have hsup_eq : fwd.2.support = [I.start] := by
          cases hF : fwd.2.support with
          | nil => simp [hF] at hlen1
          | cons u L =>
            have hhd := Walk.head_support fwd.2
            simp only [hF, List.head_cons] at hhd
            simp only [hF, List.length_cons] at hlen1
            have hL0 : L.length = 0 := by omega
            simp [hhd, List.eq_nil_of_length_eq_zero hL0]
        have hE_ne := Walk.support_ne_nil E
        have hE_hd : E.support.head hE_ne = I.start := by
          rw [Walk.head_support]; simp [compressedInstance, unvisitedVal]
        refine ⟨E.support.tail, ?_⟩
        change fwd.2.support.dropLast ++ [a].dropLast ++ E.support =
          fwd.2.support ++ E.support.tail
        rw [hsup_eq, List.dropLast_singleton, List.dropLast_singleton,
          List.nil_append, List.nil_append, List.singleton_append, ← hE_hd, List.cons_head_tail]
      | cons b rs' =>
        have hwsup : fwd.2.support.dropLast ++ [fwd.1] = fwd.2.support := by
          have := List.dropLast_append_getLast hne
          rwa [hlast] at this
        refine ⟨(b :: rs').dropLast ++ E.support, ?_⟩
        change fwd.2.support.dropLast ++ (a :: b :: rs').dropLast ++ E.support =
          fwd.2.support ++ ((b :: rs').dropLast ++ E.support)
        rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b rs'), List.append_assoc,
          ← List.singleton_append (x := a), ha, ← List.append_assoc, ← List.append_assoc,
          hwsup, List.append_assoc]

private theorem tour_eq_cons_tail {n : ℕ} {s : Fin n} {P : List (Fin n)}
    (hP : IsHamiltonianTour s P) : P = s :: P.tail := by
  cases P with
  | nil => exact absurd hP.2.2 (by simp)
  | cons a L =>
    have ha : a = s := Option.some.inj hP.2.2
    simp [ha]

theorem compressAndExploreWalk_covers (algoTSP : MetricTSPAlg)
    (algoExp : OnlineExplorationAlg) {n : ℕ} (I : CCTPInstance (Fin n)) :
    IsCoveringWalk I.unblockedGraph I.start (compressAndExploreWalk algoTSP algoExp I) := by
  intro v
  dsimp only [compressAndExploreWalk]
  set P := algoTSP.tour I.metric I.start
  have hP := algoTSP.isHamiltonian I.metric I.start
  have hPeq : P = I.start :: P.tail := tour_eq_cons_tail hP
  rw [Walk.mem_support_append_iff, Walk.support_copy]
  by_cases hv : v ∈ shortCutUnvisited I P.tail
  · right
    set U_s := shortCutUnvisited I P.tail
    set G' := compressedInstance I U_s (start_mem_shortCutUnvisited I P.tail)
    let z : Fin U_s.card := (U_s.orderIsoOfFin rfl).symm ⟨v, hv⟩
    have hz : unvisitedVal U_s z = v := by simp [z, unvisitedVal]
    rw [← hz]
    exact mem_support_expandWalk I U_s (algoExp.run G') (algoExp.covers G' z)
  · left
    exact mem_shortCutWalk_of_not_mem_unvisited I (hPeq ▸ hP) hv

private theorem expandWalk_support_congr_set {n : ℕ} (algoExp : OnlineExplorationAlg)
    (I : CCTPInstance (Fin n)) {U₁ U₂ : Finset (Fin n)}
    (h₁ : I.start ∈ U₁) (h₂ : I.start ∈ U₂) (hU : U₁ = U₂) :
    (expandWalk I U₁ (algoExp.run (compressedInstance I U₁ h₁))).support =
    (expandWalk I U₂ (algoExp.run (compressedInstance I U₂ h₂))).support := by
  subst hU
  rfl

/-- Algorithm 1 (`CompressAndExplore(AlgoTSP, AlgoExploration)`): a genuine deterministic online
algorithm for CCTP (independent of `k`) built from any metric TSP algorithm `algoTSP` and any
online graph exploration algorithm `algoExp`. -/
noncomputable def compressAndExplore (algoTSP : MetricTSPAlg)
    (algoExp : OnlineExplorationAlg) : OnlineCCTPAlg where
  run I := compressAndExploreWalk algoTSP algoExp I
  covers I := compressAndExploreWalk_covers algoTSP algoExp I
  causal := by
    intro n I₁ I₂ t hpre hagr
    classical
    obtain ⟨hmet, hst, hblk⟩ := hagr
    set P₁_tour := algoTSP.tour I₁.metric I₁.start
    have htour_eq : algoTSP.tour I₂.metric I₂.start = P₁_tour := by rw [← hmet, ← hst]
    set tail := P₁_tour.tail
    have htail₂ : (algoTSP.tour I₂.metric I₂.start).tail = tail := by rw [htour_eq]
    set fwd₁ := (shortCutScan I₁ I₁.start Walk.nil tail).1
    set fwd₂ := (shortCutScan I₂ I₂.start Walk.nil tail).1
    by_cases ht : t + 1 < fwd₁.2.support.length
    · obtain ⟨R₁, hR₁⟩ := fwd_isPrefix_compressAndExploreWalk algoTSP algoExp I₁
      obtain ⟨R₂, hR₂⟩ := fwd_isPrefix_compressAndExploreWalk algoTSP algoExp I₂
      change (compressAndExploreWalk algoTSP algoExp I₁).support = fwd₁.2.support ++ R₁ at hR₁
      change (compressAndExploreWalk algoTSP algoExp I₂).support =
        (shortCutScan I₂ I₂.start Walk.nil (algoTSP.tour I₂.metric I₂.start).tail).1.2.support ++
          R₂ at hR₂
      rw [htail₂] at hR₂
      have htake1 : (compressAndExploreWalk algoTSP algoExp I₁).support.take (t + 1) =
          fwd₁.2.support.take (t + 1) := by
        rw [hR₁, List.take_append_of_le_length (by omega)]
      have htake1_2 : (compressAndExploreWalk algoTSP algoExp I₁).support.take (t + 2) =
          fwd₁.2.support.take (t + 2) := by
        rw [hR₁, List.take_append_of_le_length (by omega)]
      have hfwd1_eq : fwd₁.2.support =
          shortCutFwdList (fun a b ↦ decide (I₁.unblockedGraph.Adj a b)) I₁.start tail := by
        simpa [fwd₁] using shortCutScan_support_eq I₁ tail I₁.start Walk.nil
      have hfwd2_eq : fwd₂.2.support =
          shortCutFwdList (fun a b ↦ decide (I₂.unblockedGraph.Adj a b)) I₂.start tail := by
        simpa [fwd₂] using shortCutScan_support_eq I₂ tail I₂.start Walk.nil
      have hfwd_eq_t2 : fwd₁.2.support.take (t + 2) = fwd₂.2.support.take (t + 2) := by
        rw [hfwd1_eq, hfwd2_eq, ← hst]
        apply shortCutFwdList_take_causal _ _ tail I₁.start t
        intro u hu v
        have hu' : u ∈ (compressAndExploreWalk algoTSP algoExp I₁).support.take (t + 1) := by
          rw [htake1, hfwd1_eq]; exact hu
        have hiff := hblk u hu' v
        simp only [CCTPInstance.unblockedGraph_adj_iff, decide_eq_decide]
        tauto
      have hlen2 : t + 2 ≤ fwd₂.2.support.length := by
        have hlen_t2 := congrArg List.length hfwd_eq_t2
        simp only [List.length_take] at hlen_t2
        omega
      rw [htake1_2, hR₂, List.take_append_of_le_length hlen2, hfwd_eq_t2]
    · push Not at ht
      obtain ⟨R₁, hR₁⟩ := fwd_isPrefix_compressAndExploreWalk algoTSP algoExp I₁
      have hagr_fwd : ∀ u ∈ fwd₁.2.support, ∀ v, I₁.blocked.Adj u v ↔ I₂.blocked.Adj u v := by
        intro u hu v
        apply hblk u _ v
        rw [hR₁, List.take_append, List.take_of_length_le ht]
        exact List.mem_append_left _ hu
      have hscan_eq : fwd₁.1 = fwd₂.1 ∧ fwd₁.2.support = fwd₂.2.support ∧
          (shortCutScan I₁ I₁.start Walk.nil tail).2 =
            (shortCutScan I₂ I₂.start Walk.nil tail).2 := by
        have h2 : ∀ (I₁' I₂' : CCTPInstance (Fin n)) (hs : I₁'.start = I₂'.start),
            (∀ u ∈ (shortCutScan I₁' I₁'.start Walk.nil tail).1.2.support, ∀ v,
              I₁'.blocked.Adj u v ↔ I₂'.blocked.Adj u v) →
            (shortCutScan I₁' I₁'.start Walk.nil tail).1.1 =
              (shortCutScan I₂' I₂'.start Walk.nil tail).1.1 ∧
            (shortCutScan I₁' I₁'.start Walk.nil tail).1.2.support =
              (shortCutScan I₂' I₂'.start Walk.nil tail).1.2.support ∧
            (shortCutScan I₁' I₁'.start Walk.nil tail).2 =
              (shortCutScan I₂' I₂'.start Walk.nil tail).2 := by
          intro I₁' I₂' hs hagr'
          cases I₁' with
          | mk m1 b1 s1 c1 =>
            cases I₂' with
            | mk m2 b2 s2 c2 =>
              dsimp only at hs hagr'
              subst hs
              exact shortCutScan_eq_of_agrees
                (I₁ := ⟨m1, b1, s1, c1⟩) (I₂ := ⟨m2, b2, s1, c2⟩) tail s1 Walk.nil Walk.nil
                rfl hagr'
        exact h2 I₁ I₂ hst hagr_fwd
      obtain ⟨hlast_eq, hfwd_sup_eq, hskip_eq⟩ := hscan_eq
      set U₁ := shortCutUnvisited I₁ tail
      set U₂ := shortCutUnvisited I₂ tail
      have hU_eq : U₁ = U₂ := by
        simp [U₁, U₂, shortCutUnvisited_eq_insert, hst, hskip_eq]
      have hclose_iff : I₁.unblockedGraph.Adj fwd₁.1 I₁.start ↔
          I₂.unblockedGraph.Adj fwd₂.1 I₂.start := by
        rw [← hlast_eq, ← hst]
        simp only [CCTPInstance.unblockedGraph_adj_iff,
          hagr_fwd fwd₁.1 fwd₁.2.end_mem_support I₁.start]
      have hw1_eq : (shortCutWalk I₁ tail).support.dropLast =
          (shortCutWalk I₂ tail).support.dropLast := by
        rw [shortCutWalk_support_dropLast, shortCutWalk_support_dropLast]
        rw [hfwd_sup_eq]
        by_cases hc : I₁.unblockedGraph.Adj fwd₁.1 I₁.start
        · rw [ite_eq_left hc, ite_eq_left (hclose_iff.mp hc)]
        · rw [ite_eq_right hc, ite_eq_right (mt hclose_iff.mpr hc)]
      have hrun1 : (compressAndExploreWalk algoTSP algoExp I₁).support =
          (shortCutWalk I₁ tail).support.dropLast ++
            (expandWalk I₁ U₁ (algoExp.run (compressedInstance I₁ U₁
              (start_mem_shortCutUnvisited I₁ tail)))).support :=
        compressAndExploreWalk_support_eq algoTSP algoExp I₁
      have hrun2 : (compressAndExploreWalk algoTSP algoExp I₂).support =
          (shortCutWalk I₂ tail).support.dropLast ++
            (expandWalk I₂ U₂ (algoExp.run (compressedInstance I₂ U₂
              (start_mem_shortCutUnvisited I₂ tail)))).support := by
        have h := compressAndExploreWalk_support_eq algoTSP algoExp I₂
        dsimp only at h
        rw [htail₂] at h
        exact h
      rw [hrun1, hw1_eq] at hpre hblk ⊢
      rw [hrun2] at hpre ⊢
      set L := (shortCutWalk I₂ tail).support.dropLast
      by_cases htL : t + 1 < L.length
      · rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
      · push Not at htL
        by_cases htL' : t + 1 = L.length
        · rw [List.take_append, List.take_append, show t + 2 - L.length = 1 by omega]
          congr 1
          set E₁ := expandWalk I₁ U₁ (algoExp.run (compressedInstance I₁ U₁
            (start_mem_shortCutUnvisited I₁ tail)))
          set E₂ := expandWalk I₂ U₂ (algoExp.run (compressedInstance I₂ U₂
            (start_mem_shortCutUnvisited I₂ tail)))
          have hh1 : E₁.support.head (Walk.support_ne_nil _) = I₁.start := by
            rw [Walk.head_support]; simp [compressedInstance, unvisitedVal]
          have hh2 : E₂.support.head (Walk.support_ne_nil _) = I₂.start := by
            rw [Walk.head_support]; simp [compressedInstance, unvisitedVal]
          cases hA : E₁.support with
          | nil => exact absurd hA (Walk.support_ne_nil _)
          | cons a1 r1 =>
            cases hB : E₂.support with
            | nil => exact absurd hB (Walk.support_ne_nil _)
            | cons a2 r2 =>
              simp only [hA, List.head_cons] at hh1
              simp only [hB, List.head_cons] at hh2
              simp [hh1, hh2, hst]
        · set t' := t - L.length
          have ht1 : t + 1 = L.length + (t' + 1) := by omega
          have ht2 : t + 2 = L.length + (t' + 2) := by omega
          have hP₁ := algoTSP.isHamiltonian I₁.metric I₁.start
          have hP₁_eq : P₁_tour = I₁.start :: tail := tour_eq_cons_tail hP₁
          have hH_eq : knownGraph I₁ U₁ = knownGraph I₂ U₁ := by
            apply knownGraph_eq_of_agrees
            intro u hu v
            obtain ⟨hnd, hcov, -⟩ : IsHamiltonianTour I₁.start (I₁.start :: tail) := hP₁_eq ▸ hP₁
            obtain ⟨hs_t, hnd_t⟩ := List.nodup_cons.mp hnd
            have hdisj : ∀ x ∈ (Walk.nil : I₁.unblockedGraph.Walk I₁.start I₁.start).support,
                x ∉ tail := by
              intro x hx
              simp only [Walk.support_nil, List.mem_singleton] at hx
              exact hx ▸ hs_t
            obtain ⟨-, -, hcov_t, -, -⟩ :=
              shortCutScan_invariants I₁ tail I₁.start Walk.nil hdisj hnd_t
            have hu_fwd : u ∈ fwd₁.2.support := by
              have hus : u ≠ I₁.start := fun h ↦ hu (h ▸ Finset.mem_insert_self _ _)
              rcases List.mem_cons.mp (hcov u) with rfl | hut
              · exact absurd rfl hus
              · rcases hcov_t u hut with h1 | h2
                · exact h1
                · exact absurd (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h2)) hu
            exact hagr_fwd u hu_fwd v
          have hE2_congr :
              (expandWalk I₂ U₂ (algoExp.run (compressedInstance I₂ U₂
                (start_mem_shortCutUnvisited I₂ tail)))).support =
              (expandWalk I₂ U₁ (algoExp.run (compressedInstance I₂ U₁
                (hU_eq ▸ start_mem_shortCutUnvisited I₂ tail)))).support :=
            expandWalk_support_congr_set algoExp I₂ _ _ hU_eq.symm
          have hpre_e :
              (expandWalk I₁ U₁ (algoExp.run (compressedInstance I₁ U₁
                (start_mem_shortCutUnvisited I₁ tail)))).support.take (t' + 1) =
              (expandWalk I₂ U₁ (algoExp.run (compressedInstance I₂ U₁
                (hU_eq ▸ start_mem_shortCutUnvisited I₂ tail)))).support.take (t' + 1) := by
            have hpre' := hpre
            rw [ht1, List.take_append, List.take_append,
              List.take_of_length_le (by omega), Nat.add_sub_cancel_left] at hpre'
            have hcancel := List.append_cancel_left hpre'
            rwa [hE2_congr] at hcancel
          have hagr_e :
              ∀ u ∈ (expandWalk I₁ U₁ (algoExp.run (compressedInstance I₁ U₁
                (start_mem_shortCutUnvisited I₁ tail)))).support.take (t' + 1), ∀ v,
                I₁.blocked.Adj u v ↔ I₂.blocked.Adj u v := by
            intro u hu v
            apply hblk u _ v
            rw [ht1, List.take_append, Nat.add_sub_cancel_left]
            exact List.mem_append_right _ hu
          have hstart_eq :
              (compressedInstance I₁ U₁ (start_mem_shortCutUnvisited I₁ tail)).start =
              (compressedInstance I₂ U₁ (hU_eq ▸ start_mem_shortCutUnvisited I₂ tail)).start := by
            simp [compressedInstance, hst]
          have hcausal_exp : ∀ r : ℕ,
              (algoExp.run (compressedInstance I₁ U₁
                (start_mem_shortCutUnvisited I₁ tail))).support.take (r + 1) =
              (algoExp.run (compressedInstance I₂ U₁
                (hU_eq ▸ start_mem_shortCutUnvisited I₂ tail))).support.take (r + 1) →
              (∀ z ∈ (algoExp.run (compressedInstance I₁ U₁
                  (start_mem_shortCutUnvisited I₁ tail))).support.take (r + 1), ∀ v,
                I₁.blocked.Adj (unvisitedVal U₁ z) v ↔ I₂.blocked.Adj (unvisitedVal U₁ z) v) →
              (algoExp.run (compressedInstance I₁ U₁
                (start_mem_shortCutUnvisited I₁ tail))).support.take (r + 2) =
              (algoExp.run (compressedInstance I₂ U₁
                (hU_eq ▸ start_mem_shortCutUnvisited I₂ tail))).support.take (r + 2) := by
            intro r hr hagr_r
            apply algoExp.causal _ _ r hstart_eq hr
            intro z hz y
            have hdir_iff :
                I₁.unblockedGraph.Adj (unvisitedVal U₁ z) (unvisitedVal U₁ y) ↔
                I₂.unblockedGraph.Adj (unvisitedVal U₁ z) (unvisitedVal U₁ y) := by
              simp only [CCTPInstance.unblockedGraph_adj_iff, hagr_r z hz _]
            refine ⟨?_, ?_⟩
            · dsimp only [compressedInstance, compressedGraph]
              rw [hdir_iff, hH_eq]
            · intro _
              dsimp only [compressedInstance]
              by_cases hd : I₁.unblockedGraph.Adj (unvisitedVal U₁ z) (unvisitedVal U₁ y)
              · rw [compressedWeight_of_adj I₁ U₁ hd,
                  compressedWeight_of_adj I₂ U₁ (hdir_iff.mp hd), hmet]
              · rw [compressedWeight_of_not_adj I₁ U₁ hd,
                  compressedWeight_of_not_adj I₂ U₁ (mt hdir_iff.mpr hd), hH_eq,
                  show I₁.edgeWeight = I₂.edgeWeight by
                    rw [I₁.edgeWeight_eq_metric, I₂.edgeWeight_eq_metric, hmet]]
          have hstep :
              (expandWalk I₁ U₁ (algoExp.run (compressedInstance I₁ U₁
                (start_mem_shortCutUnvisited I₁ tail)))).support.take (t' + 2) =
              (expandWalk I₂ U₁ (algoExp.run (compressedInstance I₂ U₁
                (hU_eq ▸ start_mem_shortCutUnvisited I₂ tail)))).support.take (t' + 2) := by
            let W₁ : (compressedGraph I₁ U₁).Walk
                (compressedInstance I₁ U₁ (start_mem_shortCutUnvisited I₁ tail)).start
                (compressedInstance I₁ U₁ (start_mem_shortCutUnvisited I₁ tail)).start :=
              algoExp.run (compressedInstance I₁ U₁ (start_mem_shortCutUnvisited I₁ tail))
            let W₂ : (compressedGraph I₂ U₁).Walk
                (compressedInstance I₁ U₁ (start_mem_shortCutUnvisited I₁ tail)).start
                (compressedInstance I₁ U₁ (start_mem_shortCutUnvisited I₁ tail)).start :=
              (algoExp.run (compressedInstance I₂ U₁
                (hU_eq ▸ start_mem_shortCutUnvisited I₂ tail))).copy hstart_eq.symm hstart_eq.symm
            have hW₂_sup : (expandWalk I₂ U₁ W₂).support =
                (expandWalk I₂ U₁ (algoExp.run (compressedInstance I₂ U₁
                  (hU_eq ▸ start_mem_shortCutUnvisited I₂ tail)))).support := by
              have hcopy : ∀ {a b a' b' : Fin U₁.card} (p : (compressedGraph I₂ U₁).Walk a b)
                  (ha : a = a') (hb : b = b'),
                  (expandWalk I₂ U₁ (p.copy ha hb)).support = (expandWalk I₂ U₁ p).support := by
                intro a b a' b' p ha hb; subst ha; subst hb; rfl
              exact hcopy _ _ _
            have hW₂_eq : W₂.support =
                (algoExp.run (compressedInstance I₂ U₁
                  (hU_eq ▸ start_mem_shortCutUnvisited I₂ tail))).support :=
              Walk.support_copy _ _ _
            rw [← hW₂_sup]
            exact expandWalk_support_take_eq hmet hH_eq W₁ W₂ t'
              (fun r hr hagr_r ↦ by
                rw [hW₂_eq] at hr ⊢
                exact hcausal_exp r hr hagr_r)
              (by rwa [hW₂_sup]) hagr_e
          rw [ht2, List.take_append, List.take_append, Nat.add_sub_cancel_left]
          congr 1
          rw [hE2_congr]
          exact hstep

/-- **Cost decomposition of `CompressAndExplore`**: the total cost is the sum of the `ShortCut`
walk cost and the exploration cost on the compressed graph `G'`. -/
theorem compressAndExplore_cost_eq (algoTSP : MetricTSPAlg) (algoExp : OnlineExplorationAlg)
    {n : ℕ} (I : CCTPInstance (Fin n)) :
    (compressAndExplore algoTSP algoExp).cost I =
      walkLength I.edgeWeight (shortCutWalk I (algoTSP.tour I.metric I.start).tail) +
      algoExp.cost (compressedInstance I
        (shortCutUnvisited I (algoTSP.tour I.metric I.start).tail)
        (start_mem_shortCutUnvisited I (algoTSP.tour I.metric I.start).tail)) := by
  rw [OnlineCCTPAlg.cost_eq_walkLength, OnlineExplorationAlg.cost_eq_walkLength]
  dsimp only [compressAndExplore, compressAndExploreWalk]
  rw [walkLength_append, walkLength_copy]
  congr 1
  exact walkLength_expandWalk I _ _

/-- **Theorem 1 (`\label{reduction}`, explicit form)**: if `algoExp` is `f(k)`-competitive for
Online Graph Exploration on graphs with at most `k + 1` vertices and `algoTSP` is an
`α`-approximation for metric TSP, then `compressAndExplore algoTSP algoExp` is
`(f(k) + 2α)`-competitive for `k`-CCTP. Notably, the algorithm does not require knowing `k`, and
the analysis holds even when `k ≥ n - 1` (Remark after Algorithm 3). -/
theorem compressAndExplore_isCompetitive (algoTSP : MetricTSPAlg)
    (algoExp : OnlineExplorationAlg) {k : ℕ} {f : ℕ → ℝ} {α : ℝ}
    (hExp : algoExp.IsCompetitiveOn (k + 1) (f k))
    (hTSP : algoTSP.IsApprox α) :
    (compressAndExplore algoTSP algoExp).IsCompetitive k (f k + 2 * α) := by
  refine ⟨by linarith [hExp.1, hTSP.1], fun {n} I hblk ↦ ?_⟩
  rw [compressAndExplore_cost_eq]
  set P := algoTSP.tour I.metric I.start
  have hP := algoTSP.isHamiltonian I.metric I.start
  have hPeq : P = I.start :: P.tail := tour_eq_cons_tail hP
  have hcard : (shortCutUnvisited I P.tail).card ≤ k + 1 :=
    (card_shortCutUnvisited_le I (hPeq ▸ hP.1)).trans (Nat.add_le_add_right hblk 1)
  have hsc : walkLength I.edgeWeight (shortCutWalk I P.tail) ≤ 2 * α * I.opt := by
    have htsp : tourCost I.metric P ≤
        α * optTourCost (⊤ : SimpleGraph (Fin n)) I.edgeWeight I.start :=
      hTSP.2 I.metric I.start
    calc walkLength I.edgeWeight (shortCutWalk I P.tail)
        ≤ 2 * tourCost I.metric (I.start :: P.tail) := walkLength_shortCutWalk_le I P.tail
      _ = 2 * tourCost I.metric P := by rw [← hPeq]
      _ ≤ 2 * (α * optTourCost (⊤ : SimpleGraph (Fin n)) I.edgeWeight I.start) := by linarith
      _ ≤ 2 * (α * I.opt) := by
          have := I.optTourCost_top_le_opt
          nlinarith [hTSP.1]
      _ = 2 * α * I.opt := by ring
  have hexp : algoExp.cost (compressedInstance I (shortCutUnvisited I P.tail)
      (start_mem_shortCutUnvisited I P.tail)) ≤ f k * I.opt := by
    calc algoExp.cost (compressedInstance I (shortCutUnvisited I P.tail)
            (start_mem_shortCutUnvisited I P.tail))
        ≤ f k * (compressedInstance I (shortCutUnvisited I P.tail)
            (start_mem_shortCutUnvisited I P.tail)).opt := hExp.2 _ hcard
      _ ≤ f k * I.opt := by
          have := opt_compressedInstance_le I (shortCutUnvisited I P.tail)
            (start_mem_shortCutUnvisited I P.tail)
          nlinarith [hExp.1]
  linarith

/-- **Theorem 1 (`\label{reduction}`, existential form)** of Hahn and Xefteris (`arXiv:2304.14319`):
if there exists an `f(k)`-competitive algorithm for the Online Graph Exploration problem on graphs
with at most `k + 1` nodes and an `α`-approximation algorithm for metric TSP, then there exists an
`(f(k) + 2α)`-competitive algorithm for `k`-CCTP. -/
theorem reduction {k : ℕ} {f : ℕ → ℝ} {α : ℝ}
    (hExp : ∃ algoExp : OnlineExplorationAlg, algoExp.IsCompetitiveOn (k + 1) (f k))
    (hTSP : ∃ algoTSP : MetricTSPAlg, algoTSP.IsApprox α) :
    ∃ algoCCTP : OnlineCCTPAlg, algoCCTP.IsCompetitive k (f k + 2 * α) := by
  obtain ⟨algoExp, hExp⟩ := hExp
  obtain ⟨algoTSP, hTSP⟩ := hTSP
  exact ⟨compressAndExplore algoTSP algoExp,
    compressAndExplore_isCompetitive algoTSP algoExp hExp hTSP⟩

end Papers.arxiv_2304_14319
