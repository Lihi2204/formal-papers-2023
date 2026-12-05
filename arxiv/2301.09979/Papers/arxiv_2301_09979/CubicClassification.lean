module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: János Barát, Zoltán L. Blázsik, "General
   sharp upper bounds on the total coalition number", arXiv:2301.09979,
   https://arxiv.org/abs/2301.09979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09979.OptimalGraphs

/-!
# Classification of Optimal Total Coalition Graphs for $\Delta(G) = 3$ and $\nu = 3$

Formalizes Section 5's classification of the 13 pairwise non-isomorphic candidate optimal total
coalition graphs when $\Delta(G) = 3$, $TC(G) = 6$, and $\nu(TCG(G, \Psi)) = 3$, together with the
6-path chord / 6-cycle $K_{3,3}$ lemma and the exclusion of the 5 non-realizable candidates, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_09979.cubicCandidateEdges` and `Papers.arxiv_2301_09979.cubicCandidate`:
  the 13 pairwise non-isomorphic 6-vertex candidate graphs containing a perfect matching, having
  maximum degree at most `3`, and satisfying the degree-`3` neighbor vertex-cover condition.
- `Papers.arxiv_2301_09979.IsRealizableCubicCandidate`: predicate selecting the 8 realizable
  indices `{0, 1, 2, 3, 5, 6, 9, 12}` among `Fin 13`.
- `Papers.arxiv_2301_09979.not_nonempty_iso_cubicCandidate_of_ne`: pairwise non-isomorphism of
  the 13 candidate graphs.
- `Papers.arxiv_2301_09979.cubicCandidate_twelve_iso_completeBipartiteGraph`:
  `cubicCandidate 12` is isomorphic to `completeBipartiteGraph (Fin 3) (Fin 3)`.
- `Papers.arxiv_2301_09979.totalCoalitionGraph_iso_cubicCandidate`: every optimal total coalition
  graph with $\Delta(G) = 3$, $TC(G) = 6$, and $\nu = 3$ is isomorphic to a unique
  `cubicCandidate k`.
- `Papers.arxiv_2301_09979.totalCoalitionGraph_adj_of_path_six` and
  `Papers.arxiv_2301_09979.optimal_totalCoalitionGraph_iso_completeBipartiteGraph_of_cycle_six`:
  mandatory chord on 6-vertex paths and $K_{3,3}$ isomorphism on 6-cycles when $\Delta(G) \le 3$.
- `Papers.arxiv_2301_09979.not_nonempty_totalCoalitionGraph_iso_cubicCandidate_of_not_realizable`
  and `Papers.arxiv_2301_09979.existsUnique_realizable_cubicCandidate_iso`: exclusion of the 5
  non-realizable candidates and reduction to the 8 realizable classes.

## Source correspondence

Corresponds to Section 5 (lines 360–386, including ) of `arXiv:2301.09979`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_09979

open SimpleGraph PaperLib.SimpleGraph

section CandidateGraphs

/-- Explicit undirected edge lists on `Fin 6` for the 13 pairwise non-isomorphic candidate optimal
total coalition graphs when $\Delta(G) = 3$, $TC(G) = 6$, and $\nu(TCG(G, \Psi)) = 3$, ordered by
edge count (`3, 4, 5, 5, 5, 6, 6, 6, 6, 7, 7, 8, 9`). -/
def cubicCandidateEdges : Fin 13 → List (Fin 6 × Fin 6)
  | 0 => [(0, 1), (2, 3), (4, 5)]
  | 1 => [(0, 1), (0, 2), (2, 3), (4, 5)]
  | 2 => [(0, 1), (0, 2), (0, 4), (2, 3), (4, 5)]
  | 3 => [(0, 1), (0, 3), (1, 2), (2, 3), (4, 5)]
  | 4 => [(0, 1), (0, 4), (1, 2), (2, 3), (4, 5)]
  | 5 => [(0, 1), (0, 2), (0, 4), (2, 3), (2, 4), (4, 5)]
  | 6 => [(0, 1), (0, 3), (0, 4), (2, 3), (2, 4), (4, 5)]
  | 7 => [(0, 1), (0, 3), (0, 4), (1, 2), (2, 3), (4, 5)]
  | 8 => [(0, 1), (0, 5), (1, 3), (2, 3), (2, 4), (4, 5)]
  | 9 => [(0, 1), (0, 3), (0, 4), (1, 2), (2, 3), (2, 4), (4, 5)]
  | 10 => [(0, 1), (0, 3), (0, 5), (1, 2), (1, 4), (2, 3), (4, 5)]
  | 11 => [(0, 1), (0, 2), (0, 5), (1, 3), (1, 4), (2, 3), (2, 4), (4, 5)]
  | 12 => [(0, 1), (0, 3), (0, 5), (1, 2), (1, 4), (2, 3), (2, 5), (3, 4), (4, 5)]

/-- The `k`-th candidate optimal total coalition graph on `Fin 6` (`k : Fin 13`) for
$\Delta(G) = 3$, $TC(G) = 6$, and $\nu(TCG(G, \Psi)) = 3$. -/
def cubicCandidate (k : Fin 13) : SimpleGraph (Fin 6) where
  Adj u v :=
    ((cubicCandidateEdges k).any fun p ↦ (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)) = true
  symm := ⟨fun u v ↦ by fin_cases k <;> revert u v <;> decide⟩
  loopless := ⟨fun u ↦ by fin_cases k <;> revert u <;> decide⟩

/-- Decidable adjacency on `cubicCandidate k`. -/
instance instDecidableRelCubicCandidateAdj (k : Fin 13) :
    DecidableRel (cubicCandidate k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (((cubicCandidateEdges k).any fun p ↦
    (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)) = true))

/-- Selects the 8 indices `k : Fin 13` for which `cubicCandidate k` is realizable as an optimal
total coalition graph of an isolate-free graph with $\Delta(G) = 3$ and $TC(G) = 6$. -/
def IsRealizableCubicCandidate (k : Fin 13) : Prop :=
  k ∈ ({0, 1, 2, 3, 5, 6, 9, 12} : Finset (Fin 13))

@[simp]
lemma isRealizableCubicCandidate_iff (k : Fin 13) :
    IsRealizableCubicCandidate k ↔
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 6 ∨ k = 9 ∨ k = 12 := by
  simp [IsRealizableCubicCandidate]

/-- Decidability of `IsRealizableCubicCandidate`. -/
instance instDecidablePredIsRealizableCubicCandidate :
    DecidablePred IsRealizableCubicCandidate :=
  fun k ↦ inferInstanceAs (Decidable (k ∈ ({0, 1, 2, 3, 5, 6, 9, 12} : Finset (Fin 13))))

/-- The 13th candidate `cubicCandidate 12` is isomorphic to $K_{3,3}$
(`completeBipartiteGraph (Fin 3) (Fin 3)`). -/
theorem cubicCandidate_twelve_iso_completeBipartiteGraph :
    Nonempty (cubicCandidate 12 ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  let toSum : Fin 6 → Fin 3 ⊕ Fin 3
    | 0 => .inl 0
    | 1 => .inr 0
    | 2 => .inl 1
    | 3 => .inr 1
    | 4 => .inl 2
    | 5 => .inr 2
  let fromSum : Fin 3 ⊕ Fin 3 → Fin 6
    | .inl 0 => 0
    | .inr 0 => 1
    | .inl 1 => 2
    | .inr 1 => 3
    | .inl 2 => 4
    | .inr 2 => 5
  refine ⟨{ toFun := toSum, invFun := fromSum, left_inv := ?_, right_inv := ?_,
            map_rel_iff' := ?_ }⟩
  · intro x; fin_cases x <;> rfl
  · intro x; rcases x with i | i <;> fin_cases i <;> rfl
  · intro x y
    fin_cases x <;> fin_cases y <;>
      simp [toSum, completeBipartiteGraph, cubicCandidate, cubicCandidateEdges]

private def countDegree {α : Type*} [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (d : ℕ) : ℕ :=
  (Finset.univ.filter fun v ↦ G.degree v = d).card

private lemma countDegree_congr {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (d : ℕ) : countDegree G d = countDegree H d := by
  refine Finset.card_bij (fun v _ ↦ e v) (fun v hv ↦ ?_) (fun u _ v _ h ↦ e.injective h)
    fun w hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [e.degree_eq, hv]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rw [e.symm.degree_eq, hw]

private def hasAdjDegOne {α : Type*} [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] :
    Prop :=
  ∃ u v : α, G.Adj u v ∧ G.degree u = 1 ∧ G.degree v = 1

private instance instDecidableHasAdjDegOne {α : Type*} [Fintype α] (G : SimpleGraph α)
    [DecidableRel G.Adj] : Decidable (hasAdjDegOne G) :=
  inferInstanceAs (Decidable (∃ u v : α, G.Adj u v ∧ G.degree u = 1 ∧ G.degree v = 1))

private lemma hasAdjDegOne_iff {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : hasAdjDegOne G ↔ hasAdjDegOne H := by
  refine ⟨fun ⟨u, v, hadj, hu, hv⟩ ↦ ⟨e u, e v, e.map_adj_iff.mpr hadj,
    (e.degree_eq u).trans hu, (e.degree_eq v).trans hv⟩,
    fun ⟨u, v, hadj, hu, hv⟩ ↦ ⟨e.symm u, e.symm v, e.symm.map_adj_iff.mpr hadj,
      (e.symm.degree_eq u).trans hu, (e.symm.degree_eq v).trans hv⟩⟩

private def cubicSignature (k : Fin 13) : ℕ × ℕ × ℕ × Bool :=
  (countDegree (cubicCandidate k) 1,
   countDegree (cubicCandidate k) 2,
   countDegree (cubicCandidate k) 3,
   decide (hasAdjDegOne (cubicCandidate k)))

private lemma cubicSignature_injective : Function.Injective cubicSignature := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- The 13 candidate graphs `cubicCandidate k` (`k : Fin 13`) are pairwise non-isomorphic. -/
theorem not_nonempty_iso_cubicCandidate_of_ne {i j : Fin 13} (hne : i ≠ j) :
    ¬ Nonempty (cubicCandidate i ≃g cubicCandidate j) := by
  rintro ⟨e⟩
  apply hne
  apply cubicSignature_injective
  simp only [cubicSignature, countDegree_congr e, hasAdjDegOne_iff e]

end CandidateGraphs

section ClassificationProof

private def case1Graph (b13 b14 b15 b34 b35 : Bool) : SimpleGraph (Fin 6) where
  Adj u v :=
    let p := fun a b : Fin 6 ↦ (u == a && v == b) || (u == b && v == a)
    (p 0 1 || p 2 3 || p 4 5 || p 0 2 ||
      (b13 && p 1 3) || (b14 && p 1 4) || (b15 && p 1 5) ||
      (b34 && p 3 4) || (b35 && p 3 5)) = true
  symm := ⟨fun u v ↦ by
    cases b13 <;> cases b14 <;> cases b15 <;> cases b34 <;> cases b35 <;>
      revert u v <;> decide⟩
  loopless := ⟨fun u ↦ by
    cases b13 <;> cases b14 <;> cases b15 <;> cases b34 <;> cases b35 <;>
      revert u <;> decide⟩

private instance instDecidableRelCase1GraphAdj (b13 b14 b15 b34 b35 : Bool) :
    DecidableRel (case1Graph b13 b14 b15 b34 b35).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((
    let p := fun a b : Fin 6 ↦ (u == a && v == b) || (u == b && v == a)
    p 0 1 || p 2 3 || p 4 5 || p 0 2 ||
      (b13 && p 1 3) || (b14 && p 1 4) || (b15 && p 1 5) ||
      (b34 && p 3 4) || (b35 && p 3 5)) = true))

private def case2Graph (b13 b15 b25 b34 : Bool) : SimpleGraph (Fin 6) where
  Adj u v :=
    let p := fun a b : Fin 6 ↦ (u == a && v == b) || (u == b && v == a)
    (p 0 1 || p 2 3 || p 4 5 || p 0 2 || p 0 4 ||
      (b13 && p 1 3) || (b15 && p 1 5) || (b25 && p 2 5) || (b34 && p 3 4)) = true
  symm := ⟨fun u v ↦ by
    cases b13 <;> cases b15 <;> cases b25 <;> cases b34 <;> revert u v <;> decide⟩
  loopless := ⟨fun u ↦ by
    cases b13 <;> cases b15 <;> cases b25 <;> cases b34 <;> revert u <;> decide⟩

private instance instDecidableRelCase2GraphAdj (b13 b15 b25 b34 : Bool) :
    DecidableRel (case2Graph b13 b15 b25 b34).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((
    let p := fun a b : Fin 6 ↦ (u == a && v == b) || (u == b && v == a)
    p 0 1 || p 2 3 || p 4 5 || p 0 2 || p 0 4 ||
      (b13 && p 1 3) || (b15 && p 1 5) || (b25 && p 2 5) || (b34 && p 3 4)) = true))

private lemma iso_fin6_of_map {G₁ G₂ : SimpleGraph (Fin 6)}
    (f : Fin 6 → Fin 6) (hf : Function.Injective f)
    (hadj : ∀ i j : Fin 6, G₁.Adj (f i) (f j) ↔ G₂.Adj i j) :
    Nonempty (G₁ ≃g G₂) := by
  let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, rfl⟩)
  refine ⟨⟨e.symm, fun {x y} ↦ ?_⟩⟩
  have hxy := (hadj (e.symm x) (e.symm y)).symm
  change G₂.Adj (e.symm x) (e.symm y) ↔ G₁.Adj (e (e.symm x)) (e (e.symm y)) at hxy
  rwa [e.apply_symm_apply, e.apply_symm_apply] at hxy

private lemma case1Graph_iso_cubicCandidate (b13 b14 b15 b34 b35 : Bool)
    (hdeg : ∀ x : Fin 6, (case1Graph b13 b14 b15 b34 b35).degree x ≤ 2) :
    ∃ k : Fin 13, Nonempty (case1Graph b13 b14 b15 b34 b35 ≃g cubicCandidate k) := by
  cases b13 <;> cases b14 <;> cases b15 <;> cases b34 <;> cases b35
  · exact ⟨1, iso_fin6_of_map ![0, 1, 2, 3, 4, 5] (by decide) (by decide)⟩
  · exact ⟨4, iso_fin6_of_map ![2, 3, 5, 4, 0, 1] (by decide) (by decide)⟩
  · exact ⟨4, iso_fin6_of_map ![2, 3, 4, 5, 0, 1] (by decide) (by decide)⟩
  · exfalso; exact absurd (hdeg 3) (by decide)
  · exact ⟨4, iso_fin6_of_map ![0, 1, 5, 4, 2, 3] (by decide) (by decide)⟩
  · exfalso; exact absurd (hdeg 5) (by decide)
  · exact ⟨8, iso_fin6_of_map ![0, 1, 4, 5, 3, 2] (by decide) (by decide)⟩
  · exfalso; exact absurd (hdeg 3) (by decide)
  · exact ⟨4, iso_fin6_of_map ![0, 1, 4, 5, 2, 3] (by decide) (by decide)⟩
  · exact ⟨8, iso_fin6_of_map ![0, 1, 5, 4, 3, 2] (by decide) (by decide)⟩
  · exfalso; exact absurd (hdeg 4) (by decide)
  · exfalso; exact absurd (hdeg 3) (by decide)
  · exfalso; exact absurd (hdeg 1) (by decide)
  · exfalso; exact absurd (hdeg 1) (by decide)
  · exfalso; exact absurd (hdeg 1) (by decide)
  · exfalso; exact absurd (hdeg 1) (by decide)
  · exact ⟨3, iso_fin6_of_map ![0, 1, 3, 2, 4, 5] (by decide) (by decide)⟩
  · exfalso; exact absurd (hdeg 3) (by decide)
  · exfalso; exact absurd (hdeg 3) (by decide)
  · exfalso; exact absurd (hdeg 3) (by decide)
  · exfalso; exact absurd (hdeg 1) (by decide)
  · exfalso; exact absurd (hdeg 1) (by decide)
  · exfalso; exact absurd (hdeg 1) (by decide)
  · exfalso; exact absurd (hdeg 1) (by decide)
  · exfalso; exact absurd (hdeg 1) (by decide)
  · exfalso; exact absurd (hdeg 1) (by decide)
  · exfalso; exact absurd (hdeg 1) (by decide)
  · exfalso; exact absurd (hdeg 1) (by decide)
  · exfalso; exact absurd (hdeg 1) (by decide)
  · exfalso; exact absurd (hdeg 1) (by decide)
  · exfalso; exact absurd (hdeg 1) (by decide)
  · exfalso; exact absurd (hdeg 1) (by decide)

private lemma case2Graph_iso_cubicCandidate (b13 b15 b25 b34 : Bool) :
    ∃ k : Fin 13, Nonempty (case2Graph b13 b15 b25 b34 ≃g cubicCandidate k) := by
  cases b13 <;> cases b15 <;> cases b25 <;> cases b34
  · exact ⟨2, iso_fin6_of_map ![0, 1, 2, 3, 4, 5] (by decide) (by decide)⟩
  · exact ⟨6, iso_fin6_of_map ![0, 1, 3, 2, 4, 5] (by decide) (by decide)⟩
  · exact ⟨6, iso_fin6_of_map ![0, 1, 5, 4, 2, 3] (by decide) (by decide)⟩
  · exact ⟨9, iso_fin6_of_map ![2, 3, 4, 5, 0, 1] (by decide) (by decide)⟩
  · exact ⟨7, iso_fin6_of_map ![0, 1, 5, 4, 2, 3] (by decide) (by decide)⟩
  · exact ⟨10, iso_fin6_of_map ![0, 4, 3, 2, 5, 1] (by decide) (by decide)⟩
  · exact ⟨9, iso_fin6_of_map ![0, 1, 5, 4, 2, 3] (by decide) (by decide)⟩
  · exact ⟨11, iso_fin6_of_map ![0, 2, 4, 3, 5, 1] (by decide) (by decide)⟩
  · exact ⟨7, iso_fin6_of_map ![0, 1, 3, 2, 4, 5] (by decide) (by decide)⟩
  · exact ⟨9, iso_fin6_of_map ![0, 1, 3, 2, 4, 5] (by decide) (by decide)⟩
  · exact ⟨10, iso_fin6_of_map ![0, 2, 3, 1, 5, 4] (by decide) (by decide)⟩
  · exact ⟨11, iso_fin6_of_map ![0, 2, 4, 5, 3, 1] (by decide) (by decide)⟩
  · exact ⟨10, iso_fin6_of_map ![0, 1, 3, 2, 5, 4] (by decide) (by decide)⟩
  · exact ⟨11, iso_fin6_of_map ![0, 1, 4, 5, 3, 2] (by decide) (by decide)⟩
  · exact ⟨11, iso_fin6_of_map ![0, 1, 2, 3, 5, 4] (by decide) (by decide)⟩
  · exact ⟨12, iso_fin6_of_map ![0, 1, 3, 2, 5, 4] (by decide) (by decide)⟩

private def moveToZeroEquiv : Fin 6 → (Fin 6 ≃ Fin 6)
  | 0 => Equiv.refl _
  | 1 => Equiv.swap 0 1
  | 2 => (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  | 3 => (Equiv.swap 0 3).trans (Equiv.swap 1 2)
  | 4 => (Equiv.swap 0 4).trans (Equiv.swap 1 5)
  | 5 => (Equiv.swap 0 5).trans (Equiv.swap 1 4)

private lemma moveToZeroEquiv_apply_zero (x : Fin 6) : moveToZeroEquiv x 0 = x := by
  fin_cases x <;> decide

private lemma moveToZeroEquiv_preserves_matching {H : SimpleGraph (Fin 6)}
    (h01 : H.Adj 0 1) (h23 : H.Adj 2 3) (h45 : H.Adj 4 5) (x : Fin 6) :
    let σ := moveToZeroEquiv x
    H.Adj (σ 0) (σ 1) ∧ H.Adj (σ 2) (σ 3) ∧ H.Adj (σ 4) (σ 5) := by
  fin_cases x <;>
    simp [moveToZeroEquiv, Equiv.swap_apply_def, h01, h01.symm, h23, h23.symm, h45, h45.symm]

private def isoOfEq {α : Type*} {G₁ G₂ : SimpleGraph α} (h : G₁ = G₂) : G₁ ≃g G₂ :=
  ⟨Equiv.refl α, by rw [h]; exact Iff.rfl⟩

private lemma relabel_matching_preserve {H : SimpleGraph (Fin 6)} [DecidableRel H.Adj]
    (σ : Fin 6 ≃ Fin 6)
    (hdeg : ∀ x : Fin 6, H.degree x ≤ 3)
    (hcov : ∀ x : Fin 6, H.degree x = 3 → H.IsVertexCover (H.neighborSet x)) :
    (∀ x : Fin 6, (H.comap σ).degree x ≤ 3) ∧
      (∀ x : Fin 6, (H.comap σ).degree x = 3 →
        (H.comap σ).IsVertexCover ((H.comap σ).neighborSet x)) ∧
      Nonempty (H ≃g H.comap σ) := by
  let e : H.comap σ ≃g H := ⟨σ, Iff.rfl⟩
  refine ⟨fun x ↦ ?_, fun x hx u v huv ↦ ?_, ⟨e.symm⟩⟩
  · rw [← e.degree_eq x]
    exact hdeg (σ x)
  · have hdeg_sx : H.degree (σ x) = 3 := (e.degree_eq x).trans hx
    exact hcov (σ x) hdeg_sx huv

private def swap2345 (b2 b4 : Bool) : Fin 6 ≃ Fin 6 :=
  (if b2 then Equiv.refl _ else Equiv.swap 2 3).trans
    (if b4 then Equiv.refl _ else Equiv.swap 4 5)

private lemma swap2345_zero (b2 b4 : Bool) : swap2345 b2 b4 0 = 0 := by
  cases b2 <;> cases b4 <;> decide

private lemma swap2345_one (b2 b4 : Bool) : swap2345 b2 b4 1 = 1 := by
  cases b2 <;> cases b4 <;> decide

private lemma swap2345_two (b2 b4 : Bool) : swap2345 b2 b4 2 = if b2 then 2 else 3 := by
  cases b2 <;> cases b4 <;> decide

private lemma swap2345_four (b2 b4 : Bool) : swap2345 b2 b4 4 = if b4 then 4 else 5 := by
  cases b2 <;> cases b4 <;> decide

private lemma swap2345_preserves_23_45 {H : SimpleGraph (Fin 6)}
    (h23 : H.Adj 2 3) (h45 : H.Adj 4 5) (b2 b4 : Bool) :
    H.Adj (swap2345 b2 b4 2) (swap2345 b2 b4 3) ∧
      H.Adj (swap2345 b2 b4 4) (swap2345 b2 b4 5) := by
  cases b2 <;> cases b4
  · exact ⟨by change H.Adj 3 2; exact h23.symm, by change H.Adj 5 4; exact h45.symm⟩
  · exact ⟨by change H.Adj 3 2; exact h23.symm, by change H.Adj 4 5; exact h45⟩
  · exact ⟨by change H.Adj 2 3; exact h23, by change H.Adj 5 4; exact h45.symm⟩
  · exact ⟨by change H.Adj 2 3; exact h23, by change H.Adj 4 5; exact h45⟩

private def moveToTwoEquiv : Fin 6 → (Fin 6 ≃ Fin 6)
  | 3 => Equiv.swap 2 3
  | 4 => (Equiv.swap 2 4).trans (Equiv.swap 3 5)
  | 5 => (Equiv.swap 2 5).trans (Equiv.swap 3 4)
  | _ => Equiv.refl _

private lemma moveToTwoEquiv_zero (x : Fin 6) : moveToTwoEquiv x 0 = 0 := by
  fin_cases x <;> decide

private lemma moveToTwoEquiv_one (x : Fin 6) : moveToTwoEquiv x 1 = 1 := by
  fin_cases x <;> decide

private lemma moveToTwoEquiv_two {x : Fin 6} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    moveToTwoEquiv x 2 = x := by
  fin_cases x
  · exact (hx0 rfl).elim
  · exact (hx1 rfl).elim
  · decide
  · decide
  · decide
  · decide

private lemma moveToTwoEquiv_preserves_23_45 {H : SimpleGraph (Fin 6)}
    (h23 : H.Adj 2 3) (h45 : H.Adj 4 5) (x : Fin 6) :
    H.Adj (moveToTwoEquiv x 2) (moveToTwoEquiv x 3) ∧
      H.Adj (moveToTwoEquiv x 4) (moveToTwoEquiv x 5) := by
  fin_cases x
  · exact ⟨h23, h45⟩
  · exact ⟨h23, h45⟩
  · exact ⟨h23, h45⟩
  · exact ⟨by change H.Adj 3 2; exact h23.symm, h45⟩
  · exact ⟨by change H.Adj 4 5; exact h45, by change H.Adj 2 3; exact h23⟩
  · exact ⟨by change H.Adj 5 4; exact h45.symm, by change H.Adj 3 2; exact h23.symm⟩

private lemma neighborFinset_eq_of_deg_three {H : SimpleGraph (Fin 6)} [DecidableRel H.Adj]
    {x a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : H.Adj x a) (hb : H.Adj x b) (hc : H.Adj x c) (hdeg : H.degree x ≤ 3) :
    H.neighborFinset x = {a, b, c} ∧ H.degree x = 3 := by
  have hsub : ({a, b, c} : Finset (Fin 6)) ⊆ H.neighborFinset x := by
    intro z hz
    rw [mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard3 : ({a, b, c} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hle : 3 ≤ (H.neighborFinset x).card := hcard3 ▸ Finset.card_le_card hsub
  have hcard_eq : (H.neighborFinset x).card = 3 := by
    have := card_neighborFinset_eq_degree H x
    omega
  exact ⟨(Finset.eq_of_subset_of_card_le hsub (by omega)).symm,
    (card_neighborFinset_eq_degree H x).symm.trans hcard_eq⟩

private lemma exists_cubicCandidate_of_fin6_deg_three (H₀ : SimpleGraph (Fin 6))
    [DecidableRel H₀.Adj]
    (h01 : H₀.Adj 0 1) (h23 : H₀.Adj 2 3) (h45 : H₀.Adj 4 5)
    (hdeg0 : H₀.degree 0 = 3)
    (hdeg : ∀ x : Fin 6, H₀.degree x ≤ 3)
    (hcov : ∀ x : Fin 6, H₀.degree x = 3 → H₀.IsVertexCover (H₀.neighborSet x)) :
    ∃ k : Fin 13, Nonempty (H₀ ≃g cubicCandidate k) := by
  have h02_or_03 : H₀.Adj 0 2 ∨ H₀.Adj 0 3 := hcov 0 hdeg0 h23
  have h04_or_05 : H₀.Adj 0 4 ∨ H₀.Adj 0 5 := hcov 0 hdeg0 h45
  let b2 := decide (H₀.Adj 0 2)
  let b4 := decide (H₀.Adj 0 4)
  let σ := swap2345 b2 b4
  let H₁ := H₀.comap σ
  obtain ⟨hdeg₁, hcov₁, ⟨e_symm⟩⟩ := relabel_matching_preserve σ hdeg hcov
  have hm01 : H₁.Adj 0 1 := by
    change H₀.Adj (σ 0) (σ 1)
    rwa [swap2345_zero, swap2345_one]
  obtain ⟨hm23, hm45⟩ := swap2345_preserves_23_45 h23 h45 b2 b4
  have hm23' : H₁.Adj 2 3 := hm23
  have hm45' : H₁.Adj 4 5 := hm45
  have hm02 : H₁.Adj 0 2 := by
    change H₀.Adj (σ 0) (σ 2)
    rw [swap2345_zero, swap2345_two]
    by_cases h2 : H₀.Adj 0 2
    · simp [b2, h2]
    · simp [b2, h2, h02_or_03.resolve_left h2]
  have hm04 : H₁.Adj 0 4 := by
    change H₀.Adj (σ 0) (σ 4)
    rw [swap2345_zero, swap2345_four]
    by_cases h4 : H₀.Adj 0 4
    · simp [b4, h4]
    · simp [b4, h4, h04_or_05.resolve_left h4]
  obtain ⟨hN0, hdeg1_0⟩ := neighborFinset_eq_of_deg_three (by decide) (by decide) (by decide)
    hm01 hm02 hm04 (hdeg₁ 0)
  have hn03 : ¬ H₁.Adj 0 3 := by
    intro h; have := (mem_neighborFinset H₁ 0 3).mpr h; rw [hN0] at this; revert this; decide
  have hn05 : ¬ H₁.Adj 0 5 := by
    intro h; have := (mem_neighborFinset H₁ 0 5).mpr h; rw [hN0] at this; revert this; decide
  have hn35 : ¬ H₁.Adj 3 5 := by
    intro h35
    rcases hcov₁ 0 hdeg1_0 h35 with h | h
    · exact hn03 h
    · exact hn05 h
  have hn12 : ¬ H₁.Adj 1 2 := by
    intro h12
    obtain ⟨hN2, hd2⟩ := neighborFinset_eq_of_deg_three (by decide) (by decide) (by decide)
      hm02.symm h12.symm hm23' (hdeg₁ 2)
    rcases hcov₁ 2 hd2 hm45' with h24 | h25
    · have := (mem_neighborFinset H₁ 2 4).mpr h24; rw [hN2] at this; revert this; decide
    · have := (mem_neighborFinset H₁ 2 5).mpr h25; rw [hN2] at this; revert this; decide
  have hn14 : ¬ H₁.Adj 1 4 := by
    intro h14
    obtain ⟨hN4, hd4⟩ := neighborFinset_eq_of_deg_three (by decide) (by decide) (by decide)
      hm04.symm h14.symm hm45' (hdeg₁ 4)
    rcases hcov₁ 4 hd4 hm23' with h42 | h43
    · have := (mem_neighborFinset H₁ 4 2).mpr h42; rw [hN4] at this; revert this; decide
    · have := (mem_neighborFinset H₁ 4 3).mpr h43; rw [hN4] at this; revert this; decide
  by_cases h24 : H₁.Adj 2 4
  · obtain ⟨hN2, hd2⟩ := neighborFinset_eq_of_deg_three (by decide) (by decide) (by decide)
      hm02.symm hm23' h24 (hdeg₁ 2)
    obtain ⟨hN4, hd4⟩ := neighborFinset_eq_of_deg_three (by decide) (by decide) (by decide)
      hm04.symm h24.symm hm45' (hdeg₁ 4)
    have hn25 : ¬ H₁.Adj 2 5 := by
      intro h; have := (mem_neighborFinset H₁ 2 5).mpr h; rw [hN2] at this; revert this; decide
    have hn34 : ¬ H₁.Adj 3 4 := by
      intro h; have := (mem_neighborFinset H₁ 4 3).mpr h.symm
      rw [hN4] at this; revert this; decide
    have hn15 : ¬ H₁.Adj 1 5 := by
      intro h15
      rcases hcov₁ 2 hd2 h15 with h21 | h25'
      · exact hn12 h21.symm
      · exact hn25 h25'
    have hn13 : ¬ H₁.Adj 1 3 := by
      intro h13
      rcases hcov₁ 4 hd4 h13 with h41 | h43
      · exact hn14 h41.symm
      · exact hn34 h43.symm
    have hH1_eq : H₁ = cubicCandidate 5 := by
      ext u v
      fin_cases u <;> fin_cases v <;>
        simp [cubicCandidate, cubicCandidateEdges, hm01, hm01.symm, hm02, hm02.symm, hn03,
          show ¬ H₁.Adj 3 0 from fun h ↦ hn03 h.symm, hm04, hm04.symm, hn05,
          show ¬ H₁.Adj 5 0 from fun h ↦ hn05 h.symm, hn12,
          show ¬ H₁.Adj 2 1 from fun h ↦ hn12 h.symm, hn13,
          show ¬ H₁.Adj 3 1 from fun h ↦ hn13 h.symm, hn14,
          show ¬ H₁.Adj 4 1 from fun h ↦ hn14 h.symm, hn15,
          show ¬ H₁.Adj 5 1 from fun h ↦ hn15 h.symm, hm23', hm23'.symm, h24, h24.symm, hn25,
          show ¬ H₁.Adj 5 2 from fun h ↦ hn25 h.symm, hn34,
          show ¬ H₁.Adj 4 3 from fun h ↦ hn34 h.symm, hn35,
          show ¬ H₁.Adj 5 3 from fun h ↦ hn35 h.symm, hm45', hm45'.symm]
    exact ⟨5, ⟨e_symm.trans (isoOfEq hH1_eq)⟩⟩
  · let b13 := decide (H₁.Adj 1 3)
    let b15 := decide (H₁.Adj 1 5)
    let b25 := decide (H₁.Adj 2 5)
    let b34 := decide (H₁.Adj 3 4)
    have hH1_eq : H₁ = case2Graph b13 b15 b25 b34 := by
      ext u v
      have h31 : H₁.Adj 3 1 ↔ H₁.Adj 1 3 := H₁.adj_comm 3 1
      have h51 : H₁.Adj 5 1 ↔ H₁.Adj 1 5 := H₁.adj_comm 5 1
      have h52 : H₁.Adj 5 2 ↔ H₁.Adj 2 5 := H₁.adj_comm 5 2
      have h43 : H₁.Adj 4 3 ↔ H₁.Adj 3 4 := H₁.adj_comm 4 3
      fin_cases u <;> fin_cases v <;>
        simp [case2Graph, b13, b15, b25, b34, hm01, hm01.symm, hm02, hm02.symm, hn03,
          show ¬ H₁.Adj 3 0 from fun h ↦ hn03 h.symm, hm04, hm04.symm, hn05,
          show ¬ H₁.Adj 5 0 from fun h ↦ hn05 h.symm, hn12,
          show ¬ H₁.Adj 2 1 from fun h ↦ hn12 h.symm, hn14,
          show ¬ H₁.Adj 4 1 from fun h ↦ hn14 h.symm, hm23', hm23'.symm, h24,
          show ¬ H₁.Adj 4 2 from fun h ↦ h24 h.symm, hn35,
          show ¬ H₁.Adj 5 3 from fun h ↦ hn35 h.symm, hm45', hm45'.symm, h31, h51, h52, h43]
    obtain ⟨k, ⟨ek⟩⟩ := case2Graph_iso_cubicCandidate b13 b15 b25 b34
    exact ⟨k, ⟨(e_symm.trans (isoOfEq hH1_eq)).trans ek⟩⟩

private lemma not_adj_third_of_deg_le_two {H : SimpleGraph (Fin 6)} [DecidableRel H.Adj]
    (x a b c : Fin 6) (hab : a ≠ b) (hac : c ≠ a) (hbc : c ≠ b)
    (ha : H.Adj x a) (hb : H.Adj x b) (hdeg : H.degree x ≤ 2) :
    ¬ H.Adj x c := by
  intro hc
  have hsub : ({a, b, c} : Finset (Fin 6)) ⊆ H.neighborFinset x := by
    intro z hz
    rw [mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have h3 : 3 ≤ ({a, b, c} : Finset (Fin 6)).card := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac.symm]), Finset.card_pair hbc.symm]
  have := (h3.trans (Finset.card_le_card hsub)).trans_eq (card_neighborFinset_eq_degree H x)
  omega

private lemma exists_cubicCandidate_of_fin6_deg_le_two (H₀ : SimpleGraph (Fin 6))
    [DecidableRel H₀.Adj]
    (h01 : H₀.Adj 0 1) (h23 : H₀.Adj 2 3) (h45 : H₀.Adj 4 5)
    (hdeg : ∀ x : Fin 6, H₀.degree x ≤ 2) :
    ∃ k : Fin 13, Nonempty (H₀ ≃g cubicCandidate k) := by
  by_cases hex : ∃ u v : Fin 6, u / 2 ≠ v / 2 ∧ H₀.Adj u v
  · obtain ⟨u, v, huv_blk, huv⟩ := hex
    let σ₀ := moveToZeroEquiv u
    let H' := H₀.comap σ₀
    let e₀ : H' ≃g H₀ := ⟨σ₀, Iff.rfl⟩
    have hm' := moveToZeroEquiv_preserves_matching h01 h23 h45 u
    have hm01' : H'.Adj 0 1 := hm'.1
    have hm23' : H'.Adj 2 3 := hm'.2.1
    have hm45' : H'.Adj 4 5 := hm'.2.2
    have hdeg' : ∀ x : Fin 6, H'.degree x ≤ 2 := fun x ↦ by
      rw [← e₀.degree_eq x]; exact hdeg (σ₀ x)
    let w : Fin 6 := σ₀.symm v
    have h0w : H'.Adj 0 w := by
      change H₀.Adj (σ₀ 0) (σ₀ (σ₀.symm v))
      rwa [moveToZeroEquiv_apply_zero, σ₀.apply_symm_apply]
    have hw_not01 : w ≠ 0 ∧ w ≠ 1 := by
      refine ⟨h0w.ne', fun hw1 ↦ huv_blk ?_⟩
      have hv_eq : v = σ₀ 1 := by rw [← hw1, σ₀.apply_symm_apply]
      have hu_eq : u = σ₀ 0 := (moveToZeroEquiv_apply_zero u).symm
      rw [hu_eq, hv_eq]
      fin_cases u <;> decide
    let σ₁ := moveToTwoEquiv w
    let H₁ := H'.comap σ₁
    let e₁ : H₁ ≃g H' := ⟨σ₁, Iff.rfl⟩
    have hdeg₁ : ∀ x : Fin 6, H₁.degree x ≤ 2 := fun x ↦ by
      rw [← e₁.degree_eq x]; exact hdeg' (σ₁ x)
    have hm01 : H₁.Adj 0 1 := by
      change H'.Adj (σ₁ 0) (σ₁ 1)
      rwa [moveToTwoEquiv_zero, moveToTwoEquiv_one]
    have hm02 : H₁.Adj 0 2 := by
      change H'.Adj (σ₁ 0) (σ₁ 2)
      rwa [moveToTwoEquiv_zero, moveToTwoEquiv_two hw_not01.1 hw_not01.2]
    obtain ⟨hm23, hm45⟩ := moveToTwoEquiv_preserves_23_45 hm23' hm45' w
    have hm23'' : H₁.Adj 2 3 := hm23
    have hm45'' : H₁.Adj 4 5 := hm45
    have hn03 := not_adj_third_of_deg_le_two 0 1 2 3 (by decide) (by decide) (by decide)
      hm01 hm02 (hdeg₁ 0)
    have hn04 := not_adj_third_of_deg_le_two 0 1 2 4 (by decide) (by decide) (by decide)
      hm01 hm02 (hdeg₁ 0)
    have hn05 := not_adj_third_of_deg_le_two 0 1 2 5 (by decide) (by decide) (by decide)
      hm01 hm02 (hdeg₁ 0)
    have hn21 := not_adj_third_of_deg_le_two 2 0 3 1 (by decide) (by decide) (by decide)
      hm02.symm hm23'' (hdeg₁ 2)
    have hn24 := not_adj_third_of_deg_le_two 2 0 3 4 (by decide) (by decide) (by decide)
      hm02.symm hm23'' (hdeg₁ 2)
    have hn25 := not_adj_third_of_deg_le_two 2 0 3 5 (by decide) (by decide) (by decide)
      hm02.symm hm23'' (hdeg₁ 2)
    let b13 := decide (H₁.Adj 1 3)
    let b14 := decide (H₁.Adj 1 4)
    let b15 := decide (H₁.Adj 1 5)
    let b34 := decide (H₁.Adj 3 4)
    let b35 := decide (H₁.Adj 3 5)
    have hH1_eq : H₁ = case1Graph b13 b14 b15 b34 b35 := by
      ext x y
      have h31 : H₁.Adj 3 1 ↔ H₁.Adj 1 3 := H₁.adj_comm 3 1
      have h41 : H₁.Adj 4 1 ↔ H₁.Adj 1 4 := H₁.adj_comm 4 1
      have h51 : H₁.Adj 5 1 ↔ H₁.Adj 1 5 := H₁.adj_comm 5 1
      have h43 : H₁.Adj 4 3 ↔ H₁.Adj 3 4 := H₁.adj_comm 4 3
      have h53 : H₁.Adj 5 3 ↔ H₁.Adj 3 5 := H₁.adj_comm 5 3
      fin_cases x <;> fin_cases y <;>
        simp [case1Graph, b13, b14, b15, b34, b35, hm01, hm01.symm, hm02, hm02.symm, hn03,
          show ¬ H₁.Adj 3 0 from fun h ↦ hn03 h.symm, hn04,
          show ¬ H₁.Adj 4 0 from fun h ↦ hn04 h.symm, hn05,
          show ¬ H₁.Adj 5 0 from fun h ↦ hn05 h.symm, hn21,
          show ¬ H₁.Adj 1 2 from fun h ↦ hn21 h.symm, hm23'', hm23''.symm, hn24,
          show ¬ H₁.Adj 4 2 from fun h ↦ hn24 h.symm, hn25,
          show ¬ H₁.Adj 5 2 from fun h ↦ hn25 h.symm, hm45'', hm45''.symm,
          h31, h41, h51, h43, h53]
    obtain ⟨k, ⟨ek⟩⟩ := case1Graph_iso_cubicCandidate b13 b14 b15 b34 b35
      (fun x ↦ ((isoOfEq hH1_eq).degree_eq x).trans_le (hdeg₁ x))
    exact ⟨k, ⟨((e₀.symm.trans e₁.symm).trans (isoOfEq hH1_eq)).trans ek⟩⟩
  · push Not at hex
    have hH0_eq : H₀ = cubicCandidate 0 := by
      ext u v
      fin_cases u <;> fin_cases v <;>
        first
        | (simp [cubicCandidate, cubicCandidateEdges, h01, h01.symm, h23, h23.symm, h45, h45.symm];
            done)
        | exact iff_of_false (hex _ _ (by decide)) (by decide)
    exact ⟨0, ⟨isoOfEq hH0_eq⟩⟩

private lemma fin6_vec_injective_of_matching {α : Type*} {H : SimpleGraph α}
    {M : Finset (Sym2 α)} (hM : H.IsMatchingSet (M : Set (Sym2 α)))
    {e₀ e₁ e₂ : Sym2 α} (he₀ : e₀ ∈ M) (he₁ : e₁ ∈ M) (he₂ : e₂ ∈ M)
    (hne01 : e₀ ≠ e₁) (hne02 : e₀ ≠ e₂) (hne12 : e₁ ≠ e₂)
    {a₀ a₁ a₂ a₃ a₄ a₅ : α}
    (h0 : e₀ = s(a₀, a₁)) (h1 : e₁ = s(a₂, a₃)) (h2 : e₂ = s(a₄, a₅)) :
    Function.Injective ![a₀, a₁, a₂, a₃, a₄, a₅] := by
  have hnd0 : a₀ ≠ a₁ := by simpa [h0] using hM.not_isDiag he₀
  have hnd1 : a₂ ≠ a₃ := by simpa [h1] using hM.not_isDiag he₁
  have hnd2 : a₄ ≠ a₅ := by simpa [h2] using hM.not_isDiag he₂
  have hd01 : Disjoint (s(a₀, a₁) : Set α) (s(a₂, a₃) : Set α) := h0 ▸ h1 ▸ hM.2 he₀ he₁ hne01
  have hd02 : Disjoint (s(a₀, a₁) : Set α) (s(a₄, a₅) : Set α) := h0 ▸ h2 ▸ hM.2 he₀ he₂ hne02
  have hd12 : Disjoint (s(a₂, a₃) : Set α) (s(a₄, a₅) : Set α) := h1 ▸ h2 ▸ hM.2 he₁ he₂ hne12
  have h02' : a₀ ≠ a₂ := fun h ↦ Set.disjoint_left.mp hd01
    (Sym2.mem_mk_left a₀ a₁) (h ▸ Sym2.mem_mk_left a₂ a₃)
  have h03' : a₀ ≠ a₃ := fun h ↦ Set.disjoint_left.mp hd01
    (Sym2.mem_mk_left a₀ a₁) (h ▸ Sym2.mem_mk_right a₂ a₃)
  have h12' : a₁ ≠ a₂ := fun h ↦ Set.disjoint_left.mp hd01
    (Sym2.mem_mk_right a₀ a₁) (h ▸ Sym2.mem_mk_left a₂ a₃)
  have h13' : a₁ ≠ a₃ := fun h ↦ Set.disjoint_left.mp hd01
    (Sym2.mem_mk_right a₀ a₁) (h ▸ Sym2.mem_mk_right a₂ a₃)
  have h04' : a₀ ≠ a₄ := fun h ↦ Set.disjoint_left.mp hd02
    (Sym2.mem_mk_left a₀ a₁) (h ▸ Sym2.mem_mk_left a₄ a₅)
  have h05' : a₀ ≠ a₅ := fun h ↦ Set.disjoint_left.mp hd02
    (Sym2.mem_mk_left a₀ a₁) (h ▸ Sym2.mem_mk_right a₄ a₅)
  have h14' : a₁ ≠ a₄ := fun h ↦ Set.disjoint_left.mp hd02
    (Sym2.mem_mk_right a₀ a₁) (h ▸ Sym2.mem_mk_left a₄ a₅)
  have h15' : a₁ ≠ a₅ := fun h ↦ Set.disjoint_left.mp hd02
    (Sym2.mem_mk_right a₀ a₁) (h ▸ Sym2.mem_mk_right a₄ a₅)
  have h24' : a₂ ≠ a₄ := fun h ↦ Set.disjoint_left.mp hd12
    (Sym2.mem_mk_left a₂ a₃) (h ▸ Sym2.mem_mk_left a₄ a₅)
  have h25' : a₂ ≠ a₅ := fun h ↦ Set.disjoint_left.mp hd12
    (Sym2.mem_mk_left a₂ a₃) (h ▸ Sym2.mem_mk_right a₄ a₅)
  have h34' : a₃ ≠ a₄ := fun h ↦ Set.disjoint_left.mp hd12
    (Sym2.mem_mk_right a₂ a₃) (h ▸ Sym2.mem_mk_left a₄ a₅)
  have h35' : a₃ ≠ a₅ := fun h ↦ Set.disjoint_left.mp hd12
    (Sym2.mem_mk_right a₂ a₃) (h ▸ Sym2.mem_mk_right a₄ a₅)
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij <;>
    first
    | rfl
    | exact (hnd0 hij).elim | exact (hnd0 hij.symm).elim
    | exact (hnd1 hij).elim | exact (hnd1 hij.symm).elim
    | exact (hnd2 hij).elim | exact (hnd2 hij.symm).elim
    | exact (h02' hij).elim | exact (h02' hij.symm).elim
    | exact (h03' hij).elim | exact (h03' hij.symm).elim
    | exact (h12' hij).elim | exact (h12' hij.symm).elim
    | exact (h13' hij).elim | exact (h13' hij.symm).elim
    | exact (h04' hij).elim | exact (h04' hij.symm).elim
    | exact (h05' hij).elim | exact (h05' hij.symm).elim
    | exact (h14' hij).elim | exact (h14' hij.symm).elim
    | exact (h15' hij).elim | exact (h15' hij.symm).elim
    | exact (h24' hij).elim | exact (h24' hij.symm).elim
    | exact (h25' hij).elim | exact (h25' hij.symm).elim
    | exact (h34' hij).elim | exact (h34' hij.symm).elim
    | exact (h35' hij).elim | exact (h35' hij.symm).elim

/-- Every optimal total coalition graph with $\Delta(G) = 3$, $TC(G) = 6$, and matching number `3`
is isomorphic to a unique candidate graph `cubicCandidate k` (`k : Fin 13`). -/
theorem totalCoalitionGraph_iso_cubicCandidate {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : G.maxDegree = 3) (hTC : totalCoalitionNumber G = 6)
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsOptimalTotalCoalitionPartition G P)
    (hm : (totalCoalitionGraph G P).maxMatchingSize = 3) :
    ∃! k : Fin 13, Nonempty (totalCoalitionGraph G P ≃g cubicCandidate k) := by
  classical
  let H := totalCoalitionGraph G P
  have hcard : Fintype.card P.parts = 6 := by
    rw [Fintype.card_coe, hP.2, hTC]
  have hdeg : ∀ x : P.parts, H.degree x ≤ 3 := fun x ↦
    (H.degree_le_maxDegree x).trans (hΔ ▸ totalCoalitionGraph_maxDegree_le hP.1)
  have hcov : ∀ x : P.parts, H.degree x = 3 → H.IsVertexCover (H.neighborSet x) := fun x hx ↦
    isVertexCover_neighborSet_of_degree_eq_maxDegree hP.1 (hx.trans hΔ.symm)
  obtain ⟨M, hM, hMcard⟩ := H.exists_isMatchingSet_card_eq_maxMatchingSize
  have hM3 : M.card = 3 := hMcard.trans hm
  obtain ⟨e₀, e₁, e₂, hne01, hne02, hne12, hMeq⟩ := Finset.card_eq_three.mp hM3
  have he₀ : e₀ ∈ M := hMeq ▸ Finset.mem_insert_self _ _
  have he₁ : e₁ ∈ M := hMeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have he₂ : e₂ ∈ M := hMeq ▸ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨a₀, a₁, h0⟩ : ∃ a₀ a₁ : P.parts, e₀ = s(a₀, a₁) := by
    induction e₀ using Sym2.ind with | _ x y => exact ⟨x, y, rfl⟩
  obtain ⟨a₂, a₃, h1⟩ : ∃ a₂ a₃ : P.parts, e₁ = s(a₂, a₃) := by
    induction e₁ using Sym2.ind with | _ x y => exact ⟨x, y, rfl⟩
  obtain ⟨a₄, a₅, h2⟩ : ∃ a₄ a₅ : P.parts, e₂ = s(a₄, a₅) := by
    induction e₂ using Sym2.ind with | _ x y => exact ⟨x, y, rfl⟩
  have hinj := fin6_vec_injective_of_matching hM he₀ he₁ he₂ hne01 hne02 hne12 h0 h1 h2
  let φ : Fin 6 ≃ P.parts := Equiv.ofBijective ![a₀, a₁, a₂, a₃, a₄, a₅]
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard.symm⟩)
  let H₀ : SimpleGraph (Fin 6) := H.comap φ
  let eφ : H₀ ≃g H := ⟨φ, Iff.rfl⟩
  have hm01 : H₀.Adj 0 1 := by simpa [H₀, φ, h0] using hM.1 he₀
  have hm23 : H₀.Adj 2 3 := by simpa [H₀, φ, h1] using hM.1 he₁
  have hm45 : H₀.Adj 4 5 := by simpa [H₀, φ, h2] using hM.1 he₂
  have hdeg₀ : ∀ x : Fin 6, H₀.degree x ≤ 3 := fun x ↦ by
    rw [← eφ.degree_eq x]; exact hdeg (φ x)
  have hcov₀ : ∀ x : Fin 6, H₀.degree x = 3 → H₀.IsVertexCover (H₀.neighborSet x) :=
    fun x hx u v huv ↦ hcov (φ x) ((eφ.degree_eq x).trans hx) huv
  suffices hex : ∃ k : Fin 13, Nonempty (H₀ ≃g cubicCandidate k) by
    obtain ⟨k, ⟨ek⟩⟩ := hex
    refine ⟨k, ⟨eφ.symm.trans ek⟩, fun k' ⟨ek'⟩ ↦ ?_⟩
    by_contra hne
    exact not_nonempty_iso_cubicCandidate_of_ne hne ⟨ek'.symm.trans (eφ.symm.trans ek)⟩
  by_cases hd3 : ∃ x : Fin 6, H₀.degree x = 3
  · obtain ⟨x, hx⟩ := hd3
    let σ := moveToZeroEquiv x
    obtain ⟨hdeg', hcov', ⟨eσ⟩⟩ := relabel_matching_preserve σ hdeg₀ hcov₀
    have hm' := moveToZeroEquiv_preserves_matching hm01 hm23 hm45 x
    let eσ' : H₀.comap σ ≃g H₀ := ⟨σ, Iff.rfl⟩
    have hdeg0' : (H₀.comap σ).degree 0 = 3 := by
      rw [← eσ'.degree_eq 0]
      change H₀.degree (σ 0) = 3
      rw [moveToZeroEquiv_apply_zero]
      exact hx
    obtain ⟨k, ⟨ek⟩⟩ := exists_cubicCandidate_of_fin6_deg_three (H₀.comap σ)
      hm'.1 hm'.2.1 hm'.2.2 hdeg0' hdeg' hcov'
    exact ⟨k, ⟨eσ.trans ek⟩⟩
  · push Not at hd3
    have hd2 : ∀ x : Fin 6, H₀.degree x ≤ 2 := fun x ↦ by
      have := hdeg₀ x; have := hd3 x; omega
    exact exists_cubicCandidate_of_fin6_deg_le_two H₀ hm01 hm23 hm45 hd2

end ClassificationProof

section SixCycleLemmaAndExclusions

variable {V : Type*}

/-- If $\Delta(G) \le 3$ and $TCG(G, P)$ contains a 6-vertex path $V_0 V_1 V_2 V_3 V_4 V_5$, then
the chord $V_1 V_4$ is also an edge of $TCG(G, P)$. -/
theorem totalCoalitionGraph_adj_of_path_six [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 3)
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsTotalCoalitionPartition G P)
    (W : Fin 6 → P.parts) (hinj : Function.Injective W)
    (hpath : ∀ i : Fin 5, (totalCoalitionGraph G P).Adj (W i.castSucc) (W i.succ)) :
    (totalCoalitionGraph G P).Adj (W 1) (W 4) := by
  classical
  have h14_ne : (W 1).1 ≠ (W 4).1 := Subtype.coe_ne_coe.mpr (hinj.ne (by decide))
  refine ⟨Finset.disjoint_coe.mpr (P.disjoint (W 1).2 (W 4).2 h14_ne),
    hP.1 (W 1).1 (W 1).2, hP.1 (W 4).1 (W 4).2, ?_⟩
  by_contra hnot_dom
  rw [isTotalDominatingSet_iff, not_forall] at hnot_dom
  obtain ⟨v, hv⟩ := hnot_dom
  push Not at hv
  have hwit : ∀ {i j : Fin 6}, (totalCoalitionGraph G P).Adj (W i) (W j) →
      (i = 1 ∨ i = 4) → ∃ w ∈ G.neighborFinset v, w ∈ (W j).1 := by
    intro i j hadj hi
    obtain ⟨w, hw, hvw⟩ := hadj.2.2.2 v
    rcases hw with hwi | hwj
    · rcases hi with rfl | rfl
      · exact (hv w (Set.mem_union_left _ hwi) hvw).elim
      · exact (hv w (Set.mem_union_right _ hwi) hvw).elim
    · exact ⟨w, (mem_neighborFinset G v w).mpr hvw, Finset.mem_coe.mp hwj⟩
  obtain ⟨w₀, hw₀N, hw₀⟩ := hwit (hpath 0).symm (Or.inl rfl)
  obtain ⟨w₂, hw₂N, hw₂⟩ := hwit (hpath 1) (Or.inl rfl)
  obtain ⟨w₃, hw₃N, hw₃⟩ := hwit (hpath 3).symm (Or.inr rfl)
  obtain ⟨w₅, hw₅N, hw₅⟩ := hwit (hpath 4) (Or.inr rfl)
  have hne_w : ∀ {i j : Fin 6} {x y : V}, i ≠ j → x ∈ (W i).1 → y ∈ (W j).1 → x ≠ y := by
    intro i j x y hij hx hy hxy
    exact Finset.disjoint_left.mp
      (P.disjoint (W i).2 (W j).2 (Subtype.coe_ne_coe.mpr (hinj.ne hij))) hx (hxy ▸ hy)
  have hsub : ({w₀, w₂, w₃, w₅} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({w₀, w₂, w₃, w₅} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem
          (by simp [hne_w (by decide) hw₀ hw₂, hne_w (by decide) hw₀ hw₃,
            hne_w (by decide) hw₀ hw₅]),
        Finset.card_insert_of_notMem
          (by simp [hne_w (by decide) hw₂ hw₃, hne_w (by decide) hw₂ hw₅]),
        Finset.card_pair (hne_w (by decide) hw₃ hw₅)]
  have hle := (hcard4 ▸ Finset.card_le_card hsub).trans_eq (card_neighborFinset_eq_degree G v)
  have := G.degree_le_maxDegree v
  omega

/-- If $\Delta(G) \le 3$, $|P| = 6$, and $TCG(G, P)$ contains a 6-cycle $V_0 V_1 V_2 V_3 V_4 V_5$,
then $TCG(G, P)$ is isomorphic to $K_{3,3}$ (`completeBipartiteGraph (Fin 3) (Fin 3)`). -/
theorem totalCoalitionGraph_iso_completeBipartiteGraph_of_cycle_six [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 3)
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsTotalCoalitionPartition G P)
    (hcard : P.parts.card = 6)
    (W : Fin 6 → P.parts) (hinj : Function.Injective W)
    (hcyc : ∀ i : Fin 6, (totalCoalitionGraph G P).Adj (W i) (W (i + 1))) :
    Nonempty (totalCoalitionGraph G P ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  classical
  let H := totalCoalitionGraph G P
  have hchord : ∀ k : Fin 6, H.Adj (W (k + 1)) (W (k + 4)) := by
    intro k
    let Wk : Fin 6 → P.parts := fun i ↦ W (k + i)
    have hWk_inj : Function.Injective Wk := fun i j hij ↦ add_left_cancel (hinj hij)
    have hWk_path : ∀ i : Fin 5, H.Adj (Wk i.castSucc) (Wk i.succ) := by
      intro i
      have hsucc : k + i.succ = (k + i.castSucc) + 1 := by
        fin_cases k <;> fin_cases i <;> decide
      change H.Adj (W (k + i.castSucc)) (W (k + i.succ))
      rw [hsucc]
      exact hcyc (k + i.castSucc)
    exact totalCoalitionGraph_adj_of_path_six hΔ hP Wk hWk_inj hWk_path
  have h14 : H.Adj (W 1) (W 4) := by simpa using hchord 0
  have h25 : H.Adj (W 2) (W 5) := by simpa using hchord 1
  have h30 : H.Adj (W 3) (W 0) := by simpa using hchord 2
  have h01 : H.Adj (W 0) (W 1) := hcyc 0
  have h12 : H.Adj (W 1) (W 2) := hcyc 1
  have h23 : H.Adj (W 2) (W 3) := hcyc 2
  have h34 : H.Adj (W 3) (W 4) := hcyc 3
  have h45 : H.Adj (W 4) (W 5) := hcyc 4
  have h50 : H.Adj (W 5) (W 0) := hcyc 5
  have hcard_parts : Fintype.card P.parts = 6 := (Fintype.card_coe P.parts).trans hcard
  let φ : Fin 6 ≃ P.parts := Equiv.ofBijective W
    ((Fintype.bijective_iff_injective_and_card W).mpr ⟨hinj, hcard_parts.symm⟩)
  let H₀ : SimpleGraph (Fin 6) := H.comap φ
  let eφ : H₀ ≃g H := ⟨φ, Iff.rfl⟩
  have hdeg₀ : ∀ x : Fin 6, H₀.degree x ≤ 3 := fun x ↦ by
    rw [← eφ.degree_eq x]
    exact (H.degree_le_maxDegree (φ x)).trans ((totalCoalitionGraph_maxDegree_le hP).trans hΔ)
  have hm01 : H₀.Adj 0 1 := h01
  have hm03 : H₀.Adj 0 3 := h30.symm
  have hm05 : H₀.Adj 0 5 := h50.symm
  have hm12 : H₀.Adj 1 2 := h12
  have hm14 : H₀.Adj 1 4 := h14
  have hm23 : H₀.Adj 2 3 := h23
  have hm25 : H₀.Adj 2 5 := h25
  have hm34 : H₀.Adj 3 4 := h34
  have hm45 : H₀.Adj 4 5 := h45
  obtain ⟨hN0, -⟩ := neighborFinset_eq_of_deg_three (by decide) (by decide) (by decide)
    hm01 hm03 hm05 (hdeg₀ 0)
  obtain ⟨hN1, -⟩ := neighborFinset_eq_of_deg_three (by decide) (by decide) (by decide)
    hm01.symm hm12 hm14 (hdeg₀ 1)
  obtain ⟨hN2, -⟩ := neighborFinset_eq_of_deg_three (by decide) (by decide) (by decide)
    hm12.symm hm23 hm25 (hdeg₀ 2)
  obtain ⟨hN3, -⟩ := neighborFinset_eq_of_deg_three (by decide) (by decide) (by decide)
    hm03.symm hm23.symm hm34 (hdeg₀ 3)
  have hn02 : ¬ H₀.Adj 0 2 := by
    intro h; have := (mem_neighborFinset H₀ 0 2).mpr h; rw [hN0] at this; revert this; decide
  have hn04 : ¬ H₀.Adj 0 4 := by
    intro h; have := (mem_neighborFinset H₀ 0 4).mpr h; rw [hN0] at this; revert this; decide
  have hn13 : ¬ H₀.Adj 1 3 := by
    intro h; have := (mem_neighborFinset H₀ 1 3).mpr h; rw [hN1] at this; revert this; decide
  have hn15 : ¬ H₀.Adj 1 5 := by
    intro h; have := (mem_neighborFinset H₀ 1 5).mpr h; rw [hN1] at this; revert this; decide
  have hn24 : ¬ H₀.Adj 2 4 := by
    intro h; have := (mem_neighborFinset H₀ 2 4).mpr h; rw [hN2] at this; revert this; decide
  have hn35 : ¬ H₀.Adj 3 5 := by
    intro h; have := (mem_neighborFinset H₀ 3 5).mpr h; rw [hN3] at this; revert this; decide
  have hH0_eq : H₀ = cubicCandidate 12 := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      simp [cubicCandidate, cubicCandidateEdges, hm01, hm01.symm, hn02,
        show ¬ H₀.Adj 2 0 from fun h ↦ hn02 h.symm, hm03, hm03.symm, hn04,
        show ¬ H₀.Adj 4 0 from fun h ↦ hn04 h.symm, hm05, hm05.symm, hm12, hm12.symm, hn13,
        show ¬ H₀.Adj 3 1 from fun h ↦ hn13 h.symm, hm14, hm14.symm, hn15,
        show ¬ H₀.Adj 5 1 from fun h ↦ hn15 h.symm, hm23, hm23.symm, hn24,
        show ¬ H₀.Adj 4 2 from fun h ↦ hn24 h.symm, hm25, hm25.symm, hm34, hm34.symm, hn35,
        show ¬ H₀.Adj 5 3 from fun h ↦ hn35 h.symm, hm45, hm45.symm]
  obtain ⟨e12⟩ := cubicCandidate_twelve_iso_completeBipartiteGraph
  exact ⟨(eφ.symm.trans (isoOfEq hH0_eq)).trans e12⟩

/-- Optimal-partition specialization of
`totalCoalitionGraph_iso_completeBipartiteGraph_of_cycle_six` when $\Delta(G) = 3$ and
$TC(G) = 6$. -/
theorem optimal_totalCoalitionGraph_iso_completeBipartiteGraph_of_cycle_six
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : G.maxDegree = 3) (hTC : totalCoalitionNumber G = 6)
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsOptimalTotalCoalitionPartition G P)
    (W : Fin 6 → P.parts) (hinj : Function.Injective W)
    (hcyc : ∀ i : Fin 6, (totalCoalitionGraph G P).Adj (W i) (W (i + 1))) :
    Nonempty (totalCoalitionGraph G P ≃g completeBipartiteGraph (Fin 3) (Fin 3)) :=
  totalCoalitionGraph_iso_completeBipartiteGraph_of_cycle_six
    (hΔ ▸ le_rfl) hP.1 (hP.2.trans hTC) W hinj hcyc

private lemma exclude_by_six_path [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 3)
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsTotalCoalitionPartition G P)
    {k : Fin 13} (p : Fin 6 → Fin 6) (hp : Function.Injective p)
    (hpath : ∀ i : Fin 5, (cubicCandidate k).Adj (p i.castSucc) (p i.succ))
    (hmiss : ¬ (cubicCandidate k).Adj (p 1) (p 4))
    (e : totalCoalitionGraph G P ≃g cubicCandidate k) : False := by
  let W : Fin 6 → P.parts := fun i ↦ e.symm (p i)
  have hWinj : Function.Injective W := e.symm.injective.comp hp
  have hWpath : ∀ i : Fin 5, (totalCoalitionGraph G P).Adj (W i.castSucc) (W i.succ) :=
    fun i ↦ e.symm.map_adj_iff.mpr (hpath i)
  have hchord := totalCoalitionGraph_adj_of_path_six hΔ hP W hWinj hWpath
  exact hmiss (by simpa [W] using e.map_adj_iff.mpr hchord)

/-- None of the 5 excluded candidates (`k ∈ {4, 7, 8, 10, 11}`, i.e.
`¬ IsRealizableCubicCandidate k`) can occur as an optimal total coalition graph when
$\Delta(G) = 3$ and $TC(G) = 6$. -/
theorem not_nonempty_totalCoalitionGraph_iso_cubicCandidate_of_not_realizable
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : G.maxDegree = 3) (hTC : totalCoalitionNumber G = 6)
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsOptimalTotalCoalitionPartition G P)
    {k : Fin 13} (hk : ¬ IsRealizableCubicCandidate k) :
    ¬ Nonempty (totalCoalitionGraph G P ≃g cubicCandidate k) := by
  rintro ⟨e⟩
  fin_cases k
  · exact hk (by decide)
  · exact hk (by decide)
  · exact hk (by decide)
  · exact hk (by decide)
  · exact exclude_by_six_path (hΔ ▸ le_rfl) hP.1 ![3, 2, 1, 0, 4, 5]
      (by decide) (by decide) (by decide) e
  · exact hk (by decide)
  · exact hk (by decide)
  · exact exclude_by_six_path (hΔ ▸ le_rfl) hP.1 ![1, 2, 3, 0, 4, 5]
      (by decide) (by decide) (by decide) e
  · let p : Fin 6 → Fin 6 := ![0, 1, 3, 2, 4, 5]
    have hp : Function.Injective p := by decide
    have hcyc8 : ∀ i : Fin 6, (cubicCandidate 8).Adj (p i) (p (i + 1)) := by decide
    let W : Fin 6 → P.parts := fun i ↦ e.symm (p i)
    obtain ⟨ebip⟩ := optimal_totalCoalitionGraph_iso_completeBipartiteGraph_of_cycle_six
      hΔ hTC hP W (e.symm.injective.comp hp)
      (fun i ↦ e.symm.map_adj_iff.mpr (hcyc8 i))
    obtain ⟨e12⟩ := cubicCandidate_twelve_iso_completeBipartiteGraph
    exact not_nonempty_iso_cubicCandidate_of_ne (by decide : (8 : Fin 13) ≠ 12)
      ⟨e.symm.trans (ebip.trans e12.symm)⟩
  · exact hk (by decide)
  · exact exclude_by_six_path (hΔ ▸ le_rfl) hP.1 ![0, 3, 2, 1, 4, 5]
      (by decide) (by decide) (by decide) e
  · exact exclude_by_six_path (hΔ ▸ le_rfl) hP.1 ![0, 5, 4, 1, 3, 2]
      (by decide) (by decide) (by decide) e
  · exact hk (by decide)

/-- Every optimal total coalition graph with $\Delta(G) = 3$, $TC(G) = 6$, and matching number `3`
is isomorphic to a unique `cubicCandidate k` satisfying `IsRealizableCubicCandidate k`. -/
theorem existsUnique_realizable_cubicCandidate_iso [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : G.maxDegree = 3) (hTC : totalCoalitionNumber G = 6)
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsOptimalTotalCoalitionPartition G P)
    (hm : (totalCoalitionGraph G P).maxMatchingSize = 3) :
    ∃! k : Fin 13,
      IsRealizableCubicCandidate k ∧ Nonempty (totalCoalitionGraph G P ≃g cubicCandidate k) := by
  obtain ⟨k, hk_iso, hk_uniq⟩ := totalCoalitionGraph_iso_cubicCandidate hΔ hTC hP hm
  have hk_real : IsRealizableCubicCandidate k := by
    by_contra hnot
    exact not_nonempty_totalCoalitionGraph_iso_cubicCandidate_of_not_realizable
      hΔ hTC hP hnot hk_iso
  exact ⟨k, ⟨hk_real, hk_iso⟩, fun k' ⟨_, hk'_iso⟩ ↦ hk_uniq k' hk'_iso⟩

end SixCycleLemmaAndExclusions

end Papers.arxiv_2301_09979
