module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pralhad M. Shinde, "Laplacian Spectra of
   Semigraphs", arXiv:2307.03209, https://arxiv.org/abs/2307.03209. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03209.EigenvalueBounds
public import Papers.arxiv_2307_03209.StarSpectra

/-!
# Formal Disproofs of the Overstated Literal Bounds in Section 3

This module provides standard-Lean-axioms counterexamples refuting the literal statements of
Theorems 3.1 and 3.3 in Section 3 of Pralhad M. Shinde, *Laplacian Spectra of Semigraphs*
(`arXiv:2307.03209`), retaining every standing hypothesis (`|V| ≥ 2`, `G.IsConnected`,
`G.edges.Nonempty`), together with non-vacuity witnesses:

- **Literal Theorem 3.1 (`main.tex:293-295`)**: refuted by `starSemigraph 5` (`S^3_{2, 5}` on
  `Fin 8`), which is connected with 6 edges, maximum degree `Δ = 9 / 2`, and largest Laplacian
  eigenvalue `λₙ = 3 + √5 < 11 / 2 = Δ + 1`.
- **Literal Theorem 3.3 (`main.tex:316, 319-322`)**: refuted by `cyclicCounterexample` on
  `Fin 20`, whose edges are the 20 triples `(i, i + 1, i + 3) mod 20` plus all remaining pairs as
  quarter edges. Every vertex has degree `37 / 4`, the alternating vector `v_k = (-1)^k` is a
  Laplacian eigenvector with eigenvalue `13 ≤ λₙ`, while pigeonhole gives at least `6` common
  quarter-edge neighbors for every pair `(i, j)`, so `d_i + d_j - C(i, j) ≤ 25 / 2 < 13 ≤ λₙ`.
-/

namespace Papers.arxiv_2307_03209

open scoped BigOperators Matrix

public section

/-! ### Formal Disproof of Literal Theorem 3.1 (`main.tex:293-295`) -/

/-- Non-vacuity witness: `starSemigraph 5` (`S^3_{2, 5}` on `Fin 8`) satisfies all standing
hypotheses (`|V| ≥ 2`, connected, and nonempty edge set). -/
theorem theorem_3_1_standing_hypotheses_nonvacuous :
    ∃ (n : ℕ) (_ : NeZero n), 2 ≤ n ∧
      ∃ (G : Semigraph (Fin n)), G.IsConnected ∧ G.edges.Nonempty :=
  ⟨8, inferInstance, by decide, starSemigraph 5, starSemigraph_isConnected 5,
    starSemigraph_edges_nonempty 5⟩

/-- Formal disproof of the overstated lower bound `λₙ ≥ Δ + 1` for general connected semigraphs
with at least one edge, witnessed by `starSemigraph 5` (`S^3_{2, 5}` on `Fin 8`, where `Δ = 9 / 2`
and `λₙ = 3 + √5 < 11 / 2`). -/
theorem not_theorem_3_1_literal :
    ¬ (∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (G : Semigraph (Fin n)),
      G.IsConnected → G.edges.Nonempty →
      G.maxDegree + 1 ≤ G.maxLaplacianEigenvalue) := by
  intro hall
  have hge := hall 8 (by decide) (starSemigraph 5)
    (starSemigraph_isConnected 5) (starSemigraph_edges_nonempty 5)
  have hlt := starSemigraph_five_maxEigenvalue_lt
  linarith

/-! ### Connected 20-Vertex Cyclic Semigraph Counterexample to Literal Theorem 3.3 -/

private def cycDiff (i j : Fin 20) : ℕ :=
  (j.1 + 20 - i.1) % 20

private lemma cycDiff_add_left (i d : Fin 20) : cycDiff i (i + d) = d.1 := by
  simp only [cycDiff, Fin.val_add]
  omega

private lemma cycDiff_symm (i j : Fin 20) : cycDiff j i = (20 - cycDiff i j) % 20 := by
  simp only [cycDiff]
  omega

private lemma cycDiff_eq_zero_iff (i j : Fin 20) : cycDiff i j = 0 ↔ i = j := by
  constructor
  · intro h
    ext
    simp only [cycDiff] at h
    omega
  · rintro rfl
    simp [cycDiff]

private lemma fin20_eq_add_of_cycDiff {i j : Fin 20} (d : Fin 20) (h : cycDiff i j = d.1) :
    j = i + d := by
  ext
  simp only [cycDiff] at h
  simp only [Fin.val_add]
  omega

private def cycIsTripleDiff (d : ℕ) : Prop :=
  d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 17 ∨ d = 18 ∨ d = 19

private instance (d : ℕ) : Decidable (cycIsTripleDiff d) :=
  inferInstanceAs (Decidable (d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 17 ∨ d = 18 ∨ d = 19))

private lemma cycTriple_ne (a : Fin 20) : a ≠ a + 1 ∧ a ≠ a + 3 ∧ a + 1 ≠ a + 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
    simp only [Fin.val_add] at hv <;> omega

private lemma cycTriple_nodup (i : Fin 20) : ([i, i + 1, i + 3] : List (Fin 20)).Nodup := by
  obtain ⟨h1, h2, h3⟩ := cycTriple_ne i
  simp [h1, h2, h3]

private def cycTriple (i : Fin 20) : SemigraphEdge (Fin 20) :=
  SemigraphEdge.mk [i, i + 1, i + 3] (by simp) (cycTriple_nodup i)

private lemma cycQuarter_nodup (p : { p : Fin 20 × Fin 20 // p.1.1 < p.2.1 }) :
    ([p.1.1, p.1.2] : List (Fin 20)).Nodup := by
  simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
    List.nodup_nil, and_true]
  intro h
  have := congrArg Fin.val h
  have := p.2
  omega

private def cycQuarter (p : { p : Fin 20 × Fin 20 // p.1.1 < p.2.1 }) : SemigraphEdge (Fin 20) :=
  SemigraphEdge.mk [p.1.1, p.1.2] (by simp) (cycQuarter_nodup p)

private def cycTripleSet : Finset (SemigraphEdge (Fin 20)) :=
  Finset.univ.image cycTriple

private def cycQuarterPairs : Finset (Fin 20 × Fin 20) :=
  Finset.univ.filter fun p : Fin 20 × Fin 20 ↦ p.1.1 < p.2.1 ∧ ¬ cycIsTripleDiff (cycDiff p.1 p.2)

private def cycQuarterSet : Finset (SemigraphEdge (Fin 20)) :=
  cycQuarterPairs.attach.image fun p ↦
    cycQuarter ⟨p.1, (Finset.mem_filter.mp p.2).2.1⟩

private lemma mem_cycTriple_iff (a v : Fin 20) :
    v ∈ cycTriple a ↔ v = a ∨ v = a + 1 ∨ v = a + 3 := by
  simp [cycTriple]

private lemma mem_cycQuarter_iff (p : { p : Fin 20 × Fin 20 // p.1.1 < p.2.1 }) (v : Fin 20) :
    v ∈ cycQuarter p ↔ v = p.1.1 ∨ v = p.1.2 := by
  simp [cycQuarter]

private lemma cycTriple_diff_of_mem {a u v : Fin 20} (hu : u ∈ cycTriple a)
    (hv : v ∈ cycTriple a) (hne : u ≠ v) : cycIsTripleDiff (cycDiff u v) := by
  rw [mem_cycTriple_iff] at hu hv
  have hne' : u.1 ≠ v.1 := fun h ↦ hne (Fin.ext h)
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    simp only [cycIsTripleDiff, cycDiff, Fin.val_add] at hne' ⊢ <;> omega

private lemma cycTriple_unique_of_two_mem {a b u v : Fin 20} (hne : u ≠ v)
    (hu1 : u ∈ cycTriple a) (hv1 : v ∈ cycTriple a)
    (hu2 : u ∈ cycTriple b) (hv2 : v ∈ cycTriple b) : a = b := by
  rw [mem_cycTriple_iff] at hu1 hv1 hu2 hv2
  have hne' : u.1 ≠ v.1 := fun h ↦ hne (Fin.ext h)
  ext
  rcases hu1 with rfl | rfl | rfl <;> rcases hv1 with rfl | rfl | rfl <;>
    rcases hu2 with h1 | h1 | h1 <;> rcases hv2 with h2 | h2 | h2
  all_goals
    try exact absurd rfl hne'
  all_goals
    have hv1' := congrArg Fin.val h1
    have hv2' := congrArg Fin.val h2
    simp only [Fin.val_add] at hv1' hv2' hne'
    omega

private lemma cycEdges_linear :
    ∀ e₁ ∈ cycTripleSet ∪ cycQuarterSet, ∀ e₂ ∈ cycTripleSet ∪ cycQuarterSet,
      e₁ ≠ e₂ → (e₁.toFinset ∩ e₂.toFinset).card ≤ 1 := by
  intro e₁ he₁ e₂ he₂ hne
  by_contra hgt
  push Not at hgt
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
  have hu1 : u ∈ e₁ := SemigraphEdge.mem_toFinset.mp (Finset.mem_inter.mp hu).1
  have hu2 : u ∈ e₂ := SemigraphEdge.mem_toFinset.mp (Finset.mem_inter.mp hu).2
  have hv1 : v ∈ e₁ := SemigraphEdge.mem_toFinset.mp (Finset.mem_inter.mp hv).1
  have hv2 : v ∈ e₂ := SemigraphEdge.mem_toFinset.mp (Finset.mem_inter.mp hv).2
  rcases Finset.mem_union.mp he₁ with ht₁ | hq₁ <;>
    rcases Finset.mem_union.mp he₂ with ht₂ | hq₂
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ht₂
    exact hne (congrArg cycTriple (cycTriple_unique_of_two_mem huv hu1 hv1 hu2 hv2))
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq₂
    have hnot : ¬ cycIsTripleDiff (cycDiff p.1.1 p.1.2) := (Finset.mem_filter.mp p.2).2.2
    rw [mem_cycQuarter_iff] at hu2 hv2
    rcases hu2 with rfl | rfl <;> rcases hv2 with rfl | rfl
    · exact absurd rfl huv
    · exact hnot (cycTriple_diff_of_mem hu1 hv1 huv)
    · exact hnot (cycTriple_diff_of_mem hv1 hu1 huv.symm)
    · exact absurd rfl huv
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq₁
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ht₂
    have hnot : ¬ cycIsTripleDiff (cycDiff p.1.1 p.1.2) := (Finset.mem_filter.mp p.2).2.2
    rw [mem_cycQuarter_iff] at hu1 hv1
    rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
    · exact absurd rfl huv
    · exact hnot (cycTriple_diff_of_mem hu2 hv2 huv)
    · exact hnot (cycTriple_diff_of_mem hv2 hu2 huv.symm)
    · exact absurd rfl huv
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq₁
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hq₂
    rw [mem_cycQuarter_iff] at hu1 hv1 hu2 hv2
    have hpeq : [p.1.1, p.1.2] = [q.1.1, q.1.2] ∨ [p.1.1, p.1.2] = [q.1.1, q.1.2].reverse := by
      rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl <;>
        rcases hu2 with h1 | h1 <;> rcases hv2 with h2 | h2
      all_goals try exact absurd rfl huv
      all_goals try exact absurd (h1.trans h2.symm) huv
      · exact Or.inl (by dsimp only at h1 h2; rw [h1, h2])
      · exact Or.inr (by dsimp only at h1 h2; rw [h1, h2]; rfl)
      · exact Or.inr (by dsimp only at h1 h2; rw [h1, h2]; rfl)
      · exact Or.inl (by dsimp only at h1 h2; rw [h1, h2])
    exact hne (SemigraphEdge.mk_eq_mk_iff.mpr hpeq)

/-- Connected 20-vertex cyclic semigraph refuting the unweighted upper bound on `λₙ`: its edges
are the 20 triples `(i, i + 1, i + 3) mod 20` together with all remaining vertex pairs as quarter
edges. -/
def cyclicCounterexample : Semigraph (Fin 20) where
  edges := cycTripleSet ∪ cycQuarterSet
  linear := cycEdges_linear

private lemma cycTriple_mem_edges (i : Fin 20) : cycTriple i ∈ cyclicCounterexample.edges :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem cycTriple (Finset.mem_univ i))

private lemma cycQuarter_mem_edges {i j : Fin 20} (hij : i.1 < j.1)
    (hnot : ¬ cycIsTripleDiff (cycDiff i j)) :
    cycQuarter ⟨(i, j), hij⟩ ∈ cyclicCounterexample.edges := by
  have hp : (i, j) ∈ cycQuarterPairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hnot⟩
  exact Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨⟨(i, j), hp⟩, Finset.mem_attach _ _, rfl⟩)

/-- Every vertex of `cyclicCounterexample` is a middle-end vertex. -/
theorem cyclicCounterexample_all_middleEnd (v : Fin 20) :
    cyclicCounterexample.IsMiddleEnd v := by
  rw [Semigraph.isMiddleEnd_iff]
  refine ⟨⟨cycTriple (v - 1), cycTriple_mem_edges (v - 1), ?_⟩,
    ⟨cycTriple v, cycTriple_mem_edges v, ?_⟩⟩
  · rw [SemigraphEdge.isMiddle_iff]
    refine ⟨?_, ?_⟩
    · rw [mem_cycTriple_iff]; right; left; exact (sub_add_cancel v 1).symm
    · simp only [cycTriple, SemigraphEdge.isEnd_mk, List.head_cons, List.getLast_cons_cons,
        List.getLast_singleton, not_or]
      constructor <;> intro h <;> have hv := congrArg Fin.val h <;>
        simp only [Fin.val_sub, Fin.val_add] at hv <;> omega
  · simp [cycTriple]

/-- `cyclicCounterexample` has nonempty edge set. -/
theorem cyclicCounterexample_edges_nonempty : cyclicCounterexample.edges.Nonempty :=
  ⟨cycTriple 0, cycTriple_mem_edges 0⟩

private lemma cyc_adjacent_of_ne {i j : Fin 20} (hne : i ≠ j) :
    cyclicCounterexample.Adjacent i j := by
  rw [Semigraph.adjacent_iff]
  refine ⟨hne, ?_⟩
  by_cases htr : cycIsTripleDiff (cycDiff i j)
  · rcases htr with h | h | h | h | h | h
    · refine ⟨cycTriple i, cycTriple_mem_edges i, ?_, ?_⟩
      · rw [mem_cycTriple_iff]; left; rfl
      · rw [mem_cycTriple_iff]; right; left; exact fin20_eq_add_of_cycDiff 1 h
    · refine ⟨cycTriple (i - 1), cycTriple_mem_edges (i - 1), ?_, ?_⟩
      · rw [mem_cycTriple_iff]; right; left; exact (sub_add_cancel i 1).symm
      · rw [mem_cycTriple_iff]; right; right
        ext; simp only [cycDiff] at h; simp only [Fin.val_add, Fin.val_sub]; omega
    · refine ⟨cycTriple i, cycTriple_mem_edges i, ?_, ?_⟩
      · rw [mem_cycTriple_iff]; left; rfl
      · rw [mem_cycTriple_iff]; right; right; exact fin20_eq_add_of_cycDiff 3 h
    · refine ⟨cycTriple j, cycTriple_mem_edges j, ?_, ?_⟩
      · rw [mem_cycTriple_iff]; right; right
        ext; simp only [cycDiff] at h; simp only [Fin.val_add]; omega
      · rw [mem_cycTriple_iff]; left; rfl
    · refine ⟨cycTriple (j - 1), cycTriple_mem_edges (j - 1), ?_, ?_⟩
      · rw [mem_cycTriple_iff]; right; right
        ext; simp only [cycDiff] at h; simp only [Fin.val_add, Fin.val_sub]; omega
      · rw [mem_cycTriple_iff]; right; left; exact (sub_add_cancel j 1).symm
    · refine ⟨cycTriple j, cycTriple_mem_edges j, ?_, ?_⟩
      · rw [mem_cycTriple_iff]; right; left
        ext; simp only [cycDiff] at h; simp only [Fin.val_add]; omega
      · rw [mem_cycTriple_iff]; left; rfl
  · by_cases hlt : i.1 < j.1
    · exact ⟨cycQuarter ⟨(i, j), hlt⟩, cycQuarter_mem_edges hlt htr,
        (mem_cycQuarter_iff _ _).mpr (Or.inl rfl), (mem_cycQuarter_iff _ _).mpr (Or.inr rfl)⟩
    · have hgt : j.1 < i.1 := by have : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h); omega
      have htr' : ¬ cycIsTripleDiff (cycDiff j i) := by
        intro h'; apply htr
        rw [cycDiff_symm] at h'
        simp only [cycIsTripleDiff] at h' ⊢; omega
      exact ⟨cycQuarter ⟨(j, i), hgt⟩, cycQuarter_mem_edges hgt htr',
        (mem_cycQuarter_iff _ _).mpr (Or.inr rfl), (mem_cycQuarter_iff _ _).mpr (Or.inl rfl)⟩

/-- `cyclicCounterexample` is connected. -/
theorem cyclicCounterexample_isConnected : cyclicCounterexample.IsConnected := by
  rw [cyclicCounterexample.isConnected_iff_adjGraph_connected]
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ((cyclicCounterexample.adjGraph_adj u v).mpr
      (cyc_adjacent_of_ne huv))

private lemma cycTriple_dist_0_1 (a : Fin 20) :
    (cycTriple a).edgeDist a (a + 1) = 1 := by
  obtain ⟨h1, _, _⟩ := cycTriple_ne a
  simp [cycTriple, h1, h1.symm]

private lemma cycTriple_dist_1_2 (a : Fin 20) :
    (cycTriple a).edgeDist (a + 1) (a + 3) = 1 := by
  obtain ⟨h1, h2, h3⟩ := cycTriple_ne a
  simp [cycTriple, h1, h2, h3, h1.symm, h2.symm, h3.symm]

private lemma cycTriple_dist_0_2 (a : Fin 20) :
    (cycTriple a).edgeDist a (a + 3) = 2 := by
  obtain ⟨h1, h2, h3⟩ := cycTriple_ne a
  simp [cycTriple, h1, h2, h3, h2.symm, h3.symm]

private lemma cyc_isQuarterPair_iff (i j : Fin 20) :
    cyclicCounterexample.IsQuarterPair i j ↔ i ≠ j ∧ ¬ cycIsTripleDiff (cycDiff i j) := by
  rw [Semigraph.isQuarterPair_iff]
  constructor
  · rintro ⟨hne, e, he, hi, hj, hlen, _, _⟩
    refine ⟨hne, fun htr ↦ ?_⟩
    rcases Finset.mem_union.mp he with ht | hq
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht
      simp [cycTriple] at hlen
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
      have hnot : ¬ cycIsTripleDiff (cycDiff p.1.1 p.1.2) := (Finset.mem_filter.mp p.2).2.2
      rw [mem_cycQuarter_iff] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hne
      · exact hnot htr
      · rw [cycDiff_symm] at htr
        simp only [cycIsTripleDiff] at htr hnot
        exact hnot (by omega)
      · exact absurd rfl hne
  · rintro ⟨hne, hnot⟩
    refine ⟨hne, ?_⟩
    by_cases hlt : i.1 < j.1
    · refine ⟨cycQuarter ⟨(i, j), hlt⟩, cycQuarter_mem_edges hlt hnot,
        (mem_cycQuarter_iff _ _).mpr (Or.inl rfl), (mem_cycQuarter_iff _ _).mpr (Or.inr rfl),
        by simp [cycQuarter], cyclicCounterexample_all_middleEnd i,
        cyclicCounterexample_all_middleEnd j⟩
    · have hgt : j.1 < i.1 := by have : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h); omega
      have hnot' : ¬ cycIsTripleDiff (cycDiff j i) := by
        intro h'; apply hnot
        rw [cycDiff_symm] at h'
        simp only [cycIsTripleDiff] at h' ⊢; omega
      refine ⟨cycQuarter ⟨(j, i), hgt⟩, cycQuarter_mem_edges hgt hnot',
        (mem_cycQuarter_iff _ _).mpr (Or.inr rfl), (mem_cycQuarter_iff _ _).mpr (Or.inl rfl),
        by simp [cycQuarter], cyclicCounterexample_all_middleEnd i,
        cyclicCounterexample_all_middleEnd j⟩

private lemma cyc_weight_val (i j : Fin 20) :
    cyclicCounterexample.adjMatrix i j =
      if cycDiff i j = 0 then 0
      else if cycDiff i j = 1 ∨ cycDiff i j = 2 ∨ cycDiff i j = 18 ∨ cycDiff i j = 19 then
        (1 / 2 : ℝ)
      else if cycDiff i j = 3 ∨ cycDiff i j = 17 then (2 : ℝ)
      else (1 / 4 : ℝ) := by
  by_cases h0 : cycDiff i j = 0
  · have hij : i = j := (cycDiff_eq_zero_iff i j).mp h0
    subst hij; simp [h0]
  · have hne : i ≠ j := fun h ↦ h0 ((cycDiff_eq_zero_iff i j).mpr h)
    simp only [h0, ↓reduceIte]
    by_cases hhalf : cycDiff i j = 1 ∨ cycDiff i j = 2 ∨ cycDiff i j = 18 ∨ cycDiff i j = 19
    · simp only [hhalf, ↓reduceIte]
      have hnq : ¬ cyclicCounterexample.IsQuarterPair i j := by
        rw [cyc_isQuarterPair_iff]; rintro ⟨_, hn⟩
        apply hn; simp only [cycIsTripleDiff]; omega
      apply cyclicCounterexample.adjMatrix_eq_half
      rw [Semigraph.isPartialHalfPair_iff]
      refine ⟨hnq, ?_⟩
      rcases hhalf with h | h | h | h
      · have hj : j = i + 1 := fin20_eq_add_of_cycDiff 1 h
        subst hj
        exact ⟨cycTriple i, cycTriple_mem_edges i,
          (SemigraphEdge.consecAdj_iff _ _ _).mpr (cycTriple_dist_0_1 i),
          Or.inl ⟨by simp [cycTriple], cyclicCounterexample_all_middleEnd i⟩⟩
      · have hj : j = (i - 1) + 3 := by
          ext; simp only [cycDiff] at h; simp only [Fin.val_add, Fin.val_sub]; omega
        have hi : i = (i - 1) + 1 := (sub_add_cancel i 1).symm
        refine ⟨cycTriple (i - 1), cycTriple_mem_edges (i - 1), ?_, Or.inr ⟨?_,
          cyclicCounterexample_all_middleEnd j⟩⟩
        · rw [SemigraphEdge.consecAdj_iff]
          exact (congrArg₂ (cycTriple (i - 1)).edgeDist hi hj).trans (cycTriple_dist_1_2 (i - 1))
        · rw [hj]; simp [cycTriple]
      · have hi : i = (j - 1) + 3 := by
          ext; simp only [cycDiff] at h; simp only [Fin.val_add, Fin.val_sub]; omega
        have hj : j = (j - 1) + 1 := (sub_add_cancel j 1).symm
        refine ⟨cycTriple (j - 1), cycTriple_mem_edges (j - 1), ?_, Or.inl ⟨?_,
          cyclicCounterexample_all_middleEnd i⟩⟩
        · rw [SemigraphEdge.consecAdj_iff, SemigraphEdge.edgeDist_symm]
          exact (congrArg₂ (cycTriple (j - 1)).edgeDist hj hi).trans (cycTriple_dist_1_2 (j - 1))
        · rw [hi]; simp [cycTriple]
      · have hi : i = j + 1 := by
          ext; simp only [cycDiff] at h; simp only [Fin.val_add]; omega
        subst hi
        exact ⟨cycTriple j, cycTriple_mem_edges j,
          ((SemigraphEdge.consecAdj_iff _ _ _).mpr (cycTriple_dist_0_1 j)).symm,
          Or.inr ⟨by simp [cycTriple], cyclicCounterexample_all_middleEnd j⟩⟩
    · simp only [hhalf, ↓reduceIte]
      by_cases hd2 : cycDiff i j = 3 ∨ cycDiff i j = 17
      · simp only [hd2, ↓reduceIte]
        have hdp : cyclicCounterexample.IsDistPair 2 i j := by
          rw [Semigraph.isDistPair_iff]
          refine ⟨le_rfl, ?_⟩
          rcases hd2 with h | h
          · have hj : j = i + 3 := fin20_eq_add_of_cycDiff 3 h
            subst hj
            exact ⟨cycTriple i, cycTriple_mem_edges i, cycTriple_dist_0_2 i⟩
          · have hi : i = j + 3 := by
              ext; simp only [cycDiff] at h; simp only [Fin.val_add]; omega
            subst hi
            refine ⟨cycTriple j, cycTriple_mem_edges j, ?_⟩
            rw [SemigraphEdge.edgeDist_symm]; exact cycTriple_dist_0_2 j
        simpa using cyclicCounterexample.adjMatrix_eq_dist hdp
      · simp only [hd2, ↓reduceIte]
        have hq : cyclicCounterexample.IsQuarterPair i j := by
          rw [cyc_isQuarterPair_iff]
          refine ⟨hne, fun htr ↦ ?_⟩
          simp only [cycIsTripleDiff] at htr
          tauto
        exact cyclicCounterexample.adjMatrix_eq_quarter hq

/-- Every vertex of `cyclicCounterexample` has degree `37 / 4`. -/
theorem cyclicCounterexample_degree (i : Fin 20) :
    cyclicCounterexample.degree i = 37 / 4 := by
  rw [Semigraph.degree_def]
  rw [← Equiv.sum_comp (Equiv.addLeft i)]
  simp only [Equiv.coe_addLeft, cyc_weight_val, cycDiff_add_left]
  norm_num [Fin.sum_univ_succ]

/-- Alternating vector `v_k = (-1)^k` on `Fin 20`. -/
def cycAltVec (k : Fin 20) : ℝ :=
  if k.1 % 2 = 0 then 1 else -1

/-- The alternating vector `v_k = (-1)^k` is an eigenvector of `L(cyclicCounterexample)` with
eigenvalue `13`. -/
theorem cyclicCounterexample_alt_eigenvector :
    cyclicCounterexample.laplacianMatrix *ᵥ cycAltVec = (13 : ℝ) • cycAltVec := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Semigraph.laplacianMatrix_apply,
    cyclicCounterexample_degree, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
  rw [← Equiv.sum_comp (Equiv.addLeft i)]
  simp only [Equiv.coe_addLeft, cyc_weight_val, cycDiff_add_left]
  have hpar : ∀ d : Fin 20, cycAltVec (i + d) = cycAltVec i * cycAltVec d := fun d ↦ by
    simp only [cycAltVec, Fin.val_add]
    have hmod : (i.1 + d.1) % 20 % 2 = (i.1 + d.1) % 2 := by omega
    simp only [hmod]
    by_cases hi : i.1 % 2 = 0 <;> by_cases hd : d.1 % 2 = 0 <;> simp [hi, hd] <;> omega
  simp_rw [hpar]
  have hsum :
      (∑ d : Fin 20,
        (if d.1 = 0 then (0 : ℝ)
         else if d.1 = 1 ∨ d.1 = 2 ∨ d.1 = 18 ∨ d.1 = 19 then 1 / 2
         else if d.1 = 3 ∨ d.1 = 17 then 2
         else 1 / 4) * cycAltVec d) = -15 / 4 := by
    norm_num [Fin.sum_univ_succ, cycAltVec]
  have hmul :
      (∑ d : Fin 20,
        (if d.1 = 0 then (0 : ℝ)
         else if d.1 = 1 ∨ d.1 = 2 ∨ d.1 = 18 ∨ d.1 = 19 then 1 / 2
         else if d.1 = 3 ∨ d.1 = 17 then 2
         else 1 / 4) * (cycAltVec i * cycAltVec d)) =
      (-15 / 4 : ℝ) * cycAltVec i := by
    have hcomm :
        (∑ d : Fin 20,
          (if d.1 = 0 then (0 : ℝ)
           else if d.1 = 1 ∨ d.1 = 2 ∨ d.1 = 18 ∨ d.1 = 19 then 1 / 2
           else if d.1 = 3 ∨ d.1 = 17 then 2
           else 1 / 4) * (cycAltVec i * cycAltVec d)) =
        (∑ d : Fin 20,
          (if d.1 = 0 then (0 : ℝ)
           else if d.1 = 1 ∨ d.1 = 2 ∨ d.1 = 18 ∨ d.1 = 19 then 1 / 2
           else if d.1 = 3 ∨ d.1 = 17 then 2
           else 1 / 4) * cycAltVec d) * cycAltVec i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hcomm, hsum]
  rw [hmul]; ring

/-- The largest Laplacian eigenvalue of `cyclicCounterexample` is at least `13`. -/
theorem thirteen_le_cyclicCounterexample_maxLaplacianEigenvalue :
    (13 : ℝ) ≤ cyclicCounterexample.maxLaplacianEigenvalue := by
  have hne : cycAltVec ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    norm_num [cycAltVec] at h
  exact cyclicCounterexample.le_maxLaplacianEigenvalue_of_eigenvector hne
    cyclicCounterexample_alt_eigenvector

private lemma cyc_quarter_nbrs_card (i : Fin 20) :
    (Finset.univ.filter fun k : Fin 20 ↦ cyclicCounterexample.IsQuarterPair k i).card = 13 := by
  have hpred : ∀ k : Fin 20,
      cyclicCounterexample.IsQuarterPair k i ↔
        cycDiff i k ≠ 0 ∧ ¬ cycIsTripleDiff (cycDiff i k) := fun k ↦ by
    rw [cyc_isQuarterPair_iff]
    constructor
    · rintro ⟨hne, hnot⟩
      refine ⟨fun h0 ↦ hne ((cycDiff_eq_zero_iff i k).mp h0).symm, fun htr ↦ hnot ?_⟩
      rw [cycDiff_symm]
      simp only [cycIsTripleDiff] at htr ⊢; omega
    · rintro ⟨h0, hnot⟩
      refine ⟨fun h ↦ h0 ((cycDiff_eq_zero_iff i k).mpr h.symm), fun htr ↦ hnot ?_⟩
      rw [cycDiff_symm] at htr
      simp only [cycIsTripleDiff] at htr ⊢; omega
  have hbij :
      (Finset.univ.filter fun k : Fin 20 ↦ cyclicCounterexample.IsQuarterPair k i).card =
      (Finset.univ.filter fun d : Fin 20 ↦ d.1 ≠ 0 ∧ ¬ cycIsTripleDiff d.1).card := by
    refine Finset.card_nbij (fun k ↦ k - i) ?_ ?_ ?_
    · intro k hk
      have h := (hpred k).mp (Finset.mem_filter.mp hk).2
      have hsub : (k - i).1 = cycDiff i k := by
        simp only [cycDiff, Fin.val_sub]; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub ▸ h⟩
    · intro a _ b _ hab
      have := congrArg (· + i) hab
      simpa using this
    · intro d hd
      have h := (Finset.mem_filter.mp hd).2
      refine ⟨i + d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_left i d⟩
      rw [hpred, cycDiff_add_left]; exact h
  rw [hbij]
  decide

/-- For every pair of vertices `i, j` in `cyclicCounterexample`, `d_i + d_j - C(i, j) ≤ 25 / 2`,
where `C(i, j)` is the unweighted literal quantity from `main.tex:316`. -/
theorem cyclicCounterexample_literal_bound_le (i j : Fin 20) :
    cyclicCounterexample.degree i + cyclicCounterexample.degree j -
        cyclicCounterexample.commonLiteral i j ≤ 25 / 2 := by
  set Qi := Finset.univ.filter fun k : Fin 20 ↦ cyclicCounterexample.IsQuarterPair k i
  set Qj := Finset.univ.filter fun k : Fin 20 ↦ cyclicCounterexample.IsQuarterPair k j
  have hcap : Qi ∩ Qj = Finset.univ.filter fun k : Fin 20 ↦
      cyclicCounterexample.IsQuarterPair k i ∧ cyclicCounterexample.IsQuarterPair k j := by
    ext k; simp [Qi, Qj]
  have hcard_inter : cyclicCounterexample.commonQuarter i j = (Qi ∩ Qj).card := by
    rw [Semigraph.commonQuarter_def, hcap]
  have hunion : (Qi ∪ Qj).card ≤ 20 := by
    calc (Qi ∪ Qj).card ≤ (Finset.univ : Finset (Fin 20)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 20 := by simp
  have hinc := Finset.card_union_add_card_inter Qi Qj
  have hi13 : Qi.card = 13 := cyc_quarter_nbrs_card i
  have hj13 : Qj.card = 13 := cyc_quarter_nbrs_card j
  have hq : 6 ≤ cyclicCounterexample.commonQuarter i j := by omega
  have hq_real : (6 : ℝ) ≤ (cyclicCounterexample.commonQuarter i j : ℝ) := by exact_mod_cast hq
  have hlit : (6 : ℝ) ≤ cyclicCounterexample.commonLiteral i j := by
    rw [Semigraph.commonLiteral_def]
    have h1 : (0 : ℝ) ≤ (cyclicCounterexample.commonPartial i j : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (cyclicCounterexample.commonPartialHalf i j : ℝ) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ ∑ l ∈ Finset.Icc 2 (Fintype.card (Fin 20) - 1),
        (l : ℝ) * (cyclicCounterexample.commonDist l i j : ℝ) :=
      Finset.sum_nonneg fun l _ ↦ by positivity
    linarith
  rw [cyclicCounterexample_degree i, cyclicCounterexample_degree j]
  linarith

/-- Non-vacuity witness: `cyclicCounterexample` satisfies all standing hypotheses (`|V| ≥ 2`,
connected, and nonempty edge set). -/
theorem theorem_3_3_standing_hypotheses_nonvacuous :
    ∃ (n : ℕ) (_ : NeZero n), 2 ≤ n ∧
      ∃ (G : Semigraph (Fin n)), G.IsConnected ∧ G.edges.Nonempty :=
  ⟨20, inferInstance, by decide, cyclicCounterexample, cyclicCounterexample_isConnected,
    cyclicCounterexample_edges_nonempty⟩

/-- Formal disproof of the unweighted upper bound `λₙ ≤ max_{i, j} (d_i + d_j - C(i, j))` with
`C(i, j) = C_S + C_{1/2} + C_{1/4} + ∑ l C_l`, witnessed by the connected 20-vertex semigraph
`cyclicCounterexample` (where `λₙ ≥ 13 > 25 / 2 ≥ d_i + d_j - C(i, j)` for every pair `(i, j)`). -/
theorem not_theorem_3_3_literal :
    ¬ (∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (G : Semigraph (Fin n)),
      G.IsConnected → G.edges.Nonempty →
      ∃ i j : Fin n,
        G.maxLaplacianEigenvalue ≤ G.degree i + G.degree j - G.commonLiteral i j) := by
  intro hall
  obtain ⟨i, j, hle⟩ := hall 20 (by decide) cyclicCounterexample
    cyclicCounterexample_isConnected cyclicCounterexample_edges_nonempty
  have h13 := thirteen_le_cyclicCounterexample_maxLaplacianEigenvalue
  have h25 := cyclicCounterexample_literal_bound_le i j
  linarith

end

end Papers.arxiv_2307_03209
