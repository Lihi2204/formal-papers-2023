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

public import Papers.arxiv_2301_09979.QuadraticBounds

/-!
# Minimum- and Maximum-Degree Upper Bounds on the Total Coalition Number

Formalizes the improved matching bound $\nu(TCG(G, \Psi)) \le \delta(G)$, the sharp upper bound
$TC(G) \le \delta(G)(\Delta(G) - \delta(G) + 2)$ when $\delta(G) < \lfloor(\Delta(G) + 2)/2\rfloor$,
and the $\delta(G) = 1, 2$ bounds as corollaries under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_09979.totalCoalitionGraph_maxMatchingSize_le_minDegree`:
  $\nu(TCG(G, \Psi)) \le \delta(G)$.
- `Papers.arxiv_2301_09979.totalCoalitionNumber_le_minMax`:
  $TC(G) \le \delta(G)(\Delta(G) - \delta(G) + 2)$ when
  $\delta(G) < \lfloor(\Delta(G) + 2)/2\rfloor$.
- `Papers.arxiv_2301_09979.not_minDegree_lt_of_maxDegree_eq_one`: impossibility of
  $\delta(G) < \lfloor(\Delta(G) + 2)/2\rfloor$ for nonempty isolate-free graphs with
  $\Delta(G) = 1$.
- `Papers.arxiv_2301_09979.totalCoalitionNumber_le_add_one_of_minDegree_eq_one`:
  $TC(G) \le \Delta(G) + 1$ when $\delta(G) = 1$.
- `Papers.arxiv_2301_09979.totalCoalitionNumber_le_two_mul_of_minDegree_eq_two`:
  $TC(G) \le 2\Delta(G)$ when $\delta(G) = 2$.

## Source correspondence

Corresponds to Section 3 and Section 4 (,
, and the remark at lines 290–292) of `arXiv:2301.09979`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_09979

open SimpleGraph PaperLib.SimpleGraph

section MinMaxBounds

variable {V : Type*}

/-- The maximum matching size of $TCG(G, \Psi)$ is at most the minimum degree of `G`:
$\nu(TCG(G, \Psi)) \le \delta(G)$. -/
theorem totalCoalitionGraph_maxMatchingSize_le_minDegree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (P : Finpartition (Finset.univ : Finset V)) :
    (totalCoalitionGraph G P).maxMatchingSize ≤ G.minDegree := by
  classical
  cases isEmpty_or_nonempty V
  · rw [maxMatchingSize_le_iff]
    intro M hM
    suffices hM0 : M = ∅ by simp [hM0]
    ext e
    simp only [Finset.notMem_empty, iff_false]
    intro he
    induction e using Sym2.ind with | _ A B =>
    obtain ⟨v, _⟩ := P.nonempty_of_mem_parts A.2
    exact isEmptyElim v
  rw [maxMatchingSize_le_iff]
  intro M hM
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  have hM_wit : ∀ e ∈ M, ∃ C ∈ e, ∃ w ∈ G.neighborFinset v, w ∈ C.1 := by
    intro e he
    have he_edge : e ∈ (totalCoalitionGraph G P).edgeSet := hM.1 he
    induction e using Sym2.ind with | _ A B =>
    obtain ⟨w, hwAB, hvw⟩ := he_edge.2.2.2 v
    rcases hwAB with hwA | hwB
    · exact ⟨A, Sym2.mem_mk_left A B, w, (mem_neighborFinset G v w).mpr hvw,
        Finset.mem_coe.mp hwA⟩
    · exact ⟨B, Sym2.mem_mk_right A B, w, (mem_neighborFinset G v w).mpr hvw,
        Finset.mem_coe.mp hwB⟩
  let cls : M → P.parts := fun e ↦ (hM_wit e.1 e.2).choose
  let wit : M → G.neighborFinset v := fun e ↦
    let h := (hM_wit e.1 e.2).choose_spec.2
    ⟨h.choose, h.choose_spec.1⟩
  have hcls_inj : Function.Injective cls := by
    intro e₁ e₂ hxy
    apply Subtype.ext
    by_contra hne
    have hdisj := hM.2 e₁.2 e₂.2 hne
    have hC₁ : (hM_wit e₁.1 e₁.2).choose ∈ e₁.1 := (hM_wit e₁.1 e₁.2).choose_spec.1
    have hC₂ : (hM_wit e₂.1 e₂.2).choose ∈ e₂.1 := (hM_wit e₂.1 e₂.2).choose_spec.1
    dsimp only [cls] at hxy
    exact Set.disjoint_left.mp hdisj hC₁ (hxy ▸ hC₂)
  have hwit_inj : Function.Injective wit := by
    intro e₁ e₂ hxy
    apply hcls_inj
    apply Subtype.ext
    by_contra hne
    have hdisj := P.disjoint (cls e₁).2 (cls e₂).2 hne
    have hw₁ : (wit e₁).1 ∈ (cls e₁).1 :=
      (hM_wit e₁.1 e₁.2).choose_spec.2.choose_spec.2
    have hw₂ : (wit e₂).1 ∈ (cls e₂).1 :=
      (hM_wit e₂.1 e₂.2).choose_spec.2.choose_spec.2
    exact Finset.disjoint_left.mp hdisj hw₁ (congrArg Subtype.val hxy ▸ hw₂)
  have hle := Fintype.card_le_of_injective wit hwit_inj
  have hcard_lhs : Fintype.card M = M.card := Fintype.card_coe M
  have hcard_rhs : Fintype.card (G.neighborFinset v) = G.minDegree := by
    rw [Fintype.card_coe, card_neighborFinset_eq_degree, ← hv]
  exact hcard_lhs ▸ hcard_rhs ▸ hle

private lemma product_le_minMax {m δ Δ : ℕ} (hm : m ≤ δ) (hlt : δ < (Δ + 2) / 2) :
    m * (Δ - m + 2) ≤ δ * (Δ - δ + 2) := by
  have h2δ : 2 * δ ≤ Δ := by omega
  let a := δ - m
  let b := Δ - δ
  have hδ : δ = m + a := by omega
  have hΔ : Δ = m + a + b := by omega
  have hmb : m ≤ b := by omega
  have h1 : Δ - m + 2 = a + b + 2 := by omega
  have h2 : Δ - δ + 2 = b + 2 := by omega
  rw [h1, h2, hδ]
  have hma : m * a ≤ b * a := Nat.mul_le_mul_right a hmb
  nlinarith

/-- For any finite simple isolate-free graph `G` with
$\delta(G) < \lfloor (\Delta(G) + 2)/2 \rfloor$,
$TC(G) \le \delta(G)(\Delta(G) - \delta(G) + 2)$. -/
theorem totalCoalitionNumber_le_minMax [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices)
    (hlt : G.minDegree < (G.maxDegree + 2) / 2) :
    totalCoalitionNumber G ≤ G.minDegree * (G.maxDegree - G.minDegree + 2) := by
  refine totalCoalitionNumber_le_of_forall_isTotalCoalitionPartition fun P hP ↦ ?_
  exact (card_parts_le_maxMatchingSize_mul hG hP).trans
    (product_le_minMax (totalCoalitionGraph_maxMatchingSize_le_minDegree (G := G) P) hlt)

/-- A nonempty isolate-free graph with $\Delta(G) = 1$ cannot satisfy
$\delta(G) < \lfloor (\Delta(G) + 2)/2 \rfloor$. -/
theorem not_minDegree_lt_of_maxDegree_eq_one [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices) (hΔ : G.maxDegree = 1) :
    ¬ (G.minDegree < (G.maxDegree + 2) / 2) := by
  have h1 : 1 ≤ G.minDegree := (hasNoIsolatedVertices_iff_one_le_minDegree G).mp hG
  rw [hΔ]
  omega

private lemma nonempty_of_zero_lt_minDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hpos : 0 < G.minDegree) : Nonempty V := by
  by_contra h
  rw [not_nonempty_iff] at h
  simp at hpos

/-- If $\delta(G) = 1$, then $TC(G) \le \Delta(G) + 1$. -/
theorem totalCoalitionNumber_le_add_one_of_minDegree_eq_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : G.minDegree = 1) :
    totalCoalitionNumber G ≤ G.maxDegree + 1 := by
  have hne : Nonempty V := nonempty_of_zero_lt_minDegree (hmin ▸ Nat.zero_lt_one)
  have hG : G.HasNoIsolatedVertices :=
    (hasNoIsolatedVertices_iff_one_le_minDegree G).mpr (hmin ▸ le_rfl)
  have h1 : 1 ≤ G.maxDegree := hmin ▸ G.minDegree_le_maxDegree
  rcases eq_or_lt_of_le h1 with hΔ1 | hΔ2
  · have hq := totalCoalitionNumber_le_div_four hG
    rw [← hΔ1] at hq ⊢
    omega
  · have hlt : G.minDegree < (G.maxDegree + 2) / 2 := by omega
    have hm := totalCoalitionNumber_le_minMax hG hlt
    rw [hmin] at hm
    omega

/-- If $\delta(G) = 2$, then $TC(G) \le 2\Delta(G)$. -/
theorem totalCoalitionNumber_le_two_mul_of_minDegree_eq_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : G.minDegree = 2) :
    totalCoalitionNumber G ≤ 2 * G.maxDegree := by
  have hne : Nonempty V := nonempty_of_zero_lt_minDegree (hmin ▸ Nat.zero_lt_two)
  have hG : G.HasNoIsolatedVertices :=
    (hasNoIsolatedVertices_iff_one_le_minDegree G).mpr (hmin ▸ by decide)
  have h2 : 2 ≤ G.maxDegree := hmin ▸ G.minDegree_le_maxDegree
  rcases eq_or_lt_of_le h2 with hΔ2 | hΔ3
  · have hq := totalCoalitionNumber_le_div_four hG
    rw [← hΔ2] at hq ⊢
    omega
  · by_cases h3 : G.maxDegree = 3
    · have hodd : Odd G.maxDegree := h3 ▸ ⟨1, rfl⟩
      have hq := totalCoalitionNumber_le_of_odd_maxDegree hG hodd
      rw [h3] at hq ⊢
      omega
    · have hlt : G.minDegree < (G.maxDegree + 2) / 2 := by omega
      have hm := totalCoalitionNumber_le_minMax hG hlt
      rw [hmin] at hm
      omega

end MinMaxBounds

end Papers.arxiv_2301_09979
