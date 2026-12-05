module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzad Maghsoudi, Babak Miraftab, Sho Suda,
   "On Matrix Product Factorization of graphs", arXiv:2312.08615,
   https://arxiv.org/abs/2312.08615, DOI: https://doi.org/10.1007/s10801-024-01377-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Papers.arxiv_2312_08615.Preliminaries

/-!
# Matrix Product Factorization of Complete Bipartite and Multipartite Graphs

This module formalizes the complete bipartite classification and complete multipartite results on
matrix product factorizable (MPF) graphs from Farzad Maghsoudi, Babak Miraftab, and Sho Suda,
*On Matrix Product Factorization of Graphs*, Journal of Algebraic Combinatorics (2024),
`arXiv:2312.08615`.

All declarations live in `Papers.arxiv_2312_08615` and are proved unconditionally under standard
Lean axioms on Mathlib's canonical `SimpleGraph.completeBipartiteGraph`,
`SimpleGraph.completeMultipartiteGraph`, and `SimpleGraph.completeEquipartiteGraph` carriers
together with `SimpleGraph.completeMultipartiteGraphFin`:

1. **Complete bipartite odd obstruction and boundary sharpness**:
   `not_isMPF_completeBipartiteGraph_of_odd` shows that $K_{m,n}$ is not MPF whenever
   $m, n \ge 1$ and at least one of $m$ or $n$ is odd, while
   `isMPF_completeBipartiteGraph_zero_left`, `isMPF_completeBipartiteGraph_zero_right`, and
   `isMPF_completeBipartiteGraph_zero_one` witness sharpness of the positivity hypotheses when one
   part is empty.
2. **Complete bipartite even construction and exact classification**:
   `isMPF_completeBipartiteGraph_two_mul` constructs an explicit MPF factorization of
   $K_{2n, 2m}$ via a disjoint-pair matching, yielding the complete characterization
   `isMPF_completeBipartiteGraph_iff` on `Fin m ⊕ Fin n` ($m, n \ge 1$) and its polymorphic
   finite-type counterpart `isMPF_completeBipartiteGraph_fintype_iff`.
3. **Complete multipartite odd-parts parity obstruction and sharpness**:
   `not_isMPF_completeMultipartiteGraph_of_odd_parts_mod_four` and
   `not_isMPF_completeMultipartiteGraphFin_of_odd_parts_mod_four` prove that any complete
   multipartite graph whose number $\ell$ of odd-sized parts satisfies $\ell \equiv 2 \pmod 4$ or
   $\ell \equiv 3 \pmod 4$ has an odd number of edges and is therefore not MPF, while
   `isMPF_completeMultipartiteGraphFin_five_ones` ($\ell = 5 \equiv 1$) and
   `isMPF_completeMultipartiteGraphFin_two_twos` ($\ell = 0 \equiv 0$) show that the remaining
   residue classes modulo $4$ admit MPF graphs.
4. **Complete equipartite graphs with even part sizes**:
   `isMPF_completeEquipartiteGraph_two_mul` and `isMPF_completeMultipartiteGraphFin_const_two_mul`
   construct an explicit MPF factorization of the complete $m$-partite equipartite graph
   $K_{2n, 2n, \ldots, 2n}$ for all $m, n \in \mathbb{N}$.

## Main declarations

- `not_isMPF_completeBipartiteGraph_of_odd`
- `isMPF_completeBipartiteGraph_zero_left`, `isMPF_completeBipartiteGraph_zero_right`,
  `isMPF_completeBipartiteGraph_zero_one`
- `isMPF_completeBipartiteGraph_two_mul`
- `isMPF_completeBipartiteGraph_iff`, `isMPF_completeBipartiteGraph_fintype_iff`
- `not_isMPF_completeMultipartiteGraph_of_odd_parts_mod_four`,
  `not_isMPF_completeMultipartiteGraphFin_of_odd_parts_mod_four`
- `isMPF_completeMultipartiteGraphFin_five_ones`, `isMPF_completeMultipartiteGraphFin_two_twos`
- `isMPF_completeEquipartiteGraph_two_mul`, `isMPF_completeMultipartiteGraphFin_const_two_mul`

## Source correspondence

- `Matrix_multiplication.tex`:
  - Section 1, restatable classification of $K_{m,n}$ (`\label{thm:completebipartitegraphs}`,
    lines 182–185 & 1106–1110): `isMPF_completeBipartiteGraph_iff`,
    `isMPF_completeBipartiteGraph_fintype_iff`.
  - Subsection 3.2, odd-part non-MPF proposition for $K_{m,n}$ (`\label{K_mn-odd}`,
    lines 925–1077): `not_isMPF_completeBipartiteGraph_of_odd`,
    `isMPF_completeBipartiteGraph_zero_one`.
  - Subsection 3.2, even-part MPF construction for $K_{2n, 2m}$ (`\label{K_mn-even}`,
    lines 1079–1104): `isMPF_completeBipartiteGraph_two_mul`.
  - Subsection 3.2, unlabelled odd-parts modulo-$4$ lemma (lines 1112–1124):
    `not_isMPF_completeMultipartiteGraph_of_odd_parts_mod_four`,
    `not_isMPF_completeMultipartiteGraphFin_of_odd_parts_mod_four`,
    `isMPF_completeMultipartiteGraphFin_five_ones`,
    `isMPF_completeMultipartiteGraphFin_two_twos`.
  - Subsection 3.2, unlabelled even-part equipartite construction for $K_{2n, \ldots, 2n}$
    (lines 1126–1179): `isMPF_completeEquipartiteGraph_two_mul`,
    `isMPF_completeMultipartiteGraphFin_const_two_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_08615

open Finset Function SimpleGraph
open scoped Matrix

/-! ### 1. Complete Bipartite Odd Obstruction and Boundary Sharpness -/

section CompleteBipartiteOdd

/-- Swapping the two vertex parts gives a canonical graph isomorphism
`completeBipartiteGraph V₁ V₂ ≃g completeBipartiteGraph V₂ V₁`. -/
private def completeBipartiteGraphComm (V₁ V₂ : Type*) :
    completeBipartiteGraph V₁ V₂ ≃g completeBipartiteGraph V₂ V₁ where
  toEquiv := Equiv.sumComm V₁ V₂
  map_rel_iff' := fun {u v} ↦ by cases u <;> cases v <;> simp

/-- Every left vertex `Sum.inl i` in `completeBipartiteGraph (Fin m) (Fin n)` has degree `n`. -/
private lemma degree_completeBipartiteGraph_inl {m n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] (i : Fin m) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (Sum.inl i) = n := by
  rw [← card_neighborFinset_eq_degree]
  have hfin : (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (Sum.inl i) =
      (Finset.univ : Finset (Fin n)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext w
    cases w <;> simp
  rw [hfin, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Lemma (A): if `(A * B)` equals the adjacency matrix of `completeBipartiteGraph (Fin m) (Fin n)`
and `x₀ = Sum.inl i₀` has an `A`-neighbor in `Fin m`, then `x₀` has no `B`-neighbor in `Fin m`. -/
private lemma not_adj_inl_of_adj_inl {m n : ℕ}
    {A B : SimpleGraph (Fin m ⊕ Fin n)}
    (hAB : matrixProductAdj A (Equiv.refl _) B (Equiv.refl _) =
      classicalAdjMatrix ℕ (completeBipartiteGraph (Fin m) (Fin n)))
    {i₀ i₁ : Fin m} (hA : A.Adj (Sum.inl i₀) (Sum.inl i₁)) (i : Fin m) :
    ¬ B.Adj (Sum.inl i₀) (Sum.inl i) := by
  intro hB
  have hpos :
      0 < matrixProductAdj A (Equiv.refl _) B (Equiv.refl _) (Sum.inl i₁) (Sum.inl i) := by
    rw [← matrixProductDigraph_adj, matrixProductDigraph_adj_iff_exists]
    exact ⟨Sum.inl i₀, by simpa using hA.symm, by simpa using hB⟩
  have hzero :
      matrixProductAdj A (Equiv.refl _) B (Equiv.refl _) (Sum.inl i₁) (Sum.inl i) = 0 := by
    rw [hAB]
    exact classicalAdjMatrix_apply_of_not_adj ℕ (by simp)
  omega

/-- Lemma (B): if `(A * B)` equals the adjacency matrix of `completeBipartiteGraph (Fin m) (Fin n)`
and `x₀ = Sum.inl i₀` has an `A`-neighbor in `Fin n`, then `x₀` has no `B`-neighbor in `Fin n`. -/
private lemma not_adj_inr_of_adj_inr {m n : ℕ}
    {A B : SimpleGraph (Fin m ⊕ Fin n)}
    (hAB : matrixProductAdj A (Equiv.refl _) B (Equiv.refl _) =
      classicalAdjMatrix ℕ (completeBipartiteGraph (Fin m) (Fin n)))
    {i₀ : Fin m} {j₁ : Fin n} (hA : A.Adj (Sum.inl i₀) (Sum.inr j₁)) (j : Fin n) :
    ¬ B.Adj (Sum.inl i₀) (Sum.inr j) := by
  intro hB
  have hpos :
      0 < matrixProductAdj A (Equiv.refl _) B (Equiv.refl _) (Sum.inr j₁) (Sum.inr j) := by
    rw [← matrixProductDigraph_adj, matrixProductDigraph_adj_iff_exists]
    exact ⟨Sum.inl i₀, by simpa using hA.symm, by simpa using hB⟩
  have hzero :
      matrixProductAdj A (Equiv.refl _) B (Equiv.refl _) (Sum.inr j₁) (Sum.inr j) = 0 := by
    rw [hAB]
    exact classicalAdjMatrix_apply_of_not_adj ℕ (by simp)
  omega

/-- Lemma (C): if `(B * A)` equals the adjacency matrix of `completeBipartiteGraph (Fin m) (Fin n)`,
`x₀ = Sum.inl i₀` has no `B`-neighbors in `Fin m`, and `Odd (B.degree x₀)`, then the induced
subgraph of `A` on the `Fin n`-neighborhood of `x₀` in `B` is `1`-regular of odd order, yielding a
contradiction. -/
private lemma false_of_no_inl_neighbors_and_odd_degree {m n : ℕ}
    {A B : SimpleGraph (Fin m ⊕ Fin n)} [DecidableRel B.Adj] {i₀ : Fin m}
    (hno_inl : ∀ i : Fin m, ¬ B.Adj (Sum.inl i₀) (Sum.inl i))
    (hBA : matrixProductAdj B (Equiv.refl _) A (Equiv.refl _) =
      classicalAdjMatrix ℕ (completeBipartiteGraph (Fin m) (Fin n)))
    (hodd : Odd (B.degree (Sum.inl i₀))) : False := by
  classical
  let x₀ : Fin m ⊕ Fin n := Sum.inl i₀
  let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ B.Adj x₀ (Sum.inr j)
  have hT_card : T.card = B.degree x₀ := by
    rw [← card_neighborFinset_eq_degree]
    have hnb : B.neighborFinset x₀ = T.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext w
      cases w with
      | inl i => simp [x₀, hno_inl i]
      | inr j => simp [T, x₀]
    rw [hnb, Finset.card_map]
  let f : ↥T → Fin m ⊕ Fin n := fun u ↦ Sum.inr u.1
  have hf_inj : Function.Injective f := fun u₁ u₂ h ↦ Subtype.ext (Sum.inr.inj h)
  let AT : SimpleGraph ↥T := A.comap f
  have hAT_deg : ∀ u : ↥T, AT.degree u = 1 := fun u ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hmap : (AT.neighborFinset u).map ⟨f, hf_inj⟩ =
        Finset.univ.filter (fun w : Fin m ⊕ Fin n ↦
          (relabel B (Equiv.refl _)).Adj x₀ w ∧
            (relabel A (Equiv.refl _)).Adj w (Sum.inr u.1)) := by
      ext w
      cases w with
      | inl i =>
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, f, reduceCtorEq, and_false,
          exists_false, Finset.mem_filter, Finset.mem_univ, relabel_refl, true_and, false_iff,
          not_and]
        intro hBw
        exact (hno_inl i hBw).elim
      | inr j =>
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, f, Sum.inr.injEq,
          Finset.mem_filter, Finset.mem_univ, relabel_refl, true_and]
        constructor
        · rintro ⟨⟨j', hj'⟩, hadj, rfl⟩
          have hj'B : B.Adj x₀ (Sum.inr j') := (Finset.mem_filter.mp hj').2
          have hadjA : A.Adj (Sum.inr u.1) (Sum.inr j') := (mem_neighborFinset AT u _).mp hadj
          exact ⟨hj'B, hadjA.symm⟩
        · rintro ⟨hjB, hadjA⟩
          have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjB⟩
          exact ⟨⟨j, hjT⟩, (mem_neighborFinset AT u ⟨j, hjT⟩).mpr hadjA.symm, rfl⟩
    have h1 : matrixProductAdj B (Equiv.refl _) A (Equiv.refl _) x₀ (Sum.inr u.1) = 1 := by
      rw [hBA]
      exact classicalAdjMatrix_apply_of_adj ℕ (by simp [x₀])
    rw [matrixProductAdj_apply_eq_card_filter, ← hmap, Finset.card_map] at h1
    exact h1
  have hshake := AT.sum_degrees_eq_twice_card_edges
  simp only [hAT_deg, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
    mul_one] at hshake
  have heven : Even T.card := ⟨AT.edgeFinset.card, by omega⟩
  rw [hT_card] at heven
  exact Nat.not_even_iff_odd.mpr hodd heven

/-- Core right-odd case: if `1 ≤ m` and `Odd n`, then
`completeBipartiteGraph (Fin m) (Fin n)` is not MPF. -/
private lemma not_isMPF_completeBipartiteGraph_of_odd_right {m n : ℕ} (hm : 1 ≤ m)
    (hn_odd : Odd n) : ¬ IsMPF (completeBipartiteGraph (Fin m) (Fin n)) := by
  classical
  intro hMPF
  let X := completeBipartiteGraph (Fin m) (Fin n)
  let e : (Fin m ⊕ Fin n) ≃ (Fin m ⊕ Fin n) := Equiv.refl _
  obtain ⟨G, H, hmul⟩ := (isMPF_iff_exists_mul_classicalAdjMatrix X).mp hMPF
  have hGH : matrixProductAdj G e H e = classicalAdjMatrix ℕ X := by
    rw [matrixProductAdj_def, relabel_refl, relabel_refl, hmul]
  have hpair : IsGraphicalPair G e H e := by
    rw [isGraphicalPair_iff, hGH]
    exact ⟨isSymm_classicalAdjMatrix ℕ X, isZeroOneMatrix_classicalAdjMatrix ℕ X⟩
  have hHG : matrixProductAdj H e G e = classicalAdjMatrix ℕ X :=
    (matrixProductAdj_comm_of_isGraphicalPair hpair).symm.trans hGH
  have hloop : (graphicalProductDigraph G e H e).IsLoopless := by
    rw [hpair.graphicalProductDigraph_isLoopless_iff_diag_eq_zero]
    intro v
    rw [hGH, classicalAdjMatrix_apply_self]
  have hGX : graphicalMatrixProduct G e H e = X := by
    ext u v
    rw [hpair.graphicalMatrixProduct_adj_iff hloop u v, hGH]
    by_cases h : X.Adj u v
    · rw [classicalAdjMatrix_apply_of_adj ℕ h]
      exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
    · rw [classicalAdjMatrix_apply_of_not_adj ℕ h]
      exact ⟨by omega, fun hx ↦ (h hx).elim⟩
  let i₀ : Fin m := ⟨0, hm⟩
  let x₀ : Fin m ⊕ Fin n := Sum.inl i₀
  have hdeg_prod : G.degree x₀ * H.degree x₀ = n := by
    have h1 := hpair.degree_graphicalMatrixProduct hloop x₀
    have hG_deg : (relabel G e).degree x₀ = G.degree x₀ := by rw [degree_relabel]; rfl
    have hH_deg : (relabel H e).degree x₀ = H.degree x₀ := by rw [degree_relabel]; rfl
    rw [hG_deg, hH_deg] at h1
    have h2 : (graphicalMatrixProduct G e H e).degree x₀ = X.degree x₀ := by
      simp only [← card_neighborFinset_eq_degree]
      congr 1
      ext w
      simp [hGX]
    rw [← h1, h2]
    exact degree_completeBipartiteGraph_inl i₀
  have hodd_GH : Odd (G.degree x₀) ∧ Odd (H.degree x₀) :=
    Nat.odd_mul.mp (hdeg_prod.symm ▸ hn_odd)
  have hG_nonempty : (G.neighborFinset x₀).Nonempty := by
    rw [← Finset.card_pos, card_neighborFinset_eq_degree]
    exact hodd_GH.1.pos
  obtain ⟨w, hw⟩ := hG_nonempty
  have hwG : G.Adj x₀ w := (mem_neighborFinset G x₀ w).mp hw
  cases w with
  | inl i₁ =>
    exact false_of_no_inl_neighbors_and_odd_degree (not_adj_inl_of_adj_inl hGH hwG) hHG hodd_GH.2
  | inr j₁ =>
    have hno_inr_H : ∀ j : Fin n, ¬ H.Adj x₀ (Sum.inr j) := not_adj_inr_of_adj_inr hGH hwG
    have hH_nonempty : (H.neighborFinset x₀).Nonempty := by
      rw [← Finset.card_pos, card_neighborFinset_eq_degree]
      exact hodd_GH.2.pos
    obtain ⟨w', hw'⟩ := hH_nonempty
    have hw'H : H.Adj x₀ w' := (mem_neighborFinset H x₀ w').mp hw'
    cases w' with
    | inl i₂ =>
      exact false_of_no_inl_neighbors_and_odd_degree (not_adj_inl_of_adj_inl hHG hw'H) hGH
        hodd_GH.1
    | inr j₂ =>
      exact hno_inr_H j₂ hw'H

/-- If `m` and `n` are positive integers and either `m` or `n` is odd, then the complete bipartite
graph `completeBipartiteGraph (Fin m) (Fin n)` is not matrix product factorizable. -/
theorem not_isMPF_completeBipartiteGraph_of_odd {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hodd : Odd m ∨ Odd n) : ¬ IsMPF (completeBipartiteGraph (Fin m) (Fin n)) := by
  rcases hodd with hm_odd | hn_odd
  · rw [iso_isMPF_iff (completeBipartiteGraphComm (Fin m) (Fin n))]
    exact not_isMPF_completeBipartiteGraph_of_odd_right hn hm_odd
  · exact not_isMPF_completeBipartiteGraph_of_odd_right hm hn_odd

/-- When the left part is empty, `completeBipartiteGraph (Fin 0) (Fin n)` is edgeless and hence
matrix product factorizable for every `n : ℕ`. -/
theorem isMPF_completeBipartiteGraph_zero_left (n : ℕ) :
    IsMPF (completeBipartiteGraph (Fin 0) (Fin n)) := by
  rw [isMPF_iff_exists_mul_classicalAdjMatrix]
  refine ⟨⊥, ⊥, ?_⟩
  ext u v
  rw [Matrix.mul_apply]
  have hnot : ¬ (completeBipartiteGraph (Fin 0) (Fin n)).Adj u v := by
    rcases u with i | _
    · exact i.elim0
    · rcases v with i | _
      · exact i.elim0
      · simp
  rw [classicalAdjMatrix_apply_of_not_adj ℕ hnot]
  simp

/-- When the right part is empty, `completeBipartiteGraph (Fin m) (Fin 0)` is edgeless and hence
matrix product factorizable for every `m : ℕ`. -/
theorem isMPF_completeBipartiteGraph_zero_right (m : ℕ) :
    IsMPF (completeBipartiteGraph (Fin m) (Fin 0)) :=
  (iso_isMPF_iff (completeBipartiteGraphComm (Fin 0) (Fin m))).mp
    (isMPF_completeBipartiteGraph_zero_left m)

/-- Sharpness witness for the positivity hypotheses `1 ≤ m` and `1 ≤ n`: on `Fin 0 ⊕ Fin 1`,
`completeBipartiteGraph (Fin 0) (Fin 1)` is matrix product factorizable even though `1` is odd. -/
theorem isMPF_completeBipartiteGraph_zero_one :
    IsMPF (completeBipartiteGraph (Fin 0) (Fin 1)) :=
  isMPF_completeBipartiteGraph_zero_left 1

end CompleteBipartiteOdd

/-! ### 2. Complete Bipartite Even Construction and Exact Classification -/

section CompleteBipartiteEvenAndIff

/-- Fixed-point-free involution on `Fin (2 * k)` pairing `2 * q` with `2 * q + 1`. -/
private def pairMate {k : ℕ} (i : Fin (2 * k)) : Fin (2 * k) :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by
    have := i.isLt
    split_ifs <;> omega⟩

private lemma pairMate_val {k : ℕ} (i : Fin (2 * k)) :
    (pairMate i).val = if i.val % 2 = 0 then i.val + 1 else i.val - 1 := rfl

private lemma pairMate_involutive {k : ℕ} (i : Fin (2 * k)) : pairMate (pairMate i) = i := by
  ext
  have := i.isLt
  by_cases hi : i.val % 2 = 0 <;> simp only [pairMate_val, hi, ↓reduceIte] <;> split_ifs <;> omega

private lemma pairMate_ne_self {k : ℕ} (i : Fin (2 * k)) : pairMate i ≠ i := by
  intro h
  have hval := congrArg Fin.val h
  simp only [pairMate_val] at hval
  have := i.isLt
  split_ifs at hval <;> omega

/-- The `1`-regular matching on `Fin (2 * n) ⊕ Fin (2 * m)` pairing consecutive vertices `2 * q`
and `2 * q + 1` within each partite set. -/
private def bipartitePairMatching (n m : ℕ) : SimpleGraph (Fin (2 * n) ⊕ Fin (2 * m)) where
  Adj u v := v = Sum.map pairMate pairMate u
  symm.symm u v h := by
    subst h
    cases u <;> simp [pairMate_involutive]
  loopless.irrefl u h := by
    cases u with
    | inl i => exact pairMate_ne_self i (Sum.inl.inj h).symm
    | inr j => exact pairMate_ne_self j (Sum.inr.inj h).symm

private instance instDecidableRelBipartitePairMatchingAdj (n m : ℕ) :
    DecidableRel (bipartitePairMatching n m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v = Sum.map pairMate pairMate u))

/-- For all `n, m : ℕ`, the complete bipartite graph `completeBipartiteGraph (Fin (2 * n))
(Fin (2 * m))` is matrix product factorizable. -/
theorem isMPF_completeBipartiteGraph_two_mul (n m : ℕ) :
    IsMPF (completeBipartiteGraph (Fin (2 * n)) (Fin (2 * m))) := by
  classical
  let G := completeBipartiteGraph (Fin (2 * n)) (Fin (2 * m))
  let H := bipartitePairMatching n m
  rw [isMPF_iff_exists_mul_adjMatrix G]
  refine ⟨H, G, inferInstance, inferInstance, ?_⟩
  ext u w
  rw [Matrix.mul_apply]
  have hterm : ∀ v : Fin (2 * n) ⊕ Fin (2 * m),
      H.adjMatrix ℕ u v * G.adjMatrix ℕ v w =
        if v = Sum.map pairMate pairMate u then G.adjMatrix ℕ v w else 0 := fun v ↦ by
    by_cases hv : v = Sum.map pairMate pairMate u
    · subst hv
      have hadj : H.Adj u (Sum.map pairMate pairMate u) := rfl
      simp [hadj]
    · have hnot : ¬ H.Adj u v := hv
      simp [hnot, hv]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ (Sum.map pairMate pairMate u)]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hadj_iff : G.Adj (Sum.map pairMate pairMate u) w ↔ G.Adj u w := by
    cases u <;> cases w <;> simp [G]
  by_cases hG : G.Adj u w
  · simp [hG, hadj_iff.mpr hG]
  · simp [hG, mt hadj_iff.mp hG]

/-- For positive integers `m` and `n`, `completeBipartiteGraph (Fin m) (Fin n)` is matrix product
factorizable if and only if both `m` and `n` are even. -/
theorem isMPF_completeBipartiteGraph_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    IsMPF (completeBipartiteGraph (Fin m) (Fin n)) ↔ Even m ∧ Even n := by
  constructor
  · intro hMPF
    by_contra hnot
    have hodd : Odd m ∨ Odd n := by
      rcases not_and_or.mp hnot with hm_ne | hn_ne
      · exact .inl (Nat.not_even_iff_odd.mp hm_ne)
      · exact .inr (Nat.not_even_iff_odd.mp hn_ne)
    exact not_isMPF_completeBipartiteGraph_of_odd hm hn hodd hMPF
  · rintro ⟨hm_even, hn_even⟩
    obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hm_even
    obtain ⟨l, rfl⟩ := even_iff_two_dvd.mp hn_even
    exact isMPF_completeBipartiteGraph_two_mul k l

/-- Polymorphic finite-type classification: for nonempty finite vertex types `V₁` and `V₂`,
`completeBipartiteGraph V₁ V₂` is matrix product factorizable if and only if both `Fintype.card V₁`
and `Fintype.card V₂` are even. -/
theorem isMPF_completeBipartiteGraph_fintype_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] [Nonempty V₂] :
    IsMPF (completeBipartiteGraph V₁ V₂) ↔
      Even (Fintype.card V₁) ∧ Even (Fintype.card V₂) := by
  rw [iso_isMPF_iff (completeBipartiteGraphCongr (Fintype.equivFin V₁) (Fintype.equivFin V₂))]
  exact isMPF_completeBipartiteGraph_iff Fintype.card_pos Fintype.card_pos

end CompleteBipartiteEvenAndIff

/-! ### 3. Complete Multipartite Odd-Parts Modulo-4 Obstruction and Sharpness -/

section CompleteMultipartiteOddParts

private lemma sq_mod_four_eq_ite_odd (k : ℕ) : (k * k) % 4 = if Odd k then 1 else 0 := by
  split_ifs with hk
  · obtain ⟨q, rfl⟩ := hk
    have h : (2 * q + 1) * (2 * q + 1) = 4 * (q * q + q) + 1 := by ring
    omega
  · obtain ⟨q, rfl⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hk)
    have h : 2 * q * (2 * q) = 4 * (q * q) := by ring
    omega

/-- If the number of odd-sized parts of a finite complete multipartite graph
`completeMultipartiteGraph V` is congruent to `2` or `3` modulo `4`, then
`completeMultipartiteGraph V` has an odd number of edges and is therefore not matrix product
factorizable. -/
theorem not_isMPF_completeMultipartiteGraph_of_odd_parts_mod_four {ι : Type*} [Fintype ι]
    (V : ι → Type*) [∀ i, Fintype (V i)]
    (hmod : (Finset.univ.filter fun i : ι ↦ Odd (Fintype.card (V i))).card % 4 = 2 ∨
      (Finset.univ.filter fun i : ι ↦ Odd (Fintype.card (V i))).card % 4 = 3) :
    ¬ IsMPF (completeMultipartiteGraph V) := by
  classical
  intro hMPF
  let c : ι → ℕ := fun i ↦ Fintype.card (V i)
  let S : ℕ := ∑ i : ι, c i
  let E : ℕ := (completeMultipartiteGraph V).edgeFinset.card
  let ell : ℕ := (Finset.univ.filter fun i : ι ↦ Odd (c i)).card
  have hle : ∀ i : ι, c i ≤ S := fun i ↦
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hshake := (completeMultipartiteGraph V).sum_degrees_eq_twice_card_edges
  have hsum_deg : ∑ u : Σ i, V i, (completeMultipartiteGraph V).degree u =
      ∑ i : ι, c i * (S - c i) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [degree_completeMultipartiteGraph]
    change ∑ _x : V i, (S - c i) = c i * (S - c i)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hid : 2 * E + ∑ i : ι, c i * c i = S * S := by
    rw [← hshake, hsum_deg, ← Finset.sum_add_distrib]
    have hterm : ∀ i : ι, c i * (S - c i) + c i * c i = c i * S := fun i ↦ by
      rw [← Nat.mul_add, Nat.sub_add_cancel (hle i)]
    simp_rw [hterm]
    exact (Finset.sum_mul Finset.univ c S).symm
  have hsum_sq_mod : (∑ i : ι, c i * c i) % 4 = ell % 4 := by
    rw [Finset.sum_nat_mod]
    simp_rw [sq_mod_four_eq_ite_odd]
    rw [← Finset.sum_filter]
    simp [ell]
  have hE_even : E % 2 = 0 := Nat.even_iff.mp hMPF.even_card_edgeFinset
  have h2E_mod : (2 * E) % 4 = 0 := by omega
  have hS_sq_le : (S * S) % 4 ≤ 1 := by
    rw [sq_mod_four_eq_ite_odd]
    split_ifs <;> omega
  have hell_eq : ell % 4 = (S * S) % 4 := by
    have h := congrArg (· % 4) hid
    rw [Nat.add_mod, h2E_mod, zero_add, hsum_sq_mod, Nat.mod_mod] at h
    exact h
  have hmod' : ell % 4 = 2 ∨ ell % 4 = 3 := hmod
  omega

/-- `Fin`-indexed complete multipartite non-MPF criterion: if the number of odd part sizes among
`p 0, ..., p (r - 1)` is congruent to `2` or `3` modulo `4`, then
`completeMultipartiteGraphFin p` is not matrix product factorizable. -/
theorem not_isMPF_completeMultipartiteGraphFin_of_odd_parts_mod_four {r : ℕ} (p : Fin r → ℕ)
    (hmod : (Finset.univ.filter fun i : Fin r ↦ Odd (p i)).card % 4 = 2 ∨
      (Finset.univ.filter fun i : Fin r ↦ Odd (p i)).card % 4 = 3) :
    ¬ IsMPF (completeMultipartiteGraphFin p) := by
  refine not_isMPF_completeMultipartiteGraph_of_odd_parts_mod_four (fun i ↦ Fin (p i)) ?_
  simpa only [Fintype.card_fin] using hmod

/-- The complete graph $K_5$ on `Fin 5` is matrix product factorizable via `cycleGraph 5` and
`examplePentagram`. -/
private lemma isMPF_top_fin_five : IsMPF (⊤ : SimpleGraph (Fin 5)) := by
  rw [isMPF_iff_exists_mul_classicalAdjMatrix]
  refine ⟨cycleGraph 5, examplePentagram, ?_⟩
  have hcard : ∀ i j : Fin 5,
      #(Finset.univ.filter fun k : Fin 5 ↦
        (cycleGraph 5).Adj i k ∧ examplePentagram.Adj k j) =
        if i ≠ j then 1 else 0 := by
    simp only [examplePentagram_adj]
    decide
  ext i j
  have hmp : (classicalAdjMatrix ℕ (cycleGraph 5) * classicalAdjMatrix ℕ examplePentagram) i j =
      matrixProductAdj (cycleGraph 5) (Equiv.refl _) examplePentagram (Equiv.refl _) i j := by
    rw [matrixProductAdj_def, relabel_refl, relabel_refl]
  rw [hmp, matrixProductAdj_apply_eq_card_filter]
  simp only [relabel_refl, hcard i j]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Sharpness witness for residue `1` modulo `4`: the `5`-partite graph
`completeMultipartiteGraphFin ![1, 1, 1, 1, 1]` (isomorphic to $K_5$) has `5 ≡ 1 (mod 4)` odd
parts and is matrix product factorizable. -/
theorem isMPF_completeMultipartiteGraphFin_five_ones :
    (Finset.univ.filter fun i : Fin 5 ↦ Odd (![1, 1, 1, 1, 1] i)).card % 4 = 1 ∧
      IsMPF (completeMultipartiteGraphFin ![1, 1, 1, 1, 1]) := by
  refine ⟨by decide, ?_⟩
  have hones : ∀ i : Fin 5, ![1, 1, 1, 1, 1] i = 1 := by decide
  let iso : completeMultipartiteGraphFin ![1, 1, 1, 1, 1] ≃g (⊤ : SimpleGraph (Fin 5)) :=
    { toFun := fun u ↦ u.1
      invFun := fun i ↦ ⟨i, ⟨0, (hones i).symm ▸ Nat.zero_lt_one⟩⟩
      left_inv := fun ⟨i, x⟩ ↦
        congrArg (Sigma.mk i)
          (Fin.ext (by have hx := x.isLt.trans_eq (hones i); dsimp only; omega))
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {u v} ↦ by simp }
  exact (iso_isMPF_iff iso).mpr isMPF_top_fin_five

end CompleteMultipartiteOddParts

/-! ### 4. Complete Equipartite Graphs $K_{2n, \ldots, 2n}$ with Even Part Sizes -/

section CompleteEquipartiteEven

/-- Auxiliary equipartite model on `Fin m × Bool × Fin n` with adjacency `u.1 ≠ v.1`. -/
private def equipartiteTwoMulModel (m n : ℕ) : SimpleGraph (Fin m × Bool × Fin n) where
  Adj u v := u.1 ≠ v.1
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := h rfl

private instance instDecidableRelEquipartiteTwoMulModelAdj (m n : ℕ) :
    DecidableRel (equipartiteTwoMulModel m n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 ≠ v.1))

/-- First factor graph `G` on `Fin m × Bool × Fin n` with off-diagonal `I_n`-blocks:
`(i, b₁, k₁)` and `(j, b₂, k₂)` are adjacent iff `i ≠ j` and `k₁ = k₂`. -/
private def equipartiteFactorG (m n : ℕ) : SimpleGraph (Fin m × Bool × Fin n) where
  Adj u v := u.1 ≠ v.1 ∧ u.2.2 = v.2.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

private instance instDecidableRelEquipartiteFactorGAdj (m n : ℕ) :
    DecidableRel (equipartiteFactorG m n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 ≠ v.1 ∧ u.2.2 = v.2.2))

/-- Second factor graph `H` on `Fin m × Bool × Fin n` given by the disjoint union of `m` copies of
$K_{n,n}$: `(i, b₁, k₁)` and `(j, b₂, k₂)` are adjacent iff `i = j` and `b₁ ≠ b₂`. -/
private def equipartiteFactorH (m n : ℕ) : SimpleGraph (Fin m × Bool × Fin n) where
  Adj u v := u.1 = v.1 ∧ u.2.1 ≠ v.2.1
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl

private instance instDecidableRelEquipartiteFactorHAdj (m n : ℕ) :
    DecidableRel (equipartiteFactorH m n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 = v.1 ∧ u.2.1 ≠ v.2.1))

/-- Canonical bijection splitting `Fin (2 * n)` into `Bool × Fin n` as `{0, ..., n - 1}` and
`{n, ..., 2 * n - 1}`. -/
private def finTwoMulEquivBoolProd (n : ℕ) : Fin (2 * n) ≃ Bool × Fin n where
  toFun x := if h : x.val < n then (false, ⟨x.val, h⟩) else (true, ⟨x.val - n, by omega⟩)
  invFun
    | (false, k) => ⟨k.val, by omega⟩
    | (true, k) => ⟨n + k.val, by omega⟩
  left_inv x := by
    dsimp only
    split_ifs with h
    · rfl
    · ext; dsimp only; omega
  right_inv
    | (false, k) => by simp [k.isLt]
    | (true, k) => by
      have hnot : ¬ (n + k.val < n) := by omega
      simp [hnot]

/-- Isomorphism between `completeEquipartiteGraph m (2 * n)` and `equipartiteTwoMulModel m n`. -/
private def completeEquipartiteTwoMulIsoModel (m n : ℕ) :
    completeEquipartiteGraph m (2 * n) ≃g equipartiteTwoMulModel m n where
  toEquiv := Equiv.prodCongr (Equiv.refl (Fin m)) (finTwoMulEquivBoolProd n)
  map_rel_iff' := .rfl

/-- For all `m, n : ℕ`, the complete equipartite graph `completeEquipartiteGraph m (2 * n)` with
`m` parts of even size `2 * n` is matrix product factorizable. -/
theorem isMPF_completeEquipartiteGraph_two_mul (m n : ℕ) :
    IsMPF (completeEquipartiteGraph m (2 * n)) := by
  rw [iso_isMPF_iff (completeEquipartiteTwoMulIsoModel m n),
    isMPF_iff_exists_mul_adjMatrix (equipartiteTwoMulModel m n)]
  refine ⟨equipartiteFactorG m n, equipartiteFactorH m n, inferInstance, inferInstance, ?_⟩
  ext ⟨i, b₁, k₁⟩ ⟨j, b₂, k₂⟩
  rw [Matrix.mul_apply]
  have hterm : ∀ v : Fin m × Bool × Fin n,
      (equipartiteFactorG m n).adjMatrix ℕ (i, b₁, k₁) v *
          (equipartiteFactorH m n).adjMatrix ℕ v (j, b₂, k₂) =
        if i ≠ j ∧ v = (j, !b₂, k₁) then 1 else 0 := by
    rintro ⟨i', b', k'⟩
    have hiff : ((equipartiteFactorG m n).Adj (i, b₁, k₁) (i', b', k') ∧
          (equipartiteFactorH m n).Adj (i', b', k') (j, b₂, k₂)) ↔
        (i ≠ j ∧ (i', b', k') = (j, !b₂, k₁)) := by
      change ((i ≠ i' ∧ k₁ = k') ∧ (i' = j ∧ b' ≠ b₂)) ↔
        (i ≠ j ∧ (i', b', k') = (j, !b₂, k₁))
      have hb : b' ≠ b₂ ↔ b' = !b₂ := by cases b' <;> cases b₂ <;> decide
      rw [hb, Prod.mk.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hne, rfl⟩, rfl, rfl⟩
        exact ⟨hne, rfl, rfl, rfl⟩
      · rintro ⟨hne, rfl, rfl, rfl⟩
        exact ⟨⟨hne, rfl⟩, rfl, rfl⟩
    have hmul_ite :
        (equipartiteFactorG m n).adjMatrix ℕ (i, b₁, k₁) (i', b', k') *
          (equipartiteFactorH m n).adjMatrix ℕ (i', b', k') (j, b₂, k₂) =
        if (equipartiteFactorG m n).Adj (i, b₁, k₁) (i', b', k') ∧
            (equipartiteFactorH m n).Adj (i', b', k') (j, b₂, k₂) then 1 else 0 := by
      rw [adjMatrix_apply, adjMatrix_apply]
      split_ifs <;> simp_all
    rw [hmul_ite]
    exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij
    have hnot : ¬ (equipartiteTwoMulModel m n).Adj (i, b₁, k₁) (i, b₂, k₂) :=
      (equipartiteTwoMulModel m n).loopless.irrefl _
    simp [hnot]
  · have hadj : (equipartiteTwoMulModel m n).Adj (i, b₁, k₁) (j, b₂, k₂) := hij
    simp [hij, hadj]

/-- Dependent-sum counterpart of `isMPF_completeEquipartiteGraph_two_mul`: for all `m, n : ℕ`,
`completeMultipartiteGraphFin (fun _ : Fin m ↦ 2 * n)` is matrix product factorizable. -/
theorem isMPF_completeMultipartiteGraphFin_const_two_mul (m n : ℕ) :
    IsMPF (completeMultipartiteGraphFin (fun _ : Fin m ↦ 2 * n)) := by
  let iso : completeEquipartiteGraph m (2 * n) ≃g
      completeMultipartiteGraphFin (fun _ : Fin m ↦ 2 * n) :=
    { toEquiv := (Equiv.sigmaEquivProd (Fin m) (Fin (2 * n))).symm
      map_rel_iff' := .rfl }
  exact (iso_isMPF_iff iso).mp (isMPF_completeEquipartiteGraph_two_mul m n)

/-- Sharpness witness for residue `0` modulo `4`: the `2`-partite graph
`completeMultipartiteGraphFin ![2, 2]` (isomorphic to $K_{2,2}$) has `0 ≡ 0 (mod 4)` odd parts and
is matrix product factorizable. -/
theorem isMPF_completeMultipartiteGraphFin_two_twos :
    (Finset.univ.filter fun i : Fin 2 ↦ Odd (![2, 2] i)).card % 4 = 0 ∧
      IsMPF (completeMultipartiteGraphFin ![2, 2]) := by
  refine ⟨by decide, ?_⟩
  have htwos : ∀ i : Fin 2, ![2, 2] i = 2 * 1 := by decide
  let iso : completeMultipartiteGraphFin ![2, 2] ≃g completeEquipartiteGraph 2 (2 * 1) :=
    { toFun := fun u ↦ (u.1, ⟨u.2.val, u.2.isLt.trans_eq (htwos u.1)⟩)
      invFun := fun v ↦ ⟨v.1, ⟨v.2.val, v.2.isLt.trans_eq (htwos v.1).symm⟩⟩
      left_inv := fun ⟨i, _⟩ ↦ congrArg (Sigma.mk i) (Fin.ext rfl)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (Fin.ext rfl)
      map_rel_iff' := fun {u v} ↦ by simp }
  exact (iso_isMPF_iff iso).mpr (isMPF_completeEquipartiteGraph_two_mul 2 1)

end CompleteEquipartiteEven

end Papers.arxiv_2312_08615
