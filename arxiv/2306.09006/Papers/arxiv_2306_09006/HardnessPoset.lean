module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Vilmin, Pierre Faure--Giovagnoli,
   Jean-Marc Petit, Vasile-Marian Scuturici, "Functional Dependencies with Predicates: What
   Makes the $g_3$-error Easy to Compute?", arXiv:2306.09006, https://arxiv.org/abs/2306.09006.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2306_09006.HardnessSymRef
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD

/-!
# NP-Completeness of EVPP with Partial Orders (Theorem 3 & Corollary 1)

Formalizes Theorem 3 (`thm:vpp-sym`, `main.tex:688-691`, proof in Appendix B, `main.tex:1037-1213`)
and Corollary 1 (`cor:ods`, `main.tex:754-756`), together with a self-contained proof of Poljak's
2-subdivision lemma (`poljak1974note`).

Given a graph `G` with `n` distinct vertices and `m` canonical undirected edges `e_0, ..., e_{m-1}`:
1. Its 2-subdivision `G_2` replaces each edge `(p_k, q_k)` by a 3-edge path
   `p_k — v_k^{p_k} — v_k^{q_k} — q_k`, satisfying `α(G_2) = α(G) + m` (Poljak 1974).
2. We construct a 2-attribute `EVPP` instance over `(B, A)` with partial-order predicates:
   * `dom(B) = {0, ..., n - 1} × {0, ..., n - 1}` (encoded as `i * n + j`) with
     `ϕ_B((i, j), (r, s)) ↔ (i, j) = (r, s) ∨ (i = j ∧ (i = r ∨ i = s))`,
   * `dom(A) = {0, ..., n - 1}` with equality,
   * `n + 2m` tuples: `t_i = [(i, i), i]` for each vertex `u_i`, and
     `t_k^{p_k} = [(p_k, q_k), q_k]`, `t_k^{q_k} = [(p_k, q_k), p_k]` for each edge
     `e_k = (p_k, q_k)`,
   * functional dependency `B → A` and threshold `1 - (k + m) / (n + 2m)`.

Two distinct tuples conflict with respect to `B → A` if and only if their corresponding vertices
are adjacent in `G_2`.

## Main definitions

* `Papers.arxiv_2306_09006.twoSubdivision`: canonical 2-subdivision `G_2` of a graph `G`.
* `Papers.arxiv_2306_09006.TwoSubdivisionMIS`: `IndependentSet` restricted to 2-subdivisions.
* `Papers.arxiv_2306_09006.posetPairPred`: the partial-order predicate `ϕ_B` on pairs in
  `{0, ..., n - 1}²`.
* `Papers.arxiv_2306_09006.indepSetToPosetEVPP`: polynomial-time reduction from `IndependentSet`
  to `EVPP_traRefAsym`.

## Main results

* `Papers.arxiv_2306_09006.poljak_twoSubdivision_mem_iff`: Poljak's 2-subdivision equivalence.
* `Papers.arxiv_2306_09006.TwoSubdivisionMIS_npHard`: `TwoSubdivisionMIS` is `NP`-hard.
* `Papers.arxiv_2306_09006.EVPP_traRefAsym_npComplete`: **Theorem 3** (`thm:vpp-sym`),
  `EVPP_traRefAsym` is `NP`-complete.
* `Papers.arxiv_2306_09006.EVPP_orderedFD_npComplete`: **Corollary 1** (`cor:ods`),
  `EVPP_orderedFD` is `NP`-complete.
-/

public section

namespace Papers.arxiv_2306_09006

open Cslib.Complexity Turing.MultiTapeTM

private theorem canonicalEdges_getElem (G : Graph) (k : ℕ)
    (hk : k < (canonicalEdges G).length) :
    (canonicalEdges G)[k].1 < G.distinctVertices.length ∧
    (canonicalEdges G)[k].2 < G.distinctVertices.length ∧
    (canonicalEdges G)[k].1 < (canonicalEdges G)[k].2 ∧
    G.toSimpleGraph.Adj (G.distinctVertices.getD (canonicalEdges G)[k].1 0)
      (G.distinctVertices.getD (canonicalEdges G)[k].2 0) :=
  mem_canonicalEdges_iff.mp (List.getElem_mem hk)

/-! ### Poljak's 2-subdivision construction and lemma -/

/-- Canonical 2-subdivision `G_2` of a graph `G` (`main.tex:1050-1055`): vertices `0, ..., n - 1`
represent the distinct vertices of `G`, and each canonical edge `e_k = (p_k, q_k)` is replaced by
the 3-edge path `p_k — (n + 2k) — (n + 2k + 1) — q_k`. -/
def twoSubdivision (G : Graph) : Graph :=
  let n := G.distinctVertices.length
  let E := canonicalEdges G
  let m := E.length
  { vertices := List.range (n + (m + m))
    edges := (List.range m).flatMap fun k =>
      let e := E.getD k (0, 0)
      [(e.1, n + (k + k)), (n + (k + k), n + (k + k) + 1), (n + (k + k) + 1, e.2)] }

private theorem twoSubdivision_adj_iff (G : Graph) {u v : ℕ} :
    (twoSubdivision G).toSimpleGraph.Adj u v ↔
      ∃ k : Fin (canonicalEdges G).length,
        let n := G.distinctVertices.length
        let e := (canonicalEdges G)[k.1]
        (u = e.1 ∧ v = n + (k.1 + k.1)) ∨ (u = n + (k.1 + k.1) ∧ v = e.1) ∨
        (u = n + (k.1 + k.1) ∧ v = n + (k.1 + k.1) + 1) ∨
        (u = n + (k.1 + k.1) + 1 ∧ v = n + (k.1 + k.1)) ∨
        (u = n + (k.1 + k.1) + 1 ∧ v = e.2) ∨ (u = e.2 ∧ v = n + (k.1 + k.1) + 1) := by
  let n := G.distinctVertices.length
  let E := canonicalEdges G
  have hedge : ∀ a b : ℕ, (a, b) ∈ (twoSubdivision G).edges ↔
      ∃ k : Fin E.length,
        (a = E[k.1].1 ∧ b = n + (k.1 + k.1)) ∨
        (a = n + (k.1 + k.1) ∧ b = n + (k.1 + k.1) + 1) ∨
        (a = n + (k.1 + k.1) + 1 ∧ b = E[k.1].2) := by
    intro a b
    simp only [twoSubdivision, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq]
    constructor
    · rintro ⟨k, hk, h⟩
      refine ⟨⟨k, hk⟩, ?_⟩
      simpa only [List.getD_eq_getElem (canonicalEdges G) (0, 0) hk] using h
    · rintro ⟨k, h⟩
      refine ⟨k.1, k.2, ?_⟩
      simpa only [List.getD_eq_getElem (canonicalEdges G) (0, 0) k.2] using h
  rw [Graph.toSimpleGraph_adj, hedge, hedge]
  constructor
  · rintro ⟨_, ⟨k, h⟩ | ⟨k, h⟩⟩
    · refine ⟨k, ?_⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
    · refine ⟨k, ?_⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))
  · rintro ⟨k, h⟩
    have he := canonicalEdges_getElem G k.1 k.2
    have hne : u ≠ v := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    refine ⟨hne, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨k, Or.inl ⟨h1, h2⟩⟩
    · exact Or.inr ⟨k, Or.inl ⟨h2, h1⟩⟩
    · exact Or.inl ⟨k, Or.inr (Or.inl ⟨h1, h2⟩)⟩
    · exact Or.inr ⟨k, Or.inr (Or.inl ⟨h2, h1⟩)⟩
    · exact Or.inl ⟨k, Or.inr (Or.inr ⟨h1, h2⟩)⟩
    · exact Or.inr ⟨k, Or.inr (Or.inr ⟨h2, h1⟩)⟩

/-- **Poljak's 2-subdivision lemma** (`poljak1974note`, `main.tex:1045-1062`): `twoSubdivision G`
has an independent set of size `k + m` if and only if `G` has an independent set of size `k`,
where `m = (canonicalEdges G).length`. -/
theorem poljak_twoSubdivision_mem_iff (G : Graph) (k : ℕ) :
    (⟨twoSubdivision G, k + (canonicalEdges G).length⟩ : IndependentSetInstance) ∈ IndependentSet ↔
      (⟨G, k⟩ : IndependentSetInstance) ∈ IndependentSet := by
  classical
  let V := G.distinctVertices
  let n := V.length
  let E := canonicalEdges G
  let m := E.length
  have hE : ∀ k (hk : k < m),
      E[k].1 < n ∧ E[k].2 < n ∧ E[k].1 < E[k].2 ∧
        G.toSimpleGraph.Adj (V.getD E[k].1 0) (V.getD E[k].2 0) :=
    canonicalEdges_getElem G
  have hadj_iff : ∀ u v : ℕ, (twoSubdivision G).toSimpleGraph.Adj u v ↔
      ∃ k : Fin m,
        (u = E[k.1].1 ∧ v = n + (k.1 + k.1)) ∨ (u = n + (k.1 + k.1) ∧ v = E[k.1].1) ∨
        (u = n + (k.1 + k.1) ∧ v = n + (k.1 + k.1) + 1) ∨
        (u = n + (k.1 + k.1) + 1 ∧ v = n + (k.1 + k.1)) ∨
        (u = n + (k.1 + k.1) + 1 ∧ v = E[k.1].2) ∨ (u = E[k.1].2 ∧ v = n + (k.1 + k.1) + 1) :=
    fun _ _ => twoSubdivision_adj_iff G
  let vEmbed : Fin n ↪ ℕ :=
    ⟨fun i => V.getD i.1 0, fun i j h => by
      dsimp only at h
      have hi : V[i.1]'i.2 = V[j.1]'j.2 := by
        rw [List.getD_eq_getElem V 0 i.2, List.getD_eq_getElem V 0 j.2] at h
        exact h
      exact Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp hi)⟩
  rw [mem_IndependentSet_iff_mk, mem_IndependentSet_iff_mk]
  constructor
  · rintro ⟨S₂, hS₂V, hS₂⟩
    rw [SimpleGraph.isNIndepSet_iff] at hS₂
    have hS₂_lt : ∀ u ∈ S₂, u < n + (m + m) := fun u hu => by
      have := hS₂V u hu
      simpa only [twoSubdivision, List.mem_range] using this
    let A : Finset ℕ := S₂.filter (· < n)
    let B : Finset (Fin m) := Finset.univ.filter fun ℓ => E[ℓ.1].1 ∈ S₂ ∧ E[ℓ.1].2 ∈ S₂
    let C : Finset (Fin m) :=
      Finset.univ.filter fun ℓ => n + (ℓ.1 + ℓ.1) ∈ S₂ ∨ n + (ℓ.1 + ℓ.1) + 1 ∈ S₂
    have hBC_disj : Disjoint B C := by
      rw [Finset.disjoint_left]
      intro ℓ hℓB hℓC
      have h12 := (Finset.mem_filter.mp hℓB).2
      have hsub := (Finset.mem_filter.mp hℓC).2
      have he := hE ℓ.1 ℓ.2
      rcases hsub with hL | hR
      · have hadj : (twoSubdivision G).toSimpleGraph.Adj E[ℓ.1].1 (n + (ℓ.1 + ℓ.1)) :=
          (hadj_iff _ _).mpr ⟨ℓ, Or.inl ⟨rfl, rfl⟩⟩
        exact hS₂.1 h12.1 hL (by omega) hadj
      · have hadj : (twoSubdivision G).toSimpleGraph.Adj (n + (ℓ.1 + ℓ.1) + 1) E[ℓ.1].2 :=
          (hadj_iff _ _).mpr ⟨ℓ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
        exact hS₂.1 hR h12.2 (by omega) hadj
    have hBC_le : B.card + C.card ≤ m := by
      have hcard := Finset.card_union_of_disjoint hBC_disj
      rw [← hcard]
      exact (Finset.card_le_univ (B ∪ C)).trans (by simp [m])
    let pickSub : Fin m → ℕ := fun ℓ =>
      if n + (ℓ.1 + ℓ.1) ∈ S₂ then n + (ℓ.1 + ℓ.1) else n + (ℓ.1 + ℓ.1) + 1
    have hpick_inj : Function.Injective pickSub := by
      intro ℓ₁ ℓ₂ h
      simp only [pickSub] at h
      split_ifs at h <;> exact Fin.ext (by omega)
    have hS₂_sub : S₂ ⊆ A ∪ C.map ⟨pickSub, hpick_inj⟩ := by
      intro u hu
      by_cases hun : u < n
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hun⟩)
      · refine Finset.mem_union_right _ ?_
        have hult := hS₂_lt u hu
        let ℓval := (u - n) / 2
        have hℓlt : ℓval < m := by omega
        let ℓ : Fin m := ⟨ℓval, hℓlt⟩
        have hcases : u = n + (ℓval + ℓval) ∨ u = n + (ℓval + ℓval) + 1 := by omega
        have hℓC : ℓ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, by
          rcases hcases with h1 | h2
          · exact Or.inl (h1 ▸ hu)
          · exact Or.inr (h2 ▸ hu)⟩
        refine Finset.mem_map.mpr ⟨ℓ, hℓC, ?_⟩
        change pickSub ℓ = u
        simp only [pickSub]
        rcases hcases with h1 | h2
        · have hmemL : n + (ℓval + ℓval) ∈ S₂ := h1 ▸ hu
          simpa [ℓ, hmemL] using h1.symm
        · have hnot : n + (ℓval + ℓval) ∉ S₂ := by
            intro hL
            have hadj : (twoSubdivision G).toSimpleGraph.Adj (n + (ℓ.1 + ℓ.1))
                (n + (ℓ.1 + ℓ.1) + 1) :=
              (twoSubdivision_adj_iff G).mpr ⟨ℓ, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
            exact hS₂.1 hL (h2 ▸ hu) (by omega) hadj
          simpa [ℓ, hnot] using h2.symm
    have hS₂_le : S₂.card ≤ A.card + C.card := by
      calc S₂.card ≤ (A ∪ C.map ⟨pickSub, hpick_inj⟩).card := Finset.card_le_card hS₂_sub
        _ ≤ A.card + (C.map ⟨pickSub, hpick_inj⟩).card := Finset.card_union_le _ _
        _ = A.card + C.card := by rw [Finset.card_map]
    let D : Finset ℕ := B.image fun ℓ => E[ℓ.1].1
    have hD_le : D.card ≤ B.card := Finset.card_image_le
    let I : Finset ℕ := A \ D
    have hI_card : k ≤ I.card := by
      have hA_le : A.card ≤ I.card + D.card := by
        calc A.card ≤ (A \ D ∪ D).card := Finset.card_le_card fun x hx => by
              by_cases h : x ∈ D <;> simp [hx, h]
          _ ≤ (A \ D).card + D.card := Finset.card_union_le _ _
      have hS₂_eq : S₂.card = k + m := hS₂.2
      omega
    obtain ⟨I', hI'I, hI'card⟩ := Finset.exists_subset_card_eq hI_card
    have hI'_lt : ∀ i ∈ I', i < n := fun i hi =>
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hI'I hi)).1).2
    let S : Finset ℕ := I'.attach.map
      ⟨fun i => V.getD i.1 0, fun a b h => by
        dsimp only at h
        have ha : a.1 < n := hI'_lt a.1 a.2
        have hb : b.1 < n := hI'_lt b.1 b.2
        have hVeq : V[a.1]'ha = V[b.1]'hb := by
          rw [List.getD_eq_getElem V 0 ha, List.getD_eq_getElem V 0 hb] at h
          exact h
        exact Subtype.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp hVeq)⟩
    refine ⟨S, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_map.mp hv with ⟨⟨i, hi⟩, _, rfl⟩
      have hilt : i < n := hI'_lt i hi
      change V.getD i 0 ∈ G.vertices
      rw [List.getD_eq_getElem _ _ hilt]
      exact Graph.mem_distinctVertices.mp (List.getElem_mem hilt)
    · rw [SimpleGraph.isNIndepSet_iff]
      refine ⟨?_, by simp [S, hI'card]⟩
      intro u hu v hv huv hadj
      rcases Finset.mem_map.mp hu with ⟨⟨i, hi⟩, _, rfl⟩
      rcases Finset.mem_map.mp hv with ⟨⟨j, hj⟩, _, rfl⟩
      have hilt : i < n := hI'_lt i hi
      have hjlt : j < n := hI'_lt j hj
      have hij : i ≠ j := fun h => huv (by subst h; rfl)
      have hiI : i ∈ I := hI'I hi
      have hjI : j ∈ I := hI'I hj
      have hiS₂ : i ∈ S₂ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hiI).1).1
      have hjS₂ : j ∈ S₂ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hjI).1).1
      have hi_notD : i ∉ D := (Finset.mem_sdiff.mp hiI).2
      have hj_notD : j ∉ D := (Finset.mem_sdiff.mp hjI).2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hmemE : (i, j) ∈ E := mem_canonicalEdges_iff.mpr ⟨hilt, hjlt, hlt, hadj⟩
        obtain ⟨ℓ, hℓ, heq⟩ := List.getElem_of_mem hmemE
        have hℓB : (⟨ℓ, hℓ⟩ : Fin m) ∈ B :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [heq]; exact ⟨hiS₂, hjS₂⟩⟩
        exact hi_notD (Finset.mem_image.mpr ⟨⟨ℓ, hℓ⟩, hℓB, (Prod.mk.inj heq).1⟩)
      · have hmemE : (j, i) ∈ E := mem_canonicalEdges_iff.mpr ⟨hjlt, hilt, hgt, hadj.symm⟩
        obtain ⟨ℓ, hℓ, heq⟩ := List.getElem_of_mem hmemE
        have hℓB : (⟨ℓ, hℓ⟩ : Fin m) ∈ B :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [heq]; exact ⟨hjS₂, hiS₂⟩⟩
        exact hj_notD (Finset.mem_image.mpr ⟨⟨ℓ, hℓ⟩, hℓB, (Prod.mk.inj heq).1⟩)
  · rintro ⟨S, hSV, hS⟩
    rw [SimpleGraph.isNIndepSet_iff] at hS
    let I : Finset (Fin n) := Finset.univ.filter fun i => V.getD i.1 0 ∈ S
    have hIcard : I.card = k := by
      have hmap : I.map vEmbed = S := by
        ext v
        simp only [I, vEmbed, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hv
          have hvV : v ∈ V := Graph.mem_distinctVertices.mpr (hSV v hv)
          obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hvV
          refine ⟨⟨idx, hidx⟩, ?_, ?_⟩
          · rw [List.getD_eq_getElem _ _ hidx, hget]; exact hv
          · change V.getD idx 0 = v
            rw [List.getD_eq_getElem _ _ hidx]; exact hget
      rw [← hS.2, ← hmap, Finset.card_map]
    let A : Finset ℕ := I.map ⟨Fin.val, Fin.val_injective⟩
    have hA_card : A.card = k := by rw [Finset.card_map, hIcard]
    let subPick : Fin m → ℕ := fun ℓ =>
      if V.getD E[ℓ.1].1 0 ∈ S then n + (ℓ.1 + ℓ.1) + 1 else n + (ℓ.1 + ℓ.1)
    have hsubPick_inj : Function.Injective subPick := by
      intro ℓ₁ ℓ₂ h
      simp only [subPick] at h
      split_ifs at h <;> exact Fin.ext (by omega)
    let P : Finset ℕ := Finset.univ.map ⟨subPick, hsubPick_inj⟩
    have hP_card : P.card = m := by simp [P, m]
    have hAP_disj : Disjoint A P := by
      rw [Finset.disjoint_left]
      intro u huA huP
      rcases Finset.mem_map.mp huA with ⟨i, _, hi⟩
      rcases Finset.mem_map.mp huP with ⟨ℓ, _, heq⟩
      change i.1 = u at hi
      change subPick ℓ = u at heq
      simp only [subPick] at heq
      split_ifs at heq <;> omega
    refine ⟨A ∪ P, ?_, ?_⟩
    · intro u hu
      simp only [twoSubdivision, List.mem_range]
      change u < n + (m + m)
      rcases Finset.mem_union.mp hu with huA | huP
      · rcases Finset.mem_map.mp huA with ⟨i, _, hi⟩
        change i.1 = u at hi
        have := i.2; omega
      · rcases Finset.mem_map.mp huP with ⟨ℓ, _, hℓ⟩
        change subPick ℓ = u at hℓ
        simp only [subPick] at hℓ
        have := ℓ.2
        split_ifs at hℓ <;> omega
    · rw [SimpleGraph.isNIndepSet_iff]
      refine ⟨?_, by rw [Finset.card_union_of_disjoint hAP_disj, hA_card, hP_card]⟩
      intro u hu v hv _ hadj
      obtain ⟨ℓ, hℓ⟩ := (hadj_iff u v).mp hadj
      have he := hE ℓ.1 ℓ.2
      have hnot_both : ¬(E[ℓ.1].1 ∈ A ∧ E[ℓ.1].2 ∈ A) := by
        rintro ⟨h1, h2⟩
        rcases Finset.mem_map.mp h1 with ⟨i, hi, hi_eq⟩
        rcases Finset.mem_map.mp h2 with ⟨j, hj, hj_eq⟩
        change i.1 = E[ℓ.1].1 at hi_eq
        change j.1 = E[ℓ.1].2 at hj_eq
        have h1S : V.getD E[ℓ.1].1 0 ∈ S := by
          have := (Finset.mem_filter.mp hi).2
          rwa [hi_eq] at this
        have h2S : V.getD E[ℓ.1].2 0 ∈ S := by
          have := (Finset.mem_filter.mp hj).2
          rwa [hj_eq] at this
        have hneV : V.getD E[ℓ.1].1 0 ≠ V.getD E[ℓ.1].2 0 := by
          intro h
          have h1lt : E[ℓ.1].1 < V.length := he.1
          have h2lt : E[ℓ.1].2 < V.length := he.2.1
          have hVeq : V[E[ℓ.1].1]'h1lt = V[E[ℓ.1].2]'h2lt := by
            rw [List.getD_eq_getElem V 0 h1lt, List.getD_eq_getElem V 0 h2lt] at h
            exact h
          have := (List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp hVeq
          omega
        exact hS.1 h1S h2S hneV he.2.2.2
      have hmemP_left : n + (ℓ.1 + ℓ.1) ∈ A ∪ P → V.getD E[ℓ.1].1 0 ∉ S := by
        intro hmem
        rcases Finset.mem_union.mp hmem with hA | hP
        · rcases Finset.mem_map.mp hA with ⟨i, _, hi⟩
          change i.1 = n + (ℓ.1 + ℓ.1) at hi
          have := i.2; omega
        · rcases Finset.mem_map.mp hP with ⟨ℓ', _, heq⟩
          change subPick ℓ' = n + (ℓ.1 + ℓ.1) at heq
          simp only [subPick] at heq
          split_ifs at heq with hcond
          · omega
          · have hℓeq : ℓ' = ℓ := Fin.ext (by omega)
            rwa [hℓeq] at hcond
      have hmemP_right : n + (ℓ.1 + ℓ.1) + 1 ∈ A ∪ P → V.getD E[ℓ.1].1 0 ∈ S := by
        intro hmem
        rcases Finset.mem_union.mp hmem with hA | hP
        · rcases Finset.mem_map.mp hA with ⟨i, _, hi⟩
          change i.1 = n + (ℓ.1 + ℓ.1) + 1 at hi
          have := i.2; omega
        · rcases Finset.mem_map.mp hP with ⟨ℓ', _, heq⟩
          change subPick ℓ' = n + (ℓ.1 + ℓ.1) + 1 at heq
          simp only [subPick] at heq
          split_ifs at heq with hcond
          · have hℓeq : ℓ' = ℓ := Fin.ext (by omega)
            rwa [hℓeq] at hcond
          · omega
      have hmemA_of_lt : ∀ x < n, x ∈ A ∪ P → x ∈ A := by
        intro x hx hmem
        rcases Finset.mem_union.mp hmem with hA | hP
        · exact hA
        · rcases Finset.mem_map.mp hP with ⟨ℓ', _, heq⟩
          change subPick ℓ' = x at heq
          simp only [subPick] at heq
          split_ifs at heq <;> omega
      have hA_in_S : ∀ x ∈ A, V.getD x 0 ∈ S := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨i, hi, hi_eq⟩
        change i.1 = x at hi_eq
        have := (Finset.mem_filter.mp hi).2
        rwa [hi_eq] at this
      rcases hℓ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hmemP_left hv (hA_in_S _ (hmemA_of_lt _ he.1 hu))
      · exact hmemP_left hu (hA_in_S _ (hmemA_of_lt _ he.1 hv))
      · exact hmemP_left hu (hmemP_right hv)
      · exact hmemP_left hv (hmemP_right hu)
      · have h1S : V.getD E[ℓ.1].1 0 ∈ S := hmemP_right hu
        have h1A : E[ℓ.1].1 ∈ A := Finset.mem_map.mpr
          ⟨⟨E[ℓ.1].1, he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1S⟩, rfl⟩
        exact hnot_both ⟨h1A, hmemA_of_lt _ he.2.1 hv⟩
      · have h1S : V.getD E[ℓ.1].1 0 ∈ S := hmemP_right hv
        have h1A : E[ℓ.1].1 ∈ A := Finset.mem_map.mpr
          ⟨⟨E[ℓ.1].1, he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1S⟩, rfl⟩
        exact hnot_both ⟨h1A, hmemA_of_lt _ he.2.1 hu⟩

/-- Polynomial-time computability of the 2-subdivision map `G ↦ G_2`. -/
@[fun_prop]
theorem computableInPolyTime_twoSubdivision :
    ComputableInPolyTime twoSubdivision encGraph encGraph := by
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length)
      encGraph encUnary := by fun_prop
  have hE : ComputableInPolyTime canonicalEdges encGraph (encList (encPair encNat encNat)) := by
    fun_prop
  have hm : ComputableInPolyTime (fun G : Graph => (canonicalEdges G).length)
      encGraph encUnary := by fun_prop
  have hverts : ComputableInPolyTime
      (fun G : Graph => List.range (G.distinctVertices.length +
        ((canonicalEdges G).length + (canonicalEdges G).length)))
      encGraph (encList encNat) :=
    computableInPolyTime_range_binary.comp
      (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.unary_add' hm hm))
  have hedges : ComputableInPolyTime
      (fun G : Graph =>
        (List.range (canonicalEdges G).length).flatMap fun k =>
          let e := (canonicalEdges G).getD k (0, 0)
          [(e.1, G.distinctVertices.length + (k + k)),
            (G.distinctVertices.length + (k + k), G.distinctVertices.length + (k + k) + 1),
            (G.distinctVertices.length + (k + k) + 1, e.2)])
      encGraph (encList (encPair encNat encNat)) := by
    have hrm : ComputableInPolyTime (fun G : Graph => List.range (canonicalEdges G).length)
        encGraph (encList encUnary) := by fun_prop
    refine ComputableInPolyTime.flatMapWithInput hrm ?_
    have he : ComputableInPolyTime
        (fun p : Graph × ℕ => (canonicalEdges p.1).getD p.2 (0, 0))
        (encPair encGraph encUnary) (encPair encNat encNat) :=
      ComputableInPolyTime.listGetDWithInput (hE.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) (0, 0)
    have he1 : ComputableInPolyTime
        (fun p : Graph × ℕ => ((canonicalEdges p.1).getD p.2 (0, 0)).1)
        (encPair encGraph encUnary) encNat := he.fst'
    have he2 : ComputableInPolyTime
        (fun p : Graph × ℕ => ((canonicalEdges p.1).getD p.2 (0, 0)).2)
        (encPair encGraph encUnary) encNat := he.snd'
    have hbase : ComputableInPolyTime
        (fun p : Graph × ℕ => p.1.distinctVertices.length + (p.2 + p.2))
        (encPair encGraph encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (hn.comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd _ _)
            (ComputableInPolyTime.snd _ _)))
    have hbase1 : ComputableInPolyTime
        (fun p : Graph × ℕ => p.1.distinctVertices.length + (p.2 + p.2) + 1)
        (encPair encGraph encUnary) encNat :=
      ComputableInPolyTime.binary_add' hbase (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.cons' (he1.prod hbase)
      (ComputableInPolyTime.cons' (hbase.prod hbase1)
        (ComputableInPolyTime.cons' (hbase1.prod he2) (ComputableInPolyTime.const [])))
  exact (encGraph_mk_polyTime hverts hedges).of_enc_eq fun _ => rfl

/-- `TwoSubdivisionMIS`: `IndependentSet` restricted to 2-subdivision graphs (`poljak1974note`). -/
def TwoSubdivisionMIS : Set IndependentSetInstance :=
  {x | (∃ H : Graph, x.graph = twoSubdivision H) ∧ x ∈ IndependentSet}

/-- `TwoSubdivisionMIS` is `NP`-hard (Poljak 1974). -/
theorem TwoSubdivisionMIS_npHard :
    NPHard encIndependentSetInstance TwoSubdivisionMIS := by
  refine IndependentSet_npHard.trans ⟨fun x => ⟨twoSubdivision x.graph,
    x.m + (canonicalEdges x.graph).length⟩, ?_, ?_⟩
  · have hg : ComputableInPolyTime (fun x : IndependentSetInstance => twoSubdivision x.graph)
        encIndependentSetInstance encGraph := by fun_prop
    have hm : ComputableInPolyTime
        (fun x : IndependentSetInstance => x.m + (canonicalEdges x.graph).length)
        encIndependentSetInstance encNat :=
      ComputableInPolyTime.binary_add' (encIndependentSetInstance_m_polyTime
        ComputableInPolyTime.id')
        (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
    exact encIndependentSetInstance_mk_polyTime hg hm
  · intro x
    simp only [TwoSubdivisionMIS, Set.mem_ofPred_eq]
    rw [poljak_twoSubdivision_mem_iff x.graph x.m]
    exact ⟨fun h => ⟨⟨x.graph, rfl⟩, h⟩, fun h => h.2⟩

/-! ### Partial-order predicate `ϕ_B` and reduction to `EVPP_traRefAsym` (Appendix B) -/

private theorem pairCode_inj {n i₁ j₁ i₂ j₂ : ℕ} (hj₁ : j₁ < n) (hj₂ : j₂ < n)
    (heq : i₁ * n + j₁ = i₂ * n + j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have h1 : (i₁ * n + j₁) / n = i₁ := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj₁, Nat.add_zero]
  have h2 : (i₂ * n + j₂) / n = i₂ := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj₂, Nat.add_zero]
  have hi : i₁ = i₂ := by rw [← h1, heq, h2]
  exact ⟨hi, by subst hi; omega⟩

/-- The partial-order predicate `ϕ_B` on `{0, ..., n - 1} × {0, ..., n - 1}` (encoded as
`i * n + j`) from Appendix B (`main.tex:1069-1108`):
`ϕ_B((i, j), (r, s))` holds iff `(i, j) = (r, s)` or `i = j ∧ (i = r ∨ i = s)`. -/
def posetPairPred (n : ℕ) : FinPredicate where
  dom := (List.range n).flatMap fun i => (List.range n).map fun j => i * n + j
  pairs :=
    ((List.range n).flatMap fun i => (List.range n).map fun j => (i * n + j, i * n + j)) ++
    ((List.range n).flatMap fun i => (List.range n).flatMap fun j =>
      [(i * n + i, i * n + j), (i * n + i, j * n + i)])

theorem mem_posetPairPred_dom_iff {n a : ℕ} :
    a ∈ (posetPairPred n).dom ↔ ∃ i < n, ∃ j < n, a = i * n + j := by
  simp only [posetPairPred, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨i, hi, j, hj, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨i, hi, j, hj, rfl⟩

theorem posetPairPred_rel_iff {n i j r s : ℕ} (hi : i < n) (hj : j < n) (hr : r < n) (hs : s < n) :
    (posetPairPred n).Rel (i * n + j) (r * n + s) ↔
      (i = r ∧ j = s) ∨ (i = j ∧ (i = r ∨ i = s)) := by
  rw [FinPredicate.rel_iff]
  simp only [posetPairPred, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro (⟨a, ha, b, hb, h1, h2⟩ | ⟨a, ha, b, hb, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · obtain ⟨h1a, h1b⟩ := pairCode_inj hb hj h1
      obtain ⟨h2a, h2b⟩ := pairCode_inj hb hs h2
      exact Or.inl ⟨h1a.symm.trans h2a, h1b.symm.trans h2b⟩
    · obtain ⟨h1a, h1b⟩ := pairCode_inj hj ha h1
      obtain ⟨h2a, _⟩ := pairCode_inj hs hb h2
      exact Or.inr ⟨h1a.trans h1b.symm, Or.inl (h1a.trans h2a.symm)⟩
    · obtain ⟨h1a, h1b⟩ := pairCode_inj hj ha h1
      obtain ⟨_, h2b⟩ := pairCode_inj hs ha h2
      exact Or.inr ⟨h1a.trans h1b.symm, Or.inr (h1a.trans h2b.symm)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · exact Or.inl ⟨i, hi, j, hj, rfl, rfl⟩
    · exact Or.inr ⟨i, hi, s, hs, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨i, hi, r, hr, Or.inr ⟨rfl, rfl⟩⟩

theorem posetPairPred_isPartialOrder (n : ℕ) : (posetPairPred n).IsPartialOrder := by
  rw [FinPredicate.isPartialOrder_iff, FinPredicate.isRefl_iff, FinPredicate.isTrans_iff,
    FinPredicate.isAntisymm_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rcases mem_posetPairPred_dom_iff.mp ha with ⟨i, hi, j, hj, rfl⟩
    exact (posetPairPred_rel_iff hi hj hi hj).mpr (Or.inl ⟨rfl, rfl⟩)
  · intro a ha b hb c hc hab hbc
    rcases mem_posetPairPred_dom_iff.mp ha with ⟨i, hi, j, hj, rfl⟩
    rcases mem_posetPairPred_dom_iff.mp hb with ⟨r, hr, s, hs, rfl⟩
    rcases mem_posetPairPred_dom_iff.mp hc with ⟨p, hp, q, hq, rfl⟩
    rw [posetPairPred_rel_iff hi hj hr hs] at hab
    rw [posetPairPred_rel_iff hr hs hp hq] at hbc
    rw [posetPairPred_rel_iff hi hj hp hq]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, h1⟩
    · exact hbc
    · rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, h2⟩
      · exact Or.inr ⟨rfl, h1⟩
      · rcases h1 with rfl | rfl
        · exact Or.inr ⟨rfl, h2⟩
        · exact Or.inr ⟨rfl, h2⟩
  · intro a ha b hb hab hba
    rcases mem_posetPairPred_dom_iff.mp ha with ⟨i, hi, j, hj, rfl⟩
    rcases mem_posetPairPred_dom_iff.mp hb with ⟨r, hr, s, hs, rfl⟩
    rw [posetPairPred_rel_iff hi hj hr hs] at hab
    rw [posetPairPred_rel_iff hr hs hi hj] at hba
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, h1⟩
    · rfl
    · rcases hba with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
      · rfl
      · rcases h1 with rfl | rfl <;> rfl

theorem computableInPolyTime_posetPairPred :
    ComputableInPolyTime posetPairPred encUnary encFinPredicate := by
  have hr : ComputableInPolyTime (fun n : ℕ => List.range n) encUnary (encList encUnary) := by
    fun_prop
  have hcode : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2 * q.1.1 + q.2)
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst _ _).snd')
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst _ _).fst'))
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
  have hcodeDiag : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2 * q.1.1 + q.1.2)
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst _ _).snd')
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst _ _).fst'))
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst _ _).snd')
  have hcodeSwap : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2 * q.1.1 + q.1.2)
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst _ _).fst'))
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst _ _).snd')
  have hdomInner : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).map fun j => p.2 * p.1 + j)
      (encPair encUnary encUnary) (encList encNat) :=
    ComputableInPolyTime.mapWithInput (hr.comp (ComputableInPolyTime.fst _ _)) hcode
  have hdom : ComputableInPolyTime
      (fun n : ℕ => (List.range n).flatMap fun i => (List.range n).map fun j => i * n + j)
      encUnary (encList encNat) :=
    ComputableInPolyTime.flatMapWithInput
      (f := fun n i => (List.range n).map fun j => i * n + j) hr hdomInner
  have hp1Inner : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).map fun j => (p.2 * p.1 + j, p.2 * p.1 + j))
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.mapWithInput (hr.comp (ComputableInPolyTime.fst _ _)) (hcode.prod hcode)
  have hp1 : ComputableInPolyTime
      (fun n : ℕ => (List.range n).flatMap fun i =>
        (List.range n).map fun j => (i * n + j, i * n + j))
      encUnary (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.flatMapWithInput
      (f := fun n i => (List.range n).map fun j => (i * n + j, i * n + j)) hr hp1Inner
  have hp2Inner : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).flatMap fun j =>
        [(p.2 * p.1 + p.2, p.2 * p.1 + j), (p.2 * p.1 + p.2, j * p.1 + p.2)])
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.flatMapWithInput
      (f := fun (p : ℕ × ℕ) (j : ℕ) =>
        [(p.2 * p.1 + p.2, p.2 * p.1 + j), (p.2 * p.1 + p.2, j * p.1 + p.2)])
      (hr.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.cons' (hcodeDiag.prod hcode)
        (ComputableInPolyTime.cons' (hcodeDiag.prod hcodeSwap) (ComputableInPolyTime.const [])))
  have hp2 : ComputableInPolyTime
      (fun n : ℕ => (List.range n).flatMap fun i => (List.range n).flatMap fun j =>
        [(i * n + i, i * n + j), (i * n + i, j * n + i)])
      encUnary (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.flatMapWithInput
      (f := fun n i => (List.range n).flatMap fun j =>
        [(i * n + i, i * n + j), (i * n + i, j * n + i)]) hr hp2Inner
  exact (encFinPredicate_mk_polyTime hdom (ComputableInPolyTime.listAppend' hp1 hp2)).of_enc_eq
    fun _ => rfl

/-- Trivial well-formed 1-tuple `EVPP_traRefAsym` YES instance (for `n = 0, m = 0`). -/
private def posetYesInst : EVPPInstance where
  preds := [eqPredOnRange 1]
  tuples := [[0]]
  lhs := []
  rhs := 0
  threshold := 1

/-- Trivial well-formed 1-tuple `EVPP_traRefAsym` NO instance (for `n = 0, m > 0`). -/
private def posetNoInst : EVPPInstance where
  preds := [eqPredOnRange 1]
  tuples := [[0]]
  lhs := []
  rhs := 0
  threshold := -1

private theorem posetYesInst_wellFormed : posetYesInst.WellFormed := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro t ht
    simp only [posetYesInst, List.mem_singleton] at ht
    subst ht; rfl
  · intro t ht j hj
    simp only [posetYesInst, List.mem_singleton, List.length_singleton] at ht hj
    subst ht
    have hj0 : j = 0 := by omega
    subst hj0
    simp [posetYesInst, eqPredOnRange_dom]

private theorem posetNoInst_wellFormed : posetNoInst.WellFormed := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro t ht
    simp only [posetNoInst, List.mem_singleton] at ht
    subst ht; rfl
  · intro t ht j hj
    simp only [posetNoInst, List.mem_singleton, List.length_singleton] at ht hj
    subst ht
    have hj0 : j = 0 := by omega
    subst hj0
    simp [posetNoInst, eqPredOnRange_dom]

private theorem posetYesInst_allTraRefAsym : posetYesInst.AllTraRefAsym := by
  rw [EVPPInstance.allTraRefAsym_iff]
  intro p hp
  simp only [posetYesInst, List.mem_singleton] at hp
  subst hp
  exact eqPredOnRange_isPartialOrder 1

private theorem posetNoInst_allTraRefAsym : posetNoInst.AllTraRefAsym := by
  rw [EVPPInstance.allTraRefAsym_iff]
  intro p hp
  simp only [posetNoInst, List.mem_singleton] at hp
  subst hp
  exact eqPredOnRange_isPartialOrder 1

/-- Polynomial-time reduction from `IndependentSet` to `EVPP_traRefAsym` (Theorem 3, Appendix B,
`main.tex:1045-1128`). -/
def indepSetToPosetEVPP (x : IndependentSetInstance) : EVPPInstance :=
  let G := x.graph
  let V := G.distinctVertices
  let n := V.length
  if V.isEmpty then
    if decide (x.m = 0) then posetYesInst else posetNoInst
  else
    let E := canonicalEdges G
    let m := E.length
    { preds := [posetPairPred n, eqPredOnRange n]
      tuples :=
        ((List.range n).map fun i => [i * n + i, i]) ++
        (E.flatMap fun e => [[e.1 * n + e.2, e.2], [e.1 * n + e.2, e.1]])
      lhs := [0]
      rhs := 1
      threshold := (1 : ℚ) - ((x.m + m : ℕ) : ℚ) / ((n + (m + m) : ℕ) : ℚ) }

theorem indepSetToPosetEVPP_wellFormed (x : IndependentSetInstance) :
    (indepSetToPosetEVPP x).WellFormed := by
  unfold indepSetToPosetEVPP
  dsimp only
  split_ifs with hV hm
  · exact posetYesInst_wellFormed
  · exact posetNoInst_wellFormed
  · let G := x.graph
    let V := G.distinctVertices
    let n := G.distinctVertices.length
    have hn : 0 < n := by
      have hne : V ≠ [] := by simpa [List.isEmpty_iff] using hV
      exact List.length_pos_iff.mpr hne
    refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · intro b hb
      simp only [List.mem_singleton] at hb
      subst hb; simp
    · intro hnil
      have hlen := congrArg List.length hnil
      simp only [List.length_append, List.length_map, List.length_range, List.length_nil] at hlen
      have hn' : 0 < x.graph.distinctVertices.length := hn
      omega
    · intro t ht
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with ⟨_, _, rfl⟩ | ⟨_, _, rfl | rfl⟩ <;> rfl
    · intro t ht j hj
      simp only [List.length_cons, List.length_nil] at hj
      have hj01 : j = 0 ∨ j = 1 := by omega
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases hj01 with rfl | rfl
      · rcases ht with ⟨i, hi, rfl⟩ | ⟨e, he, rfl | rfl⟩
        · exact mem_posetPairPred_dom_iff.mpr ⟨i, hi, i, hi, rfl⟩
        · have he' := mem_canonicalEdges_iff.mp he
          exact mem_posetPairPred_dom_iff.mpr ⟨e.1, he'.1, e.2, he'.2.1, rfl⟩
        · have he' := mem_canonicalEdges_iff.mp he
          exact mem_posetPairPred_dom_iff.mpr ⟨e.1, he'.1, e.2, he'.2.1, rfl⟩
      · rcases ht with ⟨i, hi, rfl⟩ | ⟨e, he, rfl | rfl⟩
        · simp only [List.getD_cons_succ, List.getD_cons_zero, List.getElem_cons_succ,
            List.getElem_cons_zero, eqPredOnRange_dom, List.mem_range]
          exact hi
        · have he' := mem_canonicalEdges_iff.mp he
          simp only [List.getD_cons_succ, List.getD_cons_zero, List.getElem_cons_succ,
            List.getElem_cons_zero, eqPredOnRange_dom, List.mem_range]
          exact he'.2.1
        · have he' := mem_canonicalEdges_iff.mp he
          simp only [List.getD_cons_succ, List.getD_cons_zero, List.getElem_cons_succ,
            List.getElem_cons_zero, eqPredOnRange_dom, List.mem_range]
          exact he'.1

theorem indepSetToPosetEVPP_allTraRefAsym (x : IndependentSetInstance) :
    (indepSetToPosetEVPP x).AllTraRefAsym := by
  unfold indepSetToPosetEVPP
  dsimp only
  split_ifs with hV hm
  · exact posetYesInst_allTraRefAsym
  · exact posetNoInst_allTraRefAsym
  · rw [EVPPInstance.allTraRefAsym_iff]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact posetPairPred_isPartialOrder _
    · exact eqPredOnRange_isPartialOrder _

/-- Tuple corresponding to vertex index `v < n + 2m` of `twoSubdivision G`. -/
private def posetTupleOfVertex (n : ℕ) (E : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  if v < n then
    [v * n + v, v]
  else
    let k := (v - n) / 2
    let e := E.getD k (0, 0)
    if (v - n) % 2 = 0 then [e.1 * n + e.2, e.2] else [e.1 * n + e.2, e.1]

/-- Key combinatorial equivalence of Appendix B (`main.tex:1148-1208`): two vertices `u, v` of
`twoSubdivision G` are adjacent if and only if their associated tuples conflict in at least one
direction with respect to `(posetPairPred n, eqPredOnRange n)` on `B → A`. -/
private theorem posetTuple_conflict_iff (G : Graph) {u v : ℕ}
    (hu : u < G.distinctVertices.length + ((canonicalEdges G).length + (canonicalEdges G).length))
    (hv : v < G.distinctVertices.length + ((canonicalEdges G).length + (canonicalEdges G).length)) :
    let n := G.distinctVertices.length
    let E := canonicalEdges G
    ((posetPairPred n).Rel ((posetTupleOfVertex n E u).getD 0 0)
        ((posetTupleOfVertex n E v).getD 0 0) ∧
      (posetTupleOfVertex n E u).getD 1 0 ≠ (posetTupleOfVertex n E v).getD 1 0) ∨
    ((posetPairPred n).Rel ((posetTupleOfVertex n E v).getD 0 0)
        ((posetTupleOfVertex n E u).getD 0 0) ∧
      (posetTupleOfVertex n E v).getD 1 0 ≠ (posetTupleOfVertex n E u).getD 1 0) ↔
    (twoSubdivision G).toSimpleGraph.Adj u v := by
  intro n E
  let m := E.length
  change u < n + (m + m) at hu
  change v < n + (m + m) at hv
  have hE : ∀ k (hk : k < m),
      E[k].1 < n ∧ E[k].2 < n ∧ E[k].1 < E[k].2 ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD E[k].1 0)
          (G.distinctVertices.getD E[k].2 0) :=
    canonicalEdges_getElem G
  have hadj_iff : ∀ a b : ℕ, (twoSubdivision G).toSimpleGraph.Adj a b ↔
      ∃ k : Fin m,
        (a = E[k.1].1 ∧ b = n + (k.1 + k.1)) ∨ (a = n + (k.1 + k.1) ∧ b = E[k.1].1) ∨
        (a = n + (k.1 + k.1) ∧ b = n + (k.1 + k.1) + 1) ∨
        (a = n + (k.1 + k.1) + 1 ∧ b = n + (k.1 + k.1)) ∨
        (a = n + (k.1 + k.1) + 1 ∧ b = E[k.1].2) ∨ (a = E[k.1].2 ∧ b = n + (k.1 + k.1) + 1) :=
    fun _ _ => twoSubdivision_adj_iff G
  have horig_sub : ∀ a b : ℕ, a < n → b < n + (m + m) → ¬b < n →
      (((posetPairPred n).Rel ((posetTupleOfVertex n E a).getD 0 0)
          ((posetTupleOfVertex n E b).getD 0 0) ∧
        (posetTupleOfVertex n E a).getD 1 0 ≠ (posetTupleOfVertex n E b).getD 1 0) ∨
      ((posetPairPred n).Rel ((posetTupleOfVertex n E b).getD 0 0)
          ((posetTupleOfVertex n E a).getD 0 0) ∧
        (posetTupleOfVertex n E b).getD 1 0 ≠ (posetTupleOfVertex n E a).getD 1 0) ↔
      (twoSubdivision G).toSimpleGraph.Adj a b) := by
    intro a b han hb hbn
    rw [hadj_iff a b]
    let k := (b - n) / 2
    have hk : k < m := by omega
    have he := hE k hk
    have hget : E.getD k (0, 0) = E[k]'hk := List.getD_eq_getElem E (0, 0) hk
    simp only [posetTupleOfVertex, han, hbn, ↓reduceIte]
    by_cases hmod : (b - n) % 2 = 0
    · have hb_eq : b = n + (k + k) := by omega
      simp only [hmod, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ]
      rw [show (b - n) / 2 = k from rfl, hget,
        posetPairPred_rel_iff han han he.1 he.2.1, posetPairPred_rel_iff he.1 he.2.1 han han]
      constructor
      · rintro (⟨hrel, hne⟩ | ⟨hrel, _⟩)
        · have ha_eq : a = E[k].1 := by omega
          exact ⟨⟨k, hk⟩, Or.inl ⟨ha_eq, hb_eq⟩⟩
        · omega
      · rintro ⟨ℓ, h⟩
        have heℓ := hE ℓ.1 ℓ.2
        rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · have hℓk : ℓ = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
          subst hℓk
          exact Or.inl ⟨Or.inr ⟨rfl, Or.inl h1⟩, by dsimp only at h1 ⊢; omega⟩
        all_goals omega
    · have hb_eq : b = n + (k + k) + 1 := by omega
      simp only [hmod, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ]
      rw [show (b - n) / 2 = k from rfl, hget,
        posetPairPred_rel_iff han han he.1 he.2.1, posetPairPred_rel_iff he.1 he.2.1 han han]
      constructor
      · rintro (⟨hrel, hne⟩ | ⟨hrel, _⟩)
        · have ha_eq : a = E[k].2 := by omega
          exact ⟨⟨k, hk⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha_eq, hb_eq⟩))))⟩
        · omega
      · rintro ⟨ℓ, h⟩
        have heℓ := hE ℓ.1 ℓ.2
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
        · omega
        · omega
        · omega
        · omega
        · omega
        · have hℓk : ℓ = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
          subst hℓk
          exact Or.inl ⟨Or.inr ⟨rfl, Or.inr h1⟩, by dsimp only at h1 ⊢; omega⟩
  by_cases hun : u < n <;> by_cases hvn : v < n
  · rw [hadj_iff u v]
    simp only [posetTupleOfVertex, hun, hvn, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ]
    rw [posetPairPred_rel_iff hun hun hvn hvn, posetPairPred_rel_iff hvn hvn hun hun]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
    · rintro ⟨k, h⟩
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
  · exact horig_sub u v hun hv hvn
  · rw [or_comm, SimpleGraph.adj_comm]
    exact horig_sub v u hvn hu hun
  · rw [hadj_iff u v]
    let ku := (u - n) / 2
    let kv := (v - n) / 2
    have hku : ku < m := by omega
    have hkv : kv < m := by omega
    have heu := hE ku hku
    have hev := hE kv hkv
    have hgetu : E.getD ku (0, 0) = E[ku]'hku := List.getD_eq_getElem E (0, 0) hku
    have hgetv : E.getD kv (0, 0) = E[kv]'hkv := List.getD_eq_getElem E (0, 0) hkv
    simp only [posetTupleOfVertex, hun, hvn, ↓reduceIte]
    by_cases hmu : (u - n) % 2 = 0 <;> by_cases hmv : (v - n) % 2 = 0
    · simp only [hmu, hmv, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ]
      rw [show (u - n) / 2 = ku from rfl, show (v - n) / 2 = kv from rfl, hgetu, hgetv,
        posetPairPred_rel_iff heu.1 heu.2.1 hev.1 hev.2.1,
        posetPairPred_rel_iff hev.1 hev.2.1 heu.1 heu.2.1]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
      · rintro ⟨ℓ, h⟩
        have heℓ := hE ℓ.1 ℓ.2
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
    · simp only [hmu, hmv, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ]
      rw [show (u - n) / 2 = ku from rfl, show (v - n) / 2 = kv from rfl, hgetu, hgetv,
        posetPairPred_rel_iff heu.1 heu.2.1 hev.1 hev.2.1,
        posetPairPred_rel_iff hev.1 hev.2.1 heu.1 heu.2.1]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · have heq : E[ku]'hku = E[kv]'hkv := by
            rcases h1 with ⟨ha, hb⟩ | ⟨hbad, _⟩
            · exact Prod.ext ha hb
            · omega
          have hkk : ku = kv := (List.Nodup.getElem_inj_iff (nodup_canonicalEdges G)).mp heq
          have hu_eq : u = n + (ku + ku) := by omega
          have hv_eq : v = n + (ku + ku) + 1 := by omega
          exact ⟨⟨ku, hku⟩, Or.inr (Or.inr (Or.inl ⟨hu_eq, hv_eq⟩))⟩
        · have heq : E[kv]'hkv = E[ku]'hku := by
            rcases h1 with ⟨ha, hb⟩ | ⟨hbad, _⟩
            · exact Prod.ext ha hb
            · omega
          have hkk : kv = ku := (List.Nodup.getElem_inj_iff (nodup_canonicalEdges G)).mp heq
          have hu_eq : u = n + (ku + ku) := by omega
          have hv_eq : v = n + (ku + ku) + 1 := by omega
          exact ⟨⟨ku, hku⟩, Or.inr (Or.inr (Or.inl ⟨hu_eq, hv_eq⟩))⟩
      · rintro ⟨ℓ, h⟩
        have heℓ := hE ℓ.1 ℓ.2
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · omega
        · omega
        · have hkk : ku = kv := by omega
          exact Or.inl ⟨Or.inl (by simp [hkk]), by simp [hkk]; omega⟩
        all_goals omega
    · simp only [hmu, hmv, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ]
      rw [show (u - n) / 2 = ku from rfl, show (v - n) / 2 = kv from rfl, hgetu, hgetv,
        posetPairPred_rel_iff heu.1 heu.2.1 hev.1 hev.2.1,
        posetPairPred_rel_iff hev.1 hev.2.1 heu.1 heu.2.1]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · have heq : E[ku]'hku = E[kv]'hkv := by
            rcases h1 with ⟨ha, hb⟩ | ⟨hbad, _⟩
            · exact Prod.ext ha hb
            · omega
          have hkk : ku = kv := (List.Nodup.getElem_inj_iff (nodup_canonicalEdges G)).mp heq
          have hu_eq : u = n + (ku + ku) + 1 := by omega
          have hv_eq : v = n + (ku + ku) := by omega
          exact ⟨⟨ku, hku⟩, Or.inr (Or.inr (Or.inr (Or.inl ⟨hu_eq, hv_eq⟩)))⟩
        · have heq : E[kv]'hkv = E[ku]'hku := by
            rcases h1 with ⟨ha, hb⟩ | ⟨hbad, _⟩
            · exact Prod.ext ha hb
            · omega
          have hkk : kv = ku := (List.Nodup.getElem_inj_iff (nodup_canonicalEdges G)).mp heq
          have hu_eq : u = n + (ku + ku) + 1 := by omega
          have hv_eq : v = n + (ku + ku) := by omega
          exact ⟨⟨ku, hku⟩, Or.inr (Or.inr (Or.inr (Or.inl ⟨hu_eq, hv_eq⟩)))⟩
      · rintro ⟨ℓ, h⟩
        have heℓ := hE ℓ.1 ℓ.2
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · omega
        · omega
        · omega
        · have hkk : ku = kv := by omega
          exact Or.inl ⟨Or.inl (by simp [hkk]), by simp [hkk]; omega⟩
        all_goals omega
    · simp only [hmu, hmv, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ]
      rw [show (u - n) / 2 = ku from rfl, show (v - n) / 2 = kv from rfl, hgetu, hgetv,
        posetPairPred_rel_iff heu.1 heu.2.1 hev.1 hev.2.1,
        posetPairPred_rel_iff hev.1 hev.2.1 heu.1 heu.2.1]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
      · rintro ⟨ℓ, h⟩
        have heℓ := hE ℓ.1 ℓ.2
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega

theorem indepSetToPosetEVPP_mem_iff (x : IndependentSetInstance) :
    indepSetToPosetEVPP x ∈ EVPP_traRefAsym ↔ x ∈ IndependentSet := by
  by_cases hV : x.graph.distinctVertices.isEmpty = true
  · have hVnil : x.graph.distinctVertices = [] := List.isEmpty_iff.mp hV
    have hverts : x.graph.vertices = [] := by
      cases h : x.graph.vertices with
      | nil => rfl
      | cons v vs =>
        have hv : v ∈ x.graph.distinctVertices := Graph.mem_distinctVertices.mpr (by simp [h])
        rw [hVnil] at hv
        exact (List.not_mem_nil hv).elim
    have his : x ∈ IndependentSet ↔ x.m = 0 := by
      rw [mem_IndependentSet_iff]
      constructor
      · rintro ⟨S, hSV, hS⟩
        have hSe : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
          have := hSV v hv
          rw [hverts] at this
          exact List.not_mem_nil this
        subst hSe
        exact hS.2.symm
      · intro hm0
        refine ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim, ?_⟩
        rw [SimpleGraph.isNIndepSet_iff]
        exact ⟨by simp [SimpleGraph.IsIndepSet], by simp [hm0]⟩
    rw [his]
    by_cases hm : x.m = 0
    · have hinst : indepSetToPosetEVPP x = posetYesInst := by
        simp [indepSetToPosetEVPP, hV, hm]
      rw [hinst, mem_EVPP_traRefAsym_iff, mem_EVPP_iff]
      exact iff_of_true ⟨posetYesInst_allTraRefAsym, posetYesInst_wellFormed,
        g3ErrorWithPreds_le_one _ _ _⟩ hm
    · have hinst : indepSetToPosetEVPP x = posetNoInst := by
        simp [indepSetToPosetEVPP, hV, hm]
      rw [hinst, mem_EVPP_traRefAsym_iff, mem_EVPP_iff]
      refine iff_of_false ?_ hm
      rintro ⟨_, hwf, hle⟩
      have hnn := g3ErrorWithPreds_nonneg posetNoInst.toPreds
        (posetNoInst.toRelation hwf) (posetNoInst.toFD hwf)
      change g3ErrorWithPreds _ _ _ ≤ (-1 : ℚ) at hle
      linarith
  · let G := x.graph
    let V := G.distinctVertices
    let n := V.length
    let E := canonicalEdges G
    let m := E.length
    have hE : ∀ k (hk : k < m),
        E[k].1 < n ∧ E[k].2 < n ∧ E[k].1 < E[k].2 ∧
          G.toSimpleGraph.Adj (V.getD E[k].1 0) (V.getD E[k].2 0) :=
      canonicalEdges_getElem G
    have hVf : V.isEmpty = false := Bool.eq_false_iff.mpr hV
    have hn : 0 < n := List.length_pos_iff.mpr (List.isEmpty_eq_false_iff.mp hVf)
    set inst := indepSetToPosetEVPP x
    have hinst_eq : inst =
        { preds := [posetPairPred n, eqPredOnRange n]
          tuples :=
            ((List.range n).map fun i => [i * n + i, i]) ++
            (E.flatMap fun e => [[e.1 * n + e.2, e.2], [e.1 * n + e.2, e.1]])
          lhs := [0]
          rhs := 1
          threshold := (1 : ℚ) - ((x.m + m : ℕ) : ℚ) / ((n + (m + m) : ℕ) : ℚ) } := by
      simp [inst, indepSetToPosetEVPP, hVf, G, V, n, E, m]
    have hwf : inst.WellFormed := indepSetToPosetEVPP_wellFormed x
    have htra : inst.AllTraRefAsym := indepSetToPosetEVPP_allTraRefAsym x
    have hplen : inst.preds.length = 2 := by rw [hinst_eq]; rfl
    have htuples_eq : inst.tuples = (List.range (n + (m + m))).map (posetTupleOfVertex n E) := by
      rw [hinst_eq]
      dsimp only
      have hflat_len : (E.flatMap fun e => [[e.1 * n + e.2, e.2], [e.1 * n + e.2, e.1]]).length =
          m + m := by
        rw [List.length_flatMap]
        have : (E.map fun e => ([[e.1 * n + e.2, e.2], [e.1 * n + e.2, e.1]]).length) =
            List.replicate m 2 := by
          apply List.ext_getElem (by simp [E, m])
          intro k hk _
          simp
        rw [this, List.sum_replicate, smul_eq_mul]
        omega
      have hflat_get : ∀ d (hd : d < m + m),
          (E.flatMap fun e => [[e.1 * n + e.2, e.2], [e.1 * n + e.2, e.1]])[d]'(by
              rw [hflat_len]; exact hd) =
            posetTupleOfVertex n E (n + d) := by
        have hgen : ∀ (L : List (ℕ × ℕ)) (d : ℕ) (hd : d < L.length + L.length),
            (L.flatMap fun e => [[e.1 * n + e.2, e.2], [e.1 * n + e.2, e.1]])[d]'(by
                have hlen : (L.flatMap fun e =>
                    [[e.1 * n + e.2, e.2], [e.1 * n + e.2, e.1]]).length =
                    L.length + L.length := by
                  induction L with
                  | nil => simp
                  | cons a t iht => simp; omega
                rw [hlen]; exact hd) =
              let e := L.getD (d / 2) (0, 0)
              if d % 2 = 0 then [e.1 * n + e.2, e.2] else [e.1 * n + e.2, e.1] := by
          intro L
          induction L with
          | nil => intro d hd; simp at hd
          | cons e L ih =>
            intro d hd
            match d with
            | 0 => simp
            | 1 => simp
            | d + 2 =>
              have hd' : d < L.length + L.length := by simp at hd; omega
              have hdiv : (d + 2) / 2 = d / 2 + 1 := by omega
              have hmod : (d + 2) % 2 = d % 2 := by omega
              simpa [hdiv, hmod] using ih d hd'
        intro d hd
        have hstep := hgen E d hd
        simp only [posetTupleOfVertex, Nat.not_lt.mpr (Nat.le_add_right n d), ↓reduceIte,
          Nat.add_sub_cancel_left]
        exact hstep
      apply List.ext_getElem
      · simp [hflat_len]
      · intro idx hi1 hi2
        rw [List.getElem_map, List.getElem_range]
        by_cases hlt : idx < n
        · have hlt' : idx < ((List.range n).map fun i => [i * n + i, i]).length := by
            simp [hlt]
          rw [List.getElem_append_left hlt', List.getElem_map, List.getElem_range]
          simp [posetTupleOfVertex, hlt]
        · have hge : ((List.range n).map fun i => [i * n + i, i]).length ≤ idx := by
            simp; omega
          rw [List.getElem_append_right hge]
          have hsub : idx - ((List.range n).map fun i => [i * n + i, i]).length = idx - n := by
            simp
          have hsub_lt : idx - n < m + m := by simp at hi2; omega
          have hadd : n + (idx - n) = idx := by omega
          simpa only [hsub, hadd] using hflat_get (idx - n) hsub_lt
    have hposetTuple_inj : ∀ u < n + (m + m), ∀ v < n + (m + m),
        posetTupleOfVertex n E u = posetTupleOfVertex n E v → u = v := by
      intro u hu v hv heq
      have hB := congrArg (fun t => t.getD 0 0) heq
      have hA := congrArg (fun t => t.getD 1 0) heq
      by_cases hun : u < n <;> by_cases hvn : v < n
      · simp only [posetTupleOfVertex, hun, hvn, ↓reduceIte, List.getD_cons_succ,
          List.getD_cons_zero] at hA
        exact hA
      · simp only [posetTupleOfVertex, hun, hvn, ↓reduceIte] at hB
        let k := (v - n) / 2
        have hk : k < m := by omega
        have he := hE k hk
        have hget : E.getD k (0, 0) = E[k]'hk := List.getD_eq_getElem E (0, 0) hk
        split_ifs at hB
        · simp only [List.getD_cons_zero] at hB
          rw [show (v - n) / 2 = k from rfl, hget] at hB
          obtain ⟨h1, h2⟩ := pairCode_inj hun he.2.1 hB
          omega
        · simp only [List.getD_cons_zero] at hB
          rw [show (v - n) / 2 = k from rfl, hget] at hB
          obtain ⟨h1, h2⟩ := pairCode_inj hun he.2.1 hB
          omega
      · simp only [posetTupleOfVertex, hun, hvn, ↓reduceIte] at hB
        let k := (u - n) / 2
        have hk : k < m := by omega
        have he := hE k hk
        have hget : E.getD k (0, 0) = E[k]'hk := List.getD_eq_getElem E (0, 0) hk
        split_ifs at hB
        · simp only [List.getD_cons_zero] at hB
          rw [show (u - n) / 2 = k from rfl, hget] at hB
          obtain ⟨h1, h2⟩ := pairCode_inj he.2.1 hvn hB
          omega
        · simp only [List.getD_cons_zero] at hB
          rw [show (u - n) / 2 = k from rfl, hget] at hB
          obtain ⟨h1, h2⟩ := pairCode_inj he.2.1 hvn hB
          omega
      · simp only [posetTupleOfVertex, hun, hvn, ↓reduceIte] at hB hA
        let ku := (u - n) / 2
        let kv := (v - n) / 2
        have hku : ku < m := by omega
        have hkv : kv < m := by omega
        have heu := hE ku hku
        have hev := hE kv hkv
        have hgetu : E.getD ku (0, 0) = E[ku]'hku := List.getD_eq_getElem E (0, 0) hku
        have hgetv : E.getD kv (0, 0) = E[kv]'hkv := List.getD_eq_getElem E (0, 0) hkv
        have hB' : E[ku].1 * n + E[ku].2 = E[kv].1 * n + E[kv].2 := by
          split_ifs at hB <;> (
            simp only [List.getD_cons_zero] at hB
            rw [show (u - n) / 2 = ku from rfl, show (v - n) / 2 = kv from rfl,
              hgetu, hgetv] at hB
            exact hB)
        obtain ⟨h1, h2⟩ := pairCode_inj heu.2.1 hev.2.1 hB'
        have he_eq : E[ku]'hku = E[kv]'hkv := Prod.ext h1 h2
        have hk_eq : ku = kv := (List.Nodup.getElem_inj_iff (nodup_canonicalEdges G)).mp he_eq
        split_ifs at hA with hmu hmv hmv
        · omega
        · simp only [List.getD_cons_succ, List.getD_cons_zero] at hA
          rw [show (u - n) / 2 = ku from rfl, show (v - n) / 2 = kv from rfl,
            hgetu, hgetv] at hA
          omega
        · simp only [List.getD_cons_succ, List.getD_cons_zero] at hA
          rw [show (u - n) / 2 = ku from rfl, show (v - n) / 2 = kv from rfl,
            hgetu, hgetv] at hA
          omega
        · omega
    have htuples_nodup : inst.tuples.Nodup := by
      rw [htuples_eq]
      exact List.nodup_range.map_on fun u hu v hv heq =>
        hposetTuple_inj u (List.mem_range.mp hu) v (List.mem_range.mp hv) heq
    have hcard_rel : (inst.toRelation hwf).card = n + (m + m) := by
      rw [inst.card_toRelation hwf, inst.length_distinctTuples,
        List.toFinset_card_of_nodup htuples_nodup, htuples_eq]
      simp
    rw [mem_EVPP_traRefAsym_iff, mem_EVPP_iff]
    simp only [htra, true_and, hwf, exists_true_left]
    have hthr : inst.threshold =
        (1 : ℚ) - ((x.m + m : ℕ) : ℚ) / ((inst.toRelation hwf).card : ℚ) := by
      rw [hcard_rel, hinst_eq]
    rw [hthr, g3ErrorWithPreds_le_sub_div_iff (inst.toRelation_nonempty hwf),
      le_maxSatisfyingCard_iff]
    have hpoljak : x ∈ IndependentSet ↔
        (⟨twoSubdivision G, x.m + m⟩ : IndependentSetInstance) ∈ IndependentSet := by
      simpa only [G, m] using (poljak_twoSubdivision_mem_iff G x.m).symm
    rw [hpoljak, mem_IndependentSet_iff_mk]
    let liftTuple : Fin (n + (m + m)) → Tuple inst.toDom := fun v =>
      inst.toTuple hwf (posetTupleOfVertex n E v.1)
        (by rw [htuples_eq]; exact List.mem_map.mpr ⟨v.1, List.mem_range.mpr v.2, rfl⟩)
    have hlift_inj : Function.Injective liftTuple := by
      intro u v huv
      have h := inst.toTuple_inj hwf _ _ huv
      exact Fin.ext (hposetTuple_inj u.1 u.2 v.1 v.2 h)
    have hlift_mem : ∀ v : Fin (n + (m + m)), liftTuple v ∈ inst.toRelation hwf := fun v =>
      (inst.mem_toRelation_iff hwf).mpr ⟨posetTupleOfVertex n E v.1,
        by rw [htuples_eq]; exact List.mem_map.mpr ⟨v.1, List.mem_range.mpr v.2, rfl⟩, rfl⟩
    have hlift_surj : ∀ u ∈ inst.toRelation hwf, ∃ v : Fin (n + (m + m)), liftTuple v = u := by
      intro u hu
      rcases (inst.mem_toRelation_iff hwf).mp hu with ⟨t, ht, rfl⟩
      rw [htuples_eq, List.mem_map] at ht
      rcases ht with ⟨v, hv, rfl⟩
      exact ⟨⟨v, List.mem_range.mp hv⟩, rfl⟩
    have hpreds_eq : inst.preds = [posetPairPred n, eqPredOnRange n] := by rw [hinst_eq]
    have hB_pred : inst.preds[(⟨0, by rw [hplen]; omega⟩ : Fin inst.preds.length)] =
        posetPairPred n := by
      have h0 : ([posetPairPred n, eqPredOnRange n])[0] = posetPairPred n := rfl
      simpa only [Fin.getElem_fin, hpreds_eq] using h0
    have hA_pred : inst.preds[(⟨1, by rw [hplen]; omega⟩ : Fin inst.preds.length)] =
        eqPredOnRange n := by
      have h1 : ([posetPairPred n, eqPredOnRange n])[1] = eqPredOnRange n := rfl
      simpa only [Fin.getElem_fin, hpreds_eq] using h1
    have hlhs_eq : inst.lhs = [0] := by rw [hinst_eq]
    have hrhs_val : inst.rhs = 1 := by rw [hinst_eq]
    have hrhs_eq : (inst.toFD hwf).rhs = ⟨1, by rw [hplen]; omega⟩ := by
      rw [inst.toFD_rhs hwf]
      exact Fin.ext hrhs_val
    have hce_iff : ∀ u v : Fin (n + (m + m)),
        IsCounterexample inst.toPreds (inst.toFD hwf) (liftTuple u) (liftTuple v) ↔
          (posetPairPred n).Rel ((posetTupleOfVertex n E u.1).getD 0 0)
            ((posetTupleOfVertex n E v.1).getD 0 0) ∧
          (posetTupleOfVertex n E u.1).getD 1 0 ≠ (posetTupleOfVertex n E v.1).getD 1 0 := by
      intro u v
      rw [isCounterexample_iff]
      have hA_lt : (posetTupleOfVertex n E u.1).getD 1 0 < n := by
        have hdom := (liftTuple u (inst.toFD hwf).rhs).2
        rw [EVPPInstance.toTuple_val, hrhs_eq] at hdom
        rw [hA_pred, eqPredOnRange_dom, List.mem_range] at hdom
        exact hdom
      have hlhs_simp : (∀ B ∈ (inst.toFD hwf).lhs,
          inst.toPreds B (liftTuple u B) (liftTuple v B)) ↔
            (posetPairPred n).Rel ((posetTupleOfVertex n E u.1).getD 0 0)
              ((posetTupleOfVertex n E v.1).getD 0 0) := by
        constructor
        · intro hall
          have h0mem : (⟨0, by rw [hplen]; omega⟩ : Fin inst.preds.length) ∈
              (inst.toFD hwf).lhs := by
            rw [inst.mem_toFD_lhs_iff hwf, hlhs_eq]; simp
          have h0 := hall _ h0mem
          rw [EVPPInstance.toPreds_iff, EVPPInstance.toTuple_val, EVPPInstance.toTuple_val] at h0
          simpa only [hB_pred] using h0
        · intro hrel B hB
          have hB0 : B.1 = 0 := by
            have := (inst.mem_toFD_lhs_iff hwf B).mp hB
            rw [hlhs_eq, List.mem_singleton] at this
            exact this
          have hBeq : B = ⟨0, by rw [hplen]; omega⟩ := Fin.ext hB0
          rw [hBeq, EVPPInstance.toPreds_iff, EVPPInstance.toTuple_val, EVPPInstance.toTuple_val]
          simpa only [hB_pred] using hrel
      have hrhs_simp : inst.toPreds (inst.toFD hwf).rhs
            (liftTuple u (inst.toFD hwf).rhs) (liftTuple v (inst.toFD hwf).rhs) ↔
          (posetTupleOfVertex n E u.1).getD 1 0 = (posetTupleOfVertex n E v.1).getD 1 0 := by
        rw [EVPPInstance.toPreds_iff, EVPPInstance.toTuple_val, EVPPInstance.toTuple_val, hrhs_eq]
        simp only [hA_pred, eqPredOnRange_rel_iff, hA_lt, true_and]
      rw [hlhs_simp, hrhs_simp]
    have hconflict_iff : ∀ u v : Fin (n + (m + m)),
        (IsCounterexample inst.toPreds (inst.toFD hwf) (liftTuple u) (liftTuple v) ∨
          IsCounterexample inst.toPreds (inst.toFD hwf) (liftTuple v) (liftTuple u)) ↔
        (twoSubdivision G).toSimpleGraph.Adj u.1 v.1 := fun u v => by
      rw [hce_iff u v, hce_iff v u]
      exact posetTuple_conflict_iff G u.2 v.2
    constructor
    · rintro ⟨s, hsr, hsat, hcard⟩
      classical
      let I : Finset (Fin (n + (m + m))) := Finset.univ.filter fun v => liftTuple v ∈ s
      have hs_eq : I.map ⟨liftTuple, hlift_inj⟩ = s := by
        ext u
        simp only [I, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨v, hv, rfl⟩; exact hv
        · intro hu
          obtain ⟨v, rfl⟩ := hlift_surj u (hsr hu)
          exact ⟨v, hu, rfl⟩
      have hIcard : x.m + m ≤ I.card := by
        have := congrArg Finset.card hs_eq
        rw [Finset.card_map] at this
        omega
      let S₂ : Finset ℕ := I.map ⟨Fin.val, Fin.val_injective⟩
      have hS₂card : x.m + m ≤ S₂.card := by rwa [Finset.card_map]
      obtain ⟨S₂', hS₂'S₂, hS₂'card⟩ := Finset.exists_subset_card_eq hS₂card
      refine ⟨S₂', ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_map.mp (hS₂'S₂ hw) with ⟨v, _, rfl⟩
        simp only [twoSubdivision, List.mem_range]
        change v.1 < n + (m + m)
        exact v.2
      · rw [SimpleGraph.isNIndepSet_iff]
        refine ⟨?_, hS₂'card⟩
        intro a ha b hb _ hadj
        rcases Finset.mem_map.mp (hS₂'S₂ ha) with ⟨u, hu, rfl⟩
        rcases Finset.mem_map.mp (hS₂'S₂ hb) with ⟨v, hv, rfl⟩
        have hu_s : liftTuple u ∈ s := (Finset.mem_filter.mp hu).2
        have hv_s : liftTuple v ∈ s := (Finset.mem_filter.mp hv).2
        rcases (hconflict_iff u v).mpr hadj with hce | hce
        · exact (isCounterexample_iff.mp hce).2
            ((satisfiesWithPreds_iff.mp hsat) _ hu_s _ hv_s (isCounterexample_iff.mp hce).1)
        · exact (isCounterexample_iff.mp hce).2
            ((satisfiesWithPreds_iff.mp hsat) _ hv_s _ hu_s (isCounterexample_iff.mp hce).1)
    · rintro ⟨S₂, hS₂V, hS₂⟩
      rw [SimpleGraph.isNIndepSet_iff] at hS₂
      classical
      let I : Finset (Fin (n + (m + m))) := Finset.univ.filter fun v => v.1 ∈ S₂
      have hIcard : I.card = S₂.card := by
        have hmap : I.map ⟨Fin.val, Fin.val_injective⟩ = S₂ := by
          ext w
          simp only [I, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨v, hv, rfl⟩; exact hv
          · intro hw
            have hlt : w < n + (m + m) := by
              have := hS₂V w hw
              simpa only [twoSubdivision, List.mem_range] using this
            exact ⟨⟨w, hlt⟩, hw, rfl⟩
        rw [← hmap, Finset.card_map]
      refine ⟨I.map ⟨liftTuple, hlift_inj⟩, ?_, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_map.mp hu with ⟨v, _, rfl⟩
        exact hlift_mem v
      · rw [satisfiesWithPreds_iff]
        intro a ha b hb hlhs
        rcases Finset.mem_map.mp ha with ⟨u, hu, rfl⟩
        rcases Finset.mem_map.mp hb with ⟨v, hv, rfl⟩
        by_contra hrhs
        have hce : IsCounterexample inst.toPreds (inst.toFD hwf) (liftTuple u) (liftTuple v) :=
          isCounterexample_iff.mpr ⟨hlhs, hrhs⟩
        have hadj : (twoSubdivision G).toSimpleGraph.Adj u.1 v.1 :=
          (hconflict_iff u v).mp (Or.inl hce)
        exact hS₂.1 (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 hadj.ne hadj
      · rw [Finset.card_map, hIcard, hS₂.2]

@[fun_prop]
theorem computableInPolyTime_indepSetToPosetEVPP :
    ComputableInPolyTime indepSetToPosetEVPP encIndependentSetInstance encEVPPInstance := by
  have hn : ComputableInPolyTime
      (fun x : IndependentSetInstance => x.graph.distinctVertices.length)
      encIndependentSetInstance encUnary := by fun_prop
  have hE : ComputableInPolyTime
      (fun x : IndependentSetInstance => canonicalEdges x.graph)
      encIndependentSetInstance (encList (encPair encNat encNat)) := by fun_prop
  have hm : ComputableInPolyTime
      (fun x : IndependentSetInstance => (canonicalEdges x.graph).length)
      encIndependentSetInstance encUnary := by fun_prop
  have hcond1 : ComputableInPolyTime
      (fun x : IndependentSetInstance => x.graph.distinctVertices.isEmpty)
      encIndependentSetInstance encBool := by fun_prop
  have hcond2 : ComputableInPolyTime
      (fun x : IndependentSetInstance => decide (x.m = 0))
      encIndependentSetInstance encBool :=
    ComputableInPolyTime.decide_eq' (encB := encNat) (by fun_prop) (ComputableInPolyTime.const 0)
  have hthen : ComputableInPolyTime
      (fun x : IndependentSetInstance => if decide (x.m = 0) then posetYesInst else posetNoInst)
      encIndependentSetInstance encEVPPInstance :=
    hcond2.ite (ComputableInPolyTime.const posetYesInst) (ComputableInPolyTime.const posetNoInst)
  have hpreds : ComputableInPolyTime
      (fun x : IndependentSetInstance =>
        [posetPairPred x.graph.distinctVertices.length,
          eqPredOnRange x.graph.distinctVertices.length])
      encIndependentSetInstance (encList encFinPredicate) :=
    ComputableInPolyTime.cons' (computableInPolyTime_posetPairPred.comp hn)
      (ComputableInPolyTime.cons' (computableInPolyTime_eqPredOnRange.comp hn)
        (ComputableInPolyTime.const []))
  have htuples1 : ComputableInPolyTime
      (fun x : IndependentSetInstance =>
        (List.range x.graph.distinctVertices.length).map fun i =>
          [i * x.graph.distinctVertices.length + i, i])
      encIndependentSetInstance (encList (encList encNat)) := by
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    have hi : ComputableInPolyTime (fun p : IndependentSetInstance × ℕ => p.2)
        (encPair encIndependentSetInstance encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    have hnb : ComputableInPolyTime
        (fun p : IndependentSetInstance × ℕ => p.1.graph.distinctVertices.length)
        (encPair encIndependentSetInstance encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (hn.comp (ComputableInPolyTime.fst _ _))
    have hdiag := ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hi hnb) hi
    exact ComputableInPolyTime.cons' hdiag
      (ComputableInPolyTime.cons' hi (ComputableInPolyTime.const []))
  have htuples2 : ComputableInPolyTime
      (fun x : IndependentSetInstance =>
        (canonicalEdges x.graph).flatMap fun e =>
          [[e.1 * x.graph.distinctVertices.length + e.2, e.2],
            [e.1 * x.graph.distinctVertices.length + e.2, e.1]])
      encIndependentSetInstance (encList (encList encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput
      (f := fun (x : IndependentSetInstance) (e : ℕ × ℕ) =>
        [[e.1 * x.graph.distinctVertices.length + e.2, e.2],
          [e.1 * x.graph.distinctVertices.length + e.2, e.1]]) hE ?_
    have hnb : ComputableInPolyTime
        (fun p : IndependentSetInstance × (ℕ × ℕ) => p.1.graph.distinctVertices.length)
        (encPair encIndependentSetInstance (encPair encNat encNat)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (hn.comp (ComputableInPolyTime.fst _ _))
    have he1 : ComputableInPolyTime
        (fun p : IndependentSetInstance × (ℕ × ℕ) => p.2.1)
        (encPair encIndependentSetInstance (encPair encNat encNat)) encNat :=
      (ComputableInPolyTime.snd _ _).fst'
    have he2 : ComputableInPolyTime
        (fun p : IndependentSetInstance × (ℕ × ℕ) => p.2.2)
        (encPair encIndependentSetInstance (encPair encNat encNat)) encNat :=
      (ComputableInPolyTime.snd _ _).snd'
    have hcode := ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' he1 hnb) he2
    have ht1 : ComputableInPolyTime
        (fun p : IndependentSetInstance × (ℕ × ℕ) =>
          [p.2.1 * p.1.graph.distinctVertices.length + p.2.2, p.2.2])
        (encPair encIndependentSetInstance (encPair encNat encNat)) (encList encNat) :=
      ComputableInPolyTime.cons' hcode
        (ComputableInPolyTime.cons' he2 (ComputableInPolyTime.const []))
    have ht2 : ComputableInPolyTime
        (fun p : IndependentSetInstance × (ℕ × ℕ) =>
          [p.2.1 * p.1.graph.distinctVertices.length + p.2.2, p.2.1])
        (encPair encIndependentSetInstance (encPair encNat encNat)) (encList encNat) :=
      ComputableInPolyTime.cons' hcode
        (ComputableInPolyTime.cons' he1 (ComputableInPolyTime.const []))
    exact ComputableInPolyTime.cons' ht1
      (ComputableInPolyTime.cons' ht2 (ComputableInPolyTime.const []))
  have htuples := ComputableInPolyTime.listAppend' htuples1 htuples2
  have hnum : ComputableInPolyTime
      (fun x : IndependentSetInstance => ((x.m + (canonicalEdges x.graph).length : ℕ) : ℚ))
      encIndependentSetInstance encRat :=
    ComputableInPolyTime.rat_natCast.comp
      (ComputableInPolyTime.binary_add'
        (encIndependentSetInstance_m_polyTime ComputableInPolyTime.id')
        (ComputableInPolyTime.unary_to_binary.comp hm))
  have hden : ComputableInPolyTime
      (fun x : IndependentSetInstance =>
        ((x.graph.distinctVertices.length +
          ((canonicalEdges x.graph).length + (canonicalEdges x.graph).length) : ℕ) : ℚ))
      encIndependentSetInstance encRat :=
    ComputableInPolyTime.rat_natCast.comp
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.unary_add' hm hm)))
  have hthr : ComputableInPolyTime
      (fun x : IndependentSetInstance =>
        (1 : ℚ) - ((x.m + (canonicalEdges x.graph).length : ℕ) : ℚ) /
          ((x.graph.distinctVertices.length +
            ((canonicalEdges x.graph).length + (canonicalEdges x.graph).length) : ℕ) : ℚ))
      encIndependentSetInstance encRat :=
    ComputableInPolyTime.rat_sub' (ComputableInPolyTime.const (1 : ℚ))
      (ComputableInPolyTime.rat_div' hnum hden)
  have helse := encEVPPInstance_mk_polyTime hpreds htuples
    (ComputableInPolyTime.const [0]) (ComputableInPolyTime.const 1) hthr
  exact (hcond1.ite hthen helse).of_enc_eq fun _ => rfl

/-- Polynomial-time reduction from `IndependentSet` to `EVPP_traRefAsym`. -/
theorem polyTimeReducible_IndependentSet_EVPP_traRefAsym :
    PolyTimeReducible encIndependentSetInstance encEVPPInstance IndependentSet EVPP_traRefAsym :=
  ⟨indepSetToPosetEVPP, computableInPolyTime_indepSetToPosetEVPP,
    fun x => (indepSetToPosetEVPP_mem_iff x).symm⟩

/-- **Theorem 3** (`thm:vpp-sym`, `main.tex:688-691`): `EVPP` is `NP`-complete even when every
attribute predicate is transitive (`tra`), reflexive (`ref`), and antisymmetric (`asym`), i.e., a
partial order. -/
theorem EVPP_traRefAsym_npComplete :
    NPComplete encEVPPInstance EVPP_traRefAsym :=
  ⟨EVPP_traRefAsym_mem_NP,
    IndependentSet_npHard.trans polyTimeReducible_IndependentSet_EVPP_traRefAsym⟩

/-- **Corollary 1** (`cor:ods`, `main.tex:754-756`): `EVPP` is `NP`-complete for ordered functional
dependencies (partial-order predicates on every attribute, Ng 2001). -/
theorem EVPP_orderedFD_npComplete :
    NPComplete encEVPPInstance EVPP_orderedFD := by
  simpa only [EVPP_orderedFD_eq_traRefAsym] using EVPP_traRefAsym_npComplete

end Papers.arxiv_2306_09006
