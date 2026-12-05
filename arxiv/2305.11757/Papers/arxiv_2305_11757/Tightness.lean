module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athmakoori Prashant, S. Francis Raj, M.
   Gokulnath, "Linear $\chi$-binding functions for $\{P_3\cup P_2, gem\}$-free graphs",
   arXiv:2305.11757, https://arxiv.org/abs/2305.11757v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11757.Defs
public import PaperLib.NumberTheory.PseudoCographsPolar.Cograph
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring

/-!
# Tightness Examples, Complete Expansions (Section 4), and Lemma 3.3(iv) Counterexample

This module formalizes Section 4 (`p2p3gem_13.tex:392-417`) of Athmakoori Prashant, S. Francis Raj,
and M. Gokulnath, *"Linear $\chi$-binding functions for $\{P_3\cup P_2, gem\}$-free graphs"*
(`arXiv:2305.11757v1`), together with the counterexample justifying the $\ell \ge 3$ repair of
Lemma 3.3(iv) (`p2p3gem_13.tex:219`):

1. **Tightness of $f(\omega) = 2\omega$ at $\omega = 2$** (`p2p3gem_13.tex:400, 402`):
   The canonical 11-vertex Grötzsch graph $\mu(C_5)$ (`SimpleGraph.grotzschGraph` from
   `PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring`) is
   $\{P_3 \cup P_2, \text{diamond}\}$-free (hence $\{P_3 \cup P_2, \text{gem}\}$-free) with
   $\omega(\mu(C_5)) = 2$ and $\chi(\mu(C_5)) = 4 = 2\omega(\mu(C_5))$.
2. **Tightness of $f(\omega) = 2\omega$ at $\omega = 3$** (`p2p3gem_13.tex:401-402`):
   The 27-vertex complement of the Schläfli graph (`complementSchlafliGraph`) is $\{P_3 \cup P_2,
   \text{diamond}\}$-free (hence $\{P_3 \cup P_2, \text{gem}\}$-free) with $\omega(G) = 3$ and
   $\chi(G) = 6 = 2\omega(G)$.
3. **Graph expansions and complete expansion $\mathbb{K}[C_5](m, m, m, m, m)$**
   (`p2p3gem_13.tex:404-417`):
   - `graphExpansion`, `completeExpansion`, and `completeExpansionC5`.
   - For every $m \ge 1$, $G = \mathbb{K}[C_5](m, m, m, m, m)$ satisfies $\omega(G) = 2m$,
     $\alpha(G) = 2$, is $\{P_3 \cup P_2, \text{gem}\}$-free, and has
     $\chi(G) = \lceil 5\omega(G)/4 \rceil$.
   - Consequently, every $\chi$-binding function $f$ for $\{P_3 \cup P_2, \text{gem}\}$-free
     graphs satisfies $f(\omega) \ge \lceil 5\omega/4 \rceil$ for all even $\omega = 2m \ge 2$,
     and the class of $\{P_3 \cup P_2, \text{gem}\}$-free graphs admits no special linear
     $\chi$-binding function $\omega + c$.
4. **Counterexample to literal Lemma 3.3(iv) at $\ell = 2$** (`p2p3gem_13.tex:203-206, 219`):
   `lemma_3_3_iv_counterexample` and `not_lemma_3_3_iv_without_three_le` construct an explicit
   maximum clique enumeration on $\mathbb{K}[C_5](2, 2, 2, 2, 2)$ showing that both $C'_{1,3}$ and
   $C'_{1,2}$ are nonempty, proving that the guard $3 \le \ell$ in
   `lemma_3_3_iv_cellCPrime_eq_empty_of_lt` is sharp.
-/

public section

namespace Papers.arxiv_2305_11757

open SimpleGraph

/-! ### 1. The Grötzsch Graph $\mu(C_5)$ (`p2p3gem_13.tex:400, 402`) -/

private theorem cliqueNum_le_of_cliqueFree {V : Type*} {G : SimpleGraph V} {ω : ℕ}
    (h : G.CliqueFree (ω + 1)) : G.cliqueNum ≤ ω := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  by_contra hlt
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (by rw [hs.2]; omega : ω + 1 ≤ s.card)
  exact h t ⟨hs.1.subset (Finset.coe_subset.mpr hts), ht⟩

private theorem grotzschGraph_no_p3_p2 :
    ∀ x₂ x₁ : Fin 11, grotzschGraph.Adj x₁ x₂ →
      ∀ x₃ : Fin 11, (grotzschGraph.Adj x₂ x₃ ∧ x₁ ≠ x₃ ∧ ¬ grotzschGraph.Adj x₁ x₃) →
        ∀ y₁ : Fin 11,
          (¬ grotzschGraph.Adj x₁ y₁ ∧ ¬ grotzschGraph.Adj x₂ y₁ ∧ ¬ grotzschGraph.Adj x₃ y₁) →
          ∀ y₂ : Fin 11,
            ¬ (grotzschGraph.Adj y₁ y₂ ∧ ¬ grotzschGraph.Adj x₁ y₂ ∧
              ¬ grotzschGraph.Adj x₂ y₂ ∧ ¬ grotzschGraph.Adj x₃ y₂) := by decide

/-- The Grötzsch graph $\mu(C_5)$ (`SimpleGraph.grotzschGraph`) is $(P_3 \cup P_2)$-free
(`p2p3gem_13.tex:400`). -/
theorem isP3UnionP2Free_grotzschGraph : IsP3UnionP2Free grotzschGraph := by
  rw [isP3UnionP2Free_iff]
  rintro ⟨f⟩
  have h01 : grotzschGraph.Adj (f (.inl 0)) (f (.inl 1)) :=
    f.map_rel_iff.mpr (by decide)
  have h12 : grotzschGraph.Adj (f (.inl 1)) (f (.inl 2)) :=
    f.map_rel_iff.mpr (by decide)
  have h02_ne : f (.inl 0) ≠ f (.inl 2) :=
    fun h ↦ absurd (f.injective h) (by decide)
  have hn02 : ¬ grotzschGraph.Adj (f (.inl 0)) (f (.inl 2)) :=
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have hy : grotzschGraph.Adj (f (.inr 0)) (f (.inr 1)) :=
    f.map_rel_iff.mpr (by decide)
  have hn0y0 : ¬ grotzschGraph.Adj (f (.inl 0)) (f (.inr 0)) :=
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have hn1y0 : ¬ grotzschGraph.Adj (f (.inl 1)) (f (.inr 0)) :=
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have hn2y0 : ¬ grotzschGraph.Adj (f (.inl 2)) (f (.inr 0)) :=
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have hn0y1 : ¬ grotzschGraph.Adj (f (.inl 0)) (f (.inr 1)) :=
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have hn1y1 : ¬ grotzschGraph.Adj (f (.inl 1)) (f (.inr 1)) :=
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have hn2y1 : ¬ grotzschGraph.Adj (f (.inl 2)) (f (.inr 1)) :=
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  exact grotzschGraph_no_p3_p2 (f (.inl 1)) (f (.inl 0)) h01 (f (.inl 2)) ⟨h12, h02_ne, hn02⟩
    (f (.inr 0)) ⟨hn0y0, hn1y0, hn2y0⟩ (f (.inr 1)) ⟨hy, hn0y1, hn1y1, hn2y1⟩

/-- The Grötzsch graph $\mu(C_5)$ is $\text{diamond}$-free (`p2p3gem_13.tex:400`). -/
theorem isDiamondFree_grotzschGraph : grotzschGraph.IsInducedSubgraphFree diamondGraph := by
  rintro ⟨f⟩
  have h01 : grotzschGraph.Adj (f 0) (f 1) := f.map_rel_iff.mpr (by decide)
  have h12 : grotzschGraph.Adj (f 1) (f 2) := f.map_rel_iff.mpr (by decide)
  have h02 : grotzschGraph.Adj (f 0) (f 2) := f.map_rel_iff.mpr (by decide)
  have hne01 : f 0 ≠ f 1 := h01.ne
  have hne02 : f 0 ≠ f 2 := h02.ne
  have hne12 : f 1 ≠ f 2 := h12.ne
  refine cliqueFree_three_grotzschGraph {f 0, f 1, f 2} ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact h01
    · exact h02
    · exact h01.symm
    · exact absurd rfl hxy
    · exact h12
    · exact h02.symm
    · exact h12.symm
    · exact absurd rfl hxy
  · rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]),
      Finset.card_pair hne12]

/-- The Grötzsch graph $\mu(C_5)$ is $\{P_3 \cup P_2, \text{diamond}\}$-free
(`p2p3gem_13.tex:400`). -/
theorem isP3UnionP2DiamondFree_grotzschGraph : IsP3UnionP2DiamondFree grotzschGraph := by
  rw [isP3UnionP2DiamondFree_iff]
  exact ⟨(isP3UnionP2Free_iff grotzschGraph).mp isP3UnionP2Free_grotzschGraph,
    isDiamondFree_grotzschGraph⟩

/-- The Grötzsch graph $\mu(C_5)$ is $\{P_3 \cup P_2, \text{gem}\}$-free (`p2p3gem_13.tex:402`). -/
theorem isP3UnionP2GemFree_grotzschGraph : IsP3UnionP2GemFree grotzschGraph := by
  exact isP3UnionP2DiamondFree_grotzschGraph.isP3UnionP2GemFree

/-- The clique number of the Grötzsch graph is $\omega(\mu(C_5)) = 2$ (`p2p3gem_13.tex:400`). -/
theorem cliqueNum_grotzschGraph : grotzschGraph.cliqueNum = 2 := by
  apply le_antisymm (cliqueNum_le_of_cliqueFree cliqueFree_three_grotzschGraph)
  have hcl : grotzschGraph.IsNClique 2 ({0, 1} : Finset (Fin 11)) := by decide
  exact hcl.2 ▸ hcl.1.card_le_cliqueNum

private def grotzschColoring4Fun (u : Fin 11) : Fin 4 :=
  if u.1 = 10 then 3
  else if u.1 % 5 = 4 then 2
  else if u.1 % 5 % 2 = 0 then 0
  else 1

private theorem grotzschColoring4Fun_valid :
    ∀ u v : Fin 11, grotzschGraph.Adj u v →
      grotzschColoring4Fun u ≠ grotzschColoring4Fun v := by decide

/-- The Grötzsch graph is $4$-colorable. -/
theorem colorable_four_grotzschGraph : grotzschGraph.Colorable 4 := by
  exact ⟨Coloring.mk grotzschColoring4Fun (fun {u v} h ↦ grotzschColoring4Fun_valid u v h)⟩

/-- The chromatic number of the Grötzsch graph is $\chi(\mu(C_5)) = 4$ (`p2p3gem_13.tex:400`). -/
theorem chromaticNumber_grotzschGraph : grotzschGraph.chromaticNumber = 4 := by
  exact chromaticNumber_eq_iff_colorable_not_colorable.mpr
    ⟨colorable_four_grotzschGraph, not_colorable_three_grotzschGraph⟩

/-- Tightness of the $2\omega$ bound at $\omega = 2$:
$\chi(\mu(C_5)) = 2\omega(\mu(C_5))$ (`p2p3gem_13.tex:400, 402`). -/
theorem chromaticNumber_grotzschGraph_eq_two_mul_cliqueNum :
    grotzschGraph.chromaticNumber = (2 * grotzschGraph.cliqueNum : ℕ) := by
  rw [chromaticNumber_grotzschGraph, cliqueNum_grotzschGraph]
  rfl

/-! ### 2. The Complement of the Schläfli Graph (`p2p3gem_13.tex:401-402`) -/

/-- Enumeration of the 15 2-element subsets $\{i, j\} \subset \{0, 1, 2, 3, 4, 5\}$ ($i < j$)
indexing vertices `12..26` of the complement of the Schläfli graph. -/
@[expose]
def schlafliPair (k : Nat) : Nat × Nat :=
  match k with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (0, 5)
  | 5 => (1, 2) | 6 => (1, 3) | 7 => (1, 4) | 8 => (1, 5)
  | 9 => (2, 3) | 10 => (2, 4) | 11 => (2, 5)
  | 12 => (3, 4) | 13 => (3, 5)
  | _ => (4, 5)

/-- Decidable boolean adjacency relation of the 27-vertex complement of the Schläfli graph on
`Fin 27` (the intersection graph of the 27 lines on a cubic surface, $\mathrm{srg}(27, 10, 1, 5)$):
- `0..5` ($a_0, \dots, a_5$) form an independent set of size 6;
- `6..11` ($b_0, \dots, b_5$) form an independent set of size 6, with $a_i \sim b_j \iff i \neq j$;
- `12..26` ($c_{ij}$ for $0 \le i < j \le 5$) satisfy $a_k \sim c_{ij} \iff k \in \{i, j\}$,
  $b_k \sim c_{ij} \iff k \in \{i, j\}$, and $c_{ij} \sim c_{kl} \iff \{i, j\} \cap \{k, l\} =
  \emptyset$. -/
@[expose]
def complementSchlafliAdjBool (u v : Fin 27) : Bool :=
  if u.1 < 6 then
    if v.1 < 6 then false
    else if v.1 < 12 then u.1 != v.1 - 6
    else
      let p := schlafliPair (v.1 - 12)
      u.1 == p.1 || u.1 == p.2
  else if u.1 < 12 then
    if v.1 < 6 then u.1 - 6 != v.1
    else if v.1 < 12 then false
    else
      let p := schlafliPair (v.1 - 12)
      u.1 - 6 == p.1 || u.1 - 6 == p.2
  else
    let p := schlafliPair (u.1 - 12)
    if v.1 < 6 then v.1 == p.1 || v.1 == p.2
    else if v.1 < 12 then v.1 - 6 == p.1 || v.1 - 6 == p.2
    else
      let q := schlafliPair (v.1 - 12)
      p.1 != q.1 && p.1 != q.2 && p.2 != q.1 && p.2 != q.2

/-- The 27-vertex complement of the Schläfli graph (`p2p3gem_13.tex:401`). -/
@[expose]
def complementSchlafliGraph : SimpleGraph (Fin 27) where
  Adj u v := complementSchlafliAdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

theorem complementSchlafliGraph_adj_def (u v : Fin 27) :
    complementSchlafliGraph.Adj u v ↔ complementSchlafliAdjBool u v = true := by rfl

instance instDecidableRelComplementSchlafliGraphAdj :
    DecidableRel complementSchlafliGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (complementSchlafliAdjBool u v = true))

/-- In the complement of the Schläfli graph ($\lambda = 1$), any two adjacent vertices have at most
one common neighbor. -/
private theorem complementSchlafliGraph_unique_common_neighbor :
    ∀ u v : Fin 27, complementSchlafliGraph.Adj u v →
      ∀ w : Fin 27, (complementSchlafliGraph.Adj u w ∧ complementSchlafliGraph.Adj v w) →
        ∀ z : Fin 27, (complementSchlafliGraph.Adj u z ∧ complementSchlafliGraph.Adj v z) →
          w = z := by decide

/-- The complement of the Schläfli graph is $\text{diamond}$-free (`p2p3gem_13.tex:401`). -/
theorem isDiamondFree_complementSchlafliGraph :
    complementSchlafliGraph.IsInducedSubgraphFree diamondGraph := by
  rintro ⟨f⟩
  have h12 : complementSchlafliGraph.Adj (f 1) (f 2) := f.map_rel_iff.mpr (by decide)
  have h10 : complementSchlafliGraph.Adj (f 1) (f 0) := f.map_rel_iff.mpr (by decide)
  have h20 : complementSchlafliGraph.Adj (f 2) (f 0) := f.map_rel_iff.mpr (by decide)
  have h13 : complementSchlafliGraph.Adj (f 1) (f 3) := f.map_rel_iff.mpr (by decide)
  have h23 : complementSchlafliGraph.Adj (f 2) (f 3) := f.map_rel_iff.mpr (by decide)
  have h03 : f 0 = f 3 :=
    complementSchlafliGraph_unique_common_neighbor (f 1) (f 2) h12 (f 0) ⟨h10, h20⟩
      (f 3) ⟨h13, h23⟩
  exact absurd (f.injective h03) (by decide)

private def schlafliNoP3P2Bool : Bool :=
  (List.finRange 27).all fun y₁ ↦
    (List.finRange 27).all fun y₂ ↦
      !complementSchlafliAdjBool y₁ y₂ ||
      (List.finRange 27).all fun x₂ ↦
        complementSchlafliAdjBool y₁ x₂ || complementSchlafliAdjBool y₂ x₂ ||
        (List.finRange 27).all fun x₁ ↦
          !complementSchlafliAdjBool x₂ x₁ ||
          complementSchlafliAdjBool y₁ x₁ || complementSchlafliAdjBool y₂ x₁ ||
          (List.finRange 27).all fun x₃ ↦
            x₁ == x₃ ||
            !complementSchlafliAdjBool x₂ x₃ ||
            complementSchlafliAdjBool y₁ x₃ || complementSchlafliAdjBool y₂ x₃

private theorem schlafliNoP3P2Bool_eq_true : schlafliNoP3P2Bool = true := by decide

private theorem not_adj_of_schlafliNoP3P2Bool {y₁ y₂ x₂ x₁ x₃ : Fin 27}
    (hy12 : complementSchlafliGraph.Adj y₁ y₂)
    (hnx2y1 : ¬ complementSchlafliGraph.Adj y₁ x₂)
    (hnx2y2 : ¬ complementSchlafliGraph.Adj y₂ x₂)
    (hx21 : complementSchlafliGraph.Adj x₂ x₁)
    (hnx1y1 : ¬ complementSchlafliGraph.Adj y₁ x₁)
    (hnx1y2 : ¬ complementSchlafliGraph.Adj y₂ x₁)
    (hx23 : complementSchlafliGraph.Adj x₂ x₃)
    (hnx3y1 : ¬ complementSchlafliGraph.Adj y₁ x₃)
    (hnx3y2 : ¬ complementSchlafliGraph.Adj y₂ x₃) :
    x₁ = x₃ := by
  have h1 := List.all_eq_true.mp schlafliNoP3P2Bool_eq_true y₁ (List.mem_finRange y₁)
  have h2 := List.all_eq_true.mp h1 y₂ (List.mem_finRange y₂)
  rw [complementSchlafliGraph_adj_def] at hy12 hnx2y1 hnx2y2 hx21 hnx1y1 hnx1y2 hx23 hnx3y1 hnx3y2
  simp only [hy12, Bool.not_true, Bool.false_or, List.all_eq_true] at h2
  have h3 := h2 x₂ (List.mem_finRange x₂)
  simp only [hnx2y1, hnx2y2, Bool.false_or, List.all_eq_true] at h3
  have h4 := h3 x₁ (List.mem_finRange x₁)
  simp only [hx21, Bool.not_true, hnx1y1, hnx1y2, Bool.false_or, List.all_eq_true] at h4
  have h5 := h4 x₃ (List.mem_finRange x₃)
  simp only [hx23, Bool.not_true, hnx3y1, hnx3y2, Bool.or_false] at h5
  exact beq_iff_eq.mp h5

/-- The complement of the Schläfli graph is $(P_3 \cup P_2)$-free (`p2p3gem_13.tex:401`). -/
theorem isP3UnionP2Free_complementSchlafliGraph :
    IsP3UnionP2Free complementSchlafliGraph := by
  rw [isP3UnionP2Free_iff]
  rintro ⟨f⟩
  have h10 : complementSchlafliGraph.Adj (f (.inl 1)) (f (.inl 0)) :=
    f.map_rel_iff.mpr (by decide)
  have h12 : complementSchlafliGraph.Adj (f (.inl 1)) (f (.inl 2)) :=
    f.map_rel_iff.mpr (by decide)
  have h02_ne : f (.inl 0) ≠ f (.inl 2) :=
    fun h ↦ absurd (f.injective h) (by decide)
  have hy : complementSchlafliGraph.Adj (f (.inr 0)) (f (.inr 1)) :=
    f.map_rel_iff.mpr (by decide)
  have hny00 : ¬ complementSchlafliGraph.Adj (f (.inr 0)) (f (.inl 0)) :=
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have hny01 : ¬ complementSchlafliGraph.Adj (f (.inr 0)) (f (.inl 1)) :=
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have hny02 : ¬ complementSchlafliGraph.Adj (f (.inr 0)) (f (.inl 2)) :=
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have hny10 : ¬ complementSchlafliGraph.Adj (f (.inr 1)) (f (.inl 0)) :=
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have hny11 : ¬ complementSchlafliGraph.Adj (f (.inr 1)) (f (.inl 1)) :=
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have hny12 : ¬ complementSchlafliGraph.Adj (f (.inr 1)) (f (.inl 2)) :=
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  exact h02_ne (not_adj_of_schlafliNoP3P2Bool hy hny01 hny11 h10 hny00 hny10 h12 hny02 hny12)

/-- The complement of the Schläfli graph is $\{P_3 \cup P_2, \text{diamond}\}$-free
(`p2p3gem_13.tex:401`). -/
theorem isP3UnionP2DiamondFree_complementSchlafliGraph :
    IsP3UnionP2DiamondFree complementSchlafliGraph := by
  rw [isP3UnionP2DiamondFree_iff]
  exact ⟨(isP3UnionP2Free_iff complementSchlafliGraph).mp isP3UnionP2Free_complementSchlafliGraph,
    isDiamondFree_complementSchlafliGraph⟩

/-- The complement of the Schläfli graph is $\{P_3 \cup P_2, \text{gem}\}$-free
(`p2p3gem_13.tex:402`). -/
theorem isP3UnionP2GemFree_complementSchlafliGraph :
    IsP3UnionP2GemFree complementSchlafliGraph := by
  exact isP3UnionP2DiamondFree_complementSchlafliGraph.isP3UnionP2GemFree

/-- The complement of the Schläfli graph is $K_4$-free (`CliqueFree 4`). -/
theorem cliqueFree_four_complementSchlafliGraph : complementSchlafliGraph.CliqueFree 4 := by
  intro s hs
  obtain ⟨u, v, w, z, huv, huw, huz, hvw, hvz, hwz, rfl⟩ := Finset.card_eq_four.mp hs.2
  have h1 : complementSchlafliGraph.Adj u v := hs.1 (by simp) (by simp) huv
  have h2 : complementSchlafliGraph.Adj u w := hs.1 (by simp) (by simp) huw
  have h3 : complementSchlafliGraph.Adj v w := hs.1 (by simp) (by simp) hvw
  have h4 : complementSchlafliGraph.Adj u z := hs.1 (by simp) (by simp) huz
  have h5 : complementSchlafliGraph.Adj v z := hs.1 (by simp) (by simp) hvz
  exact hwz (complementSchlafliGraph_unique_common_neighbor u v h1 w ⟨h2, h3⟩ z ⟨h4, h5⟩)

/-- The clique number of the complement of the Schläfli graph is $\omega(G) = 3$
(`p2p3gem_13.tex:401`). -/
theorem cliqueNum_complementSchlafliGraph : complementSchlafliGraph.cliqueNum = 3 := by
  apply le_antisymm (cliqueNum_le_of_cliqueFree cliqueFree_four_complementSchlafliGraph)
  have hcl : complementSchlafliGraph.IsNClique 3 ({0, 7, 12} : Finset (Fin 27)) := by decide
  exact hcl.2 ▸ hcl.1.card_le_cliqueNum

private def schlafliColoring6Fun (u : Fin 27) : Fin 6 :=
  match u.1 with
  | 0 | 6 | 17 | 18 | 19 | 20 => 0
  | 1 | 7 | 13 | 21 | 22 | 23 => 1
  | 2 | 8 | 14 | 24 | 25 => 2
  | 3 | 9 | 15 | 26 => 3
  | 4 | 10 | 16 => 4
  | _ => 5

private theorem schlafliColoring6Fun_valid :
    ∀ u v : Fin 27, complementSchlafliGraph.Adj u v →
      schlafliColoring6Fun u ≠ schlafliColoring6Fun v := by decide

/-- The complement of the Schläfli graph is $6$-colorable. -/
theorem colorable_six_complementSchlafliGraph : complementSchlafliGraph.Colorable 6 := by
  exact ⟨Coloring.mk schlafliColoring6Fun (fun {u v} h ↦ schlafliColoring6Fun_valid u v h)⟩

private def pickMinAux :
    (Fin 27 × List (Fin 5)) → List (Fin 27 × List (Fin 5)) →
    List (Fin 27 × List (Fin 5)) →
    (Fin 27 × List (Fin 5)) × List (Fin 27 × List (Fin 5))
  | best, acc, [] => (best, acc)
  | best, acc, p :: ps =>
    if p.2.length < best.2.length then
      pickMinAux p (best :: acc) ps
    else
      pickMinAux best (p :: acc) ps

private theorem pickMinAux_mem {S : List (Fin 27 × List (Fin 5))}
    {best : Fin 27 × List (Fin 5)} {acc ps : List (Fin 27 × List (Fin 5))}
    (hbest : best ∈ S) (hacc : ∀ q ∈ acc, q ∈ S) (hps : ∀ q ∈ ps, q ∈ S) :
    (pickMinAux best acc ps).1 ∈ S ∧ ∀ q ∈ (pickMinAux best acc ps).2, q ∈ S := by
  induction ps generalizing best acc with
  | nil => exact ⟨hbest, hacc⟩
  | cons p ps ih =>
    unfold pickMinAux
    have hp : p ∈ S := hps p List.mem_cons_self
    have hps' : ∀ q ∈ ps, q ∈ S := fun q hq ↦ hps q (List.mem_cons_of_mem p hq)
    split_ifs
    · exact ih hp (fun q hq ↦ by
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hbest
        · exact hacc q hq') hps'
    · exact ih hbest (fun q hq ↦ by
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hp
        · exact hacc q hq') hps'

private def filterStep (v : Fin 27) (col : Fin 5) :
    List (Fin 27 × List (Fin 5)) → Option (List (Fin 27 × List (Fin 5)))
  | [] => some []
  | (u, udom) :: rest =>
    let udom' :=
      if complementSchlafliAdjBool v u then
        udom.filter (· != col)
      else
        udom
    match udom' with
    | [] => none
    | _ :: _ =>
      match filterStep v col rest with
      | none => none
      | some rest' => some ((u, udom') :: rest')

private theorem filterStep_of_coloring (f : Fin 27 → Fin 5)
    (hf : ∀ u v : Fin 27, complementSchlafliGraph.Adj u v → f u ≠ f v)
    (v : Fin 27) (rest : List (Fin 27 × List (Fin 5)))
    (hrest : ∀ q ∈ rest, f q.1 ∈ q.2) :
    ∃ nxt, filterStep v (f v) rest = some nxt ∧ ∀ q ∈ nxt, f q.1 ∈ q.2 := by
  induction rest with
  | nil => exact ⟨[], rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons hd tl ih =>
    rcases hd with ⟨u, udom⟩
    have hfu : f u ∈ udom := hrest (u, udom) List.mem_cons_self
    have htl : ∀ q ∈ tl, f q.1 ∈ q.2 := fun q hq ↦ hrest q (List.mem_cons_of_mem _ hq)
    obtain ⟨nxtTl, hEqTl, hNxtTl⟩ := ih htl
    let udom' := if complementSchlafliAdjBool v u then udom.filter (· != f v) else udom
    have hfu' : f u ∈ udom' := by
      dsimp only [udom']
      split_ifs with hadj
      · rw [List.mem_filter, bne_iff_ne]
        exact ⟨hfu, (hf v u hadj).symm⟩
      · exact hfu
    cases hdom : udom' with
    | nil =>
      rw [hdom] at hfu'
      exact False.elim (List.not_mem_nil hfu')
    | cons c cs =>
      refine ⟨(u, c :: cs) :: nxtTl, ?_, ?_⟩
      · simp only [filterStep, udom', hdom, hEqTl]
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · simpa [hdom] using hfu'
        · exact hNxtTl q hq'

private def solveSchlafliFC : Nat → List (Fin 27 × List (Fin 5)) → Bool
  | 0, _ => true
  | _, [] => true
  | n + 1, p :: ps =>
    let (vDom, rest) := pickMinAux p [] ps
    vDom.2.any fun col ↦
      match filterStep vDom.1 col rest with
      | none => false
      | some nxt => solveSchlafliFC n nxt

private theorem solveSchlafliFC_of_coloring (f : Fin 27 → Fin 5)
    (hf : ∀ u v : Fin 27, complementSchlafliGraph.Adj u v → f u ≠ f v) :
    ∀ (n : Nat) (state : List (Fin 27 × List (Fin 5))),
      (∀ q ∈ state, f q.1 ∈ q.2) →
      solveSchlafliFC n state = true
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | n + 1, p :: ps, hstate => by
    unfold solveSchlafliFC
    have hpick := pickMinAux_mem (S := p :: ps) List.mem_cons_self
      (fun _ h ↦ False.elim (List.not_mem_nil h))
      (fun q hq ↦ List.mem_cons_of_mem p hq)
    have hvDom : f (pickMinAux p [] ps).1.1 ∈ (pickMinAux p [] ps).1.2 :=
      hstate _ hpick.1
    have hrest : ∀ q ∈ (pickMinAux p [] ps).2, f q.1 ∈ q.2 :=
      fun q hq ↦ hstate q (hpick.2 q hq)
    obtain ⟨nxt, hfilter, hnxt⟩ :=
      filterStep_of_coloring f hf (pickMinAux p [] ps).1.1 (pickMinAux p [] ps).2 hrest
    rw [List.any_eq_true]
    refine ⟨f (pickMinAux p [] ps).1.1, hvDom, ?_⟩
    rw [hfilter]
    exact solveSchlafliFC_of_coloring f hf n nxt hnxt

private def initSchlafliRem : List (Fin 27) :=
  [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]

private def initSchlafliDom (c1 : Fin 5) (u : Fin 27) : List (Fin 5) :=
  (List.finRange 5).filter fun col ↦
    !(col == 0 && complementSchlafliAdjBool 0 u) &&
    !(col == 1 && complementSchlafliAdjBool 7 u) &&
    !(col == 2 && complementSchlafliAdjBool 12 u) &&
    !(col == c1 && complementSchlafliAdjBool 1 u)

private def initSchlafliState (c1 : Fin 5) : List (Fin 27 × List (Fin 5)) :=
  initSchlafliRem.map fun u ↦ (u, initSchlafliDom c1 u)

private theorem mem_initSchlafliDom_of_coloring (f : Fin 27 → Fin 5)
    (hf : ∀ u v : Fin 27, complementSchlafliGraph.Adj u v → f u ≠ f v)
    (h0 : f 0 = 0) (h7 : f 7 = 1) (h12 : f 12 = 2) (u : Fin 27) :
    f u ∈ initSchlafliDom (f 1) u := by
  rw [initSchlafliDom, List.mem_filter]
  refine ⟨List.mem_finRange (f u), ?_⟩
  have check_not : ∀ v : Fin 27, ¬ f u = f v ∨ complementSchlafliAdjBool v u = false := by
    intro v
    by_cases hadj : complementSchlafliAdjBool v u = true
    · exact Or.inl (hf v u hadj).symm
    · exact Or.inr (Bool.eq_false_iff.mpr hadj)
  have c0 := check_not 0; rw [h0] at c0
  have c7 := check_not 7; rw [h7] at c7
  have c12 := check_not 12; rw [h12] at c12
  have c1 := check_not 1
  simpa using ⟨⟨⟨c0, c7⟩, c12⟩, c1⟩

private def normColor5 (a b c d x : Fin 5) : Fin 5 :=
  if x == a then 0
  else if x == b then 1
  else if x == c then 2
  else if d != a && d != b then
    if x == d then 3 else 4
  else
    let e := ((List.finRange 5).find? fun y ↦ y != a && y != b && y != c).getD 0
    if x == e then 3 else 4

private theorem normColor5_spec :
    ∀ a b c : Fin 5, (a ≠ b ∧ a ≠ c ∧ b ≠ c) →
      ∀ d : Fin 5, d ≠ c →
        normColor5 a b c d a = 0 ∧
        normColor5 a b c d b = 1 ∧
        normColor5 a b c d c = 2 ∧
        (normColor5 a b c d d = 0 ∨ normColor5 a b c d d = 1 ∨ normColor5 a b c d d = 3) ∧
        ∀ x y : Fin 5, x ≠ y → normColor5 a b c d x ≠ normColor5 a b c d y := by decide

private theorem solveSchlafliFC_zero :
    solveSchlafliFC 23 (initSchlafliState 0) = false := by decide

private theorem solveSchlafliFC_one :
    solveSchlafliFC 23 (initSchlafliState 1) = false := by decide

private theorem solveSchlafliFC_three :
    solveSchlafliFC 23 (initSchlafliState 3) = false := by decide

/-- The complement of the Schläfli graph is not $5$-colorable. -/
theorem not_colorable_five_complementSchlafliGraph :
    ¬ complementSchlafliGraph.Colorable 5 := by
  rintro ⟨c⟩
  have h07 : c 0 ≠ c 7 := c.valid (by decide)
  have h012 : c 0 ≠ c 12 := c.valid (by decide)
  have h712 : c 7 ≠ c 12 := c.valid (by decide)
  have h112 : c 1 ≠ c 12 := c.valid (by decide)
  obtain ⟨h0, h7, h12, h1_cases, hinj⟩ :=
    normColor5_spec (c 0) (c 7) (c 12) ⟨h07, h012, h712⟩ (c 1) h112
  let f : Fin 27 → Fin 5 := fun u ↦ normColor5 (c 0) (c 7) (c 12) (c 1) (c u)
  have hf : ∀ u v : Fin 27, complementSchlafliGraph.Adj u v → f u ≠ f v :=
    fun u v hadj ↦ hinj (c u) (c v) (c.valid hadj)
  have hstate : ∀ q ∈ initSchlafliState (f 1), f q.1 ∈ q.2 := by
    intro q hq
    rw [initSchlafliState, List.mem_map] at hq
    obtain ⟨u, _, rfl⟩ := hq
    exact mem_initSchlafliDom_of_coloring f hf h0 h7 h12 u
  have htrue : solveSchlafliFC 23 (initSchlafliState (f 1)) = true :=
    solveSchlafliFC_of_coloring f hf 23 (initSchlafliState (f 1)) hstate
  rcases h1_cases with h1 | h1 | h1
  · change f 1 = 0 at h1; rw [h1, solveSchlafliFC_zero] at htrue; exact Bool.noConfusion htrue
  · change f 1 = 1 at h1; rw [h1, solveSchlafliFC_one] at htrue; exact Bool.noConfusion htrue
  · change f 1 = 3 at h1; rw [h1, solveSchlafliFC_three] at htrue; exact Bool.noConfusion htrue

/-- The chromatic number of the complement of the Schläfli graph is $\chi(G) = 6$
(`p2p3gem_13.tex:401`). -/
theorem chromaticNumber_complementSchlafliGraph :
    complementSchlafliGraph.chromaticNumber = 6 := by
  exact chromaticNumber_eq_iff_colorable_not_colorable.mpr
    ⟨colorable_six_complementSchlafliGraph, not_colorable_five_complementSchlafliGraph⟩

/-- Tightness of the $2\omega$ bound at $\omega = 3$:
$\chi(G) = 2\omega(G)$ for the complement of the Schläfli graph (`p2p3gem_13.tex:401-402`). -/
theorem chromaticNumber_complementSchlafliGraph_eq_two_mul_cliqueNum :
    complementSchlafliGraph.chromaticNumber =
      (2 * complementSchlafliGraph.cliqueNum : ℕ) := by
  rw [chromaticNumber_complementSchlafliGraph, cliqueNum_complementSchlafliGraph]
  rfl

/-! ### 3. Complete Graph Expansions and $\mathbb{K}[C_5](m, m, m, m, m)$
(`p2p3gem_13.tex:404-417`) -/

/-- The expansion $G(H_1, \dots, H_n)$ of a base graph $G$ by an indexed family of vertex-disjoint
graphs $H$, replacing each vertex $i$ of $G$ by $H_i$ and joining every vertex in $H_i$ with every
vertex in $H_j$ whenever $i$ and $j$ are adjacent in $G$ (`p2p3gem_13.tex:405-412`). -/
@[expose]
def graphExpansion {ι : Type*} (G : SimpleGraph ι) {W : ι → Type*}
    (H : ∀ i, SimpleGraph (W i)) : SimpleGraph (Σ i, W i) :=
  SimpleGraph.sigmaLex G H

theorem graphExpansion_def {ι : Type*} (G : SimpleGraph ι) {W : ι → Type*}
    (H : ∀ i, SimpleGraph (W i)) :
    graphExpansion G H = SimpleGraph.sigmaLex G H := by rfl

@[simp]
theorem graphExpansion_adj {ι : Type*} {G : SimpleGraph ι} {W : ι → Type*}
    {H : ∀ i, SimpleGraph (W i)} {x y : Σ i, W i} :
    (graphExpansion G H).Adj x y ↔
      G.Adj x.1 y.1 ∨ ∃ h : x.1 = y.1, (H y.1).Adj (h ▸ x.2) y.2 := by rfl

/-- The complete expansion $\mathbb{K}[G](m_1, \dots, m_n)$ of a graph $G$, obtained by replacing
each vertex $i$ of $G$ with a complete graph $K_{m_i}$ on `Fin (m i)` (`p2p3gem_13.tex:414`). -/
@[expose]
def completeExpansion {ι : Type*} (G : SimpleGraph ι) (m : ι → ℕ) :
    SimpleGraph (Σ i, Fin (m i)) :=
  graphExpansion G (fun i ↦ (⊤ : SimpleGraph (Fin (m i))))

theorem completeExpansion_def {ι : Type*} (G : SimpleGraph ι) (m : ι → ℕ) :
    completeExpansion G m = graphExpansion G (fun i ↦ (⊤ : SimpleGraph (Fin (m i)))) := by rfl

@[simp]
theorem completeExpansion_adj {ι : Type*} {G : SimpleGraph ι} {m : ι → ℕ}
    {x y : Σ i, Fin (m i)} :
    (completeExpansion G m).Adj x y ↔ G.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ x ≠ y) := by
  rcases x with ⟨i, u⟩
  rcases y with ⟨j, v⟩
  by_cases hij : i = j
  · subst hij
    simp [completeExpansion, graphExpansion, Sigma.mk.injEq]
  · simp [completeExpansion, graphExpansion, sigmaLex_adj, hij]

theorem not_completeExpansion_adj_iff {ι : Type*} {G : SimpleGraph ι} {m : ι → ℕ}
    {x y : Σ i, Fin (m i)} (hxy : x ≠ y) :
    ¬ (completeExpansion G m).Adj x y ↔ x.1 ≠ y.1 ∧ ¬ G.Adj x.1 y.1 := by
  rw [completeExpansion_adj]
  tauto

/-- The uniform complete expansion $\mathbb{K}[C_5](m, m, m, m, m)$ of the 5-cycle $C_5$
(`p2p3gem_13.tex:415`). -/
@[expose]
def completeExpansionC5 (m : ℕ) : SimpleGraph (Σ _ : Fin 5, Fin m) :=
  completeExpansion (cycleGraph 5) (fun _ ↦ m)

theorem completeExpansionC5_def (m : ℕ) :
    completeExpansionC5 m = completeExpansion (cycleGraph 5) (fun _ ↦ m) := by rfl

@[simp]
theorem completeExpansionC5_adj {m : ℕ} {x y : Σ _ : Fin 5, Fin m} :
    (completeExpansionC5 m).Adj x y ↔ (cycleGraph 5).Adj x.1 y.1 ∨ (x.1 = y.1 ∧ x ≠ y) := by
  exact completeExpansion_adj

private theorem cycleGraph5_no_three_indep :
    ∀ a b c : Fin 5, (a ≠ b ∧ a ≠ c ∧ b ≠ c) →
      ¬ (¬ (cycleGraph 5).Adj a b ∧ ¬ (cycleGraph 5).Adj a c ∧
        ¬ (cycleGraph 5).Adj b c) := by decide

private theorem cycleGraph5_no_triangle :
    ∀ a b c : Fin 5, (a ≠ b ∧ a ≠ c ∧ b ≠ c) →
      ¬ ((cycleGraph 5).Adj a b ∧ (cycleGraph 5).Adj a c ∧
        (cycleGraph 5).Adj b c) := by decide

private theorem completeExpansionC5_no_three_indep {m : ℕ}
    {x y z : Σ _ : Fin 5, Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hnxy : ¬ (completeExpansionC5 m).Adj x y)
    (hnxz : ¬ (completeExpansionC5 m).Adj x z)
    (hnyz : ¬ (completeExpansionC5 m).Adj y z) : False := by
  rw [completeExpansionC5_def, not_completeExpansion_adj_iff hxy] at hnxy
  rw [completeExpansionC5_def, not_completeExpansion_adj_iff hxz] at hnxz
  rw [completeExpansionC5_def, not_completeExpansion_adj_iff hyz] at hnyz
  exact cycleGraph5_no_three_indep x.1 y.1 z.1 ⟨hnxy.1, hnxz.1, hnyz.1⟩
    ⟨hnxy.2, hnxz.2, hnyz.2⟩

/-- Every independent set in $\mathbb{K}[C_5](m, m, m, m, m)$ has cardinality at most $2$. -/
theorem card_le_two_of_isIndepSet_completeExpansionC5 {m : ℕ}
    {s : Finset (Σ _ : Fin 5, Fin m)} (hs : (completeExpansionC5 m).IsIndepSet (s : Set _)) :
    s.card ≤ 2 := by
  by_contra hlt
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ s.card)
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht
  have hx : x ∈ s := hts (by simp)
  have hy : y ∈ s := hts (by simp)
  have hz : z ∈ s := hts (by simp)
  exact completeExpansionC5_no_three_indep hxy hxz hyz
    (hs hx hy hxy) (hs hx hz hxz) (hs hy hz hyz)

/-- For every $m \ge 1$, the independence number of $\mathbb{K}[C_5](m, m, m, m, m)$ is
$\alpha(G) = 2$ (`p2p3gem_13.tex:416`). -/
theorem indepNum_completeExpansionC5 {m : ℕ} (hm : 1 ≤ m) :
    (completeExpansionC5 m).indepNum = 2 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (completeExpansionC5 m).exists_isNIndepSet_indepNum
    exact hs.2 ▸ card_le_two_of_isIndepSet_completeExpansionC5 hs.1
  · let u : Σ _ : Fin 5, Fin m := ⟨0, ⟨0, hm⟩⟩
    let v : Σ _ : Fin 5, Fin m := ⟨2, ⟨0, hm⟩⟩
    have h02_ne : (0 : Fin 5) ≠ 2 := by decide
    have h02_nadj : ¬ (cycleGraph 5).Adj 0 2 := by decide
    have huv : u ≠ v := fun h ↦ h02_ne (congrArg Sigma.fst h)
    have hind : (completeExpansionC5 m).IsIndepSet ({u, v} : Set (Σ _ : Fin 5, Fin m)) := by
      intro a ha b hb hab
      have hnot : ¬ (completeExpansionC5 m).Adj u v := by
        rw [completeExpansionC5_adj]
        rintro (hadj | ⟨hEq, _⟩)
        · exact h02_nadj hadj
        · exact h02_ne hEq
      rcases Set.mem_insert_iff.mp ha with rfl | ha' <;>
        rcases Set.mem_insert_iff.mp hb with rfl | hb'
      · exact absurd rfl hab
      · rw [Set.mem_singleton_iff.mp hb']; exact hnot
      · rw [Set.mem_singleton_iff.mp ha']; exact fun h ↦ hnot h.symm
      · rw [Set.mem_singleton_iff.mp ha', Set.mem_singleton_iff.mp hb'] at hab
        exact absurd rfl hab
    have hle := (show (completeExpansionC5 m).IsIndepSet (({u, v} : Finset _) : Set _) by
      simpa using hind).card_le_indepNum
    rwa [Finset.card_pair huv] at hle

/-- The complete expansion $\mathbb{K}[C_5](m, m, m, m, m)$ is $(P_3 \cup P_2)$-free for every $m$
(`p2p3gem_13.tex:416`). -/
theorem isP3UnionP2Free_completeExpansionC5 (m : ℕ) :
    IsP3UnionP2Free (completeExpansionC5 m) := by
  rw [isP3UnionP2Free_iff]
  rintro ⟨f⟩
  have hxy : f (.inl 0) ≠ f (.inl 2) := fun h ↦ absurd (f.injective h) (by decide)
  have hxz : f (.inl 0) ≠ f (.inr 0) := fun h ↦ absurd (f.injective h) (by decide)
  have hyz : f (.inl 2) ≠ f (.inr 0) := fun h ↦ absurd (f.injective h) (by decide)
  have hnxy : ¬ (completeExpansionC5 m).Adj (f (.inl 0)) (f (.inl 2)) :=
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have hnxz : ¬ (completeExpansionC5 m).Adj (f (.inl 0)) (f (.inr 0)) :=
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have hnyz : ¬ (completeExpansionC5 m).Adj (f (.inl 2)) (f (.inr 0)) :=
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  exact completeExpansionC5_no_three_indep hxy hxz hyz hnxy hnxz hnyz

private theorem cycleGraph5_no_gem_proj :
    ∀ u₀ a₁ a₂ a₃ : Fin 5,
      (a₁ ≠ a₃ ∧ ¬ (cycleGraph 5).Adj a₁ a₃ ∧
       (a₁ = a₂ ∨ (cycleGraph 5).Adj a₁ a₂) ∧
       (a₂ = a₃ ∨ (cycleGraph 5).Adj a₂ a₃)) →
      ∀ a₄ : Fin 5,
        (a₁ ≠ a₄ ∧ ¬ (cycleGraph 5).Adj a₁ a₄ ∧
         a₂ ≠ a₄ ∧ ¬ (cycleGraph 5).Adj a₂ a₄ ∧
         (a₃ = a₄ ∨ (cycleGraph 5).Adj a₃ a₄)) →
        ¬ ((u₀ = a₁ ∨ (cycleGraph 5).Adj u₀ a₁) ∧
           (u₀ = a₂ ∨ (cycleGraph 5).Adj u₀ a₂) ∧
           (u₀ = a₃ ∨ (cycleGraph 5).Adj u₀ a₃) ∧
           (u₀ = a₄ ∨ (cycleGraph 5).Adj u₀ a₄)) := by decide

private theorem fst_eq_or_cycleGraph5_adj_of_completeExpansionC5_adj {m : ℕ}
    {x y : Σ _ : Fin 5, Fin m} (h : (completeExpansionC5 m).Adj x y) :
    x.1 = y.1 ∨ (cycleGraph 5).Adj x.1 y.1 := by
  rw [completeExpansionC5_adj] at h
  rcases h with hadj | ⟨hEq, _⟩
  · exact Or.inr hadj
  · exact Or.inl hEq

/-- The complete expansion $\mathbb{K}[C_5](m, m, m, m, m)$ is $\text{gem}$-free for every $m$
(`p2p3gem_13.tex:416`). -/
theorem isGemFree_completeExpansionC5 (m : ℕ) :
    IsGemFree (completeExpansionC5 m) := by
  rw [isGemFree_iff]
  rintro ⟨f⟩
  let u := f (.inl 0)
  let x₁ := f (.inr 0)
  let x₂ := f (.inr 1)
  let x₃ := f (.inr 2)
  let x₄ := f (.inr 3)
  have h13_ne : x₁ ≠ x₃ := fun h ↦ absurd (f.injective h) (by decide)
  have h14_ne : x₁ ≠ x₄ := fun h ↦ absurd (f.injective h) (by decide)
  have h24_ne : x₂ ≠ x₄ := fun h ↦ absurd (f.injective h) (by decide)
  have hn13 : ¬ (completeExpansionC5 m).Adj x₁ x₃ :=
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have hn14 : ¬ (completeExpansionC5 m).Adj x₁ x₄ :=
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have hn24 : ¬ (completeExpansionC5 m).Adj x₂ x₄ :=
    fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  rw [completeExpansionC5_def, not_completeExpansion_adj_iff h13_ne] at hn13
  rw [completeExpansionC5_def, not_completeExpansion_adj_iff h14_ne] at hn14
  rw [completeExpansionC5_def, not_completeExpansion_adj_iff h24_ne] at hn24
  have h12 := fst_eq_or_cycleGraph5_adj_of_completeExpansionC5_adj
    (f.map_rel_iff.mpr (by decide) : (completeExpansionC5 m).Adj x₁ x₂)
  have h23 := fst_eq_or_cycleGraph5_adj_of_completeExpansionC5_adj
    (f.map_rel_iff.mpr (by decide) : (completeExpansionC5 m).Adj x₂ x₃)
  have h34 := fst_eq_or_cycleGraph5_adj_of_completeExpansionC5_adj
    (f.map_rel_iff.mpr (by decide) : (completeExpansionC5 m).Adj x₃ x₄)
  have hu1 := fst_eq_or_cycleGraph5_adj_of_completeExpansionC5_adj
    (f.map_rel_iff.mpr (by decide) : (completeExpansionC5 m).Adj u x₁)
  have hu2 := fst_eq_or_cycleGraph5_adj_of_completeExpansionC5_adj
    (f.map_rel_iff.mpr (by decide) : (completeExpansionC5 m).Adj u x₂)
  have hu3 := fst_eq_or_cycleGraph5_adj_of_completeExpansionC5_adj
    (f.map_rel_iff.mpr (by decide) : (completeExpansionC5 m).Adj u x₃)
  have hu4 := fst_eq_or_cycleGraph5_adj_of_completeExpansionC5_adj
    (f.map_rel_iff.mpr (by decide) : (completeExpansionC5 m).Adj u x₄)
  exact cycleGraph5_no_gem_proj u.1 x₁.1 x₂.1 x₃.1 ⟨hn13.1, hn13.2, h12, h23⟩
    x₄.1 ⟨hn14.1, hn14.2, hn24.1, hn24.2, h34⟩ ⟨hu1, hu2, hu3, hu4⟩

/-- The complete expansion $\mathbb{K}[C_5](m, m, m, m, m)$ is $\{P_3 \cup P_2, \text{gem}\}$-free
for every $m$ (`p2p3gem_13.tex:416`). -/
theorem isP3UnionP2GemFree_completeExpansionC5 (m : ℕ) :
    IsP3UnionP2GemFree (completeExpansionC5 m) := by
  rw [isP3UnionP2GemFree_iff]
  exact ⟨(isP3UnionP2Free_iff _).mp (isP3UnionP2Free_completeExpansionC5 m),
    (isGemFree_iff _).mp (isGemFree_completeExpansionC5 m)⟩

/-- Every clique in $\mathbb{K}[C_5](m, m, m, m, m)$ has cardinality at most $2m$. -/
theorem card_le_two_mul_of_isClique_completeExpansionC5 {m : ℕ}
    {s : Finset (Σ _ : Fin 5, Fin m)} (hs : (completeExpansionC5 m).IsClique (s : Set _)) :
    s.card ≤ 2 * m := by
  let F : Finset (Fin 5) := s.image Sigma.fst
  let fiber (i : Fin 5) : Finset (Σ _ : Fin 5, Fin m) :=
    (Finset.univ : Finset (Fin m)).map (Function.Embedding.sigmaMk i)
  have hF_clique : (cycleGraph 5).IsClique (F : Set (Fin 5)) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_image] at ha hb
    obtain ⟨x, hxs, rfl⟩ := ha
    obtain ⟨y, hys, rfl⟩ := hb
    have hxy : x ≠ y := fun h ↦ hab (congrArg Sigma.fst h)
    have hadj := hs hxs hys hxy
    rw [completeExpansionC5_adj] at hadj
    rcases hadj with h | ⟨hEq, _⟩
    · exact h
    · exact absurd hEq hab
  have hF_card : F.card ≤ 2 := by
    by_contra hlt
    obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ F.card)
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht
    have ha : a ∈ F := hts (by simp)
    have hb : b ∈ F := hts (by simp)
    have hc : c ∈ F := hts (by simp)
    exact cycleGraph5_no_triangle a b c ⟨hab, hac, hbc⟩
      ⟨hF_clique ha hb hab, hF_clique ha hc hac, hF_clique hb hc hbc⟩
  have hsub : s ⊆ F.biUnion fiber := by
    intro x hxs
    rw [Finset.mem_biUnion]
    refine ⟨x.1, Finset.mem_image_of_mem Sigma.fst hxs, ?_⟩
    rw [Finset.mem_map]
    exact ⟨x.2, Finset.mem_univ _, rfl⟩
  calc s.card
      ≤ (F.biUnion fiber).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ F, (fiber i).card := Finset.card_biUnion_le
    _ = F.card * m := by simp [fiber, Finset.card_map]
    _ ≤ 2 * m := Nat.mul_le_mul_right m hF_card

/-- For every $m \ge 1$, the clique number of $\mathbb{K}[C_5](m, m, m, m, m)$ is
$\omega(G) = 2m$ (`p2p3gem_13.tex:415`). -/
theorem cliqueNum_completeExpansionC5 {m : ℕ} (hm : 1 ≤ m) :
    (completeExpansionC5 m).cliqueNum = 2 * m := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (completeExpansionC5 m).exists_isNClique_cliqueNum
    exact hs.2 ▸ card_le_two_mul_of_isClique_completeExpansionC5 hs.1
  · let K0 : Finset (Σ _ : Fin 5, Fin m) :=
      (Finset.univ : Finset (Fin m)).map (Function.Embedding.sigmaMk 0)
    let K1 : Finset (Σ _ : Fin 5, Fin m) :=
      (Finset.univ : Finset (Fin m)).map (Function.Embedding.sigmaMk 1)
    have h01_ne : (0 : Fin 5) ≠ 1 := by decide
    have h01_adj : (cycleGraph 5).Adj 0 1 := by decide
    have h10_adj : (cycleGraph 5).Adj 1 0 := by decide
    have hdisj : Disjoint K0 K1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      rw [Finset.mem_map] at hx0 hx1
      obtain ⟨u, _, rfl⟩ := hx0
      obtain ⟨v, _, hEq⟩ := hx1
      exact h01_ne (congrArg Sigma.fst hEq).symm
    have hcl : (completeExpansionC5 m).IsClique ((K0 ∪ K1 : Finset _) : Set _) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_union, Finset.mem_map, Finset.mem_map] at hx hy
      rw [completeExpansionC5_adj]
      rcases hx with ⟨u, _, rfl⟩ | ⟨u, _, rfl⟩ <;>
        rcases hy with ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩
      · exact Or.inr ⟨rfl, hxy⟩
      · exact Or.inl h01_adj
      · exact Or.inl h10_adj
      · exact Or.inr ⟨rfl, hxy⟩
    have hcard : (K0 ∪ K1).card = 2 * m := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
        Finset.card_univ, Fintype.card_fin, two_mul]
    exact hcard ▸ hcl.card_le_cliqueNum

private def c5Offset (i : Fin 5) (r : Fin 2) : Fin 5 :=
  if r = 0 then
    match i.1 with
    | 0 | 2 => 0
    | 1 | 3 => 1
    | _ => 2
  else
    match i.1 with
    | 2 => 2
    | 0 | 3 => 3
    | _ => 4

private theorem c5Offset_spec :
    ∀ (i₁ i₂ : Fin 5) (r₁ r₂ : Fin 2),
      c5Offset i₁ r₁ = c5Offset i₂ r₂ →
      (i₁ = i₂ ∧ r₁ = r₂) ∨ (i₁ ≠ i₂ ∧ ¬ (cycleGraph 5).Adj i₁ i₂) := by decide

private def c5ColorNat {m : ℕ} (x : Σ _ : Fin 5, Fin m) : ℕ :=
  5 * (x.2.1 / 2) + (c5Offset x.1 ⟨x.2.1 % 2, Nat.mod_lt _ (by decide)⟩).1

private theorem c5ColorNat_lt {m : ℕ} (x : Σ _ : Fin 5, Fin m) :
    c5ColorNat x < (5 * (2 * m) + 3) / 4 := by
  rcases x with ⟨i, ⟨j, hj⟩⟩
  dsimp only [c5ColorNat]
  have hmod : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have hr : (⟨j % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := Fin.ext h0
    have hoff : (c5Offset i ⟨j % 2, Nat.mod_lt _ (by decide)⟩).1 ≤ 2 := by
      rw [hr]; revert i; decide
    omega
  · have hr : (⟨j % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 := Fin.ext h1
    have hoff : (c5Offset i ⟨j % 2, Nat.mod_lt _ (by decide)⟩).1 ≤ 4 := by
      rw [hr]; revert i; decide
    omega

/-- Explicit proper coloring of $\mathbb{K}[C_5](m, m, m, m, m)$ with
$\lceil 5(2m)/4 \rceil = (5 \cdot (2m) + 3) / 4$ colors (`p2p3gem_13.tex:416`). -/
theorem colorable_completeExpansionC5 (m : ℕ) :
    (completeExpansionC5 m).Colorable ((5 * (2 * m) + 3) / 4) := by
  refine ⟨Coloring.mk (fun x ↦ ⟨c5ColorNat x, c5ColorNat_lt x⟩) ?_⟩
  intro x y hadj hEq
  have hNat : c5ColorNat x = c5ColorNat y := congrArg Fin.val hEq
  dsimp only [c5ColorNat] at hNat
  have hlt1 : (c5Offset x.1 ⟨x.2.1 % 2, Nat.mod_lt _ (by decide)⟩).1 < 5 := (c5Offset _ _).2
  have hlt2 : (c5Offset y.1 ⟨y.2.1 % 2, Nat.mod_lt _ (by decide)⟩).1 < 5 := (c5Offset _ _).2
  have hdiv : x.2.1 / 2 = y.2.1 / 2 := by omega
  have hoff_val :
      (c5Offset x.1 ⟨x.2.1 % 2, Nat.mod_lt _ (by decide)⟩).1 =
        (c5Offset y.1 ⟨y.2.1 % 2, Nat.mod_lt _ (by decide)⟩).1 := by omega
  have hoff :
      c5Offset x.1 ⟨x.2.1 % 2, Nat.mod_lt _ (by decide)⟩ =
        c5Offset y.1 ⟨y.2.1 % 2, Nat.mod_lt _ (by decide)⟩ := Fin.ext hoff_val
  rcases c5Offset_spec x.1 y.1 _ _ hoff with ⟨hi, hr⟩ | ⟨hne, hnadj⟩
  · have hmod : x.2.1 % 2 = y.2.1 % 2 := congrArg Fin.val hr
    have hj : x.2 = y.2 := Fin.ext (by omega)
    have hxy : x = y := Sigma.ext hi (by simpa [hi] using hj)
    exact (completeExpansionC5 m).loopless.irrefl x (hxy ▸ hadj)
  · rw [completeExpansionC5_adj] at hadj
    rcases hadj with h | ⟨hEqFst, _⟩
    · exact hnadj h
    · exact hne hEqFst

/-- Every proper $n$-coloring of $\mathbb{K}[C_5](m, m, m, m, m)$ requires
$n \ge \lceil 5(2m)/4 \rceil$ colors (`p2p3gem_13.tex:416`). -/
theorem le_of_colorable_completeExpansionC5 {m n : ℕ}
    (hc : (completeExpansionC5 m).Colorable n) :
    (5 * (2 * m) + 3) / 4 ≤ n := by
  obtain ⟨c⟩ := hc
  have hfiber : ∀ col : Fin n,
      ((Finset.univ : Finset (Σ _ : Fin 5, Fin m)).filter (fun x ↦ c x = col)).card ≤ 2 := by
    intro col
    apply card_le_two_of_isIndepSet_completeExpansionC5
    intro x hx y hy _ hadj
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    exact c.valid hadj (hx.2.trans hy.2.symm)
  have hsum : 5 * m ≤ n * 2 := by
    calc 5 * m
        = (Finset.univ : Finset (Σ _ : Fin 5, Fin m)).card := by
          simp [Finset.card_univ, Fintype.card_sigma]
      _ = ∑ col : Fin n,
            ((Finset.univ : Finset (Σ _ : Fin 5, Fin m)).filter (fun x ↦ c x = col)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext x; simp
          · intro a _ b _ hab
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro x hxa hxb
            rw [Finset.mem_filter] at hxa hxb
            exact hab (hxa.2.symm.trans hxb.2)
      _ ≤ ∑ _col : Fin n, 2 := Finset.sum_le_sum (fun col _ ↦ hfiber col)
      _ = n * 2 := by simp
  omega

/-- For every $m \ge 1$, the chromatic number of $\mathbb{K}[C_5](m, m, m, m, m)$ is
$\chi(G) = \lceil 5(2m)/4 \rceil = \lceil 5\omega(G)/4 \rceil$
(Fouquet et al. 1995 `\cite{fouquet1995graphs}`, `p2p3gem_13.tex:416`). -/
theorem chromaticNumber_completeExpansionC5 {m : ℕ} (hm : 1 ≤ m) :
    (completeExpansionC5 m).chromaticNumber = ((5 * (2 * m) + 3) / 4 : ℕ) := by
  have hpos : 1 ≤ (5 * (2 * m) + 3) / 4 := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hpos
  rw [hk]
  apply chromaticNumber_eq_iff_colorable_not_colorable.mpr
  refine ⟨hk ▸ colorable_completeExpansionC5 m, fun hcol ↦ ?_⟩
  have hle := le_of_colorable_completeExpansionC5 hcol
  omega

/-- For every $m \ge 1$, the chromatic number and clique number of
$G = \mathbb{K}[C_5](m, m, m, m, m)$ satisfy
$\chi(G) = \lceil 5\omega(G)/4 \rceil$ (`p2p3gem_13.tex:416`). -/
theorem chromaticNumber_completeExpansionC5_eq_ceil_five_mul_cliqueNum_div_four
    {m : ℕ} (hm : 1 ≤ m) :
    (completeExpansionC5 m).chromaticNumber =
      ((5 * (completeExpansionC5 m).cliqueNum + 3) / 4 : ℕ) := by
  rw [chromaticNumber_completeExpansionC5 hm, cliqueNum_completeExpansionC5 hm]

/-- Lower bound $f^*(\omega) \ge \lceil 5\omega/4 \rceil$: for every $\chi$-binding function `f`
of the class of $\{P_3 \cup P_2, \text{gem}\}$-free graphs and every $m \ge 1$, the graph
$G = \mathbb{K}[C_5](m, m, m, m, m)$ satisfies $\omega(G) = 2m$ and
$\lceil 5\omega(G)/4 \rceil \le f(\omega(G))$ (`p2p3gem_13.tex:396, 416`). -/
theorem chiBound_ge_five_mul_cliqueNum_div_four {f : ℕ → ℕ}
    (hf : IsChiBoundedClassWith (FreePairGraphClass p3UnionP2Graph gemGraph) f)
    {m : ℕ} (hm : 1 ≤ m) :
    (5 * (completeExpansionC5 m).cliqueNum + 3) / 4 ≤
      f (completeExpansionC5 m).cliqueNum := by
  rw [isChiBoundedClassWith_def] at hf
  have hfree := isP3UnionP2GemFree_completeExpansionC5 m
  rw [isP3UnionP2GemFree_iff] at hfree
  have hmem : FreePairGraphClass p3UnionP2Graph gemGraph (completeExpansionC5 m) :=
    (freePairGraphClass_apply p3UnionP2Graph gemGraph (completeExpansionC5 m)).mpr hfree
  have hle := hf (Σ _ : Fin 5, Fin m) (completeExpansionC5 m) hmem
  rw [chromaticNumber_completeExpansionC5_eq_ceil_five_mul_cliqueNum_div_four hm] at hle
  exact Nat.cast_le.mp hle

/-- The class of $\{P_3 \cup P_2, \text{gem}\}$-free graphs cannot admit a special linear
$\chi$-binding function $f(x) = x + c$ (`p2p3gem_13.tex:396, 416`). -/
theorem not_exists_isSpecialLinearChiBound_p3UnionP2Graph_gemGraph :
    ¬ ∃ f : ℕ → ℕ, IsSpecialLinearChiBound f ∧
      IsChiBoundedClassWith (FreePairGraphClass p3UnionP2Graph gemGraph) f := by
  rintro ⟨f, hlin, hchi⟩
  rw [isSpecialLinearChiBound_iff] at hlin
  obtain ⟨c, hc⟩ := hlin
  have hm : 1 ≤ 2 * c + 1 := by omega
  have hle := chiBound_ge_five_mul_cliqueNum_div_four hchi hm
  rw [cliqueNum_completeExpansionC5 hm, hc] at hle
  omega

/-! ### 4. Counterexample to Literal Lemma 3.3(iv) at $\ell = 2$ (`p2p3gem_13.tex:219`) -/

private def counterexampleCliqueEnum : ℕ → Σ _ : Fin 5, Fin 2
  | 1 => ⟨0, 0⟩
  | 2 => ⟨1, 0⟩
  | 3 => ⟨0, 1⟩
  | 4 => ⟨1, 1⟩
  | _ => ⟨0, 0⟩

private theorem counterexampleCliqueEnum_isMaxCliqueEnum :
    IsMaxCliqueEnum (completeExpansionC5 2) counterexampleCliqueEnum := by
  rw [isMaxCliqueEnum_def]
  have hω : (completeExpansionC5 2).cliqueNum = 4 := cliqueNum_completeExpansionC5 (by omega)
  intro i j hi1 hij hjω
  rw [hω] at hjω
  have hi_cases : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj_cases : j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hi_cases with rfl | rfl | rfl <;> rcases hj_cases with rfl | rfl | rfl <;>
    (try omega) <;>
    rw [completeExpansionC5_adj] <;>
    dsimp only [counterexampleCliqueEnum]
  · left; decide
  · right; exact ⟨rfl, by decide⟩
  · left; decide
  · left; decide
  · right; exact ⟨rfl, by decide⟩
  · left; decide

private theorem bag2_mem_cellC_one_three (k : Fin 2) :
    (⟨2, k⟩ : Σ _ : Fin 5, Fin 2) ∈
      cellC (completeExpansionC5 2) counterexampleCliqueEnum 1 3 := by
  have hω : (completeExpansionC5 2).cliqueNum = 4 := cliqueNum_completeExpansionC5 (by omega)
  rw [mem_cellC_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hω]; omega
  · rw [mem_cliqueSet_iff]
    rintro ⟨i, ⟨hi1, hi2⟩, hEq⟩
    rw [hω] at hi2
    have hi_cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hi_cases with rfl | rfl | rfl | rfl <;>
      simp [counterexampleCliqueEnum] at hEq
  · rw [completeExpansionC5_adj]
    rintro (h | ⟨h, _⟩) <;>
      (dsimp only [counterexampleCliqueEnum] at h; exact absurd h (by decide))
  · rw [completeExpansionC5_adj]
    rintro (h | ⟨h, _⟩) <;>
      (dsimp only [counterexampleCliqueEnum] at h; exact absurd h (by decide))
  · intro m hm1 hm3 hne1 hne3
    have hm2 : m = 2 := by omega
    subst hm2
    rw [completeExpansionC5_adj]
    left
    dsimp only [counterexampleCliqueEnum]
    decide

private theorem bag3_mem_cellC_one_two (k : Fin 2) :
    (⟨3, k⟩ : Σ _ : Fin 5, Fin 2) ∈
      cellC (completeExpansionC5 2) counterexampleCliqueEnum 1 2 := by
  have hω : (completeExpansionC5 2).cliqueNum = 4 := cliqueNum_completeExpansionC5 (by omega)
  rw [mem_cellC_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hω]; omega
  · rw [mem_cliqueSet_iff]
    rintro ⟨i, ⟨hi1, hi2⟩, hEq⟩
    rw [hω] at hi2
    have hi_cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hi_cases with rfl | rfl | rfl | rfl <;>
      simp [counterexampleCliqueEnum] at hEq
  · rw [completeExpansionC5_adj]
    rintro (h | ⟨h, _⟩) <;>
      (dsimp only [counterexampleCliqueEnum] at h; exact absurd h (by decide))
  · rw [completeExpansionC5_adj]
    rintro (h | ⟨h, _⟩) <;>
      (dsimp only [counterexampleCliqueEnum] at h; exact absurd h (by decide))
  · intro m hm1 hm2 hne1 hne2; omega

/-- **Counterexample to literal Lemma 3.3(iv) without $3 \le \ell$** (`p2p3gem_13.tex:203-206, 219`,
`arXiv:2305.11757v1`): on the $\{P_3 \cup P_2, \text{gem}\}$-free graph
$G = \mathbb{K}[C_5](2, 2, 2, 2, 2)$ ($\omega(G) = 4 \ge 3$) with maximum clique enumeration
$v_1 = \langle 0, 0 \rangle, v_2 = \langle 1, 0 \rangle, v_3 = \langle 0, 1 \rangle,
v_4 = \langle 1, 1 \rangle$, the indices $(1, 3), (1, 2) \in L$ satisfy $j = 3 \ge 3$ and
$\ell = 2 < j$, yet both $C'_{1,3}$ and $C'_{1,2}$ are nonempty (containing bags $2$ and $3$,
respectively). This justifies the sharp hypothesis `(hℓ3 : 3 ≤ ℓ)` in
`lemma_3_3_iv_cellCPrime_eq_empty_of_lt` (see `README.md`, `## Formalization Notes`). -/
theorem lemma_3_3_iv_counterexample :
    ∃ v : ℕ → (Σ _ : Fin 5, Fin 2),
      IsP3UnionP2GemFree (completeExpansionC5 2) ∧
      IsMaxCliqueEnum (completeExpansionC5 2) v ∧
      3 ≤ (completeExpansionC5 2).cliqueNum ∧
      (1, 3) ∈ indexSetL (completeExpansionC5 2) ∧
      (1, 2) ∈ indexSetL (completeExpansionC5 2) ∧
      (cellCPrime (completeExpansionC5 2) v 1 3).Nonempty ∧
      (cellCPrime (completeExpansionC5 2) v 1 2).Nonempty := by
  have hω : (completeExpansionC5 2).cliqueNum = 4 := cliqueNum_completeExpansionC5 (by omega)
  refine ⟨counterexampleCliqueEnum, isP3UnionP2GemFree_completeExpansionC5 2,
    counterexampleCliqueEnum_isMaxCliqueEnum, by omega, ?_, ?_, ?_, ?_⟩
  · rw [mem_indexSetL_iff, hω]; omega
  · rw [mem_indexSetL_iff, hω]; omega
  · refine ⟨⟨2, 0⟩, mem_cellCPrime_iff.mpr
      ⟨bag2_mem_cellC_one_three 0, ⟨2, 1⟩, bag2_mem_cellC_one_three 1, ?_⟩⟩
    rw [completeExpansionC5_adj]; right; exact ⟨rfl, by decide⟩
  · refine ⟨⟨3, 0⟩, mem_cellCPrime_iff.mpr
      ⟨bag3_mem_cellC_one_two 0, ⟨3, 1⟩, bag3_mem_cellC_one_two 1, ?_⟩⟩
    rw [completeExpansionC5_adj]; right; exact ⟨rfl, by decide⟩

/-- Direct refutation of the literal unguarded statement of Lemma 3.3(iv) (`p2p3gem_13.tex:219`,
`arXiv:2305.11757v1`) omitting the condition $3 \le \ell$. -/
theorem not_lemma_3_3_iv_without_three_le :
    ¬ ∀ (V : Type) [Finite V] (G : SimpleGraph V) (v : ℕ → V),
        IsP3UnionP2GemFree G → IsMaxCliqueEnum G v → 3 ≤ G.cliqueNum →
        ∀ i j ℓ : ℕ, (i, j) ∈ indexSetL G → (i, ℓ) ∈ indexSetL G → 3 ≤ j → ℓ < j →
          (cellCPrime G v i j).Nonempty → cellCPrime G v i ℓ = ∅ := by
  intro h
  obtain ⟨v, hfree, hv, hω3, h13, h12, hne13, hne12⟩ := lemma_3_3_iv_counterexample
  have hempty := h (Σ _ : Fin 5, Fin 2) (completeExpansionC5 2) v hfree hv hω3
    1 3 2 h13 h12 (by omega) (by omega) hne13
  exact hne12.ne_empty hempty

end Papers.arxiv_2305_11757
