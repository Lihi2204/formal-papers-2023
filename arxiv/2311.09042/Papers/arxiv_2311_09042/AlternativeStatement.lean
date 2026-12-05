module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Čada, Michitaka Furuya, Kenji Kimura,
   Kenta Ozeki, Christopher Purcell, Takamasa Yashima, "A necessary and sufficient condition for
   the existence of a properly coloured $f$-factor in an edge-coloured graph", arXiv:2311.09042,
   https://arxiv.org/abs/2311.09042. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09042.MainTheorem

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Alternative Split-Twin Statement of Theorem 1 and Section 2.3 Counterexample

Formalizes Section 2.3 ("Alternative Statement") of Čada, Furuya, Kimura, Ozeki, Purcell, and
Yashima (`arXiv:2311.09042`): the paper's literal $c$-split and twinning construction
$G_{\mathcal{S}}$ (`paperSplitGraph`) and odd-component count $h(\mathcal{S})$ (`paperOddCount`),
a concrete counterexample to the literal inequality in Theorem 3, the corrected split-twin
construction $G_{\mathcal{S}}^*$ (`splitTwinGraph`) and odd-component count $h^*(\mathcal{S})$
(`splitTwinOddCount`), the exact equality relating $\mathrm{odd}(G_f^c - X_{\mathcal{S}})$ to
$h^*(\mathcal{S})$, and the sharp corrected characterization
(`hasProperlyColoredFFactor_iff_forall_splitTwin`).

## Main declarations

- `Papers.arxiv_2311_09042.PaletteSystem.tVerts`,
  `Papers.arxiv_2311_09042.PaletteSystem.wVerts`,
  `Papers.arxiv_2311_09042.activeColors`,
  `Papers.arxiv_2311_09042.card_paletteSystem_toSet`: vertex supports $T = \bigsqcup_A T^A$ and
  $W = \bigsqcup_A W^A$, effective deleted colour set $A \cap E^c(v)$ at each vertex, and the exact
  cardinality formula for $|X_{\mathcal{S}}|$.
- `Papers.arxiv_2311_09042.PaperSplitVert`, `Papers.arxiv_2311_09042.paperSplitGraph`,
  `Papers.arxiv_2311_09042.paperOddCount`,
  `Papers.arxiv_2311_09042.theorem3_paper_formula_counterexample`: the paper's literal graph
  $G_{\mathcal{S}}$ (`main.tex:659-665`) and a concrete rainbow $K_3$ counterexample showing that
  Theorem 3 as written fails when $V \setminus (S \cup T \cup W)$ is nonempty.
- `Papers.arxiv_2311_09042.SplitTwinVert`, `Papers.arxiv_2311_09042.splitTwinGraph`,
  `Papers.arxiv_2311_09042.splitTwinOddCount`: the corrected split-twin graph $G_{\mathcal{S}}^*$
  accounting for unretained vertices $v \notin S \cup T \cup W$, the $f(v) = d^c(v)$ $c$-split case
  ($T_v = \emptyset$), effective deleted colour sets $A \cap E^c(v)$, and isolated $T_v$ when
  $E^c(v) \subseteq A$ for $v \in W^A$.
- `Papers.arxiv_2311_09042.oddCompCount_paletteSystem_eq_splitTwinOddCount`,
  `Papers.arxiv_2311_09042.hasProperlyColoredFFactor_iff_forall_splitTwin`: exact identity
  $\mathrm{odd}(G_f^c - X_{\mathcal{S}}) = h^*(\mathcal{S}) + \sum_{v \in S} (d^c(v) - f(v))$
  and the sharp repaired characterization of properly coloured $f$-factors.

## Source correspondence

- Section 2.3 (`Alternative Statement`, `main.tex:643-720`).

## Formalization Notes

- In `main.tex:659-665` and `main.tex:675-685` (Theorem 3), operations are performed only on
  $S \cup T \cup W$, leaving $y \notin S \cup T \cup W$ as single vertices; for a rainbow $K_3$ with
  $f \equiv 2$ and $\mathcal{S} = (\emptyset, \emptyset, \emptyset)$, `(G, c)` has a `pc-2-factor`
  yet $h(\mathcal{S}) = 1 > 0$. Moreover, $f(v) = d^c(v)$ leaves $T_v = \emptyset$ (requiring
  $c$-splitting rather than contraction/twinning), `|A|` in `main.tex:664, 682, 696` must be
  `|A ∩ E^c(v)|`, and $v \in W^A$ with $E^c(v) \subseteq A$ leaves $d^c(v) - f(v)$ isolated
  vertices in $T_v$.
-/

public section

namespace Papers.arxiv_2311_09042

open SimpleGraph Finset Function

/-! ### Section 1: Palette System Supports, Effective Colour Sets, and $|X_{\mathcal{S}}|$ -/

section PaletteSupports

variable {V κ : Type*}

/-- The vertex support $T = \bigcup_{A \in \mathcal{C}_0} T^A \subseteq V(G)$ of a palette
system. -/
noncomputable def PaletteSystem.tVerts [Fintype V] {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} {f : V → ℕ} (𝒮 : PaletteSystem G c f) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ ∃ A, v ∈ 𝒮.TPart A

/-- The vertex support $W = \bigcup_{A \in \mathcal{C}_1} W^A \subseteq V(G)$ of a palette
system. -/
noncomputable def PaletteSystem.wVerts [Fintype V] {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} {f : V → ℕ} (𝒮 : PaletteSystem G c f) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ ∃ A, v ∈ 𝒮.WPart A

/-- Membership characterization for `PaletteSystem.tVerts`. -/
@[simp]
theorem PaletteSystem.mem_tVerts_iff [Fintype V] {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} {f : V → ℕ} (𝒮 : PaletteSystem G c f) (v : V) :
    v ∈ 𝒮.tVerts ↔ ∃ A, v ∈ 𝒮.TPart A := by
  classical
  simp [PaletteSystem.tVerts]

/-- Membership characterization for `PaletteSystem.wVerts`. -/
@[simp]
theorem PaletteSystem.mem_wVerts_iff [Fintype V] {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} {f : V → ℕ} (𝒮 : PaletteSystem G c f) (v : V) :
    v ∈ 𝒮.wVerts ↔ ∃ A, v ∈ 𝒮.WPart A := by
  classical
  simp [PaletteSystem.wVerts]

/-- `𝒮.S` is disjoint from `𝒮.tVerts`. -/
theorem PaletteSystem.disjoint_S_tVerts [Fintype V] {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} {f : V → ℕ} (𝒮 : PaletteSystem G c f) :
    Disjoint 𝒮.S 𝒮.tVerts := by
  rw [Finset.disjoint_left]
  intro v hvS hvT
  obtain ⟨A, hvA⟩ := (𝒮.mem_tVerts_iff v).mp hvT
  exact Finset.disjoint_left.mp (𝒮.disjoint_S_TPart A) hvS hvA

/-- `𝒮.S` is disjoint from `𝒮.wVerts`. -/
theorem PaletteSystem.disjoint_S_wVerts [Fintype V] {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} {f : V → ℕ} (𝒮 : PaletteSystem G c f) :
    Disjoint 𝒮.S 𝒮.wVerts := by
  rw [Finset.disjoint_left]
  intro v hvS hvW
  obtain ⟨A, hvA⟩ := (𝒮.mem_wVerts_iff v).mp hvW
  exact Finset.disjoint_left.mp (𝒮.disjoint_S_WPart A) hvS hvA

/-- `𝒮.tVerts` is disjoint from `𝒮.wVerts`. -/
theorem PaletteSystem.disjoint_tVerts_wVerts [Fintype V] {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} {f : V → ℕ} (𝒮 : PaletteSystem G c f) :
    Disjoint 𝒮.tVerts 𝒮.wVerts := by
  rw [Finset.disjoint_left]
  intro v hvT hvW
  obtain ⟨A, hvA⟩ := (𝒮.mem_tVerts_iff v).mp hvT
  obtain ⟨B, hvB⟩ := (𝒮.mem_wVerts_iff v).mp hvW
  exact Finset.disjoint_left.mp (𝒮.disjoint_TPart_WPart A B) hvA hvB

private lemma tPart_eq_of_mem [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f) {v : V} {A B : Finset κ}
    (hA : v ∈ 𝒮.TPart A) (hB : v ∈ 𝒮.TPart B) : A = B := by
  by_contra hne
  have hAc : A ∈ cZero κ (maxTarget f) := by
    by_contra hnot; rw [𝒮.TPart_eq_empty_of_notMem A hnot] at hA; exact Finset.notMem_empty v hA
  have hBc : B ∈ cZero κ (maxTarget f) := by
    by_contra hnot; rw [𝒮.TPart_eq_empty_of_notMem B hnot] at hB; exact Finset.notMem_empty v hB
  exact Finset.disjoint_left.mp (𝒮.pairwiseDisjoint_TPart hAc hBc hne) hA hB

private lemma wPart_eq_of_mem [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f) {v : V} {A B : Finset κ}
    (hA : v ∈ 𝒮.WPart A) (hB : v ∈ 𝒮.WPart B) : A = B := by
  by_contra hne
  have hAc : A ∈ cOne κ (maxTarget f) := by
    by_contra hnot; rw [𝒮.WPart_eq_empty_of_notMem A hnot] at hA; exact Finset.notMem_empty v hA
  have hBc : B ∈ cOne κ (maxTarget f) := by
    by_contra hnot; rw [𝒮.WPart_eq_empty_of_notMem B hnot] at hB; exact Finset.notMem_empty v hB
  exact Finset.disjoint_left.mp (𝒮.pairwiseDisjoint_WPart hAc hBc hne) hA hB

/-- The effective deleted colour set $A \cap E^c(v)$ at vertex `v` for a palette system `𝒮`
(empty when `v ∉ 𝒮.tVerts ∪ 𝒮.wVerts`). -/
noncomputable def activeColors [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling κ)
    (f : V → ℕ) (𝒮 : PaletteSystem G c f) (v : V) : Finset κ :=
  @Finset.filter _ (· ∈ colorNeighborhood G c v) (Classical.decPred _)
    (@dite _ (∃ A, v ∈ 𝒮.TPart A) (Classical.propDecidable _) (fun hT ↦ hT.choose)
      (fun _ ↦ @dite _ (∃ A, v ∈ 𝒮.WPart A) (Classical.propDecidable _)
        (fun hW ↦ hW.choose) (fun _ ↦ ∅)))

/-- Characterization of `activeColors` when `v ∈ 𝒮.TPart A`. -/
theorem mem_activeColors_iff_of_tPart [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} {𝒮 : PaletteSystem G c f} {v : V} {A : Finset κ} (hv : v ∈ 𝒮.TPart A)
    (k : κ) :
    k ∈ activeColors G c f 𝒮 v ↔ k ∈ A ∧ k ∈ colorNeighborhood G c v := by
  classical
  have hT : ∃ B, v ∈ 𝒮.TPart B := ⟨A, hv⟩
  have hch : hT.choose = A := tPart_eq_of_mem 𝒮 hT.choose_spec hv
  rw [activeColors, dite_eq_left hT, hch, Finset.mem_filter]

/-- Characterization of `activeColors` when `v ∈ 𝒮.WPart A`. -/
theorem mem_activeColors_iff_of_wPart [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} {𝒮 : PaletteSystem G c f} {v : V} {A : Finset κ} (hv : v ∈ 𝒮.WPart A)
    (k : κ) :
    k ∈ activeColors G c f 𝒮 v ↔ k ∈ A ∧ k ∈ colorNeighborhood G c v := by
  classical
  have hnotT : ¬ ∃ B, v ∈ 𝒮.TPart B := fun ⟨B, hvB⟩ ↦
    Finset.disjoint_left.mp (𝒮.disjoint_TPart_WPart B A) hvB hv
  have hW : ∃ B, v ∈ 𝒮.WPart B := ⟨A, hv⟩
  have hch : hW.choose = A := wPart_eq_of_mem 𝒮 hW.choose_spec hv
  rw [activeColors, dite_eq_right hnotT, dite_eq_left hW, hch, Finset.mem_filter]

/-- When `v` lies in neither `𝒮.tVerts` nor `𝒮.wVerts`, `activeColors` is empty. -/
theorem activeColors_eq_empty [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} {𝒮 : PaletteSystem G c f} {v : V}
    (hnT : ¬ ∃ A, v ∈ 𝒮.TPart A) (hnW : ¬ ∃ A, v ∈ 𝒮.WPart A) :
    activeColors G c f 𝒮 v = ∅ := by
  classical
  rw [activeColors, dite_eq_right hnT, dite_eq_right hnW, Finset.filter_empty]

/-- Membership characterization for `activeColors`. -/
@[simp]
theorem mem_activeColors_iff [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f) (v : V) (k : κ) :
    k ∈ activeColors G c f 𝒮 v ↔
      ((∃ A, v ∈ 𝒮.TPart A ∧ k ∈ A) ∨ (∃ A, v ∈ 𝒮.WPart A ∧ k ∈ A)) ∧
        k ∈ colorNeighborhood G c v := by
  by_cases hT : ∃ A, v ∈ 𝒮.TPart A
  · obtain ⟨A, hvA⟩ := hT
    rw [mem_activeColors_iff_of_tPart hvA]
    refine ⟨fun ⟨hkA, hkN⟩ ↦ ⟨Or.inl ⟨A, hvA, hkA⟩, hkN⟩, ?_⟩
    rintro ⟨⟨B, hvB, hkB⟩ | ⟨B, hvB, _⟩, hkN⟩
    · exact ⟨tPart_eq_of_mem 𝒮 hvA hvB ▸ hkB, hkN⟩
    · exact absurd hvB (Finset.disjoint_left.mp (𝒮.disjoint_TPart_WPart A B) hvA)
  · by_cases hW : ∃ A, v ∈ 𝒮.WPart A
    · obtain ⟨A, hvA⟩ := hW
      rw [mem_activeColors_iff_of_wPart hvA]
      refine ⟨fun ⟨hkA, hkN⟩ ↦ ⟨Or.inr ⟨A, hvA, hkA⟩, hkN⟩, ?_⟩
      rintro ⟨⟨B, hvB, _⟩ | ⟨B, hvB, hkB⟩, hkN⟩
      · exact absurd ⟨B, hvB⟩ hT
      · exact ⟨wPart_eq_of_mem 𝒮 hvA hvB ▸ hkB, hkN⟩
    · rw [activeColors_eq_empty hT hW]
      refine ⟨fun hk ↦ absurd hk (Finset.notMem_empty k), ?_⟩
      rintro ⟨⟨A, hvA, _⟩ | ⟨A, hvA, _⟩, _⟩
      · exact absurd ⟨A, hvA⟩ hT
      · exact absurd ⟨A, hvA⟩ hW

/-- Every element of `activeColors G c f 𝒮 v` belongs to `colorNeighborhood G c v`. -/
theorem mem_colorNeighborhood_of_mem_activeColors [Fintype V] {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} {f : V → ℕ} {𝒮 : PaletteSystem G c f} {v : V} {k : κ}
    (hk : k ∈ activeColors G c f 𝒮 v) :
    k ∈ colorNeighborhood G c v :=
  ((mem_activeColors_iff 𝒮 v k).mp hk).2

/-- The effective colour set `activeColors G c f 𝒮 v` has cardinality at most
`colorDegree G c v`. -/
theorem card_activeColors_le_colorDegree [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f) (v : V) :
    (activeColors G c f 𝒮 v).card ≤ colorDegree G c v := by
  have hsub : (activeColors G c f 𝒮 v : Set κ) ⊆ colorNeighborhood G c v := fun k hk ↦
    mem_colorNeighborhood_of_mem_activeColors (Finset.mem_coe.mp hk)
  rw [colorDegree_def, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hsub (finite_colorNeighborhood G c v)

private lemma ncard_inl_activeColors [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f) (v : V) :
    ({x : ColorFactorVert G c f |
      ∃ i : colorNeighborhood G c v, i.1 ∈ activeColors G c f 𝒮 v ∧ x = .inl ⟨v, i⟩}).ncard =
      (activeColors G c f 𝒮 v).card := by
  have heq : {x : ColorFactorVert G c f |
      ∃ i : colorNeighborhood G c v, i.1 ∈ activeColors G c f 𝒮 v ∧ x = .inl ⟨v, i⟩} =
      Set.range fun k : activeColors G c f 𝒮 v ↦
        (.inl ⟨v, ⟨k.1, mem_colorNeighborhood_of_mem_activeColors k.2⟩⟩ :
          ColorFactorVert G c f) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun ⟨i, hi, hx⟩ ↦ ⟨⟨i.1, hi⟩, hx.symm⟩,
      fun ⟨⟨k, hk⟩, hx⟩ ↦ ⟨⟨k, mem_colorNeighborhood_of_mem_activeColors hk⟩, hk, hx.symm⟩⟩
  rw [heq, Set.ncard_range_of_injective]
  · simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
  · intro k₁ k₂ h
    have h2 := congrArg Subtype.val
      (eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2 :
        (⟨k₁.1, mem_colorNeighborhood_of_mem_activeColors k₁.2⟩ :
          colorNeighborhood G c v) =
          ⟨k₂.1, mem_colorNeighborhood_of_mem_activeColors k₂.2⟩)
    exact Subtype.ext h2

/-- Exact cardinality of $X_{\mathcal{S}}$ for any palette system $\mathcal{S}$:
$|X_{\mathcal{S}}| = \sum_{v \in S} d^c(v) + \sum_{v \in T} (d^c(v) - f(v) + |A_v|) +
\sum_{v \in W} |A_v|$ where $A_v = A \cap E^c(v)$. -/
theorem card_paletteSystem_toSet [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f) :
    𝒮.toSet.ncard =
      ∑ v ∈ 𝒮.S, colorDegree G c v +
        ∑ v ∈ 𝒮.tVerts, (colorDegree G c v - f v + (activeColors G c f 𝒮 v).card) +
        ∑ v ∈ 𝒮.wVerts, (activeColors G c f 𝒮 v).card := by
  classical
  have _hfin : Finite (ColorFactorVert G c f) := finite_colorFactorVert G c f
  let setS_loc : Set (ColorFactorVert G c f) := ⋃ u : 𝒮.S, partS G c f u.1
  let fiberT (v : V) : Set (ColorFactorVert G c f) :=
    partT G c f v ∪
      {x | ∃ i : colorNeighborhood G c v, i.1 ∈ activeColors G c f 𝒮 v ∧ x = .inl ⟨v, i⟩}
  let setT_loc : Set (ColorFactorVert G c f) := ⋃ u : 𝒮.tVerts, fiberT u.1
  let fiberW (v : V) : Set (ColorFactorVert G c f) :=
    {x | ∃ i : colorNeighborhood G c v, i.1 ∈ activeColors G c f 𝒮 v ∧ x = .inl ⟨v, i⟩}
  let setW_loc : Set (ColorFactorVert G c f) := ⋃ u : 𝒮.wVerts, fiberW u.1
  have hmemS : ∀ u (i : colorNeighborhood G c u),
      (.inl ⟨u, i⟩ : ColorFactorVert G c f) ∈ setS_loc ↔ u ∈ 𝒮.S := fun u i ↦ by
    simp only [setS_loc, Set.mem_iUnion, inl_mem_partS_iff]
    exact ⟨fun ⟨⟨v, hv⟩, huv⟩ ↦ huv ▸ hv, fun hu ↦ ⟨⟨u, hu⟩, rfl⟩⟩
  have hmemT : ∀ u (i : colorNeighborhood G c u),
      (.inl ⟨u, i⟩ : ColorFactorVert G c f) ∈ setT_loc ↔
        ∃ A, u ∈ 𝒮.TPart A ∧ i.1 ∈ A := fun u i ↦ by
    simp only [setT_loc, Set.mem_iUnion, fiberT, Set.mem_union, Set.mem_ofPred_eq,
      inl_notMem_partT, false_or]
    constructor
    · rintro ⟨⟨v, hv⟩, i', hi', heq⟩
      have huv : u = v := congrArg Sigma.fst (Sum.inl.inj heq)
      subst huv
      obtain ⟨A, hvA⟩ := (𝒮.mem_tVerts_iff u).mp hv
      have hi_eq : i = i' := eq_of_heq (Sigma.mk.inj (Sum.inl.inj heq)).2
      subst hi_eq
      exact ⟨A, hvA, ((mem_activeColors_iff_of_tPart hvA i.1).mp hi').1⟩
    · rintro ⟨A, huT, hiA⟩
      exact ⟨⟨u, (𝒮.mem_tVerts_iff u).mpr ⟨A, huT⟩⟩,
        i, (mem_activeColors_iff_of_tPart huT i.1).mpr ⟨hiA, i.2⟩, rfl⟩
  have hmemW : ∀ u (i : colorNeighborhood G c u),
      (.inl ⟨u, i⟩ : ColorFactorVert G c f) ∈ setW_loc ↔
        ∃ A, u ∈ 𝒮.WPart A ∧ i.1 ∈ A := fun u i ↦ by
    simp only [setW_loc, Set.mem_iUnion, fiberW, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨v, hv⟩, i', hi', heq⟩
      have huv : u = v := congrArg Sigma.fst (Sum.inl.inj heq)
      subst huv
      obtain ⟨A, hvA⟩ := (𝒮.mem_wVerts_iff u).mp hv
      have hi_eq : i = i' := eq_of_heq (Sigma.mk.inj (Sum.inl.inj heq)).2
      subst hi_eq
      exact ⟨A, hvA, ((mem_activeColors_iff_of_wPart hvA i.1).mp hi').1⟩
    · rintro ⟨A, huW, hiA⟩
      exact ⟨⟨u, (𝒮.mem_wVerts_iff u).mpr ⟨A, huW⟩⟩,
        i, (mem_activeColors_iff_of_wPart huW i.1).mpr ⟨hiA, i.2⟩, rfl⟩
  have htoSet_eq : 𝒮.toSet = setS_loc ∪ setT_loc ∪ setW_loc := by
    ext (⟨u, i⟩ | ⟨u, j⟩)
    · rw [Set.mem_union, Set.mem_union, PaletteSystem.inl_mem_toSet_iff, hmemS, hmemT, hmemW]
      exact or_assoc.symm
    · simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq,
        PaletteSystem.inr_mem_toSet_iff, inr_notMem_partS, inr_mem_partT_iff,
        setS_loc, setT_loc, fiberT, setW_loc, fiberW, exists_false, false_or]
      refine ⟨fun ⟨A, huT⟩ ↦ Or.inl ⟨⟨u, (𝒮.mem_tVerts_iff u).mpr ⟨A, huT⟩⟩, Or.inl rfl⟩, ?_⟩
      rintro (⟨⟨v, hvT⟩, huv | ⟨_, _, h⟩⟩ | ⟨_, _, _, h⟩)
      · rw [← show u = v from huv] at hvT; exact (𝒮.mem_tVerts_iff u).mp hvT
      · cases h
      · cases h
  have hST : Disjoint setS_loc setT_loc := by
    rw [Set.disjoint_left]; rintro (⟨u, i⟩ | ⟨u, j⟩) hxS hxT
    · obtain ⟨A, huT, _⟩ := (hmemT u i).mp hxT
      exact Finset.disjoint_left.mp (𝒮.disjoint_S_TPart A) ((hmemS u i).mp hxS) huT
    · simp only [setS_loc, Set.mem_iUnion, inr_notMem_partS, exists_false] at hxS
  have hSW : Disjoint setS_loc setW_loc := by
    rw [Set.disjoint_left]; rintro (⟨u, i⟩ | ⟨u, j⟩) hxS hxW
    · obtain ⟨A, huW, _⟩ := (hmemW u i).mp hxW
      exact Finset.disjoint_left.mp (𝒮.disjoint_S_WPart A) ((hmemS u i).mp hxS) huW
    · simp only [setS_loc, Set.mem_iUnion, inr_notMem_partS, exists_false] at hxS
  have hTW : Disjoint setT_loc setW_loc := by
    rw [Set.disjoint_left]; rintro (⟨u, i⟩ | ⟨u, j⟩) hxT hxW
    · obtain ⟨A, huT, _⟩ := (hmemT u i).mp hxT; obtain ⟨B, huW, _⟩ := (hmemW u i).mp hxW
      exact Finset.disjoint_left.mp (𝒮.disjoint_TPart_WPart A B) huT huW
    · simp only [setW_loc, Set.mem_iUnion, fiberW, Set.mem_ofPred_eq] at hxW
      obtain ⟨_, _, _, h⟩ := hxW; cases h
  have htoSet : 𝒮.toSet.ncard = setS_loc.ncard + setT_loc.ncard + setW_loc.ncard := by
    rw [htoSet_eq,
      Set.ncard_union_eq (Disjoint.union_left hSW hTW) (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hST (Set.toFinite _) (Set.toFinite _)]
  have hS_disj : Pairwise (Disjoint on fun u : 𝒮.S ↦ partS G c f u.1) := fun _ _ hne ↦
    disjoint_partS_of_ne G c f (fun h ↦ hne (Subtype.ext h))
  have hS_card : setS_loc.ncard = ∑ v ∈ 𝒮.S, colorDegree G c v := by
    rw [Set.ncard_iUnion_of_finite (fun _ ↦ Set.toFinite _) hS_disj,
      finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort 𝒮.S]
    exact Finset.sum_congr rfl fun u _ ↦ ncard_partS G c f u.1
  have hT_disj : Pairwise (Disjoint on fun u : 𝒮.tVerts ↦ fiberT u.1) := by
    intro _ _ hne; change Disjoint _ _; rw [Set.disjoint_left]
    rintro x (⟨j₁, rfl⟩ | ⟨i₁, _, rfl⟩) (⟨j₂, h⟩ | ⟨i₂, _, h⟩)
    · exact hne (Subtype.ext (congrArg Sigma.fst (Sum.inr.inj h)))
    · cases h
    · cases h
    · exact hne (Subtype.ext (congrArg Sigma.fst (Sum.inl.inj h)))
  have hT_card : setT_loc.ncard =
      ∑ v ∈ 𝒮.tVerts, (colorDegree G c v - f v + (activeColors G c f 𝒮 v).card) := by
    rw [Set.ncard_iUnion_of_finite (fun _ ↦ Set.toFinite _) hT_disj,
      finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort 𝒮.tVerts]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hdisj_TS : Disjoint (partT G c f u.1)
        {x | ∃ i : colorNeighborhood G c u.1,
          i.1 ∈ activeColors G c f 𝒮 u.1 ∧ x = .inl ⟨u.1, i⟩} := by
      rw [Set.disjoint_left]; rintro _ ⟨j, rfl⟩ ⟨i, _, h⟩; cases h
    rw [Set.ncard_union_eq hdisj_TS (Set.toFinite _) (Set.toFinite _),
      ncard_partT, ncard_inl_activeColors]
  have hW_disj : Pairwise (Disjoint on fun u : 𝒮.wVerts ↦ fiberW u.1) := by
    intro _ _ hne; change Disjoint _ _; rw [Set.disjoint_left]
    rintro _ ⟨i₁, _, rfl⟩ ⟨i₂, _, h⟩
    exact hne (Subtype.ext (congrArg Sigma.fst (Sum.inl.inj h)))
  have hW_card : setW_loc.ncard = ∑ v ∈ 𝒮.wVerts, (activeColors G c f 𝒮 v).card := by
    rw [Set.ncard_iUnion_of_finite (fun _ ↦ Set.toFinite _) hW_disj,
      finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort 𝒮.wVerts]
    exact Finset.sum_congr rfl fun u _ ↦ ncard_inl_activeColors 𝒮 u.1
  rw [htoSet, hS_card, hT_card, hW_card]

end PaletteSupports

/-! ### Section 2: Paper's Literal Split-Twin Graph $G_{\mathcal{S}}$ and Counterexample -/

section PaperSplitGraph

variable {V κ : Type*}

/-- Predicate defining valid vertex payloads of the paper's literal split-twin graph
$G_{\mathcal{S}}$ (`main.tex:659-665`): vertices in `𝒮.S` are deleted; vertices in `𝒮.TPart A` are
$c$-split with colours outside `A`; vertices in `𝒮.WPart A` are twinned when `Even (f v + A.card)`;
and vertices outside `S ∪ T ∪ W` remain singletons. -/
def IsPaperSplitVert [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (𝒮 : PaletteSystem G c f) (x : Σ v : V, colorNeighborhood G c v ⊕ Fin 2) : Prop :=
  x.1 ∉ 𝒮.S ∧
    match x.2 with
    | .inl i => (∃ A, x.1 ∈ 𝒮.TPart A) ∧ i.1 ∉ activeColors G c f 𝒮 x.1
    | .inr b =>
      ¬ (∃ A, x.1 ∈ 𝒮.TPart A) ∧
        ((∃ A, x.1 ∈ 𝒮.WPart A ∧ (Even (f x.1 + A.card) ∨ b = 0)) ∨
          ((¬ ∃ A, x.1 ∈ 𝒮.WPart A) ∧ b = 0))

/-- Characterization of `IsPaperSplitVert`. -/
theorem isPaperSplitVert_iff [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (𝒮 : PaletteSystem G c f) (x : Σ v : V, colorNeighborhood G c v ⊕ Fin 2) :
    IsPaperSplitVert G c f 𝒮 x ↔
      x.1 ∉ 𝒮.S ∧
        match x.2 with
        | .inl i => (∃ A, x.1 ∈ 𝒮.TPart A) ∧ i.1 ∉ activeColors G c f 𝒮 x.1
        | .inr b =>
          ¬ (∃ A, x.1 ∈ 𝒮.TPart A) ∧
            ((∃ A, x.1 ∈ 𝒮.WPart A ∧ (Even (f x.1 + A.card) ∨ b = 0)) ∨
              ((¬ ∃ A, x.1 ∈ 𝒮.WPart A) ∧ b = 0)) := by
  rw [IsPaperSplitVert]; exact Iff.rfl

/-- The vertex type of the paper's literal split-twin graph $G_{\mathcal{S}}$. -/
@[ext]
structure PaperSplitVert [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (𝒮 : PaletteSystem G c f) where
  /-- Underlying base vertex and split/twin payload. -/
  val : Σ v : V, colorNeighborhood G c v ⊕ Fin 2
  /-- Validity condition in $G_{\mathcal{S}}$. -/
  prop : IsPaperSplitVert G c f 𝒮 val

/-- Endpoint incidence predicate for cross-vertex edges of `paperSplitGraph`. -/
def paperEndpointMatch [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling κ)
    (f : V → ℕ) (𝒮 : PaletteSystem G c f)
    (v : V) (p : colorNeighborhood G c v ⊕ Fin 2) (col : κ) : Prop :=
  match p with
  | .inl i => i.1 = col
  | .inr _ => ¬ ∃ A, v ∈ 𝒮.WPart A ∧ col ∈ A

/-- The paper's literal split-twin graph $G_{\mathcal{S}}$ (`main.tex:659-665`). -/
def paperSplitGraph [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (𝒮 : PaletteSystem G c f) : SimpleGraph (PaperSplitVert G c f 𝒮) where
  Adj x y :=
    (x.val.1 = y.val.1 ∧ (∃ A, x.val.1 ∈ 𝒮.WPart A ∧ Even (f x.val.1 + A.card)) ∧ x ≠ y) ∨
    (∃ hadj : G.Adj x.val.1 y.val.1,
      paperEndpointMatch G c f 𝒮 x.val.1 x.val.2 (c ⟨s(x.val.1, y.val.1), hadj⟩) ∧
      paperEndpointMatch G c f 𝒮 y.val.1 y.val.2 (c ⟨s(x.val.1, y.val.1), hadj⟩))
  symm.symm := by
    rintro x y (⟨heq, hW, hne⟩ | ⟨hadj, hx, hy⟩)
    · exact Or.inl ⟨heq.symm, heq ▸ hW, hne.symm⟩
    · have hswap : (⟨s(y.val.1, x.val.1), hadj.symm⟩ : G.edgeSet) =
          ⟨s(x.val.1, y.val.1), hadj⟩ := Subtype.ext Sym2.eq_swap
      exact Or.inr ⟨hadj.symm, hswap ▸ hy, hswap ▸ hx⟩
  loopless.irrefl := by
    rintro x (⟨_, _, hne⟩ | ⟨hadj, _⟩)
    · exact hne rfl
    · exact G.loopless.irrefl x.val.1 hadj

/-- Adjacency characterization for `paperSplitGraph`. -/
theorem paperSplitGraph_adj [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (𝒮 : PaletteSystem G c f) (x y : PaperSplitVert G c f 𝒮) :
    (paperSplitGraph G c f 𝒮).Adj x y ↔
      (x.val.1 = y.val.1 ∧ (∃ A, x.val.1 ∈ 𝒮.WPart A ∧ Even (f x.val.1 + A.card)) ∧ x ≠ y) ∨
      (∃ hadj : G.Adj x.val.1 y.val.1,
        paperEndpointMatch G c f 𝒮 x.val.1 x.val.2 (c ⟨s(x.val.1, y.val.1), hadj⟩) ∧
        paperEndpointMatch G c f 𝒮 y.val.1 y.val.2 (c ⟨s(x.val.1, y.val.1), hadj⟩)) := by
  rw [paperSplitGraph]

/-- The number of odd components $h(\mathcal{S})$ of the paper's literal split-twin graph
$G_{\mathcal{S}}$ (`main.tex:665`). -/
noncomputable def paperOddCount [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling κ)
    (f : V → ℕ) (𝒮 : PaletteSystem G c f) : ℕ :=
  (paperSplitGraph G c f 𝒮).oddComponents.ncard

/-- Unfolding equality for `paperOddCount`. -/
theorem paperOddCount_def [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (𝒮 : PaletteSystem G c f) :
    paperOddCount G c f 𝒮 = (paperSplitGraph G c f 𝒮).oddComponents.ncard := by
  rw [paperOddCount]

/-- Counterexample to the literal inequality in Theorem 3 (`main.tex:675-685`): on a rainbow
triangle $K_3$ with $f \equiv 2$ and $\mathcal{S} = (\emptyset, \emptyset, \emptyset)$, `(G, c)`
admits a properly coloured `2`-factor ($K_3$ itself) and satisfies `f u ≤ d^c(u)` everywhere,
yet `paperSplitGraph G c f 𝒮 ≃g K_3` has `paperOddCount G c f 𝒮 = 1 > 0`. -/
theorem theorem3_paper_formula_counterexample :
    ∃ (G : SimpleGraph (Fin 3)) (c : G.EdgeLabeling (Fin 3)) (f : Fin 3 → ℕ)
      (𝒮 : PaletteSystem G c f),
      HasProperlyColoredFFactor G c f ∧
        (∀ u, f u ≤ colorDegree G c u) ∧
        (∑ u ∈ 𝒮.S, f u +
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin 3) ↦ A.card + 2 ≤ maxTarget f),
            ∑ u ∈ 𝒮.TPart A, (colorDegree G c u - f u + A.card) +
          ∑ A ∈ Finset.univ.filter
            (fun A : Finset (Fin 3) ↦ 1 ≤ A.card ∧ A.card + 1 ≤ maxTarget f),
            (𝒮.WPart A).card * A.card) <
          paperOddCount G c f 𝒮 := by
  classical
  let G : SimpleGraph (Fin 3) := ⊤
  let c : G.EdgeLabeling (Fin 3) := fun e ↦
    if e.1 = s(0, 1) then 0 else if e.1 = s(1, 2) then 1 else 2
  let f : Fin 3 → ℕ := fun _ ↦ 2
  let 𝒮 : PaletteSystem G c f :=
    ⟨∅, fun _ ↦ ∅, fun _ ↦ ∅, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun _ _ _ _ _ ↦ Finset.disjoint_empty_left _, fun _ _ _ _ _ ↦ Finset.disjoint_empty_left _,
      fun _ ↦ Finset.disjoint_empty_left _, fun _ ↦ Finset.disjoint_empty_left _,
      fun _ _ ↦ Finset.disjoint_empty_left _⟩
  have hpc : HasProperlyColoredFFactor G c f := by
    refine ⟨⊤, isFFactor_iff_degree.mpr ⟨le_rfl, fun v ↦ ?_⟩, ?_⟩
    · fin_cases v <;> decide
    · intro v w₁ w₂ h₁ h₂ _ _ heq
      fin_cases v <;> fin_cases w₁ <;> fin_cases w₂ <;> revert h₁ h₂ heq <;> simp [c]
  have hle : ∀ u, f u ≤ colorDegree G c u := fun u ↦
    le_colorDegree_of_isProperlyColoredFFactor hpc.choose_spec u
  have hlhs : ∑ u ∈ 𝒮.S, f u +
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin 3) ↦ A.card + 2 ≤ maxTarget f),
        ∑ u ∈ 𝒮.TPart A, (colorDegree G c u - f u + A.card) +
      ∑ A ∈ Finset.univ.filter
        (fun A : Finset (Fin 3) ↦ 1 ≤ A.card ∧ A.card + 1 ≤ maxTarget f),
        (𝒮.WPart A).card * A.card = 0 := by simp [𝒮]
  have hvalid : ∀ v : Fin 3, IsPaperSplitVert G c f 𝒮 ⟨v, .inr 0⟩ := by
    intro v; rw [isPaperSplitVert_iff]; simp [𝒮]
  let mkV (v : Fin 3) : PaperSplitVert G c f 𝒮 := ⟨⟨v, .inr 0⟩, hvalid v⟩
  have hmkV_inj : Function.Injective mkV := fun _ _ h ↦
    congrArg Sigma.fst (congrArg PaperSplitVert.val h)
  have hmkV_surj : Function.Surjective mkV := by
    rintro ⟨⟨v, i | b⟩, hv⟩
    · rw [isPaperSplitVert_iff] at hv
      simp only [𝒮, Finset.notMem_empty, exists_false, false_and, and_false] at hv
    · rw [isPaperSplitVert_iff] at hv
      rcases hv with ⟨_, _, ⟨A, hA, _⟩ | ⟨_, hb⟩⟩
      · simp [𝒮] at hA
      · subst hb; exact ⟨v, rfl⟩
  have _hfinP : Finite (PaperSplitVert G c f 𝒮) :=
    Finite.of_injective PaperSplitVert.val (fun _ _ h ↦ PaperSplitVert.ext h)
  have hmkV_adj : ∀ u v : Fin 3, u ≠ v → (paperSplitGraph G c f 𝒮).Adj (mkV u) (mkV v) := by
    intro u v huv; rw [paperSplitGraph_adj]
    refine Or.inr ⟨huv, ?_, ?_⟩ <;> simp [paperEndpointMatch, 𝒮, mkV]
  let K₀ := (paperSplitGraph G c f 𝒮).connectedComponentMk (mkV 0)
  have hsupp : K₀.supp = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true, ConnectedComponent.mem_supp_iff, K₀, ConnectedComponent.eq]
    obtain ⟨v, rfl⟩ := hmkV_surj x
    by_cases hv0 : v = 0
    · subst hv0; exact Reachable.refl _
    · exact (hmkV_adj v 0 hv0).reachable
  have hoddK₀ : K₀ ∈ (paperSplitGraph G c f 𝒮).oddComponents := by
    change Odd K₀.supp.ncard
    rw [hsupp, Set.ncard_univ, Nat.card_congr (Equiv.ofBijective mkV ⟨hmkV_inj, hmkV_surj⟩).symm,
      Nat.card_eq_fintype_card, Fintype.card_fin]
    exact ⟨1, rfl⟩
  have hodd_eq : (paperSplitGraph G c f 𝒮).oddComponents = {K₀} := by
    ext K; simp only [Set.mem_singleton_iff]
    refine ⟨fun _ ↦ ?_, fun h ↦ h ▸ hoddK₀⟩
    obtain ⟨x, hx⟩ := K.nonempty_supp
    exact ConnectedComponent.eq_of_common_vertex hx (hsupp ▸ Set.mem_univ x)
  have hpaper : paperOddCount G c f 𝒮 = 1 := by
    rw [paperOddCount_def, hodd_eq, Set.ncard_singleton]
  exact ⟨G, c, f, 𝒮, hpc, hle, by omega⟩

end PaperSplitGraph

/-! ### Section 3: Corrected Split-Twin Graph $G_{\mathcal{S}}^*$ -/

section SplitTwinGraph

variable {V κ : Type*}

/-- Predicate defining valid vertex payloads of the corrected split-twin graph $G_{\mathcal{S}}^*$:
- `v ∈ 𝒮.S`: deleted (no vertices);
- `(∃ A, v ∈ 𝒮.TPart A) ∨ colorDegree G c v ≤ f v`: $c$-split with remaining colours outside
  `activeColors G c f 𝒮 v`;
- `¬ (∃ A, v ∈ 𝒮.TPart A) ∧ f v < colorDegree G c v` and `E^c(v) ⊆ activeColors`: `d^c(v) - f(v)`
  isolated vertices corresponding to $T_v$;
- otherwise: single vertex if `Odd (f v + (activeColors G c f 𝒮 v).card)`, or twinned adjacent
  pair if `Even (f v + (activeColors G c f 𝒮 v).card)`. -/
def IsSplitTwinVert [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (𝒮 : PaletteSystem G c f)
    (x : Σ v : V, (colorNeighborhood G c v ⊕ Fin 2) ⊕ Fin (colorDegree G c v - f v)) :
    Prop :=
  x.1 ∉ 𝒮.S ∧
    match x.2 with
    | .inl (.inl i) =>
      ((∃ A, x.1 ∈ 𝒮.TPart A) ∨ colorDegree G c x.1 ≤ f x.1) ∧
        i.1 ∉ activeColors G c f 𝒮 x.1
    | .inl (.inr b) =>
      ¬ (∃ A, x.1 ∈ 𝒮.TPart A) ∧ f x.1 < colorDegree G c x.1 ∧
        (∃ i : colorNeighborhood G c x.1, i.1 ∉ activeColors G c f 𝒮 x.1) ∧
        (Even (f x.1 + (activeColors G c f 𝒮 x.1).card) ∨ b = 0)
    | .inr _ =>
      ¬ (∃ A, x.1 ∈ 𝒮.TPart A) ∧ f x.1 < colorDegree G c x.1 ∧
        (∀ i : colorNeighborhood G c x.1, i.1 ∈ activeColors G c f 𝒮 x.1)

/-- Characterization of `IsSplitTwinVert`. -/
theorem isSplitTwinVert_iff [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (𝒮 : PaletteSystem G c f)
    (x : Σ v : V, (colorNeighborhood G c v ⊕ Fin 2) ⊕ Fin (colorDegree G c v - f v)) :
    IsSplitTwinVert G c f 𝒮 x ↔
      x.1 ∉ 𝒮.S ∧
        match x.2 with
        | .inl (.inl i) =>
          ((∃ A, x.1 ∈ 𝒮.TPart A) ∨ colorDegree G c x.1 ≤ f x.1) ∧
            i.1 ∉ activeColors G c f 𝒮 x.1
        | .inl (.inr b) =>
          ¬ (∃ A, x.1 ∈ 𝒮.TPart A) ∧ f x.1 < colorDegree G c x.1 ∧
            (∃ i : colorNeighborhood G c x.1, i.1 ∉ activeColors G c f 𝒮 x.1) ∧
            (Even (f x.1 + (activeColors G c f 𝒮 x.1).card) ∨ b = 0)
        | .inr _ =>
          ¬ (∃ A, x.1 ∈ 𝒮.TPart A) ∧ f x.1 < colorDegree G c x.1 ∧
            (∀ i : colorNeighborhood G c x.1, i.1 ∈ activeColors G c f 𝒮 x.1) := by
  rw [IsSplitTwinVert]; exact Iff.rfl

/-- The vertex type of the corrected split-twin graph $G_{\mathcal{S}}^*$. -/
@[ext]
structure SplitTwinVert [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (𝒮 : PaletteSystem G c f) where
  /-- Underlying base vertex and split/twin/isolated payload. -/
  val : Σ v : V, (colorNeighborhood G c v ⊕ Fin 2) ⊕ Fin (colorDegree G c v - f v)
  /-- Validity condition in $G_{\mathcal{S}}^*$. -/
  prop : IsSplitTwinVert G c f 𝒮 val

/-- Endpoint incidence predicate for cross-vertex edges of `splitTwinGraph`. -/
def splitEndpointMatch [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling κ)
    (f : V → ℕ) (𝒮 : PaletteSystem G c f)
    (v : V) (p : colorNeighborhood G c v ⊕ Fin 2) (col : κ) : Prop :=
  match p with
  | .inl i => i.1 = col
  | .inr _ => col ∉ activeColors G c f 𝒮 v

/-- The corrected split-twin graph $G_{\mathcal{S}}^*$. -/
def splitTwinGraph [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (𝒮 : PaletteSystem G c f) : SimpleGraph (SplitTwinVert G c f 𝒮) where
  Adj x y :=
    match x.val.2, y.val.2 with
    | .inl px, .inl py =>
      (x.val.1 = y.val.1 ∧ (∃ b₁ b₂ : Fin 2, px = .inr b₁ ∧ py = .inr b₂ ∧ b₁ ≠ b₂)) ∨
      (∃ hadj : G.Adj x.val.1 y.val.1,
        splitEndpointMatch G c f 𝒮 x.val.1 px (c ⟨s(x.val.1, y.val.1), hadj⟩) ∧
        splitEndpointMatch G c f 𝒮 y.val.1 py (c ⟨s(x.val.1, y.val.1), hadj⟩))
    | _, _ => False
  symm.symm := by
    rintro ⟨⟨u, px | jx⟩, hx⟩ ⟨⟨v, py | jy⟩, hy⟩ h
    · rcases h with ⟨heq, b₁, b₂, hpx, hpy, hne⟩ | ⟨hadj, hmx, hmy⟩
      · exact Or.inl ⟨heq.symm, b₂, b₁, hpy, hpx, hne.symm⟩
      · have hswap : (⟨s(v, u), hadj.symm⟩ : G.edgeSet) = ⟨s(u, v), hadj⟩ :=
          Subtype.ext Sym2.eq_swap
        exact Or.inr ⟨hadj.symm, hswap ▸ hmy, hswap ▸ hmx⟩
    · exact h.elim
    · exact h.elim
    · exact h.elim
  loopless.irrefl := by
    rintro ⟨⟨u, px | jx⟩, hx⟩ h
    · rcases h with ⟨_, b₁, b₂, hpx, hpy, hne⟩ | ⟨hadj, _⟩
      · exact hne (Sum.inr.inj (hpx.symm.trans hpy))
      · exact G.loopless.irrefl u hadj
    · exact h.elim

/-- Adjacency characterization for `splitTwinGraph`. -/
theorem splitTwinGraph_adj [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (𝒮 : PaletteSystem G c f) (x y : SplitTwinVert G c f 𝒮) :
    (splitTwinGraph G c f 𝒮).Adj x y ↔
      match x.val.2, y.val.2 with
      | .inl px, .inl py =>
        (x.val.1 = y.val.1 ∧ (∃ b₁ b₂ : Fin 2, px = .inr b₁ ∧ py = .inr b₂ ∧ b₁ ≠ b₂)) ∨
        (∃ hadj : G.Adj x.val.1 y.val.1,
          splitEndpointMatch G c f 𝒮 x.val.1 px (c ⟨s(x.val.1, y.val.1), hadj⟩) ∧
          splitEndpointMatch G c f 𝒮 y.val.1 py (c ⟨s(x.val.1, y.val.1), hadj⟩))
      | _, _ => False := by
  rw [splitTwinGraph]; exact Iff.rfl

/-- The number of odd components $h^*(\mathcal{S})$ of the corrected split-twin graph
$G_{\mathcal{S}}^*$. -/
noncomputable def splitTwinOddCount [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling κ)
    (f : V → ℕ) (𝒮 : PaletteSystem G c f) : ℕ :=
  (splitTwinGraph G c f 𝒮).oddComponents.ncard

/-- Unfolding equality for `splitTwinOddCount`. -/
theorem splitTwinOddCount_def [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (𝒮 : PaletteSystem G c f) :
    splitTwinOddCount G c f 𝒮 = (splitTwinGraph G c f 𝒮).oddComponents.ncard := by
  rw [splitTwinOddCount]

end SplitTwinGraph

/-! ### Section 4: Exact Odd-Component Identity and Repaired Theorem 3 -/

section RepairedTheorem3

variable {V κ : Type*}

private def isolatedS [Fintype V] (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (𝒮 : PaletteSystem G c f) : Set (ColorFactorVert G c f) :=
  {x | ∃ v ∈ 𝒮.S, x ∈ partT G c f v}

private lemma oddCompCount_paletteSystem_eq_add_s [Fintype V] {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} {f : V → ℕ} (𝒮 : PaletteSystem G c f) :
    oddCompCount (colorFactorGraph G c f) 𝒮.toSet =
      oddCompCount (colorFactorGraph G c f) (𝒮.toSet ∪ isolatedS G c f 𝒮) +
        ∑ v ∈ 𝒮.S, (colorDegree G c v - f v) := by
  classical
  have _hfin : Finite (ColorFactorVert G c f) := finite_colorFactorVert G c f
  have hsub : 𝒮.toSet ⊆ 𝒮.toSet ∪ isolatedS G c f 𝒮 := Set.subset_union_left
  have hiso : ∀ z ∈ (𝒮.toSet ∪ isolatedS G c f 𝒮) \ 𝒮.toSet,
      ∀ w, (colorFactorGraph G c f).Adj z w → w ∈ 𝒮.toSet := by
    intro z hz w hzw
    obtain ⟨v, hvS, j, rfl⟩ := hz.1.elim (fun h ↦ absurd h hz.2) id
    rcases w with ⟨u, i⟩ | ⟨u, j'⟩
    · rw [colorFactorGraph_adj_inr_inl] at hzw; subst hzw
      exact (PaletteSystem.inl_mem_toSet_iff 𝒮 v i).mpr (Or.inl hvS)
    · exact ((colorFactorGraph_adj_inr_inr G c f ⟨v, j⟩ ⟨u, j'⟩) hzw).elim
  have hdiff_eq : (𝒮.toSet ∪ isolatedS G c f 𝒮) \ 𝒮.toSet = isolatedS G c f 𝒮 := by
    ext x; simp only [Set.mem_sdiff, Set.mem_union, isolatedS, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hx, hnot⟩ ↦ hx.elim (fun h ↦ absurd h hnot) id, ?_⟩
    rintro ⟨v, hvS, j, rfl⟩
    refine ⟨Or.inr ⟨v, hvS, (inr_mem_partT_iff G c f v v j).mpr rfl⟩, fun hmem ↦ ?_⟩
    obtain ⟨A, hvT⟩ := (PaletteSystem.inr_mem_toSet_iff 𝒮 v j).mp hmem
    exact Finset.disjoint_left.mp (𝒮.disjoint_S_TPart A) hvS hvT
  have hI_eq : isolatedS G c f 𝒮 = ⋃ v : 𝒮.S, partT G c f v.1 := by ext x; simp [isolatedS]
  have hI_disj : Pairwise (Disjoint on fun v : 𝒮.S ↦ partT G c f v.1) := fun _ _ hne ↦
    disjoint_partT_of_ne G c f (fun h ↦ hne (Subtype.ext h))
  have hI_card : (isolatedS G c f 𝒮).ncard = ∑ v ∈ 𝒮.S, (colorDegree G c v - f v) := by
    rw [hI_eq, Set.ncard_iUnion_of_finite (fun _ ↦ Set.toFinite _) hI_disj,
      finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort 𝒮.S]
    exact Finset.sum_congr rfl fun v _ ↦ ncard_partT G c f v.1
  rw [oddCompCount_sdiff_of_neighbors_subset hsub hiso, hdiff_eq, hI_card]

private lemma inl_notMem_ext_iff [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f) (v : V) (i : colorNeighborhood G c v) :
    (.inl ⟨v, i⟩ : ColorFactorVert G c f) ∉ (𝒮.toSet ∪ isolatedS G c f 𝒮) ↔
      v ∉ 𝒮.S ∧ i.1 ∉ activeColors G c f 𝒮 v := by
  have hnotI : (.inl ⟨v, i⟩ : ColorFactorVert G c f) ∉ isolatedS G c f 𝒮 := by
    rintro ⟨_, _, _, h⟩; cases h
  rw [Set.mem_union, or_iff_left hnotI, PaletteSystem.inl_mem_toSet_iff, mem_activeColors_iff]
  push Not
  refine ⟨fun ⟨hvS, hvT, hvW⟩ ↦ ⟨hvS, fun h _ ↦ ?_⟩, fun ⟨hvS, hnot⟩ ↦ ⟨hvS, ?_, ?_⟩⟩
  · rcases h with ⟨A, hvA, hiA⟩ | ⟨A, hvA, hiA⟩
    · exact hvT A hvA hiA
    · exact hvW A hvA hiA
  · exact fun A hvA hiA ↦ hnot (Or.inl ⟨A, hvA, hiA⟩) i.2
  · exact fun A hvA hiA ↦ hnot (Or.inr ⟨A, hvA, hiA⟩) i.2

private lemma inr_notMem_ext_iff [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f) (v : V) (j : Fin (colorDegree G c v - f v)) :
    (.inr ⟨v, j⟩ : ColorFactorVert G c f) ∉ (𝒮.toSet ∪ isolatedS G c f 𝒮) ↔
      v ∉ 𝒮.S ∧ ¬ ∃ A, v ∈ 𝒮.TPart A := by
  rw [Set.mem_union, PaletteSystem.inr_mem_toSet_iff]
  have hI : (.inr ⟨v, j⟩ : ColorFactorVert G c f) ∈ isolatedS G c f 𝒮 ↔ v ∈ 𝒮.S := by
    simp only [isolatedS, Set.mem_ofPred_eq, inr_mem_partT_iff]
    exact ⟨fun ⟨u, huS, hvu⟩ ↦ hvu ▸ huS, fun hvS ↦ ⟨v, hvS, rfl⟩⟩
  rw [hI]; tauto

private lemma splitTwinGraph_adj_of_inl [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} {𝒮 : PaletteSystem G c f} {x y : SplitTwinVert G c f 𝒮}
    {u v : V} {px : colorNeighborhood G c u ⊕ Fin 2} {py : colorNeighborhood G c v ⊕ Fin 2}
    (hx : x.val = ⟨u, .inl px⟩) (hy : y.val = ⟨v, .inl py⟩) :
    (splitTwinGraph G c f 𝒮).Adj x y ↔
      (u = v ∧ (∃ b₁ b₂ : Fin 2, px = .inr b₁ ∧ py = .inr b₂ ∧ b₁ ≠ b₂)) ∨
      (∃ hadj : G.Adj u v,
        splitEndpointMatch G c f 𝒮 u px (c ⟨s(u, v), hadj⟩) ∧
        splitEndpointMatch G c f 𝒮 v py (c ⟨s(u, v), hadj⟩)) := by
  rcases x with ⟨⟨ux, sx⟩, hxP⟩; rcases y with ⟨⟨vy, sy⟩, hyP⟩
  dsimp only at hx hy
  obtain ⟨rfl, hpx⟩ := Sigma.mk.inj hx
  obtain ⟨rfl, hpy⟩ := Sigma.mk.inj hy
  have hpx' : sx = .inl px := eq_of_heq hpx
  have hpy' : sy = .inl py := eq_of_heq hpy
  subst hpx' hpy'
  rw [splitTwinGraph_adj]

private noncomputable def toSplitRaw [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f) :
    (p : ColorFactorVert G c f) → p ∉ 𝒮.toSet ∪ isolatedS G c f 𝒮 → SplitTwinVert G c f 𝒮
  | .inl ⟨v, i⟩, hp =>
    let hxnot := (inl_notMem_ext_iff 𝒮 v i).mp hp
    @dite _ ((∃ A, v ∈ 𝒮.TPart A) ∨ colorDegree G c v ≤ f v) (Classical.propDecidable _)
      (fun hmode ↦ ⟨⟨v, .inl (.inl i)⟩, (isSplitTwinVert_iff ..).mpr ⟨hxnot.1, hmode, hxnot.2⟩⟩)
      (fun hnmode ↦
        have hm := not_or.mp hnmode
        ⟨⟨v, .inl (.inr 0)⟩, (isSplitTwinVert_iff ..).mpr
          ⟨hxnot.1, hm.1, not_le.mp hm.2, ⟨i, hxnot.2⟩, Or.inr rfl⟩⟩)
  | .inr ⟨v, j⟩, hp =>
    let hxnot := (inr_notMem_ext_iff 𝒮 v j).mp hp
    have hlt : f v < colorDegree G c v := by have := j.isLt; omega
    @dite _ (∀ i : colorNeighborhood G c v, i.1 ∈ activeColors G c f 𝒮 v)
      (Classical.propDecidable _)
      (fun hall ↦ ⟨⟨v, .inr j⟩, (isSplitTwinVert_iff ..).mpr ⟨hxnot.1, hxnot.2, hlt, hall⟩⟩)
      (fun hnall ↦
        ⟨⟨v, .inl (.inr 0)⟩, (isSplitTwinVert_iff ..).mpr
          ⟨hxnot.1, hxnot.2, hlt, not_forall.mp hnall, Or.inr rfl⟩⟩)

private noncomputable def toSplitVert [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f)
    (x : ((⊤ : (colorFactorGraph G c f).Subgraph).deleteVerts
      (𝒮.toSet ∪ isolatedS G c f 𝒮)).verts) :
    SplitTwinVert G c f 𝒮 :=
  toSplitRaw 𝒮 x.1 (delVert_notMem x)

private lemma toSplitRaw_congr [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f) {p₁ p₂ : ColorFactorVert G c f}
    {hp₁ : p₁ ∉ 𝒮.toSet ∪ isolatedS G c f 𝒮} {hp₂ : p₂ ∉ 𝒮.toSet ∪ isolatedS G c f 𝒮}
    (h : p₁ = p₂) : toSplitRaw 𝒮 p₁ hp₁ = toSplitRaw 𝒮 p₂ hp₂ := by
  subst h; rfl

private lemma toSplitVert_inl_of_split [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f)
    {x : ((⊤ : (colorFactorGraph G c f).Subgraph).deleteVerts
      (𝒮.toSet ∪ isolatedS G c f 𝒮)).verts}
    {v : V} {i : colorNeighborhood G c v} (hx : x.1 = .inl ⟨v, i⟩)
    (hmode : (∃ A, v ∈ 𝒮.TPart A) ∨ colorDegree G c v ≤ f v) :
    (toSplitVert 𝒮 x).val = ⟨v, .inl (.inl i)⟩ := by
  rw [toSplitVert, toSplitRaw_congr 𝒮 (hp₂ := hx ▸ delVert_notMem x) hx]
  dsimp only [toSplitRaw]; rw [dite_eq_left hmode]

private lemma toSplitVert_inl_of_cluster [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f)
    {x : ((⊤ : (colorFactorGraph G c f).Subgraph).deleteVerts
      (𝒮.toSet ∪ isolatedS G c f 𝒮)).verts}
    {v : V} {i : colorNeighborhood G c v} (hx : x.1 = .inl ⟨v, i⟩)
    (hnmode : ¬ ((∃ A, v ∈ 𝒮.TPart A) ∨ colorDegree G c v ≤ f v)) :
    (toSplitVert 𝒮 x).val = ⟨v, .inl (.inr 0)⟩ := by
  rw [toSplitVert, toSplitRaw_congr 𝒮 (hp₂ := hx ▸ delVert_notMem x) hx]
  dsimp only [toSplitRaw]; rw [dite_eq_right hnmode]

private lemma toSplitVert_inr_of_iso [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f)
    {x : ((⊤ : (colorFactorGraph G c f).Subgraph).deleteVerts
      (𝒮.toSet ∪ isolatedS G c f 𝒮)).verts}
    {v : V} {j : Fin (colorDegree G c v - f v)} (hx : x.1 = .inr ⟨v, j⟩)
    (hall : ∀ i : colorNeighborhood G c v, i.1 ∈ activeColors G c f 𝒮 v) :
    (toSplitVert 𝒮 x).val = ⟨v, .inr j⟩ := by
  rw [toSplitVert, toSplitRaw_congr 𝒮 (hp₂ := hx ▸ delVert_notMem x) hx]
  dsimp only [toSplitRaw]; rw [dite_eq_left hall]

private lemma toSplitVert_inr_of_cluster [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f)
    {x : ((⊤ : (colorFactorGraph G c f).Subgraph).deleteVerts
      (𝒮.toSet ∪ isolatedS G c f 𝒮)).verts}
    {v : V} {j : Fin (colorDegree G c v - f v)} (hx : x.1 = .inr ⟨v, j⟩)
    (hnall : ¬ ∀ i : colorNeighborhood G c v, i.1 ∈ activeColors G c f 𝒮 v) :
    (toSplitVert 𝒮 x).val = ⟨v, .inl (.inr 0)⟩ := by
  rw [toSplitVert, toSplitRaw_congr 𝒮 (hp₂ := hx ▸ delVert_notMem x) hx]
  dsimp only [toSplitRaw]; rw [dite_eq_right hnall]

private noncomputable def fromSplitRaw [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f) (v : V) :
    (s : (colorNeighborhood G c v ⊕ Fin 2) ⊕ Fin (colorDegree G c v - f v)) →
      IsSplitTwinVert G c f 𝒮 ⟨v, s⟩ →
      ((⊤ : (colorFactorGraph G c f).Subgraph).deleteVerts
        (𝒮.toSet ∪ isolatedS G c f 𝒮)).verts
  | .inl (.inl i), hy =>
    have hy' := (isSplitTwinVert_iff ..).mp hy
    mkDelVert (colorFactorGraph G c f) _ ((inl_notMem_ext_iff 𝒮 v i).mpr ⟨hy'.1, hy'.2.2⟩)
  | .inl (.inr _), hy =>
    have hy' := (isSplitTwinVert_iff ..).mp hy
    mkDelVert (colorFactorGraph G c f) _
      ((inl_notMem_ext_iff 𝒮 v hy'.2.2.2.1.choose).mpr ⟨hy'.1, hy'.2.2.2.1.choose_spec⟩)
  | .inr j, hy =>
    have hy' := (isSplitTwinVert_iff ..).mp hy
    mkDelVert (colorFactorGraph G c f) _ ((inr_notMem_ext_iff 𝒮 v j).mpr ⟨hy'.1, hy'.2.1⟩)

private noncomputable def fromSplitVert [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f) (y : SplitTwinVert G c f 𝒮) :
    ((⊤ : (colorFactorGraph G c f).Subgraph).deleteVerts
      (𝒮.toSet ∪ isolatedS G c f 𝒮)).verts :=
  fromSplitRaw 𝒮 y.val.1 y.val.2 y.prop

private lemma fromSplitVert_inl_inl_val [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f) {y : SplitTwinVert G c f 𝒮}
    {v : V} {i : colorNeighborhood G c v} (hy : y.val = ⟨v, .inl (.inl i)⟩) :
    (fromSplitVert 𝒮 y).1 = .inl ⟨v, i⟩ := by
  rcases y with ⟨⟨vy, sy⟩, hyP⟩; dsimp only at hy
  obtain ⟨rfl, hsy⟩ := Sigma.mk.inj hy; obtain rfl := eq_of_heq hsy
  dsimp only [fromSplitVert, fromSplitRaw]; exact mkDelVert_val ..

private lemma fromSplitVert_inl_inr_spec [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f) {y : SplitTwinVert G c f 𝒮}
    {v : V} {b : Fin 2} (hy : y.val = ⟨v, .inl (.inr b)⟩) :
    ∃ (i : colorNeighborhood G c v) (_ : i.1 ∉ activeColors G c f 𝒮 v),
      (fromSplitVert 𝒮 y).1 = .inl ⟨v, i⟩ := by
  rcases y with ⟨⟨vy, sy⟩, hyP⟩; dsimp only at hy
  obtain ⟨rfl, hsy⟩ := Sigma.mk.inj hy; obtain rfl := eq_of_heq hsy
  dsimp only [fromSplitVert, fromSplitRaw]; have hy' := (isSplitTwinVert_iff ..).mp hyP
  exact ⟨hy'.2.2.2.1.choose, hy'.2.2.2.1.choose_spec, mkDelVert_val ..⟩

private lemma fromSplitVert_inr_val [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f) {y : SplitTwinVert G c f 𝒮}
    {v : V} {j : Fin (colorDegree G c v - f v)} (hy : y.val = ⟨v, .inr j⟩) :
    (fromSplitVert 𝒮 y).1 = .inr ⟨v, j⟩ := by
  rcases y with ⟨⟨vy, sy⟩, hyP⟩; dsimp only at hy
  obtain ⟨rfl, hsy⟩ := Sigma.mk.inj hy; obtain rfl := eq_of_heq hsy
  dsimp only [fromSplitVert, fromSplitRaw]; exact mkDelVert_val ..

private lemma toSplitVert_reachable [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f)
    {x₁ x₂ : ((⊤ : (colorFactorGraph G c f).Subgraph).deleteVerts
      (𝒮.toSet ∪ isolatedS G c f 𝒮)).verts}
    (hadj : (delGraph (colorFactorGraph G c f) (𝒮.toSet ∪ isolatedS G c f 𝒮)).Adj x₁ x₂) :
    (splitTwinGraph G c f 𝒮).Reachable (toSplitVert 𝒮 x₁) (toSplitVert 𝒮 x₂) := by
  have hadjH := delGraph_adj.mp hadj
  have h1 := delVert_notMem x₁
  have h2 := delVert_notMem x₂
  rcases hx₁ : x₁.1 with ⟨v₁, i₁⟩ | ⟨v₁, j₁⟩ <;> rcases hx₂ : x₂.1 with ⟨v₂, i₂⟩ | ⟨v₂, j₂⟩
  · rw [hx₁, hx₂] at hadjH
    obtain ⟨hG, hcol, hc⟩ := hadjH
    rw [hx₁, inl_notMem_ext_iff] at h1
    rw [hx₂, inl_notMem_ext_iff] at h2
    have hspec₁ : ∃ px₁, (toSplitVert 𝒮 x₁).val = ⟨v₁, .inl px₁⟩ ∧
        splitEndpointMatch G c f 𝒮 v₁ px₁ (c ⟨s(v₁, v₂), hG⟩) := by
      by_cases hm : (∃ A, v₁ ∈ 𝒮.TPart A) ∨ colorDegree G c v₁ ≤ f v₁
      · exact ⟨.inl i₁, toSplitVert_inl_of_split 𝒮 hx₁ hm, hc.symm⟩
      · exact ⟨.inr 0, toSplitVert_inl_of_cluster 𝒮 hx₁ hm,
          by rw [splitEndpointMatch, hc]; exact h1.2⟩
    have hspec₂ : ∃ px₂, (toSplitVert 𝒮 x₂).val = ⟨v₂, .inl px₂⟩ ∧
        splitEndpointMatch G c f 𝒮 v₂ px₂ (c ⟨s(v₁, v₂), hG⟩) := by
      by_cases hm : (∃ A, v₂ ∈ 𝒮.TPart A) ∨ colorDegree G c v₂ ≤ f v₂
      · exact ⟨.inl i₂, toSplitVert_inl_of_split 𝒮 hx₂ hm, hcol.symm.trans hc.symm⟩
      · exact ⟨.inr 0, toSplitVert_inl_of_cluster 𝒮 hx₂ hm,
          by rw [splitEndpointMatch, hc, hcol]; exact h2.2⟩
    obtain ⟨px₁, hp₁, hm₁⟩ := hspec₁
    obtain ⟨px₂, hp₂, hm₂⟩ := hspec₂
    apply Adj.reachable
    rw [splitTwinGraph_adj_of_inl hp₁ hp₂]
    exact Or.inr ⟨hG, hm₁, hm₂⟩
  · rw [hx₁, hx₂] at hadjH; change v₁ = v₂ at hadjH; subst hadjH
    rw [hx₁, inl_notMem_ext_iff] at h1; rw [hx₂, inr_notMem_ext_iff] at h2
    have hlt : f v₁ < colorDegree G c v₁ := by have := j₂.isLt; omega
    have hnmode : ¬ ((∃ A, v₁ ∈ 𝒮.TPart A) ∨ colorDegree G c v₁ ≤ f v₁) :=
      not_or.mpr ⟨h2.2, not_le.mpr hlt⟩
    have hnotall : ¬ ∀ i : colorNeighborhood G c v₁, i.1 ∈ activeColors G c f 𝒮 v₁ :=
      fun h ↦ h1.2 (h i₁)
    have hsame : toSplitVert 𝒮 x₁ = toSplitVert 𝒮 x₂ := SplitTwinVert.ext
      ((toSplitVert_inl_of_cluster 𝒮 hx₁ hnmode).trans
        (toSplitVert_inr_of_cluster 𝒮 hx₂ hnotall).symm)
    rw [hsame]
  · rw [hx₁, hx₂] at hadjH; change v₁ = v₂ at hadjH; subst hadjH
    rw [hx₁, inr_notMem_ext_iff] at h1; rw [hx₂, inl_notMem_ext_iff] at h2
    have hlt : f v₁ < colorDegree G c v₁ := by have := j₁.isLt; omega
    have hnmode : ¬ ((∃ A, v₁ ∈ 𝒮.TPart A) ∨ colorDegree G c v₁ ≤ f v₁) :=
      not_or.mpr ⟨h1.2, not_le.mpr hlt⟩
    have hnotall : ¬ ∀ i : colorNeighborhood G c v₁, i.1 ∈ activeColors G c f 𝒮 v₁ :=
      fun h ↦ h2.2 (h i₂)
    have hsame : toSplitVert 𝒮 x₁ = toSplitVert 𝒮 x₂ := SplitTwinVert.ext
      ((toSplitVert_inr_of_cluster 𝒮 hx₁ hnotall).trans
        (toSplitVert_inl_of_cluster 𝒮 hx₂ hnmode).symm)
    rw [hsame]
  · rw [hx₁, hx₂] at hadjH; exact hadjH.elim

private lemma fromSplitVert_cluster_reach [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f) {u : V}
    (huS : u ∉ 𝒮.S) (huT : ¬ ∃ A, u ∈ 𝒮.TPart A) (hlt : f u < colorDegree G c u)
    {i₁ i₂ : colorNeighborhood G c u}
    (hi₁ : i₁.1 ∉ activeColors G c f 𝒮 u) (hi₂ : i₂.1 ∉ activeColors G c f 𝒮 u) :
    (delGraph (colorFactorGraph G c f) (𝒮.toSet ∪ isolatedS G c f 𝒮)).Reachable
      (mkDelVert (colorFactorGraph G c f) _ ((inl_notMem_ext_iff 𝒮 u i₁).mpr ⟨huS, hi₁⟩))
      (mkDelVert (colorFactorGraph G c f) _ ((inl_notMem_ext_iff 𝒮 u i₂).mpr ⟨huS, hi₂⟩)) := by
  let j₀ : Fin (colorDegree G c u - f u) := ⟨0, Nat.sub_pos_of_lt hlt⟩
  let t₀ := mkDelVert (colorFactorGraph G c f) (𝒮.toSet ∪ isolatedS G c f 𝒮)
    ((inr_notMem_ext_iff 𝒮 u j₀).mpr ⟨huS, huT⟩)
  have h1 : (delGraph (colorFactorGraph G c f) (𝒮.toSet ∪ isolatedS G c f 𝒮)).Adj
      (mkDelVert (colorFactorGraph G c f) _ ((inl_notMem_ext_iff 𝒮 u i₁).mpr ⟨huS, hi₁⟩)) t₀ := by
    rw [delGraph_adj, mkDelVert_val, mkDelVert_val]
    exact (colorFactorGraph_adj_inl_inr G c f ⟨u, i₁⟩ ⟨u, j₀⟩).mpr rfl
  have h2 : (delGraph (colorFactorGraph G c f) (𝒮.toSet ∪ isolatedS G c f 𝒮)).Adj
      t₀ (mkDelVert (colorFactorGraph G c f) _ ((inl_notMem_ext_iff 𝒮 u i₂).mpr ⟨huS, hi₂⟩)) := by
    rw [delGraph_adj, mkDelVert_val, mkDelVert_val]
    exact (colorFactorGraph_adj_inr_inl G c f ⟨u, j₀⟩ ⟨u, i₂⟩).mpr rfl
  exact h1.reachable.trans h2.reachable

private lemma fromSplitVert_endpoint_reach [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f) (y : SplitTwinVert G c f 𝒮)
    {u : V} {px : colorNeighborhood G c u ⊕ Fin 2} (hy : y.val = ⟨u, .inl px⟩)
    {col : κ} (hcolN : col ∈ colorNeighborhood G c u)
    (hm : splitEndpointMatch G c f 𝒮 u px col) :
    ∃ hnot : (.inl ⟨u, ⟨col, hcolN⟩⟩ : ColorFactorVert G c f) ∉
        (𝒮.toSet ∪ isolatedS G c f 𝒮),
      (delGraph (colorFactorGraph G c f) (𝒮.toSet ∪ isolatedS G c f 𝒮)).Reachable
        (fromSplitVert 𝒮 y) (mkDelVert (colorFactorGraph G c f) _ hnot) := by
  have hyP := y.prop; rw [isSplitTwinVert_iff, hy] at hyP
  rcases px with i | b
  · have rfl_col : i.1 = col := hm
    have hnot := (inl_notMem_ext_iff 𝒮 u ⟨col, hcolN⟩).mpr ⟨hyP.1, rfl_col ▸ hyP.2.2⟩
    refine ⟨hnot, ?_⟩
    have hfrom : fromSplitVert 𝒮 y = mkDelVert (colorFactorGraph G c f) _ hnot := by
      apply Subtype.ext; rw [fromSplitVert_inl_inl_val 𝒮 hy, mkDelVert_val]
      congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext rfl_col))
    rw [hfrom]
  · obtain ⟨i₀, hi₀, hfrom_val⟩ := fromSplitVert_inl_inr_spec 𝒮 hy
    have hcol_notA : col ∉ activeColors G c f 𝒮 u := hm
    have hnot := (inl_notMem_ext_iff 𝒮 u ⟨col, hcolN⟩).mpr ⟨hyP.1, hcol_notA⟩
    refine ⟨hnot, ?_⟩
    have hfrom_eq : fromSplitVert 𝒮 y = mkDelVert (colorFactorGraph G c f) _
        ((inl_notMem_ext_iff 𝒮 u i₀).mpr ⟨hyP.1, hi₀⟩) := by
      apply Subtype.ext; rw [hfrom_val, mkDelVert_val]
    rw [hfrom_eq]
    exact fromSplitVert_cluster_reach 𝒮 hyP.1 hyP.2.1 hyP.2.2.1 hi₀ hcol_notA

private lemma fromSplitVert_reachable [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f) {y₁ y₂ : SplitTwinVert G c f 𝒮}
    (hadj : (splitTwinGraph G c f 𝒮).Adj y₁ y₂) :
    (delGraph (colorFactorGraph G c f) (𝒮.toSet ∪ isolatedS G c f 𝒮)).Reachable
      (fromSplitVert 𝒮 y₁) (fromSplitVert 𝒮 y₂) := by
  rcases hy₁ : y₁.val with ⟨u₁, px₁ | j₁⟩ <;> rcases hy₂ : y₂.val with ⟨u₂, px₂ | j₂⟩
  · rw [splitTwinGraph_adj_of_inl hy₁ hy₂] at hadj
    rcases hadj with ⟨heq, b₁, b₂, hpx₁, hpx₂, _⟩ | ⟨hG, hm₁, hm₂⟩
    · subst heq hpx₁ hpx₂
      have hy₁P := y₁.prop; rw [isSplitTwinVert_iff, hy₁] at hy₁P
      obtain ⟨i₁, hi₁, hv₁⟩ := fromSplitVert_inl_inr_spec 𝒮 hy₁
      obtain ⟨i₂, hi₂, hv₂⟩ := fromSplitVert_inl_inr_spec 𝒮 hy₂
      have heq₁ : fromSplitVert 𝒮 y₁ = mkDelVert (colorFactorGraph G c f) _
          ((inl_notMem_ext_iff 𝒮 u₁ i₁).mpr ⟨hy₁P.1, hi₁⟩) := by
        apply Subtype.ext; rw [hv₁, mkDelVert_val]
      have heq₂ : fromSplitVert 𝒮 y₂ = mkDelVert (colorFactorGraph G c f) _
          ((inl_notMem_ext_iff 𝒮 u₁ i₂).mpr ⟨hy₁P.1, hi₂⟩) := by
        apply Subtype.ext; rw [hv₂, mkDelVert_val]
      rw [heq₁, heq₂]
      exact fromSplitVert_cluster_reach 𝒮 hy₁P.1 hy₁P.2.1 hy₁P.2.2.1 hi₁ hi₂
    · let col := c ⟨s(u₁, u₂), hG⟩
      have hcol₁ : col ∈ colorNeighborhood G c u₁ :=
        (mem_colorNeighborhood_iff).mpr ⟨u₂, hG, rfl⟩
      have hcol₂ : col ∈ colorNeighborhood G c u₂ :=
        (mem_colorNeighborhood_iff).mpr ⟨u₁, hG.symm, congrArg c (Subtype.ext Sym2.eq_swap)⟩
      obtain ⟨hnot₁, hr₁⟩ := fromSplitVert_endpoint_reach 𝒮 y₁ hy₁ hcol₁ hm₁
      obtain ⟨hnot₂, hr₂⟩ := fromSplitVert_endpoint_reach 𝒮 y₂ hy₂ hcol₂ hm₂
      have hedge : (delGraph (colorFactorGraph G c f) (𝒮.toSet ∪ isolatedS G c f 𝒮)).Adj
          (mkDelVert (colorFactorGraph G c f) _ hnot₁)
          (mkDelVert (colorFactorGraph G c f) _ hnot₂) := by
        rw [delGraph_adj, mkDelVert_val, mkDelVert_val, colorFactorGraph_adj_inl_inl]
        exact ⟨hG, rfl, rfl⟩
      exact (hr₁.trans hedge.reachable).trans hr₂.symm
  all_goals
    rcases y₁ with ⟨⟨_, _⟩, _⟩; rcases y₂ with ⟨⟨_, _⟩, _⟩
    dsimp only at hy₁ hy₂
    obtain ⟨rfl, h1⟩ := Sigma.mk.inj hy₁; obtain ⟨rfl, h2⟩ := Sigma.mk.inj hy₂
    obtain rfl := eq_of_heq h1; obtain rfl := eq_of_heq h2
    rw [splitTwinGraph_adj] at hadj; exact hadj.elim

private lemma toSplitVert_fromSplitVert_reachable [Fintype V] {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} {f : V → ℕ} (𝒮 : PaletteSystem G c f)
    (y : SplitTwinVert G c f 𝒮) :
    (splitTwinGraph G c f 𝒮).Reachable (toSplitVert 𝒮 (fromSplitVert 𝒮 y)) y := by
  have hyP := y.prop; rw [isSplitTwinVert_iff] at hyP
  rcases hy : y.val with ⟨v, (i | b) | j⟩
  · rw [hy] at hyP
    have hto := toSplitVert_inl_of_split 𝒮 (fromSplitVert_inl_inl_val 𝒮 hy) hyP.2.1
    rw [show toSplitVert 𝒮 (fromSplitVert 𝒮 y) = y from SplitTwinVert.ext (hto.trans hy.symm)]
  · rw [hy] at hyP
    obtain ⟨_, _, hfrom⟩ := fromSplitVert_inl_inr_spec 𝒮 hy
    have hnmode : ¬ ((∃ A, v ∈ 𝒮.TPart A) ∨ colorDegree G c v ≤ f v) :=
      not_or.mpr ⟨hyP.2.1, not_le.mpr hyP.2.2.1⟩
    have hto := toSplitVert_inl_of_cluster 𝒮 hfrom hnmode
    by_cases hb0 : b = 0
    · subst hb0
      rw [show toSplitVert 𝒮 (fromSplitVert 𝒮 y) = y from SplitTwinVert.ext (hto.trans hy.symm)]
    · apply Adj.reachable
      rw [splitTwinGraph_adj_of_inl hto hy]
      exact Or.inl ⟨rfl, 0, b, rfl, rfl, fun h ↦ hb0 h.symm⟩
  · rw [hy] at hyP
    have hto := toSplitVert_inr_of_iso 𝒮 (fromSplitVert_inr_val 𝒮 hy) hyP.2.2.2
    rw [show toSplitVert 𝒮 (fromSplitVert 𝒮 y) = y from SplitTwinVert.ext (hto.trans hy.symm)]

private lemma fromSplitVert_toSplitVert_reachable [Fintype V] {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} {f : V → ℕ} (𝒮 : PaletteSystem G c f)
    (x : ((⊤ : (colorFactorGraph G c f).Subgraph).deleteVerts
      (𝒮.toSet ∪ isolatedS G c f 𝒮)).verts) :
    (delGraph (colorFactorGraph G c f) (𝒮.toSet ∪ isolatedS G c f 𝒮)).Reachable
      (fromSplitVert 𝒮 (toSplitVert 𝒮 x)) x := by
  have hxnot := delVert_notMem x
  rcases hx : x.1 with ⟨v, i⟩ | ⟨v, j⟩
  · rw [hx, inl_notMem_ext_iff] at hxnot
    by_cases hmode : (∃ A, v ∈ 𝒮.TPart A) ∨ colorDegree G c v ≤ f v
    · have hfrom := fromSplitVert_inl_inl_val 𝒮 (toSplitVert_inl_of_split 𝒮 hx hmode)
      rw [show fromSplitVert 𝒮 (toSplitVert 𝒮 x) = x from Subtype.ext (hfrom.trans hx.symm)]
    · have hto := toSplitVert_inl_of_cluster 𝒮 hx hmode
      obtain ⟨i₀, hi₀, hfrom⟩ := fromSplitVert_inl_inr_spec 𝒮 hto
      have hm := not_or.mp hmode
      have hx_eq : x = mkDelVert (colorFactorGraph G c f) _
          ((inl_notMem_ext_iff 𝒮 v i).mpr hxnot) := by
        apply Subtype.ext; rw [hx, mkDelVert_val]
      have hfrom_eq : fromSplitVert 𝒮 (toSplitVert 𝒮 x) = mkDelVert (colorFactorGraph G c f) _
          ((inl_notMem_ext_iff 𝒮 v i₀).mpr ⟨hxnot.1, hi₀⟩) := by
        apply Subtype.ext; rw [hfrom, mkDelVert_val]
      rw [hfrom_eq, hx_eq]
      exact fromSplitVert_cluster_reach 𝒮 hxnot.1 hm.1 (not_le.mp hm.2) hi₀ hxnot.2
  · rw [hx, inr_notMem_ext_iff] at hxnot
    by_cases hall : ∀ i : colorNeighborhood G c v, i.1 ∈ activeColors G c f 𝒮 v
    · have hfrom := fromSplitVert_inr_val 𝒮 (toSplitVert_inr_of_iso 𝒮 hx hall)
      rw [show fromSplitVert 𝒮 (toSplitVert 𝒮 x) = x from Subtype.ext (hfrom.trans hx.symm)]
    · obtain ⟨_, _, hfrom⟩ := fromSplitVert_inl_inr_spec 𝒮 (toSplitVert_inr_of_cluster 𝒮 hx hall)
      have hadj : (delGraph (colorFactorGraph G c f) (𝒮.toSet ∪ isolatedS G c f 𝒮)).Adj
          (fromSplitVert 𝒮 (toSplitVert 𝒮 x)) x := by
        rw [delGraph_adj, hfrom, hx, colorFactorGraph_adj_inl_inr]
      exact hadj.reachable

private def rawBase {V κ : Type*} {G : SimpleGraph V} {c : G.EdgeLabeling κ} {f : V → ℕ} :
    ColorFactorVert G c f → V
  | .inl q => q.1
  | .inr q => q.1

private abbrev baseVertH {V κ : Type*} {G : SimpleGraph V} {c : G.EdgeLabeling κ} {f : V → ℕ}
    {X : Set (ColorFactorVert G c f)}
    (x : ((⊤ : (colorFactorGraph G c f).Subgraph).deleteVerts X).verts) : V :=
  rawBase x.1

private lemma card_finset_inl_not_active [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f) (v : V)
    [Fintype {i : colorNeighborhood G c v // i.1 ∉ activeColors G c f 𝒮 v}] :
    Fintype.card {i : colorNeighborhood G c v // i.1 ∉ activeColors G c f 𝒮 v} =
      colorDegree G c v - (activeColors G c f 𝒮 v).card := by
  classical
  have _hfin : Fintype (colorNeighborhood G c v) := (finite_colorNeighborhood G c v).fintype
  have hdeg : Fintype.card (colorNeighborhood G c v) = colorDegree G c v := by
    rw [colorDegree_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  let s : Finset (colorNeighborhood G c v) :=
    Finset.univ.filter fun i ↦ i.1 ∈ activeColors G c f 𝒮 v
  have hs_card : s.card = (activeColors G c f 𝒮 v).card := by
    let g : s → activeColors G c f 𝒮 v := fun i ↦ ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
    have hbij : Function.Bijective g :=
      ⟨fun a b h ↦ Subtype.ext (Subtype.ext (by simpa [g] using congrArg Subtype.val h)),
        fun ⟨k, hk⟩ ↦ ⟨⟨⟨k, mem_colorNeighborhood_of_mem_activeColors hk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩, rfl⟩⟩
    rw [← Fintype.card_coe, Fintype.card_of_bijective hbij, Fintype.card_coe]
  let e : {i : colorNeighborhood G c v // i.1 ∉ activeColors G c f 𝒮 v} ≃ ↑(Finset.univ \ s) :=
    ⟨fun i ↦ ⟨i.1, Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun h ↦ i.2 (Finset.mem_filter.mp h).2⟩⟩,
      fun i ↦ ⟨i.1, fun h ↦
        (Finset.mem_sdiff.mp i.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, hdeg, hs_card]

private def clusterFiberToRaw [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f) (v : V) (p : ColorFactorVert G c f)
    (hp : p ∉ 𝒮.toSet ∪ isolatedS G c f 𝒮) (hu : rawBase p = v) :
    {i : colorNeighborhood G c v // i.1 ∉ activeColors G c f 𝒮 v} ⊕
      Fin (colorDegree G c v - f v) :=
  match p with
  | .inl ⟨u, i⟩ => by
    dsimp only [rawBase] at hu; subst hu
    exact .inl ⟨i, ((inl_notMem_ext_iff 𝒮 u i).mp hp).2⟩
  | .inr ⟨_, j⟩ => by
    dsimp only [rawBase] at hu; subst hu
    exact .inr j

private lemma clusterFiberToRaw_inl [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f) {v : V} {p : ColorFactorVert G c f}
    (hp : p ∉ 𝒮.toSet ∪ isolatedS G c f 𝒮) (hu : rawBase p = v)
    {i : colorNeighborhood G c v} (h : p = .inl ⟨v, i⟩) :
    clusterFiberToRaw 𝒮 v p hp hu =
      .inl ⟨i, ((inl_notMem_ext_iff 𝒮 v i).mp (h ▸ hp)).2⟩ := by
  subst h; rfl

private lemma clusterFiberToRaw_inr [Fintype V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (𝒮 : PaletteSystem G c f) {v : V} {p : ColorFactorVert G c f}
    (hp : p ∉ 𝒮.toSet ∪ isolatedS G c f 𝒮) (hu : rawBase p = v)
    {j : Fin (colorDegree G c v - f v)} (h : p = .inr ⟨v, j⟩) :
    clusterFiberToRaw 𝒮 v p hp hu = .inr j := by
  subst h; rfl

private lemma odd_slice_iff_of_cluster [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} {f : V → ℕ} (𝒮 : PaletteSystem G c f)
    (hle : ∀ u, f u ≤ colorDegree G c u)
    {v : V} (hvS : v ∉ 𝒮.S) (hnT : ¬ ∃ A, v ∈ 𝒮.TPart A) (hlt : f v < colorDegree G c v)
    (hex : ∃ i : colorNeighborhood G c v, i.1 ∉ activeColors G c f 𝒮 v) :
    let X' := 𝒮.toSet ∪ isolatedS G c f 𝒮
    let W₁ := ((⊤ : (colorFactorGraph G c f).Subgraph).deleteVerts X').verts
    let W₂ := SplitTwinVert G c f 𝒮
    ∀ [Fintype W₁] [Fintype W₂],
      Odd (Finset.univ.filter fun x : W₁ ↦ baseVertH x = v).card ↔
        Odd (Finset.univ.filter fun y : W₂ ↦ y.val.1 = v).card := by
  classical
  intro X' W₁ W₂ _ _
  have _hfinN : Fintype (colorNeighborhood G c v) := (finite_colorNeighborhood G c v).fintype
  let eH : {x : W₁ // baseVertH x = v} ≃
      ({i : colorNeighborhood G c v // i.1 ∉ activeColors G c f 𝒮 v} ⊕
        Fin (colorDegree G c v - f v)) :=
    { toFun := fun ⟨x, hx⟩ ↦ clusterFiberToRaw 𝒮 v x.1 (delVert_notMem x) hx
      invFun := fun
        | .inl i =>
          ⟨mkDelVert (colorFactorGraph G c f) X' ((inl_notMem_ext_iff 𝒮 v i.1).mpr ⟨hvS, i.2⟩),
            by simp [baseVertH, rawBase, mkDelVert_val]⟩
        | .inr j =>
          ⟨mkDelVert (colorFactorGraph G c f) X' ((inr_notMem_ext_iff 𝒮 v j).mpr ⟨hvS, hnT⟩),
            by simp [baseVertH, rawBase, mkDelVert_val]⟩
      left_inv := by
        rintro ⟨x, hx⟩
        rcases h : x.1 with ⟨u, i⟩ | ⟨u, j⟩ <;>
          (have hu : u = v := (by simpa [baseVertH, rawBase, h] using hx); subst hu; dsimp only)
        · rw [clusterFiberToRaw_inl 𝒮 _ _ h]
          apply Subtype.ext; apply Subtype.ext; rw [mkDelVert_val]; exact h.symm
        · rw [clusterFiberToRaw_inr 𝒮 _ _ h]
          apply Subtype.ext; apply Subtype.ext; rw [mkDelVert_val]; exact h.symm
      right_inv := by
        rintro (i | j) <;> dsimp only
        · rw [clusterFiberToRaw_inl 𝒮 _ _ (mkDelVert_val (colorFactorGraph G c f) X'
            ((inl_notMem_ext_iff 𝒮 v i.1).mpr ⟨hvS, i.2⟩))]
        · rw [clusterFiberToRaw_inr 𝒮 _ _ (mkDelVert_val (colorFactorGraph G c f) X'
            ((inr_notMem_ext_iff 𝒮 v j).mpr ⟨hvS, hnT⟩))] }
  have hcard1 : (Finset.univ.filter fun x : W₁ ↦ baseVertH x = v).card =
      (colorDegree G c v - (activeColors G c f 𝒮 v).card) + (colorDegree G c v - f v) := by
    rw [← Fintype.card_subtype, Fintype.card_congr eH, Fintype.card_sum,
      card_finset_inl_not_active, Fintype.card_fin]
  let P := Even (f v + (activeColors G c f 𝒮 v).card)
  let eG : {y : W₂ // y.val.1 = v} ≃ {b : Fin 2 // P ∨ b = 0} :=
    { toFun := fun ⟨y, hy⟩ ↦ by
        rcases hy_eq : y.val with ⟨u, (i | b) | j⟩ <;>
          have hu : u = v := by simpa [hy_eq] using hy
        · subst hu; have hp := y.prop; rw [isSplitTwinVert_iff, hy_eq] at hp
          exact False.elim (hp.2.1.elim hnT fun hle' ↦ by dsimp only at hle'; omega)
        · subst hu; have hp := y.prop; rw [isSplitTwinVert_iff, hy_eq] at hp
          exact ⟨b, hp.2.2.2.2⟩
        · subst hu; have hp := y.prop; rw [isSplitTwinVert_iff, hy_eq] at hp
          exact False.elim (hex.elim fun i hi ↦ hi (hp.2.2.2 i))
      invFun := fun b ↦
        ⟨⟨⟨v, .inl (.inr b.1)⟩, (isSplitTwinVert_iff ..).mpr ⟨hvS, hnT, hlt, hex, b.2⟩⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨⟨u, (i | b) | j⟩, hp⟩, hy⟩ <;> (dsimp only at hy; subst hy)
        · rw [isSplitTwinVert_iff] at hp
          exact False.elim (hp.2.1.elim hnT fun hle' ↦ by dsimp only at hle'; omega)
        · rfl
        · rw [isSplitTwinVert_iff] at hp
          exact False.elim (hex.elim fun i hi ↦ hi (hp.2.2.2 i))
      right_inv := fun _ ↦ rfl }
  have hcard2 : (Finset.univ.filter fun y : W₂ ↦ y.val.1 = v).card = if P then 2 else 1 := by
    rw [← Fintype.card_subtype, Fintype.card_congr eG]
    by_cases hP : P
    · rw [ite_eq_left hP, Fintype.card_congr
        (⟨Subtype.val, fun b ↦ ⟨b, Or.inl hP⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
          {b : Fin 2 // P ∨ b = 0} ≃ Fin 2), Fintype.card_fin]
    · rw [ite_eq_right hP, Fintype.card_congr
        (⟨fun _ ↦ (), fun _ ↦ ⟨0, Or.inr rfl⟩,
          fun ⟨_, hb⟩ ↦ Subtype.ext (hb.resolve_left hP).symm, fun _ ↦ rfl⟩ :
          {b : Fin 2 // P ∨ b = 0} ≃ Unit), Fintype.card_unit]
  rw [hcard1, hcard2]
  have ha_le := card_activeColors_le_colorDegree 𝒮 v
  have hf_le := hle v
  by_cases hP : P
  · rw [ite_eq_left hP]
    rcases hP with ⟨m, hm⟩
    have hnot : ¬ Odd ((colorDegree G c v - (activeColors G c f 𝒮 v).card) +
        (colorDegree G c v - f v)) := by
      rw [Nat.not_odd_iff_even]; exact ⟨colorDegree G c v - m, by omega⟩
    exact iff_of_false hnot (by decide)
  · rw [ite_eq_right hP]
    obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hP
    exact iff_of_true ⟨colorDegree G c v - m - 1, by omega⟩ odd_one

/-- Exact odd-component identity relating `G_f^c - X_{\mathcal{S}}` and `splitTwinGraph`:
for every graph `(G, c)`, target `f` with `∀ u, f u ≤ d^c(u)`, and palette system `𝒮`,
$\mathrm{odd}(G_f^c - X_{\mathcal{S}}) = h^*(\mathcal{S}) + \sum_{v \in S} (d^c(v) - f(v))$. -/
theorem oddCompCount_paletteSystem_eq_splitTwinOddCount [Fintype V] {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} {f : V → ℕ} (hle : ∀ u, f u ≤ colorDegree G c u)
    (𝒮 : PaletteSystem G c f) :
    oddCompCount (colorFactorGraph G c f) 𝒮.toSet =
      splitTwinOddCount G c f 𝒮 + ∑ v ∈ 𝒮.S, (colorDegree G c v - f v) := by
  classical
  rw [oddCompCount_paletteSystem_eq_add_s 𝒮, oddCompCount_def, splitTwinOddCount_def]
  congr 1
  let X' := 𝒮.toSet ∪ isolatedS G c f 𝒮
  let H' := delGraph (colorFactorGraph G c f) X'
  let G' := splitTwinGraph G c f 𝒮
  let W₁ := ((⊤ : (colorFactorGraph G c f).Subgraph).deleteVerts X').verts
  let W₂ := SplitTwinVert G c f 𝒮
  have _hfinN : ∀ v : V, Finite (colorNeighborhood G c v) := fun v ↦
    (finite_colorNeighborhood G c v).to_subtype
  have _hfin1 : Finite (ColorFactorVert G c f) := finite_colorFactorVert G c f
  have _hfinW₁ : Finite W₁ := Subtype.finite
  have _hfinW₂ : Finite W₂ :=
    Finite.of_injective SplitTwinVert.val (fun _ _ h ↦ SplitTwinVert.ext h)
  have _hft1 : Fintype W₁ := Fintype.ofFinite W₁
  have _hft2 : Fintype W₂ := Fintype.ofFinite W₂
  have hwalk_to : ∀ (x₁ x₂ : W₁) (p : H'.Walk x₁ x₂),
      G'.connectedComponentMk (toSplitVert 𝒮 x₁) = G'.connectedComponentMk (toSplitVert 𝒮 x₂) := by
    intro x₁ x₂ p; induction p with
    | nil => rfl
    | @cons _ _ _ h _ ih => exact (ConnectedComponent.sound (toSplitVert_reachable 𝒮 h)).trans ih
  have hwalk_from : ∀ (y₁ y₂ : W₂) (p : G'.Walk y₁ y₂),
      H'.connectedComponentMk (fromSplitVert 𝒮 y₁) =
        H'.connectedComponentMk (fromSplitVert 𝒮 y₂) := by
    intro y₁ y₂ p; induction p with
    | nil => rfl
    | @cons _ _ _ h _ ih => exact (ConnectedComponent.sound (fromSplitVert_reachable 𝒮 h)).trans ih
  let compEquiv : H'.ConnectedComponent ≃ G'.ConnectedComponent :=
    { toFun := ConnectedComponent.lift (fun x ↦ G'.connectedComponentMk (toSplitVert 𝒮 x))
        (fun x₁ x₂ p _ ↦ hwalk_to x₁ x₂ p)
      invFun := ConnectedComponent.lift (fun y ↦ H'.connectedComponentMk (fromSplitVert 𝒮 y))
        (fun y₁ y₂ p _ ↦ hwalk_from y₁ y₂ p)
      left_inv := ConnectedComponent.ind fun x ↦
        ConnectedComponent.sound (fromSplitVert_toSplitVert_reachable 𝒮 x)
      right_inv := ConnectedComponent.ind fun y ↦
        ConnectedComponent.sound (toSplitVert_fromSplitVert_reachable 𝒮 y) }
  have hmem_to : ∀ (C : H'.ConnectedComponent) (x : W₁),
      toSplitVert 𝒮 x ∈ (compEquiv C).supp ↔ x ∈ C.supp := by
    intro C x; rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.mem_supp_iff]
    change compEquiv (H'.connectedComponentMk x) = compEquiv C ↔ _
    exact compEquiv.apply_eq_iff_eq
  have hmem_from : ∀ (C : H'.ConnectedComponent) (y : W₂),
      y ∈ (compEquiv C).supp ↔ fromSplitVert 𝒮 y ∈ C.supp := by
    intro C y; rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.mem_supp_iff]
    change G'.connectedComponentMk y = compEquiv C ↔ _
    rw [← compEquiv.symm_apply_eq]; rfl
  have hodd_iff : ∀ C : H'.ConnectedComponent, Odd C.supp.ncard ↔ Odd (compEquiv C).supp.ncard := by
    intro C
    let hSlice (v : V) := Finset.univ.filter fun x : W₁ ↦ x ∈ C.supp ∧ baseVertH x = v
    let gSlice (v : V) := Finset.univ.filter fun y : W₂ ↦ y ∈ (compEquiv C).supp ∧ y.val.1 = v
    have hcardC : C.supp.ncard = ∑ v : V, (hSlice v).card := by
      have hset : C.supp = ↑(Finset.univ.filter fun x : W₁ ↦ x ∈ C.supp) := by ext x; simp
      rw [hset, Set.ncard_coe_finset, Finset.card_eq_sum_card_fiberwise (f := baseVertH)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ ↦ congrArg Finset.card ?_
      ext x; simp only [hSlice, Finset.mem_filter, Finset.mem_univ, true_and]
    have hcardG : (compEquiv C).supp.ncard = ∑ v : V, (gSlice v).card := by
      have hset :
          (compEquiv C).supp = ↑(Finset.univ.filter fun y : W₂ ↦ y ∈ (compEquiv C).supp) := by
        ext y; simp
      rw [hset, Set.ncard_coe_finset, Finset.card_eq_sum_card_fiberwise (f := fun y : W₂ ↦ y.val.1)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ ↦ congrArg Finset.card ?_
      ext y; simp only [gSlice, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hcardC, hcardG, Finset.odd_sum_iff_odd_card_odd, Finset.odd_sum_iff_odd_card_odd]
    suffices hcard_eq : (Finset.univ.filter fun v : V ↦ Odd (hSlice v).card).card =
        (Finset.univ.filter fun v : V ↦ Odd (gSlice v).card).card by
      rw [hcard_eq]
    refine congrArg Finset.card (Finset.filter_congr fun v _ ↦ ?_)
    by_cases hvS : v ∈ 𝒮.S
    · have h1 : hSlice v = ∅ := Finset.filter_eq_empty_iff.mpr fun x _ hx ↦ by
        rcases h : x.1 with ⟨u, i⟩ | ⟨u, j⟩ <;>
          (have hu : u = v := (by simpa [baseVertH, rawBase, h] using hx.2); subst hu)
        · exact ((inl_notMem_ext_iff 𝒮 u i).mp (h ▸ delVert_notMem x)).1 hvS
        · exact ((inr_notMem_ext_iff 𝒮 u j).mp (h ▸ delVert_notMem x)).1 hvS
      have h2 : gSlice v = ∅ := Finset.filter_eq_empty_iff.mpr fun y _ hy ↦
        y.prop.1 (hy.2.symm ▸ hvS)
      rw [h1, h2, Finset.card_empty, Finset.card_empty]
    · by_cases hmode : (∃ A, v ∈ 𝒮.TPart A) ∨ colorDegree G c v ≤ f v
      · have hbij : (hSlice v).card = (gSlice v).card := by
          refine Finset.card_bij (fun x _ ↦ toSplitVert 𝒮 x) ?_ ?_ ?_
          · intro x hx; rw [Finset.mem_filter] at hx ⊢
            refine ⟨Finset.mem_univ _, (hmem_to C x).mpr hx.2.1, ?_⟩
            rcases h : x.1 with ⟨u, i⟩ | ⟨u, j⟩ <;>
              (have hu : u = v := (by simpa [baseVertH, rawBase, h] using hx.2.2); subst hu)
            · rw [toSplitVert_inl_of_split 𝒮 h hmode]
            · exact False.elim (hmode.elim
                ((inr_notMem_ext_iff 𝒮 u j).mp (h ▸ delVert_notMem x)).2
                fun _ ↦ by have := j.isLt; omega)
          · intro x₁ hx₁ x₂ hx₂ heq
            have hx_eq : ∀ x ∈ hSlice v, fromSplitVert 𝒮 (toSplitVert 𝒮 x) = x := by
              intro x hx; rw [Finset.mem_filter] at hx
              rcases h : x.1 with ⟨u, i⟩ | ⟨u, j⟩ <;>
                (have hu : u = v := (by simpa [baseVertH, rawBase, h] using hx.2.2); subst hu)
              · exact Subtype.ext ((fromSplitVert_inl_inl_val 𝒮
                  (toSplitVert_inl_of_split 𝒮 h hmode)).trans h.symm)
              · exact False.elim (hmode.elim
                  ((inr_notMem_ext_iff 𝒮 u j).mp (h ▸ delVert_notMem x)).2
                  fun _ ↦ by have := j.isLt; omega)
            exact (hx_eq x₁ hx₁).symm.trans ((congrArg (fromSplitVert 𝒮) heq).trans (hx_eq x₂ hx₂))
          · intro y hy; rw [Finset.mem_filter] at hy
            rcases hy_eq : y.val with ⟨u, (i | b) | j⟩ <;>
              (have hu : u = v := (by simpa [hy_eq] using hy.2.2); subst hu)
            · refine ⟨fromSplitVert 𝒮 y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (hmem_from C y).mp hy.2.1,
                by simp [baseVertH, rawBase, fromSplitVert_inl_inl_val 𝒮 hy_eq]⟩,
                SplitTwinVert.ext ((toSplitVert_inl_of_split 𝒮
                  (fromSplitVert_inl_inl_val 𝒮 hy_eq) hmode).trans hy_eq.symm)⟩
            · have hp := y.prop; rw [isSplitTwinVert_iff, hy_eq] at hp; dsimp only at hp
              exact False.elim (hmode.elim hp.2.1 fun hle' ↦ by have := hp.2.2.1; omega)
            · have hp := y.prop; rw [isSplitTwinVert_iff, hy_eq] at hp; dsimp only at hp
              exact False.elim (hmode.elim hp.2.1 fun hle' ↦ by have := hp.2.2.1; omega)
        rw [hbij]
      · have hm := not_or.mp hmode
        by_cases hall : ∀ i : colorNeighborhood G c v, i.1 ∈ activeColors G c f 𝒮 v
        · have hbij : (hSlice v).card = (gSlice v).card := by
            refine Finset.card_bij (fun x _ ↦ toSplitVert 𝒮 x) ?_ ?_ ?_
            · intro x hx; rw [Finset.mem_filter] at hx ⊢
              refine ⟨Finset.mem_univ _, (hmem_to C x).mpr hx.2.1, ?_⟩
              rcases h : x.1 with ⟨u, i⟩ | ⟨u, j⟩ <;>
                (have hu : u = v := (by simpa [baseVertH, rawBase, h] using hx.2.2); subst hu)
              · exact absurd (hall i) ((inl_notMem_ext_iff 𝒮 u i).mp (h ▸ delVert_notMem x)).2
              · rw [toSplitVert_inr_of_iso 𝒮 h hall]
            · intro x₁ hx₁ x₂ hx₂ heq
              have hx_eq : ∀ x ∈ hSlice v, fromSplitVert 𝒮 (toSplitVert 𝒮 x) = x := by
                intro x hx; rw [Finset.mem_filter] at hx
                rcases h : x.1 with ⟨u, i⟩ | ⟨u, j⟩ <;>
                  (have hu : u = v := (by simpa [baseVertH, rawBase, h] using hx.2.2); subst hu)
                · exact absurd (hall i) ((inl_notMem_ext_iff 𝒮 u i).mp (h ▸ delVert_notMem x)).2
                · exact Subtype.ext ((fromSplitVert_inr_val 𝒮
                    (toSplitVert_inr_of_iso 𝒮 h hall)).trans h.symm)
              exact (hx_eq x₁ hx₁).symm.trans
                ((congrArg (fromSplitVert 𝒮) heq).trans (hx_eq x₂ hx₂))
            · intro y hy; rw [Finset.mem_filter] at hy
              rcases hy_eq : y.val with ⟨u, (i | b) | j⟩ <;>
                (have hu : u = v := (by simpa [hy_eq] using hy.2.2); subst hu)
              · have hp := y.prop; rw [isSplitTwinVert_iff, hy_eq] at hp; dsimp only at hp
                exact absurd (hall i) hp.2.2
              · have hp := y.prop; rw [isSplitTwinVert_iff, hy_eq] at hp; dsimp only at hp
                exact absurd (hall hp.2.2.2.1.choose) hp.2.2.2.1.choose_spec
              · refine ⟨fromSplitVert 𝒮 y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (hmem_from C y).mp hy.2.1,
                  by simp [baseVertH, rawBase, fromSplitVert_inr_val 𝒮 hy_eq]⟩,
                  SplitTwinVert.ext ((toSplitVert_inr_of_iso 𝒮
                    (fromSplitVert_inr_val 𝒮 hy_eq) hall).trans hy_eq.symm)⟩
          rw [hbij]
        · have hex := not_forall.mp hall
          let x₀ : W₁ := mkDelVert (colorFactorGraph G c f) X'
            ((inl_notMem_ext_iff 𝒮 v hex.choose).mpr ⟨hvS, hex.choose_spec⟩)
          have hreach_x : ∀ x : W₁, baseVertH x = v →
              H'.connectedComponentMk x = H'.connectedComponentMk x₀ := by
            intro x hbx; apply compEquiv.injective
            change G'.connectedComponentMk (toSplitVert 𝒮 x) =
              G'.connectedComponentMk (toSplitVert 𝒮 x₀)
            congr 1; apply SplitTwinVert.ext
            have hto₀ := toSplitVert_inl_of_cluster 𝒮 (x := x₀) (mkDelVert_val ..) hmode
            rcases h : x.1 with ⟨u, i⟩ | ⟨u, j⟩ <;>
              (have hu : u = v := (by simpa [baseVertH, rawBase, h] using hbx); subst hu)
            · exact (toSplitVert_inl_of_cluster 𝒮 h hmode).trans hto₀.symm
            · exact (toSplitVert_inr_of_cluster 𝒮 h hall).trans hto₀.symm
          have hreach_y : ∀ y : W₂, y.val.1 = v →
              H'.connectedComponentMk (fromSplitVert 𝒮 y) = H'.connectedComponentMk x₀ := by
            intro y hby; rcases hy_eq : y.val with ⟨u, (i | b) | j⟩ <;>
              (have hu : u = v := (by simpa [hy_eq] using hby); subst hu)
            · have hp := y.prop; rw [isSplitTwinVert_iff, hy_eq] at hp; dsimp only at hp
              exact False.elim (hmode hp.2.1)
            · obtain ⟨_, _, hfrom⟩ := fromSplitVert_inl_inr_spec 𝒮 hy_eq
              exact hreach_x (fromSplitVert 𝒮 y) (by simp [baseVertH, rawBase, hfrom])
            · have hp := y.prop; rw [isSplitTwinVert_iff, hy_eq] at hp; dsimp only at hp
              exact False.elim (hall hp.2.2.2)
          by_cases hx₀C : x₀ ∈ C.supp
          · have hh : hSlice v = Finset.univ.filter fun x : W₁ ↦ baseVertH x = v := by
              ext x; simp only [hSlice, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h ↦ h.2, fun hbx ↦ ⟨by
                rw [ConnectedComponent.mem_supp_iff, hreach_x x hbx]
                exact (ConnectedComponent.mem_supp_iff C x₀).mp hx₀C, hbx⟩⟩
            have hg : gSlice v = Finset.univ.filter fun y : W₂ ↦ y.val.1 = v := by
              ext y; simp only [gSlice, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h ↦ h.2, fun hby ↦ ⟨by
                rw [hmem_from, ConnectedComponent.mem_supp_iff, hreach_y y hby]
                exact (ConnectedComponent.mem_supp_iff C x₀).mp hx₀C, hby⟩⟩
            rw [hh, hg]
            exact odd_slice_iff_of_cluster 𝒮 hle hvS hm.1 (not_le.mp hm.2) hex
          · have hh : hSlice v = ∅ := Finset.filter_eq_empty_iff.mpr fun x _ hx ↦ hx₀C <| by
              rw [ConnectedComponent.mem_supp_iff, ← hreach_x x hx.2]
              exact (ConnectedComponent.mem_supp_iff C x).mp hx.1
            have hg : gSlice v = ∅ := Finset.filter_eq_empty_iff.mpr fun y _ hy ↦ hx₀C <| by
              rw [ConnectedComponent.mem_supp_iff, ← hreach_y y hy.2]
              exact (ConnectedComponent.mem_supp_iff C _).mp ((hmem_from C y).mp hy.1)
            rw [hh, hg, Finset.card_empty, Finset.card_empty]
  have hodd_set : G'.oddComponents = compEquiv '' H'.oddComponents := by
    ext K; constructor
    · intro hK; refine ⟨compEquiv.symm K, ?_, compEquiv.apply_symm_apply K⟩
      change Odd (compEquiv.symm K).supp.ncard
      rwa [hodd_iff (compEquiv.symm K), compEquiv.apply_symm_apply]
    · rintro ⟨C, hC, rfl⟩; exact (hodd_iff C).mp hC
  rw [hodd_set, Set.ncard_image_of_injective _ compEquiv.injective]

/-- **Repaired Theorem 3** (Section 2.3): a finite edge-coloured graph `(G, c)` has a properly
coloured `f`-factor if and only if $f(u) \le d^c(u)$ for every vertex $u$ and every palette system
$\mathcal{S} = (S, T, W)$ satisfies
$h^*(\mathcal{S}) \le \sum_{u \in S} f(u) + \sum_{u \in T} (d^c(u) - f(u) + |A_u|) +
\sum_{u \in W} |A_u|$. -/
theorem hasProperlyColoredFFactor_iff_forall_splitTwin [Fintype V] (G : SimpleGraph V)
    (c : G.EdgeLabeling κ) (f : V → ℕ) :
    HasProperlyColoredFFactor G c f ↔
      (∀ u, f u ≤ colorDegree G c u) ∧
        ∀ 𝒮 : PaletteSystem G c f,
          splitTwinOddCount G c f 𝒮 ≤
            ∑ v ∈ 𝒮.S, f v +
              ∑ v ∈ 𝒮.tVerts, (colorDegree G c v - f v + (activeColors G c f 𝒮 v).card) +
              ∑ v ∈ 𝒮.wVerts, (activeColors G c f 𝒮 v).card := by
  rw [hasProperlyColoredFFactor_iff_forall_paletteSystem]
  refine and_congr_right fun hle ↦ forall_congr' fun 𝒮 ↦ ?_
  rw [isTutteViolator_iff_ncard_lt_oddCompCount, not_lt,
    oddCompCount_paletteSystem_eq_splitTwinOddCount hle 𝒮, card_paletteSystem_toSet 𝒮]
  have hsumS : ∑ v ∈ 𝒮.S, colorDegree G c v =
      ∑ v ∈ 𝒮.S, f v + ∑ v ∈ 𝒮.S, (colorDegree G c v - f v) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by have := hle v; omega
  rw [hsumS]; omega

/-- Non-vacuity witness: `figGfcGraph` with `figGfcColoring` and `figGfcTarget` satisfies the
repaired split-twin condition of `hasProperlyColoredFFactor_iff_forall_splitTwin`. -/
theorem witness_satisfies_forall_splitTwin :
    ∃ (G : SimpleGraph (Fin 5)) (c : G.EdgeLabeling (Fin 3)) (f : Fin 5 → ℕ),
      (∀ u, f u ≤ colorDegree G c u) ∧
        ∀ 𝒮 : PaletteSystem G c f,
          splitTwinOddCount G c f 𝒮 ≤
            ∑ v ∈ 𝒮.S, f v +
              ∑ v ∈ 𝒮.tVerts, (colorDegree G c v - f v + (activeColors G c f 𝒮 v).card) +
              ∑ v ∈ 𝒮.wVerts, (activeColors G c f 𝒮 v).card := by
  obtain ⟨G, c, f, h⟩ := exists_hasProperlyColoredFFactor_witness
  exact ⟨G, c, f, (hasProperlyColoredFFactor_iff_forall_splitTwin G c f).mp h⟩

end RepairedTheorem3

end Papers.arxiv_2311_09042
