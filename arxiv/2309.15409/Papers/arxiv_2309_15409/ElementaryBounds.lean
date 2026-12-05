module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Henning, Sandi Klavžar, Elżbieta
   Kleszcz, Monika Pilśniak, "The Sierpi\'{n}ski Domination Number", arXiv:2309.15409,
   https://arxiv.org/abs/2309.15409. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_15409.Defs
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# General Lower and Upper Bounds on the Sierpiński Domination Number

This module formalizes Section 2 (`main.tex:130-167`) of
Michael A. Henning, Sandi Klavžar, Elżbieta Kleszcz, and Monika Pilśniak,
*The Sierpiński Domination Number* (`arXiv:2309.15409v1`):

* **Theorem 2.1** (`thm:elementary`, `main.tex:135-144`): For any graphs $G$ and $H$,
  $n(G)\gamma(H) - m(G) \le \gamma_{\mathrm{S}}(G, H) \le \Gamma_{\mathrm{S}}(G, H) \le
  n(G)\gamma(H)$.
* **Theorem 2.2** (`thm:equ-upper`, `main.tex:148-156`): For a graph $G$ with at least one edge
  and a nonempty graph $H$, equality $\Gamma_{\mathrm{S}}(G, H) = n(G)\gamma(H)$ holds if and only
  if there exists $x \in V(H)$ such that $\gamma(H|x) = \gamma(H)$ (with edgeless counterexample
  `upperSierpinskiDominationNumber_eq_card_mul_iff_counterexample_edgeless`).
* **Proposition 2.3** (`main.tex:160-166`): If $\Delta(G) < n(H)$ and $\gamma(H) = 1$, then
  $\Gamma_{\mathrm{S}}(G, H) = \gamma_{\mathrm{S}}(G, H) = n(G)$.
-/

public section

namespace Papers.arxiv_2309_15409

open SimpleGraph

variable {V W : Type*}

/-! ## Theorem 2.1: Elementary Lower and Upper Bounds (`main.tex:135-144`) -/

/-- For any graphs $G$ and $H$ and any function $f : V(G) \to V(H)$,
$n(G)\gamma(H) \le \gamma(G \otimes_f H) + m(G)$ (`thm:elementary`, `main.tex:135-144`). -/
theorem card_mul_dominationNumber_le_dominationNumber_sierpinskiProduct_add_card_edgeFinset
    [Fintype V] [Fintype W] (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    (f : V → W) :
    Fintype.card V * H.dominationNumber ≤
      (sierpinskiProduct G H f).dominationNumber + G.edgeFinset.card := by
  classical
  obtain ⟨D, hD, hDcard⟩ :=
    (sierpinskiProduct G H f).exists_isDominatingSet_card_eq_dominationNumber
  let badDarts : Finset G.Dart :=
    Finset.univ.filter fun d : G.Dart ↦ (d.fst, f d.snd) ∉ D ∧ (d.snd, f d.fst) ∈ D
  have hlayer : ∀ g : V,
      H.dominationNumber ≤
        (layerSlice D g).card + (badDarts.filter fun d ↦ d.fst = g).card := by
    intro g
    let B : Finset W := (badDarts.filter fun d ↦ d.fst = g).image fun d ↦ f d.snd
    have hdom : H.IsDominatingSet ((layerSlice D g ∪ B : Finset W) : Set W) := by
      intro w hw
      have hw_not_slice : w ∉ layerSlice D g := fun h ↦
        hw (Finset.mem_coe.mpr (Finset.mem_union_left _ h))
      have hw_not_B : w ∉ B := fun h ↦ hw (Finset.mem_coe.mpr (Finset.mem_union_right _ h))
      rcases mem_or_adj_or_type2_of_isDominatingSet_sierpinskiProduct hD g w with
        (hmem | ⟨w', hw', hadj⟩) | ⟨g', hadj, rfl, hfg⟩
      · exact (hw_not_slice hmem).elim
      · exact ⟨w', Finset.mem_coe.mpr (Finset.mem_union_left _ hw'), hadj.symm⟩
      · let d : G.Dart := ⟨(g, g'), hadj⟩
        have hd_bad : d ∈ badDarts := by
          simp only [badDarts, Finset.mem_filter, Finset.mem_univ, true_and, d]
          exact ⟨by simpa using hw_not_slice, by simpa using hfg⟩
        have hd_filt : d ∈ badDarts.filter fun d' ↦ d'.fst = g :=
          Finset.mem_filter.mpr ⟨hd_bad, rfl⟩
        have hmem_B : f g' ∈ B := Finset.mem_image_of_mem (fun d' : G.Dart ↦ f d'.snd) hd_filt
        exact (hw_not_B hmem_B).elim
    calc
      H.dominationNumber ≤ (layerSlice D g ∪ B).card :=
        H.dominationNumber_le_of_isDominatingSet hdom
      _ ≤ (layerSlice D g).card + B.card := Finset.card_union_le _ _
      _ ≤ (layerSlice D g).card + (badDarts.filter fun d ↦ d.fst = g).card :=
        Nat.add_le_add_left Finset.card_image_le _
  have hsum_bad : (∑ g : V, (badDarts.filter fun d ↦ d.fst = g).card) = badDarts.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext d
      simp
    · intro g₁ _ g₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro d hd₁ hd₂
      simp only [Finset.mem_filter] at hd₁ hd₂
      exact hne (hd₁.2.symm.trans hd₂.2)
  have hinj : Set.InjOn SimpleGraph.Dart.edge (badDarts : Set G.Dart) := by
    intro d₁ hd₁ d₂ hd₂ hedge
    rw [SimpleGraph.dart_edge_eq_iff] at hedge
    rcases hedge with rfl | rfl
    · rfl
    · simp only [badDarts, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
      exact (hd₁.1 hd₂.2).elim
  have hsub_edge : badDarts.image SimpleGraph.Dart.edge ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨d, _, rfl⟩
    exact SimpleGraph.mem_edgeFinset.mpr d.edge_mem
  have hbad_le : badDarts.card ≤ G.edgeFinset.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub_edge
  calc
    Fintype.card V * H.dominationNumber = ∑ _g : V, H.dominationNumber := by simp
    _ ≤ ∑ g : V, ((layerSlice D g).card + (badDarts.filter fun d ↦ d.fst = g).card) :=
      Finset.sum_le_sum fun g _ ↦ hlayer g
    _ = (∑ g : V, (layerSlice D g).card) +
          ∑ g : V, (badDarts.filter fun d ↦ d.fst = g).card := Finset.sum_add_distrib
    _ = (sierpinskiProduct G H f).dominationNumber + badDarts.card := by
      rw [sum_card_layerSlice, hDcard, hsum_bad]
    _ ≤ (sierpinskiProduct G H f).dominationNumber + G.edgeFinset.card :=
      Nat.add_le_add_left hbad_le _

/-- The lower bound of Theorem 2.1 (`thm:elementary`, `main.tex:135-144`):
$n(G)\gamma(H) - m(G) \le \gamma_{\mathrm{S}}(G, H)$. -/
theorem card_mul_dominationNumber_sub_card_edgeFinset_le_sierpinskiDominationNumber
    [Fintype V] [Fintype W] [Nonempty (V → W)] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) :
    Fintype.card V * H.dominationNumber - G.edgeFinset.card ≤
      sierpinskiDominationNumber G H := by
  rw [le_sierpinskiDominationNumber_iff]
  intro f
  have h := card_mul_dominationNumber_le_dominationNumber_sierpinskiProduct_add_card_edgeFinset
    G H f
  omega

/-- The upper bound of Theorem 2.1 (`thm:elementary`, `main.tex:135-144`):
$\Gamma_{\mathrm{S}}(G, H) \le n(G)\gamma(H)$. -/
theorem upperSierpinskiDominationNumber_le_card_mul_dominationNumber
    [Fintype V] [Fintype W] [Nonempty (V → W)] (G : SimpleGraph V) (H : SimpleGraph W) :
    upperSierpinskiDominationNumber G H ≤ Fintype.card V * H.dominationNumber := by
  rw [upperSierpinskiDominationNumber_le_iff]
  exact dominationNumber_sierpinskiProduct_le_card_mul G H

/-- Theorem 2.1 (`thm:elementary`, `main.tex:135-144`): For any graphs $G$ and $H$,
$n(G)\gamma(H) - m(G) \le \gamma_{\mathrm{S}}(G, H) \le \Gamma_{\mathrm{S}}(G, H) \le
n(G)\gamma(H)$. -/
theorem sierpinskiDominationNumber_elementary_bounds
    [Fintype V] [Fintype W] [Nonempty (V → W)] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) :
    Fintype.card V * H.dominationNumber - G.edgeFinset.card ≤
        sierpinskiDominationNumber G H ∧
      sierpinskiDominationNumber G H ≤ upperSierpinskiDominationNumber G H ∧
      upperSierpinskiDominationNumber G H ≤ Fintype.card V * H.dominationNumber :=
  ⟨card_mul_dominationNumber_sub_card_edgeFinset_le_sierpinskiDominationNumber G H,
    sierpinskiDominationNumber_le_upperSierpinskiDominationNumber G H,
    upperSierpinskiDominationNumber_le_card_mul_dominationNumber G H⟩

/-! ## Theorem 2.2: Characterization of Equality in the Upper Bound (`main.tex:148-156`) -/

/-- If there exists $x \in V(H)$ with $\gamma(H|x) = \gamma(H)$, then
$\Gamma_{\mathrm{S}}(G, H) = n(G)\gamma(H)$ (`thm:equ-upper`, `main.tex:148-154`). -/
theorem upperSierpinskiDominationNumber_eq_card_mul_of_exists_relVertexDominationNumber_eq
    [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (h : ∃ x : W, relVertexDominationNumber H x = H.dominationNumber) :
    upperSierpinskiDominationNumber G H = Fintype.card V * H.dominationNumber := by
  classical
  rcases h with ⟨x, hx⟩
  have : Nonempty (V → W) := ⟨fun _ ↦ x⟩
  apply le_antisymm (upperSierpinskiDominationNumber_le_card_mul_dominationNumber G H)
  let f : V → W := fun _ ↦ x
  refine le_trans ?_ (le_upperSierpinskiDominationNumber G H f)
  obtain ⟨D, hD, hDcard⟩ :=
    (sierpinskiProduct G H f).exists_isDominatingSet_card_eq_dominationNumber
  have hlayer : ∀ g : V, H.dominationNumber ≤ (layerSlice D g).card := by
    intro g
    have hsub : H.IsSubsetDominatingSet (({x} : Set W)ᶜ) (layerSlice D g : Set W) := by
      rw [isSubsetDominatingSet_iff]
      intro w hw
      have hwx : w ≠ x := by simpa using hw
      rcases mem_or_adj_or_type2_of_isDominatingSet_sierpinskiProduct hD g w with
        h1 | ⟨g', _, hwf, _⟩
      · exact h1
      · exact (hwx hwf).elim
    rw [← hx, relVertexDominationNumber_def]
    exact H.subsetDominationNumber_le_of_isSubsetDominatingSet hsub
  calc
    Fintype.card V * H.dominationNumber = ∑ _g : V, H.dominationNumber := by simp
    _ ≤ ∑ g : V, (layerSlice D g).card := Finset.sum_le_sum fun g _ ↦ hlayer g
    _ = (sierpinskiProduct G H f).dominationNumber := by rw [sum_card_layerSlice, hDcard]

/-- If $G$ has at least one edge and $\gamma(H|x) < \gamma(H)$ for all $x \in V(H)$, then
$\Gamma_{\mathrm{S}}(G, H) < n(G)\gamma(H)$ (`thm:equ-upper`, `main.tex:155-156`). -/
theorem upperSierpinskiDominationNumber_lt_card_mul_of_forall_relVertexDominationNumber_lt
    [Fintype V] [Fintype W] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : ∃ g₁ g₂ : V, G.Adj g₁ g₂)
    (hH : ∀ x : W, relVertexDominationNumber H x < H.dominationNumber) :
    upperSierpinskiDominationNumber G H < Fintype.card V * H.dominationNumber := by
  classical
  rcases hG with ⟨g₁, g₂, hadj⟩
  have hne : g₁ ≠ g₂ := G.ne_of_adj hadj
  obtain ⟨f, hf⟩ := exists_eq_upperSierpinskiDominationNumber G H
  rw [← hf]
  obtain ⟨S₁, hS₁, hS₁_card⟩ :=
    H.exists_isSubsetDominatingSet_card_eq_subsetDominationNumber (({f g₂} : Set W)ᶜ)
  have hS₁_lt : S₁.card < H.dominationNumber := by
    rw [hS₁_card, ← relVertexDominationNumber_def]
    exact hH (f g₂)
  let D₁ : Finset W := insert (f g₂) S₁
  have hD₁_card : D₁.card ≤ H.dominationNumber := by
    have hle : D₁.card ≤ S₁.card + 1 := Finset.card_insert_le _ _
    omega
  have hD₁_mem : f g₂ ∈ D₁ := Finset.mem_insert_self _ _
  have hD₁_dom : ∀ w : W, w ∈ D₁ ∨ ∃ w' ∈ D₁, H.Adj w' w := by
    intro w
    by_cases hw : w = f g₂
    · subst hw
      exact Or.inl hD₁_mem
    · have hw' : w ∈ (({f g₂} : Set W)ᶜ) := by simpa using hw
      rcases (H.isSubsetDominatingSet_iff _ _).mp hS₁ w hw' with hmem | ⟨w', hw', hadj'⟩
      · exact Or.inl (Finset.mem_insert_of_mem hmem)
      · exact Or.inr ⟨w', Finset.mem_insert_of_mem hw', hadj'⟩
  obtain ⟨D₂, hD₂, hD₂_card⟩ :=
    H.exists_isSubsetDominatingSet_card_eq_subsetDominationNumber (({f g₁} : Set W)ᶜ)
  have hD₂_lt : D₂.card < H.dominationNumber := by
    rw [hD₂_card, ← relVertexDominationNumber_def]
    exact hH (f g₁)
  obtain ⟨DH, hDH, hDH_card⟩ := H.exists_isDominatingSet_card_eq_dominationNumber
  let D : V → Finset W := fun g ↦ if g = g₂ then D₂ else if g = g₁ then D₁ else DH
  have hdom : (sierpinskiProduct G H f).IsDominatingSet (layerBiUnion D : Set (V × W)) := by
    rw [isDominatingSet_layerBiUnion_iff]
    intro g w
    by_cases hg₂ : g = g₂
    · subst hg₂
      simp only [D, ↓reduceIte]
      by_cases hw : w = f g₁
      · subst hw
        refine Or.inr ⟨g₁, hadj.symm, rfl, ?_⟩
        simp [hne, hD₁_mem]
      · have hw' : w ∈ (({f g₁} : Set W)ᶜ) := by simpa using hw
        exact Or.inl ((H.isSubsetDominatingSet_iff _ _).mp hD₂ w hw')
    · by_cases hg₁ : g = g₁
      · subst hg₁
        simp only [D, hg₂, ↓reduceIte]
        exact Or.inl (hD₁_dom w)
      · simp only [D, hg₂, hg₁, ↓reduceIte]
        by_cases hw : w ∈ DH
        · exact Or.inl (Or.inl hw)
        · obtain ⟨w', hw', hadj'⟩ := hDH w hw
          exact Or.inl (Or.inr ⟨w', hw', hadj'.symm⟩)
  have hsum_lt : (layerBiUnion D).card < Fintype.card V * H.dominationNumber := by
    rw [card_layerBiUnion]
    calc
      ∑ g : V, (D g).card < ∑ _g : V, H.dominationNumber := by
        refine Finset.sum_lt_sum (fun g _ ↦ ?_) ⟨g₂, Finset.mem_univ g₂, ?_⟩
        · dsimp [D]
          split_ifs
          · exact le_of_lt hD₂_lt
          · exact hD₁_card
          · exact le_of_eq hDH_card
        · simp [D, hD₂_lt]
      _ = Fintype.card V * H.dominationNumber := by simp
  exact lt_of_le_of_lt
    ((sierpinskiProduct G H f).dominationNumber_le_of_isDominatingSet hdom) hsum_lt

/-- Theorem 2.2 (`thm:equ-upper`, `main.tex:148-156`): For a graph $G$ with at least one edge and a
nonempty graph $H$, $\Gamma_{\mathrm{S}}(G, H) = n(G)\gamma(H)$ if and only if there exists
$x \in V(H)$ such that $\gamma(H|x) = \gamma(H)$. -/
theorem upperSierpinskiDominationNumber_eq_card_mul_iff
    [Fintype V] [Fintype W] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : ∃ g₁ g₂ : V, G.Adj g₁ g₂) :
    upperSierpinskiDominationNumber G H = Fintype.card V * H.dominationNumber ↔
      ∃ x : W, relVertexDominationNumber H x = H.dominationNumber := by
  constructor
  · intro heq
    by_contra hnot
    push Not at hnot
    have hlt : ∀ x : W, relVertexDominationNumber H x < H.dominationNumber := fun x ↦
      lt_of_le_of_ne (relVertexDominationNumber_le_dominationNumber H x) (hnot x)
    exact (ne_of_lt
      (upperSierpinskiDominationNumber_lt_card_mul_of_forall_relVertexDominationNumber_lt
        G H hG hlt)) heq
  · exact upperSierpinskiDominationNumber_eq_card_mul_of_exists_relVertexDominationNumber_eq G H

/-- Counterexample showing that the converse direction of Theorem 2.2 (`thm:equ-upper`,
`main.tex:148-156`) requires $G$ to have at least one edge: for the edgeless graph
$G = \overline{K_2}$ (`⊥ : SimpleGraph (Fin 2)`) and $H = C_4$,
$\Gamma_{\mathrm{S}}(G, H) = n(G)\gamma(H) = 4$, yet $\gamma(H|x) = 1 < 2 = \gamma(H)$ for every
$x \in V(C_4)$. -/
theorem upperSierpinskiDominationNumber_eq_card_mul_iff_counterexample_edgeless :
    upperSierpinskiDominationNumber (⊥ : SimpleGraph (Fin 2)) (cycleGraph 4) =
        Fintype.card (Fin 2) * (cycleGraph 4).dominationNumber ∧
      ∀ x : Fin 4, relVertexDominationNumber (cycleGraph 4) x <
        (cycleGraph 4).dominationNumber := by
  have hγ4 : (cycleGraph 4).dominationNumber = 2 := by
    rw [dominationNumber_cycleGraph]
  constructor
  · apply le_antisymm (upperSierpinskiDominationNumber_le_card_mul_dominationNumber _ _)
    let f : Fin 2 → Fin 4 := fun _ ↦ 0
    refine le_trans ?_
      (le_upperSierpinskiDominationNumber (⊥ : SimpleGraph (Fin 2)) (cycleGraph 4) f)
    obtain ⟨D, hD, hcard⟩ :=
      (sierpinskiProduct (⊥ : SimpleGraph (Fin 2)) (cycleGraph 4)
        f).exists_isDominatingSet_card_eq_dominationNumber
    rw [← hcard, ← sum_card_layerSlice D]
    have hlayer : ∀ g : Fin 2, (cycleGraph 4).dominationNumber ≤ (layerSlice D g).card := by
      intro g
      have hdom : (cycleGraph 4).IsDominatingSet (layerSlice D g : Set (Fin 4)) := by
        intro w hw
        rcases mem_or_adj_or_type2_of_isDominatingSet_sierpinskiProduct hD g w with
          (hmem | ⟨w', hw', hadj⟩) | ⟨_, hadj, _, _⟩
        · exact (hw hmem).elim
        · exact ⟨w', hw', hadj.symm⟩
        · exact False.elim hadj
      exact (cycleGraph 4).dominationNumber_le_of_isDominatingSet hdom
    calc
      Fintype.card (Fin 2) * (cycleGraph 4).dominationNumber
        = ∑ _g : Fin 2, (cycleGraph 4).dominationNumber := by simp
      _ ≤ ∑ g : Fin 2, (layerSlice D g).card := Finset.sum_le_sum fun g _ ↦ hlayer g
  · intro x
    rw [hγ4, relVertexDominationNumber_def]
    have hdom : (cycleGraph 4).IsSubsetDominatingSet (({x} : Set (Fin 4))ᶜ)
        (({x + 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      rw [isSubsetDominatingSet_iff]
      intro w hw
      have hwx : w ≠ x := by simpa using hw
      by_cases hw2 : w = x + 2
      · exact Or.inl (by simp [hw2])
      · refine Or.inr ⟨x + 2, by simp, ?_⟩
        rw [cycleGraph_adj']
        revert w hwx hw2
        fin_cases x <;> decide
    have hle := (cycleGraph 4).subsetDominationNumber_le_of_isSubsetDominatingSet hdom
    simp only [Finset.card_singleton] at hle
    omega

/-! ## Proposition 2.3: Large Maximum Degree Bound and $\gamma(H) = 1$ (`main.tex:160-166`) -/

/-- If $\Delta(G) < n(H)$, then $n(G) \le \gamma_{\mathrm{S}}(G, H)$
(Proposition 2.3, `main.tex:160-166`). -/
theorem card_le_sierpinskiDominationNumber_of_maxDegree_lt_card
    [Fintype V] [Fintype W] [Nonempty W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) (hΔ : G.maxDegree < Fintype.card W) :
    Fintype.card V ≤ sierpinskiDominationNumber G H := by
  classical
  rw [le_sierpinskiDominationNumber_iff]
  intro f
  obtain ⟨D, hD, hDcard⟩ :=
    (sierpinskiProduct G H f).exists_isDominatingSet_card_eq_dominationNumber
  have hlayer : ∀ g : V, 1 ≤ (layerSlice D g).card := by
    intro g
    have hcard_lt : ((G.neighborFinset g).image f).card < (Finset.univ : Finset W).card := by
      calc
        ((G.neighborFinset g).image f).card ≤ (G.neighborFinset g).card := Finset.card_image_le
        _ = G.degree g := rfl
        _ ≤ G.maxDegree := G.degree_le_maxDegree g
        _ < Fintype.card W := hΔ
        _ = (Finset.univ : Finset W).card := Finset.card_univ.symm
    obtain ⟨w, _, hw⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    rcases mem_or_adj_or_type2_of_isDominatingSet_sierpinskiProduct hD g w with
      (hmem | ⟨w', hw', _⟩) | ⟨g', hadj, rfl, _⟩
    · exact Finset.card_pos.mpr ⟨w, hmem⟩
    · exact Finset.card_pos.mpr ⟨w', hw'⟩
    · have hmem_img : f g' ∈ (G.neighborFinset g).image f :=
        Finset.mem_image_of_mem f ((G.mem_neighborFinset g g').mpr hadj)
      exact (hw hmem_img).elim
  calc
    Fintype.card V = ∑ _g : V, 1 := by simp
    _ ≤ ∑ g : V, (layerSlice D g).card := Finset.sum_le_sum fun g _ ↦ hlayer g
    _ = (sierpinskiProduct G H f).dominationNumber := by rw [sum_card_layerSlice, hDcard]

/-- Proposition 2.3 (`main.tex:160-166`): If $G$ and $H$ are graphs such that $\Delta(G) < n(H)$
and $\gamma(H) = 1$, then $\Gamma_{\mathrm{S}}(G, H) = \gamma_{\mathrm{S}}(G, H) = n(G)$. -/
theorem upperSierpinskiDominationNumber_eq_sierpinskiDominationNumber_eq_card
    [Fintype V] [Fintype W] (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    (hΔ : G.maxDegree < Fintype.card W) (hγ : H.dominationNumber = 1) :
    upperSierpinskiDominationNumber G H = Fintype.card V ∧
      sierpinskiDominationNumber G H = Fintype.card V := by
  have : Nonempty W := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) hΔ)
  have h1 := card_le_sierpinskiDominationNumber_of_maxDegree_lt_card G H hΔ
  have h2 := sierpinskiDominationNumber_le_upperSierpinskiDominationNumber G H
  have h3 := upperSierpinskiDominationNumber_le_card_mul_dominationNumber G H
  rw [hγ, Nat.mul_one] at h3
  omega

end Papers.arxiv_2309_15409
