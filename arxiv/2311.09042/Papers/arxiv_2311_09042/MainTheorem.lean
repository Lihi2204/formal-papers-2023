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

public import Papers.arxiv_2311_09042.Defs
public import Papers.arxiv_2311_09042.FactorVariants
public import Papers.arxiv_2311_09042.OddComponents

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Necessary and Sufficient Condition for a Properly Coloured $f$-Factor

Formalizes Section 2.1 of Čada, Furuya, Kimura, Ozeki, Purcell, and Yashima
(`arXiv:2311.09042`): necessity via Tutte's `1`-factor theorem, minimal-violator normalization on
$T_v$, maximal-violator normalization on $S_v$,
palette-system reconstruction $X = X_{\mathcal{S}}$, and the main characterization theorem.

## Main declarations

- `Papers.arxiv_2311_09042.not_isTutteViolator_toSet_of_hasProperlyColoredFFactor`: necessity of
  $\mathrm{odd}(G_f^c - X_{\mathcal{S}}) \le |X_{\mathcal{S}}|$ for every palette system
  $\mathcal{S}$.
- `Papers.arxiv_2311_09042.IsXTNormalized`,
  `Papers.arxiv_2311_09042.exists_isTutteViolator_isXTNormalized`: Claim 2.1
  on minimum-cardinality Tutte violators of $G_f^c$.
- `Papers.arxiv_2311_09042.IsXSWNormalized`,
  `exists_isTutteViolator_isXSWNormalized`: Claim 2.2 on maximum-cardinality normalized Tutte
  violators of $G_f^c$.
- `Papers.arxiv_2311_09042.paletteSystemOfNormalized`,
  `Papers.arxiv_2311_09042.toSet_paletteSystemOfNormalized`: reconstruction of a palette system
  $\mathcal{S} = (S, T, W)$ satisfying $X_{\mathcal{S}} = X$.
- `Papers.arxiv_2311_09042.hasProperlyColoredFFactor_iff_forall_paletteSystem`: Theorem 1.

## Source correspondence

- Section 2.1: `\label{claim:XT}`, and
  `\label{thm:main}`.

## Formalization Notes

None (explicitly retains the standing feasibility guard `∀ u, f u ≤ colorDegree G c u` noted in
Section 1 for the construction of $G_f^c$).
-/

public section

namespace Papers.arxiv_2311_09042

open SimpleGraph Finset

section MainTheorem

variable {V κ : Type*}

/-- **Necessity** in Theorem 1: if `(G, c)` admits a properly coloured
`f`-factor, then no palette system `𝒮` yields a Tutte violator `𝒮.toSet` of $G_f^c$. -/
theorem not_isTutteViolator_toSet_of_hasProperlyColoredFFactor [Fintype V]
    {G : SimpleGraph V} {c : G.EdgeLabeling κ} {f : V → ℕ}
    (h : HasProperlyColoredFFactor G c f) (𝒮 : PaletteSystem G c f) :
    ¬ (colorFactorGraph G c f).IsTutteViolator 𝒮.toSet := by
  have : Finite V := inferInstance
  obtain ⟨_, M, hM⟩ := (hasProperlyColoredFFactor_iff_exists_isPerfectMatching G c f).mp h
  have : Finite (ColorFactorVert G c f) := finite_colorFactorVert G c f
  exact SimpleGraph.not_isTutteViolator_of_isPerfectMatching hM 𝒮.toSet

/-- Normalization property of Claim 2.1: whenever $X \cap T_v \ne \emptyset$,
all of $T_v$ lies in $X$ and $|X \cap S_v| \le f(v) - 2$. -/
def IsXTNormalized (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (X : Set (ColorFactorVert G c f)) : Prop :=
  ∀ v : V, (X ∩ partT G c f v).Nonempty →
    partT G c f v ⊆ X ∧ (X ∩ partS G c f v).ncard + 2 ≤ f v

/-- Unfolding characterization of `IsXTNormalized`. -/
theorem isXTNormalized_def (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (X : Set (ColorFactorVert G c f)) :
    IsXTNormalized G c f X ↔
      (∀ v : V, (X ∩ partT G c f v).Nonempty →
        partT G c f v ⊆ X ∧ (X ∩ partS G c f v).ncard + 2 ≤ f v) := by
  rw [IsXTNormalized]

/-- Normalization property of Claim 2.2: `IsXTNormalized` holds, and whenever
$X \cap T_v = \emptyset$ and $X \cap S_v \ne \emptyset$, either $S_v \subseteq X$ or
$1 \le |X \cap S_v| \le f(v) - 1$. -/
def IsXSWNormalized (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (X : Set (ColorFactorVert G c f)) : Prop :=
  IsXTNormalized G c f X ∧
    ∀ v : V, Disjoint X (partT G c f v) → (X ∩ partS G c f v).Nonempty →
      partS G c f v ⊆ X ∨ (X ∩ partS G c f v).ncard + 1 ≤ f v

/-- Unfolding characterization of `IsXSWNormalized`. -/
theorem isXSWNormalized_def (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ)
    (X : Set (ColorFactorVert G c f)) :
    IsXSWNormalized G c f X ↔
      (IsXTNormalized G c f X ∧
        ∀ v : V, Disjoint X (partT G c f v) → (X ∩ partS G c f v).Nonempty →
          partS G c f v ⊆ X ∨ (X ∩ partS G c f v).ncard + 1 ≤ f v) := by
  rw [IsXSWNormalized]

/-- **Claim 2.1**: if $G_f^c$ admits a Tutte violator and $f(u) \le d^c(u)$
for all $u$, then any minimum-cardinality Tutte violator $X$ satisfies `IsXTNormalized`. -/
theorem exists_isTutteViolator_isXTNormalized [Finite V]
    {G : SimpleGraph V} {c : G.EdgeLabeling κ} {f : V → ℕ}
    (hle : ∀ u, f u ≤ colorDegree G c u)
    (hex : ∃ X : Set (ColorFactorVert G c f), (colorFactorGraph G c f).IsTutteViolator X) :
    ∃ X : Set (ColorFactorVert G c f),
      (colorFactorGraph G c f).IsTutteViolator X ∧ IsXTNormalized G c f X := by
  classical
  have : Finite (ColorFactorVert G c f) := finite_colorFactorVert G c f
  let H := colorFactorGraph G c f
  let P (k : ℕ) : Prop := ∃ X : Set (ColorFactorVert G c f), H.IsTutteViolator X ∧ X.ncard = k
  have hexP : ∃ k, P k := let ⟨X, hX⟩ := hex; ⟨X.ncard, X, hX, rfl⟩
  obtain ⟨X, hXviol, hXcard⟩ := Nat.find_spec hexP
  have hmin : ∀ Y : Set (ColorFactorVert G c f), H.IsTutteViolator Y → X.ncard ≤ Y.ncard := by
    intro Y hY
    rw [hXcard]
    exact Nat.find_min' hexP ⟨Y, hY, rfl⟩
  refine ⟨X, hXviol, fun v hXT ↦ ?_⟩
  let Y := X \ partT G c f v
  have hYX : Y ⊆ X := Set.sdiff_subset
  have hXY_eq : X \ Y = X ∩ partT G c f v := Set.sdiff_sdiff_right_self X (partT G c f v)
  have hBne : (X \ Y).Nonempty := hXY_eq ▸ hXT
  have hYcard_lt : Y.ncard < X.ncard := by
    rw [← Set.ncard_sdiff_add_ncard_of_subset hYX (Set.toFinite _), hXY_eq]
    have hpos : 0 < (X ∩ partT G c f v).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hXT
    omega
  let A := partS G c f v \ X
  have hAX : Disjoint A X := Set.disjoint_sdiff_left
  have hBnbr : ∀ z ∈ X \ Y, ∀ w, H.Adj z w → w ∈ X ∨ w ∈ A := by
    intro z hz w hzw
    rw [hXY_eq] at hz
    obtain ⟨j, rfl⟩ := hz.2
    rcases w with p | p
    · rw [show H.Adj (.inr ⟨v, j⟩) (.inl p) ↔ v = p.1 from
        colorFactorGraph_adj_inr_inl G c f ⟨v, j⟩ p] at hzw
      subst hzw
      by_cases hpX : (.inl p : ColorFactorVert G c f) ∈ X
      · exact Or.inl hpX
      · exact Or.inr ⟨⟨p.2, rfl⟩, hpX⟩
    · exact ((colorFactorGraph_adj_inr_inr G c f ⟨v, j⟩ p) hzw).elim
  have hBA : ∀ z ∈ X \ Y, ∀ a ∈ A, H.Adj z a := by
    intro z hz a ha
    rw [hXY_eq] at hz
    obtain ⟨j, rfl⟩ := hz.2
    obtain ⟨⟨i, rfl⟩, _⟩ := ha
    exact (colorFactorGraph_adj_inr_inl G c f ⟨v, j⟩ ⟨v, i⟩).mpr rfl
  by_cases hAempty : A = ∅
  · have hiso : ∀ z ∈ X \ Y, ∀ w, H.Adj z w → w ∈ Y := by
      intro z hz w hzw
      rcases hBnbr z hz w hzw with hwX | hwA
      · refine ⟨hwX, fun hwT ↦ ?_⟩
        rw [hXY_eq] at hz
        obtain ⟨j, rfl⟩ := hz.2
        obtain ⟨j', rfl⟩ := hwT
        exact colorFactorGraph_adj_inr_inr G c f ⟨v, j⟩ ⟨v, j'⟩ hzw
      · rw [hAempty] at hwA; exact hwA.elim
    have hoddY := oddCompCount_sdiff_of_neighbors_subset (H := H) hYX hiso
    have hYviol : H.IsTutteViolator Y := by
      rw [isTutteViolator_iff_ncard_lt_oddCompCount] at hXviol ⊢
      omega
    exact absurd (hmin Y hYviol) (by omega)
  · have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hAempty
    have hbridge := oddCompCount_bipartite_bridge (H := H) hYX hAX hBne hAne hBnbr hBA
    have hTv_sub : partT G c f v ⊆ X := by
      by_contra hnsub
      obtain ⟨x₀, hx₀T, hx₀X⟩ := Set.not_subset.mp hnsub
      obtain ⟨j₀, rfl⟩ := hx₀T
      have hle1 := hbridge.2.1 ⟨.inr ⟨v, j₀⟩, hx₀X, fun a ha ↦ by
        obtain ⟨⟨i, rfl⟩, _⟩ := ha
        exact (colorFactorGraph_adj_inl_inr G c f ⟨v, i⟩ ⟨v, j₀⟩).mpr rfl⟩
      have hYviol : H.IsTutteViolator Y := by
        rw [isTutteViolator_iff_ncard_lt_oddCompCount] at hXviol ⊢
        omega
      exact absurd (hmin Y hYviol) (by omega)
    refine ⟨hTv_sub, ?_⟩
    by_contra hSge
    push Not at hSge
    have hBeq : X \ Y = partT G c f v := by
      rw [hXY_eq, Set.inter_eq_right.mpr hTv_sub]
    have hBcard : (X \ Y).ncard = colorDegree G c v - f v := by
      rw [hBeq, ncard_partT]
    have hS_split : (X ∩ partS G c f v).ncard + A.ncard = colorDegree G c v := by
      have hdisj : Disjoint (X ∩ partS G c f v) A :=
        Set.disjoint_left.mpr fun _ hx ha ↦ ha.2 hx.1
      have hunion : (X ∩ partS G c f v) ∪ A = partS G c f v := by
        ext x; simp only [A, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
      rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion, ncard_partS]
    have hX_split : (X \ Y).ncard + Y.ncard = X.ncard :=
      Set.ncard_sdiff_add_ncard_of_subset hYX (Set.toFinite _)
    by_cases heq1 : (X ∩ partS G c f v).ncard + 1 = f v
    · have hoddBA : Odd ((X \ Y).ncard + A.ncard) := by
        have hle_v := hle v
        refine ⟨colorDegree G c v - f v, ?_⟩
        omega
      have hle_odd := hbridge.2.2 hoddBA
      have hYviol : H.IsTutteViolator Y := by
        rw [isTutteViolator_iff_ncard_lt_oddCompCount] at hXviol ⊢
        have hle_v := hle v
        omega
      exact absurd (hmin Y hYviol) (by omega)
    · have hle_base := hbridge.1
      have hYviol : H.IsTutteViolator Y := by
        rw [isTutteViolator_iff_ncard_lt_oddCompCount] at hXviol ⊢
        have hle_v := hle v
        omega
      exact absurd (hmin Y hYviol) (by omega)

/-- **Claim 2.2**: if $G_f^c$ admits a Tutte violator and $f(u) \le d^c(u)$
for all $u$, then there exists a Tutte violator $X$ satisfying `IsXSWNormalized`. -/
theorem exists_isTutteViolator_isXSWNormalized [Finite V]
    {G : SimpleGraph V} {c : G.EdgeLabeling κ} {f : V → ℕ}
    (hle : ∀ u, f u ≤ colorDegree G c u)
    (hex : ∃ X : Set (ColorFactorVert G c f), (colorFactorGraph G c f).IsTutteViolator X) :
    ∃ X : Set (ColorFactorVert G c f),
      (colorFactorGraph G c f).IsTutteViolator X ∧ IsXSWNormalized G c f X := by
  classical
  have : Finite (ColorFactorVert G c f) := finite_colorFactorVert G c f
  let H := colorFactorGraph G c f
  let N := Nat.card (ColorFactorVert G c f)
  let Q (m : ℕ) : Prop := ∃ X : Set (ColorFactorVert G c f),
    H.IsTutteViolator X ∧ IsXTNormalized G c f X ∧ N - X.ncard = m
  have hexQ : ∃ m, Q m := by
    obtain ⟨X₀, hX₀v, hX₀n⟩ := exists_isTutteViolator_isXTNormalized hle hex
    exact ⟨N - X₀.ncard, X₀, hX₀v, hX₀n, rfl⟩
  obtain ⟨X, hXviol, hXnorm, hXmax⟩ := Nat.find_spec hexQ
  have hmax : ∀ Y : Set (ColorFactorVert G c f),
      H.IsTutteViolator Y → IsXTNormalized G c f Y → Y.ncard ≤ X.ncard := by
    intro Y hYv hYn
    have hleN : Y.ncard ≤ N := by
      change Y.ncard ≤ Nat.card (ColorFactorVert G c f)
      rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    have hfind : Nat.find hexQ ≤ N - Y.ncard := Nat.find_min' hexQ ⟨Y, hYv, hYn, rfl⟩
    omega
  refine ⟨X, hXviol, hXnorm, fun v hdisjT hXS ↦ ?_⟩
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hnsubS, hSge⟩
  let B := partS G c f v \ X
  let A := partT G c f v
  have hXB : Disjoint X B := Set.disjoint_sdiff_right
  have hBne : B.Nonempty := Set.sdiff_nonempty.mpr hnsubS
  have hS_split : (X ∩ partS G c f v).ncard + B.ncard = colorDegree G c v := by
    have hd : Disjoint (X ∩ partS G c f v) B :=
      Set.disjoint_left.mpr fun _ hx hb ↦ hb.2 hx.1
    have hu : (X ∩ partS G c f v) ∪ B = partS G c f v := by
      ext x; simp only [B, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), hu, ncard_partS]
  have hAcard : A.ncard = colorDegree G c v - f v := ncard_partT G c f v
  have hBpos : 0 < B.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hBne
  have hAne : A.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  have hAXB : Disjoint A (X ∪ B) := by
    rw [Set.disjoint_union_right]
    exact ⟨hdisjT.symm, (disjoint_partS_partT G c f v v).symm.mono_right Set.sdiff_subset⟩
  have hAnbr : ∀ a ∈ A, ∀ w, H.Adj a w → w ∈ X ∪ B := by
    intro a ha w haw
    obtain ⟨j, rfl⟩ := ha
    rcases w with p | p
    · rw [show H.Adj (.inr ⟨v, j⟩) (.inl p) ↔ v = p.1 from
        colorFactorGraph_adj_inr_inl G c f ⟨v, j⟩ p] at haw
      subst haw
      by_cases hpX : (.inl p : ColorFactorVert G c f) ∈ X
      · exact Or.inl hpX
      · exact Or.inr ⟨⟨p.2, rfl⟩, hpX⟩
    · exact ((colorFactorGraph_adj_inr_inr G c f ⟨v, j⟩ p) haw).elim
  have hBA : ∀ z ∈ B, ∀ a ∈ A, H.Adj z a := by
    intro z hz a ha
    obtain ⟨⟨i, rfl⟩, _⟩ := hz
    obtain ⟨j, rfl⟩ := ha
    exact (colorFactorGraph_adj_inl_inr G c f ⟨v, i⟩ ⟨v, j⟩).mpr rfl
  have hbridge := oddCompCount_union_ge_of_single_bridge (H := H) hXB hBne hAne hAXB hBA hAnbr
  let X' := X ∪ B
  have hX'card : (X ∪ B).ncard = X.ncard + B.ncard :=
    Set.ncard_union_eq hXB (Set.toFinite _) (Set.toFinite _)
  have hX'viol : H.IsTutteViolator X' := by
    change H.IsTutteViolator (X ∪ B)
    rw [isTutteViolator_iff_ncard_lt_oddCompCount] at hXviol ⊢
    by_cases heq : (X ∩ partS G c f v).ncard = f v
    · have hevenBA : Even (B.ncard + A.ncard) := ⟨A.ncard, by omega⟩
      have hle' := hbridge.2 hevenBA
      omega
    · have hle' := hbridge.1
      omega
  have hX'norm : IsXTNormalized G c f X' := by
    intro u hu
    have hdisj_BT : Disjoint B (partT G c f u) :=
      (disjoint_partS_partT G c f v u).mono_left Set.sdiff_subset
    have hu_inter : X' ∩ partT G c f u = X ∩ partT G c f u := by
      ext x; simp only [X', Set.mem_inter_iff, Set.mem_union]
      exact ⟨fun ⟨hx, ht⟩ ↦
          ⟨hx.elim id fun hb ↦ absurd ht (Set.disjoint_left.mp hdisj_BT hb), ht⟩,
        fun ⟨hx, ht⟩ ↦ ⟨Or.inl hx, ht⟩⟩
    rw [hu_inter] at hu
    obtain ⟨hTsub, hSbound⟩ := hXnorm u hu
    refine ⟨hTsub.trans Set.subset_union_left, ?_⟩
    have huv : u ≠ v := by
      rintro rfl
      exact hdisjT.notMem_of_mem_left hu.some_mem.1 hu.some_mem.2
    have hdisj_BS : Disjoint B (partS G c f u) :=
      (disjoint_partS_of_ne G c f huv.symm).mono_left Set.sdiff_subset
    have huS_inter : X' ∩ partS G c f u = X ∩ partS G c f u := by
      ext x; simp only [X', Set.mem_inter_iff, Set.mem_union]
      exact ⟨fun ⟨hx, hs⟩ ↦
          ⟨hx.elim id fun hb ↦ absurd hs (Set.disjoint_left.mp hdisj_BS hb), hs⟩,
        fun ⟨hx, hs⟩ ↦ ⟨Or.inl hx, hs⟩⟩
    rwa [huS_inter]
  have hle_max := hmax X' hX'viol hX'norm
  change (X ∪ B).ncard ≤ X.ncard at hle_max
  omega

private noncomputable def colorFinset [Finite V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (X : Set (ColorFactorVert G c f)) (u : V) : Finset κ := by
  classical
  have : Fintype (colorNeighborhood G c u) := (finite_colorNeighborhood G c u).fintype
  exact (Finset.univ.filter fun i : colorNeighborhood G c u ↦
    (.inl ⟨u, i⟩ : ColorFactorVert G c f) ∈ X).image Subtype.val

private lemma mem_colorFinset_iff [Finite V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (X : Set (ColorFactorVert G c f)) (u : V) (a : κ) :
    a ∈ colorFinset X u ↔
      ∃ hi : a ∈ colorNeighborhood G c u, (.inl ⟨u, ⟨a, hi⟩⟩ : ColorFactorVert G c f) ∈ X := by
  classical
  simp only [colorFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨b, hb⟩, hbX, hba⟩ ↦ by subst hba; exact ⟨hb, hbX⟩,
    fun ⟨ha, haX⟩ ↦ ⟨⟨a, ha⟩, haX, rfl⟩⟩

private lemma card_colorFinset [Finite V] {G : SimpleGraph V} {c : G.EdgeLabeling κ}
    {f : V → ℕ} (X : Set (ColorFactorVert G c f)) (u : V) :
    (colorFinset X u).card = (X ∩ partS G c f u).ncard := by
  classical
  have : Finite (ColorFactorVert G c f) := finite_colorFactorVert G c f
  have : Fintype (colorNeighborhood G c u) := (finite_colorNeighborhood G c u).fintype
  let filt := Finset.univ.filter fun i : colorNeighborhood G c u ↦
    (.inl ⟨u, i⟩ : ColorFactorVert G c f) ∈ X
  have hdef : colorFinset X u = filt.image Subtype.val := by
    simp only [colorFinset, filt]
    congr!
  rw [hdef, Finset.card_image_of_injective _ Subtype.val_injective, ← Fintype.card_coe,
    ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  let g : filt → ↑(X ∩ partS G c f u) := fun i ↦
    ⟨.inl ⟨u, i.1⟩, (Finset.mem_filter.mp i.2).2, ⟨i.1, rfl⟩⟩
  have hg_bij : Function.Bijective g := by
    refine ⟨fun i₁ i₂ h ↦ Subtype.ext (eq_of_heq (Sigma.mk.inj (Sum.inl.inj
      (congrArg Subtype.val h))).2), ?_⟩
    rintro ⟨x, hxX, i, rfl⟩
    exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxX⟩⟩, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective g hg_bij)

/-- Constructs the palette system $\mathcal{S} = (S, T, W)$ corresponding to an `IsXSWNormalized`
vertex set `X ⊆ V(G_f^c)`. -/
noncomputable def paletteSystemOfNormalized [Fintype V] {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} {f : V → ℕ} (_hle : ∀ u, f u ≤ colorDegree G c u)
    (X : Set (ColorFactorVert G c f)) (hX : IsXSWNormalized G c f X) :
    PaletteSystem G c f := by
  classical
  let S_set : Finset V := Finset.univ.filter fun u ↦
    Disjoint X (partT G c f u) ∧ partS G c f u ⊆ X ∧ (partS G c f u).Nonempty
  let T_fn : Finset κ → Finset V := fun A ↦ Finset.univ.filter fun u ↦
    (X ∩ partT G c f u).Nonempty ∧ colorFinset X u = A
  let W_fn : Finset κ → Finset V := fun A ↦ Finset.univ.filter fun u ↦
    Disjoint X (partT G c f u) ∧ ¬ partS G c f u ⊆ X ∧ (X ∩ partS G c f u).Nonempty ∧
      colorFinset X u = A
  have hfinV : Finite (ColorFactorVert G c f) := finite_colorFactorVert G c f
  have hT_cZero : ∀ A u, u ∈ T_fn A → A ∈ cZero κ (maxTarget f) := by
    intro A u hu
    simp only [T_fn, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hcard_le := (hX.1 u hu.1).2
    have hmax := le_maxTarget f u
    rw [mem_cZero_iff, ← hu.2, card_colorFinset]
    omega
  have hW_cOne : ∀ A u, u ∈ W_fn A → A ∈ cOne κ (maxTarget f) := by
    intro A u hu
    simp only [W_fn, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨hdisjT, hnsubS, hneS, rfl⟩
    have hle1 := (hX.2 u hdisjT hneS).resolve_left hnsubS
    have hpos : 0 < (X ∩ partS G c f u).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hneS
    have hmax := le_maxTarget f u
    rw [mem_cOne_iff, card_colorFinset]
    omega
  exact
    { S := S_set
      TPart := T_fn
      WPart := W_fn
      TPart_eq_empty_of_notMem := fun A hA ↦
        Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ hA (hT_cZero A u hu)
      WPart_eq_empty_of_notMem := fun A hA ↦
        Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ hA (hW_cOne A u hu)
      pairwiseDisjoint_TPart := fun A _ B _ hAB ↦ Finset.disjoint_left.mpr fun u huA huB ↦ by
        simp only [T_fn, Finset.mem_filter, Finset.mem_univ, true_and] at huA huB
        exact hAB (huA.2.symm.trans huB.2)
      pairwiseDisjoint_WPart := fun A _ B _ hAB ↦ Finset.disjoint_left.mpr fun u huA huB ↦ by
        simp only [W_fn, Finset.mem_filter, Finset.mem_univ, true_and] at huA huB
        exact hAB (huA.2.2.2.symm.trans huB.2.2.2)
      disjoint_S_TPart := fun A ↦ Finset.disjoint_left.mpr fun u huS huT ↦ by
        simp only [S_set, T_fn, Finset.mem_filter, Finset.mem_univ, true_and] at huS huT
        exact huS.1.notMem_of_mem_left huT.1.some_mem.1 huT.1.some_mem.2
      disjoint_S_WPart := fun A ↦ Finset.disjoint_left.mpr fun u huS huW ↦ by
        simp only [S_set, W_fn, Finset.mem_filter, Finset.mem_univ, true_and] at huS huW
        exact huW.2.1 huS.2.1
      disjoint_TPart_WPart := fun A B ↦ Finset.disjoint_left.mpr fun u huT huW ↦ by
        simp only [T_fn, W_fn, Finset.mem_filter, Finset.mem_univ, true_and] at huT huW
        exact huW.1.notMem_of_mem_left huT.1.some_mem.1 huT.1.some_mem.2 }

/-- The palette system `paletteSystemOfNormalized` reproduces `X` as its deleted vertex set. -/
theorem toSet_paletteSystemOfNormalized [Fintype V] {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} {f : V → ℕ} (hle : ∀ u, f u ≤ colorDegree G c u)
    (X : Set (ColorFactorVert G c f)) (hX : IsXSWNormalized G c f X) :
    (paletteSystemOfNormalized hle X hX).toSet = X := by
  classical
  have : Finite V := inferInstance
  let 𝒮 := paletteSystemOfNormalized hle X hX
  have hS_mem : ∀ u, u ∈ 𝒮.S ↔
      Disjoint X (partT G c f u) ∧ partS G c f u ⊆ X ∧ (partS G c f u).Nonempty := by
    intro u; simp [𝒮, paletteSystemOfNormalized, Set.Nonempty]
  have hT_mem : ∀ A u, u ∈ 𝒮.TPart A ↔ (X ∩ partT G c f u).Nonempty ∧ colorFinset X u = A := by
    intro A u; simp [𝒮, paletteSystemOfNormalized, Set.Nonempty]
  have hW_mem : ∀ A u, u ∈ 𝒮.WPart A ↔
      Disjoint X (partT G c f u) ∧ ¬ partS G c f u ⊆ X ∧ (X ∩ partS G c f u).Nonempty ∧
        colorFinset X u = A := by
    intro A u; simp [𝒮, paletteSystemOfNormalized, Set.Nonempty]
  change 𝒮.toSet = X
  ext (⟨u, i⟩ | ⟨u, j⟩)
  · simp only [PaletteSystem.inl_mem_toSet_iff]
    constructor
    · rintro (huS | ⟨A, huT, hiA⟩ | ⟨A, huW, hiA⟩)
      · exact ((hS_mem u).mp huS).2.1 ⟨i, rfl⟩
      · rw [← ((hT_mem A u).mp huT).2, mem_colorFinset_iff] at hiA
        exact hiA.2
      · rw [← ((hW_mem A u).mp huW).2.2.2, mem_colorFinset_iff] at hiA
        exact hiA.2
    · intro hiX
      by_cases hXT : (X ∩ partT G c f u).Nonempty
      · exact Or.inr (Or.inl ⟨colorFinset X u, (hT_mem _ u).mpr ⟨hXT, rfl⟩,
          (mem_colorFinset_iff X u i.1).mpr ⟨i.2, hiX⟩⟩)
      · have hdisjT : Disjoint X (partT G c f u) :=
          Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hXT)
        by_cases hSsub : partS G c f u ⊆ X
        · exact Or.inl ((hS_mem u).mpr ⟨hdisjT, hSsub, ⟨.inl ⟨u, i⟩, ⟨i, rfl⟩⟩⟩)
        · exact Or.inr (Or.inr ⟨colorFinset X u,
            (hW_mem _ u).mpr ⟨hdisjT, hSsub, ⟨.inl ⟨u, i⟩, hiX, ⟨i, rfl⟩⟩, rfl⟩,
            (mem_colorFinset_iff X u i.1).mpr ⟨i.2, hiX⟩⟩)
  · simp only [PaletteSystem.inr_mem_toSet_iff]
    constructor
    · rintro ⟨A, huT⟩
      exact (hX.1 u ((hT_mem A u).mp huT).1).1 ⟨j, rfl⟩
    · intro hjX
      exact ⟨colorFinset X u, (hT_mem _ u).mpr ⟨⟨.inr ⟨u, j⟩, hjX, ⟨j, rfl⟩⟩, rfl⟩⟩

/-- **Theorem 1**: a finite edge-coloured graph `(G, c)` has a properly
coloured `f`-factor if and only if $f(u) \le d^c(u)$ for every vertex `u` and no palette system
$\mathcal{S}$ induces a Tutte violator $X_{\mathcal{S}}$ of $G_f^c$. -/
theorem hasProperlyColoredFFactor_iff_forall_paletteSystem [Fintype V]
    (G : SimpleGraph V) (c : G.EdgeLabeling κ) (f : V → ℕ) :
    HasProperlyColoredFFactor G c f ↔
      (∀ u, f u ≤ colorDegree G c u) ∧
        ∀ 𝒮 : PaletteSystem G c f, ¬ (colorFactorGraph G c f).IsTutteViolator 𝒮.toSet := by
  have : Finite V := inferInstance
  have : Finite (ColorFactorVert G c f) := finite_colorFactorVert G c f
  constructor
  · intro h
    refine ⟨fun u ↦ ?_, fun 𝒮 ↦ not_isTutteViolator_toSet_of_hasProperlyColoredFFactor h 𝒮⟩
    obtain ⟨F, hF⟩ := h
    exact le_colorDegree_of_isProperlyColoredFFactor hF u
  · rintro ⟨hle, hpal⟩
    rw [hasProperlyColoredFFactor_iff_exists_isPerfectMatching]
    refine ⟨hle, ?_⟩
    rw [SimpleGraph.tutte]
    rintro X hXviol
    obtain ⟨Xnorm, hXnormViol, hXnormProp⟩ :=
      exists_isTutteViolator_isXSWNormalized hle ⟨X, hXviol⟩
    let 𝒮 := paletteSystemOfNormalized hle Xnorm hXnormProp
    have hto := toSet_paletteSystemOfNormalized hle Xnorm hXnormProp
    exact hpal 𝒮 (hto.symm ▸ hXnormViol)

/-- Corollary: `figGfcGraph` with `figGfcColoring` and `figGfcTarget` satisfies the palette-system
condition of Theorem 1. -/
theorem witness_satisfies_forall_paletteSystem :
    ∃ (G : SimpleGraph (Fin 5)) (c : G.EdgeLabeling (Fin 3)) (f : Fin 5 → ℕ),
      (∀ u, f u ≤ colorDegree G c u) ∧
        ∀ 𝒮 : PaletteSystem G c f, ¬ (colorFactorGraph G c f).IsTutteViolator 𝒮.toSet := by
  obtain ⟨G, c, f, h⟩ := exists_hasProperlyColoredFFactor_witness
  exact ⟨G, c, f, (hasProperlyColoredFFactor_iff_forall_paletteSystem G c f).mp h⟩

end MainTheorem

end Papers.arxiv_2311_09042
