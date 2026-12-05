module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Spasić, "A note on forcing triples
   with no forcing pairs", arXiv:2312.05969 (v1), https://arxiv.org/abs/2312.05969. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_05969/README.md.
-/

public import Papers.arxiv_2312_05969.ForcingTripleSecond
public import Papers.arxiv_2312_05969.ForcingTripleThird
public import Papers.arxiv_2312_05969.NonForcingVerification

import Mathlib.Tactic.FinCases

/-!
# Explicit Forcing Triples with No Forcing Pairs

This module combines the forcing proofs (`ForcingJensen`, `ForcingTripleSecond`,
`ForcingTripleThird`), parameter and connectedness theorems (`Parameters`), and pair non-forcing
theorems (`NonForcingVerification`) to prove **Theorem 3.1** and
**Theorem 1.2**, together with the linear-size and chromatic-number
preservation remarks for $\mathcal{H}_3(T)$ from Nikola Spasić, "A note on forcing triples with no
forcing pairs" (`arXiv:2312.05969v1`), under standard Lean axioms.

## Main declarations

- **Connectedness and pairwise non-isomorphism of the constructed triples**:
  `connected_tripleOneSet`, `connected_tripleTwoSet`, `connected_tripleThreeSet`,
  `connected_tripleSet`, `connected_of_toFinGraphIso_mem_tripleIsoSet`,
  `out_connected_of_mem_tripleIsoSet`, `tripleOneSet_not_iso`, `tripleTwoSet_not_iso`,
  `tripleThreeSet_not_iso`, `ncard_tripleSet`, `ncard_tripleIsoSet`.
- **Structural remarks on $\mathcal{H}_2(T)$ and $\mathcal{H}_3(T)$**:
  `tripleTwoSet_mem_edge`, `tripleThreeSet_mem_self`, `tripleThreeSet_chromaticNumber`,
  `tripleThreeSet_vertexCount_le`, `tripleThreeSet_edgeCount_le`.
- **Theorem 3.1**:
  `isForcingSet_tripleSet`, `isForcingIsoSet_tripleIsoSet`, `theorem_explicit`,
  `theorem_explicit_iso`.
- **Theorem 1.2**:
  `theorem_main_family`, `theorem_main`, `theorem_main_set`, `theorem_main_iso`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.05969v1`):
- Section 1 (Introduction, Theorem 1.2 `\label{theorem:main}` and properties of $\mathcal{H}_1$,
  $\mathcal{H}_2$, $\mathcal{H}_3$): `theorem_main_family`, `theorem_main`, `theorem_main_set`,
  `theorem_main_iso`, `tripleTwoSet_mem_edge`, `tripleThreeSet_mem_self`,
  `tripleThreeSet_chromaticNumber`, `tripleThreeSet_vertexCount_le`,
  `tripleThreeSet_edgeCount_le`.
- Section 3 (Construction, Theorem 3.1 `\label{theorem:explicit}`):
  `isForcingSet_tripleSet`, `isForcingIsoSet_tripleIsoSet`, `theorem_explicit`,
  `theorem_explicit_iso`.

## Formalization Notes

None in the sections formalized by this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2312_05969

/-! ### 1. Connectedness, Non-Isomorphism, and Size/Chromatic Properties -/

section StructuralProperties

private theorem ncard_triple_of_ne {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : ({a, b, c} : Set α).ncard = 3 := by
  have hnot : a ∉ ({b, c} : Set α) := by simp [hab, hac]
  rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _), Set.ncard_pair hbc]

private theorem ne_skeletal_of_not_iso {A B : SkeletalGraph} (h : ¬ Nonempty (A.2 ≃g B.2)) :
    A ≠ B := by
  rintro rfl
  exact h ⟨SimpleGraph.Iso.refl⟩

private theorem ne_finGraphIso_of_not_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (h : ¬ Nonempty (G₁ ≃g G₂)) :
    SimpleGraph.FinGraphIso.mk (toSkeletalGraph G₁) ≠
      SimpleGraph.FinGraphIso.mk (toSkeletalGraph G₂) := by
  rw [ne_eq, SimpleGraph.mk_eq_mk_finGraphIso_iff]
  rintro ⟨e⟩
  exact h ⟨(toSkeletalGraphIso G₁).symm.trans (e.trans (toSkeletalGraphIso G₂))⟩

/-- Every graph in $\mathcal{H}_1(T)$ is connected whenever $T$ is connected. -/
theorem connected_tripleOneSet {V : Type*} [Fintype V] {T : SimpleGraph V} (v₀ : V)
    (hconn : T.Connected) : ∀ H ∈ tripleOneSet T v₀, H.2.Connected := by
  have h1_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  intro H hH
  rw [tripleOneSet_def] at hH
  rcases hH with rfl | rfl | rfl
  · exact (SimpleGraph.Iso.connected_iff (toSkeletalGraphIso (graphTPrime T v₀))).mpr
      (connected_graphTPrime hconn v₀)
  · exact (SimpleGraph.Iso.connected_iff (toSkeletalGraphIso (graphDb01TPrime T v₀))).mpr
      (connected_graphDb01TPrime hconn v₀)
  · exact (SimpleGraph.Iso.connected_iff
      (toSkeletalGraphIso (SimpleGraph.cycleGraph (2 * Fintype.card V)))).mpr
      (connected_cycleGraph (by omega))

/-- Every graph in $\mathcal{H}_2(T)$ is connected whenever $T$ is connected. -/
theorem connected_tripleTwoSet {V : Type*} [Fintype V] {T : SimpleGraph V} (v₀ : V)
    (hconn : T.Connected) : ∀ H ∈ tripleTwoSet T v₀, H.2.Connected := by
  intro H hH
  rw [tripleTwoSet_def] at hH
  rcases hH with rfl | rfl | rfl
  · exact (SimpleGraph.Iso.connected_iff
      (toSkeletalGraphIso (⊤ : SimpleGraph (Fin 2)))).mpr connected_top_fin_two
  · exact (SimpleGraph.Iso.connected_iff (toSkeletalGraphIso (graphTPrime T v₀))).mpr
      (connected_graphTPrime hconn v₀)
  · exact (SimpleGraph.Iso.connected_iff (toSkeletalGraphIso (graphTripleTwoThird T v₀))).mpr
      (connected_graphTripleTwoThird hconn v₀)

/-- Every graph in $\mathcal{H}_3(T)$ is connected whenever $T$ is connected. -/
theorem connected_tripleThreeSet {V : Type*} [Fintype V] {T : SimpleGraph V} (v₀ : V)
    (hconn : T.Connected) : ∀ H ∈ tripleThreeSet T v₀, H.2.Connected := by
  intro H hH
  rw [tripleThreeSet_def] at hH
  rcases hH with rfl | rfl | rfl
  · exact (SimpleGraph.Iso.connected_iff (toSkeletalGraphIso T)).mpr hconn
  · exact (SimpleGraph.Iso.connected_iff (toSkeletalGraphIso (graphTPrime T v₀))).mpr
      (connected_graphTPrime hconn v₀)
  · exact (SimpleGraph.Iso.connected_iff (toSkeletalGraphIso (graphTripleThreeThird T v₀))).mpr
      (connected_graphTripleThreeThird hconn v₀)

/-- Every graph in $\mathcal{H}_i(T)$ (`i : Fin 3`) is connected whenever $T$ is connected. -/
theorem connected_tripleSet (i : Fin 3) {V : Type*} [Fintype V] {T : SimpleGraph V} (v₀ : V)
    (hconn : T.Connected) : ∀ H ∈ tripleSet i T v₀, H.2.Connected := by
  fin_cases i
  · rw [tripleSet_def]; exact connected_tripleOneSet v₀ hconn
  · rw [tripleSet_def]; exact connected_tripleTwoSet v₀ hconn
  · rw [tripleSet_def]; exact connected_tripleThreeSet v₀ hconn

/-- Any finite graph whose isomorphism class lies in `tripleIsoSet i T v₀` is connected whenever
$T$ is connected. -/
theorem connected_of_toFinGraphIso_mem_tripleIsoSet (i : Fin 3) {V : Type*} [Finite V]
    {T : SimpleGraph V} (v₀ : V) (hconn : T.Connected)
    {W : Type*} [Finite W] {G : SimpleGraph W}
    (hmem : SimpleGraph.toFinGraphIso G ∈ tripleIsoSet i T v₀) : G.Connected := by
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  rw [tripleIsoSet_def] at hmem
  obtain ⟨H, hH, hmk⟩ := hmem
  rw [← mk_toSkeletalGraph_eq_toFinGraphIso, SimpleGraph.mk_eq_mk_finGraphIso_iff] at hmk
  obtain ⟨e⟩ := hmk
  exact (SimpleGraph.Iso.connected_iff ((toSkeletalGraphIso G).symm.trans e.symm)).mpr
    (connected_tripleSet i v₀ hconn H hH)

/-- Every canonical quotient representative `X.out.2` of a class `X ∈ tripleIsoSet i T v₀` is
connected whenever $T$ is connected. -/
theorem out_connected_of_mem_tripleIsoSet (i : Fin 3) {V : Type*} [Finite V]
    {T : SimpleGraph V} (v₀ : V) (hconn : T.Connected)
    {X : SimpleGraph.FinGraphIso} (hmem : X ∈ tripleIsoSet i T v₀) : X.out.2.Connected := by
  have : Fintype V := Fintype.ofFinite V
  rw [tripleIsoSet_def] at hmem
  obtain ⟨H, hH, rfl⟩ := hmem
  obtain ⟨e⟩ := SimpleGraph.mk_eq_mk_finGraphIso_iff.mp
    (Quotient.out_eq (SimpleGraph.FinGraphIso.mk H))
  exact (SimpleGraph.Iso.connected_iff e).mpr (connected_tripleSet i v₀ hconn H hH)

/-- The three graphs in $\mathcal{H}_1(T)$ are pairwise non-isomorphic whenever $T$ is connected
and non-bipartite. -/
theorem tripleOneSet_not_iso {V : Type*} [Finite V] {T : SimpleGraph V} (v₀ : V)
    (hconn : T.Connected) (hnbip : ¬ T.IsBipartite) :
    ¬ Nonempty (graphTPrime T v₀ ≃g graphDb01TPrime T v₀) ∧
      ¬ Nonempty (graphTPrime T v₀ ≃g
        SimpleGraph.cycleGraph (2 * Nat.card V)) ∧
      ¬ Nonempty (graphDb01TPrime T v₀ ≃g
        SimpleGraph.cycleGraph (2 * Nat.card V)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hN3 : 3 ≤ vertexCount T := three_le_vertexCount_of_connected_not_isBipartite hconn hnbip
  have hNM : vertexCount T ≤ edgeCount T :=
    vertexCount_le_edgeCount_of_connected_not_isBipartite hconn hnbip
  have hN_card : 3 ≤ Nat.card V := by rw [← vertexCount_def T]; exact hN3
  obtain ⟨hn1, _, _⟩ := params_graphTPrime T v₀
  obtain ⟨hn2, hm2, _⟩ := params_graphDb01TPrime T v₀
  obtain ⟨hn3, hm3, _⟩ := params_cycleGraph_even (a := Nat.card V) (by omega)
  have hv3 : vertexCount (SimpleGraph.cycleGraph (2 * Nat.card V)) = 2 * Nat.card V := hn3
  have he3 : edgeCount (SimpleGraph.cycleGraph (2 * Nat.card V)) = 2 * Nat.card V := hm3
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨e⟩
    have hv := Iso.vertexCount_eq e
    omega
  · rintro ⟨e⟩
    have hv := Iso.vertexCount_eq e
    rw [hn1, hv3, vertexCount_def T] at hv
    omega
  · rintro ⟨e⟩
    have he := Iso.edgeCount_eq e
    rw [hm2, he3, ← vertexCount_def T] at he
    omega

/-- The three graphs in $\mathcal{H}_2(T)$ are pairwise non-isomorphic whenever $T$ is connected
and non-bipartite. -/
theorem tripleTwoSet_not_iso {V : Type*} [Finite V] {T : SimpleGraph V} (v₀ : V)
    (hconn : T.Connected) (hnbip : ¬ T.IsBipartite) :
    ¬ Nonempty ((⊤ : SimpleGraph (Fin 2)) ≃g graphTPrime T v₀) ∧
      ¬ Nonempty ((⊤ : SimpleGraph (Fin 2)) ≃g graphTripleTwoThird T v₀) ∧
      ¬ Nonempty (graphTPrime T v₀ ≃g graphTripleTwoThird T v₀) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hN3 : 3 ≤ vertexCount T := three_le_vertexCount_of_connected_not_isBipartite hconn hnbip
  obtain ⟨hnE, _, _⟩ := params_top_fin_two
  obtain ⟨hn1, _, _⟩ := params_graphTPrime T v₀
  obtain ⟨hn2, _, _⟩ := params_graphTripleTwoThird T v₀
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨e⟩ <;> have hv := Iso.vertexCount_eq e <;> omega

/-- The three graphs in $\mathcal{H}_3(T)$ are pairwise non-isomorphic whenever $T$ is connected
and non-bipartite. -/
theorem tripleThreeSet_not_iso {V : Type*} [Fintype V] {T : SimpleGraph V} (v₀ : V)
    (hconn : T.Connected) (hnbip : ¬ T.IsBipartite) :
    ¬ Nonempty (T ≃g graphTPrime T v₀) ∧
      ¬ Nonempty (T ≃g graphTripleThreeThird T v₀) ∧
      ¬ Nonempty (graphTPrime T v₀ ≃g graphTripleThreeThird T v₀) := by
  classical
  have hN3 : 3 ≤ vertexCount T := three_le_vertexCount_of_connected_not_isBipartite hconn hnbip
  obtain ⟨hn1, _, _⟩ := params_graphTPrime T v₀
  obtain ⟨hn2, _, _⟩ := params_graphTripleThreeThird T v₀
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨e⟩ <;> have hv := Iso.vertexCount_eq e <;> omega

/-- Each constructed set $\mathcal{H}_i(T)$ contains exactly three distinct graphs. -/
theorem ncard_tripleSet (i : Fin 3) {V : Type*} [Fintype V] {T : SimpleGraph V} (v₀ : V)
    (hconn : T.Connected) (hnbip : ¬ T.IsBipartite) :
    (tripleSet i T v₀).ncard = 3 := by
  fin_cases i
  · rw [tripleSet_def, tripleOneSet_def]
    obtain ⟨h12, h13, h23⟩ := tripleOneSet_not_iso v₀ hconn hnbip
    rw [Nat.card_eq_fintype_card] at h13 h23
    refine ncard_triple_of_ne (ne_skeletal_of_not_iso ?_) (ne_skeletal_of_not_iso ?_)
      (ne_skeletal_of_not_iso ?_)
    · rintro ⟨e⟩
      exact h12 ⟨(toSkeletalGraphIso _).symm.trans (e.trans (toSkeletalGraphIso _))⟩
    · rintro ⟨e⟩
      exact h13 ⟨(toSkeletalGraphIso _).symm.trans (e.trans (toSkeletalGraphIso _))⟩
    · rintro ⟨e⟩
      exact h23 ⟨(toSkeletalGraphIso _).symm.trans (e.trans (toSkeletalGraphIso _))⟩
  · rw [tripleSet_def, tripleTwoSet_def]
    obtain ⟨h12, h13, h23⟩ := tripleTwoSet_not_iso v₀ hconn hnbip
    refine ncard_triple_of_ne (ne_skeletal_of_not_iso ?_) (ne_skeletal_of_not_iso ?_)
      (ne_skeletal_of_not_iso ?_)
    · rintro ⟨e⟩
      exact h12 ⟨(toSkeletalGraphIso _).symm.trans (e.trans (toSkeletalGraphIso _))⟩
    · rintro ⟨e⟩
      exact h13 ⟨(toSkeletalGraphIso _).symm.trans (e.trans (toSkeletalGraphIso _))⟩
    · rintro ⟨e⟩
      exact h23 ⟨(toSkeletalGraphIso _).symm.trans (e.trans (toSkeletalGraphIso _))⟩
  · rw [tripleSet_def, tripleThreeSet_def]
    obtain ⟨h12, h13, h23⟩ := tripleThreeSet_not_iso v₀ hconn hnbip
    refine ncard_triple_of_ne (ne_skeletal_of_not_iso ?_) (ne_skeletal_of_not_iso ?_)
      (ne_skeletal_of_not_iso ?_)
    · rintro ⟨e⟩
      exact h12 ⟨(toSkeletalGraphIso _).symm.trans (e.trans (toSkeletalGraphIso _))⟩
    · rintro ⟨e⟩
      exact h13 ⟨(toSkeletalGraphIso _).symm.trans (e.trans (toSkeletalGraphIso _))⟩
    · rintro ⟨e⟩
      exact h23 ⟨(toSkeletalGraphIso _).symm.trans (e.trans (toSkeletalGraphIso _))⟩

/-- Each constructed set $\mathcal{H}_i(T)$ contains exactly three pairwise non-isomorphic graph
classes in `SimpleGraph.FinGraphIso`. -/
theorem ncard_tripleIsoSet (i : Fin 3) {V : Type*} [Finite V] {T : SimpleGraph V} (v₀ : V)
    (hconn : T.Connected) (hnbip : ¬ T.IsBipartite) :
    (tripleIsoSet i T v₀).ncard = 3 := by
  have : Fintype V := Fintype.ofFinite V
  rw [tripleIsoSet_def, tripleSet_def]
  fin_cases i
  · rw [tripleOneSet_def, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    obtain ⟨h12, h13, h23⟩ := tripleOneSet_not_iso v₀ hconn hnbip
    rw [Nat.card_eq_fintype_card] at h13 h23
    exact ncard_triple_of_ne (ne_finGraphIso_of_not_iso h12)
      (ne_finGraphIso_of_not_iso h13) (ne_finGraphIso_of_not_iso h23)
  · rw [tripleTwoSet_def, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    obtain ⟨h12, h13, h23⟩ := tripleTwoSet_not_iso v₀ hconn hnbip
    exact ncard_triple_of_ne (ne_finGraphIso_of_not_iso h12)
      (ne_finGraphIso_of_not_iso h13) (ne_finGraphIso_of_not_iso h23)
  · rw [tripleThreeSet_def, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    obtain ⟨h12, h13, h23⟩ := tripleThreeSet_not_iso v₀ hconn hnbip
    exact ncard_triple_of_ne (ne_finGraphIso_of_not_iso h12)
      (ne_finGraphIso_of_not_iso h13) (ne_finGraphIso_of_not_iso h23)

/-- The single edge `⊤ : SimpleGraph (Fin 2)` belongs to $\mathcal{H}_2(T)$. -/
theorem tripleTwoSet_mem_edge {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V) :
    toSkeletalGraph (⊤ : SimpleGraph (Fin 2)) ∈ tripleTwoSet T v₀ := by
  rw [tripleTwoSet_def]
  exact Set.mem_insert _ _

/-- The base graph $T$ itself belongs to $\mathcal{H}_3(T)$. -/
theorem tripleThreeSet_mem_self {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V) :
    toSkeletalGraph T ∈ tripleThreeSet T v₀ := by
  rw [tripleThreeSet_def]
  exact Set.mem_insert _ _

/-- The single-edge isomorphism class belongs to `tripleIsoSet 1 T v₀`. -/
theorem tripleTwoSet_iso_mem_edge {V : Type*} [Finite V] (T : SimpleGraph V) (v₀ : V) :
    SimpleGraph.toFinGraphIso (⊤ : SimpleGraph (Fin 2)) ∈ tripleIsoSet 1 T v₀ := by
  have : Fintype V := Fintype.ofFinite V
  rw [tripleIsoSet_def, tripleSet_def]
  exact ⟨_, tripleTwoSet_mem_edge T v₀, mk_toSkeletalGraph_eq_toFinGraphIso _⟩

/-- The isomorphism class of `T` belongs to `tripleIsoSet 2 T v₀`. -/
theorem tripleThreeSet_iso_mem_self {V : Type*} [Finite V] (T : SimpleGraph V) (v₀ : V) :
    SimpleGraph.toFinGraphIso T ∈ tripleIsoSet 2 T v₀ := by
  have : Fintype V := Fintype.ofFinite V
  rw [tripleIsoSet_def, tripleSet_def]
  exact ⟨_, tripleThreeSet_mem_self T v₀, mk_toSkeletalGraph_eq_toFinGraphIso _⟩

private theorem iso_chromaticNumber_eq {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) : G₁.chromaticNumber = G₂.chromaticNumber :=
  le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom e.toHom)
    (SimpleGraph.chromaticNumber_mono_of_hom e.symm.toHom)

/-- Every graph $H \in \mathcal{H}_3(T)$ has the same chromatic number as $T$, whenever $T$ is
non-bipartite. -/
theorem tripleThreeSet_chromaticNumber {V : Type*} [Fintype V] {T : SimpleGraph V} (v₀ : V)
    (hnbip : ¬ T.IsBipartite) :
    ∀ H ∈ tripleThreeSet T v₀, H.2.chromaticNumber = T.chromaticNumber := by
  have hχ3 : 3 ≤ T.chromaticNumber := three_le_chromaticNumber_of_not_isBipartite hnbip
  have hχ2 : 2 ≤ T.chromaticNumber := le_trans (by decide : (2 : ℕ∞) ≤ 3) hχ3
  intro H hH
  rw [tripleThreeSet_def] at hH
  rcases hH with rfl | rfl | rfl
  · exact iso_chromaticNumber_eq (toSkeletalGraphIso T)
  · exact (iso_chromaticNumber_eq (toSkeletalGraphIso (graphTPrime T v₀))).trans
      (chromaticNumber_graphTPrime v₀ hχ2)
  · exact (iso_chromaticNumber_eq (toSkeletalGraphIso (graphTripleThreeThird T v₀))).trans
      (chromaticNumber_graphTripleThreeThird v₀ hχ2)

/-- Every graph $H \in \mathcal{H}_3(T)$ has at most $8 |V(T)|$ vertices (linear in $|V(T)|$),
whenever $T$ is connected and non-bipartite. -/
theorem tripleThreeSet_vertexCount_le {V : Type*} [Fintype V] {T : SimpleGraph V} (v₀ : V)
    (hconn : T.Connected) (hnbip : ¬ T.IsBipartite) :
    ∀ H ∈ tripleThreeSet T v₀, vertexCount H.2 ≤ 8 * vertexCount T := by
  classical
  have hN3 : 3 ≤ vertexCount T := three_le_vertexCount_of_connected_not_isBipartite hconn hnbip
  obtain ⟨hn1, _, _⟩ := params_graphTPrime T v₀
  obtain ⟨hn3, _, _⟩ := params_graphTripleThreeThird T v₀
  intro H hH
  rw [tripleThreeSet_def] at hH
  rcases hH with rfl | rfl | rfl
  · rw [Iso.vertexCount_eq (toSkeletalGraphIso T)]; omega
  · rw [Iso.vertexCount_eq (toSkeletalGraphIso (graphTPrime T v₀)), hn1]; omega
  · rw [Iso.vertexCount_eq (toSkeletalGraphIso (graphTripleThreeThird T v₀)), hn3]

/-- Every graph $H \in \mathcal{H}_3(T)$ has edge count bounded linearly in $m(T)$ and $n(T)$
(specifically `edgeCount H.2 ≤ 4 * edgeCount T + 4 + 4 * vertexCount T ≤ 8 * edgeCount T + 4`),
whenever $T$ is connected and non-bipartite. -/
theorem tripleThreeSet_edgeCount_le {V : Type*} [Fintype V] {T : SimpleGraph V} (v₀ : V)
    (hconn : T.Connected) (hnbip : ¬ T.IsBipartite) :
    ∀ H ∈ tripleThreeSet T v₀,
      edgeCount H.2 ≤ 4 * edgeCount T + 4 + 4 * vertexCount T ∧
        edgeCount H.2 ≤ 8 * edgeCount T + 4 := by
  classical
  have hN3 : 3 ≤ vertexCount T := three_le_vertexCount_of_connected_not_isBipartite hconn hnbip
  have hNM : vertexCount T ≤ edgeCount T :=
    vertexCount_le_edgeCount_of_connected_not_isBipartite hconn hnbip
  obtain ⟨_, hm1, _⟩ := params_graphTPrime T v₀
  obtain ⟨_, hm3, _⟩ := params_graphTripleThreeThird T v₀
  intro H hH
  rw [tripleThreeSet_def] at hH
  rcases hH with rfl | rfl | rfl
  · rw [Iso.edgeCount_eq (toSkeletalGraphIso T)]; omega
  · rw [Iso.edgeCount_eq (toSkeletalGraphIso (graphTPrime T v₀)), hm1]; omega
  · rw [Iso.edgeCount_eq (toSkeletalGraphIso (graphTripleThreeThird T v₀)), hm3]; omega

end StructuralProperties

/-! ### 2. Theorem 3.1 (`theorem:explicit`) — Three Infinite Families -/

section TheoremExplicit

/-- Every triple $\mathcal{H}_i(T)$ (`i : Fin 3`) associated to a connected non-bipartite finite
graph `T` with root `v₀` is forcing. -/
theorem isForcingSet_tripleSet (i : Fin 3) {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V)
    (hconn : T.Connected) (hnbip : ¬ T.IsBipartite) :
    IsForcingSet (tripleSet i T v₀) := by
  fin_cases i
  · rw [tripleSet_def, tripleOneSet_def]
    have hN3 : 3 ≤ vertexCount T := three_le_vertexCount_of_connected_not_isBipartite hconn hnbip
    have hN2 : 2 ≤ Fintype.card V := by rw [← vertexCount_eq_card T]; omega
    exact isForcingSet_tripleFirst_of_iso hN2 T v₀
      (toSkeletalGraphIso (graphTPrime T v₀))
      (toSkeletalGraphIso (graphDb01TPrime T v₀))
      (toSkeletalGraphIso (SimpleGraph.cycleGraph (2 * Fintype.card V)))
  · rw [tripleSet_def, tripleTwoSet_def]
    exact isForcingSet_tripleSecond_of_iso T v₀
      (toSkeletalGraphIso (⊤ : SimpleGraph (Fin 2)))
      (toSkeletalGraphIso (graphTPrime T v₀))
      (toSkeletalGraphIso (graphTripleTwoThird T v₀))
  · rw [tripleSet_def, tripleThreeSet_def]
    exact isForcingSet_tripleThird T v₀

/-- Isomorphism-class version of forcing for every triple $\mathcal{H}_i(T)$ (`i : Fin 3`) on
`[Finite V]`. -/
theorem isForcingIsoSet_tripleIsoSet (i : Fin 3) {V : Type*} [Finite V] (T : SimpleGraph V)
    (v₀ : V) (hconn : T.Connected) (hnbip : ¬ T.IsBipartite) :
    IsForcingIsoSet (tripleIsoSet i T v₀) := by
  have : Fintype V := Fintype.ofFinite V
  rw [tripleIsoSet_def, isForcingIsoSet_image_mk_iff]
  exact isForcingSet_tripleSet i T v₀ hconn hnbip

/-- **Theorem 3.1 (`theorem:explicit`)**: for every `i : Fin 3` and every connected non-bipartite
finite graph `T` with distinguished vertex `v₀`, $\mathcal{H}_i(T)$ consists of three pairwise
non-isomorphic connected graphs, is forcing, and contains no forcing pair. -/
theorem theorem_explicit (i : Fin 3) {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V)
    (hconn : T.Connected) (hnbip : ¬ T.IsBipartite) :
    (tripleSet i T v₀).ncard = 3 ∧
      (tripleIsoSet i T v₀).ncard = 3 ∧
      (∀ H ∈ tripleSet i T v₀, H.2.Connected) ∧
      IsForcingSet (tripleSet i T v₀) ∧
      (∀ H₁ ∈ tripleSet i T v₀, ∀ H₂ ∈ tripleSet i T v₀,
        ∀ {S₁ S₂ : SkeletalGraph}, S₁.2 ≃g H₁.2 → S₂.2 ≃g H₂.2 → ¬ IsForcingSet {S₁, S₂}) :=
  ⟨ncard_tripleSet i v₀ hconn hnbip,
   ncard_tripleIsoSet i v₀ hconn hnbip,
   connected_tripleSet i v₀ hconn,
   isForcingSet_tripleSet i T v₀ hconn hnbip,
   fun _ h₁ _ h₂ _ _ e₁ e₂ ↦ theorem_non_forcing i T v₀ hconn hnbip h₁ h₂ e₁ e₂⟩

/-- Isomorphism-quotient form of **Theorem 3.1 (`theorem:explicit`)** for `[Finite V]`:
$\mathcal{H}_i(T)$ consists of three distinct connected graph isomorphism classes in
`SimpleGraph.FinGraphIso`, is forcing, and contains no forcing pair. -/
theorem theorem_explicit_iso (i : Fin 3) {V : Type*} [Finite V] (T : SimpleGraph V) (v₀ : V)
    (hconn : T.Connected) (hnbip : ¬ T.IsBipartite) :
    (tripleIsoSet i T v₀).ncard = 3 ∧
      (∀ X ∈ tripleIsoSet i T v₀, X.out.2.Connected) ∧
      IsForcingIsoSet (tripleIsoSet i T v₀) ∧
      (∀ X₁ ∈ tripleIsoSet i T v₀, ∀ X₂ ∈ tripleIsoSet i T v₀, ¬ IsForcingIsoSet {X₁, X₂}) :=
  ⟨ncard_tripleIsoSet i v₀ hconn hnbip,
   fun _ hmem ↦ out_connected_of_mem_tripleIsoSet i v₀ hconn hmem,
   isForcingIsoSet_tripleIsoSet i T v₀ hconn hnbip,
   fun _ h₁ _ h₂ ↦ theorem_non_forcing_iso i T v₀ hconn hnbip h₁ h₂⟩

end TheoremExplicit

/-! ### 3. Theorem 1.2 (`theorem:main`) — Connected Forcing Triples with No Forcing Pairs -/

section TheoremMain

private lemma connected_top_fin_three : (⊤ : SimpleGraph (Fin 3)).Connected :=
  SimpleGraph.connected_top

private lemma not_isBipartite_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite := by
  rintro ⟨C⟩
  have h01 : C 0 ≠ C 1 := C.valid (by decide)
  have h02 : C 0 ≠ C 2 := C.valid (by decide)
  have h12 : C 1 ≠ C 2 := C.valid (by decide)
  have h : ∀ a b c : Fin 2, a ≠ b → a ≠ c → b ≠ c → False := by decide
  exact h (C 0) (C 1) (C 2) h01 h02 h12

private lemma not_iso_of_toSkeletalGraph {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (h : ¬ Nonempty (G₁ ≃g G₂)) :
    ¬ Nonempty ((toSkeletalGraph G₁).2 ≃g (toSkeletalGraph G₂).2) := by
  rintro ⟨e⟩
  exact h ⟨(toSkeletalGraphIso G₁).symm.trans (e.trans (toSkeletalGraphIso G₂))⟩

private lemma main_witness_of_triple {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃}
    (h12 : ¬ Nonempty (G₁ ≃g G₂)) (h13 : ¬ Nonempty (G₁ ≃g G₃)) (h23 : ¬ Nonempty (G₂ ≃g G₃))
    (hC : ∀ H ∈ ({toSkeletalGraph G₁, toSkeletalGraph G₂, toSkeletalGraph G₃} :
      Set SkeletalGraph), H.2.Connected)
    (hF : IsForcingSet {toSkeletalGraph G₁, toSkeletalGraph G₂, toSkeletalGraph G₃})
    (hNF : ∀ H₁ ∈ ({toSkeletalGraph G₁, toSkeletalGraph G₂, toSkeletalGraph G₃} :
        Set SkeletalGraph),
      ∀ H₂ ∈ ({toSkeletalGraph G₁, toSkeletalGraph G₂, toSkeletalGraph G₃} : Set SkeletalGraph),
      ∀ {S₁ S₂ : SkeletalGraph}, S₁.2 ≃g H₁.2 → S₂.2 ≃g H₂.2 → ¬ IsForcingSet {S₁, S₂}) :
    ∃ H₁ H₂ H₃ : SkeletalGraph,
      H₁.2.Connected ∧ H₂.2.Connected ∧ H₃.2.Connected ∧
        ¬ Nonempty (H₁.2 ≃g H₂.2) ∧ ¬ Nonempty (H₁.2 ≃g H₃.2) ∧
        ¬ Nonempty (H₂.2 ≃g H₃.2) ∧
        IsForcingSet {H₁, H₂, H₃} ∧
        ¬ IsForcingSet {H₁, H₂} ∧ ¬ IsForcingSet {H₁, H₃} ∧ ¬ IsForcingSet {H₂, H₃} := by
  have hm1 : toSkeletalGraph G₁ ∈ ({toSkeletalGraph G₁, toSkeletalGraph G₂, toSkeletalGraph G₃} :
      Set SkeletalGraph) := Set.mem_insert _ _
  have hm2 : toSkeletalGraph G₂ ∈ ({toSkeletalGraph G₁, toSkeletalGraph G₂, toSkeletalGraph G₃} :
      Set SkeletalGraph) := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hm3 : toSkeletalGraph G₃ ∈ ({toSkeletalGraph G₁, toSkeletalGraph G₂, toSkeletalGraph G₃} :
      Set SkeletalGraph) := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  exact ⟨_, _, _, hC _ hm1, hC _ hm2, hC _ hm3,
    not_iso_of_toSkeletalGraph h12, not_iso_of_toSkeletalGraph h13,
    not_iso_of_toSkeletalGraph h23, hF,
    hNF _ hm1 _ hm2 SimpleGraph.Iso.refl SimpleGraph.Iso.refl,
    hNF _ hm1 _ hm3 SimpleGraph.Iso.refl SimpleGraph.Iso.refl,
    hNF _ hm2 _ hm3 SimpleGraph.Iso.refl SimpleGraph.Iso.refl⟩

/-- Each of the three families (`i : Fin 3`), instantiated at the triangle $K_3$, exhibits three
connected, pairwise non-isomorphic graphs forming a forcing triple with no forcing pair. -/
theorem theorem_main_family (i : Fin 3) :
    ∃ H₁ H₂ H₃ : SkeletalGraph,
      H₁.2.Connected ∧ H₂.2.Connected ∧ H₃.2.Connected ∧
        ¬ Nonempty (H₁.2 ≃g H₂.2) ∧ ¬ Nonempty (H₁.2 ≃g H₃.2) ∧
        ¬ Nonempty (H₂.2 ≃g H₃.2) ∧
        IsForcingSet {H₁, H₂, H₃} ∧
        ¬ IsForcingSet {H₁, H₂} ∧ ¬ IsForcingSet {H₁, H₃} ∧ ¬ IsForcingSet {H₂, H₃} := by
  let T : SimpleGraph (Fin 3) := ⊤
  have hconn : T.Connected := connected_top_fin_three
  have hnbip : ¬ T.IsBipartite := not_isBipartite_top_fin_three
  obtain ⟨_, _, hC, hF, hNF⟩ := theorem_explicit i T 0 hconn hnbip
  fin_cases i
  · rw [tripleSet_def, tripleOneSet_def] at hC hF hNF
    obtain ⟨h12, h13, h23⟩ := tripleOneSet_not_iso (T := T) 0 hconn hnbip
    rw [Nat.card_eq_fintype_card] at h13 h23
    exact main_witness_of_triple h12 h13 h23 hC hF hNF
  · rw [tripleSet_def, tripleTwoSet_def] at hC hF hNF
    obtain ⟨h12, h13, h23⟩ := tripleTwoSet_not_iso (T := T) 0 hconn hnbip
    exact main_witness_of_triple h12 h13 h23 hC hF hNF
  · rw [tripleSet_def, tripleThreeSet_def] at hC hF hNF
    obtain ⟨h12, h13, h23⟩ := tripleThreeSet_not_iso (T := T) 0 hconn hnbip
    exact main_witness_of_triple h12 h13 h23 hC hF hNF

/-- **Theorem 1.2 (`theorem:main`)**: there exist three connected, pairwise non-isomorphic finite
graphs forming a forcing triple with no forcing pair. -/
theorem theorem_main :
    ∃ H₁ H₂ H₃ : SkeletalGraph,
      H₁.2.Connected ∧ H₂.2.Connected ∧ H₃.2.Connected ∧
        ¬ Nonempty (H₁.2 ≃g H₂.2) ∧ ¬ Nonempty (H₁.2 ≃g H₃.2) ∧
        ¬ Nonempty (H₂.2 ≃g H₃.2) ∧
        IsForcingSet {H₁, H₂, H₃} ∧
        ¬ IsForcingSet {H₁, H₂} ∧ ¬ IsForcingSet {H₁, H₃} ∧ ¬ IsForcingSet {H₂, H₃} :=
  theorem_main_family 0

/-- Set-based version of **Theorem 1.2 (`theorem:main`)**: there exists a set of three pairwise
non-isomorphic connected graphs in `SkeletalGraph` that is forcing and contains no forcing pair. -/
theorem theorem_main_set :
    ∃ ℋ : Set SkeletalGraph,
      ℋ.ncard = 3 ∧
        (SimpleGraph.FinGraphIso.mk '' ℋ).ncard = 3 ∧
        (∀ H ∈ ℋ, H.2.Connected) ∧
        IsForcingSet ℋ ∧
        (∀ H₁ ∈ ℋ, ∀ H₂ ∈ ℋ,
          ∀ {S₁ S₂ : SkeletalGraph}, S₁.2 ≃g H₁.2 → S₂.2 ≃g H₂.2 → ¬ IsForcingSet {S₁, S₂}) := by
  refine ⟨tripleSet 0 (⊤ : SimpleGraph (Fin 3)) 0, ?_⟩
  have h := theorem_explicit 0 (⊤ : SimpleGraph (Fin 3)) 0 connected_top_fin_three
    not_isBipartite_top_fin_three
  rw [← tripleIsoSet_def]
  exact h

/-- Isomorphism-quotient version of **Theorem 1.2 (`theorem:main`)**: there exists a set of three
connected graph isomorphism classes in `SimpleGraph.FinGraphIso` that is forcing and contains no
forcing pair. -/
theorem theorem_main_iso :
    ∃ ℋ : Set SimpleGraph.FinGraphIso,
      ℋ.ncard = 3 ∧
        (∀ X ∈ ℋ, X.out.2.Connected) ∧
        IsForcingIsoSet ℋ ∧
        (∀ X₁ ∈ ℋ, ∀ X₂ ∈ ℋ, ¬ IsForcingIsoSet {X₁, X₂}) :=
  ⟨tripleIsoSet 0 (⊤ : SimpleGraph (Fin 3)) 0,
    theorem_explicit_iso 0 (⊤ : SimpleGraph (Fin 3)) 0 connected_top_fin_three
      not_isBipartite_top_fin_three⟩

/-- Concrete non-complete, connected, non-bipartite witness (`C_5`) instantiating
Theorem 3.1 (`theorem_explicit_iso`) and the chromatic-number and linear-size bounds of
$\mathcal{H}_3(C_5)$. -/
theorem theorem_explicit_cycleFive (i : Fin 3) :
    (tripleIsoSet i (SimpleGraph.cycleGraph 5) 0).ncard = 3 ∧
      (∀ X ∈ tripleIsoSet i (SimpleGraph.cycleGraph 5) 0, X.out.2.Connected) ∧
      IsForcingIsoSet (tripleIsoSet i (SimpleGraph.cycleGraph 5) 0) ∧
      (∀ X₁ ∈ tripleIsoSet i (SimpleGraph.cycleGraph 5) 0,
        ∀ X₂ ∈ tripleIsoSet i (SimpleGraph.cycleGraph 5) 0, ¬ IsForcingIsoSet {X₁, X₂}) ∧
      (∀ H ∈ tripleThreeSet (SimpleGraph.cycleGraph 5) 0,
        H.2.chromaticNumber = (SimpleGraph.cycleGraph 5).chromaticNumber ∧
          vertexCount H.2 ≤ 8 * vertexCount (SimpleGraph.cycleGraph 5) ∧
          edgeCount H.2 ≤ 8 * edgeCount (SimpleGraph.cycleGraph 5) + 4) := by
  have hexp := theorem_explicit_iso i (SimpleGraph.cycleGraph 5) 0
    connected_cycleGraph_five not_isBipartite_cycleGraph_five
  refine ⟨hexp.1, hexp.2.1, hexp.2.2.1, hexp.2.2.2, fun H hH ↦ ?_⟩
  exact ⟨tripleThreeSet_chromaticNumber 0 not_isBipartite_cycleGraph_five H hH,
    tripleThreeSet_vertexCount_le 0 connected_cycleGraph_five not_isBipartite_cycleGraph_five H hH,
    (tripleThreeSet_edgeCount_le 0 connected_cycleGraph_five
      not_isBipartite_cycleGraph_five H hH).2⟩

end TheoremMain

end Papers.arxiv_2312_05969
