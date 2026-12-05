module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dheer Noal Desai, "Spectral Turán problems
   for intersecting even cycles", arXiv:2303.15635, https://arxiv.org/abs/2303.15635, DOI:
   https://doi.org/10.1016/j.laa.2023.11.018. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NonnegMatrixBounds
public import Papers.arxiv_2303_15635.AlmostBipartiteAndMinors
public import Papers.arxiv_2303_15635.Definitions

import Papers.arxiv_2303_15635.MainTheorems

/-!
# Minor-Free Spectral Turán Applications (`arXiv:2303.15635`)

This module formalizes Section 6 of Dheer Noal Desai, *Spectral Turán problems for intersecting
even cycles* (`main.tex`, `arXiv:2303.15635`), under standard Lean
axioms: the minor-free spectral upper bounds, minor-freeness of the extremal templates
$S_{n,\kappa}^+$ and $F_{n,t}$, the minor-free spectral Turán theorem for intersecting even
cycles, and the closing clique-join minor-extremality criterion.

## Main declarations

- **Remark 6**:
  `adjSpectralRadius_le_snkPlusGraph_of_not_isMinor_iec`,
  `adjSpectralRadius_le_fnkGraph_of_not_isMinor_iec_const_two`.
- **Remark 7**:
  `remark_snkPlusGraph_and_fnkGraph_not_isMinor`.
- **Theorem 6.1**:
  `minorSpex_intersectingEvenCycle_of_exists_three_le`,
  `minorSpex_intersectingEvenCycle_const_two`,
  `theorem_minor_free_iff`, `theorem_minor_free`.
- **Closing Clique-Join Minor Theorem (`main.tex:769–772`)**:
  `minorSpex_of_iso_join_disjointCliques_and_isSpexExtremal`,
  `minorSpex_iff_of_iso_join_disjointCliques_and_unique_spex`.

## Source correspondence

Corresponds to `main.tex`, Section 6 (`lines 733–772`).

## Formalization Notes

None in this module; source statement notes are documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2303_15635

open SimpleGraph

/-! ### 1. Remark 6: Spectral Radius Upper Bounds for Minor-Free Graphs -/

section RemarkSixOne

/-- Upper bound on the spectral radius of `(intersectingEvenCycle k)`-minor-free graphs when
`∃ i₀, 3 ≤ k i₀`: for `1 ≤ t`, `∀ i, 2 ≤ k i`, and `∃ i₀, 3 ≤ k i₀`, every sufficiently large
`(intersectingEvenCycle k)`-minor-free graph `G` satisfies
`G.adjSpectralRadius ≤ (snkPlusGraph |V| (kappaVal k)).adjSpectralRadius`. -/
theorem adjSpectralRadius_le_snkPlusGraph_of_not_isMinor_iec {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) (hmax : ∃ i₀, 3 ≤ k i₀) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → ¬ (intersectingEvenCycle k).IsMinor G →
      G.adjSpectralRadius ≤
        (snkPlusGraph (Fintype.card V) (kappaVal k)).adjSpectralRadius := by
  obtain ⟨N₁, hN₁⟩ := isSpexExtremal_intersectingEvenCycle_iff_of_exists_three_le ht hk hmax
  refine ⟨max N₁ (kappaVal k), fun {V} _ G _ hn hminor ↦ ?_⟩
  let n := Fintype.card V
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hκ_le : kappaVal k ≤ n := le_trans (le_max_right _ _) hn
  have hcard_snk : Fintype.card (Fin (kappaVal k) ⊕ Fin (n - kappaVal k)) = n := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hspex : (snkPlusGraph n (kappaVal k)).IsSpexExtremal (intersectingEvenCycle k) := by
    have hiff := hN₁ (snkPlusGraph n (kappaVal k)) (hcard_snk.symm ▸ hn1)
    rw [hcard_snk] at hiff
    exact hiff.mpr ⟨Iso.refl⟩
  exact adjSpectralRadius_le_of_not_isMinor_of_isSpexExtremal hminor hspex hcard_snk.symm

/-- Upper bound on the spectral radius of `(intersectingEvenCycle (fun _ : Fin t ↦ 2))`-minor-free
graphs: for `1 ≤ t`, every sufficiently large `(intersectingEvenCycle (fun _ : Fin t ↦ 2))`-minor-
free graph `G` satisfies `G.adjSpectralRadius ≤ (fnkGraph |V| t).adjSpectralRadius`. -/
theorem adjSpectralRadius_le_fnkGraph_of_not_isMinor_iec_const_two {t : ℕ} (ht : 1 ≤ t) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → ¬ (intersectingEvenCycle (fun _ : Fin t ↦ 2)).IsMinor G →
      G.adjSpectralRadius ≤ (fnkGraph (Fintype.card V) t).adjSpectralRadius := by
  obtain ⟨N₁, hN₁⟩ := isSpexExtremal_intersectingEvenCycle_const_two_iff ht
  refine ⟨max N₁ t, fun {V} _ G _ hn hminor ↦ ?_⟩
  let n := Fintype.card V
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have ht_le : t ≤ n := le_trans (le_max_right _ _) hn
  have hcard_fnk : Fintype.card (Fin t ⊕ Fin (n - t)) = n := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hspex : (fnkGraph n t).IsSpexExtremal (intersectingEvenCycle (fun _ : Fin t ↦ 2)) := by
    have hiff := hN₁ (fnkGraph n t) (hcard_fnk.symm ▸ hn1)
    rw [hcard_fnk] at hiff
    exact hiff.mpr ⟨Iso.refl⟩
  exact adjSpectralRadius_le_of_not_isMinor_of_isSpexExtremal hminor hspex hcard_fnk.symm

end RemarkSixOne

/-! ### 2. Remark 7: Minor-Freeness of $S_{n,\kappa}^+$ and $F_{n,t}$ -/

section RemarkSixTwo

/-- Minor-freeness of the extremal templates: for `1 ≤ t`, `∀ i, 2 ≤ k i`, and every `n : ℕ`,
`snkPlusGraph n (kappaVal k)` is `(intersectingEvenCycle k)`-minor-free and `fnkGraph n t` is
`(intersectingEvenCycle (fun _ : Fin t ↦ 2))`-minor-free. -/
theorem remark_snkPlusGraph_and_fnkGraph_not_isMinor {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) (n : ℕ) :
    ¬ (intersectingEvenCycle k).IsMinor (snkPlusGraph n (kappaVal k)) ∧
    ¬ (intersectingEvenCycle (fun _ : Fin t ↦ 2)).IsMinor (fnkGraph n t) :=
  ⟨not_isMinor_intersectingEvenCycle_snkPlusGraph n ht hk,
    not_isMinor_intersectingEvenCycle_const_two_fnkGraph n ht⟩

end RemarkSixTwo

/-! ### 3. Theorem 6.1: Minor-Free Spectral Turán Theorem for Intersecting Even Cycles -/

section TheoremSixThree

/-- Minor-free spectral extremal characterization when `∃ i₀, 3 ≤ k i₀`: for `1 ≤ t`,
`∀ i, 2 ≤ k i`, and `∃ i₀, 3 ≤ k i₀`, for every sufficiently large graph `G`, being
`(intersectingEvenCycle k)`-minor-free spectrally extremal is equivalent both to being spectrally
`(intersectingEvenCycle k)`-extremal and to `G ≃g snkPlusGraph |V| (kappaVal k)`. -/
theorem minorSpex_intersectingEvenCycle_of_exists_three_le {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) (hmax : ∃ i₀, 3 ≤ k i₀) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      (G.IsMinorSpexExtremal (intersectingEvenCycle k) ↔
        G.IsSpexExtremal (intersectingEvenCycle k)) ∧
      (G.IsMinorSpexExtremal (intersectingEvenCycle k) ↔
        Nonempty (G ≃g snkPlusGraph (Fintype.card V) (kappaVal k))) := by
  obtain ⟨N₁, hN₁⟩ := isSpexExtremal_intersectingEvenCycle_iff_of_exists_three_le ht hk hmax
  refine ⟨max N₁ (kappaVal k), fun {V} _ G _ hn ↦ ?_⟩
  let n := Fintype.card V
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hκ_le : kappaVal k ≤ n := le_trans (le_max_right _ _) hn
  have hcard_snk : Fintype.card (Fin (kappaVal k) ⊕ Fin (n - kappaVal k)) = n := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hspex : (snkPlusGraph n (kappaVal k)).IsSpexExtremal (intersectingEvenCycle k) := by
    have hiff := hN₁ (snkPlusGraph n (kappaVal k)) (hcard_snk.symm ▸ hn1)
    rw [hcard_snk] at hiff
    exact hiff.mpr ⟨Iso.refl⟩
  have huniq : ∀ (G' : SimpleGraph (Fin (kappaVal k) ⊕ Fin (n - kappaVal k)))
      [DecidableRel G'.Adj], G'.IsSpexExtremal (intersectingEvenCycle k) →
      Nonempty (G' ≃g snkPlusGraph n (kappaVal k)) := by
    intro G' _ hG'
    have hiff := hN₁ G' (hcard_snk.symm ▸ hn1)
    rw [hcard_snk] at hiff
    exact hiff.mp hG'
  obtain ⟨s, b, hiso⟩ := snkPlusGraph_iso_join_disjointCliquesGraph n (kappaVal k)
  exact (isMinorSpexExtremal_iff_isSpexExtremal_of_iso_join_disjointCliques
    hiso hspex huniq).2.2 G hcard_snk.symm

/-- Minor-free spectral extremal characterization for intersecting `4`-cycles: for `1 ≤ t`, for
every sufficiently large graph `G`, being `(intersectingEvenCycle (fun _ : Fin t ↦ 2))`-minor-free
spectrally extremal is equivalent both to being spectrally extremal for that forbidden subgraph
and to `G ≃g fnkGraph |V| t`. -/
theorem minorSpex_intersectingEvenCycle_const_two {t : ℕ} (ht : 1 ≤ t) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      (G.IsMinorSpexExtremal (intersectingEvenCycle (fun _ : Fin t ↦ 2)) ↔
        G.IsSpexExtremal (intersectingEvenCycle (fun _ : Fin t ↦ 2))) ∧
      (G.IsMinorSpexExtremal (intersectingEvenCycle (fun _ : Fin t ↦ 2)) ↔
        Nonempty (G ≃g fnkGraph (Fintype.card V) t)) := by
  obtain ⟨N₁, hN₁⟩ := isSpexExtremal_intersectingEvenCycle_const_two_iff ht
  refine ⟨max N₁ t, fun {V} _ G _ hn ↦ ?_⟩
  let n := Fintype.card V
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have ht_le : t ≤ n := le_trans (le_max_right _ _) hn
  have hcard_fnk : Fintype.card (Fin t ⊕ Fin (n - t)) = n := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hspex : (fnkGraph n t).IsSpexExtremal (intersectingEvenCycle (fun _ : Fin t ↦ 2)) := by
    have hiff := hN₁ (fnkGraph n t) (hcard_fnk.symm ▸ hn1)
    rw [hcard_fnk] at hiff
    exact hiff.mpr ⟨Iso.refl⟩
  have huniq : ∀ (G' : SimpleGraph (Fin t ⊕ Fin (n - t))) [DecidableRel G'.Adj],
      G'.IsSpexExtremal (intersectingEvenCycle (fun _ : Fin t ↦ 2)) →
      Nonempty (G' ≃g fnkGraph n t) := by
    intro G' _ hG'
    have hiff := hN₁ G' (hcard_fnk.symm ▸ hn1)
    rw [hcard_fnk] at hiff
    exact hiff.mp hG'
  obtain ⟨s, b, hiso⟩ := fnkGraph_iso_join_disjointCliquesGraph n t
  exact (isMinorSpexExtremal_iff_isSpexExtremal_of_iso_join_disjointCliques
    hiso hspex huniq).2.2 G hcard_fnk.symm

/-- Combined minor-free spectral extremal characterization (equivalence form): for `1 ≤ t` and
`∀ i, 2 ≤ k i`, for every sufficiently large graph `G`, `G.IsMinorSpexExtremal C` is equivalent to
`G.IsSpexExtremal C`, and characterizes `G` up to isomorphism as `fnkGraph |V| t` when
`∀ i, k i = 2` and as `snkPlusGraph |V| (kappaVal k)` when `∃ i₀, 3 ≤ k i₀`. -/
theorem theorem_minor_free_iff {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      (G.IsMinorSpexExtremal (intersectingEvenCycle k) ↔
        G.IsSpexExtremal (intersectingEvenCycle k)) ∧
      ((∀ i, k i = 2) →
        (G.IsMinorSpexExtremal (intersectingEvenCycle k) ↔
          Nonempty (G ≃g fnkGraph (Fintype.card V) t))) ∧
      ((∃ i₀, 3 ≤ k i₀) →
        (G.IsMinorSpexExtremal (intersectingEvenCycle k) ↔
          Nonempty (G ≃g snkPlusGraph (Fintype.card V) (kappaVal k)))) := by
  by_cases hmax : ∃ i₀, 3 ≤ k i₀
  · obtain ⟨N₀, hN₀⟩ := minorSpex_intersectingEvenCycle_of_exists_three_le ht hk hmax
    refine ⟨N₀, fun {V} _ G _ hn ↦ ?_⟩
    obtain ⟨hiff1, hiff2⟩ := hN₀ G hn
    refine ⟨hiff1, fun hall ↦ ?_, fun _ ↦ hiff2⟩
    obtain ⟨i₀, hi₀⟩ := hmax
    have := hall i₀
    omega
  · have hk2 : k = fun _ : Fin t ↦ 2 := by
      funext i
      have h1 := hk i
      have h2 : ¬ 3 ≤ k i := fun h ↦ hmax ⟨i, h⟩
      omega
    subst hk2
    obtain ⟨N₀, hN₀⟩ := minorSpex_intersectingEvenCycle_const_two ht
    refine ⟨N₀, fun {V} _ G _ hn ↦ ?_⟩
    obtain ⟨hiff1, hiff2⟩ := hN₀ G hn
    exact ⟨hiff1, fun _ ↦ hiff2, fun h ↦ False.elim (hmax h)⟩

/-- Combined minor-free spectral extremal characterization (direct implication form): for `1 ≤ t`
and `∀ i, 2 ≤ k i`, every sufficiently large `(intersectingEvenCycle k)`-minor-free spectral
extremal graph `G` is spectrally `(intersectingEvenCycle k)`-extremal and is isomorphic to
`fnkGraph |V| t` when `∀ i, k i = 2` and to `snkPlusGraph |V| (kappaVal k)` when
`∃ i₀, 3 ≤ k i₀`. -/
theorem theorem_minor_free {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      G.IsMinorSpexExtremal (intersectingEvenCycle k) →
      G.IsSpexExtremal (intersectingEvenCycle k) ∧
      ((∀ i, k i = 2) → Nonempty (G ≃g fnkGraph (Fintype.card V) t)) ∧
      ((∃ i₀, 3 ≤ k i₀) → Nonempty (G ≃g snkPlusGraph (Fintype.card V) (kappaVal k))) := by
  obtain ⟨N₀, hN₀⟩ := theorem_minor_free_iff ht hk
  refine ⟨N₀, fun {V} _ G _ hn hG ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN₀ G hn
  exact ⟨h1.mp hG, fun hall ↦ (h2 hall).mp hG, fun hmax ↦ (h3 hmax).mp hG⟩

end TheoremSixThree

/-! ### 4. Closing Clique-Join Minor Theorem (`main.tex:769–772`) -/

section ClosingCliqueJoinMinor

/-- Clique-join minor-extremality criterion: if `G₀ ≃g K_a ∨ (K_{b₁} ⊔ … ⊔ K_{bₛ})` and
`G₀.IsSpexExtremal H`, then `G₀` is `H`-minor-free, `G₀.IsMinorSpexExtremal H`, and every
`H`-minor-free spectral extremal graph `G` of the same order is also spectrally `H`-extremal
(`G.IsSpexExtremal H`). -/
theorem minorSpex_of_iso_join_disjointCliques_and_isSpexExtremal {V₀ W : Type*} [Fintype V₀]
    {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj] {H : SimpleGraph W}
    {a s : ℕ} {b : Fin s → ℕ}
    (hiso : Nonempty (G₀ ≃g (⊤ : SimpleGraph (Fin a)).join (disjointCliquesGraph b)))
    (hspex : G₀.IsSpexExtremal H) :
    ¬ H.IsMinor G₀ ∧ G₀.IsMinorSpexExtremal H ∧
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = Fintype.card V₀ → G.IsMinorSpexExtremal H → G.IsSpexExtremal H :=
  isMinorSpexExtremal_of_iso_join_disjointCliques hiso hspex

/-- Uniqueness-equivalence companion of `minorSpex_of_iso_join_disjointCliques_and_isSpexExtremal`:
when `G₀ ≃g K_a ∨ (K_{b₁} ⊔ … ⊔ K_{bₛ})` is the unique `H`-extremal graph of order `|V₀|`,
`G.IsMinorSpexExtremal H ↔ G.IsSpexExtremal H` and
`G.IsMinorSpexExtremal H ↔ Nonempty (G ≃g G₀)` for every graph `G` of order `|V₀|`. -/
theorem minorSpex_iff_of_iso_join_disjointCliques_and_unique_spex {V₀ W : Type*} [Fintype V₀]
    {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj] {H : SimpleGraph W}
    {a s : ℕ} {b : Fin s → ℕ}
    (hiso : Nonempty (G₀ ≃g (⊤ : SimpleGraph (Fin a)).join (disjointCliquesGraph b)))
    (hspex : G₀.IsSpexExtremal H)
    (huniq : ∀ (G' : SimpleGraph V₀) [DecidableRel G'.Adj],
      G'.IsSpexExtremal H → Nonempty (G' ≃g G₀)) :
    ¬ H.IsMinor G₀ ∧ G₀.IsMinorSpexExtremal H ∧
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = Fintype.card V₀ →
      (G.IsMinorSpexExtremal H ↔ G.IsSpexExtremal H) ∧
      (G.IsMinorSpexExtremal H ↔ Nonempty (G ≃g G₀)) :=
  isMinorSpexExtremal_iff_isSpexExtremal_of_iso_join_disjointCliques hiso hspex huniq

end ClosingCliqueJoinMinor

end Papers.arxiv_2303_15635
