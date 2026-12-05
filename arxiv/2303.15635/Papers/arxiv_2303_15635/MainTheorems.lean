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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2303_15635.Definitions

import Papers.arxiv_2303_15635.AlmostBipartiteAndMinors
import Papers.arxiv_2303_15635.ExceptionalSetEmpty
import Papers.arxiv_2303_15635.FourCycleSpex
import Papers.arxiv_2303_15635.LiteratureBounds
import Papers.arxiv_2303_15635.SmallSubgraphAndTuran
import Papers.arxiv_2303_15635.TemplatePathLemmas

/-!
# Main Spectral Turán Theorems for Intersecting Even Cycles (`arXiv:2303.15635`)

This module proves the main spectral extremal theorems, Turán corollary, cycle–path hybrid
corollaries, and small-subgraph theorem of Dheer Noal Desai, *Spectral Turán problems for
intersecting even cycles* (`main.tex`, `arXiv:2303.15635`),
under standard Lean axioms.

## Main declarations

- **Theorem 1.4**:
  `spex_intersectingEvenCycle_of_exists_three_le`,
  `isSpexExtremal_intersectingEvenCycle_iff_of_exists_three_le`.
- **Theorem 1.5**:
  `spex_intersectingEvenCycle_const_two`,
  `isSpexExtremal_intersectingEvenCycle_const_two_iff`.
- **Turán Corollary (`main.tex:141`)**:
  `eventually_extremalNumber_intersectingEvenCycle_le_sqrt`,
  `eventually_extremalNumber_intersectingEvenCycle_le`.
- **Theorem 1.6**:
  `spex_intersectingEvenCyclePath_of_exists_three_le`,
  `isSpexExtremal_intersectingEvenCyclePath_iff_of_exists_three_le`.
- **Repaired Theorem 1.7**:
  `spex_intersectingEvenCyclePath_const_two_repaired`,
  `isSpexExtremal_intersectingEvenCyclePath_const_two_iff_repaired`.
- **Theorem 1.8**:
  `isSpexExtremal_smallSubgraph_iff_repaired`,
  `isSpexExtremal_smallSubgraph_iff_of_exists_three_le`.

## Source correspondence

Corresponds to `main.tex`, Section 1 (`lines 127–184`) and
Section 5 (`lines 726–730`).

## Formalization Notes

Repairs for the omitted `1 ≤ t₁` and `p j = 2` hypotheses in Theorem 1.7 and the `H ⊑ S_{n₀, κ}^+`
condition in Theorem 1.8 (for `k_1 = … = k_t = 2`) are formalized here; counterexamples to the
literal unamended clauses appear in `Papers/arxiv_2303_15635/SourceErrata.lean` and are documented
in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2303_15635

open Finset SimpleGraph
open scoped Matrix

/-! ### 1. General Spectral-Extremal Packaging Helpers -/

section PackagingHelpers

private lemma intersectingEvenCycle_ne_bot {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) : intersectingEvenCycle k ≠ ⊥ := by
  intro hbot
  let i₀ : Fin t := ⟨0, by omega⟩
  let j₀ : Fin (2 * k i₀ - 1) := ⟨0, by have := hk i₀; omega⟩
  have hadj : (intersectingEvenCycle k).Adj none (some ⟨i₀, j₀⟩) :=
    intersectingEvenCycle_adj_none_some.mpr ⟨hk i₀, Or.inl rfl⟩
  rw [hbot] at hadj
  exact hadj

private lemma two_le_kappaVal_of_exists_three_le {t : ℕ} {k : Fin t → ℕ}
    (hmax : ∃ i₀, 3 ≤ k i₀) : 2 ≤ kappaVal k := by
  obtain ⟨i₀, hi₀⟩ := hmax
  rw [kappaVal_def]
  exact le_trans (by omega : 2 ≤ k i₀ - 1)
    (Finset.single_le_sum (f := fun i ↦ k i - 1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))

private lemma template_adjSpectralRadius_le_of_isSpexExtremal {V V_T W : Type*}
    [Fintype V] [Fintype V_T] {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : SimpleGraph V_T} [DecidableRel T.Adj] {H : SimpleGraph W}
    (hG : G.IsSpexExtremal H) (hfreeT : H.Free T) (hcard : Fintype.card V = Fintype.card V_T) :
    T.adjSpectralRadius ≤ G.adjSpectralRadius := by
  classical
  let e : V ≃ V_T := Fintype.equivOfCardEq hcard
  let T_V : SimpleGraph V := T.comap e.toEmbedding
  let isoTV : T_V ≃g T := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hfreeTV : H.Free T_V := (free_congr_right isoTV).mpr hfreeT
  exact isoTV.adjSpectralRadius_eq.symm.trans_le (hG.adjSpectralRadius_le hfreeTV)

private lemma spectral_characterization_of_isSpexExtremal_unique {V V_T W : Type*}
    [Fintype V] [Fintype V_T] {T : SimpleGraph V_T} [DecidableRel T.Adj]
    {H : SimpleGraph W} (hH : H ≠ ⊥)
    (huniq : ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsSpexExtremal H → Nonempty (G ≃g T)) :
    (∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      T.adjSpectralRadius ≤ G.adjSpectralRadius → H.Free G → Nonempty (G ≃g T)) ∧
    (∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsSpexExtremal H ↔ Nonempty (G ≃g T)) ∧
    spexRadius (Fintype.card V) H = T.adjSpectralRadius := by
  obtain ⟨G₀, _, hG₀⟩ := exists_isSpexExtremal (V := V) hH
  obtain ⟨e₀⟩ := huniq G₀ hG₀
  have hspex_eq : spexRadius (Fintype.card V) H = T.adjSpectralRadius := by
    have h1 := ((isSpexExtremal_iff_adjSpectralRadius_eq_spexRadius G₀ H).mp hG₀).2
    rw [← h1, e₀.adjSpectralRadius_eq]
  have hspec : ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      T.adjSpectralRadius ≤ G.adjSpectralRadius → H.Free G → Nonempty (G ≃g T) := by
    intro G _ hge hfree
    have hle : G.adjSpectralRadius ≤ spexRadius (Fintype.card V) H :=
      adjSpectralRadius_le_spexRadius hfree rfl
    have hG_spex : G.IsSpexExtremal H :=
      (isSpexExtremal_iff_adjSpectralRadius_eq_spexRadius G H).mpr
        ⟨hfree, le_antisymm hle (hspex_eq.symm ▸ hge)⟩
    exact huniq G hG_spex
  have hiff : ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsSpexExtremal H ↔ Nonempty (G ≃g T) := by
    intro G _
    refine ⟨huniq G, ?_⟩
    rintro ⟨e⟩
    exact (SimpleGraph.Iso.isSpexExtremal_iff (e.trans e₀.symm) H).mpr hG₀
  exact ⟨hspec, hiff, hspex_eq⟩

end PackagingHelpers

/-! ### 2. Theorem 1.4: Intersecting Even Cycles with $\max_i k_i \ge 3$ -/

section TheoremOneFour

private lemma iso_snkPlusGraph_of_isSpexExtremal_exists_three_le {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) (hmax : ∃ i₀, 3 ≤ k i₀) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → G.IsSpexExtremal (intersectingEvenCycle k) →
      Nonempty (G ≃g snkPlusGraph (Fintype.card V) (kappaVal k)) := by
  let κ := kappaVal k
  have hκ2 : 2 ≤ κ := two_le_kappaVal_of_exists_three_le hmax
  have hκ1 : 1 ≤ κ := le_trans (by decide) hκ2
  obtain ⟨η, ε, α, hbds⟩ := exists_sectionTwoBounds hκ1 ht
  obtain ⟨N₁, hN₁⟩ := exceptionalSet_eq_empty_of_isSpexExtremal ht hk hbds
  refine ⟨max N₁ (2 * κ + t + 1), fun {V} _ G _ hn hG ↦ ?_⟩
  classical
  let n := Fintype.card V
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn_big : 2 * κ + t + 1 ≤ n := le_trans (le_max_right _ _) hn
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x, hx_prop, hx_z, hx_eig⟩ := G.exists_maxUnit_nonneg_eigenvector_adjSpectralRadius
  obtain ⟨_, hL'_card, hdisj, hcov, hLR, _⟩ := hN₁ G hn1 hG hx_prop hx_z hx_eig
  have hR_ge : κ + t + 1 ≤ #(commonRSet G (veryLargeWeightSet x η)) := by
    have hu := Finset.card_union_of_disjoint hdisj
    rw [hcov, Finset.card_univ, hL'_card] at hu
    omega
  have hcard : Fintype.card V = Fintype.card (Fin κ ⊕ Fin (n - κ)) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hspec : (snkPlusGraph n κ).adjSpectralRadius ≤ G.adjSpectralRadius :=
    template_adjSpectralRadius_le_of_isSpexExtremal hG
      (free_intersectingEvenCycle_snkPlusGraph n ht hk) hcard
  exact iso_snkPlusGraph_of_free_iec hk hmax hG.free hdisj hcov hL'_card hR_ge hLR hspec

/-- Spectral extremal uniqueness for `intersectingEvenCycle k` when `∃ i₀, 3 ≤ k i₀` (spectral
inequality form): for `1 ≤ t`, `∀ i, 2 ≤ k i`, and `∃ i₀, 3 ≤ k i₀`, every sufficiently large
`(intersectingEvenCycle k)`-free graph `G` with
`(snkPlusGraph |V| (kappaVal k)).adjSpectralRadius ≤ G.adjSpectralRadius` is isomorphic to
`snkPlusGraph |V| (kappaVal k)`. -/
theorem spex_intersectingEvenCycle_of_exists_three_le {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) (hmax : ∃ i₀, 3 ≤ k i₀) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      (snkPlusGraph (Fintype.card V) (kappaVal k)).adjSpectralRadius ≤ G.adjSpectralRadius →
      (intersectingEvenCycle k).Free G →
      Nonempty (G ≃g snkPlusGraph (Fintype.card V) (kappaVal k)) := by
  obtain ⟨N₀, hN₀⟩ := iso_snkPlusGraph_of_isSpexExtremal_exists_three_le ht hk hmax
  refine ⟨N₀, fun {V} _ G _ hn hspec hfree ↦ ?_⟩
  exact (spectral_characterization_of_isSpexExtremal_unique
    (intersectingEvenCycle_ne_bot ht hk) (fun G' _ hG' ↦ hN₀ G' hn hG')).1 G hspec hfree

/-- Spectral extremal characterization for `intersectingEvenCycle k` when `∃ i₀, 3 ≤ k i₀`
(`IsSpexExtremal` equivalence form): for `1 ≤ t`, `∀ i, 2 ≤ k i`, and `∃ i₀, 3 ≤ k i₀`, a
sufficiently large graph `G` is spectrally `(intersectingEvenCycle k)`-extremal if and only if
`G ≃g snkPlusGraph |V| (kappaVal k)`. -/
theorem isSpexExtremal_intersectingEvenCycle_iff_of_exists_three_le {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) (hmax : ∃ i₀, 3 ≤ k i₀) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      (G.IsSpexExtremal (intersectingEvenCycle k) ↔
        Nonempty (G ≃g snkPlusGraph (Fintype.card V) (kappaVal k))) := by
  obtain ⟨N₀, hN₀⟩ := iso_snkPlusGraph_of_isSpexExtremal_exists_three_le ht hk hmax
  refine ⟨N₀, fun {V} _ G _ hn ↦ ?_⟩
  exact (spectral_characterization_of_isSpexExtremal_unique
    (intersectingEvenCycle_ne_bot ht hk) (fun G' _ hG' ↦ hN₀ G' hn hG')).2.1 G

end TheoremOneFour

/-! ### 3. Theorem 1.5: Intersecting 4-Cycles $C_{4,4,\dots,4}$ -/

section TheoremOneFive

private lemma iso_fnkGraph_of_isSpexExtremal_const_two {t : ℕ} (ht : 1 ≤ t) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      G.IsSpexExtremal (intersectingEvenCycle (fun _ : Fin t ↦ 2)) →
      Nonempty (G ≃g fnkGraph (Fintype.card V) t) := by
  by_cases ht2 : 2 ≤ t
  · have hk : ∀ _ : Fin t, 2 ≤ (2 : ℕ) := fun _ ↦ le_rfl
    have hκ_eq : kappaVal (fun _ : Fin t ↦ 2) = t := kappaVal_const_two t
    obtain ⟨η, ε, α, hbds⟩ := exists_sectionTwoBounds ht ht
    have hbds' : sectionTwoBounds (kappaVal (fun _ : Fin t ↦ 2)) t η ε α :=
      hκ_eq.symm ▸ hbds
    obtain ⟨N₁, hN₁⟩ := exceptionalSet_eq_empty_of_isSpexExtremal ht hk hbds'
    refine ⟨max N₁ (3 * t + 1), fun {V} _ G _ hn hG ↦ ?_⟩
    classical
    let n := Fintype.card V
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn_big : 3 * t + 1 ≤ n := le_trans (le_max_right _ _) hn
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x, hx_prop, hx_z, hx_eig⟩ := G.exists_maxUnit_nonneg_eigenvector_adjSpectralRadius
    obtain ⟨_, hL'_card, hdisj, hcov, hLR, _⟩ := hN₁ G hn1 hG hx_prop hx_z hx_eig
    rw [hκ_eq] at hL'_card
    have hR_ge : 2 * t + 1 ≤ #(commonRSet G (veryLargeWeightSet x η)) := by
      have hu := Finset.card_union_of_disjoint hdisj
      rw [hcov, Finset.card_univ, hL'_card] at hu
      omega
    have hcard : Fintype.card V = Fintype.card (Fin t ⊕ Fin (n - t)) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    have hspec : (fnkGraph n t).adjSpectralRadius ≤ G.adjSpectralRadius :=
      template_adjSpectralRadius_le_of_isSpexExtremal hG
        (free_intersectingEvenCycle_fnkGraph_const_two n ht) hcard
    exact iso_fnkGraph_of_free_const_two ht hG.free hdisj hcov hL'_card hR_ge hLR hspec
  · have ht1 : t = 1 := by omega
    subst ht1
    refine ⟨10000, fun {V} _ G _ hn hG ↦ ?_⟩
    let n := Fintype.card V
    have hcard : Fintype.card V = Fintype.card (Fin 1 ⊕ Fin (n - 1)) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    have hspec : (fnkGraph n 1).adjSpectralRadius ≤ G.adjSpectralRadius :=
      template_adjSpectralRadius_le_of_isSpexExtremal hG
        (free_intersectingEvenCycle_fnkGraph_const_two n le_rfl) hcard
    have hsub_c4 : intersectingEvenCycle (fun _ : Fin 1 ↦ 2) ⊑ cycleGraph 4 :=
      ⟨intersectingEvenCycle_const_two_one_iso_cycleGraph_four.toHom,
        intersectingEvenCycle_const_two_one_iso_cycleGraph_four.injective⟩
    have hfree_c4 : (cycleGraph 4).Free G := fun hcont ↦
      hG.free (hsub_c4.trans hcont)
    exact nonempty_iso_fnkGraph_one_of_free_cycleGraph_four hn hfree_c4 hspec

/-- Spectral extremal uniqueness for intersecting `4`-cycles (spectral inequality form): for
`1 ≤ t`, every sufficiently large `(intersectingEvenCycle (fun _ : Fin t ↦ 2))`-free graph `G`
with `(fnkGraph |V| t).adjSpectralRadius ≤ G.adjSpectralRadius` is isomorphic to
`fnkGraph |V| t`. -/
theorem spex_intersectingEvenCycle_const_two {t : ℕ} (ht : 1 ≤ t) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      (fnkGraph (Fintype.card V) t).adjSpectralRadius ≤ G.adjSpectralRadius →
      (intersectingEvenCycle (fun _ : Fin t ↦ 2)).Free G →
      Nonempty (G ≃g fnkGraph (Fintype.card V) t) := by
  obtain ⟨N₀, hN₀⟩ := iso_fnkGraph_of_isSpexExtremal_const_two ht
  refine ⟨N₀, fun {V} _ G _ hn hspec hfree ↦ ?_⟩
  exact (spectral_characterization_of_isSpexExtremal_unique
    (intersectingEvenCycle_ne_bot ht (fun _ ↦ le_rfl))
    (fun G' _ hG' ↦ hN₀ G' hn hG')).1 G hspec hfree

/-- Spectral extremal characterization for intersecting `4`-cycles (`IsSpexExtremal` equivalence
form): for `1 ≤ t`, a sufficiently large graph `G` is spectrally
`(intersectingEvenCycle (fun _ : Fin t ↦ 2))`-extremal if and only if `G ≃g fnkGraph |V| t`. -/
theorem isSpexExtremal_intersectingEvenCycle_const_two_iff {t : ℕ} (ht : 1 ≤ t) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      (G.IsSpexExtremal (intersectingEvenCycle (fun _ : Fin t ↦ 2)) ↔
        Nonempty (G ≃g fnkGraph (Fintype.card V) t)) := by
  obtain ⟨N₀, hN₀⟩ := iso_fnkGraph_of_isSpexExtremal_const_two ht
  refine ⟨N₀, fun {V} _ G _ hn ↦ ?_⟩
  exact (spectral_characterization_of_isSpexExtremal_unique
    (intersectingEvenCycle_ne_bot ht (fun _ ↦ le_rfl))
    (fun G' _ hG' ↦ hN₀ G' hn hG')).2.1 G

end TheoremOneFive

/-! ### 4. Turán Corollary (`main.tex:141`) -/

section TuranCorollary

private lemma eventually_extremalNumber_intersectingEvenCycle_both {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (extremalNumber n (intersectingEvenCycle k) : ℝ) ≤
        (1 / 2) * (Real.sqrt (kappaVal k : ℝ) + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) ∧
      (extremalNumber n (intersectingEvenCycle k) : ℝ) ≤
        (1 / 2) * ((kappaVal k : ℝ) + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have hκ1 : 1 ≤ kappaVal k := le_trans ht (le_kappaVal_of_two_le hk)
  by_cases hmax : ∃ i₀, 3 ≤ k i₀
  · obtain ⟨N₀, hN₀⟩ := isSpexExtremal_intersectingEvenCycle_iff_of_exists_three_le ht hk hmax
    have hspex : ∃ N₁ : ℕ, ∀ n ≥ N₁,
        spexRadius n (intersectingEvenCycle k) ≤
          (snkPlusGraph n (kappaVal k)).adjSpectralRadius := by
      refine ⟨N₀, fun n hn ↦ ?_⟩
      obtain ⟨G₀, _, hG₀⟩ := exists_isSpexExtremal (V := Fin n) (intersectingEvenCycle_ne_bot ht hk)
      have hiff := hN₀ G₀ (by rw [Fintype.card_fin]; exact hn)
      rw [Fintype.card_fin] at hiff
      obtain ⟨e₀⟩ := hiff.mp hG₀
      have h1 := ((isSpexExtremal_iff_adjSpectralRadius_eq_spexRadius G₀
        (intersectingEvenCycle k)).mp hG₀).2
      rw [Fintype.card_fin, e₀.adjSpectralRadius_eq] at h1
      exact h1.symm.le
    exact eventually_extremalNumber_le_of_spexRadius_le_snkPlusGraph hκ1 hspex hε
  · have hk2 : k = fun _ : Fin t ↦ 2 := by
      funext i
      have h1 := hk i
      have h2 : ¬ 3 ≤ k i := fun h ↦ hmax ⟨i, h⟩
      omega
    subst hk2
    rw [kappaVal_const_two]
    obtain ⟨N₀, hN₀⟩ := isSpexExtremal_intersectingEvenCycle_const_two_iff ht
    have hspex : ∃ N₁ : ℕ, ∀ n ≥ N₁,
        spexRadius n (intersectingEvenCycle (fun _ : Fin t ↦ 2)) ≤
          (fnkGraph n t).adjSpectralRadius := by
      refine ⟨N₀, fun n hn ↦ ?_⟩
      obtain ⟨G₀, _, hG₀⟩ := exists_isSpexExtremal (V := Fin n)
        (intersectingEvenCycle_ne_bot ht (fun _ ↦ le_rfl))
      have hiff := hN₀ G₀ (by rw [Fintype.card_fin]; exact hn)
      rw [Fintype.card_fin] at hiff
      obtain ⟨e₀⟩ := hiff.mp hG₀
      have h1 := ((isSpexExtremal_iff_adjSpectralRadius_eq_spexRadius G₀
        (intersectingEvenCycle (fun _ : Fin t ↦ 2))).mp hG₀).2
      rw [Fintype.card_fin, e₀.adjSpectralRadius_eq] at h1
      exact h1.symm.le
    exact eventually_extremalNumber_le_of_spexRadius_le_fnkGraph ht hspex hε

/-- Sharp asymptotic Turán upper bound for `intersectingEvenCycle k`: for `1 ≤ t`,
`∀ i, 2 ≤ k i`, and any `0 < ε`, eventually
`ex(n, C_{2k_1, …, 2k_t}) ≤ (1 / 2) * (√κ + ε) * n ^ (3 / 2)`. -/
theorem eventually_extremalNumber_intersectingEvenCycle_le_sqrt {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (extremalNumber n (intersectingEvenCycle k) : ℝ) ≤
        (1 / 2) * (Real.sqrt (kappaVal k : ℝ) + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (eventually_extremalNumber_intersectingEvenCycle_both ht hk hε)
  exact ⟨N₀, fun n hn ↦ (hN₀ n hn).1⟩

/-- Asymptotic Turán upper bound for `intersectingEvenCycle k`: for `1 ≤ t`, `∀ i, 2 ≤ k i`, and
any `0 < ε`, eventually `ex(n, C_{2k_1, …, 2k_t}) ≤ (1 / 2) * (κ + ε) * n ^ (3 / 2)`. -/
theorem eventually_extremalNumber_intersectingEvenCycle_le {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (extremalNumber n (intersectingEvenCycle k) : ℝ) ≤
        (1 / 2) * ((kappaVal k : ℝ) + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (eventually_extremalNumber_intersectingEvenCycle_both ht hk hε)
  exact ⟨N₀, fun n hn ↦ (hN₀ n hn).2⟩

end TuranCorollary

/-! ### 5. Theorem 1.6: Intersecting Even Cycles and Even Paths ($\max \ge 3$) -/

section TheoremOneSix

private lemma sum_sub_one_eq_sum_sub_card {m : ℕ} {f : Fin m → ℕ} (hf : ∀ i, 1 ≤ f i) :
    (∑ i : Fin m, (f i - 1)) = (∑ i : Fin m, f i) - m := by
  have hle : ∑ _i : Fin m, 1 ≤ ∑ i : Fin m, f i :=
    Finset.sum_le_sum fun i _ ↦ hf i
  have hadd : (∑ i : Fin m, (f i - 1)) + ∑ _i : Fin m, 1 = ∑ i : Fin m, f i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := hf i; omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle hadd
  omega

private lemma kappaVal_sumElim_eq_sub_add {t₁ t₂ : ℕ} {k : Fin t₁ → ℕ} {p : Fin t₂ → ℕ}
    (hk : ∀ i, 2 ≤ k i) (hp : ∀ j, 2 ≤ p j) :
    kappaVal (Sum.elim k p ∘ finSumFinEquiv.symm) =
      (∑ i, k i) + (∑ j, p j) - (t₁ + t₂) := by
  rw [kappaVal_sumElim_comp_finSumFinEquiv_symm]
  have h1 := sum_sub_one_eq_sum_sub_card (fun i ↦ le_trans (by decide) (hk i))
  have h2 := sum_sub_one_eq_sum_sub_card (fun j ↦ le_trans (by decide) (hp j))
  have hle1 : t₁ ≤ ∑ i, k i := by
    calc t₁ = ∑ _i : Fin t₁, 1 := by simp
      _ ≤ ∑ i, k i := Finset.sum_le_sum fun i _ ↦ le_trans (by decide) (hk i)
  have hle2 : t₂ ≤ ∑ j, p j := by
    calc t₂ = ∑ _j : Fin t₂, 1 := by simp
      _ ≤ ∑ j, p j := Finset.sum_le_sum fun j _ ↦ le_trans (by decide) (hp j)
  omega

/-- Spectral extremal characterization (`IsSpexExtremal` equivalence form) for intersecting even
cycles and paths with maximum parameter at least `3`: for `∀ i, 2 ≤ k i`, `∀ j, 2 ≤ p j`,
`(∃ i, 3 ≤ k i) ∨ (∃ j, 3 ≤ p j)`, and `1 ≤ t₁ ∨ 2 ≤ t₂`, a sufficiently large graph `G` is
spectrally `(intersectingEvenCyclePath k p)`-extremal if and only if
`G ≃g snkPlusGraph |V| ((∑ i, k i) + (∑ j, p j) - (t₁ + t₂))`. -/
theorem isSpexExtremal_intersectingEvenCyclePath_iff_of_exists_three_le {t₁ t₂ : ℕ}
    {k : Fin t₁ → ℕ} {p : Fin t₂ → ℕ} (hk : ∀ i, 2 ≤ k i) (hp : ∀ j, 2 ≤ p j)
    (hmax : (∃ i, 3 ≤ k i) ∨ (∃ j, 3 ≤ p j)) (ht : 1 ≤ t₁ ∨ 2 ≤ t₂) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      (G.IsSpexExtremal (intersectingEvenCyclePath k p) ↔
        Nonempty (G ≃g snkPlusGraph (Fintype.card V)
          ((∑ i, k i) + (∑ j, p j) - (t₁ + t₂)))) := by
  let k' : Fin (t₁ + t₂) → ℕ := Sum.elim k p ∘ finSumFinEquiv.symm
  have ht' : 1 ≤ t₁ + t₂ := by rcases ht with h | h <;> omega
  have hk' : ∀ m, 2 ≤ k' m := fun m ↦ by
    dsimp only [k', Function.comp_apply]
    rcases finSumFinEquiv.symm m with i | j
    · exact hk i
    · exact hp j
  have hmax' : ∃ m₀, 3 ≤ k' m₀ := by
    rcases hmax with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact ⟨finSumFinEquiv (.inl i), by simpa [k'] using hi⟩
    · exact ⟨finSumFinEquiv (.inr j), by simpa [k'] using hj⟩
  have hκ_eq : kappaVal k' = (∑ i, k i) + (∑ j, p j) - (t₁ + t₂) :=
    kappaVal_sumElim_eq_sub_add hk hp
  have hκ_sum : (∑ i, (k i - 1)) + (∑ j, (p j - 1)) = (∑ i, k i) + (∑ j, p j) - (t₁ + t₂) := by
    rw [← kappaVal_sumElim_comp_finSumFinEquiv_symm k p]
    exact hκ_eq
  obtain ⟨N₁, hN₁⟩ := spex_intersectingEvenCycle_of_exists_three_le ht' hk' hmax'
  rw [hκ_eq] at hN₁
  refine ⟨max N₁ ((∑ i, k i) + (∑ j, p j) - (t₁ + t₂)), fun {V} _ G _ hn ↦ ?_⟩
  let κ := (∑ i, k i) + (∑ j, p j) - (t₁ + t₂)
  have hn1 : N₁ ≤ Fintype.card V := le_trans (le_max_left _ _) hn
  have hκ_le : κ ≤ Fintype.card V := le_trans (le_max_right _ _) hn
  have hcard : Fintype.card V = Fintype.card (Fin κ ⊕ Fin (Fintype.card V - κ)) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hfreeT : (intersectingEvenCyclePath k p).Free (snkPlusGraph (Fintype.card V) κ) := by
    have hfree0 := free_intersectingEvenCyclePath_snkPlusGraph hk hp ht (Fintype.card V)
    rwa [hκ_sum] at hfree0
  exact (isSpexExtremal_iff_iso_of_isContained_of_spectral_unique
    (intersectingEvenCyclePath_isContained_intersectingEvenCycle k p)
    hfreeT hcard (fun G' _ hfree' hspec' ↦ hN₁ G' hn1 hspec' hfree') G).1

/-- Spectral extremal uniqueness (spectral inequality form) for intersecting even cycles and paths
with maximum parameter at least `3`: for `∀ i, 2 ≤ k i`, `∀ j, 2 ≤ p j`,
`(∃ i, 3 ≤ k i) ∨ (∃ j, 3 ≤ p j)`, and `1 ≤ t₁ ∨ 2 ≤ t₂`, every sufficiently large
`(intersectingEvenCyclePath k p)`-free graph `G` with
`(snkPlusGraph |V| κ).adjSpectralRadius ≤ G.adjSpectralRadius` is isomorphic to
`snkPlusGraph |V| κ`, where `κ = (∑ i, k i) + (∑ j, p j) - (t₁ + t₂)`. -/
theorem spex_intersectingEvenCyclePath_of_exists_three_le {t₁ t₂ : ℕ}
    {k : Fin t₁ → ℕ} {p : Fin t₂ → ℕ} (hk : ∀ i, 2 ≤ k i) (hp : ∀ j, 2 ≤ p j)
    (hmax : (∃ i, 3 ≤ k i) ∨ (∃ j, 3 ≤ p j)) (ht : 1 ≤ t₁ ∨ 2 ≤ t₂) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      (snkPlusGraph (Fintype.card V) ((∑ i, k i) + (∑ j, p j) - (t₁ + t₂))).adjSpectralRadius ≤
        G.adjSpectralRadius →
      (intersectingEvenCyclePath k p).Free G →
      Nonempty (G ≃g snkPlusGraph (Fintype.card V)
        ((∑ i, k i) + (∑ j, p j) - (t₁ + t₂))) := by
  let k' : Fin (t₁ + t₂) → ℕ := Sum.elim k p ∘ finSumFinEquiv.symm
  have ht' : 1 ≤ t₁ + t₂ := by rcases ht with h | h <;> omega
  have hk' : ∀ m, 2 ≤ k' m := fun m ↦ by
    dsimp only [k', Function.comp_apply]
    rcases finSumFinEquiv.symm m with i | j
    · exact hk i
    · exact hp j
  have hmax' : ∃ m₀, 3 ≤ k' m₀ := by
    rcases hmax with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact ⟨finSumFinEquiv (.inl i), by simpa [k'] using hi⟩
    · exact ⟨finSumFinEquiv (.inr j), by simpa [k'] using hj⟩
  have hκ_eq : kappaVal k' = (∑ i, k i) + (∑ j, p j) - (t₁ + t₂) :=
    kappaVal_sumElim_eq_sub_add hk hp
  obtain ⟨N₀, hN₀⟩ := spex_intersectingEvenCycle_of_exists_three_le ht' hk' hmax'
  rw [hκ_eq] at hN₀
  refine ⟨N₀, fun {V} _ G _ hn hspec hfree ↦ ?_⟩
  have hfree' : (intersectingEvenCycle k').Free G := fun hcont ↦
    hfree ((intersectingEvenCyclePath_isContained_intersectingEvenCycle k p).trans hcont)
  exact hN₀ G hn hspec hfree'

end TheoremOneSix

/-! ### 6. Repaired Theorem 1.7: Intersecting 4-Cycles and 4-Vertex Paths -/

section TheoremOneSeven

private lemma intersectingEvenCyclePath_const_two_isContained {t₁ t₂ : ℕ}
    {k : Fin t₁ → ℕ} {p : Fin t₂ → ℕ} (hk : ∀ i, k i = 2) (hp : ∀ j, p j = 2) :
    intersectingEvenCyclePath k p ⊑
      intersectingEvenCycle (fun _ : Fin (t₁ + t₂) ↦ 2) := by
  have hfun : (Sum.elim k p ∘ finSumFinEquiv.symm : Fin (t₁ + t₂) → ℕ) = fun _ ↦ 2 := by
    funext m
    simp only [Function.comp_apply]
    rcases finSumFinEquiv.symm m with i | j
    · exact hk i
    · exact hp j
  have hsub := intersectingEvenCyclePath_isContained_intersectingEvenCycle k p
  generalize hdef : (Sum.elim k p ∘ finSumFinEquiv.symm : Fin (t₁ + t₂) → ℕ) = f at hsub
  have hf : f = fun _ ↦ 2 := hdef.symm.trans hfun
  subst hf
  exact hsub

/-- Repaired spectral extremal uniqueness (spectral inequality form) for intersecting `4`-cycles
and `4`-vertex paths: under the repaired hypotheses `1 ≤ t₁`, `∀ i, k i = 2`, and `∀ j, p j = 2`,
every sufficiently large `(intersectingEvenCyclePath k p)`-free graph `G` with
`(fnkGraph |V| (t₁ + t₂)).adjSpectralRadius ≤ G.adjSpectralRadius` is isomorphic to
`fnkGraph |V| (t₁ + t₂)`. -/
theorem spex_intersectingEvenCyclePath_const_two_repaired {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁)
    {k : Fin t₁ → ℕ} {p : Fin t₂ → ℕ} (hk : ∀ i, k i = 2) (hp : ∀ j, p j = 2) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      (fnkGraph (Fintype.card V) (t₁ + t₂)).adjSpectralRadius ≤ G.adjSpectralRadius →
      (intersectingEvenCyclePath k p).Free G →
      Nonempty (G ≃g fnkGraph (Fintype.card V) (t₁ + t₂)) := by
  have ht : 1 ≤ t₁ + t₂ := by omega
  have hsub := intersectingEvenCyclePath_const_two_isContained hk hp
  obtain ⟨N₀, hN₀⟩ := spex_intersectingEvenCycle_const_two ht
  refine ⟨N₀, fun {V} _ G _ hn hspec hfree ↦ ?_⟩
  exact hN₀ G hn hspec fun hcont ↦ hfree (hsub.trans hcont)

/-- Repaired spectral extremal characterization (`IsSpexExtremal` equivalence form) for
intersecting `4`-cycles and `4`-vertex paths: under the repaired hypotheses `1 ≤ t₁`,
`∀ i, k i = 2`, and `∀ j, p j = 2`, a sufficiently large graph `G` is spectrally
`(intersectingEvenCyclePath k p)`-extremal if and only if `G ≃g fnkGraph |V| (t₁ + t₂)`. -/
theorem isSpexExtremal_intersectingEvenCyclePath_const_two_iff_repaired {t₁ t₂ : ℕ}
    (ht₁ : 1 ≤ t₁) {k : Fin t₁ → ℕ} {p : Fin t₂ → ℕ}
    (hk : ∀ i, k i = 2) (hp : ∀ j, p j = 2) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      (G.IsSpexExtremal (intersectingEvenCyclePath k p) ↔
        Nonempty (G ≃g fnkGraph (Fintype.card V) (t₁ + t₂))) := by
  have ht : 1 ≤ t₁ + t₂ := by omega
  have hsub := intersectingEvenCyclePath_const_two_isContained hk hp
  obtain ⟨N₁, hN₁⟩ := spex_intersectingEvenCycle_const_two ht
  refine ⟨max N₁ (t₁ + t₂), fun {V} _ G _ hn ↦ ?_⟩
  have hn1 : N₁ ≤ Fintype.card V := le_trans (le_max_left _ _) hn
  have ht_le : t₁ + t₂ ≤ Fintype.card V := le_trans (le_max_right _ _) hn
  have hcard : Fintype.card V =
      Fintype.card (Fin (t₁ + t₂) ⊕ Fin (Fintype.card V - (t₁ + t₂))) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  exact (isSpexExtremal_iff_iso_of_isContained_of_spectral_unique hsub
    (free_intersectingEvenCyclePath_const_two_fnkGraph ht₁ hk hp (Fintype.card V))
    hcard (fun G' _ hfree' hspec' ↦ hN₁ G' hn1 hspec' hfree') G).1

end TheoremOneSeven

/-! ### 7. Theorem 1.8: Small Subgraphs of Intersecting Even Cycles -/

section TheoremOneEight

private lemma ne_bot_of_connected_bipartite_min_pos {W : Type*} {H : SimpleGraph W}
    (hconn : H.Connected)
    (hbip : ∃ X Y : Finset W, H.IsBipartiteWith (X : Set W) (Y : Set W) ∧
      (X : Set W) ∪ (Y : Set W) = Set.univ ∧ 1 ≤ min #X #Y) :
    H ≠ ⊥ := by
  intro hbot
  obtain ⟨X, Y, hXY_bip, _, hmin⟩ := hbip
  have hX_ne : X.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one
    (le_trans hmin (min_le_left _ _)))
  have hY_ne : Y.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one
    (le_trans hmin (min_le_right _ _)))
  obtain ⟨x, hx⟩ := hX_ne
  obtain ⟨y, hy⟩ := hY_ne
  have hxy : x ≠ y := fun heq ↦
    Set.disjoint_left.mp hXY_bip.disjoint (Finset.mem_coe.mpr hx) (heq ▸ Finset.mem_coe.mpr hy)
  obtain ⟨p⟩ := hconn x y
  cases p with
  | nil => exact hxy rfl
  | cons hadj _ => rw [hbot] at hadj; exact hadj

private lemma isSpexExtremal_smallSubgraph_iff_of_two_le_kappaVal {t n₀ : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) (hκ2 : 2 ≤ kappaVal k)
    {W : Type*} {H : SimpleGraph W} (hconn : H.Connected)
    (hsub : H ⊑ intersectingEvenCycle k)
    (hbip : ∃ X Y : Finset W, H.IsBipartiteWith (X : Set W) (Y : Set W) ∧
      (X : Set W) ∪ (Y : Set W) = Set.univ ∧ min #X #Y = kappaVal k + 1)
    (hplus : H ⊑ snkPlusGraph n₀ (kappaVal k)) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      (G.IsSpexExtremal H ↔ Nonempty (G ≃g snkGraph (Fintype.card V) (kappaVal k))) := by
  let κ := kappaVal k
  have hκ1 : 1 ≤ κ := le_trans (by decide) hκ2
  have hH_ne_bot : H ≠ ⊥ := by
    refine ne_bot_of_connected_bipartite_min_pos hconn ?_
    obtain ⟨X, Y, h1, h2, h3⟩ := hbip
    exact ⟨X, Y, h1, h2, by omega⟩
  obtain ⟨η, ε, α, hbds⟩ := exists_sectionTwoBounds hκ1 ht
  have hfree_snk : ∀ n : ℕ, 4 * κ ≤ n → H.Free (snkGraph n κ) :=
    fun n _ ↦ free_snkGraph_of_connected_isContained_iec_min_part ht hk hconn hsub hbip n
  obtain ⟨N₁, hN₁⟩ := exceptionalSet_eq_empty_of_isContained_iec ht hk hκ2 hsub hfree_snk hbds
  refine ⟨max N₁ (3 * κ + t + 1), fun {V} _ G _ hn ↦ ?_⟩
  have huniq : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      G'.IsSpexExtremal H → Nonempty (G' ≃g snkGraph (Fintype.card V) κ) := by
    intro G' _ hG'
    classical
    let n := Fintype.card V
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn_big : 3 * κ + t + 1 ≤ n := le_trans (le_max_right _ _) hn
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x, hx_prop, hx_z, hx_eig⟩ := G'.exists_maxUnit_nonneg_eigenvector_adjSpectralRadius
    obtain ⟨_, hL'_card, hdisj, hcov, hLR, _⟩ := hN₁ G' hn1 hG' hx_prop hx_z hx_eig
    have hR_ge : 2 * κ + t + 1 ≤ #(commonRSet G' (veryLargeWeightSet x η)) := by
      have hu := Finset.card_union_of_disjoint hdisj
      rw [hcov, Finset.card_univ, hL'_card] at hu
      omega
    have hR0 : (G'.induce (commonRSet G' (veryLargeWeightSet x η) : Set V)).edgeFinset.card = 0 :=
      card_edgeFinset_induce_eq_zero_of_free_of_isContained_snkPlusGraph hk hsub hplus hG'.free
        hdisj hL'_card hR_ge hLR
    have hcard : Fintype.card V = Fintype.card (Fin κ ⊕ Fin (n - κ)) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    have hspec : (snkGraph n κ).adjSpectralRadius ≤ G'.adjSpectralRadius :=
      template_adjSpectralRadius_le_of_isSpexExtremal hG'
        (free_snkGraph_of_connected_isContained_iec_min_part ht hk hconn hsub hbip n) hcard
    exact iso_snkGraph_of_card_edgeFinset_induce_eq_zero hκ1 hL'_card hdisj hcov hR0 hspec
  exact (spectral_characterization_of_isSpexExtremal_unique hH_ne_bot huniq).2.1 G

/-- Repaired small-subgraph spectral extremal characterization: for `1 ≤ t`, `∀ i, 2 ≤ k i`, and
any connected subgraph `H ⊑ intersectingEvenCycle k` with a covering bipartition whose smaller
color class has size `kappaVal k + 1` and which embeds into `snkPlusGraph n₀ (kappaVal k)`, a
sufficiently large graph `G` is spectrally `H`-extremal if and only if
`G ≃g snkGraph |V| (kappaVal k)`. -/
theorem isSpexExtremal_smallSubgraph_iff_repaired {t n₀ : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i)
    {W : Type*} {H : SimpleGraph W} (hconn : H.Connected)
    (hsub : H ⊑ intersectingEvenCycle k)
    (hbip : ∃ X Y : Finset W, H.IsBipartiteWith (X : Set W) (Y : Set W) ∧
      (X : Set W) ∪ (Y : Set W) = Set.univ ∧ min #X #Y = kappaVal k + 1)
    (hplus : H ⊑ snkPlusGraph n₀ (kappaVal k)) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      (G.IsSpexExtremal H ↔ Nonempty (G ≃g snkGraph (Fintype.card V) (kappaVal k))) := by
  by_cases hκ2 : 2 ≤ kappaVal k
  · exact isSpexExtremal_smallSubgraph_iff_of_two_le_kappaVal ht hk hκ2 hconn hsub hbip hplus
  · have hκ1 : 1 ≤ kappaVal k := le_trans ht (le_kappaVal_of_two_le hk)
    have hκ_eq1 : kappaVal k = 1 := by omega
    have ht1 : t = 1 := by
      have := le_kappaVal_of_two_le hk
      omega
    subst ht1
    have hk_eq : k = fun _ : Fin 1 ↦ 2 := by
      funext i
      rw [Subsingleton.elim i 0]
      have hsum : kappaVal k = k 0 - 1 := by
        rw [kappaVal_def, Fin.sum_univ_one]
      have h2 := hk 0
      omega
    subst hk_eq
    rw [kappaVal_const_two] at hbip hplus ⊢
    exact ⟨6, fun {V} _ G _ hn ↦
      isSpexExtremal_iff_of_connected_isContained_iec_one hn hconn hsub hbip hplus⟩

/-- Small-subgraph spectral extremal characterization for the `∃ i₀, 3 ≤ k i₀` branch: for
`1 ≤ t`, `∀ i, 2 ≤ k i`, `∃ i₀, 3 ≤ k i₀`, and any connected subgraph `H ⊑ intersectingEvenCycle k`
with covering bipartition having smaller color class of size `kappaVal k + 1` and
`H ⊑ snkPlusGraph n₀ (kappaVal k)`, a sufficiently large graph `G` is spectrally `H`-extremal if
and only if `G ≃g snkGraph |V| (kappaVal k)`. -/
theorem isSpexExtremal_smallSubgraph_iff_of_exists_three_le {t n₀ : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) (hmax : ∃ i₀, 3 ≤ k i₀)
    {W : Type*} {H : SimpleGraph W} (hconn : H.Connected)
    (hsub : H ⊑ intersectingEvenCycle k)
    (hbip : ∃ X Y : Finset W, H.IsBipartiteWith (X : Set W) (Y : Set W) ∧
      (X : Set W) ∪ (Y : Set W) = Set.univ ∧ min #X #Y = kappaVal k + 1)
    (hplus : H ⊑ snkPlusGraph n₀ (kappaVal k)) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      (G.IsSpexExtremal H ↔ Nonempty (G ≃g snkGraph (Fintype.card V) (kappaVal k))) :=
  isSpexExtremal_smallSubgraph_iff_of_two_le_kappaVal ht hk
    (two_le_kappaVal_of_exists_three_le hmax) hconn hsub hbip hplus

end TheoremOneEight

end Papers.arxiv_2303_15635
