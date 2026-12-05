module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Henning, Christof Külske, Niklas
   Schubert, "Gibbs Properties of the Bernoulli field on inhomogeneous trees under the removal
   of isolated sites", arXiv:2304.03102, https://arxiv.org/abs/2304.03102, DOI:
   https://doi.org/10.61102/1024-2953-mprf.2023.29.5.002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03102.SmallPLimit
public import Papers.arxiv_2304_03102.NonGibbsCriteria
public import Papers.arxiv_2304_03102.Peierls
public import PaperLib.Probability.RandomWalk.TreeRegeneration.RegularTree

/-!
# Main Theorem: Gibbs–Non-Gibbs Transition on Inhomogeneous Bounded Trees

Assembles the small-parameter quasilocal Gibbs theorem (`SmallPLimit.smallP_quasilocallyGibbs`),
the two-layer non-Gibbs criterion
(`NonGibbsCriteria.not_isQuasilocallyGibbsOn_of_firstLayer_bound`), and the Peierls
wrong-occupied-site estimate (`Peierls.prop_wrong_occupied_site`) into the main dichotomy
`thm_nonGibbsGeneral`, along with explicit-threshold and uniform-in-tree variants and a concrete
non-vacuity witness on the `3`-regular Cayley tree `SimpleGraph.regularTree 3` under standard
Lean axioms.

## Main declarations

- `p1Threshold_lt_p2Threshold`: strict separation $p_1(d_{\max}) < p_2(d_{\max})$.
- `countable_and_infinite_of_tree_degree_ge_three`: automatic countability and infiniteness of any
  locally finite tree with minimum degree at least `3`.
- `largeP_not_quasilocallyGibbs`: non-Gibbsianness of `secondLayerMeasure G p` for
  $p \in (p_2(d_{\max}), 1)$.
- `thm_nonGibbsGeneral_explicit`, `thm_nonGibbsGeneral`, `thm_nonGibbsGeneral_uniform`: main
  theorem in explicit-threshold, existential, and uniform-in-tree quantifier forms.
- `regularTree_three_tree_hypotheses`, `regularTree_three_nonGibbs_witness`: concrete non-vacuity
  witness on `SimpleGraph.regularTree 3` (`dMax = 2`, degree `= 3`) at $p = 1 / 12$ and
  $p = 2999 / 3000$.

## Source correspondence

Formalizes Theorem 1 (`thm: NonGibbsGeneral`) in Section 2 (`sec: Definitions`) of
`main.tex` (`arXiv:2304.03102`).

## Formalization Notes

See `CutsetDefs.lean` and `PushoutBounds.lean` (and `README.md#formalization-notes`) for the two
Section 4 statement
discrepancies (`def: Cutsets` part (b) and `def: Pushout method`), both counterexampled and repaired
upstream of `Peierls.lean`.
-/

public section

namespace Papers.arxiv_2304_03102

open MeasureTheory Set Filter ProbabilityTheory

universe u

section MainTheorem

/-- The small-parameter threshold `p1Threshold dMax` is strictly smaller than the large-parameter
Peierls threshold `p2Threshold dMax` for every `dMax : ℕ`. -/
theorem p1Threshold_lt_p2Threshold (dMax : ℕ) : p1Threshold dMax < p2Threshold dMax :=
  lt_of_le_of_lt (p1Threshold_le_half dMax) (one_half_lt_p2Threshold dMax)

/-- Every locally finite tree with minimum degree at least `3` has a countably infinite vertex
set. -/
theorem countable_and_infinite_of_tree_degree_ge_three {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] (hdeg_lo : ∀ x, 3 ≤ G.degree x) :
    Countable V ∧ Infinite V := by
  obtain ⟨ρ⟩ := hG.connected.nonempty
  exact ⟨countable_of_boundedTree hG, infinite_of_degree_ge_three hG ρ hdeg_lo⟩

/-- On any locally finite tree `(G, ρ)` with vertex degrees in `[3, dMax + 1]` (`2 ≤ dMax`), for
every `p ∈ (p2Threshold dMax, 1)`, the second-layer measure `secondLayerMeasure G p` is not
quasilocally Gibbs. -/
theorem largeP_not_quasilocallyGibbs {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] (ρ : V) {dMax : ℕ} (hdMax : 2 ≤ dMax)
    (hdeg_lo : ∀ x, 3 ≤ G.degree x) (hdeg_hi : ∀ x, G.degree x ≤ dMax + 1)
    {p : ℝ} (hp : p ∈ Set.Ioo (p2Threshold dMax) 1) :
    ¬ ProbabilityTheory.IsQuasilocallyGibbsOn (secondLayerSpace G) (secondLayerMeasure G p) := by
  have hdeg2 : ∀ x, 2 ≤ G.degree x := fun x ↦ le_trans (by decide) (hdeg_lo x)
  have hp01 : p ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_trans (by linarith [one_half_lt_p2Threshold dMax]) hp.1, hp.2⟩
  have hcard : ((hG.ballFinset ρ 2).card + 1 : ℝ) * epsilonCutset dMax p < 1 := by
    have hle : ((hG.ballFinset ρ 2).card + 1 : ℝ) ≤
        (1 + ((dMax : ℝ) + 1) ^ 2 : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (card_ballFinset_two_le hG ρ hdeg_hi) 1
    exact (mul_le_mul_of_nonneg_right hle (epsilonCutset_nonneg hp)).trans_lt
      (two_le_dMax_implies_ballTwo_add_one_mul_epsilonCutset_lt_one hdMax hp)
  obtain ⟨h0, h1⟩ := prop_wrong_occupied_site hG ρ hdeg_lo hdeg_hi hp
  exact not_isQuasilocallyGibbsOn_of_firstLayer_bound hG ρ hdeg2 hp01
    (epsilonCutset_nonneg hp) hcard h0 h1

/-- Explicit-threshold form of the main theorem: for any locally finite tree `G` with vertex
degrees in `[3, dMax + 1]` (`2 ≤ dMax`), `0 < p1Threshold dMax < p2Threshold dMax < 1`, the
second-layer measure `secondLayerMeasure G p` is quasilocally Gibbs for
`p ∈ (0, p1Threshold dMax)`, and it is not quasilocally Gibbs for `p ∈ (p2Threshold dMax, 1)`. -/
theorem thm_nonGibbsGeneral_explicit {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] {dMax : ℕ} (hdMax : 2 ≤ dMax)
    (hdeg_lo : ∀ x, 3 ≤ G.degree x) (hdeg_hi : ∀ x, G.degree x ≤ dMax + 1) :
    0 < p1Threshold dMax ∧ p1Threshold dMax < p2Threshold dMax ∧ p2Threshold dMax < 1 ∧
      (∀ p ∈ Set.Ioo 0 (p1Threshold dMax),
        ProbabilityTheory.IsQuasilocallyGibbsOn (secondLayerSpace G) (secondLayerMeasure G p)) ∧
      (∀ p ∈ Set.Ioo (p2Threshold dMax) 1,
        ¬ ProbabilityTheory.IsQuasilocallyGibbsOn (secondLayerSpace G)
          (secondLayerMeasure G p)) := by
  obtain ⟨ρ⟩ := hG.connected.nonempty
  exact ⟨p1Threshold_pos dMax, p1Threshold_lt_p2Threshold dMax, p2Threshold_lt_one dMax,
    fun p hp ↦ smallP_quasilocallyGibbs hG ρ hdeg_hi hp,
    fun p hp ↦ largeP_not_quasilocallyGibbs hG ρ hdMax hdeg_lo hdeg_hi hp⟩

/-- Main theorem (`thm: NonGibbsGeneral`): on any locally finite (hence countably infinite) tree
`(V, G)` with vertex degrees bounded between `3` and `dMax + 1` (`2 ≤ dMax`), there exist
thresholds `0 < p₁ < p₂ < 1` such that `secondLayerMeasure G p` is quasilocally Gibbs for all
`p ∈ (0, p₁)` and not quasilocally Gibbs for all `p ∈ (p₂, 1)`. -/
theorem thm_nonGibbsGeneral {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite]
    {dMax : ℕ} (hdMax : 2 ≤ dMax)
    (hdeg_lo : ∀ x, 3 ≤ G.degree x) (hdeg_hi : ∀ x, G.degree x ≤ dMax + 1) :
    ∃ p₁ p₂ : ℝ, 0 < p₁ ∧ p₁ < p₂ ∧ p₂ < 1 ∧
      (∀ p ∈ Set.Ioo 0 p₁,
        ProbabilityTheory.IsQuasilocallyGibbsOn (secondLayerSpace G) (secondLayerMeasure G p)) ∧
      (∀ p ∈ Set.Ioo p₂ 1,
        ¬ ProbabilityTheory.IsQuasilocallyGibbsOn (secondLayerSpace G) (secondLayerMeasure G p)) :=
  ⟨p1Threshold dMax, p2Threshold dMax, thm_nonGibbsGeneral_explicit hG hdMax hdeg_lo hdeg_hi⟩

/-- Uniform-in-tree form of `thm_nonGibbsGeneral`: the critical thresholds `p₁` and `p₂` depend
only on `dMax` and apply uniformly across all locally finite trees with vertex degrees in
`[3, dMax + 1]`. -/
theorem thm_nonGibbsGeneral_uniform (dMax : ℕ) (hdMax : 2 ≤ dMax) :
    ∃ p₁ p₂ : ℝ, 0 < p₁ ∧ p₁ < p₂ ∧ p₂ < 1 ∧
      ∀ {V : Type u} {G : SimpleGraph V} (_ : G.IsTree) [G.LocallyFinite],
        (∀ x, 3 ≤ G.degree x) → (∀ x, G.degree x ≤ dMax + 1) →
          (∀ p ∈ Set.Ioo 0 p₁,
            ProbabilityTheory.IsQuasilocallyGibbsOn (secondLayerSpace G)
              (secondLayerMeasure G p)) ∧
          (∀ p ∈ Set.Ioo p₂ 1,
            ¬ ProbabilityTheory.IsQuasilocallyGibbsOn (secondLayerSpace G)
              (secondLayerMeasure G p)) :=
  ⟨p1Threshold dMax, p2Threshold dMax, p1Threshold_pos dMax, p1Threshold_lt_p2Threshold dMax,
    p2Threshold_lt_one dMax, fun hG _ hdeg_lo hdeg_hi ↦
      let h := thm_nonGibbsGeneral_explicit hG hdMax hdeg_lo hdeg_hi
      ⟨h.2.2.2.1, h.2.2.2.2⟩⟩

end MainTheorem

section NonVacuityWitness

/-- The `3`-regular Cayley tree `SimpleGraph.regularTree 3` satisfies all standing hypotheses of
`thm_nonGibbsGeneral` with `dMax = 2`: it is a locally finite, countably infinite tree with every
vertex of degree `3 ∈ [3, 2 + 1]`. -/
theorem regularTree_three_tree_hypotheses :
    (SimpleGraph.regularTree 3).IsTree ∧
      Countable (SimpleGraph.ReducedTreeWord 3) ∧
      Infinite (SimpleGraph.ReducedTreeWord 3) ∧
      (∀ v, 3 ≤ (SimpleGraph.regularTree 3).degree v ∧
        (SimpleGraph.regularTree 3).degree v ≤ 2 + 1) := by
  have hTree := SimpleGraph.isTree_regularTree 3
  have hdeg_eq : ∀ v, (SimpleGraph.regularTree 3).degree v = 3 := SimpleGraph.degree_regularTree 3
  have hdeg_lo : ∀ v, 3 ≤ (SimpleGraph.regularTree 3).degree v := fun v ↦ by rw [hdeg_eq v]
  have hCI := countable_and_infinite_of_tree_degree_ge_three hTree hdeg_lo
  exact ⟨hTree, hCI.1, hCI.2, fun v ↦ ⟨hdeg_lo v, by rw [hdeg_eq v]⟩⟩

/-- Concrete non-vacuity witness for `thm_nonGibbsGeneral` on `SimpleGraph.regularTree 3`:
`secondLayerMeasure (SimpleGraph.regularTree 3) p` is quasilocally Gibbs at `p = 1 / 12` and is not
quasilocally Gibbs at `p = 2999 / 3000`. -/
theorem regularTree_three_nonGibbs_witness :
    0 < p1Threshold 2 ∧ p1Threshold 2 < p2Threshold 2 ∧ p2Threshold 2 < 1 ∧
      ProbabilityTheory.IsQuasilocallyGibbsOn
        (secondLayerSpace (SimpleGraph.regularTree 3))
        (secondLayerMeasure (SimpleGraph.regularTree 3) (1 / 12)) ∧
      ¬ ProbabilityTheory.IsQuasilocallyGibbsOn
        (secondLayerSpace (SimpleGraph.regularTree 3))
        (secondLayerMeasure (SimpleGraph.regularTree 3) (2999 / 3000)) := by
  obtain ⟨hTree, _, _, hdeg⟩ := regularTree_three_tree_hypotheses
  have hmain := thm_nonGibbsGeneral_explicit hTree (by decide : 2 ≤ 2)
    (fun v ↦ (hdeg v).1) (fun v ↦ (hdeg v).2)
  have hp1 : (1 / 12 : ℝ) ∈ Set.Ioo 0 (p1Threshold 2) := by
    rw [p1Threshold_def]; norm_num
  have hp2 : (2999 / 3000 : ℝ) ∈ Set.Ioo (p2Threshold 2) 1 := by
    rw [p2Threshold_def]; norm_num
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1 _ hp1, hmain.2.2.2.2 _ hp2⟩

end NonVacuityWitness

end Papers.arxiv_2304_03102

end
