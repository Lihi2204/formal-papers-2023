module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Dekking, Karoly Simon, Balazs
   Szekely, Nora Szekeres, "The interior of randomly perturbed self-similar sets on the line",
   arXiv:2305.00246, https://arxiv.org/abs/2305.00246, DOI:
   https://doi.org/10.1016/j.aim.2024.109724. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Papers.arxiv_2305_00246.HomogeneousReduction
public import Papers.arxiv_2305_00246.BranchingProcess

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairwise Degree Bounds, Greedy Matchings, and Coupled Branching Foundations

Foundational lemmas for Theorem `\label{y48}` (the subcritical range `1 / 2 < s(H) < 1`) from
Michel Dekking, Károly Simon, Balázs Székely, and Nóra Szekeres, *The interior of randomly
perturbed self-similar sets on the line* (`arXiv:2305.00246`), proved under standard Lean axioms.

Because `differenceRIFS` fails to preserve joint correlations across correlated level-`≥ 2`
cylinders (see `Papers.arxiv_2305_00246.not_exists_measurePreserving_coupling_differenceRIFS`),
the subcritical proof works directly on the product probability space
`(H.probMeasure.prod H.probMeasure)`, combining:

1. **Uniform marginal slab bound & uniform `p`-th moment bound (`degCount`)**: when `H.simDim < 1`,
   `(L : ℝ) * a < 1`, so `sup_y 𝔼[degCount H a diam ω m y ^ p] ≤ C_p` uniformly in `m, y`.
2. **Pair branching sets & single-ray expectation identity**: `landingPairBranchSet` and
   `survivingPairBranchSet` satisfy an exact single-ray expectation equality with `D :=
   differenceRIFS H`, together with `harrisEigenvalue_le` (`ρ_D ≤ L^2 * a`) and `pair_lemma_34`.
3. **Greedy bipartite matching**: `exists_greedy_bipartite_matching` extracts disjoint branch pairs
   of size `≥ E.card / (2 * K)` from any bounded-degree bipartite edge set.

## Main declarations

- `Papers.arxiv_2305_00246.degCount`, `Papers.arxiv_2305_00246.prob_TWord_mem_Icc_le`,
  `Papers.arxiv_2305_00246.exists_degCount_moment_bound`
- `Papers.arxiv_2305_00246.harrisEigenvalue_le`, `Papers.arxiv_2305_00246.pairTWord`,
  `Papers.arxiv_2305_00246.pairIterMap`, `Papers.arxiv_2305_00246.pairIterInvMap`,
  `Papers.arxiv_2305_00246.landingPairBranchSet`,
  `Papers.arxiv_2305_00246.landingPairBranchCount`,
  `Papers.arxiv_2305_00246.survivingPairBranchSet`,
  `Papers.arxiv_2305_00246.survivingPairBranchCount`,
  `Papers.arxiv_2305_00246.integral_survivingPairBranchCount_eq`,
  `Papers.arxiv_2305_00246.goodPreSampleSet`, `Papers.arxiv_2305_00246.pair_lemma_34`
- `Papers.arxiv_2305_00246.exists_greedy_bipartite_matching`

## Formalization Notes

See `README.md#formalization-notes` regarding Proposition `\label{y46}` at tree depth `≥ 2`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators ENNReal Pointwise Topology

namespace Papers.arxiv_2305_00246

/-! ### Part 1: Uniform slab bound and uniform `p`-th moment of `degCount` -/

section DegreeMoments

private lemma exists_uniform_phi_bound {L : ℕ} (H : RandomIFS L) (hL : 0 < L) :
    ∃ M : ℝ, 0 < M ∧ ∀ i : Fin L, ∀ x : ℝ, H.φ i x ≤ M := by
  have _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  let g (i : Fin L) : ℝ := max (sSup (range (H.φ i))) 0
  let M : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty g
  have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty g :=
    le_trans (le_max_right _ _) (Finset.le_sup' (f := g) (Finset.mem_univ ⟨0, hL⟩))
  refine ⟨M, by linarith, fun i x ↦ ?_⟩
  linarith [le_csSup (H.isDensity i).bddAbove (mem_range_self x),
    Finset.le_sup' (f := g) (Finset.mem_univ i), le_max_left (sSup (range (H.φ i))) 0]

lemma exists_uniform_TWord_bound {L : ℕ} (H : RandomIFS L) :
    ∃ B : ℝ, 0 < B ∧ ∀ ω ∈ H.goodSampleSet, ∀ w : List (Fin L), |H.TWord ω w| ≤ B := by
  obtain ⟨α, β, hS⟩ := H.exists_isSupportingInterval
  refine ⟨max |α| |β| + |α| + 1, by positivity, fun ω hω w ↦ ?_⟩
  have hmem := hS.iterMap_mapsTo hω w (left_mem_Icc.2 hS.1.le)
  rw [H.iterMap_def] at hmem
  have him : |H.rWord w * α + H.TWord ω w| ≤ max |α| |β| := abs_le.2
    ⟨by linarith [hmem.1, neg_abs_le α, neg_abs_le β, le_max_left |α| |β|],
     by linarith [hmem.2, le_abs_self α, le_abs_self β, le_max_right |α| |β|]⟩
  calc |H.TWord ω w| = |(H.rWord w * α + H.TWord ω w) - H.rWord w * α| := by ring_nf
    _ ≤ |H.rWord w * α + H.TWord ω w| + |H.rWord w| * |α| := by
        simpa [abs_mul] using abs_sub (H.rWord w * α + H.TWord ω w) (H.rWord w * α)
    _ ≤ max |α| |β| + 1 * |α| := by gcongr; exact H.abs_rWord_le_one w
    _ ≤ max |α| |β| + |α| + 1 := by linarith

/-- Uniform marginal slab bound: for a homogeneous RIFS `H` and uniform density upper bound
`M_φ` (`∀ i x, H.φ i x ≤ M_φ`), every nonempty word `w` satisfies
`H.probMeasure.real {ω | H.TWord ω w ∈ Icc u v} ≤ M_φ * max (v - u) 0`. -/
theorem prob_TWord_mem_Icc_le {L : ℕ} (H : RandomIFS L) {a M_φ : ℝ} (hM0 : 0 ≤ M_φ)
    (hM : ∀ i : Fin L, ∀ x : ℝ, H.φ i x ≤ M_φ) (hr : ∀ i, H.r i = a)
    {w : List (Fin L)} (hw : w ≠ []) (u v : ℝ) :
    H.probMeasure.real {ω | H.TWord ω w ∈ Icc u v} ≤ M_φ * max (v - u) 0 := by
  cases w with
  | nil => exact absurd rfl hw
  | cons i w' =>
    rcases lt_or_ge v u with hlt | hle
    · have hempty : {ω : SampleSpace L | H.TWord ω (i :: w') ∈ Icc u v} = ∅ := by
        ext ω; simp [Icc_eq_empty (not_le.2 hlt)]
      rw [hempty, measureReal_empty, max_eq_right (sub_nonpos.2 hlt.le), mul_zero]
    · rw [max_eq_left (sub_nonneg.2 hle)]
      let X : SampleSpace L → ℝ := fun ω ↦ ω [] i
      let Y : SampleSpace L → SampleSpace L := fun ω ↦ shiftSample ω [i]
      have hX : Measurable X := (measurable_pi_apply i).comp (measurable_pi_apply [])
      have hY : Measurable Y := measurable_shiftSample [i]
      have hlawX :
          H.probMeasure.map X = volume.withDensity (fun x ↦ ENNReal.ofReal (H.φ i x)) := by
        change H.probMeasure.map ((fun q : Fin L → ℝ ↦ q i) ∘ (fun ω ↦ ω [])) = _
        rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply []),
          H.probMeasure_def, Measure.infinitePi_map_eval, H.marginal_law i]
      have hmap_pair : H.probMeasure.map (fun ω ↦ (X ω, Y ω)) =
          (volume.withDensity (fun x ↦ ENNReal.ofReal (H.φ i x))).prod H.probMeasure := by
        rw [((indepFun_root_shiftSample H i).comp (measurable_pi_apply i)
            measurable_id).map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
          hlawX, (H.measurePreserving_shiftSample [i]).map_eq]
      let S : Set (ℝ × SampleSpace L) := {p | p.1 + a * H.TWord p.2 w' ∈ Icc u v}
      have hS_meas : MeasurableSet S := measurableSet_Icc.preimage
        (measurable_fst.add ((H.measurable_TWord w').comp measurable_snd |>.const_mul a))
      have hpre : {ω : SampleSpace L | H.TWord ω (i :: w') ∈ Icc u v} =
          (fun ω ↦ (X ω, Y ω)) ⁻¹' S := by ext ω; simp [S, X, Y, H.TWord_cons, hr i]
      have h_slice : ∀ y : SampleSpace L, (volume.withDensity (fun x ↦ ENNReal.ofReal (H.φ i x)))
          ((fun x ↦ (x, y)) ⁻¹' S) ≤ ENNReal.ofReal (M_φ * (v - u)) := fun y ↦ by
        let c := a * H.TWord y w'
        rw [show (fun x : ℝ ↦ (x, y)) ⁻¹' S = Icc (u - c) (v - c) by
          ext x; simp only [mem_preimage, S, mem_Icc]; dsimp only [c]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
            fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩, withDensity_apply _ measurableSet_Icc]
        calc ∫⁻ x in Icc (u - c) (v - c), ENNReal.ofReal (H.φ i x)
            ≤ ∫⁻ _ in Icc (u - c) (v - c), ENNReal.ofReal M_φ := setLIntegral_mono_ae
                measurable_const.aemeasurable
                (ae_of_all _ fun x _ ↦ ENNReal.ofReal_le_ofReal (hM i x))
          _ = ENNReal.ofReal (M_φ * (v - u)) := by
              rw [setLIntegral_const, Real.volume_Icc,
                show v - c - (u - c) = v - u by ring, ← ENNReal.ofReal_mul hM0]
      have _ := (H.isDensity i).isProbabilityMeasure_withDensity
      exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM0 (sub_nonneg.2 hle)) (by
        rw [hpre, ← Measure.map_apply (hX.prodMk hY) hS_meas, hmap_pair,
          Measure.prod_apply_symm hS_meas]
        exact (lintegral_mono h_slice).trans_eq (by simp))

/-- Level-`m` cylinder degree count inside `[y, y + a^m * diam]`. -/
noncomputable def degCount {L : ℕ} (H : RandomIFS L) (a diam : ℝ) (ω : SampleSpace L)
    (m : ℕ) (y : ℝ) : ℕ :=
  (@Finset.filter (Fin m → Fin L)
    (fun w ↦ H.TWord ω (List.ofFn w) ∈ Icc y (y + a ^ m * diam))
    (fun _ ↦ Classical.propDecidable _) Finset.univ).card

lemma degCount_def {L : ℕ} (H : RandomIFS L) (a diam : ℝ) (ω : SampleSpace L) (m : ℕ) (y : ℝ) :
    degCount H a diam ω m y = (@Finset.filter (Fin m → Fin L)
      (fun w ↦ H.TWord ω (List.ofFn w) ∈ Icc y (y + a ^ m * diam))
      (fun _ ↦ Classical.propDecidable _) Finset.univ).card := rfl

lemma degCount_le_pow {L : ℕ} (H : RandomIFS L) (a diam : ℝ) (ω : SampleSpace L)
    (m : ℕ) (y : ℝ) : degCount H a diam ω m y ≤ L ^ m := by
  rw [degCount_def]; exact (Finset.card_le_univ _).trans_eq (by simp)

lemma measurable_degCount {L : ℕ} (H : RandomIFS L) (a diam : ℝ) (m : ℕ) (y : ℝ) :
    Measurable fun ω : SampleSpace L ↦ (degCount H a diam ω m y : ℝ) := by
  classical
  rw [show (fun ω : SampleSpace L ↦ (degCount H a diam ω m y : ℝ)) = fun ω ↦
      ∑ w : Fin m → Fin L, if H.TWord ω (List.ofFn w) ∈ Icc y (y + a ^ m * diam)
        then (1 : ℝ) else 0 by
    ext ω; rw [degCount_def, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp]
  exact Finset.measurable_sum _ fun w _ ↦ Measurable.ite
    (measurableSet_Icc.preimage (H.measurable_TWord (List.ofFn w)))
    measurable_const measurable_const

private def goodPreCoords {L : ℕ} (H : RandomIFS L) (m : ℕ) :
    Set (preWords L m → (Fin L → ℝ)) :=
  ⋂ u : preWords L m, ⋂ i : Fin L,
    (fun ω₁ : preWords L m → (Fin L → ℝ) ↦ ω₁ u i) ⁻¹' Ioo (H.t i - H.θ i) (H.t i + H.θ i)

private def goodPostCoords {L : ℕ} (H : RandomIFS L) (m : ℕ) :
    Set (postWords L m → (Fin L → ℝ)) :=
  ⋂ u : postWords L m, ⋂ i : Fin L,
    (fun ω₂ : postWords L m → (Fin L → ℝ) ↦ ω₂ u i) ⁻¹' Ioo (H.t i - H.θ i) (H.t i + H.θ i)

lemma measurableSet_goodSampleSet {L : ℕ} (H : RandomIFS L) :
    MeasurableSet H.goodSampleSet := by
  rw [show H.goodSampleSet = ⋂ w : List (Fin L), ⋂ i : Fin L,
      (fun ω : SampleSpace L ↦ ω w i) ⁻¹' Ioo (H.t i - H.θ i) (H.t i + H.θ i) by
    ext ω; simp [RandomIFS.goodSampleSet_def]]
  exact MeasurableSet.iInter fun w ↦ MeasurableSet.iInter fun i ↦
    measurableSet_Ioo.preimage ((measurable_pi_apply i).comp (measurable_pi_apply w))

private lemma measurableSet_goodPostCoords {L : ℕ} (H : RandomIFS L) (m : ℕ) :
    MeasurableSet (goodPostCoords H m) :=
  MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun i ↦
    measurableSet_Ioo.preimage ((measurable_pi_apply i).comp (measurable_pi_apply u))

private lemma integrable_of_nonneg_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) (hnn : ∀ x, 0 ≤ f x) {B : ℝ}
    (hB : ∀ x, f x ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hnn x)]; exact hB x)

private lemma postProbMeasure_goodPostCoords_eq_one {L : ℕ} (H : RandomIFS L) (m : ℕ) :
    postProbMeasure H m (goodPostCoords H m) = 1 := by
  have hpre : joinSample m ⁻¹' H.goodSampleSet = goodPreCoords H m ×ˢ goodPostCoords H m := by
    ext ⟨ω₁, ω₂⟩
    simp only [mem_preimage, RandomIFS.goodSampleSet_def, mem_prod, goodPreCoords, goodPostCoords,
      mem_iInter, mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨fun u i ↦ ?_, fun u i ↦ ?_⟩, fun ⟨h1, h2⟩ u i ↦ ?_⟩
    · have hu : u.1.length < m := u.2; simpa [joinSample_def, hu] using h u.1 i
    · have hu : ¬ u.1.length < m := not_lt.2 u.2; simpa [joinSample_def, hu] using h u.1 i
    · dsimp only [joinSample_def]; split_ifs with hu
      exacts [h1 ⟨u, hu⟩ i, h2 ⟨u, not_lt.1 hu⟩ i]
  have hprod_one : ((preProbMeasure H m).prod (postProbMeasure H m))
      (goodPreCoords H m ×ˢ goodPostCoords H m) = 1 := by
    rw [← hpre, (measurePreserving_joinSample H m).measure_preimage
      (measurableSet_goodSampleSet H).nullMeasurableSet, H.probMeasure_goodSampleSet_eq_one]
  rw [Measure.prod_prod] at hprod_one
  exact le_antisymm (measure_mono (subset_univ _) |>.trans_eq measure_univ)
    (hprod_one.symm.trans_le ((mul_le_mul' (measure_mono (subset_univ _) |>.trans_eq measure_univ)
      le_rfl).trans_eq (one_mul _)))

private lemma postShiftSample_mem_goodSampleSet {L : ℕ} (H : RandomIFS L) (m : ℕ)
    {ω₂ : postWords L m → (Fin L → ℝ)} (hω₂ : ω₂ ∈ goodPostCoords H m) (u : Fin m → Fin L) :
    postShiftSample m ω₂ u ∈ H.goodSampleSet := fun v i ↦ by
  simp only [goodPostCoords, mem_iInter, mem_preimage] at hω₂
  exact hω₂ ⟨List.ofFn u ++ v, by simp [postWords_def]⟩ i

private lemma concatFinMap_apply_lt {k m : ℕ} {α : Type*} (u : Fin k → α) (v : Fin m → α)
    (i : Fin (k + m)) (hi : i.1 < k) : concatFinMap u v i = u ⟨i.1, hi⟩ := by
  have h1 := congrArg (fun l : List α ↦ l[i.1]?) (ofFn_concatFinMap u v)
  have h2 : (List.ofFn u ++ List.ofFn v)[i.1]? = some (u ⟨i.1, hi⟩) := by
    rw [List.getElem?_append_left (by simp [hi])]
    simp only [List.getElem?_ofFn, hi, ↓reduceDIte]
  simp only [List.getElem?_ofFn, i.2, ↓reduceDIte] at h1
  exact Option.some.inj (h1.trans h2)

private lemma concatFinMap_apply_ge {k m : ℕ} {α : Type*} (u : Fin k → α) (v : Fin m → α)
    (i : Fin (k + m)) (hi : k ≤ i.1) : concatFinMap u v i = v ⟨i.1 - k, by omega⟩ := by
  have h1 := congrArg (fun l : List α ↦ l[i.1]?) (ofFn_concatFinMap u v)
  have h2 : (List.ofFn u ++ List.ofFn v)[i.1]? = some (v ⟨i.1 - k, by omega⟩) := by
    rw [List.getElem?_append_right (by simp [hi]), List.length_ofFn]
    simp only [List.getElem?_ofFn, show i.1 - k < m by omega, ↓reduceDIte]
  simp only [List.getElem?_ofFn, i.2, ↓reduceDIte] at h1
  exact Option.some.inj (h1.trans h2)

private def finProdEquivFinAdd (k m L : ℕ) :
    (Fin k → Fin L) × (Fin m → Fin L) ≃ (Fin (k + m) → Fin L) where
  toFun p := concatFinMap p.1 p.2
  invFun w := (fun j ↦ w ⟨j.1, by omega⟩, fun j ↦ w ⟨k + j.1, by omega⟩)
  left_inv p := Prod.ext
    (funext fun j ↦ concatFinMap_apply_lt p.1 p.2 ⟨j.1, by omega⟩ j.2)
    (funext fun j ↦
      (concatFinMap_apply_ge p.1 p.2 ⟨k + j.1, by omega⟩ (by simp)).trans (by simp))
  right_inv w := funext fun j ↦ by
    by_cases hj : j.1 < k
    · exact concatFinMap_apply_lt _ _ j hj
    · refine (concatFinMap_apply_ge _ _ j (not_lt.1 hj)).trans ?_
      exact congrArg w (Fin.ext (by dsimp; omega))

private lemma degCount_add_le_sum {L : ℕ} (H : RandomIFS L) {a diam B_H : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a) (hdiam : 0 ≤ diam)
    (hB : ∀ ω ∈ H.goodSampleSet, ∀ w : List (Fin L), |H.TWord ω w| ≤ B_H)
    (k m : ℕ) (ω₁ : preWords L k → (Fin L → ℝ)) {ω₂ : postWords L k → (Fin L → ℝ)}
    (hω₂ : ω₂ ∈ goodPostCoords H k) (y : ℝ) :
    (degCount H a diam (joinSample k (ω₁, ω₂)) (k + m) y : ℝ) ≤
      ∑ u : Fin k → Fin L,
        (if H.TWord (preExtSample k ω₁) (List.ofFn u) ∈
            Icc (y - a ^ k * B_H) (y + a ^ k * (B_H + diam))
          then (1 : ℝ) else 0) *
        (degCount H a diam (postShiftSample k ω₂ u) m
          ((y - H.TWord (preExtSample k ω₁) (List.ofFn u)) / a ^ k) : ℝ) := by
  classical
  let Tu (u : Fin k → Fin L) := H.TWord (preExtSample k ω₁) (List.ofFn u)
  let S : Finset ((Fin k → Fin L) × (Fin m → Fin L)) := Finset.univ.filter fun q ↦
    Tu q.1 ∈ Icc (y - a ^ k * B_H) (y + a ^ k * (B_H + diam)) ∧
    H.TWord (postShiftSample k ω₂ q.1) (List.ofFn q.2) ∈
      Icc ((y - Tu q.1) / a ^ k) ((y - Tu q.1) / a ^ k + a ^ m * diam)
  have hak : 0 < a ^ k := pow_pos ha0 k
  have hsub : degCount H a diam (joinSample k (ω₁, ω₂)) (k + m) y ≤ S.card := by
    rw [degCount_def]
    refine Finset.card_le_card_of_injOn (finProdEquivFinAdd k m L).symm ?_
      (finProdEquivFinAdd k m L).symm.injective.injOn
    intro w hw; simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    set p := (finProdEquivFinAdd k m L).symm w
    have hw_eq : w = concatFinMap p.1 p.2 := ((finProdEquivFinAdd k m L).apply_symm_apply w).symm
    rw [hw_eq, ofFn_concatFinMap, H.TWord_append, rWord_homogeneous hr, List.length_ofFn,
      tWord_joinSample_eq H k ω₁ ω₂ (by simp), shiftSample_joinSample] at hw
    obtain ⟨hpost_lo, hpost_hi⟩ := abs_le.1 (hB _ (postShiftSample_mem_goodSampleSet H k hω₂ p.1)
      (List.ofFn p.2))
    have hmd : a ^ (k + m) * diam ≤ a ^ k * diam := by
      rw [pow_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hdiam (pow_le_one₀ ha0.le ha1.le))
        hak.le
    have hkm : a ^ (k + m) * diam = (a ^ m * diam) * a ^ k := by rw [pow_add]; ring
    have hhi : H.TWord (postShiftSample k ω₂ p.1) (List.ofFn p.2) ≤
        (y - Tu p.1) / a ^ k + a ^ m * diam := by
      rw [show (y - Tu p.1) / a ^ k + a ^ m * diam =
        ((y - Tu p.1) + a ^ m * diam * a ^ k) / a ^ k by field_simp [hak.ne']]
      exact (le_div_iff₀ hak).2 (by linarith [hw.2, hkm])
    exact ⟨⟨by nlinarith [hw.1, hpost_hi, hak], by nlinarith [hw.2, hpost_lo, hak, hmd]⟩,
      ⟨(div_le_iff₀ hak).2 (by linarith [hw.1]), hhi⟩⟩
  have hS_card : (S.card : ℝ) = ∑ u : Fin k → Fin L,
      (if Tu u ∈ Icc (y - a ^ k * B_H) (y + a ^ k * (B_H + diam)) then (1 : ℝ) else 0) *
      (degCount H a diam (postShiftSample k ω₂ u) m ((y - Tu u) / a ^ k) : ℝ) := by
    rw [show S.card = ∑ u : Fin k → Fin L, ∑ v : Fin m → Fin L,
        if Tu u ∈ Icc (y - a ^ k * B_H) (y + a ^ k * (B_H + diam)) ∧
          H.TWord (postShiftSample k ω₂ u) (List.ofFn v) ∈
            Icc ((y - Tu u) / a ^ k) ((y - Tu u) / a ^ k + a ^ m * diam)
        then 1 else 0 by rw [Finset.card_filter, Fintype.sum_prod_type], Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Nat.cast_sum]; split_ifs with h
    · simp only [h, true_and, one_mul, degCount_def, Finset.card_filter, Nat.cast_sum]
      congr 1; ext v; split_ifs <;> rfl
    · simp [h]
  exact (Nat.cast_le.2 hsub).trans_eq hS_card

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {φ : α → β} (hφ : MeasurePreserving φ μ ν)
    {f : β → ℝ} (hf : Measurable f) : ∫ x, f (φ x) ∂μ = ∫ y, f y ∂ν :=
  (integral_map hφ.measurable.aemeasurable (hφ.map_eq ▸ hf.aestronglyMeasurable)).symm.trans
    (by rw [hφ.map_eq])

private lemma preProbMeasure_TWord_mem_Icc_le {L : ℕ} (H : RandomIFS L) {a M_φ : ℝ}
    (hM0 : 0 ≤ M_φ) (hM : ∀ i, ∀ x, H.φ i x ≤ M_φ) (hr : ∀ i, H.r i = a)
    {k : ℕ} (hk : 1 ≤ k) (u₀ : Fin k → Fin L) (u v : ℝ) :
    (preProbMeasure H k).real
        {ω₁ | H.TWord (preExtSample k ω₁) (List.ofFn u₀) ∈ Icc u v} ≤ M_φ * max (v - u) 0 := by
  let E_pre : Set (preWords L k → (Fin L → ℝ)) :=
    {ω₁ | H.TWord (preExtSample k ω₁) (List.ofFn u₀) ∈ Icc u v}
  have hE_join : joinSample k ⁻¹' ((fun ω ↦ H.TWord ω (List.ofFn u₀)) ⁻¹' Icc u v) =
      E_pre ×ˢ Set.univ := by
    ext ⟨ω₁, ω₂⟩
    simp only [mem_preimage, mem_prod, mem_univ, and_true, E_pre, mem_ofPred_eq]
    rw [tWord_joinSample_eq H k ω₁ ω₂ (List.length_ofFn (f := u₀)).le]
  have hmeas_eq : (preProbMeasure H k).real E_pre =
      H.probMeasure.real {ω | H.TWord ω (List.ofFn u₀) ∈ Icc u v} := by
    change _ = H.probMeasure.real ((fun ω ↦ H.TWord ω (List.ofFn u₀)) ⁻¹' Icc u v)
    rw [← (measurePreserving_joinSample H k).measureReal_preimage
      (measurableSet_Icc.preimage (H.measurable_TWord _)).nullMeasurableSet, hE_join]
    simp [Measure.real]
  rw [hmeas_eq]
  exact prob_TWord_mem_Icc_le H hM0 hM hr
    (by simp [List.ofFn_eq_nil_iff]; omega : List.ofFn u₀ ≠ []) u v

/-- Uniform `p`-th moment bound for `degCount` when `H.simDim < 1`: for any `p : ℕ` and
`0 ≤ diam`, there exists `C ≥ 1` such that `∫ ω, (degCount H a diam ω m y : ℝ) ^ p ≤ C`
uniformly for all `m : ℕ` and `y : ℝ`. -/
theorem exists_degCount_moment_bound {L : ℕ} (H : RandomIFS L) (hL : 0 < L) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a) (hdim : H.simDim < 1)
    {diam : ℝ} (hdiam : 0 ≤ diam) (p : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ) (y : ℝ),
      ∫ ω, (degCount H a diam ω m y : ℝ) ^ p ∂H.probMeasure ≤ C := by
  have hLa_lt : (L : ℝ) * a < 1 := by
    have hs := (H.simDim_lt_iff hL).1 hdim; simpa [hr, abs_of_pos ha0] using hs
  have hLa_nn : 0 ≤ (L : ℝ) * a := mul_nonneg (Nat.cast_nonneg L) ha0.le
  obtain ⟨M_φ, hM_pos, hM⟩ := exists_uniform_phi_bound H hL
  obtain ⟨B_H, _, hB⟩ := exists_uniform_TWord_bound H
  have hconst_pos : 0 < M_φ * (2 * B_H + diam) := mul_pos hM_pos (by linarith)
  obtain ⟨k₀, hk₀⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hLa_nn hLa_lt).eventually_lt_const
    (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hconst_pos)).exists
  let k : ℕ := k₀ + 1
  have hk_bound : ((L : ℝ) * a) ^ k * (M_φ * (2 * B_H + diam)) ≤ 1 / 2 := by
    have hpow : ((L : ℝ) * a) ^ k ≤ ((L : ℝ) * a) ^ k₀ := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hLa_nn k₀) hLa_lt.le
    exact (mul_le_mul_of_nonneg_right hpow hconst_pos.le).trans ((lt_div_iff₀ hconst_pos).1 hk₀).le
  induction p using Nat.strong_induction_on with
  | ind p ihp =>
    cases p with
    | zero => exact ⟨1, le_rfl, fun m y ↦ by simp⟩
    | succ p' =>
      let p := p' + 1
      let C_sub (q : ℕ) : ℝ := if hq : q < p then (ihp q hq).choose else 1
      have hC_sub_one : ∀ q, 1 ≤ C_sub q := fun q ↦ by
        dsimp [C_sub]; split_ifs with hq; exacts [(ihp q hq).choose_spec.1, le_rfl]
      have hC_sub_bound : ∀ {q : ℕ}, q < p → ∀ m y,
          ∫ ω, (degCount H a diam ω m y : ℝ) ^ q ∂H.probMeasure ≤ C_sub q := fun {q} hq m y ↦ by
        dsimp [C_sub]; simp only [hq, ↓reduceDIte]; exact (ihp q hq).choose_spec.2 m y
      let C_max : ℝ := Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ p'⟩, Finset.mem_univ _⟩
        fun q : Fin p ↦ C_sub q.1
      have hC_max_ge : 1 ≤ C_max := le_trans (hC_sub_one 0) (Finset.le_sup'
        (f := fun q : Fin p ↦ C_sub q.1) (Finset.mem_univ ⟨0, Nat.zero_lt_succ p'⟩))
      let C_nonconst : ℝ := ((L ^ k : ℕ) : ℝ) ^ p * C_max ^ p
      let M_p : ℝ := max (((L ^ k : ℕ) : ℝ) ^ p) (2 * C_nonconst)
      have hM_p_ge : 1 ≤ M_p := le_trans
        (by exact_mod_cast Nat.one_le_pow p (L ^ k) (pow_pos hL k)) (le_max_left _ _)
      refine ⟨M_p, hM_p_ge, fun m ↦ ?_⟩
      induction m using Nat.strong_induction_on with
      | ind m ihm =>
        intro y; by_cases hmk : m < k
        · have hcast : ∀ ω, (degCount H a diam ω m y : ℝ) ≤ (L ^ k : ℕ) := fun ω ↦ by
            exact_mod_cast (degCount_le_pow H a diam ω m y).trans
              (Nat.pow_le_pow_right hL hmk.le)
          have hle : ∀ ω, (degCount H a diam ω m y : ℝ) ^ p ≤ ((L ^ k : ℕ) : ℝ) ^ p :=
            fun ω ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (hcast ω) p
          exact ((integral_mono (integrable_of_nonneg_le
            ((measurable_degCount H a diam m y).pow_const p)
            (fun _ ↦ pow_nonneg (Nat.cast_nonneg _) p) hle)
            (integrable_const _) hle).trans_eq (by simp)).trans (le_max_left _ _)
        · obtain ⟨m', rfl⟩ : ∃ m', m = k + m' := ⟨m - k, by omega⟩
          have hm'_lt : m' < k + m' := by omega
          let g (ω : SampleSpace L) : ℝ := (degCount H a diam ω (k + m') y : ℝ) ^ p
          have hg_meas : Measurable g := (measurable_degCount H a diam (k + m') y).pow_const p
          have hjoin_int : Integrable (fun q ↦ g (joinSample k q))
              ((preProbMeasure H k).prod (postProbMeasure H k)) :=
            integrable_of_nonneg_le (hg_meas.comp (measurable_joinSample k))
              (fun _ ↦ pow_nonneg (Nat.cast_nonneg _) p) (B := ((L : ℝ) ^ (k + m')) ^ p)
              fun q ↦ pow_le_pow_left₀ (Nat.cast_nonneg _)
                (by exact_mod_cast degCount_le_pow H a diam (joinSample k q) (k + m') y) p
          rw [← integral_comp_measurePreserving (measurePreserving_joinSample H k) hg_meas,
            integral_prod _ hjoin_int]
          let Tu (ω₁ : preWords L k → (Fin L → ℝ)) (u : Fin k → Fin L) : ℝ :=
            H.TWord (preExtSample k ω₁) (List.ofFn u)
          let I_A (ω₁ : preWords L k → (Fin L → ℝ)) (u : Fin k → Fin L) : ℝ :=
            if Tu ω₁ u ∈ Icc (y - a ^ k * B_H) (y + a ^ k * (B_H + diam)) then 1 else 0
          let fI (t : Fin p → Fin k → Fin L) (ω₁ : preWords L k → (Fin L → ℝ)) : ℝ :=
            ∏ j : Fin p, I_A ω₁ (t j)
          have hI_nn : ∀ ω₁ u, 0 ≤ I_A ω₁ u := fun _ _ ↦ by dsimp [I_A]; split_ifs <;> norm_num
          have hI_le1 : ∀ ω₁ u, I_A ω₁ u ≤ 1 := fun _ _ ↦ by dsimp [I_A]; split_ifs <;> norm_num
          have hI_meas : ∀ u, Measurable (I_A · u) := fun u ↦ Measurable.ite
            (measurableSet_Icc.preimage
              ((H.measurable_TWord (List.ofFn u)).comp (measurable_preExtSample k)))
            measurable_const measurable_const
          have hfI_nn : ∀ t ω₁, 0 ≤ fI t ω₁ := fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hI_nn _ _
          have hfI_le1 : ∀ t ω₁, fI t ω₁ ≤ 1 := fun t ω₁ ↦
            (Finset.prod_le_prod₀ (fun _ _ ↦ hI_nn _ _) fun _ _ ↦ hI_le1 _ _).trans_eq
              Finset.prod_const_one
          let termBound (t : Fin p → (Fin k → Fin L)) : ℝ :=
            if ∃ u₀ : Fin k → Fin L, ∀ j, t j = u₀ then M_p else C_max ^ p
          have h_slice : ∀ ω₁, ∫ ω₂, g (joinSample k (ω₁, ω₂)) ∂(postProbMeasure H k) ≤
              ∑ t : Fin p → (Fin k → Fin L), fI t ω₁ * termBound t := fun ω₁ ↦ by
            let Z (u : Fin k → Fin L) (ω₂ : postWords L k → (Fin L → ℝ)) : ℝ :=
              (degCount H a diam (postShiftSample k ω₂ u) m' ((y - Tu ω₁ u) / a ^ k) : ℝ)
            have hZ_meas : ∀ u, Measurable (Z u) := fun u ↦
              (measurable_degCount H a diam m' _).comp (measurable_postShiftSample k u)
            have hZ_nn : ∀ u ω₂, 0 ≤ Z u ω₂ := fun _ _ ↦ Nat.cast_nonneg _
            have hZ_bdd : ∀ u ω₂, Z u ω₂ ≤ (L : ℝ) ^ m' := fun u ω₂ ↦ by
              dsimp [Z]; exact_mod_cast degCount_le_pow H a diam (postShiftSample k ω₂ u) m' _
            have hgood : ∀ᵐ ω₂ ∂(postProbMeasure H k), ω₂ ∈ goodPostCoords H k := ae_iff.2
              ((prob_compl_eq_zero_iff (measurableSet_goodPostCoords H k)).2
                (postProbMeasure_goodPostCoords_eq_one H k))
            have h_sum_int : Integrable (fun ω₂ ↦ (∑ u : Fin k → Fin L, I_A ω₁ u * Z u ω₂) ^ p)
                (postProbMeasure H k) :=
              integrable_of_nonneg_le ((Finset.measurable_sum _ fun u _ ↦
                  (hZ_meas u).const_mul (I_A ω₁ u)).pow_const p)
                (fun ω₂ ↦ pow_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hI_nn _ _)
                  (hZ_nn _ _)) p) (B := (((L ^ k : ℕ) : ℝ) * (L : ℝ) ^ m') ^ p) fun ω₂ ↦
                pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hI_nn _ _) (hZ_nn _ _))
                  ((Finset.sum_le_sum fun u _ ↦ (mul_le_mul (hI_le1 ω₁ u) (hZ_bdd u ω₂)
                    (hZ_nn _ _) zero_le_one).trans_eq (one_mul _)).trans_eq (by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                      Fintype.card_fin, nsmul_eq_mul])) p
            have h_term_int : ∀ t : Fin p → (Fin k → Fin L), Integrable
                (fun ω₂ ↦ fI t ω₁ * ∏ j : Fin p, Z (t j) ω₂) (postProbMeasure H k) := fun t ↦
              integrable_of_nonneg_le ((Finset.measurable_prod _ fun j _ ↦ hZ_meas _).const_mul _)
                (fun ω₂ ↦ mul_nonneg (hfI_nn t ω₁) (Finset.prod_nonneg fun _ _ ↦ hZ_nn _ _))
                (B := ((L : ℝ) ^ m') ^ p) fun ω₂ ↦ (mul_le_mul (hfI_le1 t ω₁) ((Finset.prod_le_prod₀
                  (fun _ _ ↦ hZ_nn _ _) fun j _ ↦ hZ_bdd (t j) ω₂).trans_eq (by simp))
                  (Finset.prod_nonneg fun _ _ ↦ hZ_nn _ _) zero_le_one).trans_eq (one_mul _)
            have h_each_term : ∀ t : Fin p → (Fin k → Fin L),
                ∫ ω₂, ∏ j : Fin p, Z (t j) ω₂ ∂(postProbMeasure H k) ≤ termBound t := by
              intro t; by_cases hconst : ∃ u₀ : Fin k → Fin L, ∀ j, t j = u₀
              · rcases hconst with ⟨u₀, hu₀⟩
                rw [show (fun ω₂ ↦ ∏ j : Fin p, Z (t j) ω₂) = fun ω₂ ↦ (degCount H a diam
                      (postShiftSample k ω₂ u₀) m' ((y - Tu ω₁ u₀) / a ^ k) : ℝ) ^ p from
                    funext fun ω₂ ↦ by simp [hu₀, Z],
                  integral_comp_measurePreserving (measurePreserving_postShiftSample H k u₀)
                    ((measurable_degCount H a diam m' _).pow_const p)]
                simp only [termBound, show ∃ u₀', ∀ j, t j = u₀' from ⟨u₀, hu₀⟩, ↓reduceIte]
                exact ihm m' hm'_lt _
              · let S_img : Finset (Fin k → Fin L) := Finset.univ.image t
                let cnt (u : Fin k → Fin L) : ℕ := (Finset.univ.filter fun j ↦ t j = u).card
                have hcnt_pos : ∀ u ∈ S_img, 1 ≤ cnt u := fun u hu ↦ by
                  rcases Finset.mem_image.1 hu with ⟨j, _, rfl⟩
                  exact Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
                have hsum_cnt : ∑ u ∈ S_img, cnt u = p := by
                  simp_rw [cnt, Finset.card_eq_sum_ones]
                  exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S_img) (g := t)
                    (fun j _ ↦ Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩) (fun _ ↦ 1)).trans
                    (by simp)
                have hS_ge : 2 ≤ S_img.card := by
                  by_contra hlt
                  obtain ⟨u₀, hu₀⟩ : S_img.Nonempty := ⟨t ⟨0, Nat.zero_lt_succ p'⟩,
                    Finset.mem_image.2 ⟨⟨0, Nat.zero_lt_succ p'⟩, Finset.mem_univ _, rfl⟩⟩
                  exact hconst ⟨u₀, fun j ↦ Finset.card_le_one.1 (Nat.lt_succ_iff.1 (not_le.1 hlt))
                    (t j) (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩) u₀ hu₀⟩
                have hcnt_lt : ∀ u ∈ S_img, cnt u < p := fun u hu ↦ by
                  obtain ⟨v, hv⟩ := Finset.card_pos.1
                    (by rw [Finset.card_erase_of_mem hu]; omega : 1 ≤ (S_img.erase u).card)
                  have hsum_ge : cnt u + cnt v ≤ ∑ w ∈ S_img, cnt w := by
                    rw [← Finset.add_sum_erase S_img cnt hu]
                    exact Nat.add_le_add_left (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv) _
                  linarith [hcnt_pos v (Finset.mem_erase.1 hv).2, hsum_cnt]
                have hprod_fib : ∀ ω₂, ∏ j : Fin p, Z (t j) ω₂ =
                    ∏ u : S_img, (Z u.1 ω₂) ^ (cnt u.1) := fun ω₂ ↦ by
                  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := S_img) (g := t)
                    (fun j _ ↦ Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)
                    (fun j ↦ Z (t j) ω₂), ← Finset.prod_coe_sort S_img]
                  exact Finset.prod_congr rfl fun u _ ↦ (Finset.prod_congr rfl
                    fun j hj ↦ by rw [(Finset.mem_filter.1 hj).2]).trans (by simp [cnt])
                have hind_sub : iIndepFun (fun (u : S_img) ω₂ ↦ (Z u.1 ω₂) ^ (cnt u.1))
                    (postProbMeasure H k) :=
                  ((iIndepFun_postShiftSample H k).precomp Subtype.coe_injective).comp
                    (fun u (ω' : SampleSpace L) ↦ (degCount H a diam ω' m'
                      ((y - Tu ω₁ u.1) / a ^ k) : ℝ) ^ (cnt u.1))
                    fun u ↦ (measurable_degCount H a diam m' _).pow_const _
                simp_rw [hprod_fib]
                rw [hind_sub.integral_fun_prod_eq_prod_integral fun u ↦
                  ((hZ_meas u.1).pow_const _).aestronglyMeasurable]
                simp only [termBound, hconst, ↓reduceIte]
                have hprod_le : ∏ u : S_img, ∫ ω₂, (Z u.1 ω₂) ^ (cnt u.1) ∂(postProbMeasure H k) ≤
                    ∏ _u : S_img, C_max :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (hZ_nn _ _) _)
                    fun u _ ↦ by
                      rw [integral_comp_measurePreserving
                        (measurePreserving_postShiftSample H k u.1)
                        ((measurable_degCount H a diam m' _).pow_const _)]
                      exact (hC_sub_bound (hcnt_lt u.1 u.2) m' _).trans (Finset.le_sup'
                        (f := fun q : Fin p ↦ C_sub q.1) (Finset.mem_univ ⟨_, hcnt_lt u.1 u.2⟩))
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe] at hprod_le
                exact hprod_le.trans (pow_le_pow_right₀ hC_max_ge (by
                  rw [← hsum_cnt]; simpa using Finset.sum_le_sum fun u hu ↦ hcnt_pos u hu))
            calc ∫ ω₂, g (joinSample k (ω₁, ω₂)) ∂(postProbMeasure H k)
                ≤ ∫ ω₂, (∑ u : Fin k → Fin L, I_A ω₁ u * Z u ω₂) ^ p ∂(postProbMeasure H k) :=
                  integral_mono_ae (integrable_of_nonneg_le
                    (hg_meas.comp ((measurable_joinSample k).comp measurable_prodMk_left))
                    (fun _ ↦ pow_nonneg (Nat.cast_nonneg _) p) (B := ((L : ℝ) ^ (k + m')) ^ p)
                    fun ω₂ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _)
                      (by exact_mod_cast degCount_le_pow H a diam _ (k + m') y) p) h_sum_int
                    (hgood.mono fun ω₂ hω₂ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _)
                      (degCount_add_le_sum H ha0 ha1 hr hdiam hB k m' ω₁ hω₂ y) p)
              _ = ∑ t : Fin p → (Fin k → Fin L), fI t ω₁ *
                    ∫ ω₂, ∏ j : Fin p, Z (t j) ω₂ ∂(postProbMeasure H k) := by
                  simp_rw [Fintype.sum_pow, Finset.prod_mul_distrib]
                  rw [integral_finsetSum _ fun t _ ↦ h_term_int t]
                  exact Finset.sum_congr rfl fun t _ ↦ integral_const_mul _ _
              _ ≤ ∑ t : Fin p → (Fin k → Fin L), fI t ω₁ * termBound t :=
                  Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (h_each_term t)
                    (hfI_nn t ω₁)
          let Φ (t : Fin p → (Fin k → Fin L)) : ℝ :=
            (∫ ω₁, fI t ω₁ ∂(preProbMeasure H k)) * termBound t
          have h_term_outer_int : ∀ t : Fin p → (Fin k → Fin L),
              Integrable (fun ω₁ ↦ fI t ω₁ * termBound t) (preProbMeasure H k) := fun t ↦
            (integrable_of_nonneg_le (Finset.measurable_prod _ fun j _ ↦ hI_meas (t j))
              (hfI_nn t) (B := (1 : ℝ)) (hfI_le1 t)).mul_const _
          have h_outer_mono : ∫ ω₁, (∫ ω₂, g (joinSample k (ω₁, ω₂)) ∂(postProbMeasure H k))
              ∂(preProbMeasure H k) ≤ ∑ t : Fin p → (Fin k → Fin L), Φ t :=
            (integral_mono hjoin_int.integral_prod_left
              (integrable_finsetSum _ fun t _ ↦ h_term_outer_int t) h_slice).trans_eq (by
              rw [integral_finsetSum _ fun t _ ↦ h_term_outer_int t]
              exact Finset.sum_congr rfl fun t _ ↦ integral_mul_const _ _)
          have h_const_prob : ∀ u₀ : Fin k → Fin L,
              ∫ ω₁, fI (fun _ ↦ u₀) ω₁ ∂(preProbMeasure H k) ≤
                M_φ * (a ^ k * (2 * B_H + diam)) := fun u₀ ↦ by
            let E_pre : Set (preWords L k → (Fin L → ℝ)) :=
              {ω₁ | Tu ω₁ u₀ ∈ Icc (y - a ^ k * B_H) (y + a ^ k * (B_H + diam))}
            have hE_meas : MeasurableSet E_pre := measurableSet_Icc.preimage
              ((H.measurable_TWord (List.ofFn u₀)).comp (measurable_preExtSample k))
            have hprod_ind : fI (fun _ ↦ u₀) = E_pre.indicator (fun _ ↦ (1 : ℝ)) := by
              ext ω₁; dsimp [fI]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              by_cases h : ω₁ ∈ E_pre
              · rw [Set.indicator_of_mem h]; dsimp only [I_A]
                split_ifs with h'; exacts [one_pow p, False.elim (h' h)]
              · rw [Set.indicator_of_notMem h]; dsimp only [I_A]
                split_ifs with h'; exacts [False.elim (h h'), zero_pow (Nat.succ_ne_zero p')]
            rw [hprod_ind, integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
            have hslab := preProbMeasure_TWord_mem_Icc_le H hM_pos.le hM hr (by omega : 1 ≤ k) u₀
              (y - a ^ k * B_H) (y + a ^ k * (B_H + diam))
            rwa [show y + a ^ k * (B_H + diam) - (y - a ^ k * B_H) = a ^ k * (2 * B_H + diam) by
              ring, max_eq_left (by positivity)] at hslab
          let constSet : Finset (Fin p → (Fin k → Fin L)) :=
            Finset.univ.filter fun t ↦ ∃ u₀ : Fin k → Fin L, ∀ j, t j = u₀
          have hconst_sum : ∑ t ∈ constSet, Φ t ≤ (1 / 2) * M_p := by
            have hcard_const : (constSet.card : ℝ) ≤ (L : ℝ) ^ k := by
              have hsub : constSet ⊆ Finset.univ.image (fun u₀ : Fin k → Fin L ↦
                  fun _ : Fin p ↦ u₀) := fun t ht ↦ by
                rcases (Finset.mem_filter.1 ht).2 with ⟨u₀, hu₀⟩
                exact Finset.mem_image.2 ⟨u₀, Finset.mem_univ _, funext fun j ↦ (hu₀ j).symm⟩
              exact_mod_cast ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (by simp)
            calc ∑ t ∈ constSet, Φ t
                ≤ ∑ _t ∈ constSet, (M_φ * (a ^ k * (2 * B_H + diam))) * M_p :=
                  Finset.sum_le_sum fun t ht ↦ by
                    rcases (Finset.mem_filter.1 ht).2 with ⟨u₀, hu₀⟩
                    have htb : termBound t = M_p := by
                      simp only [termBound, show ∃ u₀', ∀ j, t j = u₀' from ⟨u₀, hu₀⟩, ↓reduceIte]
                    have hfi : fI t = fI (fun _ ↦ u₀) :=
                      funext fun ω₁ ↦ Finset.prod_congr rfl fun j _ ↦ by dsimp; rw [hu₀ j]
                    dsimp [Φ]; rw [htb, hfi]
                    exact mul_le_mul_of_nonneg_right (h_const_prob u₀) (by linarith)
              _ ≤ (L : ℝ) ^ k * (M_φ * (a ^ k * (2 * B_H + diam))) * M_p := by
                  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hcard_const (by positivity)) (by linarith)
              _ = ((L : ℝ) * a) ^ k * (M_φ * (2 * B_H + diam)) * M_p := by rw [mul_pow]; ring
              _ ≤ (1 / 2) * M_p := mul_le_mul_of_nonneg_right hk_bound (by linarith)
          have hnonconst_sum : ∑ t ∈ constSetᶜ, Φ t ≤ C_nonconst := by
            have hcard_le : ((constSetᶜ : Finset _).card : ℝ) ≤ ((L ^ k : ℕ) : ℝ) ^ p := by
              exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_fin])
            calc ∑ t ∈ constSetᶜ, Φ t
                ≤ ∑ _t ∈ constSetᶜ, 1 * (C_max ^ p) := Finset.sum_le_sum fun t ht ↦ by
                  have hnt : ¬ ∃ u₀ : Fin k → Fin L, ∀ j, t j = u₀ := by simpa [constSet] using ht
                  dsimp [Φ]; rw [show termBound t = C_max ^ p by simp [termBound, hnt]]
                  have hI_int_le : ∫ ω₁, fI t ω₁ ∂(preProbMeasure H k) ≤ 1 :=
                    (integral_mono (integrable_of_nonneg_le
                      (Finset.measurable_prod _ fun j _ ↦ hI_meas (t j)) (hfI_nn t) (B := (1 : ℝ))
                      (hfI_le1 t)) (integrable_const _) (hfI_le1 t)).trans_eq (by simp)
                  exact mul_le_mul_of_nonneg_right hI_int_le (pow_nonneg (by linarith) p)
              _ ≤ C_nonconst := by
                  rw [Finset.sum_const, nsmul_eq_mul, one_mul]
                  exact mul_le_mul_of_nonneg_right hcard_le (pow_nonneg (by linarith) p)
          have h_C_le : C_nonconst ≤ M_p / 2 := by
            have := le_max_right (((L ^ k : ℕ) : ℝ) ^ p) (2 * C_nonconst); linarith
          calc ∫ ω₁, (∫ ω₂, g (joinSample k (ω₁, ω₂)) ∂(postProbMeasure H k))
                  ∂(preProbMeasure H k)
              ≤ ∑ t ∈ constSet, Φ t + ∑ t ∈ constSetᶜ, Φ t :=
                h_outer_mono.trans_eq (Finset.sum_add_sum_compl constSet _).symm
            _ ≤ (1 / 2) * M_p + C_nonconst := add_le_add hconst_sum hnonconst_sum
            _ ≤ M_p := by linarith

end DegreeMoments

/-! ### Part 2: Eigenvalue upper bound, pair branching sets, single-ray expectation, Lemma 34 -/

section PairBranching

/-- Upper bound on the Harris Perron–Frobenius eigenvalue: for any homogeneous RIFS `D` with
`0 < M`, `0 < a < 1`, `∀ k, D.r k = a`, `1 < D.simDim`, and `0 < ε < epsMain D a`,
`harrisEigenvalue hμ_pos hm ≤ (M : ℝ) * a`. -/
theorem harrisEigenvalue_le {M : ℕ} (D : RandomIFS M) (hM : 0 < M) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (_hr : ∀ i, D.r i = a) (_hdim : 1 < D.simDim) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < epsMain D a) :
    let _ : IsFiniteMeasure (typeMeasure a D.t D.θ ε) :=
      isFiniteMeasure_typeMeasure D hM ha0 ha1 hε0
    harrisEigenvalue
      (typeMeasure_univ_pos D hM ha0 ha1 hε0 (lt_trans hε (epsMain_lt_epsGeom D hM ha0 ha1)))
      (isHarrisKernel_typeKernel D hM ha0 ha1 hε0
        (lt_trans hε (epsMain_lt_epsGeom D hM ha0 ha1))) ≤ (M : ℝ) * a := by
  dsimp only
  let μ := typeMeasure a D.t D.θ ε; let m := typeKernel D a ε
  let _ : IsFiniteMeasure μ := isFiniteMeasure_typeMeasure D hM ha0 ha1 hε0
  have hε_geom : ε < epsGeom a D.t D.θ := lt_trans hε (epsMain_lt_epsGeom D hM ha0 ha1)
  have hμ_pos : 0 < μ Set.univ := typeMeasure_univ_pos D hM ha0 ha1 hε0 hε_geom
  have hm : IsHarrisKernel μ m := isHarrisKernel_typeKernel D hM ha0 ha1 hε0 hε_geom
  rw [harrisEigenvalue_def]
  obtain ⟨f, _, _, _, _, hf_meas, ⟨fMin, fMax, hfMin, hf_b⟩, hf_eig, _⟩ :=
    (harris_perron_frobenius hμ_pos hm.measurable hm.nonneg hm.bdd
      hm.exists_pos_iteratedKernel).choose_spec
  set ρ := (harris_perron_frobenius hμ_pos hm.measurable hm.nonneg hm.bdd
    hm.exists_pos_iteratedKernel).choose
  have hf_int : Integrable f μ := Integrable.of_bound hf_meas.aestronglyMeasurable fMax
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hfMin.le.trans (hf_b x).1)]; exact (hf_b x).2)
  have hf_int_pos : 0 < ∫ y, f y ∂μ := by
    have hV : 0 < μ.real Set.univ := ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top μ Set.univ)
    have hle := integral_mono (integrable_const fMin) hf_int fun y ↦ (hf_b y).1
    rw [integral_const, smul_eq_mul] at hle; exact lt_of_lt_of_le (mul_pos hV hfMin) hle
  have hpair := integral_mul_kernelOp hm.measurable hm.nonneg hm.bdd
    (h₁ := fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩ hf_int
  have hLHS : ∫ x, (1 : ℝ) * kernelOp μ m f x ∂μ = ρ * ∫ x, f x ∂μ := by
    simp_rw [one_mul, hf_eig, integral_const_mul]
  have hθ : ∀ i, 0 < D.θ i := fun i ↦ (D.isDensity i).θ_pos
  have hadj_le : ∀ y : typeSpace a D.t D.θ ε, kernelAdjointOp μ m (fun _ ↦ 1) y ≤ (M : ℝ) * a :=
    fun y ↦ by
    rw [kernelAdjointOp_apply]; dsimp only [m]; simp_rw [one_mul, typeKernel_def]
    rw [setIntegral_eq_integral_typeMeasure hM ha0 ha1 D.t hθ hε0 (fun x ↦ fullKernel D a x y.1)]
    have hint_full : Integrable (fun x ↦ fullKernel D a x y.1) volume := by
      rw [show (fun x ↦ fullKernel D a x y.1) = fun x ↦ ∑ i : Fin M, branchDensity D a i x y.1 from
        funext fun x ↦ fullKernel_def D a x y.1]
      exact integrable_finsetSum Finset.univ fun i _ ↦
        ((D.isDensity i).translate (a * y.1)).integrable.const_mul a
    calc ∫ x in typeSpace a D.t D.θ ε, fullKernel D a x y.1
        ≤ ∫ x in preTypeSpace a D.t D.θ, fullKernel D a x y.1 := setIntegral_mono_set
          hint_full.integrableOn (ae_of_all _ fun x ↦ fullKernel_nonneg D ha0.le x y.1)
          (Eventually.of_forall (typeSpace_subset_preTypeSpace a D.t D.θ ε))
      _ = (M : ℝ) * a := setIntegral_preTypeSpace_fullKernel D hM ha0 ha1
          (typeSpace_subset_preTypeSpace a D.t D.θ ε y.2)
  have hadj_int : Integrable (fun y ↦ kernelAdjointOp μ m (fun _ ↦ 1) y * f y) μ := by
    have hm_flip : Measurable (fun y ↦ kernelAdjointOp μ m (fun _ ↦ 1) y) := by
      simp_rw [kernelAdjointOp_apply, one_mul]
      exact (hm.measurable.stronglyMeasurable.integral_prod_left').measurable
    refine Integrable.of_bound (hm_flip.mul hf_meas).aestronglyMeasurable (((M : ℝ) * a) * fMax)
      (ae_of_all _ fun y ↦ ?_)
    have hadj_nn := kernelAdjointOp_nonneg (μ := μ) (fun x ↦ hm.nonneg x y) (fun _ ↦ zero_le_one)
    rw [Real.norm_of_nonneg (mul_nonneg hadj_nn (hfMin.le.trans (hf_b y).1))]
    exact mul_le_mul (hadj_le y) (hf_b y).2 (hfMin.le.trans (hf_b y).1) (by positivity)
  have hRHS : ∫ y, kernelAdjointOp μ m (fun _ ↦ 1) y * f y ∂μ ≤ ((M : ℝ) * a) * ∫ y, f y ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hadj_int (hf_int.const_mul _) fun y ↦
      mul_le_mul_of_nonneg_right (hadj_le y) (hfMin.le.trans (hf_b y).1)
  exact le_of_mul_le_mul_right ((hLHS.symm.trans hpair).symm ▸ hRHS) hf_int_pos

/-- Pairwise difference translation `T_{w₁}(ω₁) - T_{w₂}(ω₂)` on `SampleSpace L × SampleSpace L`. -/
def pairTWord {L : ℕ} (H : RandomIFS L) (p : SampleSpace L × SampleSpace L)
    (w₁ w₂ : List (Fin L)) : ℝ := H.TWord p.1 w₁ - H.TWord p.2 w₂

lemma pairTWord_def {L : ℕ} (H : RandomIFS L) (p : SampleSpace L × SampleSpace L)
    (w₁ w₂ : List (Fin L)) : pairTWord H p w₁ w₂ = H.TWord p.1 w₁ - H.TWord p.2 w₂ := rfl

lemma measurable_pairTWord {L : ℕ} (H : RandomIFS L) (w₁ w₂ : List (Fin L)) :
    Measurable fun p : SampleSpace L × SampleSpace L ↦ pairTWord H p w₁ w₂ :=
  ((H.measurable_TWord w₁).comp measurable_fst).sub ((H.measurable_TWord w₂).comp measurable_snd)

/-- Forward pair similarity `x ↦ a^|w₁| * x + pairTWord H p w₁ w₂`. -/
def pairIterMap {L : ℕ} (H : RandomIFS L) (a : ℝ) (p : SampleSpace L × SampleSpace L)
    (w₁ w₂ : List (Fin L)) (x : ℝ) : ℝ := a ^ w₁.length * x + pairTWord H p w₁ w₂

lemma pairIterMap_def {L : ℕ} (H : RandomIFS L) (a : ℝ) (p : SampleSpace L × SampleSpace L)
    (w₁ w₂ : List (Fin L)) (x : ℝ) :
    pairIterMap H a p w₁ w₂ x = a ^ w₁.length * x + pairTWord H p w₁ w₂ := rfl

/-- Inverse pair similarity `x ↦ (x - pairTWord H p w₁ w₂) / a^|w₁|`. -/
noncomputable def pairIterInvMap {L : ℕ} (H : RandomIFS L) (a : ℝ)
    (p : SampleSpace L × SampleSpace L) (w₁ w₂ : List (Fin L)) (x : ℝ) : ℝ :=
  (x - pairTWord H p w₁ w₂) / a ^ w₁.length

lemma pairIterInvMap_def {L : ℕ} (H : RandomIFS L) (a : ℝ)
    (p : SampleSpace L × SampleSpace L) (w₁ w₂ : List (Fin L)) (x : ℝ) :
    pairIterInvMap H a p w₁ w₂ x = (x - pairTWord H p w₁ w₂) / a ^ w₁.length := rfl

lemma pairIterMap_pairIterInvMap {L : ℕ} (H : RandomIFS L) {a : ℝ} (ha0 : 0 < a)
    (p : SampleSpace L × SampleSpace L) (w₁ w₂ : List (Fin L)) (x : ℝ) :
    pairIterMap H a p w₁ w₂ (pairIterInvMap H a p w₁ w₂ x) = x := by
  dsimp [pairIterMap, pairIterInvMap]; field_simp [(pow_pos ha0 w₁.length).ne']; ring

lemma pairIterInvMap_append {L : ℕ} (H : RandomIFS L) {a : ℝ} (ha0 : 0 < a)
    (hr : ∀ i, H.r i = a) (p : SampleSpace L × SampleSpace L)
    {u₁ u₂ v₁ v₂ : List (Fin L)} (hu : u₁.length = u₂.length) (x : ℝ) :
    pairIterInvMap H a p (u₁ ++ v₁) (u₂ ++ v₂) x =
      pairIterInvMap H a (shiftSample p.1 u₁, shiftSample p.2 u₂) v₁ v₂
        (pairIterInvMap H a p u₁ u₂ x) := by
  dsimp [pairIterInvMap, pairTWord]
  rw [H.TWord_append, H.TWord_append, rWord_homogeneous hr, rWord_homogeneous hr,
    List.length_append, pow_add]; simp_rw [hu]
  field_simp [(pow_pos ha0 u₂.length).ne', (pow_pos ha0 v₁.length).ne']; ring

lemma measurable_pairIterInvMap_prod {L : ℕ} (H : RandomIFS L) (a : ℝ) (w₁ w₂ : List (Fin L)) :
    Measurable fun q : (SampleSpace L × SampleSpace L) × ℝ ↦ pairIterInvMap H a q.1 w₁ w₂ q.2 :=
  (measurable_snd.sub ((measurable_pairTWord H w₁ w₂).comp measurable_fst)).div_const _

/-- Set of level-`n` word pairs landing in `A` under `pairIterInvMap`. -/
noncomputable def landingPairBranchSet {L : ℕ} (H : RandomIFS L) (a : ℝ)
    (p : SampleSpace L × SampleSpace L) (n : ℕ) (x : ℝ) (A : Set ℝ) :
    Finset ((Fin n → Fin L) × (Fin n → Fin L)) :=
  @Finset.filter ((Fin n → Fin L) × (Fin n → Fin L))
    (fun w ↦ pairIterInvMap H a p (List.ofFn w.1) (List.ofFn w.2) x ∈ A)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

lemma landingPairBranchSet_def {L : ℕ} (H : RandomIFS L) (a : ℝ)
    (p : SampleSpace L × SampleSpace L) (n : ℕ) (x : ℝ) (A : Set ℝ) :
    landingPairBranchSet H a p n x A = @Finset.filter ((Fin n → Fin L) × (Fin n → Fin L))
      (fun w ↦ pairIterInvMap H a p (List.ofFn w.1) (List.ofFn w.2) x ∈ A)
      (fun _ ↦ Classical.propDecidable _) Finset.univ := rfl

@[simp] lemma mem_landingPairBranchSet {L : ℕ} {H : RandomIFS L} {a : ℝ}
    {p : SampleSpace L × SampleSpace L} {n : ℕ} {x : ℝ} {A : Set ℝ}
    {w : (Fin n → Fin L) × (Fin n → Fin L)} :
    w ∈ landingPairBranchSet H a p n x A ↔
      pairIterInvMap H a p (List.ofFn w.1) (List.ofFn w.2) x ∈ A := by
  classical
  simp [landingPairBranchSet]

/-- Cardinality of `landingPairBranchSet`. -/
noncomputable def landingPairBranchCount {L : ℕ} (H : RandomIFS L) (a : ℝ)
    (p : SampleSpace L × SampleSpace L) (n : ℕ) (x : ℝ) (A : Set ℝ) : ℕ :=
  (landingPairBranchSet H a p n x A).card

lemma landingPairBranchCount_def {L : ℕ} (H : RandomIFS L) (a : ℝ)
    (p : SampleSpace L × SampleSpace L) (n : ℕ) (x : ℝ) (A : Set ℝ) :
    landingPairBranchCount H a p n x A = (landingPairBranchSet H a p n x A).card := rfl

lemma measurable_landingPairBranchCount_prod {L : ℕ} (H : RandomIFS L) (a : ℝ) (n : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable fun q : (SampleSpace L × SampleSpace L) × ℝ ↦
      landingPairBranchCount H a q.1 n q.2 A := by
  classical
  have hsum : (fun q : (SampleSpace L × SampleSpace L) × ℝ ↦
      landingPairBranchCount H a q.1 n q.2 A) = fun q ↦ ∑ w : (Fin n → Fin L) × (Fin n → Fin L),
        if pairIterInvMap H a q.1 (List.ofFn w.1) (List.ofFn w.2) q.2 ∈ A then 1 else 0 := by
    ext q; rw [landingPairBranchCount_def, landingPairBranchSet, Finset.card_filter]
  rw [hsum]; exact Finset.measurable_sum _ fun w _ ↦ Measurable.ite
    (hA.preimage (measurable_pairIterInvMap_prod H a (List.ofFn w.1) (List.ofFn w.2)))
    measurable_const measurable_const

/-- Set of level-`n` word pairs surviving in `T` along all strict nonempty prefixes and
landing in `A`. -/
noncomputable def survivingPairBranchSet {L : ℕ} (H : RandomIFS L) (a : ℝ)
    (p : SampleSpace L × SampleSpace L) (T : Set ℝ) (n : ℕ) (x : ℝ) (A : Set ℝ) :
    Finset ((Fin n → Fin L) × (Fin n → Fin L)) :=
  @Finset.filter ((Fin n → Fin L) × (Fin n → Fin L))
    (fun w ↦ (∀ k : ℕ, 1 ≤ k → ∀ (hk2 : k < n),
        pairIterInvMap H a p (wordPrefix w.1 k hk2.le) (wordPrefix w.2 k hk2.le) x ∈ T) ∧
      pairIterInvMap H a p (List.ofFn w.1) (List.ofFn w.2) x ∈ A)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

@[simp] lemma mem_survivingPairBranchSet {L : ℕ} {H : RandomIFS L} {a : ℝ}
    {p : SampleSpace L × SampleSpace L} {T : Set ℝ} {n : ℕ} {x : ℝ} {A : Set ℝ}
    {w : (Fin n → Fin L) × (Fin n → Fin L)} :
    w ∈ survivingPairBranchSet H a p T n x A ↔
      (∀ k : ℕ, 1 ≤ k → ∀ (hk2 : k < n),
        pairIterInvMap H a p (wordPrefix w.1 k hk2.le) (wordPrefix w.2 k hk2.le) x ∈ T) ∧
      pairIterInvMap H a p (List.ofFn w.1) (List.ofFn w.2) x ∈ A := by
  classical
  simp [survivingPairBranchSet]

/-- Cardinality of `survivingPairBranchSet`. -/
noncomputable def survivingPairBranchCount {L : ℕ} (H : RandomIFS L) (a : ℝ)
    (p : SampleSpace L × SampleSpace L) (T : Set ℝ) (n : ℕ) (x : ℝ) (A : Set ℝ) : ℕ :=
  (survivingPairBranchSet H a p T n x A).card

lemma survivingPairBranchCount_def {L : ℕ} (H : RandomIFS L) (a : ℝ)
    (p : SampleSpace L × SampleSpace L) (T : Set ℝ) (n : ℕ) (x : ℝ) (A : Set ℝ) :
    survivingPairBranchCount H a p T n x A = (survivingPairBranchSet H a p T n x A).card := rfl

lemma survivingPairBranchCount_le_pow {L : ℕ} (H : RandomIFS L) (a : ℝ)
    (p : SampleSpace L × SampleSpace L) (T : Set ℝ) (n : ℕ) (x : ℝ) (A : Set ℝ) :
    survivingPairBranchCount H a p T n x A ≤ L ^ (2 * n) := by
  rw [survivingPairBranchCount_def]
  exact (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_prod, ← pow_add, two_mul])

lemma measurable_survivingPairBranchCount_prod {L : ℕ} (H : RandomIFS L) (a : ℝ)
    {T : Set ℝ} (hT : MeasurableSet T) (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable fun q : (SampleSpace L × SampleSpace L) × ℝ ↦
      survivingPairBranchCount H a q.1 T n q.2 A := by
  classical
  let S (w : (Fin n → Fin L) × (Fin n → Fin L)) : Set ((SampleSpace L × SampleSpace L) × ℝ) :=
    (⋂ k : Fin n, ⋂ _ : 1 ≤ k.1, (fun q : (SampleSpace L × SampleSpace L) × ℝ ↦
      pairIterInvMap H a q.1 (wordPrefix w.1 k.1 k.2.le) (wordPrefix w.2 k.1 k.2.le) q.2) ⁻¹' T) ∩
    ((fun q : (SampleSpace L × SampleSpace L) × ℝ ↦
      pairIterInvMap H a q.1 (List.ofFn w.1) (List.ofFn w.2) q.2) ⁻¹' A)
  have hS : ∀ w, MeasurableSet (S w) := fun w ↦
    (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      hT.preimage (measurable_pairIterInvMap_prod H a _ _)).inter
      (hA.preimage (measurable_pairIterInvMap_prod H a _ _))
  have hsum : (fun q : (SampleSpace L × SampleSpace L) × ℝ ↦
      survivingPairBranchCount H a q.1 T n q.2 A) = fun q ↦
      ∑ w : (Fin n → Fin L) × (Fin n → Fin L), if q ∈ S w then 1 else 0 := by
    ext q; rw [survivingPairBranchCount_def, survivingPairBranchSet, Finset.card_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hiff : ((∀ k : ℕ, 1 ≤ k → ∀ (hk2 : k < n), pairIterInvMap H a q.1
        (wordPrefix w.1 k hk2.le) (wordPrefix w.2 k hk2.le) q.2 ∈ T) ∧
        pairIterInvMap H a q.1 (List.ofFn w.1) (List.ofFn w.2) q.2 ∈ A) ↔ q ∈ S w := by
      simp only [S, mem_inter_iff, mem_iInter, mem_preimage]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun k hk ↦ h1 k.1 hk k.2, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun k hk1 hk2 ↦ h1 ⟨k, hk2⟩ hk1, h2⟩⟩
    by_cases hq : q ∈ S w
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 hq)),
        ite_eq_left_of_eq_true _ _ (eq_true hq)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun hp ↦ hq (hiff.1 hp)),
        ite_eq_right_of_eq_false _ _ (eq_false hq)]
  rw [hsum]; exact Finset.measurable_sum _ fun w _ ↦
    Measurable.ite (hS w) measurable_const measurable_const

lemma measurable_survivingPairBranchCount {L : ℕ} (H : RandomIFS L) (a : ℝ)
    {T : Set ℝ} (hT : MeasurableSet T) (n : ℕ) (x : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable fun p : SampleSpace L × SampleSpace L ↦
      survivingPairBranchCount H a p T n x A :=
  (measurable_survivingPairBranchCount_prod H a hT n hA).comp
    (measurable_id.prodMk measurable_const)

private lemma sum_survivingPairBranchCount_le_landingPairBranchCount_add {L : ℕ} (H : RandomIFS L)
    {a : ℝ} (ha0 : 0 < a) (hr : ∀ i, H.r i = a) (p : SampleSpace L × SampleSpace L)
    (T : Set ℝ) {m r : ℕ} (x : ℝ) (A : Set ℝ)
    (M : Finset ((Fin m → Fin L) × (Fin m → Fin L))) :
    ∑ e ∈ M, survivingPairBranchCount H a (shiftSample p.1 (List.ofFn e.1),
        shiftSample p.2 (List.ofFn e.2)) T r
        (pairIterInvMap H a p (List.ofFn e.1) (List.ofFn e.2) x) A ≤
      landingPairBranchCount H a p (m + r) x A := by
  let S := M.sigma fun e ↦
    survivingPairBranchSet H a (shiftSample p.1 (List.ofFn e.1), shiftSample p.2 (List.ofFn e.2))
      T r (pairIterInvMap H a p (List.ofFn e.1) (List.ofFn e.2) x) A
  have hcard : S.card = ∑ e ∈ M, survivingPairBranchCount H a (shiftSample p.1 (List.ofFn e.1),
      shiftSample p.2 (List.ofFn e.2)) T r
      (pairIterInvMap H a p (List.ofFn e.1) (List.ofFn e.2) x) A := by
    simp [S, survivingPairBranchCount_def]
  rw [← hcard, landingPairBranchCount_def]
  refine Finset.card_le_card_of_injOn
    (fun q ↦ (concatFinMap q.1.1 q.2.1, concatFinMap q.1.2 q.2.2)) ?_ ?_
  · rintro ⟨e, j⟩ hq; simp only [Finset.mem_coe, Finset.mem_sigma, S] at hq
    change (concatFinMap e.1 j.1, concatFinMap e.2 j.2) ∈
      (landingPairBranchSet H a p (m + r) x A : Set _)
    rw [Finset.mem_coe, mem_landingPairBranchSet, ofFn_concatFinMap, ofFn_concatFinMap,
      pairIterInvMap_append H ha0 hr p (by simp)]
    exact (mem_survivingPairBranchSet.1 hq.2).2
  · rintro ⟨e₁, j₁⟩ _ ⟨e₂, j₂⟩ _ heq
    have h1 := Prod.ext_iff.1 (@concatFinMap_injective m r (Fin L)
      (e₁.1, j₁.1) (e₂.1, j₂.1) (congrArg Prod.fst heq))
    have h2 := Prod.ext_iff.1 (@concatFinMap_injective m r (Fin L)
      (e₁.2, j₁.2) (e₂.2, j₂.2) (congrArg Prod.snd heq))
    exact Sigma.ext (Prod.ext h1.1 h2.1) (heq_of_eq (Prod.ext h1.2 h2.2))

private lemma measurePreserving_zip_pi {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype ι] (μ : ι → Measure α) (ν : ι → Measure β)
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] :
    MeasurePreserving (fun p : (ι → α) × (ι → β) ↦ fun i : ι ↦ (p.1 i, p.2 i))
      ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi fun i ↦ (μ i).prod (ν i)) :=
  (measurePreserving_arrowProdEquivProdArrow α β ι μ ν).symm

private lemma tWord_wordPrefix_eq_sum {L m : ℕ} (H : RandomIFS L) {a : ℝ}
    (hr : ∀ i, H.r i = a) (ω : SampleSpace L) (w : Fin m → Fin L) {k : ℕ} (hk : k ≤ m) :
    H.TWord ω (wordPrefix w k hk) = ∑ j : Fin k, a ^ j.1 *
      ω (wordPrefix w j.1 (lt_of_lt_of_le j.2 hk).le) (w ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [wordPrefix_succ, H.TWord_append, rWord_homogeneous hr, wordPrefix_length,
      ih (Nat.le_of_succ_le hk), Fin.sum_univ_castSucc]
    congr 1; simp [RandomIFS.TWord_cons, RandomIFS.TWord_nil, shiftSample_def]

private lemma iIndepFun_ray {K m : ℕ} (M : RandomIFS K) (u : Fin m → Fin K) :
    iIndepFun (fun (j : Fin m) (ω : SampleSpace K) ↦
      ω (wordPrefix u j.1 j.2.le) (u j)) M.probMeasure := by
  have hinj : Function.Injective (fun j : Fin m ↦ wordPrefix u j.1 j.2.le) := fun _ _ heq ↦ by
    have hlen := congrArg List.length heq; simp only [wordPrefix_length] at hlen; exact Fin.ext hlen
  exact ((M.probMeasure_def ▸ iIndepFun_infinitePi (X := fun _ x ↦ x)
    (fun _ ↦ measurable_id)).precomp hinj).comp
    (fun j v ↦ v (u j)) fun j ↦ measurable_pi_apply (u j)

/-- Single-ray expectation equality between `survivingPairBranchCount` under `H.probMeasure.prod
H.probMeasure` and `survivingBranchCount` for `differenceRIFS H` under `D.probMeasure`. -/
theorem integral_survivingPairBranchCount_eq {L : ℕ} (H : RandomIFS L) (hL : 0 < L)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a)
    {ε : ℝ} (hε0 : 0 < ε) (_hε : ε < epsGeom a (differenceRIFS H ha0 ha1 hr).t
      (differenceRIFS H ha0 ha1 hr).θ)
    {A : Set ℝ} (hA_meas : MeasurableSet A)
    (_hA_sub : A ⊆ typeSpace a (differenceRIFS H ha0 ha1 hr).t
      (differenceRIFS H ha0 ha1 hr).θ ε)
    (x : typeSpace a (differenceRIFS H ha0 ha1 hr).t (differenceRIFS H ha0 ha1 hr).θ ε)
    (n : ℕ) :
    ∫ p, (survivingPairBranchCount H a p
      (typeSpace a (differenceRIFS H ha0 ha1 hr).t (differenceRIFS H ha0 ha1 hr).θ ε)
      (n + 1) x.1 A : ℝ) ∂(H.probMeasure.prod H.probMeasure) =
      ∫ ω, (survivingBranchCount (differenceRIFS H ha0 ha1 hr) ω
        (typeSpace a (differenceRIFS H ha0 ha1 hr).t (differenceRIFS H ha0 ha1 hr).θ ε)
        (n + 1) x.1 A : ℝ) ∂(differenceRIFS H ha0 ha1 hr).probMeasure := by
  classical
  let D := differenceRIFS H ha0 ha1 hr; let T := typeSpace a D.t D.θ ε; let m := n + 1
  have hT_meas := measurableSet_typeSpace (mul_pos hL hL) ha0 ha1 D.t
    (fun i ↦ (D.isDensity i).θ_pos) hε0
  let e : (Fin m → Fin L) × (Fin m → Fin L) ≃ (Fin m → Fin (L * L)) :=
    ⟨fun q k ↦ finProdFinEquiv (q.1 k, q.2 k),
     fun w ↦ (fun k ↦ (finProdFinEquiv.symm (w k)).1, fun k ↦ (finProdFinEquiv.symm (w k)).2),
     fun q ↦ Prod.ext (funext fun k ↦ by simp) (funext fun k ↦ by simp),
     fun w ↦ funext fun k ↦ finProdFinEquiv.apply_symm_apply (w k)⟩
  have hrD : ∀ i, D.r i = a := differenceRIFS_r H ha0 ha1 hr
  let detInv (z : Fin m → ℝ) (k : ℕ) (hk : k ≤ m) : ℝ :=
    (x.1 - ∑ j : Fin k, a ^ j.1 * z ⟨j.1, lt_of_lt_of_le j.2 hk⟩) / a ^ k
  have hdet_meas : ∀ k (hk : k ≤ m), Measurable fun z : Fin m → ℝ ↦ detInv z k hk := fun _ _ ↦ by
    dsimp [detInv]; fun_prop
  let S_det : Set (Fin m → ℝ) :=
    (⋂ k : Fin m, ⋂ _ : 1 ≤ k.1, (fun z ↦ detInv z k.1 k.2.le) ⁻¹' T) ∩
      ((fun z ↦ detInv z m le_rfl) ⁻¹' A)
  have hS_meas : MeasurableSet S_det :=
    (MeasurableSet.iInter fun k : Fin m ↦ MeasurableSet.iInter fun _ : 1 ≤ k.1 ↦
      hT_meas.preimage (hdet_meas k.1 k.2.le)).inter (hA_meas.preimage (hdet_meas m le_rfl))
  let F : (Fin m → ℝ) → ℝ := S_det.indicator fun _ ↦ 1
  have hF_meas : Measurable F := measurable_const.indicator hS_meas
  have hF_bdd : ∀ z, ‖F z‖ ≤ (1 : ℝ) := fun z ↦ by dsimp [F]; by_cases hz : z ∈ S_det <;> simp [hz]
  have h_Sdet_eq : ∀ (g : ∀ k, k ≤ m → ℝ) (ξ : Fin m → ℝ)
      [Decidable ((∀ k : ℕ, 1 ≤ k → ∀ hk2 : k < m, g k hk2.le ∈ T) ∧ g m le_rfl ∈ A)],
      (∀ k (hk : k ≤ m), g k hk = detInv ξ k hk) →
      ((if (∀ k : ℕ, 1 ≤ k → ∀ hk2 : k < m, g k hk2.le ∈ T) ∧ g m le_rfl ∈ A
        then (1 : ℕ) else (0 : ℕ) : ℕ) : ℝ) = F ξ := by
    intro g ξ _ hg
    have hiff : ((∀ k : ℕ, 1 ≤ k → ∀ hk2 : k < m, g k hk2.le ∈ T) ∧ g m le_rfl ∈ A) ↔
        ξ ∈ S_det := by
      simp only [S_det, mem_inter_iff, mem_iInter, mem_preimage, ← hg m le_rfl]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun k hk1 ↦ (hg k.1 k.2.le) ▸ h1 k.1 hk1 k.2, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun k hk1 hk2 ↦ (hg k hk2.le).symm ▸ h1 ⟨k, hk2⟩ hk1, h2⟩⟩
    dsimp [F]; by_cases h : ξ ∈ S_det
    · rw [Set.indicator_of_mem h, ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 h)), Nat.cast_one]
    · rw [Set.indicator_of_notMem h, ite_eq_right_of_eq_false _ _ (eq_false fun hp ↦ h (hiff.1 hp)),
        Nat.cast_zero]
  have hpair_sum : ∀ p : SampleSpace L × SampleSpace L,
      (survivingPairBranchCount H a p T m x.1 A : ℝ) = ∑ w : Fin m → Fin (L * L),
        F (fun j : Fin m ↦ let w₁ := (e.symm w).1; let w₂ := (e.symm w).2
          p.1 (wordPrefix w₁ j.1 j.2.le) (w₁ j) - p.2 (wordPrefix w₂ j.1 j.2.le) (w₂ j)) := by
    intro p; rw [survivingPairBranchCount_def, survivingPairBranchSet, Finset.card_filter,
      Nat.cast_sum]
    refine Fintype.sum_equiv e _ _ fun q ↦ ?_
    let ξ (j : Fin m) : ℝ :=
      p.1 (wordPrefix q.1 j.1 j.2.le) (q.1 j) - p.2 (wordPrefix q.2 j.1 j.2.le) (q.2 j)
    have hw₁ : (e.symm (e q)).1 = q.1 := congrArg Prod.fst (e.left_inv q)
    have hw₂ : (e.symm (e q)).2 = q.2 := congrArg Prod.snd (e.left_inv q)
    simp only [hw₁, hw₂]
    have hmain := h_Sdet_eq (fun k hk ↦ pairIterInvMap H a p (wordPrefix q.1 k hk)
      (wordPrefix q.2 k hk) x.1) ξ (fun k hk ↦ by
        simp only [pairIterInvMap, pairTWord, wordPrefix_length, detInv,
          tWord_wordPrefix_eq_sum H hr p.1 q.1 hk, tWord_wordPrefix_eq_sum H hr p.2 q.2 hk,
          ← Finset.sum_sub_distrib, ← mul_sub]; rfl)
    simp_rw [wordPrefix_self] at hmain; convert hmain
    exact congrArg (fun d ↦ @ite ℕ _ d 1 0) (Subsingleton.elim _ _)
  have hD_sum : ∀ ω : SampleSpace (L * L),
      (survivingBranchCount D ω T m x.1 A : ℝ) = ∑ w : Fin m → Fin (L * L),
        F (fun j : Fin m ↦ ω (wordPrefix w j.1 j.2.le) (w j)) := by
    intro ω
    rw [survivingBranchCount_def, Finset.card_eq_sum_ones,
      ← Finset.univ_inter (survivingBranchSet D ω T m x.1 A),
      ← Finset.sum_ite_mem Finset.univ _ fun _ ↦ (1 : ℕ), Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp_rw [mem_survivingBranchSet]
    let ξ (j : Fin m) : ℝ := ω (wordPrefix w j.1 j.2.le) (w j)
    have hmain := h_Sdet_eq (fun k hk ↦ iterInvMap D ω (wordPrefix w k hk) x.1) ξ (fun k hk ↦ by
      rw [iterInvMap_homogeneous hrD, wordPrefix_length, tWord_wordPrefix_eq_sum D hrD ω w hk])
    simp_rw [wordPrefix_self] at hmain; convert hmain
    exact congrArg (fun d ↦ @ite ℕ _ d 1 0) (Subsingleton.elim _ _)
  have hmap_word : ∀ {K : ℕ} (M : RandomIFS K) (u : Fin m → Fin K),
      M.probMeasure.map (fun ω j ↦ ω (wordPrefix u j.1 j.2.le) (u j)) =
        Measure.pi fun j : Fin m ↦ M.law.map (fun v ↦ v (u j)) := fun {K} M u ↦ by
    refine ((iIndepFun_iff_map_fun_eq_pi_map fun j ↦ ((measurable_pi_apply (u j)).comp
      (measurable_pi_apply (wordPrefix u j.1 j.2.le))).aemeasurable).1
      (iIndepFun_ray M u)).trans ?_
    congr 1; funext j
    change M.probMeasure.map ((fun v : Fin K → ℝ ↦ v (u j)) ∘
      (fun ω : SampleSpace K ↦ ω (wordPrefix u j.1 j.2.le))) = _
    rw [← Measure.map_map (measurable_pi_apply (u j)) (measurable_pi_apply _),
      M.probMeasure_def, Measure.infinitePi_map_eval]
  have hterm : ∀ w : Fin m → Fin (L * L),
      ∫ p : SampleSpace L × SampleSpace L, F (fun j : Fin m ↦
        p.1 (wordPrefix (e.symm w).1 j.1 j.2.le) ((e.symm w).1 j) -
        p.2 (wordPrefix (e.symm w).2 j.1 j.2.le) ((e.symm w).2 j))
        ∂(H.probMeasure.prod H.probMeasure) =
      ∫ ω : SampleSpace (L * L), F (fun j : Fin m ↦ ω (wordPrefix w j.1 j.2.le) (w j))
        ∂D.probMeasure := fun w ↦ by
    let w₁ := (e.symm w).1; let w₂ := (e.symm w).2
    let Y₁ (ω₁ : SampleSpace L) (j : Fin m) : ℝ := ω₁ (wordPrefix w₁ j.1 j.2.le) (w₁ j)
    let Y₂ (ω₂ : SampleSpace L) (j : Fin m) : ℝ := ω₂ (wordPrefix w₂ j.1 j.2.le) (w₂ j)
    let ξD (ω : SampleSpace (L * L)) (j : Fin m) : ℝ := ω (wordPrefix w j.1 j.2.le) (w j)
    let zip : (Fin m → ℝ) × (Fin m → ℝ) → (Fin m → ℝ × ℝ) := fun q j ↦ (q.1 j, q.2 j)
    let subPi : (Fin m → ℝ × ℝ) → (Fin m → ℝ) := fun q j ↦ (q j).1 - (q j).2
    have hmap_pair : (H.probMeasure.prod H.probMeasure).map (fun p j ↦ Y₁ p.1 j - Y₂ p.2 j) =
        D.probMeasure.map ξD := by
      change (H.probMeasure.prod H.probMeasure).map (subPi ∘ (zip ∘ Prod.map Y₁ Y₂)) = _
      rw [← Measure.map_map (by fun_prop : Measurable subPi)
          ((by fun_prop : Measurable zip).comp ((by fun_prop : Measurable Y₁).prodMap
            (by fun_prop : Measurable Y₂))),
        ← Measure.map_map (by fun_prop : Measurable zip)
          ((by fun_prop : Measurable Y₁).prodMap (by fun_prop : Measurable Y₂)),
        ← Measure.map_prod_map _ _ (by fun_prop : Measurable Y₁) (by fun_prop : Measurable Y₂),
        hmap_word H w₁, hmap_word H w₂, (measurePreserving_zip_pi _ _).map_eq,
        show subPi = fun q j ↦ (fun p : ℝ × ℝ ↦ p.1 - p.2) (q j) from rfl,
        Measure.pi_map_pi (f := fun _ (p : ℝ × ℝ) ↦ p.1 - p.2) (fun _ ↦ by fun_prop),
        hmap_word D w]
      congr 1; funext j
      rw [Measure.map_prod_map _ _ (measurable_pi_apply (w₁ j)) (measurable_pi_apply (w₂ j)),
        Measure.map_map (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 - p.2)
          ((measurable_pi_apply (w₁ j)).prodMap (measurable_pi_apply (w₂ j)))]
      have hpair_m : Measurable (fun (q : (Fin L → ℝ) × (Fin L → ℝ)) (k : Fin (L * L)) ↦
          let p := finProdFinEquiv.symm k; q.1 p.1 - q.2 p.2) :=
        measurable_pi_iff.2 fun _ ↦ by fun_prop
      change (H.law.prod H.law).map (fun q ↦ q.1 (w₁ j) - q.2 (w₂ j)) =
        ((H.law.prod H.law).map _).map (fun v : Fin (L * L) → ℝ ↦ v (w j))
      rw [Measure.map_map (measurable_pi_apply (w j)) hpair_m]; rfl
    have hm1 : Measurable (fun p : SampleSpace L × SampleSpace L ↦ fun j : Fin m ↦
        Y₁ p.1 j - Y₂ p.2 j) := by fun_prop
    exact (integral_map hm1.aemeasurable hF_meas.aestronglyMeasurable).symm.trans (by
      rw [hmap_pair]; exact integral_map (by fun_prop : Measurable ξD).aemeasurable
        hF_meas.aestronglyMeasurable)
  change ∫ p, (survivingPairBranchCount H a p T m x.1 A : ℝ) ∂(H.probMeasure.prod H.probMeasure) =
    ∫ ω, (survivingBranchCount D ω T m x.1 A : ℝ) ∂D.probMeasure
  simp_rw [hpair_sum, hD_sum]
  have hint_pair : ∀ w : Fin m → Fin (L * L), Integrable (fun p : SampleSpace L × SampleSpace L ↦
      F (fun j : Fin m ↦ let w₁ := (e.symm w).1; let w₂ := (e.symm w).2
        p.1 (wordPrefix w₁ j.1 j.2.le) (w₁ j) - p.2 (wordPrefix w₂ j.1 j.2.le) (w₂ j)))
      (H.probMeasure.prod H.probMeasure) := fun w ↦
    Integrable.of_bound
      (hF_meas.comp (measurable_pi_iff.2 fun _ ↦ by fun_prop)).aestronglyMeasurable
      1 (ae_of_all _ fun _ ↦ hF_bdd _)
  have hint_D : ∀ w : Fin m → Fin (L * L), Integrable (fun ω : SampleSpace (L * L) ↦
      F (fun j : Fin m ↦ ω (wordPrefix w j.1 j.2.le) (w j))) D.probMeasure := fun w ↦
    Integrable.of_bound
      (hF_meas.comp (measurable_pi_iff.2 fun _ ↦ by fun_prop)).aestronglyMeasurable
      1 (ae_of_all _ fun _ ↦ hF_bdd _)
  rw [integral_finsetSum _ (fun w _ ↦ hint_pair w), integral_finsetSum _ (fun w _ ↦ hint_D w)]
  exact Finset.sum_congr rfl fun w _ ↦ hterm w

/-- Samples whose prefix translations of word length `< m` all lie in their support intervals. -/
def goodPreSampleSet {L : ℕ} (H : RandomIFS L) (m : ℕ) : Set (SampleSpace L) :=
  {ω | ∀ u : List (Fin L), u.length < m → ∀ i : Fin L, ω u i ∈ Ioo (H.t i - H.θ i) (H.t i + H.θ i)}

lemma goodPreSampleSet_def {L : ℕ} (H : RandomIFS L) (m : ℕ) :
    goodPreSampleSet H m = {ω | ∀ u : List (Fin L), u.length < m → ∀ i : Fin L,
      ω u i ∈ Ioo (H.t i - H.θ i) (H.t i + H.θ i)} := rfl

@[simp] lemma mem_goodPreSampleSet {L : ℕ} {H : RandomIFS L} {m : ℕ} {ω : SampleSpace L} :
    ω ∈ goodPreSampleSet H m ↔
      ∀ u : List (Fin L), u.length < m → ∀ i : Fin L,
        ω u i ∈ Ioo (H.t i - H.θ i) (H.t i + H.θ i) := Iff.rfl

lemma measurableSet_goodPreSampleSet {L : ℕ} (H : RandomIFS L) (m : ℕ) :
    MeasurableSet (goodPreSampleSet H m) := by
  rw [show goodPreSampleSet H m = ⋂ u : preWords L m, ⋂ i : Fin L,
      (fun ω : SampleSpace L ↦ ω u.1 i) ⁻¹' Ioo (H.t i - H.θ i) (H.t i + H.θ i) by
    ext ω; simp only [goodPreSampleSet, mem_iInter, mem_preimage, mem_ofPred_eq, Subtype.forall,
      preWords_def]]
  exact MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun i ↦
    measurableSet_Ioo.preimage ((measurable_pi_apply i).comp (measurable_pi_apply u.1))

lemma goodSampleSet_subset_goodPreSampleSet {L : ℕ} (H : RandomIFS L) (m : ℕ) :
    H.goodSampleSet ⊆ goodPreSampleSet H m := fun _ω hω u _ i ↦ hω u i

lemma abs_TWord_le_of_mem_goodPreSampleSet {L : ℕ} (H : RandomIFS L) {B_H : ℝ}
    (hB : ∀ ω ∈ H.goodSampleSet, ∀ w : List (Fin L), |H.TWord ω w| ≤ B_H)
    {m : ℕ} {ω : SampleSpace L} (hω : ω ∈ goodPreSampleSet H m)
    {w : List (Fin L)} (hw : w.length ≤ m) : |H.TWord ω w| ≤ B_H := by
  let ω' : SampleSpace L := fun u i ↦ if u.length < m then ω u i else H.t i
  have hω' : ω' ∈ H.goodSampleSet := fun u i ↦ by
    dsimp [ω']; split_ifs with hu
    · exact hω u hu i
    · have hθ := (H.isDensity i).θ_pos; exact ⟨by linarith, by linarith⟩
  have heq : H.TWord ω w = H.TWord ω' w := tWord_eq_of_strictPrefixes H w fun p _ hp ↦ by
    ext i; dsimp [ω']; simp only [lt_of_lt_of_le hp hw, ↓reduceIte]
  rw [heq]; exact hB ω' hω' w

lemma pairIterMap_mapsTo_preTypeSpace {L : ℕ} (H : RandomIFS L) (hL : 0 < L)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a) :
    ∀ {m : ℕ} {p : SampleSpace L × SampleSpace L},
      p.1 ∈ goodPreSampleSet H m → p.2 ∈ goodPreSampleSet H m →
      ∀ w₁ w₂ : Fin m → Fin L,
        MapsTo (pairIterMap H a p (List.ofFn w₁) (List.ofFn w₂))
          (preTypeSpace a (differenceRIFS H ha0 ha1 hr).t (differenceRIFS H ha0 ha1 hr).θ)
          (preTypeSpace a (differenceRIFS H ha0 ha1 hr).t (differenceRIFS H ha0 ha1 hr).θ)
  | 0, _, _, _, _, _, _, hx => by simpa [pairIterMap, pairTWord] using hx
  | m + 1, p, hp₁, hp₂, w₁, w₂, x, hx => by
    let D := differenceRIFS H ha0 ha1 hr
    have hy := pairIterMap_mapsTo_preTypeSpace H hL ha0 ha1 hr
      (p := (shiftSample p.1 [w₁ 0], shiftSample p.2 [w₂ 0]))
      (fun u hu i ↦ hp₁ (w₁ 0 :: u) (by simpa using hu) i)
      (fun u hu i ↦ hp₂ (w₂ 0 :: u) (by simpa using hu) i) (Fin.tail w₁) (Fin.tail w₂) hx
    have hstep : pairIterMap H a p (List.ofFn w₁) (List.ofFn w₂) x =
        a * pairIterMap H a (shiftSample p.1 [w₁ 0], shiftSample p.2 [w₂ 0])
          (List.ofFn (Fin.tail w₁)) (List.ofFn (Fin.tail w₂)) x +
          (p.1 [] (w₁ 0) - p.2 [] (w₂ 0)) := by
      simp only [pairIterMap, pairTWord, List.ofFn_succ, List.length_cons, List.length_ofFn,
        RandomIFS.TWord_cons, hr]
      change _ = a * (a ^ m * x + (H.TWord (shiftSample p.1 [w₁ 0])
        (List.ofFn (fun i ↦ w₁ i.succ)) -
        H.TWord (shiftSample p.2 [w₂ 0]) (List.ofFn (fun i ↦ w₂ i.succ)))) + _
      ring
    rw [hstep]
    have h1 := hp₁ [] (by simp) (w₁ 0); have h2 := hp₂ [] (by simp) (w₂ 0)
    let k := finProdFinEquiv (w₁ 0, w₂ 0)
    have hdiff : p.1 [] (w₁ 0) - p.2 [] (w₂ 0) ∈ Ioo (D.t k - D.θ k) (D.t k + D.θ k) := by
      simp only [D, differenceRIFS_t, differenceRIFS_θ, k, finProdFinEquiv.symm_apply_apply,
        mem_Ioo]
      exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    exact Ioo_subset_preTypeSpace_of_mem (mul_pos hL hL) ha0 ha1 D.t
      (fun i ↦ (D.isDensity i).θ_pos) hy k ⟨by linarith [hdiff.1], by linarith [hdiff.2]⟩

private lemma volume_real_typeSpace_pos {M : ℕ} (hM : 0 < M) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : Fin M → ℝ) {θ : Fin M → ℝ} (hθ : ∀ i, 0 < θ i) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < epsGeom a t θ) : 0 < volume.real (typeSpace a t θ δ) := by
  let i₀ : Fin (preTypeCompCount a t θ) := ⟨0, preTypeCompCount_pos hM ha0 ha1 t hθ⟩
  have hcomp := compLeft_add_eps_lt_compRight_sub_eps hM ha0 ha1 t hθ hδ0 hδ i₀
  have hsub : Icc (compLeft a t θ i₀ + δ) (compRight a t θ i₀ - δ) ⊆ typeSpace a t θ δ := by
    rw [typeSpace_eq_iUnion_Icc hM ha0 ha1 t hθ hδ0]; exact fun _ hx ↦ mem_iUnion.2 ⟨i₀, hx⟩
  have hvol_lt : volume (typeSpace a t θ δ) < ⊤ := (measure_mono ((typeSpace_subset_preTypeSpace a t
    θ δ).trans (preTypeSpace_subset_Ioo_tilde hM ha0 ha1 t hθ))).trans_lt
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  exact ENNReal.toReal_pos (lt_of_lt_of_le (by rw [Real.volume_Icc, ENNReal.ofReal_pos]; linarith)
    (measure_mono hsub)).ne' hvol_lt.ne

/-- Pairwise Lemma 34: on `goodPreSampleSet H n`, there exists `x ∈ T_D(0)`
with at least `c₀ * ρ_D^n` branches landing in `W_D`, where `c₀ = vol(W_D) / (2 * vol(T_D(0)))`. -/
theorem pair_lemma_34 {L : ℕ} (H : RandomIFS L) (hL : 0 < L) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hr : ∀ i, H.r i = a) {ε η : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η)
    (hεη : ε + η < epsMain (differenceRIFS H ha0 ha1 hr) a)
    (hdim : 1 < (differenceRIFS H ha0 ha1 hr).simDim) {n : ℕ} {p : SampleSpace L × SampleSpace L}
    (hp₁ : p.1 ∈ goodPreSampleSet H n) (hp₂ : p.2 ∈ goodPreSampleSet H n) :
    let D := differenceRIFS H ha0 ha1 hr
    let T₀ := preTypeSpace a D.t D.θ
    let W := typeSpace a D.t D.θ (ε + η)
    let _ : IsFiniteMeasure (typeMeasure a D.t D.θ ε) :=
      isFiniteMeasure_typeMeasure D (mul_pos hL hL) ha0 ha1 hε0
    let hε_lt : ε < epsMain D a := lt_trans (by linarith) hεη
    let hμ_pos := typeMeasure_univ_pos D (mul_pos hL hL) ha0 ha1 hε0
      (lt_trans hε_lt (epsMain_lt_epsGeom D (mul_pos hL hL) ha0 ha1))
    let hm := isHarrisKernel_typeKernel D (mul_pos hL hL) ha0 ha1 hε0
      (lt_trans hε_lt (epsMain_lt_epsGeom D (mul_pos hL hL) ha0 ha1))
    ∃ x ∈ T₀,
      (volume.real W / (2 * volume.real T₀)) * (harrisEigenvalue hμ_pos hm) ^ n ≤
        (landingPairBranchCount H a p n x W : ℝ) := by
  dsimp only
  let D := differenceRIFS H ha0 ha1 hr
  let T₀ := preTypeSpace a D.t D.θ; let W := typeSpace a D.t D.θ (ε + η)
  have hDL : 0 < L * L := mul_pos hL hL
  have hθD : ∀ i, 0 < D.θ i := fun i ↦ (D.isDensity i).θ_pos
  have hεη_geom : ε + η < epsGeom a D.t D.θ := lt_trans hεη (epsMain_lt_epsGeom D hDL ha0 ha1)
  have hT₀_open : IsOpen T₀ := isOpen_preTypeSpace hDL ha0 ha1 D.t hθD
  have hT₀_vol_lt : volume T₀ < ⊤ := (measure_mono (preTypeSpace_subset_Ioo_tilde hDL ha0 ha1
    D.t hθD)).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have hW_meas : MeasurableSet W := measurableSet_typeSpace hDL ha0 ha1 D.t hθD (add_pos hε0 hη0)
  have hW_vol_pos : 0 < volume.real W :=
    volume_real_typeSpace_pos hDL ha0 ha1 D.t hθD (add_pos hε0 hη0) hεη_geom
  have hT₀_vol_pos : 0 < volume.real T₀ := ENNReal.toReal_pos (lt_of_lt_of_le
    (ENNReal.toReal_pos_iff.1 hW_vol_pos).1
    (measure_mono (typeSpace_subset_preTypeSpace a D.t D.θ (ε + η)))).ne' hT₀_vol_lt.ne
  have hW_int : Integrable (W.indicator fun _ ↦ (1 : ℝ)) volume := ((integrableOn_const
    hT₀_vol_lt.ne).mono_set (typeSpace_subset_preTypeSpace a D.t D.θ (ε + η))).integrable_indicator
    hW_meas
  have hterm : ∀ w : (Fin n → Fin L) × (Fin n → Fin L), ∫ x in T₀, W.indicator (fun _ ↦ (1 : ℝ))
      (pairIterInvMap H a p (List.ofFn w.1) (List.ofFn w.2) x) = a ^ n * volume.real W := fun w ↦ by
    have hzero : ∀ x ∈ T₀ᶜ, W.indicator (fun _ ↦ (1 : ℝ))
        (pairIterInvMap H a p (List.ofFn w.1) (List.ofFn w.2) x) = 0 := fun x hx ↦
      Set.indicator_of_notMem (fun hmem ↦ hx (by
        rw [← pairIterMap_pairIterInvMap H ha0 p (List.ofFn w.1) (List.ofFn w.2) x]
        exact pairIterMap_mapsTo_preTypeSpace H hL ha0 ha1 hr hp₁ hp₂ w.1 w.2
          (typeSpace_subset_preTypeSpace a D.t D.θ (ε + η) hmem))) _
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    simp only [pairIterInvMap, List.length_ofFn]
    rw [integral_sub_right_eq_self (fun u ↦ W.indicator (fun _ ↦ (1 : ℝ)) (u / a ^ n)),
      Measure.integral_comp_div, abs_of_pos (pow_pos ha0 n), smul_eq_mul,
      integral_indicator hW_meas, setIntegral_const, smul_eq_mul, mul_one]
  have hcount_eq : ∫ x in T₀, (landingPairBranchCount H a p n x W : ℝ) =
      ((L * L : ℕ) * a) ^ n * volume.real W := by
    have hsum_fn : (fun x : ℝ ↦ (landingPairBranchCount H a p n x W : ℝ)) = fun x ↦
        ∑ w : (Fin n → Fin L) × (Fin n → Fin L), W.indicator (fun _ ↦ (1 : ℝ))
          (pairIterInvMap H a p (List.ofFn w.1) (List.ofFn w.2) x) := by
      ext x; rw [landingPairBranchCount_def, landingPairBranchSet, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by
        by_cases h : pairIterInvMap H a p (List.ofFn w.1) (List.ofFn w.2) x ∈ W <;> simp [h]
    rw [hsum_fn, integral_finsetSum _ fun w _ ↦ by
      refine Integrable.integrableOn ?_; simp only [pairIterInvMap, List.length_ofFn]
      exact (hW_int.comp_div (pow_pos ha0 n).ne').comp_sub_right _]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, mul_pow]; ring
  let _ : IsFiniteMeasure (typeMeasure a D.t D.θ ε) := isFiniteMeasure_typeMeasure D hDL ha0 ha1 hε0
  have hε_lt : ε < epsMain D a := lt_trans (by linarith) hεη
  have hρ_le := harrisEigenvalue_le D hDL ha0 ha1 (differenceRIFS_r H ha0 ha1 hr) hdim hε0 hε_lt
  have hρ_gt := one_lt_harrisEigenvalue D hDL ha0 ha1 (differenceRIFS_r H ha0 ha1 hr) hdim hε0 hε_lt
  let hμ_pos := typeMeasure_univ_pos D hDL ha0 ha1 hε0
    (lt_trans hε_lt (epsMain_lt_epsGeom D hDL ha0 ha1))
  let hm := isHarrisKernel_typeKernel D hDL ha0 ha1 hε0
    (lt_trans hε_lt (epsMain_lt_epsGeom D hDL ha0 ha1))
  let ρ := harrisEigenvalue hμ_pos hm
  by_contra hnone; push Not at hnone
  have hint_count : IntegrableOn (fun x ↦ (landingPairBranchCount H a p n x W : ℝ)) T₀ volume :=
    IntegrableOn.of_bound hT₀_vol_lt
      (Measurable.aestronglyMeasurable ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
        ((measurable_landingPairBranchCount_prod H a n hW_meas).comp
          (measurable_const.prodMk measurable_id)))) (L ^ (2 * n) : ℝ)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _), landingPairBranchCount_def]
        exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_prod, ← pow_add,
          two_mul]))
  have hle := setIntegral_mono_on hint_count (integrableOn_const hT₀_vol_lt.ne)
    hT₀_open.measurableSet fun x hx ↦ (hnone x hx).le
  rw [setIntegral_const, smul_eq_mul, hcount_eq] at hle
  change ((L * L : ℕ) * a) ^ n * volume.real W ≤
    volume.real T₀ * (volume.real W / (2 * volume.real T₀) * ρ ^ n) at hle
  rw [show volume.real T₀ * (volume.real W / (2 * volume.real T₀) * ρ ^ n) =
    volume.real W * ρ ^ n / 2 by field_simp [hT₀_vol_pos.ne']] at hle
  have hpow_le : ρ ^ n ≤ ((L * L : ℕ) * a) ^ n :=
    pow_le_pow_left₀ (zero_lt_one.trans hρ_gt).le (by exact_mod_cast hρ_le) n
  have hpos_prod := mul_pos (pow_pos (zero_lt_one.trans hρ_gt) n) hW_vol_pos
  linarith [mul_le_mul_of_nonneg_right hpow_le hW_vol_pos.le]

end PairBranching

/-! ### Part 3: Greedy bipartite matching, covering nets, and attractor compactness -/

section BipartiteMatching

/-- Greedy bipartite matching: if `E ⊆ α × β` has left and right fibers of cardinality at most `K`
(`1 ≤ K`), there exists `M ⊆ E` with pairwise disjoint coordinates and `E.card ≤ 2 * K * M.card`. -/
theorem exists_greedy_bipartite_matching {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) {K : ℕ} (_hK : 1 ≤ K)
    (hleft : ∀ a : α, (E.filter fun e ↦ e.1 = a).card ≤ K)
    (hright : ∀ b : β, (E.filter fun e ↦ e.2 = b).card ≤ K) :
    ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      E.card ≤ 2 * K * M.card := by
  induction hcard : E.card using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases hE : E = ∅
    · subst hE; exact ⟨∅, Finset.Subset.rfl, fun _ h ↦ False.elim (by simp at h), by simp [← hcard]⟩
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 hE
      let E' := E.filter fun e' ↦ e'.1 ≠ e.1 ∧ e'.2 ≠ e.2
      have hE'_sub : E' ⊆ E := Finset.filter_subset _ _
      have he_not : e ∉ E' := fun h ↦ (Finset.mem_filter.1 h).2.1 rfl
      have hE'_lt : E'.card < E.card := Finset.card_lt_card ⟨hE'_sub, fun hsub ↦ he_not (hsub he)⟩
      obtain ⟨M', hM'_sub, hM'_disj, hM'_card⟩ := ih E'.card (hcard ▸ hE'_lt) E'
        (fun a ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hE'_sub)).trans (hleft a))
        (fun b ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hE'_sub)).trans (hright b)) rfl
      refine ⟨insert e M', Finset.insert_subset_iff.2 ⟨he, hM'_sub.trans hE'_sub⟩, ?_, ?_⟩
      · intro e₁ he₁ e₂ he₂ hne
        rcases Finset.mem_insert.1 he₁ with rfl | he₁'
        · rcases Finset.mem_insert.1 he₂ with rfl | he₂'
          · exact absurd rfl hne
          · have h2 := (Finset.mem_filter.1 (hM'_sub he₂')).2; exact ⟨h2.1.symm, h2.2.symm⟩
        · rcases Finset.mem_insert.1 he₂ with rfl | he₂'
          · exact (Finset.mem_filter.1 (hM'_sub he₁')).2
          · exact hM'_disj e₁ he₁' e₂ he₂' hne
      · have hrem_sub : E \ E' ⊆
            (E.filter fun e' ↦ e'.1 = e.1) ∪ (E.filter fun e' ↦ e'.2 = e.2) := fun x hx ↦ by
          rw [Finset.mem_sdiff] at hx; by_cases h1 : x.1 = e.1
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx.1, h1⟩)
          · by_cases h2 : x.2 = e.2
            · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx.1, h2⟩)
            · exact False.elim (hx.2 (Finset.mem_filter.2 ⟨hx.1, h1, h2⟩))
        have hrem_card : (E \ E').card ≤ 2 * K := (Finset.card_le_card hrem_sub).trans
          ((Finset.card_union_le _ _).trans
            (by rw [two_mul]; exact Nat.add_le_add (hleft e.1) (hright e.2)))
        have hE_eq : E.card = E'.card + (E \ E').card := by
          rw [← Finset.card_sdiff_add_card_eq_card hE'_sub, add_comm]
        rw [Finset.card_insert_of_notMem (fun h ↦ he_not (hM'_sub h)), ← hcard, hE_eq, mul_add,
          mul_one]
        exact Nat.add_le_add hM'_card hrem_card

lemma exists_net_Icc {u v δ : ℝ} (huv : u ≤ v) (hδ : 0 < δ) :
    ∃ X : Finset ℝ, (↑X : Set ℝ) ⊆ Icc u v ∧ (X.card : ℝ) ≤ (v - u) / δ + 1 ∧
      ∀ y ∈ Icc u v, ∃ x ∈ X, x ≤ y ∧ y ≤ x + δ := by
  classical
  let N : ℕ := Nat.floor ((v - u) / δ) + 1
  let f (k : ℕ) : ℝ := min (u + (k : ℝ) * δ) v
  refine ⟨(Finset.range N).image f, ?_, ?_, ?_⟩
  · rintro x hx; simp only [Finset.coe_image, Finset.coe_range, mem_image, mem_Iio] at hx
    rcases hx with ⟨k, _, rfl⟩
    exact ⟨le_min (by linarith [mul_nonneg (Nat.cast_nonneg k) hδ.le]) huv, min_le_right _ _⟩
  · have hN_le : (N : ℝ) ≤ (v - u) / δ + 1 := by
      dsimp [N]; push_cast; linarith [Nat.floor_le (div_nonneg (sub_nonneg.2 huv) hδ.le)]
    exact (Nat.cast_le.2 (Finset.card_image_le.trans (by simp))).trans hN_le
  · intro y hy; let k : ℕ := Nat.floor ((y - u) / δ)
    have hk_lt : k < N := Nat.lt_succ_iff.2
      (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [hy.2]) hδ.le))
    refine ⟨f k, Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk_lt, rfl⟩, ?_, ?_⟩
    · have hk1 : (k : ℝ) * δ ≤ y - u :=
        (le_div_iff₀ hδ).1 (Nat.floor_le (div_nonneg (sub_nonneg.2 hy.1) hδ.le))
      dsimp [f]; exact min_le_of_left_le (by linarith)
    · have hk3 : y - u < ((k : ℝ) + 1) * δ :=
        (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one ((y - u) / δ))
      dsimp [f]; rcases le_total (u + (k : ℝ) * δ) v with hle | hge
      · rw [min_eq_left hle]; linarith
      · rw [min_eq_right hge]; linarith [hy.2]

lemma mem_typeSpace_of_abs_sub_le {M : ℕ} (hM : 0 < M) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (t : Fin M → ℝ) {θ : Fin M → ℝ} (hθ : ∀ i, 0 < θ i)
    {ε₁ ε₂ δ y z : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ : ε₁ + δ ≤ ε₂)
    (hy : y ∈ typeSpace a t θ ε₂) (hyz : |z - y| ≤ δ) : z ∈ typeSpace a t θ ε₁ := by
  rw [typeSpace_eq_iUnion_Icc hM ha0 ha1 t hθ hε₂] at hy
  rw [typeSpace_eq_iUnion_Icc hM ha0 ha1 t hθ hε₁]
  rcases mem_iUnion.1 hy with ⟨i, h1, h2⟩; obtain ⟨hl, hr⟩ := abs_le.1 hyz
  exact mem_iUnion.2 ⟨i, by linarith, by linarith⟩

lemma landingPairBranchCount_shift_le {L M : ℕ} (H : RandomIFS L) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (t : Fin M → ℝ) {θ : Fin M → ℝ} (hθ : ∀ i, 0 < θ i) (hM : 0 < M)
    {ε₁ ε₂ δ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ : ε₁ + δ ≤ ε₂)
    (p : SampleSpace L × SampleSpace L) (m : ℕ) {x x' : ℝ} (hxx' : |x' - x| ≤ a ^ m * δ) :
    landingPairBranchCount H a p m x (typeSpace a t θ ε₂) ≤
      landingPairBranchCount H a p m x' (typeSpace a t θ ε₁) := by
  refine Finset.card_le_card fun w hw ↦ mem_landingPairBranchSet.2 ?_
  refine mem_typeSpace_of_abs_sub_le hM ha0 ha1 t hθ hε₁ hε₂ hδ (mem_landingPairBranchSet.1 hw) ?_
  dsimp only [pairIterInvMap]
  rw [List.length_ofFn, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (pow_pos ha0 m)]
  exact (div_le_iff₀ (pow_pos ha0 m)).2 (by linarith)

lemma isCompact_attractor {L : ℕ} (H : RandomIFS L) {ω : SampleSpace L}
    (hω : ω ∈ H.goodSampleSet) : IsCompact (H.attractor ω) := by
  obtain ⟨α, β, hS⟩ := H.exists_isSupportingInterval
  rw [H.attractor_eq_attractorOn hS hω, RandomIFS.attractorOn_def]
  refine isCompact_Icc.of_isClosed_subset (isClosed_iInter fun n ↦ ?_)
    ((iInter_subset _ 0).trans fun x hx ↦ by simpa using hx)
  rw [show (⋃ w : Fin n → Fin L, H.iterMap ω (List.ofFn w) '' Icc α β) =
      ⋃ w ∈ (Finset.univ : Finset (Fin n → Fin L)), H.iterMap ω (List.ofFn w) '' Icc α β by simp]
  refine (Finset.finite_toSet Finset.univ).isClosed_biUnion fun w _ ↦
    (isCompact_Icc.image ?_).isClosed
  rw [show H.iterMap ω (List.ofFn w) = fun x ↦ H.rWord (List.ofFn w) * x +
    H.TWord ω (List.ofFn w) from funext (H.iterMap_def ω _)]
  fun_prop

lemma mem_attractor_sub_of_pairIterInvMap_seq {L : ℕ} (H : RandomIFS L) (hL : 0 < L)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a)
    {p : SampleSpace L × SampleSpace L} (hp₁ : p.1 ∈ H.goodSampleSet)
    (hp₂ : p.2 ∈ H.goodSampleSet) {S : Set ℝ} {B_S y : ℝ} (hS : ∀ z ∈ S, |z| ≤ B_S)
    (hseq : ∀ M : ℕ, ∃ m ≥ M, ∃ w₁ w₂ : Fin m → Fin L,
      pairIterInvMap H a p (List.ofFn w₁) (List.ofFn w₂) y ∈ S) :
    y ∈ H.attractor p.1 - H.attractor p.2 := by
  have hcomp : IsCompact (H.attractor p.1 - H.attractor p.2) := by
    rw [show H.attractor p.1 - H.attractor p.2 =
        (fun q : ℝ × ℝ ↦ q.1 - q.2) '' ((H.attractor p.1) ×ˢ (H.attractor p.2)) by
      ext z; simp [Set.mem_sub]]
    exact ((isCompact_attractor H hp₁).prod (isCompact_attractor H hp₂)).image continuous_sub
  rw [← hcomp.isClosed.closure_eq, Metric.mem_closure_iff]
  intro δ hδ; obtain ⟨α, β, hI⟩ := H.exists_isSupportingInterval
  let B : ℝ := max |α| |β| + 1; have hB_pos : 0 < 2 * B + max B_S 0 := by positivity
  obtain ⟨M, hM⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1).eventually_lt_const
    (div_pos hδ hB_pos)).exists
  obtain ⟨m, hmM, w₁, w₂, hw_mem⟩ := hseq M
  let z_inv := pairIterInvMap H a p (List.ofFn w₁) (List.ofFn w₂) y
  have hy_eq : y = a ^ m * z_inv + H.TWord p.1 (List.ofFn w₁) - H.TWord p.2 (List.ofFn w₂) := by
    have := pairIterMap_pairIterInvMap H ha0 p (List.ofFn w₁) (List.ofFn w₂) y
    dsimp [pairIterMap, pairTWord] at this; simp only [List.length_ofFn] at this; linarith
  let seq₁ (j : ℕ) : Fin L := if hj : j < m then w₁ ⟨j, hj⟩ else ⟨0, hL⟩
  let seq₂ (j : ℕ) : Fin L := if hj : j < m then w₂ ⟨j, hj⟩ else ⟨0, hL⟩
  have hpref₁ : RandomIFS.seqPrefix seq₁ m = List.ofFn w₁ := by
    rw [RandomIFS.seqPrefix_def]; congr 1; funext j; simp [seq₁, j.isLt]
  have hpref₂ : RandomIFS.seqPrefix seq₂ m = List.ofFn w₂ := by
    rw [RandomIFS.seqPrefix_def]; congr 1; funext j; simp [seq₂, j.isLt]
  let u₁ := H.codingMap (shiftSample p.1 (List.ofFn w₁)) (fun k ↦ seq₁ (m + k))
  let u₂ := H.codingMap (shiftSample p.2 (List.ofFn w₂)) (fun k ↦ seq₂ (m + k))
  have hu₁_b : |u₁| ≤ B := by
    have hmem := H.codingMap_mem_Icc hI (H.shiftSample_mem_goodSampleSet hp₁ (List.ofFn w₁))
      (fun k ↦ seq₁ (m + k))
    exact abs_le.2 ⟨by linarith [hmem.1, neg_abs_le α, le_max_left |α| |β|],
      by linarith [hmem.2, le_abs_self β, le_max_right |α| |β|]⟩
  have hu₂_b : |u₂| ≤ B := by
    have hmem := H.codingMap_mem_Icc hI (H.shiftSample_mem_goodSampleSet hp₂ (List.ofFn w₂))
      (fun k ↦ seq₂ (m + k))
    exact abs_le.2 ⟨by linarith [hmem.1, neg_abs_le α, le_max_left |α| |β|],
      by linarith [hmem.2, le_abs_self β, le_max_right |α| |β|]⟩
  refine ⟨H.codingMap p.1 seq₁ - H.codingMap p.2 seq₂,
    Set.sub_mem_sub ⟨seq₁, rfl⟩ ⟨seq₂, rfl⟩, ?_⟩
  have hc₁ : H.codingMap p.1 seq₁ = a ^ m * u₁ + H.TWord p.1 (List.ofFn w₁) := by
    have := H.codingMap_eq_iterMap hp₁ seq₁ m
    rwa [hpref₁, H.iterMap_def, rWord_homogeneous hr, List.length_ofFn] at this
  have hc₂ : H.codingMap p.2 seq₂ = a ^ m * u₂ + H.TWord p.2 (List.ofFn w₂) := by
    have := H.codingMap_eq_iterMap hp₂ seq₂ m
    rwa [hpref₂, H.iterMap_def, rWord_homogeneous hr, List.length_ofFn] at this
  rw [Real.dist_eq, show y - (H.codingMap p.1 seq₁ - H.codingMap p.2 seq₂) =
      a ^ m * (z_inv - (u₁ - u₂)) by rw [hc₁, hc₂, hy_eq]; ring,
    abs_mul, abs_of_pos (pow_pos ha0 m)]
  have hz_diff : |z_inv - (u₁ - u₂)| ≤ 2 * B + max B_S 0 := calc
    |z_inv - (u₁ - u₂)| ≤ |z_inv| + |u₁ - u₂| := abs_sub _ _
    _ ≤ max B_S 0 + (|u₁| + |u₂|) := add_le_add ((hS z_inv hw_mem).trans (le_max_left _ _))
        (abs_sub _ _)
    _ ≤ 2 * B + max B_S 0 := by linarith
  exact (mul_le_mul (pow_le_pow_of_le_one ha0.le ha1.le hmM) hz_diff (abs_nonneg _)
    (pow_nonneg ha0.le M)).trans_lt ((lt_div_iff₀ hB_pos).1 hM)

end BipartiteMatching

end Papers.arxiv_2305_00246
