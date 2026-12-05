module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiao Yang, Ercai Chen, Xiaoyao Zhou,
   "Non-dense orbit sets carry full metric mean dimension", arXiv:2306.05005 (v2),
   https://arxiv.org/abs/2306.05005v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05005/README.md.
-/

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Papers.arxiv_2306_05005.MoranFractal

import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Moran Distribution Measures, Subsequence Convergence, and Bowen Ball Decay

This module defines the discrete probability measures `moranMeasureWith` and `moranMeasure`
supported on the level-`k` witnessing points of `moranFractal G f ε y`, establishes weak$^*$
subsequence convergence to a limit probability measure assigning full measure to
`moranFractal G f ε y`, and proves the level-`k` and asymptotic Bowen ball upper bounds needed
for the entropy distribution principle.

## Main declarations

- `Papers.arxiv_2306_05005.moranMeasureWith`,
  `Papers.arxiv_2306_05005.moranProbMeasureWith`,
  `Papers.arxiv_2306_05005.moranMeasure`,
  `Papers.arxiv_2306_05005.moranProbMeasure`: uniform discrete probability measures on level-`k`
  cylinder shadowing witnesses, and `Papers.arxiv_2306_05005.card_moranPoints_eq` for witness
  cardinality.
- `Papers.arxiv_2306_05005.moranMeasureWith_moranLevel_eq_one`,
  `Papers.arxiv_2306_05005.moranMeasureWith_moranLevel_le_eq_one`: full measure of closed level
  approximations under `moranMeasureWith`.
- `Papers.arxiv_2306_05005.exists_strictMono_tendsto_moranProbMeasureWith`,
  `Papers.arxiv_2306_05005.measure_moranFractal_eq_one_of_tendsto`: weak$^*$ subsequence
  convergence on compact metric spaces and full measure `μ (moranFractal G f ε y) = 1` for every
  subsequential limit.
- `Papers.arxiv_2306_05005.moranMeasureWith_bowenBall_le`,
  `Papers.arxiv_2306_05005.moranMeasureWith_bowenBall_le_exp`,
  `Papers.arxiv_2306_05005.measure_bowenBall_le_exp_of_tendsto`,
  `Papers.arxiv_2306_05005.measure_bowenBall_le_of_tendsto`,
  `Papers.arxiv_2306_05005.measure_bowenBall_le_of_constant_schedule`: Bowen ball measure bounds
  at finite levels and in the weak$^*$ limit.
- `Papers.arxiv_2306_05005.exists_block_of_nat`,
  `Papers.arxiv_2306_05005.exists_threshold_of_constant_schedule`: unique level-and-block
  decomposition of horizon `n` and threshold extraction for constant schedules.

## Source correspondence

Corresponds to the second half of Section 3.1.2 (`main.tex:346–477`) and Lemma 3.6
(`main.tex:544–549`) of `arXiv:2306.05005`:

- Level witness cardinality (`main.tex:349`): `Papers.arxiv_2306_05005.card_moranPoints_eq`.
- Special sequence of probability measures (`main.tex:383`):
  `Papers.arxiv_2306_05005.moranMeasure`, `Papers.arxiv_2306_05005.moranProbMeasure`,
  `Papers.arxiv_2306_05005.moranMeasureWith`, `Papers.arxiv_2306_05005.moranProbMeasureWith`.
- Unlabelled weak$^*$ convergence lemma (`main.tex:387–391`, repaired to subsequential
  weak$^*$ convergence): `Papers.arxiv_2306_05005.exists_strictMono_tendsto_moranProbMeasureWith`,
  `Papers.arxiv_2306_05005.measure_moranFractal_eq_one_of_tendsto`.
- Level-`(k+p)` Bowen ball bound (`Lemma 3.4`):
  `Papers.arxiv_2306_05005.moranMeasureWith_bowenBall_le`.
- Asymptotic Bowen ball decay (`Lemma 3.5`; `Lemma 3.6`,
  repaired with an explicit shadowed-fraction threshold hypothesis):
  `Papers.arxiv_2306_05005.measure_bowenBall_le_of_tendsto`,
  `Papers.arxiv_2306_05005.measure_bowenBall_le_of_constant_schedule`.
-/

public section

namespace Papers.arxiv_2306_05005

open Dynamics MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

section MoranMeasures

/-- Uniform atomic measure `(Fintype.card (G.Prefix k))⁻¹ • ∑ w, δ_{z k w}` associated to any
family of level-`k` points `z k : G.Prefix k → X`. -/
noncomputable def moranMeasureWith {X : Type*} [MeasurableSpace X] (G : MoranSchedule X)
    (z : (k : ℕ) → G.Prefix k → X) (k : ℕ) : Measure X :=
  ((Fintype.card (G.Prefix k) : ℝ≥0∞)⁻¹) • ∑ w : G.Prefix k, Measure.dirac (z k w)

/-- Definitional unfolding of `moranMeasureWith`. -/
lemma moranMeasureWith_def {X : Type*} [MeasurableSpace X] (G : MoranSchedule X)
    (z : (k : ℕ) → G.Prefix k → X) (k : ℕ) :
    moranMeasureWith G z k =
      ((Fintype.card (G.Prefix k) : ℝ≥0∞)⁻¹) • ∑ w : G.Prefix k, Measure.dirac (z k w) := by rfl

lemma card_prefix_pos {X : Type*} (G : MoranSchedule X) (hS : ∀ i, (G.S i).Nonempty) (k : ℕ) :
    0 < Fintype.card (G.Prefix k) := by
  rw [G.card_prefix_eq]
  exact Finset.prod_pos fun i _ ↦ pow_pos (Finset.card_pos.mpr (hS i.1)) _

/-- Whenever every separated set `G.S i` is nonempty, `moranMeasureWith G z k` is a probability
measure. -/
lemma isProbabilityMeasure_moranMeasureWith {X : Type*} [MeasurableSpace X]
    (G : MoranSchedule X) (hS : ∀ i, (G.S i).Nonempty) (z : (k : ℕ) → G.Prefix k → X)
    (k : ℕ) : IsProbabilityMeasure (moranMeasureWith G z k) := by
  refine ⟨?_⟩
  have hpos : 0 < Fintype.card (G.Prefix k) := card_prefix_pos G hS k
  rw [moranMeasureWith_def, smul_apply, smul_eq_mul, sum_apply]
  simp only [Measure.dirac_apply_of_mem (mem_univ _), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)

/-- `moranMeasureWith` packaged as a `ProbabilityMeasure X`. -/
noncomputable def moranProbMeasureWith {X : Type*} [MeasurableSpace X]
    (G : MoranSchedule X) (hS : ∀ i, (G.S i).Nonempty) (z : (k : ℕ) → G.Prefix k → X)
    (k : ℕ) : ProbabilityMeasure X :=
  ⟨moranMeasureWith G z k, isProbabilityMeasure_moranMeasureWith G hS z k⟩

@[simp, grind =]
lemma moranProbMeasureWith_toMeasure {X : Type*} [MeasurableSpace X] (G : MoranSchedule X)
    (hS : ∀ i, (G.S i).Nonempty) (z : (k : ℕ) → G.Prefix k → X) (k : ℕ) :
    (moranProbMeasureWith G hS z k : Measure X) = moranMeasureWith G z k := by rfl

lemma moranMeasureWith_apply {X : Type*} [MeasurableSpace X] (G : MoranSchedule X)
    (z : (k : ℕ) → G.Prefix k → X) (k : ℕ) {s : Set X} (hs : MeasurableSet s)
    [DecidablePred (· ∈ s)] :
    moranMeasureWith G z k s =
      ((Fintype.card (G.Prefix k) : ℝ≥0∞)⁻¹) *
        (((Finset.univ : Finset (G.Prefix k)).filter fun w ↦ z k w ∈ s).card : ℝ≥0∞) := by
  rw [moranMeasureWith_def, smul_apply, smul_eq_mul, sum_apply, Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Measure.dirac_apply' _ hs, Set.indicator]
  split_ifs <;> simp

section WitnessMeasure

variable {X : Type*} [PseudoMetricSpace X]

/-- Cardinality of the level-`k` witness set `L_k` equals `∏ i : Fin k, (G.S i).card ^ G.N i`. -/
theorem card_moranPoints_eq (G : MoranSchedule X) (f : X → X) (ε : ℝ) (y : X)
    (hm : HasGapShadowing f ε (fun _ ↦ G.m)) (hε : 0 < ε) (hM : 1 ≤ G.M)
    (hn : ∀ i, G.M < G.n i) (hN : ∀ i, 1 ≤ G.N i) (hS : ∀ i, (G.S i).Nonempty)
    (hS_sep : ∀ i, IsMetricSeparated f Set.univ (G.n i) (7 * ε) (G.S i)) (k : ℕ) :
    (Set.range (moranWitness G f ε y hm hM hn hN hS (k := k))).ncard =
      ∏ i : Fin k, (G.S i).card ^ G.N i := by
  rw [Set.ncard_range_of_injective (moranWitness_inj hm hε hM hn hN hS hS_sep k),
    Nat.card_eq_fintype_card, G.card_prefix_eq]

/-- If `z k w ∈ cylinderShadowSet G f ε y w` for all `w`, then `moranMeasureWith G z k` assigns
mass `1` to `moranLevel G f ε y k`. -/
lemma moranMeasureWith_moranLevel_eq_one [MeasurableSpace X] {G : MoranSchedule X} {f : X → X}
    {ε : ℝ} {y : X} (hS : ∀ i, (G.S i).Nonempty) {z : (m : ℕ) → G.Prefix m → X}
    (hz : ∀ m w, z m w ∈ cylinderShadowSet G f ε y w) (k : ℕ) :
    moranMeasureWith G z k (moranLevel G f ε y k) = 1 := by
  have hpos : 0 < Fintype.card (G.Prefix k) := card_prefix_pos G hS k
  rw [moranMeasureWith_def, smul_apply, smul_eq_mul, sum_apply]
  have hterm : ∀ w : G.Prefix k, Measure.dirac (z k w) (moranLevel G f ε y k) = 1 := fun w ↦ by
    refine Measure.dirac_apply_of_mem ?_
    exact mem_moranLevel_iff.mpr ⟨w, subset_closure (hz k w)⟩
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)

/-- For every `m ≥ k`, `moranMeasureWith G z m` assigns mass `1` to `moranLevel G f ε y k`. -/
lemma moranMeasureWith_moranLevel_le_eq_one [MeasurableSpace X] {G : MoranSchedule X} {f : X → X}
    {ε : ℝ} {y : X} (hS : ∀ i, (G.S i).Nonempty) {z : (m : ℕ) → G.Prefix m → X}
    (hz : ∀ m w, z m w ∈ cylinderShadowSet G f ε y w) {k m : ℕ} (hkm : k ≤ m) :
    moranMeasureWith G z m (moranLevel G f ε y k) = 1 := by
  refine le_antisymm ?_ ?_
  · have hprob := isProbabilityMeasure_moranMeasureWith G hS z m
    exact measure_mono (subset_univ _) |>.trans_eq hprob.measure_univ
  · have hmono : moranLevel G f ε y m ⊆ moranLevel G f ε y k :=
      moranLevel_antitone G f ε y hkm
    calc (1 : ℝ≥0∞)
        = moranMeasureWith G z m (moranLevel G f ε y m) :=
          (moranMeasureWith_moranLevel_eq_one hS hz m).symm
      _ ≤ moranMeasureWith G z m (moranLevel G f ε y k) := measure_mono hmono

variable [MeasurableSpace X]

/-- Uniform distribution measure `μ_k` on the level-`k` witnesses `moranWitness G f ε y ...`. -/
noncomputable def moranMeasure (G : MoranSchedule X) (f : X → X) (ε : ℝ) (y : X)
    (hm : HasGapShadowing f ε (fun _ ↦ G.m)) (hM : 1 ≤ G.M) (hn : ∀ i, G.M < G.n i)
    (hN : ∀ i, 1 ≤ G.N i) (hS : ∀ i, (G.S i).Nonempty) (k : ℕ) : Measure X :=
  moranMeasureWith G (fun _ w ↦ moranWitness G f ε y hm hM hn hN hS w) k

/-- Definitional unfolding of `moranMeasure`. -/
lemma moranMeasure_def (G : MoranSchedule X) (f : X → X) (ε : ℝ) (y : X)
    (hm : HasGapShadowing f ε (fun _ ↦ G.m)) (hM : 1 ≤ G.M) (hn : ∀ i, G.M < G.n i)
    (hN : ∀ i, 1 ≤ G.N i) (hS : ∀ i, (G.S i).Nonempty) (k : ℕ) :
    moranMeasure G f ε y hm hM hn hN hS k =
      moranMeasureWith G (fun _ w ↦ moranWitness G f ε y hm hM hn hN hS w) k := by rfl

/-- Uniform distribution probability measure `μ_k` packaged in `ProbabilityMeasure X`. -/
noncomputable def moranProbMeasure (G : MoranSchedule X) (f : X → X) (ε : ℝ) (y : X)
    (hm : HasGapShadowing f ε (fun _ ↦ G.m)) (hM : 1 ≤ G.M) (hn : ∀ i, G.M < G.n i)
    (hN : ∀ i, 1 ≤ G.N i) (hS : ∀ i, (G.S i).Nonempty) (k : ℕ) : ProbabilityMeasure X :=
  moranProbMeasureWith G hS (fun _ w ↦ moranWitness G f ε y hm hM hn hN hS w) k

@[simp, grind =]
lemma moranProbMeasure_toMeasure (G : MoranSchedule X) (f : X → X) (ε : ℝ) (y : X)
    (hm : HasGapShadowing f ε (fun _ ↦ G.m)) (hM : 1 ≤ G.M) (hn : ∀ i, G.M < G.n i)
    (hN : ∀ i, 1 ≤ G.N i) (hS : ∀ i, (G.S i).Nonempty) (k : ℕ) :
    (moranProbMeasure G f ε y hm hM hn hN hS k : Measure X) =
      moranMeasure G f ε y hm hM hn hN hS k := by rfl

end WitnessMeasure

end MoranMeasures

section SubsequenceConvergence

/-- **Weak$^*$ subsequence extraction**: on a compact metric Borel space `X`, any sequence
`moranProbMeasureWith G hS z` admits a strictly monotone subsequence converging weakly to a Borel
probability measure `μ`. -/
theorem exists_strictMono_tendsto_moranProbMeasureWith {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (G : MoranSchedule X) (hS : ∀ i, (G.S i).Nonempty)
    (z : (k : ℕ) → G.Prefix k → X) :
    ∃ (μ : ProbabilityMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun r ↦ moranProbMeasureWith G hS z (φ r)) atTop (𝓝 μ) := by
  obtain ⟨μ, _, φ, hφ, hlim⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (ProbabilityMeasure X))).isSeqCompact
      (fun k ↦ Set.mem_univ (moranProbMeasureWith G hS z k))
  exact ⟨μ, φ, hφ, hlim⟩

/-- **Support on the Moran fractal**: every weak$^*$ limit `μ` along a subsequence `φ` with
`Tendsto φ atTop atTop` of `moranProbMeasureWith G hS z` satisfies
`(μ : Measure X) (moranFractal G f ε y) = 1`. -/
theorem measure_moranFractal_eq_one_of_tendsto {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {G : MoranSchedule X} {f : X → X} {ε : ℝ} {y : X}
    (hS : ∀ i, (G.S i).Nonempty) {z : (k : ℕ) → G.Prefix k → X}
    (hz : ∀ k w, z k w ∈ cylinderShadowSet G f ε y w)
    {μ : ProbabilityMeasure X} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (fun r ↦ moranProbMeasureWith G hS z (φ r)) atTop (𝓝 μ)) :
    (μ : Measure X) (moranFractal G f ε y) = 1 := by
  have hlevel : ∀ s : ℕ, (μ : Measure X) (moranLevel G f ε y s) = 1 := fun s ↦ by
    refine le_antisymm (measure_mono (subset_univ _) |>.trans_eq measure_univ) ?_
    have hev : ∀ᶠ r in atTop,
        1 = (moranProbMeasureWith G hS z (φ r) : Measure X) (moranLevel G f ε y s) := by
      filter_upwards [hφ.eventually (eventually_ge_atTop s)] with r hr
      exact (moranMeasureWith_moranLevel_le_eq_one hS hz hr).symm
    have hsup : atTop.limsup
        (fun r ↦ (moranProbMeasureWith G hS z (φ r) : Measure X) (moranLevel G f ε y s)) = 1 :=
      (tendsto_const_nhds.congr' hev).limsup_eq
    exact hsup.symm.trans_le
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim (isClosed_moranLevel G f ε y s))
  have hcompl_zero : ∀ s : ℕ, (μ : Measure X) (moranLevel G f ε y s)ᶜ = 0 := fun s ↦ by
    rw [measure_compl (isClosed_moranLevel G f ε y s).measurableSet
      (measure_ne_top (μ : Measure X) _), measure_univ, hlevel s, tsub_self]
  have hinter_compl : (moranFractal G f ε y)ᶜ = ⋃ s : ℕ, (moranLevel G f ε y s)ᶜ := by
    rw [moranFractal_def, compl_iInter]
  have hfrac_compl : (μ : Measure X) (moranFractal G f ε y)ᶜ = 0 := by
    rw [hinter_compl]
    exact measure_iUnion_null hcompl_zero
  have hm_frac : MeasurableSet (moranFractal G f ε y) :=
    (isClosed_moranFractal G f ε y).measurableSet
  rw [measure_compl hm_frac (measure_ne_top (μ : Measure X) _), measure_univ] at hfrac_compl
  have hle1 : (μ : Measure X) (moranFractal G f ε y) ≤ 1 :=
    measure_mono (subset_univ _) |>.trans_eq measure_univ
  exact le_antisymm hle1 (tsub_eq_zero_iff_le.mp hfrac_compl)

end SubsequenceConvergence

section MeasureDecay

/-- **Blockwise Bowen ball measure bound**: for continuous `f`, `0 < ε`, `1 ≤ G.M`, `G.M < G.n i`,
`(G.n i, 7 * ε)`-separated nonempty sets `G.S i`, cylinder witnesses
`z m w ∈ cylinderShadowSet G f ε y w`, `1 ≤ p`, `j ≤ G.N k`, and
`G.levelTime k + j * (G.hatLen k + G.m) ≤ n`, for every `q : X`,
`moranMeasureWith G z (k + p) (bowenBall f n q ε)` is at most
`(Fintype.card (G.Prefix k) * (G.S k).card ^ j : ℝ≥0∞)⁻¹`. -/
theorem moranMeasureWith_bowenBall_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {G : MoranSchedule X} {f : X → X} (hf : Continuous f) {ε : ℝ}
    (hε : 0 < ε) {y : X} (hM : 1 ≤ G.M) (hn : ∀ i, G.M < G.n i) (hS : ∀ i, (G.S i).Nonempty)
    (hS_sep : ∀ i, IsMetricSeparated f Set.univ (G.n i) (7 * ε) (G.S i))
    {z : (m : ℕ) → G.Prefix m → X} (hz : ∀ m w, z m w ∈ cylinderShadowSet G f ε y w)
    {k j n p : ℕ} (hp : 1 ≤ p) (hj : j ≤ G.N k)
    (hjn : G.levelTime k + j * (G.hatLen k + G.m) ≤ n) (q : X) :
    moranMeasureWith G z (k + p) (bowenBall f n q ε) ≤
      ((Fintype.card (G.Prefix k) * (G.S k).card ^ j : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  have hopen := isOpen_bowenBall_of_continuous hf n q ε
  rw [moranMeasureWith_apply G z (k + p) hopen.measurableSet]
  set F : Finset (G.Prefix (k + p)) :=
    (Finset.univ : Finset (G.Prefix (k + p))).filter fun w ↦ z (k + p) w ∈ bowenBall f n q ε
  by_cases hF : F = ∅
  · have hcard0 : F.card = 0 := Finset.card_eq_zero.mpr hF
    rw [hcard0, Nat.cast_zero, mul_zero]
    exact zero_le
  obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hF
  have hbow_le : ∀ w₁ ∈ F, ∀ w₂ ∈ F, ∀ τ < n,
      dist (f^[τ] (z (k + p) w₁)) (f^[τ] (z (k + p) w₂)) ≤ 5 * ε := fun w₁ hw₁ w₂ hw₂ τ hτ ↦ by
    have hmem₁ : z (k + p) w₁ ∈ bowenBall f n q ε := (Finset.mem_filter.mp hw₁).2
    have hmem₂ : z (k + p) w₂ ∈ bowenBall f n q ε := (Finset.mem_filter.mp hw₂).2
    have d₁ : dist (f^[τ] (z (k + p) w₁)) (f^[τ] q) < ε := (mem_bowenBall_iff.mp hmem₁) τ hτ
    have d₂ : dist (f^[τ] (z (k + p) w₂)) (f^[τ] q) < ε := (mem_bowenBall_iff.mp hmem₂) τ hτ
    linarith [dist_triangle_right (f^[τ] (z (k + p) w₁)) (f^[τ] (z (k + p) w₂)) (f^[τ] q)]
  have hagree_lt : ∀ w ∈ F, ∀ (i : Fin k) (l : Fin (G.N i.1)),
      w ⟨i.1, by omega⟩ l = w₀ ⟨i.1, by omega⟩ l := fun w hw i l ↦ by
    by_contra hne
    obtain ⟨τ, hτ_end, hdist⟩ := exists_lt_blockEnd_five_mul_lt_dist hM hn hS_sep
      (hz (k + p) w) (hz (k + p) w₀) hne
    dsimp only at hτ_end
    have hτ_n : τ < n := by
      have h1 := G.blockStart_add_hatLen_le_levelTime_succ l.2
      have h2 : G.levelTime (i.1 + 1) ≤ G.levelTime k := G.levelTime_mono i.2
      omega
    linarith [hbow_le w hw w₀ hw₀ τ hτ_n]
  have hk_lt : k < k + p := Nat.lt_add_of_pos_right hp
  have hval : (⟨k, hk_lt⟩ : Fin (k + p)).1 = k := rfl
  have hagree_eq : ∀ w ∈ F, ∀ l : Fin j,
      w ⟨k, hk_lt⟩ ⟨l.1, by rw [hval]; omega⟩ =
        w₀ ⟨k, hk_lt⟩ ⟨l.1, by rw [hval]; omega⟩ := fun w hw l ↦ by
    by_contra hne
    obtain ⟨τ, hτ_end, hdist⟩ := exists_lt_blockEnd_five_mul_lt_dist hM hn hS_sep
      (hz (k + p) w) (hz (k + p) w₀) hne
    dsimp only at hτ_end
    have hτ_n : τ < n := by
      rw [MoranSchedule.blockStart_def] at hτ_end
      have hmul : (l.1 + 1) * (G.hatLen k + G.m) ≤ j * (G.hatLen k + G.m) :=
        Nat.mul_le_mul_right _ l.2
      rw [add_mul, one_mul] at hmul
      omega
    linarith [hbow_le w hw w₀ hw₀ τ hτ_n]
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  let T := (Fin (G.N k - j) → G.S k) ×
    ((t : Fin p') → Fin (G.N (k + 1 + t.1)) → G.S (k + 1 + t.1))
  let proj : G.Prefix (k + p'.succ) → T := fun w ↦
    (fun r ↦ w ⟨k, hk_lt⟩ ⟨j + r.1, by rw [hval]; omega⟩,
     fun t l ↦ w ⟨k + 1 + t.1, by omega⟩ l)
  have hinj : Set.InjOn proj (F : Set (G.Prefix (k + p'.succ))) := by
    intro w₁ hw₁ w₂ hw₂ heq
    funext i l
    rcases i with ⟨iv, hiv⟩
    rcases lt_trichotomy iv k with hik | hik | hik
    · exact (hagree_lt w₁ hw₁ ⟨iv, hik⟩ l).trans (hagree_lt w₂ hw₂ ⟨iv, hik⟩ l).symm
    · subst iv
      have hl_lt' : l.1 < G.N k := l.2
      by_cases hl : l.1 < j
      · exact (hagree_eq w₁ hw₁ ⟨l.1, hl⟩).trans (hagree_eq w₂ hw₂ ⟨l.1, hl⟩).symm
      · let r : Fin (G.N k - j) := ⟨l.1 - j, by omega⟩
        have hr := congr_fun (congr_arg Prod.fst heq) r
        have hl_eq : (⟨j + r.1, by rw [hval]; omega⟩ :
            Fin (G.N (⟨k, hk_lt⟩ : Fin (k + p'.succ)).1)) = l :=
          Fin.ext (by dsimp [r]; omega)
        simpa only [proj, hl_eq] using hr
    · obtain ⟨t, ht⟩ : ∃ t : Fin p', iv = k + 1 + t.1 :=
        ⟨⟨iv - (k + 1), by omega⟩, by dsimp; omega⟩
      subst ht
      exact congr_fun (congr_fun (congr_arg Prod.snd heq) t) l
  have hF_le : F.card ≤ Fintype.card T :=
    (Finset.card_le_card_of_injOn proj
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) hinj).trans_eq (Finset.card_univ)
  have hT_card : Fintype.card T =
      (G.S k).card ^ (G.N k - j) *
        ∏ t : Fin p', (G.S (k + 1 + t.1)).card ^ G.N (k + 1 + t.1) := by
    simp [T]
  have hprod_split : Fintype.card (G.Prefix (k + p'.succ)) =
      Fintype.card (G.Prefix k) * (G.S k).card ^ G.N k *
        ∏ t : Fin p', (G.S (k + 1 + t.1)).card ^ G.N (k + 1 + t.1) := by
    rw [G.card_prefix_eq, G.card_prefix_eq,
      Fin.prod_univ_eq_prod_range (fun i ↦ (G.S i).card ^ G.N i) (k + p'.succ),
      Fin.prod_univ_eq_prod_range (fun i ↦ (G.S i).card ^ G.N i) k,
      Fin.prod_univ_eq_prod_range (fun t ↦ (G.S (k + 1 + t)).card ^ G.N (k + 1 + t)) p']
    have hsum : k + p'.succ = (k + 1) + p' := by omega
    rw [hsum, Finset.prod_range_add, Finset.prod_range_succ]
  have hpow_split : (G.S k).card ^ j * (G.S k).card ^ (G.N k - j) = (G.S k).card ^ G.N k := by
    rw [← pow_add, Nat.add_sub_cancel' hj]
  set b : ℕ := Fintype.card (G.Prefix k) * (G.S k).card ^ j
  have hmul_le : F.card * b ≤ Fintype.card (G.Prefix (k + p'.succ)) := by
    calc F.card * b ≤ Fintype.card T * b := Nat.mul_le_mul_right b hF_le
      _ = Fintype.card (G.Prefix (k + p'.succ)) := by
          dsimp only [b]
          rw [hT_card, hprod_split]
          calc ((G.S k).card ^ (G.N k - j) *
                  ∏ t : Fin p', (G.S (k + 1 + t.1)).card ^ G.N (k + 1 + t.1)) *
                  (Fintype.card (G.Prefix k) * (G.S k).card ^ j)
              = Fintype.card (G.Prefix k) *
                  ((G.S k).card ^ j * (G.S k).card ^ (G.N k - j)) *
                  ∏ t : Fin p', (G.S (k + 1 + t.1)).card ^ G.N (k + 1 + t.1) := by ring
            _ = Fintype.card (G.Prefix k) * (G.S k).card ^ G.N k *
                  ∏ t : Fin p', (G.S (k + 1 + t.1)).card ^ G.N (k + 1 + t.1) := by
                rw [hpow_split]
  set c : ℕ := Fintype.card (G.Prefix (k + p'.succ))
  have hb_pos : 0 < b := Nat.mul_pos (card_prefix_pos G hS k)
    (pow_pos (Finset.card_pos.mpr (hS k)) _)
  have hc_pos : 0 < c := card_prefix_pos G hS (k + p'.succ)
  have hb0 : (b : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
  have hc0 : (c : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  calc (c : ℝ≥0∞)⁻¹ * (F.card : ℝ≥0∞)
      = (F.card : ℝ≥0∞) * (c : ℝ≥0∞)⁻¹ := mul_comm _ _
    _ = (F.card : ℝ≥0∞) * ((b : ℝ≥0∞) * (b : ℝ≥0∞)⁻¹) * (c : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hb0 (ENNReal.natCast_ne_top _), mul_one]
    _ = ((F.card * b : ℕ) : ℝ≥0∞) * (c : ℝ≥0∞)⁻¹ * (b : ℝ≥0∞)⁻¹ := by push_cast; ring
    _ ≤ (c : ℝ≥0∞) * (c : ℝ≥0∞)⁻¹ * (b : ℝ≥0∞)⁻¹ := by gcongr
    _ = (b : ℝ≥0∞)⁻¹ := by rw [ENNReal.mul_inv_cancel hc0 (ENNReal.natCast_ne_top _), one_mul]

private lemma exp_sum_le_card_prefix_mul {X : Type*} (G : MoranSchedule X)
    {a : ℝ} (ha_card : ∀ i, Real.exp ((G.n i : ℝ) * a) ≤ ((G.S i).card : ℝ)) (k j : ℕ) :
    Real.exp ((((∑ i ∈ Finset.range k, G.N i * G.n i) + j * G.n k : ℕ) : ℝ) * a) ≤
      ((Fintype.card (G.Prefix k) * (G.S k).card ^ j : ℕ) : ℝ) := by
  have hexp_pow : ∀ i m : ℕ,
      Real.exp (((m : ℝ) * (G.n i : ℝ)) * a) ≤ ((G.S i).card : ℝ) ^ m := fun i m ↦ by
    calc Real.exp (((m : ℝ) * (G.n i : ℝ)) * a)
        = (Real.exp ((G.n i : ℝ) * a)) ^ m := by rw [mul_assoc, Real.exp_nat_mul]
      _ ≤ ((G.S i).card : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le (ha_card i) m
  have hprod : (∏ i ∈ Finset.range k, Real.exp (((G.N i : ℝ) * (G.n i : ℝ)) * a)) ≤
      ∏ i ∈ Finset.range k, ((G.S i).card : ℝ) ^ G.N i := by
    gcongr with i _
    exact hexp_pow i (G.N i)
  calc Real.exp ((((∑ i ∈ Finset.range k, G.N i * G.n i) + j * G.n k : ℕ) : ℝ) * a)
      = Real.exp ((∑ i ∈ Finset.range k, ((G.N i : ℝ) * (G.n i : ℝ)) * a) +
          ((j : ℝ) * (G.n k : ℝ)) * a) := by
          push_cast; rw [add_mul, Finset.sum_mul]
    _ = (∏ i ∈ Finset.range k, Real.exp (((G.N i : ℝ) * (G.n i : ℝ)) * a)) *
          Real.exp (((j : ℝ) * (G.n k : ℝ)) * a) := by
          rw [Real.exp_add, Real.exp_sum]
    _ ≤ (∏ i ∈ Finset.range k, ((G.S i).card : ℝ) ^ G.N i) * ((G.S k).card : ℝ) ^ j :=
          mul_le_mul hprod (hexp_pow k j) (Real.exp_pos _).le
            (Finset.prod_nonneg fun _ _ ↦ by positivity)
    _ = ((Fintype.card (G.Prefix k) * (G.S k).card ^ j : ℕ) : ℝ) := by
          rw [G.card_prefix_eq, Fin.prod_univ_eq_prod_range (fun i ↦ (G.S i).card ^ G.N i) k]
          push_cast; rfl

/-- Level-`(k+p)` Bowen ball exponential upper bound in terms of the total completed separated
orbit length `∑ i < k, G.N i * G.n i + j * G.n k`. -/
theorem moranMeasureWith_bowenBall_le_exp {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {G : MoranSchedule X} {f : X → X} (hf : Continuous f) {ε a : ℝ}
    (hε : 0 < ε) {y : X} (hM : 1 ≤ G.M) (hn : ∀ i, G.M < G.n i) (hS : ∀ i, (G.S i).Nonempty)
    (hS_sep : ∀ i, IsMetricSeparated f Set.univ (G.n i) (7 * ε) (G.S i))
    (ha_card : ∀ i, Real.exp ((G.n i : ℝ) * a) ≤ ((G.S i).card : ℝ))
    {z : (m : ℕ) → G.Prefix m → X} (hz : ∀ m w, z m w ∈ cylinderShadowSet G f ε y w)
    {k j n p : ℕ} (hp : 1 ≤ p) (hj : j ≤ G.N k)
    (hjn : G.levelTime k + j * (G.hatLen k + G.m) ≤ n) (q : X) :
    moranMeasureWith G z (k + p) (bowenBall f n q ε) ≤
      ENNReal.ofReal
        (Real.exp (-(((∑ i ∈ Finset.range k, G.N i * G.n i) + j * G.n k : ℕ) : ℝ) * a)) := by
  have h1 := moranMeasureWith_bowenBall_le hf hε hM hn hS hS_sep hz hp hj hjn q
  have hexp := exp_sum_le_card_prefix_mul G ha_card k j
  set m_nat : ℕ := Fintype.card (G.Prefix k) * (G.S k).card ^ j
  have henn_le : ENNReal.ofReal
      (Real.exp ((((∑ i ∈ Finset.range k, G.N i * G.n i) + j * G.n k : ℕ) : ℝ) * a)) ≤
      (m_nat : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hexp
  have hinv := ENNReal.inv_le_inv.mpr henn_le
  rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, ← neg_mul] at hinv
  exact h1.trans hinv

/-- Weak$^*$ limit Bowen ball exponential bound in terms of completed separated orbit length
`∑ i < k, G.N i * G.n i + j * G.n k`. -/
theorem measure_bowenBall_le_exp_of_tendsto {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {G : MoranSchedule X} {f : X → X} (hf : Continuous f) {ε a : ℝ} (hε : 0 < ε)
    {y : X} (hM : 1 ≤ G.M) (hn : ∀ i, G.M < G.n i) (hS : ∀ i, (G.S i).Nonempty)
    (hS_sep : ∀ i, IsMetricSeparated f Set.univ (G.n i) (7 * ε) (G.S i))
    (ha_card : ∀ i, Real.exp ((G.n i : ℝ) * a) ≤ ((G.S i).card : ℝ))
    {z : (m : ℕ) → G.Prefix m → X} (hz : ∀ m w, z m w ∈ cylinderShadowSet G f ε y w)
    {μ : ProbabilityMeasure X} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (fun r ↦ moranProbMeasureWith G hS z (φ r)) atTop (𝓝 μ))
    {k j n : ℕ} (hj : j ≤ G.N k) (hjn : G.levelTime k + j * (G.hatLen k + G.m) ≤ n) (q : X) :
    (μ : Measure X) (bowenBall f n q ε) ≤
      ENNReal.ofReal
        (Real.exp (-(((∑ i ∈ Finset.range k, G.N i * G.n i) + j * G.n k : ℕ) : ℝ) * a)) := by
  have hopen := isOpen_bowenBall_of_continuous hf n q ε
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hopen
  have hev : ∀ᶠ r in atTop, (moranProbMeasureWith G hS z (φ r) : Measure X) (bowenBall f n q ε) ≤
      ENNReal.ofReal
        (Real.exp (-(((∑ i ∈ Finset.range k, G.N i * G.n i) + j * G.n k : ℕ) : ℝ) * a)) := by
    filter_upwards [hφ.eventually (eventually_ge_atTop (k + 1))] with r hr
    obtain ⟨p', hp'⟩ := Nat.exists_eq_add_of_le hr
    have hidx : φ r = k + (p' + 1) := by omega
    rw [moranProbMeasureWith_toMeasure, hidx]
    exact moranMeasureWith_bowenBall_le_exp hf hε hM hn hS hS_sep ha_card hz
      (Nat.succ_pos p') hj hjn q
  exact hport.trans (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
    obtain ⟨r, hr⟩ := (hev.and hb).exists
    exact hr.2.trans hr.1)

/-- Unique level-and-block decomposition `G.levelTime k + j * (G.hatLen k + G.m) ≤ n` with
`j < G.N k` and `n < G.levelTime k + (j + 1) * (G.hatLen k + G.m)`. -/
theorem exists_block_of_nat {X : Type*} (G : MoranSchedule X) (hM : 1 ≤ G.M)
    (hn : ∀ i, G.M < G.n i) (hN : ∀ i, 1 ≤ G.N i) (n : ℕ) :
    ∃ k j : ℕ, j < G.N k ∧
      G.levelTime k + j * (G.hatLen k + G.m) ≤ n ∧
      n < G.levelTime k + (j + 1) * (G.hatLen k + G.m) := by
  classical
  have hex : ∃ m : ℕ, n < G.levelTime m :=
    ⟨n + 1, by have := G.levelTime_ge hM hn hN (k := n + 1); omega⟩
  let m' := Nat.find hex
  have hm'_lt : n < G.levelTime m' := Nat.find_spec hex
  have hm'_pos : 0 < m' := by
    rcases m'.eq_zero_or_pos with h0 | hp
    · rw [h0, MoranSchedule.levelTime_zero] at hm'_lt; omega
    · exact hp
  let k := m' - 1
  have hk_le : G.levelTime k ≤ n := by
    by_contra! hlt; exact Nat.find_min hex (by omega : k < m') hlt
  have hk_lt : n < G.levelTime (k + 1) := by rwa [show k + 1 = m' by omega]
  rw [MoranSchedule.levelTime_succ] at hk_lt
  have hstep_pos : 0 < G.hatLen k + G.m := by have := G.two_le_hatLen hM (hn k); omega
  let j := (n - G.levelTime k) / (G.hatLen k + G.m)
  have hj_lt : j < G.N k := (Nat.div_lt_iff_lt_mul hstep_pos).mpr (by omega)
  have hdiv : j * (G.hatLen k + G.m) + (n - G.levelTime k) % (G.hatLen k + G.m) =
      n - G.levelTime k := by
    dsimp only [j]; rw [mul_comm]; exact Nat.div_add_mod _ _
  have hmod_lt := Nat.mod_lt (n - G.levelTime k) hstep_pos
  refine ⟨k, j, hj_lt, by omega, ?_⟩
  rw [add_mul, one_mul]
  omega

/-- **Asymptotic Bowen ball decay**: for continuous `f` and `0 < ε` on a `MoranSchedule` with
`1 ≤ G.M`, `G.M < G.n i`, `1 ≤ G.N i`, `(G.n i, 7 * ε)`-separated nonempty sets `G.S i`
satisfying `Real.exp (G.n i * a) ≤ (G.S i).card`, cylinder witnesses
`z m w ∈ cylinderShadowSet G f ε y w`, and the shadowed-fraction bound
`(n : ℝ) * s ≤ (∑ i < k, G.N i * G.n i + j * G.n k) * a` for `n ≥ N₀`, every weak$^*$ limit `μ`
along `φ` (`Tendsto φ atTop atTop`) satisfies
`(μ : Measure X) (bowenBall f n q ε) ≤ ENNReal.ofReal (Real.exp (-n * s))` for all `n ≥ N₀` and
`q : X`. -/
theorem measure_bowenBall_le_of_tendsto {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {G : MoranSchedule X} {f : X → X} (hf : Continuous f) {ε a s : ℝ}
    (hε : 0 < ε) {y : X} (hM : 1 ≤ G.M) (hn : ∀ i, G.M < G.n i) (hN : ∀ i, 1 ≤ G.N i)
    (hS : ∀ i, (G.S i).Nonempty)
    (hS_sep : ∀ i, IsMetricSeparated f Set.univ (G.n i) (7 * ε) (G.S i))
    (ha_card : ∀ i, Real.exp ((G.n i : ℝ) * a) ≤ ((G.S i).card : ℝ))
    {z : (m : ℕ) → G.Prefix m → X} (hz : ∀ m w, z m w ∈ cylinderShadowSet G f ε y w)
    {μ : ProbabilityMeasure X} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (fun r ↦ moranProbMeasureWith G hS z (φ r)) atTop (𝓝 μ))
    {N₀ : ℕ}
    (hratio : ∀ n ≥ N₀, ∀ k j : ℕ, j < G.N k →
      G.levelTime k + j * (G.hatLen k + G.m) ≤ n →
      n < G.levelTime k + (j + 1) * (G.hatLen k + G.m) →
      (n : ℝ) * s ≤ (((∑ i ∈ Finset.range k, G.N i * G.n i) + j * G.n k : ℕ) : ℝ) * a) :
    ∀ n ≥ N₀, ∀ q : X,
      (μ : Measure X) (bowenBall f n q ε) ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * s)) := by
  intro n hn₀ q
  obtain ⟨k, j, hj_lt, hjn_le, hjn_lt⟩ := exists_block_of_nat G hM hn hN n
  have h1 := measure_bowenBall_le_exp_of_tendsto hf hε hM hn hS hS_sep ha_card hz hφ hlim
    hj_lt.le hjn_le q
  have h2 := hratio n hn₀ k j hj_lt hjn_le hjn_lt
  refine h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  linarith

/-- Threshold extraction for constant schedules `G.n _ = n₀`, `G.N _ = 1`: if `0 ≤ s` and
`(G.hatLen 0 + G.m) * s < n₀ * a`, then `(n : ℝ) * s ≤ (∑ i < k, G.N i * G.n i + j * G.n k) * a`
holds for all sufficiently large `n`. -/
theorem exists_threshold_of_constant_schedule {X : Type*} (G : MoranSchedule X) (n₀ : ℕ)
    (hn_eq : ∀ i, G.n i = n₀) (hN_eq : ∀ i, G.N i = 1) (hM : 1 ≤ G.M) (hn : G.M < n₀)
    {a : ℝ} (s : ℝ) (hs : 0 ≤ s)
    (hgap : ((G.hatLen 0 + G.m : ℕ) : ℝ) * s < (n₀ : ℝ) * a) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ k j : ℕ, j < G.N k →
      G.levelTime k + j * (G.hatLen k + G.m) ≤ n →
      n < G.levelTime k + (j + 1) * (G.hatLen k + G.m) →
      (n : ℝ) * s ≤ (((∑ i ∈ Finset.range k, G.N i * G.n i) + j * G.n k : ℕ) : ℝ) * a := by
  have hhat_const : ∀ i, G.hatLen i = G.hatLen 0 := fun i ↦ by
    simp only [MoranSchedule.hatLen_def, MoranSchedule.chunks_def, hn_eq]
  have hlvl_const : ∀ k, G.levelTime k = k * (G.hatLen 0 + G.m) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [MoranSchedule.levelTime_succ, ih, hN_eq, one_mul, hhat_const k, add_mul, one_mul]
  let L : ℕ := G.hatLen 0 + G.m
  have hL_pos : 0 < L := by
    have hn0 : G.M < G.n 0 := by rwa [hn_eq 0]
    have := G.two_le_hatLen hM hn0
    omega
  let δ : ℝ := (n₀ : ℝ) * a - (L : ℝ) * s
  have hδ_pos : 0 < δ := sub_pos.mpr hgap
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((L : ℝ) * s / δ)
  refine ⟨K₀ * L, fun n hn₀ k j hj _ hjn_lt ↦ ?_⟩
  have hj0 : j = 0 := by rw [hN_eq k] at hj; omega
  subst hj0
  have hn_lt_L : n < (k + 1) * L := by
    rw [hlvl_const, hhat_const k, zero_add, one_mul] at hjn_lt
    change n < k * L + L at hjn_lt
    rw [← Nat.add_one_mul] at hjn_lt
    exact hjn_lt
  have hK₀_le : K₀ ≤ k := by
    by_contra! hk_lt
    have hk1 : (k + 1) * L ≤ K₀ * L := Nat.mul_le_mul_right L hk_lt
    omega
  have hk_bound : (L : ℝ) * s < (k : ℝ) * δ := by
    have hk_gt : (L : ℝ) * s / δ < (k : ℝ) := lt_of_lt_of_le hK₀ (Nat.cast_le.mpr hK₀_le)
    exact (div_lt_iff₀ hδ_pos).mp hk_gt
  have hn_le : (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (L : ℝ) := by exact_mod_cast hn_lt_L.le
  have hsum_eq : (∑ i ∈ Finset.range k, G.N i * G.n i) + 0 * G.n k = k * n₀ := by
    simp [hN_eq, hn_eq]
  rw [hsum_eq, Nat.cast_mul]
  calc (n : ℝ) * s ≤ (((k + 1 : ℕ) : ℝ) * (L : ℝ)) * s := mul_le_mul_of_nonneg_right hn_le hs
    _ = (k : ℝ) * ((L : ℝ) * s) + (L : ℝ) * s := by push_cast; ring
    _ ≤ (k : ℝ) * ((L : ℝ) * s) + (k : ℝ) * δ := add_le_add le_rfl hk_bound.le
    _ = (k : ℝ) * (n₀ : ℝ) * a := by dsimp only [δ]; ring

/-- **Asymptotic Bowen ball decay for constant schedules**: for continuous `f` and `0 < ε` on a
constant `MoranSchedule` (`G.n i = n₀`, `G.N i = 1`) with `1 ≤ G.M`, `G.M < n₀`,
`(n₀, 7 * ε)`-separated nonempty sets `G.S i` satisfying `Real.exp (n₀ * a) ≤ (G.S i).card`,
cylinder witnesses `z m w ∈ cylinderShadowSet G f ε y w`, and `0 ≤ s` with
`((G.hatLen 0 + G.m : ℕ) : ℝ) * s < n₀ * a`, every weak$^*$ limit `μ` along `φ`
(`Tendsto φ atTop atTop`) admits `N₀ : ℕ` such that
`(μ : Measure X) (bowenBall f n q ε) ≤ ENNReal.ofReal (Real.exp (-n * s))` for all `n ≥ N₀` and
`q : X`. -/
theorem measure_bowenBall_le_of_constant_schedule {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {G : MoranSchedule X} {f : X → X} (hf : Continuous f)
    {ε a : ℝ} (s : ℝ) (hε : 0 < ε) (hs : 0 ≤ s) {y : X} {n₀ : ℕ} (hM : 1 ≤ G.M)
    (hn_gt : G.M < n₀) (hn_eq : ∀ i, G.n i = n₀) (hN_eq : ∀ i, G.N i = 1)
    (hS : ∀ i, (G.S i).Nonempty)
    (hS_sep : ∀ i, IsMetricSeparated f Set.univ (G.n i) (7 * ε) (G.S i))
    (ha_card : ∀ i, Real.exp ((G.n i : ℝ) * a) ≤ ((G.S i).card : ℝ))
    (hgap : ((G.hatLen 0 + G.m : ℕ) : ℝ) * s < (n₀ : ℝ) * a)
    {z : (m : ℕ) → G.Prefix m → X} (hz : ∀ m w, z m w ∈ cylinderShadowSet G f ε y w)
    {μ : ProbabilityMeasure X} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (fun r ↦ moranProbMeasureWith G hS z (φ r)) atTop (𝓝 μ)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ q : X,
      (μ : Measure X) (bowenBall f n q ε) ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * s)) := by
  have hn : ∀ i, G.M < G.n i := fun i ↦ by rw [hn_eq i]; exact hn_gt
  have hN : ∀ i, 1 ≤ G.N i := fun i ↦ by rw [hN_eq i]
  obtain ⟨N₀, hratio⟩ :=
    exists_threshold_of_constant_schedule G n₀ hn_eq hN_eq hM hn_gt s hs hgap
  exact ⟨N₀, measure_bowenBall_le_of_tendsto hf hε hM hn hN hS hS_sep ha_card hz hφ hlim hratio⟩

end MeasureDecay

end Papers.arxiv_2306_05005
