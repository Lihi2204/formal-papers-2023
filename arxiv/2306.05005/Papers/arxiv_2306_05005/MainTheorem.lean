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

public import Papers.arxiv_2306_05005.DistributionMeasure

/-!
# Full Metric Mean Dimension of Non-Dense Orbit Sets

This module proves the main theorem of `arXiv:2306.05005`: for any continuous transformation
`f : X → X` with the specification property `HasSpecification f` on a compact metric space `X`,
and for every non-transitive point `z₀ : X`, the non-dense forward orbit set
`nonDenseOrbitSet f z₀` satisfies both equalities
`bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) = upperMetricMeanDim f Set.univ` and
`bowenLowerMetricMeanDim f (nonDenseOrbitSet f z₀) = lowerMetricMeanDim f Set.univ`.
It also exhibits a concrete positive-dimension witness on the two-sided full shift
`(ℤ → K, Dynamics.twoSidedShift K)` confirming joint satisfiability of all hypotheses and
non-degeneracy of `nonDenseOrbitSet f z₀`.

## Main declarations

- `Papers.arxiv_2306_05005.bowenUpperMetricMeanDim_nonDenseOrbitSet_eq`: equality of Bowen
  upper metric mean dimension on `nonDenseOrbitSet f z₀` and classical upper metric mean dimension
  on `X`.
- `Papers.arxiv_2306_05005.bowenLowerMetricMeanDim_nonDenseOrbitSet_eq`: equality of Bowen
  lower metric mean dimension on `nonDenseOrbitSet f z₀` and classical lower metric mean dimension
  on `X`.
- `Papers.arxiv_2306_05005.bowenMetricMeanDim_nonDenseOrbitSet_eq`: simultaneous upper and
  lower metric mean dimension equalities (`Theorem 1.1`).
- `Papers.arxiv_2306_05005.exists_compactSpace_nonDenseOrbitSet_theorem_witness`: concrete
  non-vacuity witness realizing all hypotheses of `Theorem 1.1` on a two-sided full shift with
  `upperMetricMeanDim = 1`.

## Source correspondence

Corresponds to Theorem 1.1 and Section 3 (`main.tex:480–578`) of
`arXiv:2306.05005`:

- Upper metric mean dimension identity (`\label{th1}`, top equation; Section 3.1.3):
  `Papers.arxiv_2306_05005.bowenUpperMetricMeanDim_nonDenseOrbitSet_eq`.
- Lower metric mean dimension identity (`\label{th1}`, bottom equation; Section 3.2):
  `Papers.arxiv_2306_05005.bowenLowerMetricMeanDim_nonDenseOrbitSet_eq`.
- Combined statement:
  `Papers.arxiv_2306_05005.bowenMetricMeanDim_nonDenseOrbitSet_eq` (strengthening the source
  "empty or equal" alternative by unconditionally dropping the empty alternative via
  `Papers.arxiv_2306_05005.nonempty_nonDenseOrbitSet_of_hasSpecification`).
-/

public section

namespace Papers.arxiv_2306_05005

open Dynamics MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

section MainTheorem

private lemma lower_bound_of_scale_params {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X → X} (hf : Continuous f) (hspec : HasSpecification f) {z₀ y : X}
    {ε₀ ε b C γ : ℝ} (hb : 0 ≤ b) (hγ_pos : 0 < γ) (hγ_lt : 2 * γ < C)
    (hy : ∀ n : ℕ, 2 * ε₀ ≤ dist y (f^[n] z₀))
    (h0 : 0 < ε) (hε₀_lt : ε < ε₀) (h1 : 7 * ε < 1)
    (hZ : bowenCarathScaleEntropy f (nonDenseOrbitSet f z₀) ε <
      ENNReal.ofReal ((b + 2 * γ) * (-Real.log (7 * ε))))
    (hsep : ∀ N_min : ℕ, ∃ n₀ ≥ N_min, ∃ S : Finset X,
      IsMetricSeparated f Set.univ n₀ (7 * ε) S ∧
      Real.exp ((n₀ : ℝ) * ((C - 3 * γ / 2) * (-Real.log (7 * ε)))) ≤ (S.card : ℝ)) :
    C - 4 * γ ≤ b := by
  obtain ⟨m, hm⟩ := hspec ε h0
  let d : ℝ := -Real.log (7 * ε)
  have hd_pos : 0 < d := neg_pos.mpr (Real.log_neg (by positivity) h1)
  let a : ℝ := (C - 3 * γ / 2) * d
  let s : ℝ := (C - 2 * γ) * d
  let δ : ℝ := a - s
  have hs_pos : 0 < s := mul_pos (sub_pos.mpr hγ_lt) hd_pos
  have hδ_pos : 0 < δ := by dsimp only [δ, a, s]; nlinarith
  let M : ℕ := max 1 (Nat.ceil (4 * ((2 * (m : ℝ) + 1) * s) / δ))
  have hM : 1 ≤ M := le_max_left _ _
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM_ceil : 4 * ((2 * (m : ℝ) + 1) * s) / δ ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hchunk_bound : (2 * (m : ℝ) + 1) * s / (M : ℝ) ≤ δ / 4 := by
    have hmul := (div_le_iff₀ hδ_pos).mp hM_ceil
    rw [div_le_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  let N_min : ℕ := max (M + 1) (Nat.ceil (4 * ((m : ℝ) * s) / δ) + 1)
  obtain ⟨n₀, hn₀_ge, S, hS_sep_one, hS_card⟩ := hsep N_min
  have hn₀_gt_M : M < n₀ := by have := le_trans (le_max_left _ _) hn₀_ge; omega
  have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr (by omega)
  have hn₀_ceil : 4 * ((m : ℝ) * s) / δ < (n₀ : ℝ) := by
    have hge : (Nat.ceil (4 * ((m : ℝ) * s) / δ) + 1 : ℕ) ≤ n₀ :=
      le_trans (le_max_right _ _) hn₀_ge
    have hlt : 4 * ((m : ℝ) * s) / δ < (Nat.ceil (4 * ((m : ℝ) * s) / δ) : ℝ) + 1 :=
      lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
    exact hlt.trans_le (by exact_mod_cast hge)
  have hm_bound : (m : ℝ) * s < (n₀ : ℝ) * (δ / 4) := by
    have hmul := (div_lt_iff₀ hδ_pos).mp hn₀_ceil
    linarith
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by
    have hpos : (0 : ℝ) < S.card := lt_of_lt_of_le (Real.exp_pos _) hS_card
    exact_mod_cast hpos)
  let G : MoranSchedule X := ⟨M, m, fun _ ↦ n₀, fun _ ↦ 1, fun _ ↦ S⟩
  have hn : ∀ i, G.M < G.n i := fun _ ↦ hn₀_gt_M
  have hN : ∀ i, 1 ≤ G.N i := fun _ ↦ le_rfl
  have hS : ∀ i, (G.S i).Nonempty := fun _ ↦ hS_ne
  have hS_sep : ∀ i, IsMetricSeparated f Set.univ (G.n i) (7 * ε) (G.S i) := fun _ ↦ hS_sep_one
  have ha_card : ∀ i, Real.exp ((G.n i : ℝ) * a) ≤ ((G.S i).card : ℝ) := fun _ ↦ hS_card
  have hgap : ((G.hatLen 0 + G.m : ℕ) : ℝ) * s < (n₀ : ℝ) * a := by
    have hdiv_le : ((n₀ - 1) / M : ℕ) * M ≤ n₀ :=
      (Nat.div_mul_le_self (n₀ - 1) M).trans (Nat.sub_le n₀ 1)
    have hdiv_real : ((G.chunks 0 - 1 : ℕ) : ℝ) ≤ (n₀ : ℝ) / (M : ℝ) := by
      refine (le_div_iff₀ hM_pos).mpr ?_
      have hchunks : G.chunks 0 = (n₀ - 1) / M + 1 := G.chunks_def 0
      rw [hchunks, Nat.add_sub_cancel]
      exact_mod_cast hdiv_le
    calc ((G.hatLen 0 + G.m : ℕ) : ℝ) * s
        = ((n₀ : ℝ) + ((G.chunks 0 - 1 : ℕ) : ℝ) * (2 * (m : ℝ) + 1) + (m : ℝ)) * s := by
            rw [MoranSchedule.hatLen_def]; push_cast; rfl
      _ = (n₀ : ℝ) * s + ((G.chunks 0 - 1 : ℕ) : ℝ) * ((2 * (m : ℝ) + 1) * s) + (m : ℝ) * s := by
            ring
      _ ≤ (n₀ : ℝ) * s + ((n₀ : ℝ) / (M : ℝ)) * ((2 * (m : ℝ) + 1) * s) + (m : ℝ) * s := by
            gcongr
      _ = (n₀ : ℝ) * s + (n₀ : ℝ) * ((2 * (m : ℝ) + 1) * s / (M : ℝ)) + (m : ℝ) * s := by
            ring
      _ ≤ (n₀ : ℝ) * s + (n₀ : ℝ) * (δ / 4) + (m : ℝ) * s := by gcongr
      _ < (n₀ : ℝ) * s + (n₀ : ℝ) * (δ / 4) + (n₀ : ℝ) * (δ / 4) := by linarith [hm_bound]
      _ < (n₀ : ℝ) * a := by
            have hmul_pos : 0 < (n₀ : ℝ) * (δ / 2) := mul_pos hn₀_pos (half_pos hδ_pos)
            dsimp only [δ]
            linarith
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let z : (k : ℕ) → G.Prefix k → X := fun _ w ↦ moranWitness G f ε y hm hM hn hN hS w
  have hz : ∀ k w, z k w ∈ cylinderShadowSet G f ε y w :=
    fun _ w ↦ moranWitness_mem G f ε y hm hM hn hN hS w
  obtain ⟨μ, φ, hφ, hlim⟩ := exists_strictMono_tendsto_moranProbMeasureWith G hS z
  have hμ_frac : (μ : Measure X) (moranFractal G f ε y) = 1 :=
    measure_moranFractal_eq_one_of_tendsto hS hz hφ.tendsto_atTop hlim
  have hμ_pos : 0 < (μ : Measure X) (moranFractal G f ε y) := by
    rw [hμ_frac]; exact zero_lt_one
  obtain ⟨N₀, hball⟩ := measure_bowenBall_le_of_constant_schedule hf s h0 hs_pos.le hM hn₀_gt_M
    (fun _ ↦ rfl) (fun _ ↦ rfl) hS hS_sep ha_card hgap hz hφ.tendsto_atTop hlim
  let s_nn : ℝ≥0 := ⟨s, hs_pos.le⟩
  have hcarath_frac : (s_nn : ℝ≥0∞) ≤ bowenCarathScaleEntropy f (moranFractal G f ε y) ε :=
    bowenCarathScaleEntropy_ge_of_measure_bowenBall_le hμ_pos one_ne_zero ENNReal.one_ne_top
      (s := s_nn) (N := N₀) (ε := ε) fun n hn₀ q _ ↦
        (hball n hn₀ q).trans_eq <| by
          rw [one_mul]
          exact congrArg (fun r : ℝ ↦ ENNReal.ofReal (Real.exp r)) <| by
            change -(n : ℝ) * s = -s * (n : ℝ)
            rw [neg_mul, neg_mul, mul_comm]
  have hy2 : ∀ q : ℕ, 2 * ε ≤ dist y (f^[q] z₀) := fun q ↦ by
    have hq := hy q
    linarith
  have hsub : moranFractal G f ε y ⊆ nonDenseOrbitSet f z₀ :=
    moranFractal_subset_nonDenseOrbitSet hf h0 hM hn hN hy2
  have hcarath_E : (s_nn : ℝ≥0∞) ≤ bowenCarathScaleEntropy f (nonDenseOrbitSet f z₀) ε :=
    hcarath_frac.trans (bowenCarathScaleEntropy_mono_subset hsub ε)
  have henn_lt : ENNReal.ofReal s < ENNReal.ofReal ((b + 2 * γ) * d) := by
    have hs_eq : (s_nn : ℝ≥0∞) = ENNReal.ofReal s := (ENNReal.ofReal_coe_nnreal).symm
    exact hs_eq ▸ lt_of_le_of_lt hcarath_E hZ
  have hreal_lt : s < (b + 2 * γ) * d :=
    (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by linarith) hd_pos)).mp henn_lt
  have hmul_lt : (C - 2 * γ) * d < (b + 2 * γ) * d := hreal_lt
  have hc_lt : C - 2 * γ < b + 2 * γ := (mul_lt_mul_iff_left₀ hd_pos).mp hmul_lt
  linarith

/-- **Main theorem (upper metric mean dimension)**: for any continuous map `f : X → X` with
`HasSpecification f` on a compact metric space `X` and any non-transitive point `z₀ : X`,
`bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) = upperMetricMeanDim f Set.univ`. -/
theorem bowenUpperMetricMeanDim_nonDenseOrbitSet_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X → X} (hf : Continuous f) (hspec : HasSpecification f) {z₀ : X}
    (hz₀ : ¬ IsTransitivePoint f z₀) :
    bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) = upperMetricMeanDim f Set.univ := by
  refine le_antisymm (bowenUpperMetricMeanDim_nonDenseOrbitSet_le hf z₀) ?_
  by_contra! hlt
  obtain ⟨y, ε₀, hε₀, hy⟩ := exists_dist_ge_of_not_isTransitivePoint hz₀
  have hB_lt_top : bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) < ⊤ :=
    lt_of_lt_of_le hlt le_top
  lift bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) to ℝ≥0 using hB_lt_top.ne with b_nn hb_eq
  let b : ℝ := (b_nn : ℝ)
  have hb_nn : 0 ≤ b := b_nn.coe_nonneg
  have hB_eq : bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) = ENNReal.ofReal b := by
    rw [← hb_eq, ENNReal.ofReal_coe_nnreal]
  obtain ⟨m, hm1, hm2⟩ := exists_between hlt
  lift m to ℝ≥0 using (hm2.trans_le le_top).ne with c_nn hc_eq
  let C : ℝ := (c_nn : ℝ)
  have hbc : b < C := ENNReal.coe_lt_coe.mp hm1
  have hC_lt : ENNReal.ofReal C < upperMetricMeanDim f Set.univ := by
    dsimp only [C]; rw [ENNReal.ofReal_coe_nnreal]; exact hm2
  let γ : ℝ := (C - b) / 5
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  have hγ_lt : 2 * γ < C := by dsimp only [γ]; linarith
  obtain ⟨ε, h0, hε₀_lt, h1, hZ, hsep⟩ :=
    exists_scale_params_of_lt_upperMetricMeanDim hε₀ hb_nn hγ_pos hC_lt hB_eq
  have hle := lower_bound_of_scale_params hf hspec hb_nn hγ_pos hγ_lt hy h0 hε₀_lt h1
    hZ hsep
  have hlt' : b < C - 4 * γ := by dsimp only [γ]; linarith
  linarith

/-- **Main theorem (lower metric mean dimension)**: for any continuous map `f : X → X` with
`HasSpecification f` on a compact metric space `X` and any non-transitive point `z₀ : X`,
`bowenLowerMetricMeanDim f (nonDenseOrbitSet f z₀) = lowerMetricMeanDim f Set.univ`. -/
theorem bowenLowerMetricMeanDim_nonDenseOrbitSet_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X → X} (hf : Continuous f) (hspec : HasSpecification f) {z₀ : X}
    (hz₀ : ¬ IsTransitivePoint f z₀) :
    bowenLowerMetricMeanDim f (nonDenseOrbitSet f z₀) = lowerMetricMeanDim f Set.univ := by
  refine le_antisymm (bowenLowerMetricMeanDim_nonDenseOrbitSet_le hf z₀) ?_
  by_contra! hlt
  obtain ⟨y, ε₀, hε₀, hy⟩ := exists_dist_ge_of_not_isTransitivePoint hz₀
  have hB_lt_top : bowenLowerMetricMeanDim f (nonDenseOrbitSet f z₀) < ⊤ :=
    lt_of_lt_of_le hlt le_top
  lift bowenLowerMetricMeanDim f (nonDenseOrbitSet f z₀) to ℝ≥0 using hB_lt_top.ne with b_nn hb_eq
  let b : ℝ := (b_nn : ℝ)
  have hb_nn : 0 ≤ b := b_nn.coe_nonneg
  have hB_eq : bowenLowerMetricMeanDim f (nonDenseOrbitSet f z₀) = ENNReal.ofReal b := by
    rw [← hb_eq, ENNReal.ofReal_coe_nnreal]
  obtain ⟨m, hm1, hm2⟩ := exists_between hlt
  lift m to ℝ≥0 using (hm2.trans_le le_top).ne with c_nn hc_eq
  let C : ℝ := (c_nn : ℝ)
  have hbc : b < C := ENNReal.coe_lt_coe.mp hm1
  have hC_lt : ENNReal.ofReal C < lowerMetricMeanDim f Set.univ := by
    dsimp only [C]; rw [ENNReal.ofReal_coe_nnreal]; exact hm2
  let γ : ℝ := (C - b) / 5
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  have hγ_lt : 2 * γ < C := by dsimp only [γ]; linarith
  obtain ⟨ε, h0, hε₀_lt, h1, hZ, hsep⟩ :=
    exists_scale_params_of_lt_lowerMetricMeanDim hε₀ hb_nn hγ_pos hC_lt hB_eq
  have hle := lower_bound_of_scale_params hf hspec hb_nn hγ_pos hγ_lt hy h0 hε₀_lt h1
    hZ hsep
  have hlt' : b < C - 4 * γ := by dsimp only [γ]; linarith
  linarith

/-- **Main theorem (combined upper and lower metric mean dimension)**: for any continuous
transformation `f : X → X` with `HasSpecification f` on a compact metric space `X` and any
non-transitive point `z₀ : X`, the non-dense forward orbit set `nonDenseOrbitSet f z₀` carries both
full Bowen upper metric mean dimension and full Bowen lower metric mean dimension. -/
theorem bowenMetricMeanDim_nonDenseOrbitSet_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X → X} (hf : Continuous f) (hspec : HasSpecification f) {z₀ : X}
    (hz₀ : ¬ IsTransitivePoint f z₀) :
    bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) = upperMetricMeanDim f Set.univ ∧
      bowenLowerMetricMeanDim f (nonDenseOrbitSet f z₀) = lowerMetricMeanDim f Set.univ :=
  ⟨bowenUpperMetricMeanDim_nonDenseOrbitSet_eq hf hspec hz₀,
    bowenLowerMetricMeanDim_nonDenseOrbitSet_eq hf hspec hz₀⟩

/-- **Main theorem (`Theorem 1.1`, literal disjunction form)**:
either `nonDenseOrbitSet f z₀ = ∅` or `nonDenseOrbitSet f z₀` carries both full Bowen upper and
full Bowen lower metric mean dimension. -/
theorem bowenMetricMeanDim_nonDenseOrbitSet_eq_or_empty {X : Type*} [MetricSpace X]
    [CompactSpace X] {f : X → X} (hf : Continuous f) (hspec : HasSpecification f) {z₀ : X}
    (hz₀ : ¬ IsTransitivePoint f z₀) :
    nonDenseOrbitSet f z₀ = ∅ ∨
      (bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) = upperMetricMeanDim f Set.univ ∧
        bowenLowerMetricMeanDim f (nonDenseOrbitSet f z₀) = lowerMetricMeanDim f Set.univ) :=
  Or.inr (bowenMetricMeanDim_nonDenseOrbitSet_eq hf hspec hz₀)

end MainTheorem

section Witness

private lemma upperMetricMeanDim_twoSidedShift_eq_zero_of_subsingleton {K : Type*} [MetricSpace K]
    [CompactSpace K] [Subsingleton K] :
    @upperMetricMeanDim (ℤ → K) (shiftWeightedMetricSpace K).toPseudoMetricSpace
      (twoSidedShift K) Set.univ = 0 := by
  change @upperMetricMeanDim (ℤ → K) (shiftWeightedPseudoMetricSpace K)
    (twoSidedShift K) Set.univ = 0
  rw [upperMetricMeanDim_twoSidedShift_weighted K]
  exact Set.finite_univ.upperBoxDim_eq_zero

/-- **Intended-domain non-vacuity witness**: there exists a compact metric dynamical system
`(ℤ → K, Dynamics.twoSidedShift K)` under `Dynamics.shiftWeightedMetricSpace K` together with a
non-transitive point `z₀` such that all hypotheses of
`Papers.arxiv_2306_05005.bowenMetricMeanDim_nonDenseOrbitSet_eq` hold simultaneously,
`nonDenseOrbitSet` is nonempty, and
`bowenUpperMetricMeanDim (twoSidedShift K) (nonDenseOrbitSet (twoSidedShift K) z₀) = 1`. -/
theorem exists_compactSpace_nonDenseOrbitSet_theorem_witness :
    ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K) (z₀ x₁ : ℤ → K),
      let _ : MetricSpace (ℤ → K) := shiftWeightedMetricSpace K
      Continuous (twoSidedShift K) ∧
      HasSpecification ⇑(twoSidedShift K) ∧
      ¬ IsTransitivePoint ⇑(twoSidedShift K) z₀ ∧
      x₁ ∈ nonDenseOrbitSet (twoSidedShift K) z₀ ∧
      bowenUpperMetricMeanDim (twoSidedShift K) (nonDenseOrbitSet (twoSidedShift K) z₀) = 1 ∧
      bowenLowerMetricMeanDim (twoSidedShift K) (nonDenseOrbitSet (twoSidedShift K) z₀) =
        lowerMetricMeanDim (twoSidedShift K) Set.univ := by
  obtain ⟨K, mK, cK, neK, hdim⟩ := exists_compactSpace_upperMetricMeanDim_twoSidedShift_eq_one
  have hnt : Nontrivial K := by
    by_contra! hsub
    have h0 := upperMetricMeanDim_twoSidedShift_eq_zero_of_subsingleton (K := K)
    rw [h0] at hdim
    exact zero_ne_one hdim
  obtain ⟨e₀, e₁, hne⟩ := exists_pair_ne K
  let _ : MetricSpace (ℤ → K) := shiftWeightedMetricSpace K
  let z₀ : ℤ → K := Function.const ℤ e₀
  let x₁ : ℤ → K := Function.const ℤ e₁
  have hcont : Continuous ⇑(twoSidedShift K) := (twoSidedShift K).continuous
  have hspec : HasSpecification ⇑(twoSidedShift K) := hasSpecification_twoSidedShift_weighted K
  have hfix₀ : ∀ n : ℕ, (⇑(twoSidedShift K))^[n] z₀ = z₀ := fun n ↦
    funext fun k ↦ twoSidedShift_iterate_apply n z₀ k
  have hfix₁ : ∀ n : ℕ, (⇑(twoSidedShift K))^[n] x₁ = x₁ := fun n ↦
    funext fun k ↦ twoSidedShift_iterate_apply n x₁ k
  have hne_pt : x₁ ≠ z₀ := fun heq ↦ hne.symm (congrFun heq 0)
  have hclos₀ : forwardOrbitClosure (⇑(twoSidedShift K)) z₀ = {z₀} := by
    rw [forwardOrbitClosure_def, forwardOrbit_def]
    have hrng : (Set.range fun n : ℕ ↦ (⇑(twoSidedShift K))^[n] z₀) = {z₀} := by
      ext x; simp [hfix₀]
    rw [hrng, closure_singleton]
  have hclos₁ : forwardOrbitClosure (⇑(twoSidedShift K)) x₁ = {x₁} := by
    rw [forwardOrbitClosure_def, forwardOrbit_def]
    have hrng : (Set.range fun n : ℕ ↦ (⇑(twoSidedShift K))^[n] x₁) = {x₁} := by
      ext x; simp [hfix₁]
    rw [hrng, closure_singleton]
  have hz₀ : ¬ IsTransitivePoint ⇑(twoSidedShift K) z₀ := by
    rw [not_isTransitivePoint_iff_forwardOrbitClosure_ne_univ, hclos₀]
    intro heq
    have hx : x₁ ∈ ({z₀} : Set (ℤ → K)) := by rw [heq]; trivial
    exact hne_pt (Set.mem_singleton_iff.mp hx)
  have hx₁ : x₁ ∈ nonDenseOrbitSet (twoSidedShift K) z₀ := by
    rw [mem_nonDenseOrbitSet_iff, hclos₁]
    exact fun hmem ↦ hne_pt.symm (Set.mem_singleton_iff.mp hmem)
  obtain ⟨hup, hlo⟩ := bowenMetricMeanDim_nonDenseOrbitSet_eq hcont hspec hz₀
  refine ⟨K, mK, cK, z₀, x₁, hcont, hspec, hz₀, hx₁, hup.trans ?_, hlo⟩
  simpa using hdim

end Witness

end Papers.arxiv_2306_05005
