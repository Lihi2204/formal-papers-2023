module

/- Source paper attribution (adapted work):
   Adapted from: Pavlina K. Jordanova, Mladen Savov, Assen Tchorbadjieff, and Milan Stehlík,
   "Mixed Poisson process with Stacy mixing variable - Working version",
   arXiv:2303.10226 (v1), https://arxiv.org/abs/2303.10226.
   Copyright (c) 2023 Pavlina K. Jordanova, Mladen Savov, Assen Tchorbadjieff, Milan Stehlík,
   licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: provided "as-is" without warranties of any kind (CC BY 4.0, Sec. 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2303_10226.ErlangStacy
public import Papers.arxiv_2303_10226.MixedPoissonStacyProcess

/-!
# Arrival and Inter-Arrival Renewal Laws of the Mixed Poisson–Stacy Process

Formalization of the renewal-process parts of Theorem 3 — specifically items (i) and (j) governing
the inter-arrival times `τ₁, τ₂, …` and arrival times `T_n = τ₁ + ⋯ + τ_n` of a Mixed Poisson–Stacy
(MPPS) counting process — from Section 3 of Jordanova, Savov, Tchorbadjieff, and Stehlík,
*Mixed Poisson process with Stacy mixing variable - Working version* (`arXiv:2303.10226v1`,
lines 368–372, 390–392, 420–423).

1. **Sample-path lifting and canonical linear-time MPPS renewal laws (`lam = id`)**:
   - Almost-sure sample-path monotonicity and right-continuity of `mppsProcess N₁ ξ lam`, together
     with a general lifting lemma showing that any almost-surely monotone `IsMPPSProcess` agrees
     almost surely on all arrival and inter-arrival functionals with its `mppsProcess` realization
     (and agrees pathwise on `[0, ∞)` whenever right-continuous).
   - Joint Exp-Stacy-II distribution of `(τ₁, …, τ_k)`, marginal `Exp-St(α, β; c)` law of every
     `τ_k`, strict pairwise dependence `¬ IndepFun τ_i τ_j` (`i ≠ j`) and non-independence
     `¬ iIndepFun τ` for all valid parameters `(α, β, c)` (with no moment assumptions), and
     `Erlang-St(n; α, β; c)` law of the `n`-th arrival time `T_n` (`0 < n`).
2. **General unbounded deterministic time-changes (`IsTimeChangeFunction lam`, `lam(t) → ∞`)**:
   - Exact deterministic time-scale identity `lam (T_n(ω)) = T_n^{id}(ω)` for all `ω` and `n`,
     showing that the `lam`-transformed arrival times `lam ∘ T_n` follow `Erlang-St(n; α, β; c)`
     and the `lam`-transformed inter-arrival increments `lam ∘ T_{k+1} - lam ∘ T_k` are
     dependent and `Exp-St(α, β; c)` distributed (matching the simulation transformation in the
     Appendix of `arXiv:2303.10226v1`, lines 478–481).
3. **Counterexample for unscaled arrival/inter-arrival times when `lam(t) ≠ t`**:
   - At `α = 1`, `β = 1`, `c = 1`, and `lam(t) = 2 * t` on `canonicalMPPSMeasure 1 1 1`, all
     standing hypotheses of Theorem 3 hold, yet `ℙ(T₁ > 1) = 1 / 3` whereas `Exp-St(1, 1; 1)` and
     `Erlang-St(1; 1, 1; 1)` assign mass `1 / 2` to `(1, ∞)`.

## Main declarations

* `Papers.arxiv_2303_10226.ae_monotoneOn_mppsProcess`,
  `Papers.arxiv_2303_10226.ae_continuousWithinAt_mppsProcess`,
  `Papers.arxiv_2303_10226.ae_all_eq_of_ae_eq_of_rightContinuous`,
  `Papers.arxiv_2303_10226.ae_countingArrival_eq_of_ae_eq_of_monotoneOn`: sample-path regularity
  and
  pointwise-to-pathwise / arrival lifting.
* `Papers.arxiv_2303_10226.hasCondDistrib_countingInterArrival_mppsProcess_id`,
  `Papers.arxiv_2303_10226.hasLaw_countingInterArrival_vec_mppsProcess_id`,
  `Papers.arxiv_2303_10226.hasLaw_countingInterArrival_mppsProcess_id`,
  `Papers.arxiv_2303_10226.not_indepFun_countingInterArrival_mppsProcess_id`,
  `Papers.arxiv_2303_10226.not_iIndepFun_countingInterArrival_mppsProcess_id`,
  `Papers.arxiv_2303_10226.hasLaw_countingArrival_mppsProcess_id`: Theorem 3(i, j) for
  `mppsProcess N₁ ξ id`.
* `Papers.arxiv_2303_10226.IsMPPSProcess.hasLaw_countingInterArrival`,
  `Papers.arxiv_2303_10226.IsMPPSProcess.not_indepFun_countingInterArrival`,
  `Papers.arxiv_2303_10226.IsMPPSProcess.not_iIndepFun_countingInterArrival`,
  `Papers.arxiv_2303_10226.IsMPPSProcess.hasLaw_countingArrival`: Theorem 3(i, j) for any a.s.
  monotone
  `IsMPPSProcess N α β c id P`.
* `Papers.arxiv_2303_10226.countingArrival_mppsProcess_lam`,
  `Papers.arxiv_2303_10226.hasLaw_lam_countingArrival_mppsProcess`,
  `Papers.arxiv_2303_10226.hasLaw_lam_interArrival_mppsProcess`,
  `Papers.arxiv_2303_10226.not_indepFun_lam_interArrival_mppsProcess`: general `lam`-rescaled
  Theorem
  3(i, j) for unbounded `IsTimeChangeFunction lam`.
* `Papers.arxiv_2303_10226.measureReal_Ioi_one_countingArrival_two_mul`,
  `Papers.arxiv_2303_10226.measureReal_Ioi_one_expStacyMeasure_one_one_one`,
  `Papers.arxiv_2303_10226.erratum_theorem3i_not_hasLaw_two_mul`,
  `Papers.arxiv_2303_10226.erratum_theorem3j_not_hasLaw_two_mul`: counterexample for
  `lam(t) = 2 * t`.

## Source correspondence

* `arXiv_2023.tex` (`arXiv:2303.10226v1`, Section 3):
  - Inter-arrival and arrival definitions (lines 368–370):
    `Papers.arxiv_2303_10226.countingArrival`,
    `Papers.arxiv_2303_10226.countingInterArrival`,
    `Papers.arxiv_2303_10226.countingArrival_eq_sum_countingInterArrival` (imported from
    `Papers.arxiv_2303_10226.PoissonCounting`) and
    `Papers.arxiv_2303_10226.countingArrival_eq_sum_fin_countingInterArrival`.
  - Theorem 3(i) (lines 390, 420):
    `Papers.arxiv_2303_10226.hasLaw_countingInterArrival_mppsProcess_id`,
    `Papers.arxiv_2303_10226.not_indepFun_countingInterArrival_mppsProcess_id`,
    `Papers.arxiv_2303_10226.IsMPPSProcess.hasLaw_countingInterArrival`,
    `Papers.arxiv_2303_10226.IsMPPSProcess.not_indepFun_countingInterArrival`,
    `Papers.arxiv_2303_10226.hasLaw_lam_interArrival_mppsProcess`,
    `Papers.arxiv_2303_10226.not_indepFun_lam_interArrival_mppsProcess`.
  - Theorem 3(j) (lines 391, 422):
    `Papers.arxiv_2303_10226.hasLaw_countingArrival_mppsProcess_id`,
    `Papers.arxiv_2303_10226.IsMPPSProcess.hasLaw_countingArrival`,
    `Papers.arxiv_2303_10226.hasLaw_lam_countingArrival_mppsProcess`.

## Formalization notes

* **Theorem 3(i, j) time-scale specialization (lines 371, 390–391, 420–423)**: Theorem 3 states
  items (i) and (j) under a general deterministic time-change function `λ : [0, ∞) → [0, ∞)`,
  while the proofs on lines 420–423 invoke homogeneous Poisson exponential/Erlang waiting times,
  which apply directly in the linear-time case `λ(t) = t` (or after applying `λ` to the arrival
  times `T_n` when `λ(t) → ∞`, as in the Appendix simulation `T = TL^(1/2)` for `λ(t) = t^2` on
  line 481). For `λ(t) = 2 * t` at `α = β = c = 1`, `ℙ(T₁ > 1) = 1 / 3 ≠ 1 / 2`
  (`erratum_theorem3i_not_hasLaw_two_mul`, `erratum_theorem3j_not_hasLaw_two_mul`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_10226

open ProbabilityTheory

/-! ### 1. Sample-path regularity and arrival lifting for MPPS processes -/

/-- Telescoping sum of `countingInterArrival` indexed over `Fin n`. -/
theorem countingArrival_eq_sum_fin_countingInterArrival {Ω : Type*} (M : ℝ → Ω → ℕ) (n : ℕ)
    (ω : Ω) :
    countingArrival M n ω = ∑ k : Fin n, countingInterArrival M k ω := by
  rw [countingArrival_eq_sum_countingInterArrival, ← Fin.sum_univ_eq_sum_range]

private lemma toNNReal_mul_mono_of_nonneg (r : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (r * x).toNNReal ≤ (r * y).toNNReal := by
  rcases le_or_gt 0 r with hr | hr
  · exact Real.toNNReal_mono (mul_le_mul_of_nonneg_left hxy hr)
  · rw [Real.toNNReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hr.le hx),
      Real.toNNReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hr.le (hx.trans hxy))]

/-- Almost-sure monotonicity on `[0, ∞)` of `mppsProcess N₁ ξ lam`. -/
theorem ae_monotoneOn_mppsProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {lam : ℝ → ℝ}
    (hlam : IsTimeChangeFunction lam) (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P) :
    ∀ᵐ ω ∂P, MonotoneOn (fun t ↦ mppsProcess N₁ ξ lam t ω) (Ici 0) := by
  filter_upwards [hN₁.ae_monotone] with ω hmono a ha b hb hab
  dsimp only
  rw [mppsProcess_def, mppsProcess_def]
  exact hmono (toNNReal_mul_mono_of_nonneg (ξ ω) (hlam.nonneg ha)
    (hlam.strictMonoOn.monotoneOn ha hb hab))

/-- Almost-sure right-continuity on `[0, ∞)` of `mppsProcess N₁ ξ lam`. -/
theorem ae_continuousWithinAt_mppsProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {lam : ℝ → ℝ}
    (hlam : IsTimeChangeFunction lam) (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P) :
    ∀ᵐ ω ∂P, ∀ t ≥ 0, ContinuousWithinAt (fun s ↦ mppsProcess N₁ ξ lam s ω) (Ici t) t := by
  filter_upwards [hN₁.ae_continuousWithinAt] with ω hrc t ht
  simp_rw [mppsProcess_def]
  have hlam_at : ContinuousWithinAt lam (Ici t) t :=
    (hlam.continuousOn t ht).mono (Ici_subset_Ici.mpr ht)
  have hinner : ContinuousWithinAt (fun s : ℝ ↦ (ξ ω * lam s).toNNReal) (Ici t) t :=
    continuous_real_toNNReal.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_const.mul hlam_at)
  exact ContinuousWithinAt.comp (g := fun u : ℝ≥0 ↦ N₁ u ω)
    (f := fun s : ℝ ↦ (ξ ω * lam s).toNNReal) (hrc (ξ ω * lam t).toNNReal) hinner
    fun s (hs : t ≤ s) ↦ toNNReal_mul_mono_of_nonneg (ξ ω) (hlam.nonneg ht)
      (hlam.strictMonoOn.monotoneOn ht (ht.trans hs) hs)

/-- Two almost-surely right-continuous `ℕ`-valued processes on `[0, ∞)` that agree almost surely at
each fixed time `t ≥ 0` agree pathwise on `[0, ∞)` almost surely. -/
theorem ae_all_eq_of_ae_eq_of_rightContinuous {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M M' : ℝ → Ω → ℕ} (hae : ∀ t ≥ 0, M t =ᵐ[P] M' t)
    (hrc : ∀ᵐ ω ∂P, ∀ t ≥ 0, ContinuousWithinAt (fun s ↦ M s ω) (Ici t) t)
    (hrc' : ∀ᵐ ω ∂P, ∀ t ≥ 0, ContinuousWithinAt (fun s ↦ M' s ω) (Ici t) t) :
    ∀ᵐ ω ∂P, ∀ t ≥ 0, M t ω = M' t ω := by
  have hrat : ∀ᵐ ω ∂P, ∀ q : {q : ℚ // 0 ≤ q}, M (q.1 : ℝ) ω = M' (q.1 : ℝ) ω :=
    ae_all_iff.mpr fun q ↦ hae (q.1 : ℝ) (Rat.cast_nonneg.mpr q.2)
  filter_upwards [hrat, hrc, hrc'] with ω hq h1 h2 t ht
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.mem_nhdsWithin_iff.mp
    (h1 t ht ((isOpen_discrete {M t ω}).mem_nhds rfl))
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.mem_nhdsWithin_iff.mp
    (h2 t ht ((isOpen_discrete {M' t ω}).mem_nhds rfl))
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  obtain ⟨q, hqt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ)
  have hq0 : 0 ≤ q := Rat.cast_nonneg.mp (ht.trans hqt.le)
  have hdist : dist (q : ℝ) t < min δ₁ δ₂ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hqt)]; linarith
  have hm1 : M (q : ℝ) ω = M t ω :=
    hb₁ ⟨Metric.mem_ball.mpr (hdist.trans_le (min_le_left _ _)), hqt.le⟩
  have hm2 : M' (q : ℝ) ω = M' t ω :=
    hb₂ ⟨Metric.mem_ball.mpr (hdist.trans_le (min_le_right _ _)), hqt.le⟩
  exact hm1.symm.trans ((hq ⟨q, hq0⟩).trans hm2)

/-- Deterministic rational-grid invariance of `countingArrival` on monotone paths on `[0, ∞)`. -/
private lemma countingArrival_eq_of_rat_eq {Ω : Type*} {M M' : ℝ → Ω → ℕ} {ω : Ω}
    (hmono : MonotoneOn (fun t ↦ M t ω) (Ici 0))
    (hmono' : MonotoneOn (fun t ↦ M' t ω) (Ici 0))
    (hq : ∀ q : {q : ℚ // 0 ≤ q}, M (q.1 : ℝ) ω = M' (q.1 : ℝ) ω) (n : ℕ) :
    countingArrival M n ω = countingArrival M' n ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hex_rat (W : ℝ → Ω → ℕ) (hmW : MonotoneOn (fun t ↦ W t ω) (Ici 0)) :
        (∃ t ≥ 0, n ≤ W t ω) ↔ ∃ q : {q : ℚ // 0 ≤ q}, n ≤ W (q.1 : ℝ) ω := by
      refine ⟨fun ⟨t, ht0, htn⟩ ↦ ?_, fun ⟨q, hqn⟩ ↦ ⟨(q.1 : ℝ), Rat.cast_nonneg.mpr q.2, hqn⟩⟩
      obtain ⟨q, hqt⟩ := exists_rat_gt t
      have hq0 : 0 ≤ (q : ℝ) := ht0.trans hqt.le
      exact ⟨⟨q, Rat.cast_nonneg.mp hq0⟩, htn.trans (hmW ht0 hq0 hqt.le)⟩
    have hex_eq : (∃ t ≥ 0, n ≤ M t ω) ↔ (∃ t ≥ 0, n ≤ M' t ω) := by
      rw [hex_rat M hmono, hex_rat M' hmono']
      exact exists_congr fun q ↦ by rw [hq q]
    by_cases hex : ∃ t ≥ 0, n ≤ M t ω
    · have hex' := hex_eq.mp hex
      rw [countingArrival_of_exists hn.ne' hex, countingArrival_of_exists hn.ne' hex']
      let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ n ≤ M t ω}
      let S' : Set ℝ := {t : ℝ | 0 ≤ t ∧ n ≤ M' t ω}
      have hSne : S.Nonempty := by obtain ⟨t, ht0, htn⟩ := hex; exact ⟨t, ht0, htn⟩
      have hS'ne : S'.Nonempty := by obtain ⟨t, ht0, htn⟩ := hex'; exact ⟨t, ht0, htn⟩
      have hbdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
      have hbdd' : BddBelow S' := ⟨0, fun _ ht ↦ ht.1⟩
      refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
        (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
      · obtain ⟨t, htS', ht_lt⟩ := (csInf_lt_iff hbdd' hS'ne).mp (lt_add_of_pos_right _ hε)
        obtain ⟨q, hqt, hq_lt⟩ := exists_rat_btwn ht_lt
        have hq0 : 0 ≤ (q : ℝ) := htS'.1.trans hqt.le
        have hqM : n ≤ M (q : ℝ) ω := by
          rw [hq ⟨q, Rat.cast_nonneg.mp hq0⟩]
          exact htS'.2.trans (hmono' htS'.1 hq0 hqt.le)
        exact (csInf_le hbdd ⟨hq0, hqM⟩).trans_lt hq_lt
      · obtain ⟨t, htS, ht_lt⟩ := (csInf_lt_iff hbdd hSne).mp (lt_add_of_pos_right _ hε)
        obtain ⟨q, hqt, hq_lt⟩ := exists_rat_btwn ht_lt
        have hq0 : 0 ≤ (q : ℝ) := htS.1.trans hqt.le
        have hqM' : n ≤ M' (q : ℝ) ω := by
          rw [← hq ⟨q, Rat.cast_nonneg.mp hq0⟩]
          exact htS.2.trans (hmono htS.1 hq0 hqt.le)
        exact (csInf_le hbdd' ⟨hq0, hqM'⟩).trans_lt hq_lt
    · rw [countingArrival_of_not_exists hex, countingArrival_of_not_exists (mt hex_eq.mpr hex)]

/-- Almost-sure equality of all arrival and inter-arrival times for any two counting processes that
are almost surely monotone on `[0, ∞)` and agree almost surely at each fixed `t ≥ 0`. -/
theorem ae_countingArrival_eq_of_ae_eq_of_monotoneOn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M M' : ℝ → Ω → ℕ} (hae : ∀ t ≥ 0, M t =ᵐ[P] M' t)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun t ↦ M t ω) (Ici 0))
    (hmono' : ∀ᵐ ω ∂P, MonotoneOn (fun t ↦ M' t ω) (Ici 0)) :
    ∀ᵐ ω ∂P, (∀ n : ℕ, countingArrival M n ω = countingArrival M' n ω) ∧
      (∀ k : ℕ, countingInterArrival M k ω = countingInterArrival M' k ω) := by
  have hrat : ∀ᵐ ω ∂P, ∀ q : {q : ℚ // 0 ≤ q}, M (q.1 : ℝ) ω = M' (q.1 : ℝ) ω :=
    ae_all_iff.mpr fun q ↦ hae (q.1 : ℝ) (Rat.cast_nonneg.mpr q.2)
  filter_upwards [hrat, hmono, hmono'] with ω hq hm hm'
  have harr (n : ℕ) : countingArrival M n ω = countingArrival M' n ω :=
    countingArrival_eq_of_rat_eq hm hm' hq n
  exact ⟨harr, fun k ↦ by rw [countingInterArrival_def, countingInterArrival_def, harr, harr]⟩

/-! ### 2. Arrival and inter-arrival laws for the linear-time MPPS process (`lam = id`) -/

/-- Joint conditional `iidExpRateKernel k` law of the first `k` inter-arrival times of
`mppsProcess N₁ ξ id` given `ξ`. -/
theorem hasCondDistrib_countingInterArrival_mppsProcess_id {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ}
    (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P)
    (hind : IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P)
    (hξ : AEMeasurable ξ P) (hξ_pos : ∀ᵐ ω ∂P, 0 < ξ ω) (k : ℕ) :
    HasCondDistrib (fun ω (i : Fin k) ↦ countingInterArrival (mppsProcess N₁ ξ id) i ω)
      ξ (iidExpRateKernel k) P := by
  have hbase := hasCondDistrib_countingInterArrival_iidExpRateKernel hN₁ hind hξ hξ_pos k
  have heq : (fun ω (i : Fin k) ↦ countingInterArrival (mppsProcess N₁ ξ id) i ω) =
      fun ω (i : Fin k) ↦
        countingInterArrival (fun t ω' ↦ N₁ (ξ ω' * max t 0).toNNReal ω') i ω := by
    ext ω i
    exact countingInterArrival_congr_nonneg
      (fun t ht ↦ by simp [max_eq_left ht]) i
  rwa [heq]

/-- Joint `Exp-Stacy-II(α, β; c)` law of the first `k` inter-arrival times (`0 < k`) of
`mppsProcess N₁ ξ id`. -/
theorem hasLaw_countingInterArrival_vec_mppsProcess_id {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {α β c : ℝ} {k : ℕ}
    (hk : 0 < k) (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P) (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hind : IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P) :
    HasLaw (fun ω (i : Fin k) ↦ countingInterArrival (mppsProcess N₁ ξ id) i ω)
      (multivariateExpStacyIIMeasure k α β c) P :=
  hasLaw_multivariateExpStacyIIMeasure_of_hasCondDistrib hk hα hβ hc hξ
    (hasCondDistrib_countingInterArrival_mppsProcess_id hN₁ hind hξ.aemeasurable
      (ae_pos_of_hasLaw_stacyMeasure hξ) k)

/-- **Theorem 3(i) (marginal `Exp-St(α, β; c)` law, `mppsProcess` form)**: every inter-arrival time
`countingInterArrival (mppsProcess N₁ ξ id) k` has law `expStacyMeasure α β c`. -/
theorem hasLaw_countingInterArrival_mppsProcess_id {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P) (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hind : IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P) (k : ℕ) :
    HasLaw (countingInterArrival (mppsProcess N₁ ξ id) k) (expStacyMeasure α β c) P := by
  have hcond := hasCondDistrib_countingInterArrival_mppsProcess_id hN₁ hind hξ.aemeasurable
    (ae_pos_of_hasLaw_stacyMeasure hξ) (k + 1)
  simpa using hasLaw_coord_expStacyMeasure_of_hasCondDistrib hα hβ hc hξ hcond (Fin.last k)

private lemma expMeasure_Ioi_one {x : ℝ} (hx : 0 < x) :
    expMeasure x (Ioi (1 : ℝ)) = ENNReal.ofReal (Real.exp (-x)) := by
  have hprob : IsProbabilityMeasure (expMeasure x) := isProbabilityMeasure_expMeasure hx
  have hreal : (expMeasure x).real (Ioi 1) = Real.exp (-x) := by
    have h := TauCeti.Probability.measureReal_Ioi_gammaMeasure zero_lt_one hx 1
    rw [mul_one, TauCeti.regularizedGamma_one hx.le, sub_sub_cancel] at h
    exact h
  rw [measureReal_def] at hreal
  rw [← hreal, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma strict_jensen_exp_neg_stacyMeasure {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc : c ≠ 0) :
    (∫ x, Real.exp (-x) ∂stacyMeasure α β c) ^ 2 ≠
      ∫ x, (Real.exp (-x)) ^ 2 ∂stacyMeasure α β c := by
  intro heq
  let μ : Measure ℝ := stacyMeasure α β c
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_stacyMeasure hα hβ hc
  let m : ℝ := ∫ x, Real.exp (-x) ∂μ
  have hg_int : Integrable (fun x : ℝ ↦ Real.exp (-x)) μ := by
    simpa using integrable_exp_neg_mul_stacyMeasure α β c (t := 1) zero_le_one
  have hg2_int : Integrable (fun x : ℝ ↦ (Real.exp (-x)) ^ 2) μ := by
    have h2 := integrable_exp_neg_mul_stacyMeasure α β c (t := 2) zero_le_two
    refine h2.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [sq, ← Real.exp_add]
    congr 1; ring
  have h12 : Integrable (fun x : ℝ ↦ (Real.exp (-x)) ^ 2 - 2 * m * Real.exp (-x)) μ :=
    hg2_int.sub (hg_int.const_mul (2 * m))
  have hsub : (fun x : ℝ ↦ (Real.exp (-x) - m) ^ 2) =
      fun x ↦ ((Real.exp (-x)) ^ 2 - 2 * m * Real.exp (-x)) + (fun _ ↦ m ^ 2) x := by ext x; ring
  have hdiff_int : Integrable (fun x : ℝ ↦ (Real.exp (-x) - m) ^ 2) μ := by
    rw [hsub]
    exact h12.add (integrable_const (m ^ 2))
  have hzero_int : ∫ x, (Real.exp (-x) - m) ^ 2 ∂μ = 0 := by
    rw [hsub, integral_add h12 (integrable_const (m ^ 2)),
      integral_sub hg2_int (hg_int.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change (∫ x, (Real.exp (-x)) ^ 2 ∂μ) - 2 * m * m + m ^ 2 = 0
    linear_combination -heq
  have hae_zero : (fun x : ℝ ↦ (Real.exp (-x) - m) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ sq_nonneg _) hdiff_int).mp hzero_int
  have hsupp : μ.support = Ici 0 := by
    dsimp only [μ]
    rw [stacyMeasure_def]
    exact TauCeti.Probability.support_generalizedGammaMeasure hα hc (inv_pos.mpr hβ)
  have hpos_open {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : μ (Ioo a b) ≠ 0 := by
    have hmid_mem : (a + b) / 2 ∈ μ.support := by rw [hsupp]; exact mem_Ici.mpr (by linarith)
    exact ((Measure.mem_support_iff_forall _).mp hmid_mem (Ioo a b)
      (Ioo_mem_nhds (by linarith) (by linarith))).ne'
  have hne1 : μ.restrict (Ioo 0 1) ≠ 0 := by
    intro h0
    have h := congrArg (fun ν : Measure ℝ ↦ ν Set.univ) h0
    simp only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at h
    exact hpos_open le_rfl zero_lt_one h
  have hne2 : μ.restrict (Ioo 1 2) ≠ 0 := by
    intro h0
    have h := congrArg (fun ν : Measure ℝ ↦ ν Set.univ) h0
    simp only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at h
    exact hpos_open zero_le_one one_lt_two h
  obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := (ae_neBot.mpr hne1).nonempty_of_mem
    ((ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae hae_zero))
  obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := (ae_neBot.mpr hne2).nonempty_of_mem
    ((ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae hae_zero))
  have hm1 : Real.exp (-x₁) = m := sub_eq_zero.mp (sq_eq_zero_iff.mp hx₁_eq)
  have hm2 : Real.exp (-x₂) = m := sub_eq_zero.mp (sq_eq_zero_iff.mp hx₂_eq)
  have hx12 : -x₁ = -x₂ := Real.exp_injective (hm1.trans hm2.symm)
  linarith [hx₁_mem.2, hx₂_mem.1]

/-- Strict pairwise dependence under `iidExpRateKernel k` mixed over `stacyMeasure α β c`: any two
distinct coordinates `i ≠ j` are not independent. -/
theorem not_indepFun_coord_of_hasCondDistrib_iidExpRateKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} {ξ : Ω → ℝ} {τ : Fin k → Ω → ℝ} {α β c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hτ : HasCondDistrib (fun ω m ↦ τ m ω) ξ (iidExpRateKernel k) P)
    {i j : Fin k} (hij : i ≠ j) :
    ¬ IndepFun (τ i) (τ j) P := by
  intro hind_ij
  have hst : IsProbabilityMeasure (stacyMeasure α β c) := isProbabilityMeasure_stacyMeasure hα hβ hc
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hpair := hξ.prodMk_of_hasCondDistrib hτ
  have hmarg (m : Fin k) : P {ω | 1 < τ m ω} =
      ENNReal.ofReal (∫ x, Real.exp (-x) ∂stacyMeasure α β c) := by
    have hm_cond : HasCondDistrib (τ m) ξ expRateKernel P := by
      simpa [Function.comp_def] using hτ.comp_left (measurable_pi_apply m)
    have hm_pair := hξ.prodMk_of_hasCondDistrib hm_cond
    have hset : {ω | 1 < τ m ω} = (fun ω ↦ (ξ ω, τ m ω)) ⁻¹' (Set.univ ×ˢ Ioi 1) := by ext; simp
    rw [hset, ← Measure.map_apply_of_aemeasurable hm_pair.aemeasurable
        (MeasurableSet.univ.prod measurableSet_Ioi),
      hm_pair.map_eq, Measure.compProd_apply_prod MeasurableSet.univ measurableSet_Ioi,
      Measure.restrict_univ]
    have hae : (fun x : ℝ ↦ expRateKernel x (Ioi 1)) =ᵐ[stacyMeasure α β c]
        fun x ↦ ENNReal.ofReal (Real.exp (-x)) := by
      filter_upwards [ae_pos_stacyMeasure α β c] with x hx
      rw [expRateKernel_of_pos hx, expMeasure_Ioi_one hx]
    have hint : Integrable (fun x : ℝ ↦ Real.exp (-x)) (stacyMeasure α β c) := by
      simpa using integrable_exp_neg_mul_stacyMeasure α β c (t := 1) zero_le_one
    rw [lintegral_congr_ae hae,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ (Real.exp_pos _).le)]
  have hjoint : P ({ω | 1 < τ i ω} ∩ {ω | 1 < τ j ω}) =
      ENNReal.ofReal (∫ x, (Real.exp (-x)) ^ 2 ∂stacyMeasure α β c) := by
    let S : Set (Fin k → ℝ) := Set.univ.pi fun r ↦ if r = i ∨ r = j then Ioi (1 : ℝ) else Set.univ
    have hS : MeasurableSet S := MeasurableSet.univ_pi fun r ↦ by
      split_ifs <;> [exact measurableSet_Ioi; exact MeasurableSet.univ]
    have hset : {ω | 1 < τ i ω} ∩ {ω | 1 < τ j ω} =
        (fun ω ↦ (ξ ω, fun m ↦ τ m ω)) ⁻¹' (Set.univ ×ˢ S) := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_prod, mem_univ, true_and, S,
        mem_univ_pi]
      refine ⟨fun ⟨hi, hj⟩ r ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
      · split_ifs with hrij
        · rcases hrij with rfl | rfl <;> assumption
        · trivial
      · have hi' := h i; rwa [ite_eq_left (Or.inl rfl)] at hi'
      · have hj' := h j; rwa [ite_eq_left (Or.inr rfl)] at hj'
    rw [hset, ← Measure.map_apply_of_aemeasurable hpair.aemeasurable (MeasurableSet.univ.prod hS),
      hpair.map_eq, Measure.compProd_apply_prod MeasurableSet.univ hS, Measure.restrict_univ]
    have hae : (fun x : ℝ ↦ iidExpRateKernel k x S) =ᵐ[stacyMeasure α β c]
        fun x ↦ ENNReal.ofReal ((Real.exp (-x)) ^ 2) := by
      filter_upwards [ae_pos_stacyMeasure α β c] with x hx
      have hexp : IsProbabilityMeasure (expMeasure x) := isProbabilityMeasure_expMeasure hx
      rw [iidExpRateKernel_of_pos k hx, Measure.pi_pi]
      have hfac (r : Fin k) :
          expMeasure x (if r = i ∨ r = j then Ioi (1 : ℝ) else Set.univ) =
            if r = i ∨ r = j then ENNReal.ofReal (Real.exp (-x)) else 1 := by
        split_ifs <;> [exact expMeasure_Ioi_one hx; exact measure_univ]
      simp_rw [hfac]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hfilt : (Finset.univ.filter fun r : Fin k ↦ r = i ∨ r = j) = {i, j} := by
        ext r; simp
      rw [hfilt, Finset.card_pair hij, ← ENNReal.ofReal_pow (Real.exp_pos _).le]
    have hint2 : Integrable (fun x : ℝ ↦ (Real.exp (-x)) ^ 2) (stacyMeasure α β c) := by
      have h2 := integrable_exp_neg_mul_stacyMeasure α β c (t := 2) zero_le_two
      refine h2.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [sq, ← Real.exp_add]; congr 1; ring
    rw [lintegral_congr_ae hae,
      ← ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun x ↦ sq_nonneg _)]
  have hmul := indepFun_iff_measure_inter_preimage_eq_mul.mp hind_ij (Ioi 1) (Ioi 1)
    measurableSet_Ioi measurableSet_Ioi
  change P ({ω | 1 < τ i ω} ∩ {ω | 1 < τ j ω}) = P {ω | 1 < τ i ω} * P {ω | 1 < τ j ω} at hmul
  rw [hjoint, hmarg i, hmarg j, ← sq,
    ← ENNReal.ofReal_pow (integral_nonneg fun _ ↦ (Real.exp_pos _).le)] at hmul
  have hreal := congrArg ENNReal.toReal hmul
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (sq_nonneg _)] at hreal
  exact strict_jensen_exp_neg_stacyMeasure hα hβ hc hreal.symm

/-- **Theorem 3(i) (strict pairwise dependence, `mppsProcess` form)**: for any `i ≠ j`, the
inter-arrival times `τ_i` and `τ_j` of `mppsProcess N₁ ξ id` are not independent. -/
theorem not_indepFun_countingInterArrival_mppsProcess_id {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {α β c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P) (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hind : IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P) {i j : ℕ} (hij : i ≠ j) :
    ¬ IndepFun (countingInterArrival (mppsProcess N₁ ξ id) i)
      (countingInterArrival (mppsProcess N₁ ξ id) j) P := by
  let K : ℕ := max i j + 1
  let i' : Fin K := ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩
  let j' : Fin K := ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩
  have hij' : i' ≠ j' := fun h ↦ hij (Fin.ext_iff.mp h)
  have hcond := hasCondDistrib_countingInterArrival_mppsProcess_id hN₁ hind hξ.aemeasurable
    (ae_pos_of_hasLaw_stacyMeasure hξ) K
  exact not_indepFun_coord_of_hasCondDistrib_iidExpRateKernel hα hβ hc hξ hcond hij'

/-- **Theorem 3(i) (non-independence of the inter-arrival sequence, `mppsProcess` form)**. -/
theorem not_iIndepFun_countingInterArrival_mppsProcess_id {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {α β c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P) (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hind : IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P) :
    ¬ iIndepFun (countingInterArrival (mppsProcess N₁ ξ id)) P :=
  fun hi ↦ not_indepFun_countingInterArrival_mppsProcess_id hα hβ hc hN₁ hξ hind zero_ne_one
    (hi.indepFun zero_ne_one)

/-- **Theorem 3(j) (`Erlang-St(n; α, β; c)` arrival law, `mppsProcess` form)**: for `0 < n`, the
`n`-th arrival time `countingArrival (mppsProcess N₁ ξ id) n` has law
`erlangStacyMeasure n α β c`. -/
theorem hasLaw_countingArrival_mppsProcess_id {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {α β c : ℝ} {n : ℕ} (hn : 0 < n)
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P) (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hind : IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P) :
    HasLaw (countingArrival (mppsProcess N₁ ξ id) n) (erlangStacyMeasure n α β c) P := by
  have hcond := hasCondDistrib_countingInterArrival_mppsProcess_id hN₁ hind hξ.aemeasurable
    (ae_pos_of_hasLaw_stacyMeasure hξ) n
  have hsum := hasLaw_sum_erlangStacyMeasure_of_hasCondDistrib hn hα hβ hc hξ hcond
  exact hsum.congr (ae_of_all _ fun ω ↦
    countingArrival_eq_sum_fin_countingInterArrival (mppsProcess N₁ ξ id) n ω)

/-! ### 3. `IsMPPSProcess` Theorem 3(i, j) for a.s.-monotone linear-time MPPS processes -/

/-- **Theorem 3(i) (`IsMPPSProcess` marginal form)**: for any almost-surely monotone counting
process `N` satisfying `IsMPPSProcess N α β c id P`, every inter-arrival time
`countingInterArrival N k` has law `expStacyMeasure α β c`. -/
theorem IsMPPSProcess.hasLaw_countingInterArrival {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ → Ω → ℕ} {α β c : ℝ} (h : IsMPPSProcess N α β c id P)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun t ↦ N t ω) (Ici 0)) (k : ℕ) :
    HasLaw (countingInterArrival N k) (expStacyMeasure α β c) P := by
  obtain ⟨hα, hβ, hc, hlam, N₁, ξ, hN₁, hξ, hind, hae⟩ := isMPPSProcess_iff.mp h
  have hlift := ae_countingArrival_eq_of_ae_eq_of_monotoneOn hae hmono
    (ae_monotoneOn_mppsProcess hlam hN₁)
  exact (hasLaw_countingInterArrival_mppsProcess_id hα hβ hc hN₁ hξ hind k).congr
    (hlift.mono fun _ hω ↦ hω.2 k)

/-- **Theorem 3(i) (`IsMPPSProcess` strict dependence form)**: for any almost-surely monotone
`N` satisfying `IsMPPSProcess N α β c id P` and any `i ≠ j`, `countingInterArrival N i` and
`countingInterArrival N j` are not independent. -/
theorem IsMPPSProcess.not_indepFun_countingInterArrival {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ → Ω → ℕ} {α β c : ℝ} (h : IsMPPSProcess N α β c id P)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun t ↦ N t ω) (Ici 0)) {i j : ℕ} (hij : i ≠ j) :
    ¬ IndepFun (countingInterArrival N i) (countingInterArrival N j) P := by
  obtain ⟨hα, hβ, hc, hlam, N₁, ξ, hN₁, hξ, hind, hae⟩ := isMPPSProcess_iff.mp h
  have hlift := ae_countingArrival_eq_of_ae_eq_of_monotoneOn hae hmono
    (ae_monotoneOn_mppsProcess hlam hN₁)
  intro hind_N
  exact not_indepFun_countingInterArrival_mppsProcess_id hα hβ hc hN₁ hξ hind hij
    (hind_N.congr (hlift.mono fun _ hω ↦ hω.2 i) (hlift.mono fun _ hω ↦ hω.2 j))

/-- **Theorem 3(i) (`IsMPPSProcess` sequence non-independence form)**. -/
theorem IsMPPSProcess.not_iIndepFun_countingInterArrival {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ → Ω → ℕ} {α β c : ℝ} (h : IsMPPSProcess N α β c id P)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun t ↦ N t ω) (Ici 0)) :
    ¬ iIndepFun (countingInterArrival N) P :=
  fun hi ↦ h.not_indepFun_countingInterArrival hmono zero_ne_one (hi.indepFun zero_ne_one)

/-- **Theorem 3(j) (`IsMPPSProcess` arrival form)**: for any almost-surely monotone `N` satisfying
`IsMPPSProcess N α β c id P` and `0 < n`, `countingArrival N n` has law
`erlangStacyMeasure n α β c`. -/
theorem IsMPPSProcess.hasLaw_countingArrival {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ → Ω → ℕ} {α β c : ℝ} (h : IsMPPSProcess N α β c id P)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun t ↦ N t ω) (Ici 0)) {n : ℕ} (hn : 0 < n) :
    HasLaw (countingArrival N n) (erlangStacyMeasure n α β c) P := by
  obtain ⟨hα, hβ, hc, hlam, N₁, ξ, hN₁, hξ, hind, hae⟩ := isMPPSProcess_iff.mp h
  have hlift := ae_countingArrival_eq_of_ae_eq_of_monotoneOn hae hmono
    (ae_monotoneOn_mppsProcess hlam hN₁)
  exact (hasLaw_countingArrival_mppsProcess_id hn hα hβ hc hN₁ hξ hind).congr
    (hlift.mono fun _ hω ↦ hω.1 n)

/-! ### 4. General `lam`-rescaled arrival and inter-arrival laws (`Tendsto lam atTop atTop`) -/

private lemma image_Ici_zero_of_isTimeChangeFunction {lam : ℝ → ℝ} (hlam : IsTimeChangeFunction lam)
    (hunb : Tendsto lam atTop atTop) :
    lam '' Ici (0 : ℝ) = Ici (0 : ℝ) := by
  refine Subset.antisymm (fun _ ⟨t, ht, htl⟩ ↦ htl ▸ hlam.nonneg ht) fun y (hy : 0 ≤ y) ↦ ?_
  rcases hy.eq_or_lt with rfl | hy_pos
  · exact ⟨0, le_rfl, hlam.map_zero⟩
  · have hsub : Ioi (lam 0) ⊆ lam '' Ici 0 :=
      Ioi_subset_Ici_self.trans <|
        IsPreconnected.intermediate_value_Ici isPreconnected_Ici self_mem_Ici
          (le_principal_iff.mpr (Ici_mem_atTop 0)) hlam.continuousOn hunb
    exact hsub (by rwa [mem_Ioi, hlam.map_zero])

/-- Exact deterministic time-change identity: for any unbounded time-change function `lam`,
`lam (countingArrival (mppsProcess N₁ ξ lam) n ω) = countingArrival (mppsProcess N₁ ξ id) n ω`
for every `ω` and `n : ℕ`. -/
theorem countingArrival_mppsProcess_lam {Ω : Type*} {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ}
    {lam : ℝ → ℝ} (hlam : IsTimeChangeFunction lam) (hunb : Tendsto lam atTop atTop)
    (n : ℕ) (ω : Ω) :
    lam (countingArrival (mppsProcess N₁ ξ lam) n ω) =
      countingArrival (mppsProcess N₁ ξ id) n ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hlam.map_zero]
  · have himg := image_Ici_zero_of_isTimeChangeFunction hlam hunb
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ n ≤ mppsProcess N₁ ξ lam t ω}
    let U : Set ℝ := {u : ℝ | 0 ≤ u ∧ n ≤ mppsProcess N₁ ξ id u ω}
    have hUS : U = lam '' S := by
      ext u
      simp only [U, S, mem_ofPred_eq, mem_image, mppsProcess_def, id_eq]
      refine ⟨fun ⟨hu0, hun⟩ ↦ ?_, fun ⟨t, ⟨ht0, htn⟩, htu⟩ ↦ ⟨htu ▸ hlam.nonneg ht0, htu ▸ htn⟩⟩
      have hu_mem : u ∈ lam '' Ici 0 := by rw [himg]; exact hu0
      obtain ⟨t, ht0, rfl⟩ := hu_mem
      exact ⟨t, ⟨ht0, hun⟩, rfl⟩
    have hex_iff : (∃ t ≥ 0, n ≤ mppsProcess N₁ ξ lam t ω) ↔
        (∃ u ≥ 0, n ≤ mppsProcess N₁ ξ id u ω) := by
      change S.Nonempty ↔ U.Nonempty
      rw [hUS, image_nonempty]
    by_cases hex : ∃ t ≥ 0, n ≤ mppsProcess N₁ ξ lam t ω
    · have hex_u := hex_iff.mp hex
      rw [countingArrival_of_exists hn.ne' hex, countingArrival_of_exists hn.ne' hex_u]
      change lam (sInf S) = sInf U
      rw [hUS]
      have hSne : S.Nonempty := by obtain ⟨t, ht0, htn⟩ := hex; exact ⟨t, ht0, htn⟩
      have hbddS : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
      have hbddU : BddBelow (lam '' S) :=
        ⟨0, by rintro _ ⟨t, htS, rfl⟩; exact hlam.nonneg htS.1⟩
      have hsInf0 : 0 ≤ sInf S := le_csInf hSne fun _ ht ↦ ht.1
      refine le_antisymm ?_ (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
      · refine le_csInf (hSne.image lam) ?_
        rintro _ ⟨t, htS, rfl⟩
        exact hlam.strictMonoOn.monotoneOn hsInf0 htS.1 (csInf_le hbddS htS)
      · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
          (hlam.continuousOn (sInf S) hsInf0 (Metric.ball_mem_nhds _ hε))
        obtain ⟨t, htS, ht_lt⟩ := (csInf_lt_iff hbddS hSne).mp (lt_add_of_pos_right _ hδ)
        have hle_t : sInf S ≤ t := csInf_le hbddS htS
        have hdist : dist t (sInf S) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_t)]; linarith
        have hlt_lam : dist (lam t) (lam (sInf S)) < ε := hball ⟨Metric.mem_ball.mpr hdist, htS.1⟩
        rw [Real.dist_eq, abs_of_nonneg
          (sub_nonneg.mpr (hlam.strictMonoOn.monotoneOn hsInf0 htS.1 hle_t))] at hlt_lam
        exact (csInf_le hbddU ⟨t, htS, rfl⟩).trans_lt (by linarith)
    · rw [countingArrival_of_not_exists hex,
        countingArrival_of_not_exists (mt hex_iff.mpr hex), hlam.map_zero]

/-- General time-rescaled Theorem 3(j): for any unbounded `IsTimeChangeFunction lam` and `0 < n`,
`ω ↦ lam (countingArrival (mppsProcess N₁ ξ lam) n ω)` has law `erlangStacyMeasure n α β c`. -/
theorem hasLaw_lam_countingArrival_mppsProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {α β c : ℝ} {lam : ℝ → ℝ} {n : ℕ}
    (hn : 0 < n) (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hlam : IsTimeChangeFunction lam) (hunb : Tendsto lam atTop atTop)
    (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P) (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hind : IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P) :
    HasLaw (fun ω ↦ lam (countingArrival (mppsProcess N₁ ξ lam) n ω))
      (erlangStacyMeasure n α β c) P := by
  have heq : (fun ω ↦ lam (countingArrival (mppsProcess N₁ ξ lam) n ω)) =
      countingArrival (mppsProcess N₁ ξ id) n :=
    funext fun ω ↦ countingArrival_mppsProcess_lam hlam hunb n ω
  rw [heq]
  exact hasLaw_countingArrival_mppsProcess_id hn hα hβ hc hN₁ hξ hind

/-- General time-rescaled Theorem 3(i) (marginal law): for any unbounded `IsTimeChangeFunction lam`,
the `lam`-rescaled inter-arrival increment
`ω ↦ lam (countingArrival (mppsProcess N₁ ξ lam) (k + 1) ω) -
  lam (countingArrival (mppsProcess N₁ ξ lam) k ω)` has law `expStacyMeasure α β c`. -/
theorem hasLaw_lam_interArrival_mppsProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {α β c : ℝ} {lam : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hlam : IsTimeChangeFunction lam) (hunb : Tendsto lam atTop atTop)
    (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P) (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hind : IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P) (k : ℕ) :
    HasLaw (fun ω ↦ lam (countingArrival (mppsProcess N₁ ξ lam) (k + 1) ω) -
        lam (countingArrival (mppsProcess N₁ ξ lam) k ω))
      (expStacyMeasure α β c) P := by
  have heq : (fun ω ↦ lam (countingArrival (mppsProcess N₁ ξ lam) (k + 1) ω) -
        lam (countingArrival (mppsProcess N₁ ξ lam) k ω)) =
      countingInterArrival (mppsProcess N₁ ξ id) k :=
    funext fun ω ↦ by
      rw [countingArrival_mppsProcess_lam hlam hunb (k + 1) ω,
        countingArrival_mppsProcess_lam hlam hunb k ω, countingInterArrival_def]
  rw [heq]
  exact hasLaw_countingInterArrival_mppsProcess_id hα hβ hc hN₁ hξ hind k

/-- General time-rescaled Theorem 3(i) (strict dependence): for `i ≠ j`, the `lam`-rescaled
inter-arrival increments are not independent. -/
theorem not_indepFun_lam_interArrival_mppsProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ : ℝ≥0 → Ω → ℕ} {ξ : Ω → ℝ} {α β c : ℝ} {lam : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hlam : IsTimeChangeFunction lam) (hunb : Tendsto lam atTop atTop)
    (hN₁ : IsHomogeneousPoissonProcess N₁ 1 P) (hξ : HasLaw ξ (stacyMeasure α β c) P)
    (hind : IndepFun (fun ω (s : ℝ≥0) ↦ N₁ s ω) ξ P) {i j : ℕ} (hij : i ≠ j) :
    ¬ IndepFun
      (fun ω ↦ lam (countingArrival (mppsProcess N₁ ξ lam) (i + 1) ω) -
        lam (countingArrival (mppsProcess N₁ ξ lam) i ω))
      (fun ω ↦ lam (countingArrival (mppsProcess N₁ ξ lam) (j + 1) ω) -
        lam (countingArrival (mppsProcess N₁ ξ lam) j ω)) P := by
  have heq (k : ℕ) : (fun ω ↦ lam (countingArrival (mppsProcess N₁ ξ lam) (k + 1) ω) -
        lam (countingArrival (mppsProcess N₁ ξ lam) k ω)) =
      countingInterArrival (mppsProcess N₁ ξ id) k :=
    funext fun ω ↦ by
      rw [countingArrival_mppsProcess_lam hlam hunb (k + 1) ω,
        countingArrival_mppsProcess_lam hlam hunb k ω, countingInterArrival_def]
  rw [heq i, heq j]
  exact not_indepFun_countingInterArrival_mppsProcess_id hα hβ hc hN₁ hξ hind hij

/-! ### 5. Counterexample for unscaled arrival and inter-arrival times at `lam(t) = 2 * t` -/

/-- `lam(t) = 2 * t` is a valid deterministic time-change function. -/
theorem isTimeChangeFunction_two_mul : IsTimeChangeFunction (fun t : ℝ ↦ 2 * t) :=
  isTimeChangeFunction_iff.mpr ⟨fun _ ht ↦ by positivity,
    fun _ _ _ _ hab ↦ by linarith,
    (continuous_const.mul continuous_id).continuousOn,
    mul_zero 2⟩

/-- Explicit survival probability `(expStacyMeasure 1 1 1).real (Ioi a) = 1 / (a + 1)` for `0 ≤ a`.
-/
theorem measureReal_Ioi_expStacyMeasure_one_one_one {a : ℝ} (ha : 0 ≤ a) :
    (expStacyMeasure 1 1 1).real (Ioi a) = 1 / (a + 1) := by
  have hprob : IsProbabilityMeasure (expStacyMeasure 1 1 1) :=
    isProbabilityMeasure_expStacyMeasure zero_lt_one zero_lt_one one_ne_zero
  have hint : IntegrableOn (expStacyPDFReal 1 1 1) (Ioi a) := by
    have h := TauCeti.Probability.integrable_of_eq_withDensity
      ((expStacyMeasure_def 1 1 1).trans (by rw [funext (expStacyPDF_def 1 1 1)]))
      (measurable_expStacyPDFReal 1 1 1).aemeasurable
      (ae_of_all _ (expStacyPDFReal_nonneg 1 1 1))
    exact h.integrableOn
  have hwd : (expStacyMeasure 1 1 1).real (Ioi a) = ∫ t in Ioi a, expStacyPDFReal 1 1 1 t := by
    rw [measureReal_def, expStacyMeasure_def, funext (expStacyPDF_def 1 1 1),
      withDensity_apply _ measurableSet_Ioi,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (expStacyPDFReal_nonneg 1 1 1)),
      ENNReal.toReal_ofReal (integral_nonneg (expStacyPDFReal_nonneg 1 1 1))]
  rw [hwd]
  have hcongr : ∫ t in Ioi a, expStacyPDFReal 1 1 1 t = ∫ t in Ioi a, ((t + 1) ^ 2)⁻¹ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : a < t) ↦ ?_
    rw [expStacyPDFReal_one_right zero_lt_one zero_lt_one (ha.trans_lt ht)]
    norm_num
  have hd : ∀ x ∈ Ici a, HasDerivAt (fun t : ℝ ↦ -(t + 1)⁻¹) (((x + 1) ^ 2)⁻¹) x := by
    intro x (hx : a ≤ x)
    have hx1 : x + 1 ≠ 0 := by linarith
    have h1 := ((hasDerivAt_id' x).add_const (1 : ℝ)).inv hx1
    exact h1.neg.congr_deriv (by field_simp [hx1])
  have hint_sq : IntegrableOn (fun t : ℝ ↦ ((t + 1) ^ 2)⁻¹) (Ioi a) :=
    hint.congr_fun (fun t (ht : a < t) ↦ by
      rw [expStacyPDFReal_one_right zero_lt_one zero_lt_one (ha.trans_lt ht)]
      norm_num) measurableSet_Ioi
  have htend : Tendsto (fun t : ℝ ↦ -(t + 1)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_id (α := ℝ)))).neg
  rw [hcongr, integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_sq htend, sub_neg_eq_add, zero_add,
    one_div]

/-- At `a = 1`, `(expStacyMeasure 1 1 1).real (Ioi 1) = 1 / 2`. -/
theorem measureReal_Ioi_one_expStacyMeasure_one_one_one :
    (expStacyMeasure 1 1 1).real (Ioi 1) = 1 / 2 := by
  rw [measureReal_Ioi_expStacyMeasure_one_one_one zero_le_one]
  norm_num

/-- For `N = mppsProcess canonicalUnitPoissonProcess canonicalMPPSMixing (fun t ↦ 2 * t)` under
`canonicalMPPSMeasure 1 1 1`, the first arrival survival probability above `1` equals `1 / 3`. -/
theorem measureReal_Ioi_one_countingArrival_two_mul :
    (canonicalMPPSMeasure 1 1 1).real
      {ω | 1 < countingArrival
        (mppsProcess canonicalUnitPoissonProcess canonicalMPPSMixing (fun t : ℝ ↦ 2 * t)) 1 ω} =
      1 / 3 := by
  let P := canonicalMPPSMeasure 1 1 1
  let N := mppsProcess canonicalUnitPoissonProcess canonicalMPPSMixing (fun t : ℝ ↦ 2 * t)
  let N_id := mppsProcess canonicalUnitPoissonProcess canonicalMPPSMixing id
  have hmpps_id : IsMPPSProcess N_id 1 1 1 id P :=
    isMPPSProcess_canonical zero_lt_one zero_lt_one one_ne_zero isTimeChangeFunction_id
  have hmono_id : ∀ᵐ ω ∂P, MonotoneOn (fun t ↦ N_id t ω) (Ici 0) :=
    ae_monotoneOn_mppsProcess isTimeChangeFunction_id
      (isHomogeneousPoissonProcess_canonicalUnitPoissonProcess zero_lt_one zero_lt_one one_ne_zero)
  have hlaw_id : HasLaw (countingArrival N_id 1) (expStacyMeasure 1 1 1) P := by
    rw [← erlangStacyMeasure_one_left]
    exact hmpps_id.hasLaw_countingArrival hmono_id one_pos
  have hset : {ω | 1 < countingArrival N 1 ω} = {ω | 2 < countingArrival N_id 1 ω} := by
    ext ω
    simp only [mem_ofPred_eq]
    have hscale := countingArrival_mppsProcess_lam
      (N₁ := canonicalUnitPoissonProcess) (ξ := canonicalMPPSMixing)
      isTimeChangeFunction_two_mul (Tendsto.const_mul_atTop two_pos tendsto_id) 1 ω
    change 2 * countingArrival N 1 ω = countingArrival N_id 1 ω at hscale
    constructor <;> intro h <;> linarith
  change P.real {ω | 1 < countingArrival N 1 ω} = 1 / 3
  rw [hset, hlaw_id.measureReal_eq (p := fun y : ℝ ↦ 2 < y) measurableSet_Ioi, Set.Ioi_def,
    measureReal_Ioi_expStacyMeasure_one_one_one zero_le_two]
  norm_num

/-- Counterexample refuting literal Theorem 3(i) for `lam(t) = 2 * t`: although `N` satisfies
`IsMPPSProcess N 1 1 1 (fun t ↦ 2 * t) (canonicalMPPSMeasure 1 1 1)`, its first inter-arrival time
`countingInterArrival N 0` does not have law `expStacyMeasure 1 1 1`. -/
theorem erratum_theorem3i_not_hasLaw_two_mul :
    let N := mppsProcess canonicalUnitPoissonProcess canonicalMPPSMixing (fun t : ℝ ↦ 2 * t)
    let P := canonicalMPPSMeasure 1 1 1
    IsMPPSProcess N 1 1 1 (fun t : ℝ ↦ 2 * t) P ∧
      ¬ HasLaw (countingInterArrival N 0) (expStacyMeasure 1 1 1) P := by
  refine ⟨isMPPSProcess_canonical zero_lt_one zero_lt_one one_ne_zero isTimeChangeFunction_two_mul,
    fun hlaw ↦ ?_⟩
  have heq : countingInterArrival
      (mppsProcess canonicalUnitPoissonProcess canonicalMPPSMixing (fun t : ℝ ↦ 2 * t)) 0 =
      countingArrival
        (mppsProcess canonicalUnitPoissonProcess canonicalMPPSMixing (fun t : ℝ ↦ 2 * t)) 1 := by
    ext ω
    rw [countingInterArrival_def, countingArrival_zero, sub_zero]
  rw [heq] at hlaw
  have hprob := hlaw.measureReal_eq (p := fun y : ℝ ↦ 1 < y) measurableSet_Ioi
  rw [Set.Ioi_def, measureReal_Ioi_one_countingArrival_two_mul,
    measureReal_Ioi_one_expStacyMeasure_one_one_one] at hprob
  norm_num at hprob

/-- Counterexample refuting literal Theorem 3(j) for `lam(t) = 2 * t`: although `N` satisfies
`IsMPPSProcess N 1 1 1 (fun t ↦ 2 * t) (canonicalMPPSMeasure 1 1 1)`, its first arrival time
`countingArrival N 1` does not have law `erlangStacyMeasure 1 1 1 1`. -/
theorem erratum_theorem3j_not_hasLaw_two_mul :
    let N := mppsProcess canonicalUnitPoissonProcess canonicalMPPSMixing (fun t : ℝ ↦ 2 * t)
    let P := canonicalMPPSMeasure 1 1 1
    IsMPPSProcess N 1 1 1 (fun t : ℝ ↦ 2 * t) P ∧
      ¬ HasLaw (countingArrival N 1) (erlangStacyMeasure 1 1 1 1) P := by
  refine ⟨isMPPSProcess_canonical zero_lt_one zero_lt_one one_ne_zero isTimeChangeFunction_two_mul,
    fun hlaw ↦ ?_⟩
  rw [erlangStacyMeasure_one_left] at hlaw
  have hprob := hlaw.measureReal_eq (p := fun y : ℝ ↦ 1 < y) measurableSet_Ioi
  rw [Set.Ioi_def, measureReal_Ioi_one_countingArrival_two_mul,
    measureReal_Ioi_one_expStacyMeasure_one_one_one] at hprob
  norm_num at hprob

end Papers.arxiv_2303_10226

end
