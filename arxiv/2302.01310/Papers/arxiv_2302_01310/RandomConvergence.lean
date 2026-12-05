module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack M. Buckingham, Sebastian Rojas
   Gonzalez, Juergen Branke, "Knowledge Gradient for Multi-Objective Bayesian Optimization with
   Decoupled Evaluations", arXiv:2302.01310 (v3), https://arxiv.org/abs/2302.01310, DOI:
   https://doi.org/10.1007/978-981-96-3538-2_9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2302_01310.AcquisitionLemmas
public import Papers.arxiv_2302_01310.PosteriorLimits

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Martingale.Convergence

/-!
# Convergence Along a Subsequence for C-MOKG with Random Scalarizations

Formalization of `thm:app-cmokg-r-unif-zero-liminf` (`paper.tex` lines 1150–1232) from
Buckingham, Rojas Gonzalez, and Branke (arXiv:2302.01310v3): under an $\eta$-quasi-SUR design for
C-MOKG with i.i.d. random scalarizations whose law assigns positive probability to every open
neighborhood of every simplex point, for every preference vector $\lambda \in \Delta_M$, the
uniform acquisition supremum $\sup_{x, m} \alpha_{\text{C-MOKG}}^n(x, m; \lambda, c)$ admits an
almost-sure subsequence converging to $0$, and hence has almost-sure $\liminf$ equal to $0$.

To avoid the sign issue in the unconditioned telescoping sum of $\overline{\Delta}_j^{(1)}$
(`paper.tex` lines 1191–1201), the proof partitions $\Omega$ into the $\mathcal{F}_0$-measurable
cells $\{n_j = m, n_{j+1} = m'\}$ of a dyadic hitting subsequence and combines the one-step
residual uncertainty identity, supermartingale property, and Lipschitz bound on each cell before
summing over $(m, m') \in \mathbb{N} \times \mathbb{N}$.

## Main declarations

* `exists_subseq_tendsto_supCmokgAt_zero_ae`: almost-sure existence of a strictly increasing
  subsequence along which `supCmokgAt` converges to `0` for every `λ ∈ Δ_M`.
* `liminf_ofReal_supCmokgAt_zero_ae`: `ℝ≥0∞`-valued `liminf` form of
  `thm:app-cmokg-r-unif-zero-liminf`.
* `liminf_supCmokgAt_zero_ae`: real-valued `liminf` form of `thm:app-cmokg-r-unif-zero-liminf`.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Optimization ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2302_01310

/-! ### 1. Dense Hitting and $\mathcal{F}_0$-Measurable Dyadic Subsequence -/

section DyadicHitting

variable {Ω : Type*} {M : ℕ}

/-- Dyadic step-size bound `2 * 2⁻ʲ` controlling successive weight increments along the hitting
subsequence. -/
private def stepBound (j : ℕ) : ℝ :=
  2 * (2 : ℝ)⁻¹ ^ j

private lemma sum_stepBound_le (J : ℕ) : ∑ j ∈ Finset.range J, stepBound j ≤ 4 := by
  have hgeom : ∑ j ∈ Finset.range J, (2 : ℝ)⁻¹ ^ j ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
    have hnn : 0 ≤ (2 : ℝ)⁻¹ ^ J := by positivity
    have hden : (2 : ℝ)⁻¹ - 1 = -(1 / 2) := by norm_num
    rw [hden]
    linarith
  calc ∑ j ∈ Finset.range J, stepBound j
      = 2 * ∑ j ∈ Finset.range J, (2 : ℝ)⁻¹ ^ j := by
        simp_rw [stepBound, Finset.mul_sum]
    _ ≤ 2 * 2 := by linarith
    _ = 4 := by norm_num

/-- Strictly increasing subsequence `(n_j)` constructed from `(λ_k)` alone: `n_0 = 0`, and
`n_{j+1}` is the least index `k > n_j` with `‖λ_k - lam‖ < 2^{-(j+1)}` (falling back to `n_j + 1`
on the null event where no such index exists). -/
private def hitSeq (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M))
    (lam : EuclideanSpace ℝ (Fin M)) : ℕ → Ω → ℕ
  | 0, _ => 0
  | j + 1, ω => by
      classical
      let prev := hitSeq lamSeq lam j ω
      exact if h : ∃ k, prev < k ∧ ‖lamSeq k ω - lam‖ < (2 : ℝ)⁻¹ ^ (j + 1) then
        Nat.find h
      else
        prev + 1

private lemma hitSeq_lt_succ (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M))
    (lam : EuclideanSpace ℝ (Fin M)) (j : ℕ) (ω : Ω) :
    hitSeq lamSeq lam j ω < hitSeq lamSeq lam (j + 1) ω := by
  classical
  dsimp only [hitSeq]
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact Nat.lt_succ_self _

private lemma strictMono_hitSeq (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M))
    (lam : EuclideanSpace ℝ (Fin M)) (ω : Ω) :
    StrictMono (fun j ↦ hitSeq lamSeq lam j ω) :=
  strictMono_nat_of_lt_succ fun j ↦ hitSeq_lt_succ lamSeq lam j ω

private lemma hitSeq_dist_lt_of_dense {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)}
    {lam : EuclideanSpace ℝ (Fin M)} {ω : Ω}
    (hdense : ∀ j N : ℕ, ∃ k, N < k ∧ ‖lamSeq k ω - lam‖ < (2 : ℝ)⁻¹ ^ j) (j : ℕ) :
    ‖lamSeq (hitSeq lamSeq lam (j + 1) ω) ω - lam‖ < (2 : ℝ)⁻¹ ^ (j + 1) := by
  classical
  have hex : ∃ k, hitSeq lamSeq lam j ω < k ∧ ‖lamSeq k ω - lam‖ < (2 : ℝ)⁻¹ ^ (j + 1) :=
    hdense (j + 1) (hitSeq lamSeq lam j ω)
  dsimp only [hitSeq]
  split_ifs with h
  · exact (Nat.find_spec h).2
  · exact (h hex).elim

private lemma hitSeq_step_norm_le {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)}
    {lam : EuclideanSpace ℝ (Fin M)} {ω : Ω}
    (hdense : ∀ j N : ℕ, ∃ k, N < k ∧ ‖lamSeq k ω - lam‖ < (2 : ℝ)⁻¹ ^ j)
    (hsimp : ∀ k, lamSeq k ω ∈ Optimization.stdSimplex (Fin M)) (j : ℕ) :
    ‖lamSeq (hitSeq lamSeq lam (j + 1) ω) ω - lamSeq (hitSeq lamSeq lam j ω) ω‖ ≤ stepBound j := by
  cases j with
  | zero =>
    calc ‖lamSeq (hitSeq lamSeq lam 1 ω) ω - lamSeq (hitSeq lamSeq lam 0 ω) ω‖
        ≤ ‖lamSeq (hitSeq lamSeq lam 1 ω) ω‖ + ‖lamSeq (hitSeq lamSeq lam 0 ω) ω‖ :=
          norm_sub_le _ _
      _ ≤ 1 + 1 :=
          add_le_add (norm_le_one_of_mem_stdSimplex (hsimp _))
            (norm_le_one_of_mem_stdSimplex (hsimp _))
      _ = stepBound 0 := by simp [stepBound]; norm_num
  | succ j =>
    have h1 := hitSeq_dist_lt_of_dense hdense (j + 1)
    have h2 := hitSeq_dist_lt_of_dense hdense j
    have hpow : (2 : ℝ)⁻¹ ^ (j + 2) ≤ (2 : ℝ)⁻¹ ^ (j + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ (j + 1))
    calc ‖lamSeq (hitSeq lamSeq lam (j + 2) ω) ω - lamSeq (hitSeq lamSeq lam (j + 1) ω) ω‖
        = ‖(lamSeq (hitSeq lamSeq lam (j + 2) ω) ω - lam) -
            (lamSeq (hitSeq lamSeq lam (j + 1) ω) ω - lam)‖ := by abel_nf
      _ ≤ ‖lamSeq (hitSeq lamSeq lam (j + 2) ω) ω - lam‖ +
            ‖lamSeq (hitSeq lamSeq lam (j + 1) ω) ω - lam‖ := norm_sub_le _ _
      _ ≤ (2 : ℝ)⁻¹ ^ (j + 2) + (2 : ℝ)⁻¹ ^ (j + 1) := add_le_add h1.le h2.le
      _ ≤ (2 : ℝ)⁻¹ ^ (j + 1) + (2 : ℝ)⁻¹ ^ (j + 1) := add_le_add_left hpow _
      _ = stepBound (j + 1) := by unfold stepBound; ring

private lemma tendsto_norm_sub_hitSeq_zero {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)}
    {lam : EuclideanSpace ℝ (Fin M)} {ω : Ω}
    (hdense : ∀ j N : ℕ, ∃ k, N < k ∧ ‖lamSeq k ω - lam‖ < (2 : ℝ)⁻¹ ^ j) :
    Tendsto (fun j ↦ ‖lam - lamSeq (hitSeq lamSeq lam j ω) ω‖) atTop (𝓝 0) := by
  have hpow : Tendsto (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  rw [← tendsto_add_atTop_iff_nat 1]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hpow
  rw [norm_sub_rev]
  exact (hitSeq_dist_lt_of_dense hdense j).le

private lemma measurableSet_hitSeq_eq {m0 : MeasurableSpace Ω}
    {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)}
    (hlam_m0 : ∀ k, Measurable[m0] (lamSeq k)) (lam : EuclideanSpace ℝ (Fin M)) :
    ∀ j m : ℕ, MeasurableSet[m0] {ω | hitSeq lamSeq lam j ω = m}
  | 0, m => by
    by_cases hm : 0 = m
    · subst hm
      simp [hitSeq]
    · have hemp : {ω : Ω | hitSeq lamSeq lam 0 ω = m} = ∅ := by
        ext ω; simp [hitSeq, hm]
      rw [hemp]
      exact MeasurableSet.empty
  | j + 1, m => by
    classical
    let r : ℝ := (2 : ℝ)⁻¹ ^ (j + 1)
    let A : ℕ → Set Ω := fun k ↦ {ω | ‖lamSeq k ω - lam‖ < r}
    have hA : ∀ k, MeasurableSet[m0] (A k) := fun k ↦ by
      have hmeas_norm : Measurable[m0] (fun ω ↦ ‖lamSeq k ω - lam‖) :=
        (continuous_norm.comp (continuous_id.sub continuous_const)).measurable.comp (hlam_m0 k)
      exact hmeas_norm measurableSet_Iio
    have heq : {ω | hitSeq lamSeq lam (j + 1) ω = m} =
        ⋃ p ∈ (Finset.range m : Set ℕ),
          ({ω | hitSeq lamSeq lam j ω = p} ∩
            ((A m ∩ ⋂ k ∈ (Finset.Ioo p m : Set ℕ), (A k)ᶜ) ∪
              ({ω : Ω | m = p + 1} ∩ ⋂ k : ℕ, {ω | p < k → ω ∉ A k}))) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, Finset.mem_range,
        Set.mem_inter_iff, Set.mem_union, Set.mem_iInter, Finset.mem_Ioo, Set.mem_compl_iff]
      constructor
      · intro hm
        refine ⟨hitSeq lamSeq lam j ω, hm ▸ hitSeq_lt_succ lamSeq lam j ω, rfl, ?_⟩
        dsimp only [hitSeq] at hm
        split_ifs at hm with hex
        · left
          refine ⟨hm ▸ (Nat.find_spec hex).2, fun k ⟨hpk, hkm⟩ hAk ↦ ?_⟩
          exact Nat.find_min hex (hm ▸ hkm) ⟨hpk, hAk⟩
        · right
          refine ⟨hm.symm, fun k hpk hAk ↦ hex ⟨k, hpk, hAk⟩⟩
      · rintro ⟨p, hpm, hp, hbranch⟩
        dsimp only [hitSeq]
        rw [hp]
        rcases hbranch with ⟨hAm, hmin⟩ | ⟨hm1, hnone⟩
        · have hex : ∃ k, p < k ∧ ‖lamSeq k ω - lam‖ < r := ⟨m, hpm, hAm⟩
          split_ifs with h
          · rw [Nat.find_eq_iff h]
            refine ⟨⟨hpm, hAm⟩, fun k hkm ⟨hpk, hAk⟩ ↦ hmin k ⟨hpk, hkm⟩ hAk⟩
          · exact (h hex).elim
        · have hno : ¬ ∃ k, p < k ∧ ‖lamSeq k ω - lam‖ < r := by
            rintro ⟨k, hpk, hAk⟩
            exact hnone k hpk hAk
          split_ifs with h
          · exact (hno h).elim
          · exact hm1.symm
    rw [heq]
    refine MeasurableSet.biUnion (Finset.countable_toSet (Finset.range m)) fun p _ ↦
      (measurableSet_hitSeq_eq hlam_m0 lam j p).inter ?_
    refine MeasurableSet.union
      ((hA m).inter (MeasurableSet.biInter (Finset.countable_toSet (Finset.Ioo p m))
        fun k _ ↦ (hA k).compl)) ?_
    refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun k ↦ ?_)
    · by_cases hmp : m = p + 1
      · simp [hmp]
      · have hemp : {ω : Ω | m = p + 1} = ∅ := by ext ω; simp [hmp]
        rw [hemp]
        exact MeasurableSet.empty
    · by_cases hpk : p < k
      · have hset : {ω : Ω | p < k → ω ∉ A k} = (A k)ᶜ := by ext ω; simp [hpk]
        rw [hset]
        exact (hA k).compl
      · have hset : {ω : Ω | p < k → ω ∉ A k} = Set.univ := by ext ω; simp [hpk]
        rw [hset]
        exact MeasurableSet.univ

private lemma measurable_hitSeq {m0 : MeasurableSpace Ω}
    {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)}
    (hlam_m0 : ∀ k, Measurable[m0] (lamSeq k)) (lam : EuclideanSpace ℝ (Fin M)) (j : ℕ) :
    Measurable[m0] (hitSeq lamSeq lam j) :=
  measurable_to_countable' fun m ↦ measurableSet_hitSeq_eq hlam_m0 lam j m

private lemma ae_dense_hit_ball [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ : Measure (EuclideanSpace ℝ (Fin M))}
    {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)}
    (hlam_meas : ∀ k, Measurable (lamSeq k))
    (hlam_law : ∀ k, HasLaw (lamSeq k) ρ P)
    (hlam_indep : iIndepFun lamSeq P)
    (hρ_pos : ∀ lam ∈ Optimization.stdSimplex (Fin M), ∀ r > 0,
      0 < ρ (Metric.ball lam r ∩ Optimization.stdSimplex (Fin M)))
    {lam : EuclideanSpace ℝ (Fin M)} (hlam : lam ∈ Optimization.stdSimplex (Fin M)) :
    ∀ᵐ ω ∂P, ∀ j N : ℕ, ∃ k, N < k ∧ ‖lamSeq k ω - lam‖ < (2 : ℝ)⁻¹ ^ j := by
  refine ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun N ↦ ?_
  let r : ℝ := (2 : ℝ)⁻¹ ^ j
  have hr : 0 < r := by positivity
  let B : Set (EuclideanSpace ℝ (Fin M)) := Metric.ball lam r
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hρB_pos : 0 < ρ B :=
    (hρ_pos lam hlam r hr).trans_le (measure_mono Set.inter_subset_left)
  have hPB : ∀ k, P (lamSeq k ⁻¹' B) = ρ B := fun k ↦ by
    rw [← Measure.map_apply (hlam_meas k) hB_meas, (hlam_law k).map_eq]
  have hPBc : ∀ k, P (lamSeq k ⁻¹' Bᶜ) = 1 - ρ B := fun k ↦ by
    rw [Set.preimage_compl, prob_compl_eq_one_sub (hlam_meas k hB_meas), hPB k]
  let q : ℝ≥0∞ := 1 - ρ B
  have hq_lt : q < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hρB_pos.ne'
  have hcompl_eq : {ω | ∃ k, N < k ∧ ‖lamSeq k ω - lam‖ < r}ᶜ =
      ⋂ k ≥ N + 1, lamSeq k ⁻¹' Bᶜ := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, Set.mem_iInter,
      Set.mem_preimage, B, Metric.mem_ball, dist_eq_norm, Nat.succ_le_iff]
  have hmeas_le : ∀ L : ℕ, P (⋂ k ≥ N + 1, lamSeq k ⁻¹' Bᶜ) ≤ q ^ L := fun L ↦ by
    have hsub : (⋂ k ≥ N + 1, lamSeq k ⁻¹' Bᶜ) ⊆
        ⋂ k ∈ Finset.Ico (N + 1) (N + 1 + L), lamSeq k ⁻¹' Bᶜ := by
      intro ω hω
      simp only [Set.mem_iInter, Finset.mem_Ico] at hω ⊢
      intro k hk
      exact hω k hk.1
    refine (measure_mono hsub).trans_eq ?_
    rw [hlam_indep.meas_biInter fun k _ ↦ ⟨Bᶜ, hB_meas.compl, rfl⟩]
    have hprod : ∏ k ∈ Finset.Ico (N + 1) (N + 1 + L), P (lamSeq k ⁻¹' Bᶜ) =
        ∏ _k ∈ Finset.Ico (N + 1) (N + 1 + L), q :=
      Finset.prod_congr rfl fun k _ ↦ hPBc k
    rw [hprod, Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]
  have hzero : P (⋂ k ≥ N + 1, lamSeq k ⁻¹' Bᶜ) = 0 :=
    le_antisymm
      (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt)
        (Eventually.of_forall hmeas_le))
      zero_le
  rw [ae_iff]
  change P {ω | ∃ k, N < k ∧ ‖lamSeq k ω - lam‖ < r}ᶜ = 0
  rw [hcompl_eq, hzero]

private lemma aestronglyMeasurable_comp_nat [MeasurableSpace Ω] {P : Measure Ω}
    {F : ℕ → Ω → ℝ} {τ : Ω → ℕ} (hτ : Measurable τ)
    (hF : ∀ m, AEStronglyMeasurable (F m) P) :
    AEStronglyMeasurable (fun ω ↦ F (τ ω) ω) P := by
  let g : ℕ → Ω → ℝ := fun m ↦ (hF m).mk (F m)
  have hg_meas : ∀ m, Measurable (g m) := fun m ↦ (hF m).stronglyMeasurable_mk.measurable
  have hcomp_meas : Measurable (fun ω ↦ g (τ ω) ω) := by
    intro s hs
    have heq : (fun ω ↦ g (τ ω) ω) ⁻¹' s = ⋃ m : ℕ, (τ ⁻¹' {m}) ∩ (g m ⁻¹' s) := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.iUnion fun m ↦ (hτ (MeasurableSet.singleton m)).inter (hg_meas m hs)
  refine hcomp_meas.aestronglyMeasurable.congr ?_
  filter_upwards [ae_all_iff.mpr fun m ↦ (hF m).ae_eq_mk] with ω hω
  exact (hω (τ ω)).symm

private lemma residUncertAt_zero_lam {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → C(X, EuclideanSpace ℝ (Fin M))}
    {μ₀ : X → EuclideanSpace ℝ (Fin M)} {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ}
    {σ : Fin M → ℝ} {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {εSeq : ℕ → Ω → Fin M → ℝ}
    {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M} (n : ℕ) (ω : Ω) :
    residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω 0 = 0 := by
  have hmax0 : ∀ g : X → EuclideanSpace ℝ (Fin M), maxScalarized g 0 = 0 := fun g ↦ by
    rw [maxScalarized_def]
    simp [linearScalarize_apply]
  rw [residUncertAt_def, residUncertOf_def]
  simp [hmax0]

end DyadicHitting

/-! ### 2. Convergence of C-MOKG with Random Scalarizations (`thm:app-cmokg-r-unif-zero-liminf`) -/

section RandomConvergenceMain

variable {X Ω : Type*} {M : ℕ}
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  [NeZero M] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ρ : Measure (EuclideanSpace ℝ (Fin M))}

/-- **Subsequence convergence for C-MOKG with random scalarizations**
(`thm:app-cmokg-r-unif-zero-liminf`, `paper.tex` lines 1150–1232): under an `η`-quasi-SUR design
with i.i.d. random preference weights whose distribution `ρ` assigns positive probability to every
ball around every simplex point, for every `λ ∈ Δ_M` there almost surely exists a strictly
increasing subsequence along which `sup_{x, m} α_{C-MOKG}^n(x, m; λ, c) → 0`. -/
theorem exists_subseq_tendsto_supCmokgAt_zero_ae
    {f : Ω → C(X, EuclideanSpace ℝ (Fin M))}
    {μ₀ : X → EuclideanSpace ℝ (Fin M)} {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ}
    (hμ₀ : Continuous μ₀) (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2)
    {σ c : Fin M → ℝ} (hc : ∀ m, 0 < c m)
    {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {εSeq : ℕ → Ω → Fin M → ℝ}
    {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M}
    {η : ℕ → ℝ}
    (hf : Measurable f) (hgp : IsMeanCovMultiGaussianProcess (fun x ω ↦ f ω x) μ₀ K₀ P)
    (hρ_supp : ∀ᵐ lam ∂ρ, lam ∈ Optimization.stdSimplex (Fin M))
    (hρ_pos : ∀ lam ∈ Optimization.stdSimplex (Fin M), ∀ r > 0,
      0 < ρ (Metric.ball lam r ∩ Optimization.stdSimplex (Fin M)))
    (hlam_meas : ∀ k, Measurable (lamSeq k))
    (hlam_law : ∀ k, HasLaw (lamSeq k) ρ P)
    (hlam_indep : iIndepFun lamSeq P)
    (hε_meas : ∀ k, Measurable (εSeq k))
    (hε_law : ∀ k m, HasLaw (fun ω ↦ εSeq k ω m) (gaussianReal 0 ((σ m) ^ 2).toNNReal) P)
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n))
    (hf_indep_lam : IndepFun f (fun ω k ↦ lamSeq k ω) P)
    (hε_indep : ∀ n, IndepFun
      (fun ω ↦ (histVal f lamSeq εSeq xRule mRule n ω, f ω)) (εSeq n) P)
    (hsur : IsQuasiSurRandom P f μ₀ K₀ σ c lamSeq εSeq xRule mRule η) :
    ∀ lam ∈ Optimization.stdSimplex (Fin M), ∀ᵐ ω ∂P,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j ↦ supCmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule (φ j) ω lam)
          atTop (𝓝 0) := by
  intro lam hlam
  let ℱ := obsFiltration hf hlam_meas hε_meas hx hm
  let nSeq : ℕ → Ω → ℕ := hitSeq lamSeq lam
  let H : ℕ → ℕ → Ω → ℝ := fun m k ω ↦
    residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule m ω (lamSeq k ω)
  let Hdiag : ℕ → Ω → ℝ := fun j ω ↦ H (nSeq j ω) (nSeq j ω) ω
  let Z_at : ℕ → Ω → ℝ := fun m ω ↦
    c (mRule m (histVal f lamSeq εSeq xRule mRule m ω)) *
      cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule m ω
        (xRule m (histVal f lamSeq εSeq xRule mRule m ω))
        (mRule m (histVal f lamSeq εSeq xRule mRule m ω)) (lamSeq m ω)
  let Z : ℕ → Ω → ℝ := fun j ω ↦ Z_at (nSeq j ω) ω
  have hnorm_int : Integrable (fun ω ↦ ‖f ω‖) P :=
    (hgp.hasGaussianLaw_continuousMap.memLp_norm_continuousMap (p := 1) (by simp)).integrable le_rfl
  have hlam_mem : ∀ k, ∀ᵐ ω ∂P, lamSeq k ω ∈ Optimization.stdSimplex (Fin M) := fun k ↦
    ae_of_ae_map (hlam_meas k).aemeasurable (by rw [(hlam_law k).map_eq]; exact hρ_supp)
  have hlam_mem_all : ∀ᵐ ω ∂P, ∀ k, lamSeq k ω ∈ Optimization.stdSimplex (Fin M) :=
    ae_all_iff.mpr hlam_mem
  have hdense : ∀ᵐ ω ∂P, ∀ j N : ℕ, ∃ k, N < k ∧ ‖lamSeq k ω - lam‖ < (2 : ℝ)⁻¹ ^ j :=
    ae_dense_hit_ball hlam_meas hlam_law hlam_indep hρ_pos hlam
  have hlam_m0 : ∀ k, Measurable[ℱ 0] (lamSeq k) := fun k ↦ by
    have heq : lamSeq k = (fun g : Hist M 0 ↦ histInit g k) ∘
        histVal f lamSeq εSeq xRule mRule 0 :=
      funext fun ω ↦ by
        change lamSeq k ω = histInit (histVal f lamSeq εSeq xRule mRule 0 ω) k
        rw [histInit_histVal]
    change Measurable[obsFiltration hf hlam_meas hε_meas hx hm 0] _
    rw [heq, obsFiltration_apply]
    exact ((measurable_pi_apply k).comp (measurable_histInit 0)).comp
      (comap_measurable (histVal f lamSeq εSeq xRule mRule 0))
  have hnSeq_m0 : ∀ j, Measurable[ℱ 0] (nSeq j) := fun j ↦ measurable_hitSeq hlam_m0 lam j
  have hnSeq_meas : ∀ j, Measurable (nSeq j) := fun j ↦ (hnSeq_m0 j).mono (ℱ.le 0) le_rfl
  have hlevel_m0 : ∀ j m, MeasurableSet[ℱ 0] {ω | nSeq j ω = m} := fun j m ↦
    measurableSet_hitSeq_eq hlam_m0 lam j m
  have hH_int : ∀ m k, Integrable (H m k) P := fun m k ↦
    integrable_residUncertAt_lamSeq hf hgp hlam_meas hε_meas hx hm hμ₀ hK₀ hε_law hf_indep_lam
      hε_indep m k (hlam_mem k)
  have hZ_at_ae : ∀ m, Z_at m =ᵐ[P] fun ω ↦ H m m ω - P[H (m + 1) m | ℱ m] ω := fun m ↦
    cmokgAt_next_lamSeq_ae_eq_sub_condExp_residUncert hf hgp hlam_meas hε_meas hx hm hμ₀ hK₀
      hε_law hf_indep_lam hε_indep hc m (hlam_mem m)
  have hZ_at_int : ∀ m, Integrable (Z_at m) P := fun m ↦
    ((hH_int m m).sub integrable_condExp).congr (hZ_at_ae m).symm
  have hZ_at_nn : ∀ m ω, 0 ≤ Z_at m ω := fun m ω ↦
    mul_nonneg (hc _).le (cmokgAt_nonneg hμ₀ hK₀ σ c hc lamSeq εSeq xRule mRule m ω _ _ _)
  have hZ_nn : ∀ j ω, 0 ≤ Z j ω := fun j ω ↦ hZ_at_nn (nSeq j ω) ω
  have hH_nn_all : ∀ᵐ ω ∂P, ∀ m k, 0 ≤ H m k ω :=
    ae_all_iff.mpr fun m ↦
      (residUncertAt_nonneg_ae hf hgp hlam_meas hε_meas hx hm hε_law hf_indep_lam hε_indep m).mono
        fun _ hω k ↦ hω (lamSeq k _)
  have hHdiag_nn : ∀ j, 0 ≤ᵐ[P] Hdiag j := fun j ↦
    hH_nn_all.mono fun ω hω ↦ hω (nSeq j ω) (nSeq j ω)
  have hHdiag_aesm : ∀ j, AEStronglyMeasurable (Hdiag j) P := fun j ↦
    aestronglyMeasurable_comp_nat (hnSeq_meas j) fun m ↦ (hH_int m m).aestronglyMeasurable
  have hZ_aesm : ∀ j, AEStronglyMeasurable (Z j) P := fun j ↦
    aestronglyMeasurable_comp_nat (hnSeq_meas j) fun m ↦ (hZ_at_int m).aestronglyMeasurable
  have hce_nn_each : ∀ m, ∀ᵐ ω ∂P, 0 ≤ P[fun ω' ↦ ‖f ω'‖ | ℱ m] ω := fun m ↦
    condExp_nonneg (ae_of_all _ fun ω' ↦ norm_nonneg (f ω'))
  -- Integrability of `Hdiag j` and `Z j` by partitioning over `{nSeq j = m} ∈ ℱ_0 ≤ ℱ_m`.
  have hHdiag_int : ∀ j, Integrable (Hdiag j) P := fun j ↦ by
    refine ⟨hHdiag_aesm j, ?_⟩
    let E : ℕ → Set Ω := fun m ↦ {ω | nSeq j ω = m}
    have hE_meas : ∀ m, MeasurableSet (E m) := fun m ↦ ℱ.le 0 _ (hlevel_m0 j m)
    have hE_disj : Pairwise (Function.onFun Disjoint E) := fun m₁ m₂ hne ↦
      Set.disjoint_left.2 fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    have hE_union : ⋃ m, E m = Set.univ := by
      ext ω; simp [E]
    have hcell_le : ∀ m, ∫⁻ ω in E m, ‖Hdiag j ω‖ₑ ∂P ≤
        ∫⁻ ω in E m, ENNReal.ofReal (2 * ‖f ω‖) ∂P := fun m ↦ by
      have hbd_m : ∀ᵐ ω ∂P.restrict (E m),
          ‖Hdiag j ω‖ₑ ≤ ENNReal.ofReal (2 * P[fun ω' ↦ ‖f ω'‖ | ℱ m] ω) := by
        filter_upwards [ae_restrict_mem (hE_meas m),
          ae_restrict_of_ae (abs_residUncertAt_sub_le_ae hf hgp hlam_meas hε_meas hx hm hε_law
            hf_indep_lam hε_indep m),
          ae_restrict_of_ae (hlam_mem m),
          ae_restrict_of_ae (hce_nn_each m)] with ω hωE hlip hmem hce_nn
        have hm_eq : nSeq j ω = m := hωE
        have hH_le : |H m m ω| ≤ 2 * P[fun ω' ↦ ‖f ω'‖ | ℱ m] ω := by
          have h0 := hlip (lamSeq m ω) 0
          rw [residUncertAt_zero_lam, sub_zero, sub_zero] at h0
          have hnorm1 : ‖lamSeq m ω‖ ≤ 1 := norm_le_one_of_mem_stdSimplex hmem
          have hmul : 2 * ‖lamSeq m ω‖ * P[fun ω' ↦ ‖f ω'‖ | ℱ m] ω ≤
              2 * P[fun ω' ↦ ‖f ω'‖ | ℱ m] ω := by nlinarith
          exact h0.trans hmul
        rw [Real.eNorm_eq_ofReal_abs]
        dsimp only [Hdiag]
        rw [hm_eq]
        exact ENNReal.ofReal_le_ofReal hH_le
      calc ∫⁻ ω in E m, ‖Hdiag j ω‖ₑ ∂P
          ≤ ∫⁻ ω in E m, ENNReal.ofReal (2 * P[fun ω' ↦ ‖f ω'‖ | ℱ m] ω) ∂P :=
            lintegral_mono_ae hbd_m
        _ = ENNReal.ofReal (∫ ω in E m, 2 * P[fun ω' ↦ ‖f ω'‖ | ℱ m] ω ∂P) :=
            (ofReal_integral_eq_lintegral_ofReal
              ((integrable_condExp.const_mul 2).integrableOn)
              (ae_restrict_of_ae ((hce_nn_each m).mono fun _ h ↦
                mul_nonneg (by norm_num) h))).symm
        _ = ENNReal.ofReal (∫ ω in E m, 2 * ‖f ω‖ ∂P) := by
            rw [integral_const_mul, integral_const_mul,
              setIntegral_condExp (ℱ.le m) hnorm_int (ℱ.mono (Nat.zero_le m) _ (hlevel_m0 j m))]
        _ = ∫⁻ ω in E m, ENNReal.ofReal (2 * ‖f ω‖) ∂P :=
            ofReal_integral_eq_lintegral_ofReal ((hnorm_int.const_mul 2).integrableOn)
              (ae_of_all _ fun ω ↦ by positivity)
    calc ∫⁻ ω, ‖Hdiag j ω‖ₑ ∂P
        = ∫⁻ ω in ⋃ m, E m, ‖Hdiag j ω‖ₑ ∂P := by rw [hE_union, Measure.restrict_univ]
      _ = ∑' m, ∫⁻ ω in E m, ‖Hdiag j ω‖ₑ ∂P := lintegral_iUnion hE_meas hE_disj _
      _ ≤ ∑' m, ∫⁻ ω in E m, ENNReal.ofReal (2 * ‖f ω‖) ∂P := tsum_le_tsum hcell_le
      _ = ∫⁻ ω in ⋃ m, E m, ENNReal.ofReal (2 * ‖f ω‖) ∂P :=
          (lintegral_iUnion hE_meas hE_disj _).symm
      _ = ∫⁻ ω, ENNReal.ofReal (2 * ‖f ω‖) ∂P := by rw [hE_union, Measure.restrict_univ]
      _ = ENNReal.ofReal (∫ ω, 2 * ‖f ω‖ ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal (hnorm_int.const_mul 2)
            (ae_of_all _ fun _ ↦ by positivity)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hZ_int : ∀ j, Integrable (Z j) P := fun j ↦ by
    have hle_all : ∀ᵐ ω ∂P, ∀ m, Z_at m ω ≤ H m m ω :=
      ae_all_iff.mpr fun m ↦
        (mul_cmokgAt_le_residUncertAt_ae hf hgp hlam_meas hε_meas hx hm hε_law hf_indep_lam
          hε_indep hc m).mono fun ω hω ↦ hω _ _ (lamSeq m ω)
    refine (hHdiag_int j).mono' (hZ_aesm j) ?_
    filter_upwards [hle_all] with ω hω
    rw [Real.norm_of_nonneg (hZ_nn j ω)]
    exact hω (nSeq j ω)
  -- Key telescoping expectation inequality on each step `j`.
  have hint_Z_step : ∀ j,
      ∫ ω, Z j ω ∂P ≤
        (∫ ω, Hdiag j ω ∂P - ∫ ω, Hdiag (j + 1) ω ∂P) +
          2 * stepBound j * ∫ ω, ‖f ω‖ ∂P := fun j ↦ by
    let S : ℕ × ℕ → Set Ω := fun p ↦ {ω | nSeq j ω = p.1 ∧ nSeq (j + 1) ω = p.2}
    have hS_m0 : ∀ p, MeasurableSet[ℱ 0] (S p) := fun p ↦
      (hlevel_m0 j p.1).inter (hlevel_m0 (j + 1) p.2)
    have hS_meas : ∀ p, MeasurableSet (S p) := fun p ↦ ℱ.le 0 _ (hS_m0 p)
    have hS_disj : Pairwise (Function.onFun Disjoint S) := fun p₁ p₂ hne ↦
      Set.disjoint_left.2 fun ω h₁ h₂ ↦
        hne (Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2))
    have hS_union : ⋃ p, S p = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨(nSeq j ω, nSeq (j + 1) ω), rfl, rfl⟩
    let R : Ω → ℝ := fun ω ↦ (Hdiag j ω - Hdiag (j + 1) ω) + 2 * stepBound j * ‖f ω‖
    have hR_int : Integrable R P :=
      ((hHdiag_int j).sub (hHdiag_int (j + 1))).add (hnorm_int.const_mul (2 * stepBound j))
    have hcell : ∀ p : ℕ × ℕ, ∫ ω in S p, Z j ω ∂P ≤ ∫ ω in S p, R ω ∂P := fun ⟨m, m'⟩ ↦ by
      by_cases hmm' : m < m'
      · have hS_m : MeasurableSet[ℱ m] (S (m, m')) := ℱ.mono (Nat.zero_le m) _ (hS_m0 (m, m'))
        have hS_m1 : MeasurableSet[ℱ (m + 1)] (S (m, m')) :=
          ℱ.mono (Nat.zero_le (m + 1)) _ (hS_m0 (m, m'))
        have hS_m' : MeasurableSet[ℱ m'] (S (m, m')) := ℱ.mono (Nat.zero_le m') _ (hS_m0 (m, m'))
        have hZ_eq : ∫ ω in S (m, m'), Z j ω ∂P =
            ∫ ω in S (m, m'), H m m ω ∂P - ∫ ω in S (m, m'), H (m + 1) m ω ∂P := by
          calc ∫ ω in S (m, m'), Z j ω ∂P
              = ∫ ω in S (m, m'), Z_at m ω ∂P :=
                setIntegral_congr_fun (hS_meas (m, m')) fun ω hω ↦ by simp [Z, hω.1]
            _ = ∫ ω in S (m, m'), (H m m ω - P[H (m + 1) m | ℱ m] ω) ∂P :=
                setIntegral_congr_ae (hS_meas (m, m')) ((hZ_at_ae m).mono fun ω hω _ ↦ hω)
            _ = ∫ ω in S (m, m'), H m m ω ∂P -
                  ∫ ω in S (m, m'), P[H (m + 1) m | ℱ m] ω ∂P :=
                integral_sub (hH_int m m).integrableOn integrable_condExp.integrableOn
            _ = ∫ ω in S (m, m'), H m m ω ∂P - ∫ ω in S (m, m'), H (m + 1) m ω ∂P := by
                rw [setIntegral_condExp (ℱ.le m) (hH_int (m + 1) m) hS_m]
        have hsup_le : ∫ ω in S (m, m'), H m' m ω ∂P ≤ ∫ ω in S (m, m'), H (m + 1) m ω ∂P := by
          rw [← setIntegral_condExp (ℱ.le (m + 1)) (hH_int m' m) hS_m1]
          exact setIntegral_mono_ae integrable_condExp.integrableOn (hH_int (m + 1) m).integrableOn
            (condExp_residUncertAt_lamSeq_le_ae hf hgp hlam_meas hε_meas hx hm hμ₀ hK₀ hε_law
              hf_indep_lam hε_indep hmm' m (hlam_mem m))
        have hlip_le : ∫ ω in S (m, m'), H m' m' ω ∂P - ∫ ω in S (m, m'), H m' m ω ∂P ≤
            2 * stepBound j * ∫ ω in S (m, m'), ‖f ω‖ ∂P := by
          rw [← integral_sub (hH_int m' m').integrableOn (hH_int m' m).integrableOn]
          have hpoint : ∀ᵐ ω ∂P.restrict (S (m, m')),
              H m' m' ω - H m' m ω ≤ 2 * stepBound j * P[fun ω' ↦ ‖f ω'‖ | ℱ m'] ω := by
            filter_upwards [ae_restrict_mem (hS_meas (m, m')),
              ae_restrict_of_ae (abs_residUncertAt_sub_le_ae hf hgp hlam_meas hε_meas hx hm hε_law
                hf_indep_lam hε_indep m'),
              ae_restrict_of_ae hdense,
              ae_restrict_of_ae hlam_mem_all,
              ae_restrict_of_ae (hce_nn_each m')] with ω hωS hlip hωd hωs hce_nn
            have hstep : ‖lamSeq m' ω - lamSeq m ω‖ ≤ stepBound j := by
              have h1 : nSeq j ω = m := hωS.1
              have h2 : nSeq (j + 1) ω = m' := hωS.2
              rw [← h1, ← h2]
              exact hitSeq_step_norm_le hωd hωs j
            calc H m' m' ω - H m' m ω
                ≤ |H m' m' ω - H m' m ω| := le_abs_self _
              _ ≤ 2 * ‖lamSeq m' ω - lamSeq m ω‖ * P[fun ω' ↦ ‖f ω'‖ | ℱ m'] ω :=
                  hlip (lamSeq m' ω) (lamSeq m ω)
              _ ≤ 2 * stepBound j * P[fun ω' ↦ ‖f ω'‖ | ℱ m'] ω := by
                  nlinarith
          calc ∫ ω in S (m, m'), (H m' m' ω - H m' m ω) ∂P
              ≤ ∫ ω in S (m, m'), 2 * stepBound j * P[fun ω' ↦ ‖f ω'‖ | ℱ m'] ω ∂P :=
                integral_mono_ae ((hH_int m' m').sub (hH_int m' m)).integrableOn
                  (integrable_condExp.const_mul (2 * stepBound j)).integrableOn hpoint
            _ = 2 * stepBound j * ∫ ω in S (m, m'), ‖f ω‖ ∂P := by
                rw [integral_const_mul, setIntegral_condExp (ℱ.le m') hnorm_int hS_m']
        have hH1_eq : ∫ ω in S (m, m'), H m m ω ∂P = ∫ ω in S (m, m'), Hdiag j ω ∂P :=
          setIntegral_congr_fun (hS_meas (m, m')) fun ω hω ↦ by simp [Hdiag, hω.1]
        have hH2_eq : ∫ ω in S (m, m'), H m' m' ω ∂P = ∫ ω in S (m, m'), Hdiag (j + 1) ω ∂P :=
          setIntegral_congr_fun (hS_meas (m, m')) fun ω hω ↦ by simp [Hdiag, hω.2]
        have hR_eq : ∫ ω in S (m, m'), R ω ∂P =
            ∫ ω in S (m, m'), Hdiag j ω ∂P - ∫ ω in S (m, m'), Hdiag (j + 1) ω ∂P +
              2 * stepBound j * ∫ ω in S (m, m'), ‖f ω‖ ∂P := by
          dsimp only [R]
          rw [integral_add
                (f := fun ω ↦ Hdiag j ω - Hdiag (j + 1) ω)
                (g := fun ω ↦ 2 * stepBound j * ‖f ω‖)
                ((hHdiag_int j).sub (hHdiag_int (j + 1))).integrableOn
                (hnorm_int.const_mul _).integrableOn,
            integral_sub (hHdiag_int j).integrableOn (hHdiag_int (j + 1)).integrableOn,
            integral_const_mul]
        linarith
      · have hemp : S (m, m') = ∅ := by
          ext ω
          simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2⟩
          exact hmm' (h1 ▸ h2 ▸ hitSeq_lt_succ lamSeq lam j ω)
        simp [hemp]
    have hZ_sum : HasSum (fun p ↦ ∫ ω in S p, Z j ω ∂P) (∫ ω, Z j ω ∂P) := by
      have h := hasSum_integral_iUnion hS_meas hS_disj (hZ_int j).integrableOn
      rwa [hS_union, Measure.restrict_univ] at h
    have hR_sum : HasSum (fun p ↦ ∫ ω in S p, R ω ∂P) (∫ ω, R ω ∂P) := by
      have h := hasSum_integral_iUnion hS_meas hS_disj hR_int.integrableOn
      rwa [hS_union, Measure.restrict_univ] at h
    have hle := hasSum_le hcell hZ_sum hR_sum
    have hR_tot : ∫ ω, R ω ∂P =
        (∫ ω, Hdiag j ω ∂P - ∫ ω, Hdiag (j + 1) ω ∂P) +
          2 * stepBound j * ∫ ω, ‖f ω‖ ∂P := by
      dsimp only [R]
      rw [integral_add
            (f := fun ω ↦ Hdiag j ω - Hdiag (j + 1) ω)
            (g := fun ω ↦ 2 * stepBound j * ‖f ω‖)
            ((hHdiag_int j).sub (hHdiag_int (j + 1))) (hnorm_int.const_mul _),
        integral_sub (hHdiag_int j) (hHdiag_int (j + 1)), integral_const_mul]
    linarith
  -- Telescoping bound over `j ∈ Finset.range J` implies `∑' j, ENNReal.ofReal (Z j ω) < ⊤` a.s.
  let B : ℝ := ∫ ω, Hdiag 0 ω ∂P + 8 * ∫ ω, ‖f ω‖ ∂P
  have hsum_Z_le : ∀ J : ℕ, ∑ j ∈ Finset.range J, ∫ ω, Z j ω ∂P ≤ B := fun J ↦ by
    have htel : ∑ j ∈ Finset.range J, (∫ ω, Hdiag j ω ∂P - ∫ ω, Hdiag (j + 1) ω ∂P) =
        ∫ ω, Hdiag 0 ω ∂P - ∫ ω, Hdiag J ω ∂P := by
      induction J with
      | zero => simp
      | succ J ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    have hHJ_nn : 0 ≤ ∫ ω, Hdiag J ω ∂P := integral_nonneg_of_ae (hHdiag_nn J)
    have hnorm_nn : 0 ≤ ∫ ω, ‖f ω‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
    calc ∑ j ∈ Finset.range J, ∫ ω, Z j ω ∂P
        ≤ ∑ j ∈ Finset.range J,
            ((∫ ω, Hdiag j ω ∂P - ∫ ω, Hdiag (j + 1) ω ∂P) +
              2 * stepBound j * ∫ ω, ‖f ω‖ ∂P) :=
          Finset.sum_le_sum fun j _ ↦ hint_Z_step j
      _ = (∫ ω, Hdiag 0 ω ∂P - ∫ ω, Hdiag J ω ∂P) +
            2 * (∑ j ∈ Finset.range J, stepBound j) * ∫ ω, ‖f ω‖ ∂P := by
          rw [Finset.sum_add_distrib, htel, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ ∫ ω, Hdiag 0 ω ∂P + 2 * 4 * ∫ ω, ‖f ω‖ ∂P := by
          have hstep4 := sum_stepBound_le J
          nlinarith
      _ = B := by dsimp only [B]; ring
  have hlint_lt : ∫⁻ ω, ∑' j, ENNReal.ofReal (Z j ω) ∂P < ⊤ := by
    rw [lintegral_tsum fun j ↦ (hZ_aesm j).aemeasurable.ennreal_ofReal]
    have htsum_le : ∑' j, ∫⁻ ω, ENNReal.ofReal (Z j ω) ∂P ≤ ENNReal.ofReal B := by
      refine ENNReal.tsum_le_of_sum_range_le fun J ↦ ?_
      have hconv : ∀ j, ∫⁻ ω, ENNReal.ofReal (Z j ω) ∂P = ENNReal.ofReal (∫ ω, Z j ω ∂P) :=
        fun j ↦ (ofReal_integral_eq_lintegral_ofReal (hZ_int j)
          (ae_of_all _ fun ω ↦ hZ_nn j ω)).symm
      simp_rw [hconv]
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ integral_nonneg fun ω ↦ hZ_nn j ω]
      exact ENNReal.ofReal_le_ofReal (hsum_Z_le J)
    exact htsum_le.trans_lt ENNReal.ofReal_lt_top
  have hZ_tendsto : ∀ᵐ ω ∂P, Tendsto (fun j ↦ Z j ω) atTop (𝓝 0) := by
    have hae_fin : ∀ᵐ ω ∂P, ∑' j, ENNReal.ofReal (Z j ω) < ⊤ :=
      ae_lt_top' (AEMeasurable.tsum fun j ↦ (hZ_aesm j).aemeasurable.ennreal_ofReal)
        hlint_lt.ne
    filter_upwards [hae_fin] with ω hfin
    have hsumm : Summable (fun j ↦ Z j ω) := by
      refine summable_of_sum_range_le (c := (∑' j, ENNReal.ofReal (Z j ω)).toReal)
        (fun j ↦ hZ_nn j ω) fun J ↦ ?_
      have h1 : ENNReal.ofReal (∑ j ∈ Finset.range J, Z j ω) ≤
          ∑' j, ENNReal.ofReal (Z j ω) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hZ_nn j ω]
        exact sum_le_tsum (Finset.range J)
      exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp h1
    exact hsumm.tendsto_atTop_zero
  -- Assemble the full-measure event and deduce `supCmokgAt (nSeq j ω) ω lam → 0`.
  obtain ⟨_, hη_lim, hsur_ae⟩ := (isQuasiSurRandom_iff P f μ₀ K₀ σ c lamSeq εSeq xRule mRule η).mp
    hsur
  let cMin : ℝ := Finset.univ.inf' Finset.univ_nonempty c
  have hcMin_pos : 0 < cMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun m _ ↦ hc m
  have hcMin_le : ∀ m : Fin M, cMin ≤ c m := fun m ↦ Finset.inf'_le c (Finset.mem_univ m)
  have hsur_all : ∀ᵐ ω ∂P, ∀ n,
      supCmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω (lamSeq n ω) - η n <
        cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω
          (xRule n (histVal f lamSeq εSeq xRule mRule n ω))
          (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) (lamSeq n ω) :=
    ae_all_iff.mpr hsur_ae
  have hlip_all : ∀ᵐ ω ∂P, ∀ (n : ℕ) (x : X) (m : Fin M)
      (lam₁ lam₂ : EuclideanSpace ℝ (Fin M)),
      |cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam₁ -
        cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam₂| ≤
      (2 / c m) * ‖lam₁ - lam₂‖ * P[fun ω' ↦ ‖f ω'‖ | ℱ n] ω :=
    ae_all_iff.mpr fun n ↦
      abs_cmokgAt_sub_le_ae hf hgp hlam_meas hε_meas hx hm hε_law hf_indep_lam hε_indep hc n
  have hbdd_all : ∀ᵐ ω ∂P, ∀ (n : ℕ) (lam' : EuclideanSpace ℝ (Fin M)),
      BddAbove (Set.range fun p : X × Fin M ↦
        cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω p.1 p.2 lam') :=
    ae_all_iff.mpr fun n ↦
      bddAbove_range_cmokgAt_ae hf hgp hlam_meas hε_meas hx hm hε_law hf_indep_lam hε_indep hc n
  have hce_nn_all : ∀ᵐ ω ∂P, ∀ n, 0 ≤ P[fun ω' ↦ ‖f ω'‖ | ℱ n] ω :=
    ae_all_iff.mpr hce_nn_each
  have hlevy : ∀ᵐ ω ∂P, Tendsto (fun n ↦ P[fun ω' ↦ ‖f ω'‖ | ℱ n] ω) atTop
      (𝓝 (P[fun ω' ↦ ‖f ω'‖ | ⨆ n, ℱ n] ω)) :=
    tendsto_ae_condExp (ℱ := ℱ) (fun ω' ↦ ‖f ω'‖)
  filter_upwards [hdense, hZ_tendsto, hsur_all, hlip_all, hbdd_all, hce_nn_all, hlevy] with
    ω hωd hωZ hωsur hωlip hωbdd hωce_nn hωlevy
  let φ : ℕ → ℕ := fun j ↦ nSeq j ω
  have hφ_mono : StrictMono φ := strictMono_hitSeq lamSeq lam ω
  refine ⟨φ, hφ_mono, ?_⟩
  have hsup_nn : ∀ n, 0 ≤ supCmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω lam := fun n ↦ by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    rw [supCmokgAt_def]
    exact (cmokgAt_nonneg hμ₀ hK₀ σ c hc lamSeq εSeq xRule mRule n ω x₀ 0 lam).trans
      (le_ciSup (hωbdd n lam) (x₀, 0))
  have hupper : ∀ j,
      supCmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule (φ j) ω lam ≤
        Z j ω / cMin + η (φ j) +
          (2 / cMin) * ‖lam - lamSeq (φ j) ω‖ * P[fun ω' ↦ ‖f ω'‖ | ℱ (φ j)] ω := fun j ↦ by
    let n := φ j
    have hcm_le : cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω
        (xRule n (histVal f lamSeq εSeq xRule mRule n ω))
        (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) (lamSeq n ω) ≤ Z j ω / cMin := by
      rw [le_div_iff₀ hcMin_pos]
      have hnn := cmokgAt_nonneg (f := f) hμ₀ hK₀ σ c hc lamSeq εSeq xRule mRule n ω
        (xRule n (histVal f lamSeq εSeq xRule mRule n ω))
        (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) (lamSeq n ω)
      calc cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω
              (xRule n (histVal f lamSeq εSeq xRule mRule n ω))
              (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) (lamSeq n ω) * cMin
          ≤ cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω
              (xRule n (histVal f lamSeq εSeq xRule mRule n ω))
              (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) (lamSeq n ω) *
            c (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) :=
          mul_le_mul_of_nonneg_left (hcMin_le _) hnn
        _ = Z j ω := mul_comm _ _
    have hsup_lamn : supCmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω (lamSeq n ω) ≤
        Z j ω / cMin + η n := by
      have hlt := hωsur n
      linarith
    rw [supCmokgAt_def]
    refine ciSup_le fun ⟨x, m⟩ ↦ ?_
    have hdiff := hωlip n x m lam (lamSeq n ω)
    have hinv : 2 / c m ≤ 2 / cMin :=
      div_le_div_of_nonneg_left (by norm_num) hcMin_pos (hcMin_le m)
    have hlip_cMin : (2 / c m) * ‖lam - lamSeq n ω‖ * P[fun ω' ↦ ‖f ω'‖ | ℱ n] ω ≤
        (2 / cMin) * ‖lam - lamSeq n ω‖ * P[fun ω' ↦ ‖f ω'‖ | ℱ n] ω :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hinv (norm_nonneg _)) (hωce_nn n)
    have hle_sup : cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m (lamSeq n ω) ≤
        supCmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω (lamSeq n ω) := by
      rw [supCmokgAt_def]
      exact le_ciSup (hωbdd n (lamSeq n ω)) (x, m)
    linarith [le_abs_self (cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam -
      cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m (lamSeq n ω))]
  have hlim_Z : Tendsto (fun j ↦ Z j ω / cMin) atTop (𝓝 0) := by
    simpa [zero_div] using hωZ.div_const cMin
  have hlim_η : Tendsto (fun j ↦ η (φ j)) atTop (𝓝 0) :=
    hη_lim.comp hφ_mono.tendsto_atTop
  have hlim_dist : Tendsto (fun j ↦ ‖lam - lamSeq (φ j) ω‖) atTop (𝓝 0) :=
    tendsto_norm_sub_hitSeq_zero hωd
  have hlim_ce : Tendsto (fun j ↦ P[fun ω' ↦ ‖f ω'‖ | ℱ (φ j)] ω) atTop
      (𝓝 (P[fun ω' ↦ ‖f ω'‖ | ⨆ n, ℱ n] ω)) :=
    hωlevy.comp hφ_mono.tendsto_atTop
  have hlim_prod : Tendsto
      (fun j ↦ (2 / cMin) * ‖lam - lamSeq (φ j) ω‖ * P[fun ω' ↦ ‖f ω'‖ | ℱ (φ j)] ω)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hlim_dist).mul hlim_ce
  have hlim_rhs : Tendsto (fun j ↦ Z j ω / cMin + η (φ j) +
      (2 / cMin) * ‖lam - lamSeq (φ j) ω‖ * P[fun ω' ↦ ‖f ω'‖ | ℱ (φ j)] ω) atTop (𝓝 0) := by
    simpa using (hlim_Z.add hlim_η).add hlim_prod
  exact squeeze_zero (fun j ↦ hsup_nn (φ j)) hupper hlim_rhs

/-- **`ℝ≥0∞`-valued `liminf` convergence for C-MOKG with random scalarizations**
(`thm:app-cmokg-r-unif-zero-liminf`, `paper.tex` lines 1150–1157). -/
theorem liminf_ofReal_supCmokgAt_zero_ae
    {f : Ω → C(X, EuclideanSpace ℝ (Fin M))}
    {μ₀ : X → EuclideanSpace ℝ (Fin M)} {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ}
    (hμ₀ : Continuous μ₀) (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2)
    {σ c : Fin M → ℝ} (hc : ∀ m, 0 < c m)
    {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {εSeq : ℕ → Ω → Fin M → ℝ}
    {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M}
    {η : ℕ → ℝ}
    (hf : Measurable f) (hgp : IsMeanCovMultiGaussianProcess (fun x ω ↦ f ω x) μ₀ K₀ P)
    (hρ_supp : ∀ᵐ lam ∂ρ, lam ∈ Optimization.stdSimplex (Fin M))
    (hρ_pos : ∀ lam ∈ Optimization.stdSimplex (Fin M), ∀ r > 0,
      0 < ρ (Metric.ball lam r ∩ Optimization.stdSimplex (Fin M)))
    (hlam_meas : ∀ k, Measurable (lamSeq k))
    (hlam_law : ∀ k, HasLaw (lamSeq k) ρ P)
    (hlam_indep : iIndepFun lamSeq P)
    (hε_meas : ∀ k, Measurable (εSeq k))
    (hε_law : ∀ k m, HasLaw (fun ω ↦ εSeq k ω m) (gaussianReal 0 ((σ m) ^ 2).toNNReal) P)
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n))
    (hf_indep_lam : IndepFun f (fun ω k ↦ lamSeq k ω) P)
    (hε_indep : ∀ n, IndepFun
      (fun ω ↦ (histVal f lamSeq εSeq xRule mRule n ω, f ω)) (εSeq n) P)
    (hsur : IsQuasiSurRandom P f μ₀ K₀ σ c lamSeq εSeq xRule mRule η) :
    ∀ lam ∈ Optimization.stdSimplex (Fin M), ∀ᵐ ω ∂P,
      Filter.liminf
        (fun n ↦ ENNReal.ofReal (supCmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω lam))
        atTop = 0 := by
  intro lam hlam
  have hbdd_all : ∀ᵐ ω ∂P, ∀ n,
      BddAbove (Set.range fun p : X × Fin M ↦
        cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω p.1 p.2 lam) :=
    ae_all_iff.mpr fun n ↦
      (bddAbove_range_cmokgAt_ae hf hgp hlam_meas hε_meas hx hm hε_law hf_indep_lam hε_indep hc n
        ).mono fun _ hω ↦ hω lam
  filter_upwards [exists_subseq_tendsto_supCmokgAt_zero_ae hμ₀ hK₀ hc hf hgp hρ_supp hρ_pos
      hlam_meas hlam_law hlam_indep hε_meas hε_law hx hm hf_indep_lam hε_indep hsur lam hlam,
    hbdd_all] with ω hsub hbdd
  have hnn : ∀ n, 0 ≤ supCmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω lam := fun n ↦ by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    rw [supCmokgAt_def]
    exact (cmokgAt_nonneg hμ₀ hK₀ σ c hc lamSeq εSeq xRule mRule n ω x₀ 0 lam).trans
      (le_ciSup (hbdd n) (x₀, 0))
  exact (exists_subseq_tendsto_zero_of_liminf_ofReal_eq_zero hnn).mpr hsub

-- @probe_exempt
/-- **Real-valued `liminf` convergence for C-MOKG with random scalarizations**
(`thm:app-cmokg-r-unif-zero-liminf`, `paper.tex` lines 1150–1157): for every preference vector
`λ ∈ Δ_M`, `liminf_{n → ∞} sup_{x ∈ X, m ∈ [M]} α_{C-MOKG}^n(x, m; λ, c) = 0` almost surely. -/
theorem liminf_supCmokgAt_zero_ae
    {f : Ω → C(X, EuclideanSpace ℝ (Fin M))}
    {μ₀ : X → EuclideanSpace ℝ (Fin M)} {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ}
    (hμ₀ : Continuous μ₀) (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2)
    {σ c : Fin M → ℝ} (hc : ∀ m, 0 < c m)
    {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {εSeq : ℕ → Ω → Fin M → ℝ}
    {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M}
    {η : ℕ → ℝ}
    (hf : Measurable f) (hgp : IsMeanCovMultiGaussianProcess (fun x ω ↦ f ω x) μ₀ K₀ P)
    (hρ_supp : ∀ᵐ lam ∂ρ, lam ∈ Optimization.stdSimplex (Fin M))
    (hρ_pos : ∀ lam ∈ Optimization.stdSimplex (Fin M), ∀ r > 0,
      0 < ρ (Metric.ball lam r ∩ Optimization.stdSimplex (Fin M)))
    (hlam_meas : ∀ k, Measurable (lamSeq k))
    (hlam_law : ∀ k, HasLaw (lamSeq k) ρ P)
    (hlam_indep : iIndepFun lamSeq P)
    (hε_meas : ∀ k, Measurable (εSeq k))
    (hε_law : ∀ k m, HasLaw (fun ω ↦ εSeq k ω m) (gaussianReal 0 ((σ m) ^ 2).toNNReal) P)
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n))
    (hf_indep_lam : IndepFun f (fun ω k ↦ lamSeq k ω) P)
    (hε_indep : ∀ n, IndepFun
      (fun ω ↦ (histVal f lamSeq εSeq xRule mRule n ω, f ω)) (εSeq n) P)
    (hsur : IsQuasiSurRandom P f μ₀ K₀ σ c lamSeq εSeq xRule mRule η) :
    ∀ lam ∈ Optimization.stdSimplex (Fin M), ∀ᵐ ω ∂P,
      Filter.liminf (fun n ↦ supCmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω lam) atTop = 0 := by
  intro lam hlam
  have hbdd_all : ∀ᵐ ω ∂P, ∀ n,
      BddAbove (Set.range fun p : X × Fin M ↦
        cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω p.1 p.2 lam) :=
    ae_all_iff.mpr fun n ↦
      (bddAbove_range_cmokgAt_ae hf hgp hlam_meas hε_meas hx hm hε_law hf_indep_lam hε_indep hc n
        ).mono fun _ hω ↦ hω lam
  filter_upwards [exists_subseq_tendsto_supCmokgAt_zero_ae hμ₀ hK₀ hc hf hgp hρ_supp hρ_pos
      hlam_meas hlam_law hlam_indep hε_meas hε_law hx hm hf_indep_lam hε_indep hsur lam hlam,
    hbdd_all] with ω hsub hbdd
  have hnn : ∀ n, 0 ≤ supCmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω lam := fun n ↦ by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    rw [supCmokgAt_def]
    exact (cmokgAt_nonneg hμ₀ hK₀ σ c hc lamSeq εSeq xRule mRule n ω x₀ 0 lam).trans
      (le_ciSup (hbdd n) (x₀, 0))
  have hcob : IsCoboundedUnder (· ≥ ·) atTop
      (fun n ↦ supCmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω lam) := by
    obtain ⟨φ, hφ_mono, hφ_lim⟩ := hsub
    refine ⟨0, fun b hb ↦ ?_⟩
    exact ge_of_tendsto hφ_lim (hφ_mono.tendsto_atTop.eventually hb)
  exact (exists_subseq_tendsto_zero_of_liminf_eq_zero hnn hcob).mpr hsub

end RandomConvergenceMain

end Papers.arxiv_2302_01310
