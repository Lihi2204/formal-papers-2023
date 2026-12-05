module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alejandro Cholaquidis, Leonardo Moreno, and Beatriz Pateiro-López, "On standardness: estimation of
the standardness constant and decidability aspects" (earlier version: "On standardness and the
non-estimability of certain functionals of a set"), arXiv:2306.16295,
https://arxiv.org/abs/2306.16295. Original paper copyright (c) 2023-2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2306_16295/README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2306_16295.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Covering.PackingNumber
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.Moments.Bernstein

/-!
# Estimation of the Standardness Constant (`th:esti`)

Formalization of Theorem `th:esti` and its rate/consistency corollaries in Section 4
(`Estimation of the standardness constant`, lines 358–385) and Appendix A (lines 659–712) of
Cholaquidis, Moreno, and Pateiro-López, *On standardness: estimation of the standardness constant
and decidability aspects* (`arXiv:2306.16295`,
`arxiv_13_09_24.tex`):

- **Plug-in standardness estimation (`th:esti`)**: sharp almost-sure convergence rate
  $\beta_n |\hat{\Upsilon}_n - \Upsilon(S, \nu)| \to 0$ (`tendsto_plugInStandardness_rate_ae`),
  polynomial/Hölder bias rate corollary (`tendsto_plugInStandardness_rate_ae_of_isBigO`), and
  unconditional almost-sure consistency $\hat{\Upsilon}_n \to \Upsilon(S, \nu)$
  (`tendsto_plugInStandardness_ae`).

The sharpness counterexample to the literal $\beta_n \Omega(r_n^{1 + \gamma}) \to 0$ condition in
`th:esti` is formalized in `Papers/arxiv_2306_16295/EstimationCounterexample.lean`, and
Proposition `omega` together with Subsection 4.1 (`sesgo`, bias-corrected standardness estimation)
are formalized in `Papers/arxiv_2306_16295/BiasCorrection.lean`.

## Main declarations

- `Papers.arxiv_2306_16295.tendsto_plugInStandardness_rate_ae`: repaired almost-sure convergence
  rate for `plugInStandardness`.
- `Papers.arxiv_2306_16295.tendsto_plugInStandardness_rate_ae_of_isBigO`: convergence-rate
  corollary under $\Omega(r) = O(r^\alpha)$ and $\beta_n r_n^\alpha \to 0$.
- `Papers.arxiv_2306_16295.tendsto_plugInStandardness_ae`: almost-sure consistency of
  `plugInStandardness`.

## Source correspondence

From `arxiv_13_09_24.tex`:
- Section 4, Theorem `th:esti` (lines 369–379, proof lines 659–712):
  `tendsto_plugInStandardness_rate_ae`, `tendsto_plugInStandardness_rate_ae_of_isBigO`,
  `tendsto_plugInStandardness_ae`.

## Formalization Notes

- In `th:esti` (line 376), assuming $\beta_n \Omega(r_n^{1 + \gamma}) \to 0$ for some $\gamma > 0$
  does not control the first-order bias $\beta_n \Omega(r_n)$: on $S = [0, 1] \subseteq
  \mathbb{R}^1$ with density $f(x) = \frac{2}{3}(1 + x)$, $\Omega(r) = r / 6$ for $0 < r \le 1$, so
  $r_n = (n + 1)^{-1/6}$, $\beta_n = (n + 1)^{1/4}$, $\gamma = 1$ satisfy all literal hypotheses
  while $\beta_n |\hat{\Upsilon}_n - \Upsilon(S, \nu)| \to +\infty$ almost surely (see
  `Papers/arxiv_2306_16295/EstimationCounterexample.lean`). Replacing
  $\beta_n \Omega(r_n^{1 + \gamma}) \to 0$ by $\beta_n \Omega(r_n) \to 0$ and
  $\beta_n \Omega(r_n + K(\log(n) / n)^{1/d}) \to 0$ yields the sharp almost-sure rate
  (`tendsto_plugInStandardness_rate_ae`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16295

open Asymptotics Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Private Foundational Bridges and Concentration Helpers -/

section PrivateHelpers

private lemma support_nonempty_of_isProbabilityMeasure {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] :
    ν.support.Nonempty :=
  Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)

private lemma measure_inter_support_eq {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (A : Set (EuclideanSpace ℝ (Fin d))) :
    ν (A ∩ ν.support) = ν A := by
  refine le_antisymm (measure_mono Set.inter_subset_left) ?_
  have hsub : A ⊆ A ∩ ν.support ∪ ν.supportᶜ := fun x hx ↦ by
    by_cases h : x ∈ ν.support
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by simp))

private lemma measureReal_inter_support_eq {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (A : Set (EuclideanSpace ℝ (Fin d))) :
    ν.real (A ∩ ν.support) = ν.real A := by
  rw [measureReal_def, measureReal_def, measure_inter_support_eq]

private lemma bddBelow_ballRatio_image {d : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin d))) (ν : Measure (EuclideanSpace ℝ (Fin d))) {r : ℝ}
    (hr : 0 ≤ r) :
    BddBelow ((fun x ↦ ν.real (Metric.closedBall x r) / (r ^ d * unitBallVol d)) '' S) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  exact div_nonneg measureReal_nonneg (mul_nonneg (pow_nonneg hr d) (unitBallVol_pos d).le)

private lemma ballRatioInf_le_of_mem {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) {r : ℝ} (hr : 0 ≤ r) :
    ballRatioInf S ν r ≤ ν.real (Metric.closedBall x r) / (r ^ d * unitBallVol d) := by
  rw [ballRatioInf_def]
  exact csInf_le (bddBelow_ballRatio_image S ν hr) ⟨x, hx, rfl⟩

private lemma le_ballRatioInf_of_forall {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S.Nonempty)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {r c : ℝ}
    (hc : ∀ x ∈ S, c ≤ ν.real (Metric.closedBall x r) / (r ^ d * unitBallVol d)) :
    c ≤ ballRatioInf S ν r := by
  rw [ballRatioInf_def]
  refine le_csInf (hS.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hc x hx

private lemma discrepancyOmega_eq_abs_ballRatioInf_sub {d : ℕ} [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hS : S = ν.support) {r : ℝ} (hr : 0 < r) :
    discrepancyOmega S ν r = |ballRatioInf S ν r - standardnessConstant S ν| := by
  have himg : ((fun x ↦ ν.real (Metric.closedBall x r ∩ S) /
      volume.real (Metric.closedBall x r)) '' S) =
      ((fun x ↦ ν.real (Metric.closedBall x r) / (r ^ d * unitBallVol d)) '' S) := by
    ext y
    simp only [Set.mem_image]
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    rw [hS, measureReal_inter_support_eq, volume_real_closedBall_euclidean x hr.le]
  rw [discrepancyOmega_def, ballRatioInf_def, himg]

private lemma isStandardWith_and_standardnessConstant_of_satisfiesH1 {d : ℕ} [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (hS : S = ν.support) (hH1 : SatisfiesH1 ν) :
    IsStandardWith S ν ∧ 0 < standardnessConstant S ν ∧
      Tendsto (ballRatioInf S ν) (𝓝[>] 0) (𝓝 (standardnessConstant S ν)) ∧
      Tendsto (discrepancyOmega S ν) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hδ_lim⟩ := satisfiesH1_iff.mp hH1
  rw [← hS] at hδ_lim
  have hS_ne : S.Nonempty := hS ▸ support_nonempty_of_isProbabilityMeasure ν
  have hS_meas : MeasurableSet S := hS ▸ ν.isClosed_support.measurableSet
  let P : Set ℝ := {δ' : ℝ | 0 < δ' ∧ ∃ lam > 0, ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ε ≤ lam →
    ENNReal.ofReal δ' * volume (Metric.closedBall x ε) ≤ ν (Metric.closedBall x ε ∩ S)}
  have hmem_of_lt : ∀ {δ' : ℝ}, 0 < δ' → δ' < δ → δ' ∈ P := by
    intro δ' hδ'0 hδ'lt
    have hev : ∀ᶠ ε in 𝓝[>] 0, δ' < ballRatioInf S ν ε :=
      hδ_lim.eventually (Ioi_mem_nhds hδ'lt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨lam, hlam_pos, hlam⟩ := hev
    refine ⟨hδ'0, lam / 2, half_pos hlam_pos, fun x hx ε hε0 hε_le ↦ ?_⟩
    have hε_lt : dist ε 0 < lam := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
      linarith
    have hlt := (hlam hε_lt hε0).le.trans (ballRatioInf_le_of_mem hx hε0.le)
    have hvol_pos : 0 < ε ^ d * unitBallVol d := mul_pos (pow_pos hε0 d) (unitBallVol_pos d)
    have hreal : δ' * (ε ^ d * unitBallVol d) ≤ ν.real (Metric.closedBall x ε ∩ S) := by
      rw [hS, measureReal_inter_support_eq]
      exact (le_div_iff₀ hvol_pos).mp hlt
    rw [volume_closedBall_euclidean x hε0.le, ← ENNReal.ofReal_mul hδ'0.le,
      ← ofReal_measureReal (measure_ne_top ν _)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hle_of_mem : ∀ {δ' : ℝ}, δ' ∈ P → δ' ≤ δ := by
    rintro δ' ⟨hδ'0, lam, hlam_pos, h⟩
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), δ' ≤ ballRatioInf S ν ε := by
      filter_upwards [Ioc_mem_nhdsGT hlam_pos] with ε ⟨hε0, hε_le⟩
      refine le_ballRatioInf_of_forall hS_ne fun x hx ↦ ?_
      have h1 := h x hx ε hε0 hε_le
      rw [volume_closedBall_euclidean x hε0.le, ← ENNReal.ofReal_mul hδ'0.le] at h1
      have hvol_pos : 0 < ε ^ d * unitBallVol d := mul_pos (pow_pos hε0 d) (unitBallVol_pos d)
      have h2 := ENNReal.toReal_mono (measure_ne_top ν _) h1
      rw [ENNReal.toReal_ofReal (mul_nonneg hδ'0.le hvol_pos.le), ← measureReal_def, hS,
        measureReal_inter_support_eq] at h2
      exact (le_div_iff₀ hvol_pos).mpr h2
    exact ge_of_tendsto hδ_lim hev
  have hStd : IsStandardWith S ν := by
    obtain ⟨_, lam, hlam, h⟩ := hmem_of_lt (half_pos hδ_pos) (half_lt_self hδ_pos)
    exact isStandardWith_iff.mpr ⟨hS_meas, lam, hlam, δ / 2, half_pos hδ_pos, h⟩
  have hP_bdd : BddAbove P := ⟨δ, fun _ h ↦ hle_of_mem h⟩
  have hP_ne : P.Nonempty := ⟨δ / 2, hmem_of_lt (half_pos hδ_pos) (half_lt_self hδ_pos)⟩
  have hconst_eq : standardnessConstant S ν = δ := by
    rw [standardnessConstant_def]
    change sSup P = δ
    refine le_antisymm (csSup_le hP_ne fun _ h ↦ hle_of_mem h) ?_
    by_contra! hlt
    have hsSup_nonneg : 0 ≤ sSup P := Real.sSup_nonneg fun _ h ↦ h.1.le
    have hm_pos : 0 < (sSup P + δ) / 2 := by positivity
    have hm_lt : (sSup P + δ) / 2 < δ := by linarith
    have hm_le : (sSup P + δ) / 2 ≤ sSup P := le_csSup hP_bdd (hmem_of_lt hm_pos hm_lt)
    linarith
  rw [hconst_eq]
  refine ⟨hStd, hδ_pos, hδ_lim, ?_⟩
  have hcongr : discrepancyOmega S ν =ᶠ[𝓝[>] 0]
      fun r ↦ |ballRatioInf S ν r - standardnessConstant S ν| := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact discrepancyOmega_eq_abs_ballRatioInf_sub hS hr
  rw [hconst_eq] at hcongr
  simpa only [sub_self, abs_zero] using
    ((hδ_lim.sub tendsto_const_nhds).abs).congr' hcongr.symm

private lemma measurable_measureReal_closedBall {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν] (r : ℝ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ν.real (Metric.closedBall x r)) := by
  let S_pair : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {p | dist p.2 p.1 ≤ r}
  have hS_meas : MeasurableSet S_pair :=
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have hf_meas : Measurable (S_pair.indicator
      (1 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞)) :=
    measurable_const.indicator hS_meas
  have heq : (fun x ↦ ν (Metric.closedBall x r)) =
      fun x ↦ ∫⁻ y, S_pair.indicator
        (1 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x, y) ∂ν := by
    ext x
    rw [← lintegral_indicator_one measurableSet_closedBall]
    refine lintegral_congr fun y ↦ ?_
    by_cases h : dist y x ≤ r <;> simp [S_pair, Metric.mem_closedBall, h]
  exact ENNReal.measurable_toReal.comp (heq ▸ hf_meas.lintegral_prod_right')

private lemma infinitePi_map_prefix {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).map (fun ω (i : Fin n) ↦ ω i.val) =
      Measure.pi fun _ : Fin n ↦ ν := by
  let P : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ ↦ ν
  have hind : iIndepFun (fun (i : Fin n) (ω : ℕ → X) ↦ ω i.val) P :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ a ↦ a)
      fun _ ↦ measurable_id).precomp Fin.val_injective
  rw [hind.map_fun_eq_pi_map fun (i : Fin n) ↦
    ((measurable_pi_apply (i : ℕ)).aemeasurable : AEMeasurable (fun ω : ℕ → X ↦ ω i.val) _)]
  simp [P, Measure.infinitePi_map_eval]

private lemma ae_eventually_notMem_infinitePi_of_measureReal_le_inv_sq {X : Type*}
    [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (B : (n : ℕ) → Set (Fin n → X)) (hBm : ∀ n, MeasurableSet (B n)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ n in atTop, (Measure.pi fun _ : Fin n ↦ ν).real (B n) ≤ C / (n : ℝ) ^ 2) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν),
      ∀ᶠ n in atTop, (fun i : Fin n ↦ ω i.val) ∉ B n := by
  let P : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ ↦ ν
  let E : ℕ → Set (ℕ → X) := fun n ↦ (fun ω (i : Fin n) ↦ ω i.val) ⁻¹' B n
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  have hsum : (∑' n : ℕ, P (if N ≤ n then E n else ∅)) ≠ ∞ := by
    have hle : ∀ n : ℕ, P (if N ≤ n then E n else ∅) ≤ ENNReal.ofReal (C / (n : ℝ) ^ 2) := by
      intro n
      split_ifs with hn
      · have hproj : Measurable (fun ω : ℕ → X ↦ fun i : Fin n ↦ ω i.val) :=
          measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
        have hmap : P (E n) = (Measure.pi fun _ : Fin n ↦ ν) (B n) := by
          rw [← infinitePi_map_prefix ν n, Measure.map_apply hproj (hBm n)]
        rw [hmap, ← ofReal_measureReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal (hN n hn)
      · simp
    have hsumm_real : Summable (fun n : ℕ ↦ C / (n : ℝ) ^ 2) := by
      simpa only [div_eq_mul_inv] using (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left C
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsumm_real]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem (μ := P) hsum] with ω hω
  obtain ⟨M, hM⟩ := eventually_atTop.mp hω
  refine eventually_atTop.mpr ⟨max N M, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left N M).trans hn
  have hnM : M ≤ n := (le_max_right N M).trans hn
  simpa [hnN, E] using hM n hnM

private lemma ae_forall_mem_support_infinitePi {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν), ∀ n : ℕ, ω n ∈ ν.support := by
  rw [ae_all_iff]
  intro n
  have hmp : MeasurePreserving (fun ω : ℕ → EuclideanSpace ℝ (Fin d) ↦ ω n)
      (Measure.infinitePi fun _ : ℕ ↦ ν) ν :=
    ⟨measurable_pi_apply n, Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) n⟩
  exact hmp.quasiMeasurePreserving.ae Measure.support_mem_ae

private lemma tendsto_log_div_self_nat :
    Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) atTop (𝓝 0) := by
  have hreal : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  exact hreal.comp tendsto_natCast_atTop_atTop

private lemma one_le_log_of_four_le {n : ℕ} (hn : 4 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (- (1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (- (1 / 2 : ℝ))]
  have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have hsq := pow_le_pow_left₀ (by norm_num) h1 2
    have hexp_sq : Real.exp (- (1 / 2 : ℝ)) ^ 2 = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]; ring_nf
    linarith
  have hexp_le : Real.exp 1 ≤ 4 := by
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos 1).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (hexp_le.trans h4))

/-! #### Hausdorff Sample-Cover Rate -/

private lemma exists_finset_ball_cover_card_le {d : ℕ} [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {R₁ K : ℝ} (hR₁_pos : 0 < R₁) (hK_pos : 0 < K)
    (hS_sub : S ⊆ Metric.closedBall 0 R₁) {n : ℕ} (hn4 : 4 ≤ n)
    (hρ_pos : 0 < K * (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ)) / 2)
    (hρ_le_one : K * (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ)) / 2 ≤ 1) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin d)), (C : Set _) ⊆ S ∧
      (S ⊆ ⋃ z ∈ C,
        Metric.closedBall z (K * (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ)) / 2)) ∧
      (C.card : ℝ) ≤ (4 * (R₁ + 1) / K) ^ d * (n : ℝ) := by
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hω_pos : 0 < unitBallVol d := unitBallVol_pos d
  let εn : ℝ := K * (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ))
  set ρ : ℝ := εn / 2
  let ρ_nn : ℝ≥0 := ⟨ρ, hρ_pos.le⟩
  set m : ℝ≥0∞ := ENNReal.ofReal ((ρ / 2) ^ d * unitBallVol d)
  have hm_pos : 0 < (ρ / 2) ^ d * unitBallVol d := mul_pos (pow_pos (half_pos hρ_pos) d) hω_pos
  have hm₀ : m ≠ 0 := (ENNReal.ofReal_pos.mpr hm_pos).ne'
  have hcthick_sub : cthickening (ρ_nn / 2 : ℝ) S ⊆ Metric.closedBall 0 (R₁ + 1) := by
    have h1 : cthickening (ρ_nn / 2 : ℝ) S ⊆
        cthickening (ρ_nn / 2 : ℝ) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁) :=
      fun x hx ↦ mem_cthickening_iff.mpr ((infEDist_anti hS_sub).trans (mem_cthickening_iff.mp hx))
    have h2 : cthickening (ρ_nn / 2 : ℝ) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁) =
        Metric.closedBall 0 ((ρ_nn / 2 : ℝ) + R₁) :=
      cthickening_closedBall (by positivity) hR₁_pos.le 0
    refine h1.trans (h2.subset.trans (Metric.closedBall_subset_closedBall ?_))
    change ρ / 2 + R₁ ≤ R₁ + 1
    linarith
  have hvol_cthick : volume (cthickening (ρ_nn / 2 : ℝ) S) ≤
      ENNReal.ofReal ((R₁ + 1) ^ d * unitBallVol d) :=
    (measure_mono hcthick_sub).trans_eq (volume_closedBall_euclidean 0 (by positivity))
  have hm_ball : ∀ x ∈ S, m ≤ volume (Metric.closedBall x (ρ_nn / 2 : ℝ)) := fun x _ ↦ by
    change m ≤ volume (Metric.closedBall x (ρ / 2))
    rw [volume_closedBall_euclidean x (half_pos hρ_pos).le]
  obtain ⟨C, hCS, hC_cov, _, hC_card⟩ :=
    TauCeti.exists_finset_isCover_pairwiseDisjoint_closedBall hm_ball hm₀
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol_cthick)
  refine ⟨C, hCS, hC_cov.subset_iUnion_closedBall, ?_⟩
  have hle_real : (C.card : ℝ) * ((ρ / 2) ^ d * unitBallVol d) ≤ (R₁ + 1) ^ d * unitBallVol d := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hC_card.trans hvol_cthick)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hm_pos.le,
      ENNReal.toReal_ofReal (by positivity)] at htr
  have hcard1 : (C.card : ℝ) ≤ (4 * (R₁ + 1) / εn) ^ d := by
    refine ((le_div_iff₀ hm_pos).mpr hle_real).trans_eq ?_
    have hω_ne : unitBallVol d ≠ 0 := hω_pos.ne'
    have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
    have hε_eq : εn = 2 * ρ := by dsimp [ρ]; ring
    rw [hε_eq, mul_div_mul_right _ _ hω_ne, ← div_pow]
    congr 1; field_simp; ring
  have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_four_le hn4
  have hn_pos : (0 : ℝ) < n := by positivity
  have hε_pow : εn ^ d = K ^ d * (Real.log n / (n : ℝ)) := by
    dsimp [εn]
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hd_real_pos.ne', Real.rpow_one]
  have hcard2 : (4 * (R₁ + 1) / εn) ^ d =
      (4 * (R₁ + 1) / K) ^ d * ((n : ℝ) / Real.log n) := by
    rw [div_pow, hε_pow, div_pow]
    have hK_ne : K ^ d ≠ 0 := pow_ne_zero d hK_pos.ne'
    have hlog_ne : Real.log (n : ℝ) ≠ 0 := (lt_of_lt_of_le zero_lt_one hlog1).ne'
    field_simp
  rw [hcard2] at hcard1
  exact hcard1.trans (mul_le_mul_of_nonneg_left (div_le_self hn_pos.le hlog1) (by positivity))

/-- Almost-sure Hausdorff sample-cover bound $d_H(\aleph_n, S) \le K (\log n / n)^{1/d}$ on a
compact standard support $S = \mathrm{supp}(\nu)$. -/
theorem ae_eventually_hausdorff_sample_cover {d : ℕ} [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (hS_compact : IsCompact S) (hS_supp : S = ν.support)
    (hStd : IsStandardWith S ν) :
    ∃ K > 0, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν), ∀ᶠ n in atTop,
      ∀ y ∈ S, ∃ i : Fin n,
        dist (ω i.val) y ≤ K * (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ)) := by
  have hd_pos : 0 < d := NeZero.pos d
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hω_pos : 0 < unitBallVol d := unitBallVol_pos d
  obtain ⟨_, lam₀, hlam₀, δ₀, hδ₀, hstd_ineq⟩ := isStandardWith_iff_measureReal.mp hStd
  obtain ⟨R₀, hR₀_sub⟩ := hS_compact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  set R₁ : ℝ := max R₀ 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hS_sub : S ⊆ Metric.closedBall 0 R₁ :=
    hR₀_sub.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  set K : ℝ := 2 * ((3 / (δ₀ * unitBallVol d)) ^ (1 / (d : ℝ)) + 1)
  have hK_pos : 0 < K := by positivity
  have hKd : 3 ≤ δ₀ * ((K / 2) ^ d * unitBallVol d) := by
    have hbase_nonneg : 0 ≤ (3 / (δ₀ * unitBallVol d)) ^ (1 / (d : ℝ)) := by positivity
    have hK2 : (3 / (δ₀ * unitBallVol d)) ^ (1 / (d : ℝ)) ≤ K / 2 := by
      have hK_def : K = 2 * ((3 / (δ₀ * unitBallVol d)) ^ (1 / (d : ℝ)) + 1) := rfl
      linarith
    have hpow : 3 / (δ₀ * unitBallVol d) ≤ (K / 2) ^ d := by
      have h1 : ((3 / (δ₀ * unitBallVol d)) ^ (1 / (d : ℝ))) ^ (d : ℝ) =
          3 / (δ₀ * unitBallVol d) := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd_real_pos.ne', Real.rpow_one]
      rw [← h1, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow hbase_nonneg hK2 hd_real_pos.le
    have hmul := (div_le_iff₀ (mul_pos hδ₀ hω_pos)).mp hpow
    linarith
  let ε : ℕ → ℝ := fun n ↦ K * (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ))
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow (one_div_ne_zero hd_real_pos.ne')] using
        (Real.continuousAt_rpow_const 0 (1 / (d : ℝ)) (Or.inr (by positivity))).tendsto.comp
          tendsto_log_div_self_nat
    simpa only [mul_zero] using h0.const_mul K
  have hev_ρ : ∀ᶠ n in atTop, 4 ≤ n ∧ 0 < ε n / 2 ∧ ε n / 2 ≤ min lam₀ 1 := by
    filter_upwards [eventually_ge_atTop 4,
      hε_lim.eventually (Iio_mem_nhds (mul_pos zero_lt_two (lt_min hlam₀ zero_lt_one)))]
      with n hn4 hlt
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_log_of_four_le hn4)
    have hn_pos : (0 : ℝ) < n := by positivity
    have hε_pos : 0 < ε n := mul_pos hK_pos (Real.rpow_pos_of_pos (div_pos hlog_pos hn_pos) _)
    exact ⟨hn4, half_pos hε_pos, by linarith [Set.mem_Iio.mp hlt]⟩
  have hex_cover : ∀ n : ℕ, (4 ≤ n ∧ 0 < ε n / 2 ∧ ε n / 2 ≤ min lam₀ 1) →
      ∃ C : Finset (EuclideanSpace ℝ (Fin d)), (C : Set _) ⊆ S ∧
        (S ⊆ ⋃ z ∈ C, Metric.closedBall z (ε n / 2)) ∧
        (C.card : ℝ) ≤ (4 * (R₁ + 1) / K) ^ d * (n : ℝ) :=
    fun _ ⟨hn4, hρ_pos, hρ_le⟩ ↦ exists_finset_ball_cover_card_le hR₁_pos hK_pos hS_sub hn4 hρ_pos
      (hρ_le.trans (min_le_right _ _))
  classical
  let C_fin : ℕ → Finset (EuclideanSpace ℝ (Fin d)) := fun n ↦
    if h : 4 ≤ n ∧ 0 < ε n / 2 ∧ ε n / 2 ≤ min lam₀ 1 then (hex_cover n h).choose else ∅
  let B_bad : (n : ℕ) → Set (Fin n → EuclideanSpace ℝ (Fin d)) := fun n ↦
    ⋃ z ∈ C_fin n, Set.univ.pi fun _ : Fin n ↦ (Metric.closedBall z (ε n / 2))ᶜ
  have hB_meas : ∀ n, MeasurableSet (B_bad n) := fun n ↦
    Finset.measurableSet_biUnion (C_fin n) fun z _ ↦
      MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall.compl
  have hB_prob : ∀ᶠ n in atTop,
      (Measure.pi fun _ : Fin n ↦ ν).real (B_bad n) ≤
        (4 * (R₁ + 1) / K) ^ d / (n : ℝ) ^ 2 := by
    filter_upwards [hev_ρ] with n hn
    have hchoose := (hex_cover n hn).choose_spec
    have hC_eq : C_fin n = (hex_cover n hn).choose := dite_eq_left_of_eq_true (eq_true hn)
    rw [measureReal_def]
    have h_union : (Measure.pi fun _ : Fin n ↦ ν) (B_bad n) ≤
        ∑ z ∈ C_fin n, (Measure.pi fun _ : Fin n ↦ ν)
          (Set.univ.pi fun _ : Fin n ↦ (Metric.closedBall z (ε n / 2))ᶜ) :=
      measure_biUnion_finset_le (C_fin n) _
    have htr := ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _).ne h_union
    rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _] at htr
    have hterm : ∀ z ∈ C_fin n,
        ((Measure.pi fun _ : Fin n ↦ ν)
          (Set.univ.pi fun _ : Fin n ↦ (Metric.closedBall z (ε n / 2))ᶜ)).toReal ≤
          1 / (n : ℝ) ^ 3 := by
      intro z hz
      have hzS : z ∈ S := hchoose.1 (hC_eq ▸ hz)
      rw [Measure.pi_pi]
      simp only [Finset.prod_const, Finset.card_fin, ENNReal.toReal_pow]
      have hcompl : (ν (Metric.closedBall z (ε n / 2))ᶜ).toReal =
          1 - ν.real (Metric.closedBall z (ε n / 2)) := by
        rw [prob_compl_eq_one_sub measurableSet_closedBall,
          ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
          measureReal_def]
      rw [hcompl]
      have hp_nonneg : 0 ≤ 1 - ν.real (Metric.closedBall z (ε n / 2)) :=
        sub_nonneg.mpr measureReal_le_one
      have hexp1 : (1 - ν.real (Metric.closedBall z (ε n / 2))) ^ n ≤
          Real.exp (- (n : ℝ) * ν.real (Metric.closedBall z (ε n / 2))) := by
        have h1 : 1 - ν.real (Metric.closedBall z (ε n / 2)) ≤
            Real.exp (- ν.real (Metric.closedBall z (ε n / 2))) := by
          linarith [Real.add_one_le_exp (- ν.real (Metric.closedBall z (ε n / 2)))]
        exact (pow_le_pow_left₀ hp_nonneg h1 n).trans_eq (by
          rw [← Real.exp_nat_mul]; ring_nf)
      have hmass : 3 * Real.log (n : ℝ) ≤ (n : ℝ) * ν.real (Metric.closedBall z (ε n / 2)) := by
        have hρ_lam : ε n / 2 ≤ lam₀ := hn.2.2.trans (min_le_left _ _)
        have hstd_z := hstd_ineq z hzS (ε n / 2) hn.2.1 hρ_lam
        rw [hS_supp, measureReal_inter_support_eq] at hstd_z
        have hn_pos : (0 : ℝ) < n := by linarith [show (4 : ℝ) ≤ n by exact_mod_cast hn.1]
        have hε_pow : (ε n / 2) ^ d = (K / 2) ^ d * (Real.log n / (n : ℝ)) := by
          have hdiv : ε n / 2 = (K / 2) * (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ)) := by
            dsimp [ε]; ring
          rw [hdiv, mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity),
            one_div_mul_cancel hd_real_pos.ne', Real.rpow_one]
        calc
          3 * Real.log (n : ℝ)
            ≤ δ₀ * ((K / 2) ^ d * unitBallVol d) * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_right hKd (zero_le_one.trans (one_le_log_of_four_le hn.1))
          _ = (n : ℝ) * (δ₀ * ((ε n / 2) ^ d * unitBallVol d)) := by
              rw [hε_pow]; field_simp [hn_pos.ne']
          _ ≤ (n : ℝ) * ν.real (Metric.closedBall z (ε n / 2)) :=
              mul_le_mul_of_nonneg_left hstd_z hn_pos.le
      have hexp2 : Real.exp (- (n : ℝ) * ν.real (Metric.closedBall z (ε n / 2))) ≤
          1 / (n : ℝ) ^ 3 := by
        have hn_pos : (0 : ℝ) < n := by linarith [show (4 : ℝ) ≤ n by exact_mod_cast hn.1]
        have hle_exp : Real.exp (- (n : ℝ) * ν.real (Metric.closedBall z (ε n / 2))) ≤
            Real.exp (- (3 * Real.log (n : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
        refine hle_exp.trans_eq ?_
        rw [show -(3 * Real.log (n : ℝ)) = (- (3 : ℝ)) * Real.log (n : ℝ) by ring,
          mul_comm, ← Real.rpow_def_of_pos hn_pos, Real.rpow_neg hn_pos.le]
        norm_num
      exact hexp1.trans hexp2
    have hsum_le : ∑ z ∈ C_fin n,
        ((Measure.pi fun _ : Fin n ↦ ν)
          (Set.univ.pi fun _ : Fin n ↦ (Metric.closedBall z (ε n / 2))ᶜ)).toReal ≤
        ((C_fin n).card : ℝ) * (1 / (n : ℝ) ^ 3) := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
    have hn_pos : (0 : ℝ) < n := by linarith [show (4 : ℝ) ≤ n by exact_mod_cast hn.1]
    have hcard_le : ((C_fin n).card : ℝ) ≤ (4 * (R₁ + 1) / K) ^ d * (n : ℝ) :=
      hC_eq ▸ hchoose.2.2
    calc
      ((Measure.pi fun _ : Fin n ↦ ν) (B_bad n)).toReal
        ≤ ((C_fin n).card : ℝ) * (1 / (n : ℝ) ^ 3) := htr.trans hsum_le
      _ ≤ ((4 * (R₁ + 1) / K) ^ d * (n : ℝ)) * (1 / (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (4 * (R₁ + 1) / K) ^ d / (n : ℝ) ^ 2 := by
          field_simp [hn_pos.ne']
  refine ⟨K, hK_pos, ?_⟩
  filter_upwards [ae_eventually_notMem_infinitePi_of_measureReal_le_inv_sq ν B_bad hB_meas
    (by positivity) hB_prob] with ω hω
  filter_upwards [hω, hev_ρ] with n hn_good hn_ρ y hyS
  have hchoose := (hex_cover n hn_ρ).choose_spec
  have hC_eq : C_fin n = (hex_cover n hn_ρ).choose := dite_eq_left_of_eq_true (eq_true hn_ρ)
  obtain ⟨z, hzC, hyz⟩ := Set.mem_iUnion₂.mp (hchoose.2.1 hyS)
  have hzC' : z ∈ C_fin n := hC_eq.symm ▸ hzC
  have hnot_all : ¬ ∀ i : Fin n, ω i.val ∉ Metric.closedBall z (ε n / 2) := fun hall ↦
    hn_good (Set.mem_iUnion₂.mpr ⟨z, hzC', fun i _ ↦ hall i⟩)
  push Not at hnot_all
  obtain ⟨i, hi⟩ := hnot_all
  refine ⟨i, ?_⟩
  calc
    dist (ω i.val) y ≤ dist (ω i.val) z + dist z y := dist_triangle _ _ _
    _ = dist (ω i.val) z + dist y z := by rw [dist_comm z y]
    _ ≤ ε n / 2 + ε n / 2 := add_le_add (Metric.mem_closedBall.mp hi) (Metric.mem_closedBall.mp hyz)
    _ = ε n := add_halves _

/-! #### Conditional Bernstein Concentration at Sample Centers -/

private lemma bernstein_centered_ball_sum {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi fun _ : Fin m ↦ ν).real
      {z : Fin m → EuclideanSpace ℝ (Fin d) |
        u ≤ |∑ k : Fin m,
          ((Metric.closedBall x r).indicator
            (1 : EuclideanSpace ℝ (Fin d) → ℝ) (z k) -
            ν.real (Metric.closedBall x r))|} ≤
      2 * Real.exp (- u ^ 2 / (2 * ((m : ℝ) * ν.real (Metric.closedBall x r) + u / 3))) := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall x r
  set p : ℝ := ν.real B
  let μ_m : Measure (Fin m → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin m ↦ ν
  let oneB : EuclideanSpace ℝ (Fin d) → ℝ := B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)
  have honeB_meas : Measurable oneB := measurable_const.indicator measurableSet_closedBall
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ oneB y - p
  have hg_meas : Measurable g := honeB_meas.sub measurable_const
  let Y : Fin m → (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ := fun k z ↦ g (z k)
  have h_indep : iIndepFun Y μ_m :=
    iIndepFun_pi (μ := fun _ : Fin m ↦ ν) (X := fun _ ↦ g) (fun _ ↦ hg_meas.aemeasurable)
  have hY_meas : ∀ k ∈ (Finset.univ : Finset (Fin m)), AEMeasurable (Y k) μ_m := fun k _ ↦
    (hg_meas.comp (measurable_pi_apply k)).aemeasurable
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  have hY_mean : ∀ k ∈ (Finset.univ : Finset (Fin m)), μ_m[Y k] = 0 := by
    intro k _
    have hmap := (measurePreserving_eval (fun _ : Fin m ↦ ν) k).map_eq
    have hproj : Measurable (fun z : Fin m → EuclideanSpace ℝ (Fin d) ↦ z k) :=
      measurable_pi_apply k
    have heq_int : μ_m[Y k] = ∫ y, g y ∂(μ_m.map (fun z ↦ z k)) :=
      (integral_map (μ := μ_m) (f := g) hproj.aemeasurable hg_meas.aestronglyMeasurable).symm
    rw [heq_int, hmap]
    have hintB : Integrable oneB ν :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (measure_ne_top ν B))
    rw [integral_sub hintB (integrable_const p), integral_indicator_one measurableSet_closedBall,
      integral_const, smul_eq_mul, measureReal_def ν Set.univ, measure_univ, ENNReal.toReal_one,
      one_mul, sub_self]
  have hY_abs : ∀ k ∈ (Finset.univ : Finset (Fin m)), ∀ᵐ z ∂μ_m, |Y k z| ≤ 1 := by
    intro k _
    refine ae_of_all _ fun z ↦ ?_
    by_cases hz : z k ∈ B <;> simp only [Y, g, oneB, Set.indicator_of_mem, Set.indicator_of_notMem,
      hz, not_false_eq_true, Pi.one_apply, zero_sub, abs_neg, abs_le] <;> constructor <;> linarith
  have hv_le : ∑ k : Fin m, ∫ z, (Y k z) ^ 2 ∂μ_m ≤ (m : ℝ) * p := by
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin m)), ∫ z, (Y k z) ^ 2 ∂μ_m ≤ p := by
      intro k _
      have hmap := (measurePreserving_eval (fun _ : Fin m ↦ ν) k).map_eq
      have hproj : Measurable (fun z : Fin m → EuclideanSpace ℝ (Fin d) ↦ z k) :=
        measurable_pi_apply k
      have hsq_meas : Measurable (fun y ↦ (g y) ^ 2) := hg_meas.pow_const 2
      have heq_int : (∫ z, (Y k z) ^ 2 ∂μ_m) = ∫ y, (g y) ^ 2 ∂(μ_m.map (fun z ↦ z k)) :=
        (integral_map (μ := μ_m) (f := fun y ↦ (g y) ^ 2) hproj.aemeasurable
          hsq_meas.aestronglyMeasurable).symm
      rw [heq_int, hmap]
      have hpt : (fun y ↦ (g y) ^ 2) = fun y ↦ (1 - 2 * p) * oneB y + p ^ 2 := by
        ext y
        by_cases hy : y ∈ B
        · simp only [g, oneB, Set.indicator_of_mem hy, Pi.one_apply]; ring
        · simp only [g, oneB, Set.indicator_of_notMem hy]; ring
      have hintB : Integrable oneB ν :=
        (integrable_indicator_iff measurableSet_closedBall).mpr
          (integrableOn_const (measure_ne_top ν B))
      rw [hpt, integral_add (hintB.const_mul (1 - 2 * p)) (integrable_const (p ^ 2)),
        integral_const_mul, integral_indicator_one measurableSet_closedBall, integral_const,
        smul_eq_mul, measureReal_def ν Set.univ, measure_univ, ENNReal.toReal_one, one_mul]
      have hp_def : p = ν.real B := rfl
      nlinarith
    simpa only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using Finset.sum_le_sum hterm
  rcases hu.eq_or_lt with rfl | hu_pos
  · calc
      μ_m.real _ ≤ 1 := measureReal_le_one
      _ ≤ 2 * Real.exp (- 0 ^ 2 / (2 * ((m : ℝ) * p + 0 / 3))) := by norm_num
  · have hbern := h_indep.measureReal_abs_sum_ge_le_of_abs_le (s := Finset.univ) (b := 1)
      hY_meas hY_mean hY_abs hu
    refine hbern.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have hv_nonneg : 0 ≤ ∑ k : Fin m, ∫ z, (Y k z) ^ 2 ∂μ_m :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hD1 : 0 < 2 * ((∑ k : Fin m, ∫ z, (Y k z) ^ 2 ∂μ_m) + 1 * u / 3) := by positivity
    have hD2 : 2 * ((∑ k : Fin m, ∫ z, (Y k z) ^ 2 ∂μ_m) + 1 * u / 3) ≤
        2 * ((m : ℝ) * p + u / 3) := by linarith
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg u) hD1 hD2

/-- Center-conditioned decomposition of `plugInBallDensity` at $X_j = x$ into $(1 - \nu_p)$ plus
the centered sum over the remaining $m$ sample coordinates. -/
theorem plugInBallDensity_piFinSuccAbove_symm_sub {d : ℕ} {m : ℕ}
    (j : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin d)) (z : Fin m → EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) (ν_p : ℝ) :
    ((m + 1 : ℕ) : ℝ) * (r ^ d * unitBallVol d) *
      (plugInBallDensity
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin d)) j).symm
          (x, z)) r x -
        ν_p / (r ^ d * unitBallVol d)) =
      (1 - ν_p) + ∑ k : Fin m,
        ((Metric.closedBall x r).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) (z k) - ν_p) := by
  classical
  let X := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin d)) j).symm
    (x, z)
  have hXj : X j = x := by simp [X, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hXsucc : ∀ k : Fin m, X (j.succAbove k) = z k := fun k ↦ by
    simp [X, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hV_pos : 0 < r ^ d * unitBallVol d := mul_pos (pow_pos hr d) (unitBallVol_pos d)
  have hn_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hcard : ((Finset.univ.filter fun i : Fin (m + 1) ↦ X i ∈ Metric.closedBall x r).card : ℝ) =
      1 + ∑ k : Fin m,
        (Metric.closedBall x r).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) (z k) := by
    rw [Finset.card_filter, Nat.cast_sum, Fin.sum_univ_succAbove _ j]
    have hj_mem : X j ∈ Metric.closedBall x r := by
      rw [hXj]; exact Metric.mem_closedBall_self hr.le
    simp only [hj_mem, ↓reduceIte, Nat.cast_one]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hXsucc k]
    by_cases hk : z k ∈ Metric.closedBall x r <;> simp [hk]
  rw [plugInBallDensity_eq_card_div]
  dsimp only
  rw [hcard]
  have hV_ne : r ^ d * unitBallVol d ≠ 0 := hV_pos.ne'
  have hn_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := hn_pos.ne'
  rw [mul_sub, mul_div_cancel₀ _ (mul_ne_zero hn_ne hV_ne), mul_assoc,
    div_eq_inv_mul, mul_inv_cancel_left₀ hV_ne]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  ring

private lemma measureReal_pi_exists_plugInBallDensity_sub_ge_le {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 0 < n) {r t : ℝ} (hr : 0 < r)
    (hw_ge : 2 ≤ (n : ℝ) * (r ^ d * unitBallVol d) * t)
    (hw_le : (n : ℝ) * (r ^ d * unitBallVol d) * t ≤ n) :
    (Measure.pi fun _ : Fin n ↦ ν).real
      {X : Fin n → EuclideanSpace ℝ (Fin d) | ∃ j : Fin n,
        t ≤ |plugInBallDensity X r (X j) -
          ν.real (Metric.closedBall (X j) r) / (r ^ d * unitBallVol d)|} ≤
      2 * (n : ℝ) * Real.exp (- ((n : ℝ) * (r ^ d * unitBallVol d) ^ 2 * t ^ 2) / 12) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let V : ℝ := r ^ d * unitBallVol d
  have hV_pos : 0 < V := mul_pos (pow_pos hr d) (unitBallVol_pos d)
  let w : ℝ := ((m + 1 : ℕ) : ℝ) * V * t
  have hw_ge' : 2 ≤ w := hw_ge
  have hw_le' : w ≤ ((m + 1 : ℕ) : ℝ) := hw_le
  have hj_bound : ∀ j : Fin (m + 1),
      (Measure.pi fun _ : Fin (m + 1) ↦ ν).real
        {X : Fin (m + 1) → EuclideanSpace ℝ (Fin d) |
          t ≤ |plugInBallDensity X r (X j) -
            ν.real (Metric.closedBall (X j) r) / V|} ≤
        2 * Real.exp (- (((m + 1 : ℕ) : ℝ) * V ^ 2 * t ^ 2) / 12) := by
    intro j
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin d)) j
    let μ_m := Measure.pi fun _ : Fin m ↦ ν
    let A : Set (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :=
      {X | t ≤ |plugInBallDensity X r (X j) - ν.real (closedBall (X j) r) / V|}
    have hA_meas : MeasurableSet A :=
      measurableSet_le measurable_const <| continuous_abs.measurable.comp <|
        (measurable_plugInBallDensity r j).sub <|
          ((measurable_measureReal_closedBall ν r).comp (measurable_pi_apply j)).div_const V
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) j
    have heq_meas : (Measure.pi fun _ : Fin (m + 1) ↦ ν) A = (ν.prod μ_m) (e.symm ⁻¹' A) := by
      rw [← hmp.symm.measure_preimage hA_meas.nullMeasurableSet]
    rw [measureReal_def, heq_meas, Measure.prod_apply (e.symm.measurable hA_meas)]
    set B_exp : ℝ := 2 * Real.exp (- (((m + 1 : ℕ) : ℝ) * V ^ 2 * t ^ 2) / 12)
    have hB_nonneg : 0 ≤ B_exp := by positivity
    have hslice : ∀ x : EuclideanSpace ℝ (Fin d),
        μ_m (Prod.mk x ⁻¹' (e.symm ⁻¹' A)) ≤ ENNReal.ofReal B_exp := by
      intro x
      let p := ν.real (Metric.closedBall x r)
      have hp1 : p ≤ 1 := measureReal_le_one
      have hp0 : 0 ≤ p := measureReal_nonneg
      have hsub : Prod.mk x ⁻¹' (e.symm ⁻¹' A) ⊆
          {z : Fin m → EuclideanSpace ℝ (Fin d) |
            w / 2 ≤ |∑ k : Fin m,
              ((Metric.closedBall x r).indicator
                (1 : EuclideanSpace ℝ (Fin d) → ℝ) (z k) - p)|} := by
        intro z hz
        simp only [Set.mem_preimage, A, Set.mem_ofPred_eq] at hz ⊢
        have hejx : e.symm (x, z) j = x := by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [hejx] at hz
        have hnV_pos : 0 < ((m + 1 : ℕ) : ℝ) * V := by positivity
        have hmul : w ≤ |(1 - p) + ∑ k : Fin m,
            ((Metric.closedBall x r).indicator
              (1 : EuclideanSpace ℝ (Fin d) → ℝ) (z k) - p)| := by
          have h1 : w ≤ ((m + 1 : ℕ) : ℝ) * V *
              |plugInBallDensity (e.symm (x, z)) r x - p / V| :=
            mul_le_mul_of_nonneg_left hz hnV_pos.le
          rwa [← abs_of_pos hnV_pos, ← abs_mul,
            plugInBallDensity_piFinSuccAbove_symm_sub j x z hr p] at h1
        have htri := hmul.trans (abs_add_le (1 - p) _)
        have h1p : |1 - p| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      refine (measure_mono hsub).trans ?_
      rw [← ofReal_measureReal (measure_ne_top μ_m _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hbern := bernstein_centered_ball_sum ν m x r (u := w / 2) (by linarith)
      refine hbern.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
      have hm_le_n : (m : ℝ) * p ≤ ((m + 1 : ℕ) : ℝ) := by
        calc
          (m : ℝ) * p ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg m)
          _ ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hm_p_nn : 0 ≤ (m : ℝ) * p := mul_nonneg (Nat.cast_nonneg m) hp0
      have hdenom : 2 * ((m : ℝ) * p + w / 2 / 3) ≤ 3 * ((m + 1 : ℕ) : ℝ) := by linarith
      have hD_pos : 0 < 2 * ((m : ℝ) * p + w / 2 / 3) := by linarith
      rw [neg_div, neg_div, neg_le_neg_iff]
      calc
        ((m + 1 : ℕ) : ℝ) * V ^ 2 * t ^ 2 / 12
          = (w / 2) ^ 2 / (3 * ((m + 1 : ℕ) : ℝ)) := by
              dsimp [w]; field_simp; ring
        _ ≤ (w / 2) ^ 2 / (2 * ((m : ℝ) * p + w / 2 / 3)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hD_pos hdenom
    have hlint : ∫⁻ x, μ_m (Prod.mk x ⁻¹' (e.symm ⁻¹' A)) ∂ν ≤ ENNReal.ofReal B_exp := by
      calc
        ∫⁻ x, μ_m (Prod.mk x ⁻¹' (e.symm ⁻¹' A)) ∂ν
          ≤ ∫⁻ _, ENNReal.ofReal B_exp ∂ν := lintegral_mono hslice
        _ = ENNReal.ofReal B_exp := by simp
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
      (ENNReal.toReal_ofReal hB_nonneg)
  have hunion : {X : Fin (m + 1) → EuclideanSpace ℝ (Fin d) | ∃ j : Fin (m + 1),
      t ≤ |plugInBallDensity X r (X j) - ν.real (Metric.closedBall (X j) r) / V|} =
      ⋃ j ∈ (Finset.univ : Finset (Fin (m + 1))),
        {X | t ≤ |plugInBallDensity X r (X j) - ν.real (Metric.closedBall (X j) r) / V|} := by
    ext X; simp
  rw [hunion, measureReal_def]
  have hle_sum := measure_biUnion_finset_le (μ := Measure.pi fun _ : Fin (m + 1) ↦ ν)
    (Finset.univ : Finset (Fin (m + 1)))
    (fun j ↦ {X : Fin (m + 1) → _ | t ≤ |plugInBallDensity X r (X j) -
      ν.real (Metric.closedBall (X j) r) / V|})
  have htr := ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _).ne hle_sum
  rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _] at htr
  have hsum_real : ∑ j : Fin (m + 1),
      ((Measure.pi fun _ : Fin (m + 1) ↦ ν)
        {X | t ≤ |plugInBallDensity X r (X j) -
          ν.real (Metric.closedBall (X j) r) / V|}).toReal ≤
      ((m + 1 : ℕ) : ℝ) * (2 * Real.exp (- (((m + 1 : ℕ) : ℝ) * V ^ 2 * t ^ 2) / 12)) := by
    exact (Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin (m + 1))) _ _ fun j _ ↦ by
      have hj := hj_bound j
      rwa [measureReal_def] at hj).trans_eq (by simp [nsmul_eq_mul])
  exact (htr.trans hsum_real).trans_eq (by dsimp [V]; push_cast; ring)

private lemma ae_eventually_forall_plugInBallDensity_sub_le_of_rate {d : ℕ} [NeZero d]
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {r β : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hβ_pos : ∀ᶠ n in atTop, 1 ≤ β n)
    (hrate : Tendsto (fun n : ℕ ↦ (n : ℝ) * (r n) ^ (2 * d) / (β n ^ 2 * Real.log n)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν), ∀ᶠ n in atTop, ∀ j : Fin n,
      β n * |plugInBallDensity (fun i : Fin n ↦ ω i.val) (r n) (ω j.val) -
        ν.real (Metric.closedBall (ω j.val) (r n)) / ((r n) ^ d * unitBallVol d)| < ε := by
  have hd_pos : 0 < d := NeZero.pos d
  have hω_pos : 0 < unitBallVol d := unitBallVol_pos d
  let V : ℕ → ℝ := fun n ↦ (r n) ^ d * unitBallVol d
  let B_bad : (n : ℕ) → Set (Fin n → EuclideanSpace ℝ (Fin d)) := fun n ↦
    ⋃ j ∈ (Finset.univ : Finset (Fin n)),
      {X | ε / max (β n) 1 ≤
        |plugInBallDensity X (r n) (X j) - ν.real (Metric.closedBall (X j) (r n)) / V n|}
  have hB_meas : ∀ n, MeasurableSet (B_bad n) := fun n ↦
    Finset.measurableSet_biUnion Finset.univ fun j _ ↦
      measurableSet_le measurable_const <| continuous_abs.measurable.comp <|
        (measurable_plugInBallDensity (r n) j).sub <|
          ((measurable_measureReal_closedBall ν (r n)).comp (measurable_pi_apply j)).div_const _
  have hV_lim : Tendsto V atTop (𝓝 0) := by
    have hr_pow : Tendsto (fun n ↦ (r n) ^ d) atTop (𝓝 0) := by
      simpa only [zero_pow hd_pos.ne'] using hr_lim.pow d
    simpa only [zero_mul] using hr_pow.mul_const (unitBallVol d)
  have hB_prob : ∀ᶠ n in atTop,
      (Measure.pi fun _ : Fin n ↦ ν).real (B_bad n) ≤ 2 / (n : ℝ) ^ 2 := by
    have hc_pos : 0 < (unitBallVol d) ^ 2 * ε ^ 2 / 12 := by positivity
    filter_upwards [eventually_ge_atTop 4, hβ_pos,
      hV_lim.eventually (Iio_mem_nhds (div_pos one_pos hε)),
      hrate.eventually (eventually_ge_atTop (36 / ((unitBallVol d) ^ 2 * ε ^ 2) + 4))]
      with n hn4 hβ1 hV_small hrate_large
    have hn_pos : 0 < n := by omega
    have hn_real_pos : (0 : ℝ) < n := by positivity
    have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_four_le hn4
    have hmax_eq : max (β n) 1 = β n := max_eq_left hβ1
    let t := ε / max (β n) 1
    have ht_eq : t = ε / β n := by dsimp [t]; rw [hmax_eq]
    have hβ_pos_n : 0 < β n := lt_of_lt_of_le zero_lt_one hβ1
    have hexp_large : 3 * Real.log (n : ℝ) ≤ (n : ℝ) * (V n) ^ 2 * t ^ 2 / 12 := by
      have h1 : 36 / ((unitBallVol d) ^ 2 * ε ^ 2) * Real.log (n : ℝ) ≤
          (n : ℝ) * (r n) ^ (2 * d) / (β n ^ 2) := by
        have hdiv := (le_div_iff₀ (mul_pos (sq_pos_of_pos hβ_pos_n)
          (lt_of_lt_of_le zero_lt_one hlog1))).mp hrate_large
        refine (le_div_iff₀ (sq_pos_of_pos hβ_pos_n)).mpr ?_
        nlinarith [mul_nonneg (sq_nonneg (β n)) (zero_le_one.trans hlog1)]
      have hrew : (n : ℝ) * (V n) ^ 2 * t ^ 2 / 12 =
          ((unitBallVol d) ^ 2 * ε ^ 2 / 12) * ((n : ℝ) * (r n) ^ (2 * d) / (β n ^ 2)) := by
        rw [ht_eq]
        dsimp [V]
        rw [mul_pow, ← pow_mul, mul_comm d 2]
        field_simp [hβ_pos_n.ne']
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_left h1 hc_pos.le
      have hω_ne : unitBallVol d ≠ 0 := hω_pos.ne'
      have hε_ne : ε ≠ 0 := hε.ne'
      have hcancel : ((unitBallVol d) ^ 2 * ε ^ 2 / 12) *
          (36 / ((unitBallVol d) ^ 2 * ε ^ 2) * Real.log (n : ℝ)) = 3 * Real.log (n : ℝ) := by
        field_simp; ring
      linarith
    have hw_ge : 2 ≤ (n : ℝ) * V n * t := by
      have hsq : 36 ≤ ((n : ℝ) * V n * t) ^ 2 := by
        have h12 : 36 * Real.log (n : ℝ) ≤ (n : ℝ) * ((n : ℝ) * (V n) ^ 2 * t ^ 2) := by
          have : 36 * Real.log (n : ℝ) ≤ 12 * ((n : ℝ) * (V n) ^ 2 * t ^ 2 / 12) := by linarith
          nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn_pos]
        have : 36 ≤ (n : ℝ) * ((n : ℝ) * (V n) ^ 2 * t ^ 2) := by linarith
        calc
          (36 : ℝ) ≤ (n : ℝ) * ((n : ℝ) * (V n) ^ 2 * t ^ 2) := this
          _ = ((n : ℝ) * V n * t) ^ 2 := by ring
      have hw_nonneg : 0 ≤ (n : ℝ) * V n * t := by
        have : 0 < t := by rw [ht_eq]; positivity
        have : 0 < V n := mul_pos (pow_pos (hr_pos n) d) hω_pos
        positivity
      nlinarith
    have hw_le : (n : ℝ) * V n * t ≤ n := by
      have hVt : V n * t ≤ 1 := by
        rw [ht_eq]
        have hVt1 : V n * ε < 1 := (lt_div_iff₀ hε).mp (Set.mem_Iio.mp hV_small)
        calc
          V n * (ε / β n) = (V n * ε) / β n := by ring
          _ ≤ 1 / 1 := div_le_div₀ zero_le_one hVt1.le zero_lt_one hβ1
          _ = 1 := div_one 1
      calc
        (n : ℝ) * V n * t = (n : ℝ) * (V n * t) := by ring
        _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hVt hn_real_pos.le
        _ = n := mul_one _
    have htail := measureReal_pi_exists_plugInBallDensity_sub_ge_le ν hn_pos (hr_pos n) hw_ge hw_le
    have hset_eq : B_bad n = {X : Fin n → EuclideanSpace ℝ (Fin d) | ∃ j : Fin n,
        t ≤ |plugInBallDensity X (r n) (X j) -
          ν.real (Metric.closedBall (X j) (r n)) / V n|} := by
      ext X; simp [B_bad, t]
    rw [hset_eq]
    refine htail.trans ?_
    have hexp_le : Real.exp (- ((n : ℝ) * (V n) ^ 2 * t ^ 2) / 12) ≤ 1 / (n : ℝ) ^ 3 := by
      have hle1 : Real.exp (- ((n : ℝ) * (V n) ^ 2 * t ^ 2) / 12) ≤
          Real.exp (- (3 * Real.log (n : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
      refine hle1.trans_eq ?_
      rw [show -(3 * Real.log (n : ℝ)) = (- (3 : ℝ)) * Real.log (n : ℝ) by ring,
        mul_comm, ← Real.rpow_def_of_pos hn_real_pos, Real.rpow_neg hn_real_pos.le]
      norm_num
    calc
      2 * (n : ℝ) * Real.exp (- ((n : ℝ) * (V n) ^ 2 * t ^ 2) / 12)
        ≤ 2 * (n : ℝ) * (1 / (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 2 / (n : ℝ) ^ 2 := by field_simp [hn_real_pos.ne']
  filter_upwards [ae_eventually_notMem_infinitePi_of_measureReal_le_inv_sq ν B_bad hB_meas
    zero_le_two hB_prob] with ω hω
  filter_upwards [hω, hβ_pos] with n hn_good hβ1 j
  have hβ_pos_n : 0 < β n := lt_of_lt_of_le zero_lt_one hβ1
  have hnot_mem : (fun i : Fin n ↦ ω i.val) ∉ B_bad n := hn_good
  simp only [B_bad, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_ofPred_eq,
    not_exists, not_le, max_eq_left hβ1] at hnot_mem
  exact (lt_div_iff₀' hβ_pos_n).mp (hnot_mem j)

/-! #### Continuity and Minimum Attainment under Sphere-Null Hypothesis -/

private lemma exists_ballRatioInf_eq_of_sphere_null {d : ℕ} [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (hS_compact : IsCompact S) (hS_ne : S.Nonempty)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hsphere_ρ : ∀ x ∈ S, ν (frontier (Metric.closedBall x ρ)) = 0) :
    ∃ y ∈ S, ν.real (Metric.closedBall y ρ) / (ρ ^ d * unitBallVol d) = ballRatioInf S ν ρ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have hd : 0 < d := NeZero.pos d
    refine ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ ?_⟩
    have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
    simp at this
  have hcont_mass : ContinuousOn (fun x ↦ ν.real (Metric.closedBall x ρ)) S := by
    intro x hxS
    refine ContinuousAt.continuousWithinAt ?_
    change Tendsto (fun x' ↦ ν.real (Metric.closedBall x' ρ)) (𝓝 x)
      (𝓝 (ν.real (Metric.closedBall x ρ)))
    have h_eq : ∀ x', ν.real (Metric.closedBall x' ρ) =
        ∫ z, (Metric.closedBall x' ρ).indicator
          (1 : EuclideanSpace ℝ (Fin d) → ℝ) z ∂ν := fun x' ↦
      (integral_indicator_one measurableSet_closedBall).symm
    simp_rw [h_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun x' ↦
        (measurable_const.indicator measurableSet_closedBall).aestronglyMeasurable)
      (Eventually.of_forall fun x' ↦ ae_of_all _ fun z ↦
        (norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) z).trans_eq norm_one)
      (integrable_const 1) ?_
    filter_upwards [compl_mem_ae_iff.mpr (hsphere_ρ x hxS)] with z hz
    by_cases hz_mem : z ∈ Metric.closedBall x ρ
    · have hz_int : z ∈ interior (Metric.closedBall x ρ) := by
        by_contra hnot
        exact hz ⟨subset_closure hz_mem, hnot⟩
      rw [interior_closedBall x hρ_pos.ne', Metric.mem_ball] at hz_int
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hz_int)] with x' hx'
      have hz_mem' : z ∈ Metric.closedBall x' ρ := by
        rw [Metric.mem_closedBall]
        calc
          dist z x' ≤ dist z x + dist x x' := dist_triangle z x x'
          _ = dist z x + dist x' x := by rw [dist_comm x x']
          _ ≤ ρ := by linarith [Metric.mem_ball.mp hx']
      simp [hz_mem, hz_mem']
    · have hz_gt : ρ < dist z x := not_le.mp (Metric.mem_closedBall.not.mp hz_mem)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hz_gt)] with x' hx'
      have hz_not' : z ∉ Metric.closedBall x' ρ := by
        rw [Metric.mem_closedBall, not_le]
        have htri : dist z x ≤ dist z x' + dist x' x := dist_triangle z x' x
        linarith [Metric.mem_ball.mp hx']
      simp [hz_mem, hz_not']
  have hcont : ContinuousOn (fun x ↦ ν.real (Metric.closedBall x ρ) / (ρ ^ d * unitBallVol d)) S :=
    hcont_mass.div_const _
  obtain ⟨y, hyS, hy_min⟩ := hS_compact.exists_isMinOn hS_ne hcont
  refine ⟨y, hyS, le_antisymm ?_ (ballRatioInf_le_of_mem hyS hρ_pos.le)⟩
  exact le_ballRatioInf_of_forall hS_ne fun x hx ↦ hy_min hx

private lemma one_add_pow_sub_one_le {d : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 + u) ^ d - 1 ≤ (3 ^ d : ℝ) * u := by
  induction d with
  | zero => simpa using hu0
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
    calc
      (1 + u) ^ (k + 1) - 1 = (1 + u) * ((1 + u) ^ k - 1) + u := by rw [pow_succ']; ring
      _ ≤ 2 * ((3 ^ k : ℝ) * u) + u := by
          have hsub_nn : 0 ≤ (1 + u) ^ k - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
          nlinarith [ih]
      _ ≤ (3 ^ (k + 1) : ℝ) * u := by
          rw [pow_succ']
          nlinarith

private lemma rate_implies_linear_log_and_shift_ratio {d : ℕ} [NeZero d]
    {r β : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hβ_pos : ∀ᶠ n in atTop, 1 ≤ β n)
    (hrate : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (d : ℝ)) * (r n) ^ (2 * d) /
      (β n ^ 2 * (Real.log n) ^ (1 / (d : ℝ)))) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (r n) ^ (2 * d) / (β n ^ 2 * Real.log n)) atTop atTop ∧
      ∀ K > 0, Tendsto (fun n : ℕ ↦ β n * (K * (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ))) / r n)
        atTop (𝓝 0) := by
  have hd_pos : 0 < d := NeZero.pos d
  have hd_ge_one : 1 ≤ d := hd_pos
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have h1d_le : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd_ge_one) hd_real_pos.le
  constructor
  · refine tendsto_atTop_mono' atTop ?_ hrate
    filter_upwards [eventually_ge_atTop 4, hβ_pos] with n hn4 hβ1
    have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_four_le hn4
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn_ge_log : Real.log (n : ℝ) ≤ n := by
      linarith [Real.add_one_le_exp (Real.log (n : ℝ)), Real.exp_log hn_pos]
    have hu1 : 1 ≤ (n : ℝ) / Real.log n := (one_le_div (by positivity)).mpr hn_ge_log
    have hrpow_le : ((n : ℝ) / Real.log n) ^ (1 / (d : ℝ)) ≤ (n : ℝ) / Real.log n := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu1 h1d_le
    have hβ_sq_pos : 0 < β n ^ 2 := by linarith [sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hβ1)]
    rw [Real.div_rpow (by positivity) (by positivity)] at hrpow_le
    calc
      (n : ℝ) ^ (1 / (d : ℝ)) * (r n) ^ (2 * d) / (β n ^ 2 * (Real.log n) ^ (1 / (d : ℝ)))
        = ((n : ℝ) ^ (1 / (d : ℝ)) / (Real.log n) ^ (1 / (d : ℝ))) *
            ((r n) ^ (2 * d) / β n ^ 2) := by ring
      _ ≤ ((n : ℝ) / Real.log n) * ((r n) ^ (2 * d) / β n ^ 2) :=
          mul_le_mul_of_nonneg_right hrpow_le (div_nonneg (pow_nonneg (hr_pos n).le _) hβ_sq_pos.le)
      _ = (n : ℝ) * (r n) ^ (2 * d) / (β n ^ 2 * Real.log n) := by ring
  · intro K hK
    let A : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / (d : ℝ)) * (r n) ^ (2 * d) /
      (β n ^ 2 * (Real.log n) ^ (1 / (d : ℝ)))
    let q : ℕ → ℝ := fun n ↦ β n * (K * (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ))) / r n
    have hq_sq : Tendsto (fun n ↦ (q n) ^ 2) atTop (𝓝 0) := by
      have hbound : ∀ᶠ n in atTop, (q n) ^ 2 ≤ K ^ 2 / A n := by
        filter_upwards [eventually_ge_atTop 4, hβ_pos,
          hr_lim.eventually (Iio_mem_nhds zero_lt_one),
          hrate.eventually (eventually_gt_atTop 0)] with n hn4 hβ1 hr1 hA_pos
        have hlog_pos : 0 < Real.log (n : ℝ) :=
          lt_of_lt_of_le zero_lt_one (one_le_log_of_four_le hn4)
        have hn_pos : (0 : ℝ) < n := by positivity
        have hβn_pos : 0 < β n := lt_of_lt_of_le zero_lt_one hβ1
        have hrn_pos : 0 < r n := hr_pos n
        have hrn_le1 : r n ≤ 1 := (Set.mem_Iio.mp hr1).le
        have hlog_le_n : Real.log (n : ℝ) / (n : ℝ) ≤ 1 :=
          (div_le_one hn_pos).mpr (by
            linarith [Real.add_one_le_exp (Real.log (n : ℝ)), Real.exp_log hn_pos])
        have hlhs_prod : (q n) ^ 2 * A n =
            K ^ 2 * (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ)) * (r n) ^ (2 * (d - 1)) := by
          dsimp [q, A]
          have hpow_split : (r n) ^ (2 * d) = (r n) ^ 2 * (r n) ^ (2 * (d - 1)) := by
            rw [← pow_add]; congr 1; omega
          have h_rpow_sq : ((Real.log n / (n : ℝ)) ^ (1 / (d : ℝ))) ^ 2 =
              ((Real.log n / (n : ℝ)) ^ (1 / (d : ℝ))) *
                ((Real.log n) ^ (1 / (d : ℝ)) / (n : ℝ) ^ (1 / (d : ℝ))) := by
            rw [sq, Real.div_rpow hlog_pos.le hn_pos.le]
          rw [hpow_split, div_pow, mul_pow, mul_pow, h_rpow_sq]
          field_simp [hrn_pos.ne', hβn_pos.ne',
            (Real.rpow_pos_of_pos hlog_pos (1 / (d : ℝ))).ne',
            (Real.rpow_pos_of_pos hn_pos (1 / (d : ℝ))).ne']
        have hterm1 : (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ)) ≤ 1 :=
          Real.rpow_le_one (by positivity) hlog_le_n (by positivity)
        have hterm2 : (r n) ^ (2 * (d - 1)) ≤ 1 := pow_le_one₀ hrn_pos.le hrn_le1
        have hprod_le : (q n) ^ 2 * A n ≤ K ^ 2 := by
          rw [hlhs_prod]
          calc
            K ^ 2 * (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ)) * (r n) ^ (2 * (d - 1))
              ≤ K ^ 2 * 1 * 1 := by gcongr
            _ = K ^ 2 := by ring
        exact (le_div_iff₀ hA_pos).mpr hprod_le
      have hK_div : Tendsto (fun n ↦ K ^ 2 / A n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hrate
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) hbound hK_div
    have hq_nonneg : ∀ᶠ n in atTop, 0 ≤ q n := by
      filter_upwards [eventually_ge_atTop 4, hβ_pos] with n hn4 hβ1
      have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_log_of_four_le hn4)
      have hrn_pos : 0 < r n := hr_pos n
      have hβ_nn : 0 ≤ β n := zero_le_one.trans hβ1
      dsimp [q]; positivity
    have hsqrt : Tendsto (fun n ↦ Real.sqrt ((q n) ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hq_sq
    refine hsqrt.congr' ?_
    filter_upwards [hq_nonneg] with n hn
    exact Real.sqrt_sq hn

private lemma tendsto_eps_div_r_of_shift {d : ℕ}
    {r β : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hβ_one : ∀ᶠ n in atTop, 1 ≤ β n)
    {K : ℝ} (hK : 0 < K)
    (hshift : Tendsto (fun n : ℕ ↦ β n * (K * (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ))) / r n)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ K * (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ)) / r n) atTop (𝓝 0) := by
  let ε_K : ℕ → ℝ := fun n ↦ K * (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ))
  have habs : Tendsto (fun n ↦ |β n * ε_K n / r n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hshift.abs
  refine squeeze_zero' ?_ ?_ habs
  · filter_upwards [eventually_ge_atTop 4] with n hn4
    have hlog : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_log_of_four_le hn4)
    have hrn : 0 < r n := hr_pos n
    positivity
  · filter_upwards [eventually_ge_atTop 4, hβ_one] with n hn4 hβ1
    have hlog : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_log_of_four_le hn4)
    have hrn : 0 < r n := hr_pos n
    have hε_nn : 0 ≤ ε_K n := by positivity
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (zero_le_one.trans hβ1) hε_nn) hrn.le)]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hε_nn hβ1) hrn.le

/-- Two-sided deterministic sandwich on `plugInStandardness X r` from a sample $\varepsilon$-cover
of $S$ and empirical ball-density bounds at sample centers. -/
theorem plugInStandardness_bounds_of_cover {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure ν]
    {n : ℕ} (hn_pos : 0 < n) {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hX_mem : ∀ j : Fin n, X j ∈ S) {r ε η tol : ℝ} (hr_pos : 0 < r) (hε_pos : 0 < ε)
    (hcov : ∀ y ∈ S, ∃ i : Fin n, dist (X i) y ≤ ε)
    (hconc : ∀ j : Fin n,
      |plugInBallDensity X r (X j) - ν.real (Metric.closedBall (X j) r) /
        (r ^ d * unitBallVol d)| < η)
    {y : EuclideanSpace ℝ (Fin d)} (hyS : y ∈ S)
    (hy_le : ν.real (Metric.closedBall y (r + ε)) / ((r + ε) ^ d * unitBallVol d) ≤
      ballRatioInf S ν (r + ε) + tol) :
    ballRatioInf S ν r - η < plugInStandardness X r ∧
      plugInStandardness X r < (1 + ε / r) ^ d * (ballRatioInf S ν (r + ε) + tol) + η := by
  constructor
  · rw [plugInStandardness_of_pos hn_pos]
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf'
      (⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n)).Nonempty)
      (fun j : Fin n ↦ plugInBallDensity X r (X j))
    rw [hj₀]
    have htrue_ge := ballRatioInf_le_of_mem (ν := ν) (hX_mem j₀) hr_pos.le
    have hconc_j₀ := (abs_lt.mp (hconc j₀)).1
    linarith
  · let ρ := r + ε
    have hρ_pos : 0 < ρ := add_pos hr_pos hε_pos
    have hω_pos : 0 < unitBallVol d := unitBallVol_pos d
    obtain ⟨i₀, hi₀_dist⟩ := hcov y hyS
    have hball_sub : Metric.closedBall (X i₀) r ⊆ Metric.closedBall y ρ := fun z hz ↦ by
      rw [Metric.mem_closedBall] at hz ⊢
      exact (dist_triangle z (X i₀) y).trans (add_le_add hz hi₀_dist)
    have hratio_eq : ρ / r = 1 + ε / r := by dsimp [ρ]; field_simp [hr_pos.ne']
    have htrue_i₀ : ν.real (Metric.closedBall (X i₀) r) / (r ^ d * unitBallVol d) ≤
        (1 + ε / r) ^ d * (ballRatioInf S ν ρ + tol) := by
      calc
        ν.real (Metric.closedBall (X i₀) r) / (r ^ d * unitBallVol d)
          ≤ ν.real (Metric.closedBall y ρ) / (r ^ d * unitBallVol d) :=
              div_le_div_of_nonneg_right (measureReal_mono hball_sub) (by positivity)
        _ = (ρ / r) ^ d * (ν.real (Metric.closedBall y ρ) / (ρ ^ d * unitBallVol d)) := by
            rw [div_pow]; field_simp [hr_pos.ne', hρ_pos.ne', hω_pos.ne']
        _ = (1 + ε / r) ^ d * (ν.real (Metric.closedBall y ρ) / (ρ ^ d * unitBallVol d)) := by
            rw [hratio_eq]
        _ ≤ (1 + ε / r) ^ d * (ballRatioInf S ν ρ + tol) :=
            mul_le_mul_of_nonneg_left hy_le (by positivity)
    have hplug_le := plugInStandardness_le X r i₀
    have hconc_i₀ := (abs_lt.mp (hconc i₀)).2
    linarith

private lemma tendsto_log_div_self_rpow_const_mul {d : ℕ} [NeZero d] (K : ℝ) :
    Tendsto (fun n : ℕ ↦ K * (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ))) atTop (𝓝 0) := by
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have h0 : Tendsto (fun n : ℕ ↦ (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (one_div_ne_zero hd_real_pos.ne')] using
      (Real.continuousAt_rpow_const 0 (1 / (d : ℝ)) (Or.inr (by positivity))).tendsto.comp
        tendsto_log_div_self_nat
  simpa only [mul_zero] using h0.const_mul K

private lemma tendsto_plugInStandardness_rate_ae_of_eventually_one_le {d : ℕ} [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (hS_compact : IsCompact S) (hS_supp : S = ν.support)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsphere : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r < r₀ → ν (frontier (Metric.closedBall x r)) = 0)
    (hH1 : SatisfiesH1 ν)
    {r β : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hβ_one : ∀ᶠ n in atTop, 1 ≤ β n)
    (hrate : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (d : ℝ)) * (r n) ^ (2 * d) /
      (β n ^ 2 * (Real.log n) ^ (1 / (d : ℝ)))) atTop atTop)
    (hbias₀ : Tendsto (fun n : ℕ ↦ β n * discrepancyOmega S ν (r n)) atTop (𝓝 0))
    (hbias₁ : ∀ K > 0, Tendsto (fun n : ℕ ↦
      β n * discrepancyOmega S ν (r n + K * (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ))))
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν),
      Tendsto (fun n ↦
        β n * |plugInStandardness (fun i : Fin n ↦ ω i.val) (r n) - standardnessConstant S ν|)
        atTop (𝓝 0) := by
  have hd_pos : 0 < d := NeZero.pos d
  have hS_ne : S.Nonempty := hS_supp ▸ support_nonempty_of_isProbabilityMeasure ν
  obtain ⟨hStd, _, _, hΩ_lim⟩ :=
    isStandardWith_and_standardnessConstant_of_satisfiesH1 hS_supp hH1
  obtain ⟨K, hK_pos, hcov_ae⟩ :=
    ae_eventually_hausdorff_sample_cover hS_compact hS_supp hStd
  obtain ⟨hrate_lin, hshift_all⟩ :=
    rate_implies_linear_log_and_shift_ratio hr_pos hr_lim hβ_one hrate
  have hshift := hshift_all K hK_pos
  have heps_div_r := tendsto_eps_div_r_of_shift hr_pos hβ_one hK_pos hshift
  let εn : ℕ → ℝ := fun n ↦ K * (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ))
  have heps_lim : Tendsto εn atTop (𝓝 0) := tendsto_log_div_self_rpow_const_mul K
  have hrad_lim : Tendsto (fun n ↦ r n + εn n) atTop (𝓝 0) := by
    simpa only [add_zero] using hr_lim.add heps_lim
  have hrad_nhdsGT : Tendsto (fun n ↦ r n + εn n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hrad_lim, ?_⟩
    filter_upwards [eventually_ge_atTop 4] with n hn4
    have hlog : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_log_of_four_le hn4)
    have heps_nn : 0 ≤ εn n := by dsimp [εn]; positivity
    exact Set.mem_Ioi.mpr (by linarith [hr_pos n])
  have hΩ_rad : Tendsto (fun n ↦ discrepancyOmega S ν (r n + εn n)) atTop (𝓝 0) :=
    hΩ_lim.comp hrad_nhdsGT
  let Υ := standardnessConstant S ν
  have hΥ_nn : 0 ≤ Υ := standardnessConstant_nonneg S ν
  have h_inv_nat : ∀ k : ℕ,
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν), ∀ᶠ n in atTop,
        β n * |plugInStandardness (fun i : Fin n ↦ ω i.val) (r n) - Υ| <
          1 / ((k : ℝ) + 1) := by
    intro k
    set δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    set η : ℝ := δ / 2
    have hη_pos : 0 < η := half_pos hδ_pos
    have hconc_ae := ae_eventually_forall_plugInBallDensity_sub_le_of_rate
      ν hr_pos hr_lim hβ_one hrate_lin (half_pos hη_pos)
    have hC_pos : 0 < (3 : ℝ) ^ d * (Υ + 1) := by positivity
    have h3d_pos : (0 : ℝ) < (3 : ℝ) ^ d := by positivity
    have hshift_scaled : Tendsto (fun n ↦ ((3 : ℝ) ^ d * (Υ + 1)) * (β n * εn n / r n))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hshift.const_mul ((3 : ℝ) ^ d * (Υ + 1))
    filter_upwards [hcov_ae, hconc_ae, ae_forall_mem_support_infinitePi ν] with ω hcov hconc hsupp
    filter_upwards [hcov, hconc, eventually_ge_atTop 4, hβ_one,
      hrad_lim.eventually (Iio_mem_nhds hr₀),
      heps_div_r.eventually (Iio_mem_nhds zero_lt_one),
      hbias₀.eventually (Iio_mem_nhds (half_pos hη_pos)),
      (hbias₁ K hK_pos).eventually (Iio_mem_nhds (div_pos hη_pos (by norm_num : (0 : ℝ) < 4))),
      hΩ_rad.eventually (Iio_mem_nhds zero_lt_one),
      hshift_scaled.eventually
        (Iio_mem_nhds (div_pos hη_pos (by norm_num : (0 : ℝ) < 4)))]
      with n hcov_n hconc_n hn4 hβ1 hrad_r₀ heps_r1 hb0 hb1 hΩ1 hsh_term
    have hn_pos : 0 < n := by omega
    have hβn_pos : 0 < β n := lt_of_lt_of_le zero_lt_one hβ1
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_log_of_four_le hn4)
    have heps_pos : 0 < εn n := by dsimp [εn]; positivity
    have hrad_pos : 0 < r n + εn n := add_pos (hr_pos n) heps_pos
    obtain ⟨y, hyS, hy_eq⟩ := exists_ballRatioInf_eq_of_sphere_null hS_compact hS_ne hrad_pos
      fun x hx ↦ hsphere x hx (r n + εn n) hrad_pos (Set.mem_Iio.mp hrad_r₀)
    have hconc_scaled : ∀ j : Fin n,
        |plugInBallDensity (fun i : Fin n ↦ ω i.val) (r n) (ω j.val) -
          ν.real (Metric.closedBall (ω j.val) (r n)) / ((r n) ^ d * unitBallVol d)| <
          (η / 2) / β n := fun j ↦
      (lt_div_iff₀' hβn_pos).mpr (hconc_n j)
    obtain ⟨hlow, hupp⟩ := plugInStandardness_bounds_of_cover (ν := ν) hn_pos
      (fun j ↦ hS_supp ▸ hsupp j.val) (hr_pos n) heps_pos hcov_n hconc_scaled hyS
      (hy_eq.trans_le (le_add_of_nonneg_right le_rfl))
    rw [add_zero] at hupp
    have hΩ0_eq := discrepancyOmega_eq_abs_ballRatioInf_sub hS_supp (hr_pos n)
    have hΩ1_eq := discrepancyOmega_eq_abs_ballRatioInf_sub hS_supp hrad_pos
    have hlow_bias : Υ - discrepancyOmega S ν (r n) ≤ ballRatioInf S ν (r n) := by
      have h1 : |ballRatioInf S ν (r n) - Υ| ≤ discrepancyOmega S ν (r n) := hΩ0_eq.ge
      linarith [(abs_sub_le_iff.mp h1).2]
    have hupp_bias : ballRatioInf S ν (r n + εn n) ≤ Υ + discrepancyOmega S ν (r n + εn n) := by
      have h1 : |ballRatioInf S ν (r n + εn n) - Υ| ≤ discrepancyOmega S ν (r n + εn n) := hΩ1_eq.ge
      linarith [(abs_sub_le_iff.mp h1).1]
    have hu_nn : 0 ≤ εn n / r n := div_nonneg heps_pos.le (hr_pos n).le
    have hu_le1 : εn n / r n ≤ 1 := (Set.mem_Iio.mp heps_r1).le
    have hpow_le : (1 + εn n / r n) ^ d ≤ 1 + (3 : ℝ) ^ d * (εn n / r n) := by
      linarith [one_add_pow_sub_one_le (d := d) hu_nn hu_le1]
    have hball_nn : 0 ≤ ballRatioInf S ν (r n + εn n) :=
      hy_eq ▸ div_nonneg measureReal_nonneg (mul_pos (pow_pos hrad_pos d) (unitBallVol_pos d)).le
    have hprod_le : (1 + εn n / r n) ^ d * ballRatioInf S ν (r n + εn n) ≤
        Υ + discrepancyOmega S ν (r n + εn n) +
          (3 : ℝ) ^ d * (Υ + 1) * (εn n / r n) := by
      calc
        (1 + εn n / r n) ^ d * ballRatioInf S ν (r n + εn n)
          ≤ (1 + (3 : ℝ) ^ d * (εn n / r n)) * ballRatioInf S ν (r n + εn n) :=
              mul_le_mul_of_nonneg_right hpow_le hball_nn
        _ = ballRatioInf S ν (r n + εn n) +
              (3 : ℝ) ^ d * ballRatioInf S ν (r n + εn n) * (εn n / r n) := by ring
        _ ≤ (Υ + discrepancyOmega S ν (r n + εn n)) +
              (3 : ℝ) ^ d * (Υ + 1) * (εn n / r n) := by
            have hb_le : ballRatioInf S ν (r n + εn n) ≤ Υ + 1 := by
              linarith [Set.mem_Iio.mp hΩ1]
            have h2 : (3 : ℝ) ^ d * ballRatioInf S ν (r n + εn n) * (εn n / r n) ≤
                (3 : ℝ) ^ d * (Υ + 1) * (εn n / r n) := by
              gcongr
            linarith
    have hdiff_lo : -(discrepancyOmega S ν (r n) + (η / 2) / β n) <
        plugInStandardness (fun i : Fin n ↦ ω i.val) (r n) - Υ := by linarith
    have hdiff_hi : plugInStandardness (fun i : Fin n ↦ ω i.val) (r n) - Υ <
        discrepancyOmega S ν (r n + εn n) + (3 : ℝ) ^ d * (Υ + 1) * (εn n / r n) +
          (η / 2) / β n := by linarith
    have habs_lt : |plugInStandardness (fun i : Fin n ↦ ω i.val) (r n) - Υ| <
        max (discrepancyOmega S ν (r n) + (η / 2) / β n)
          (discrepancyOmega S ν (r n + εn n) + (3 : ℝ) ^ d * (Υ + 1) * (εn n / r n) +
            (η / 2) / β n) := by
      refine abs_lt.mpr ⟨?_, ?_⟩
      · linarith [le_max_left (discrepancyOmega S ν (r n) + (η / 2) / β n)
          (discrepancyOmega S ν (r n + εn n) + (3 : ℝ) ^ d * (Υ + 1) * (εn n / r n) +
            (η / 2) / β n)]
      · exact lt_of_lt_of_le hdiff_hi (le_max_right _ _)
    have hmul_lt := mul_lt_mul_of_pos_left habs_lt hβn_pos
    have hbranch1 : β n * (discrepancyOmega S ν (r n) + (η / 2) / β n) < δ := by
      have heq1 : β n * (discrepancyOmega S ν (r n) + (η / 2) / β n) =
          β n * discrepancyOmega S ν (r n) + η / 2 := by
        rw [mul_add, mul_div_cancel₀ _ hβn_pos.ne']
      rw [heq1]
      have hb0' : β n * discrepancyOmega S ν (r n) < η / 2 := Set.mem_Iio.mp hb0
      dsimp [η, δ] at *; linarith
    have hbranch2 : β n * (discrepancyOmega S ν (r n + εn n) +
        (3 : ℝ) ^ d * (Υ + 1) * (εn n / r n) + (η / 2) / β n) < δ := by
      have heq2 : β n * (discrepancyOmega S ν (r n + εn n) +
          (3 : ℝ) ^ d * (Υ + 1) * (εn n / r n) + (η / 2) / β n) =
          β n * discrepancyOmega S ν (r n + εn n) +
            (3 : ℝ) ^ d * (Υ + 1) * (β n * εn n / r n) + η / 2 := by
        rw [mul_add, mul_add, mul_div_cancel₀ _ hβn_pos.ne']
        congr 1; ring
      rw [heq2]
      have hb1' : β n * discrepancyOmega S ν (r n + εn n) < η / 4 := Set.mem_Iio.mp hb1
      have hsh' : (3 : ℝ) ^ d * (Υ + 1) * (β n * εn n / r n) < η / 4 := Set.mem_Iio.mp hsh_term
      dsimp [η, δ] at *; linarith
    have hmax_lt : β n * max (discrepancyOmega S ν (r n) + (η / 2) / β n)
        (discrepancyOmega S ν (r n + εn n) + (3 : ℝ) ^ d * (Υ + 1) * (εn n / r n) +
          (η / 2) / β n) < δ := by
      rcases le_total (discrepancyOmega S ν (r n) + (η / 2) / β n)
        (discrepancyOmega S ν (r n + εn n) + (3 : ℝ) ^ d * (Υ + 1) * (εn n / r n) +
          (η / 2) / β n) with hle | hle
      · rwa [max_eq_right hle]
      · rwa [max_eq_left hle]
    exact hmul_lt.trans hmax_lt
  filter_upwards [ae_all_iff.mpr h_inv_nat] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hω k).and hβ_one)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hNk, hβ1⟩ := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (zero_le_one.trans hβ1) (abs_nonneg _))]
  exact hNk.trans hk

end PrivateHelpers

/-! ### 2. Main Estimation Theorems (`th:esti`) -/

section MainTheorems

/-- Uniform almost-sure empirical ball-density concentration at sample centers $X_j$ under the
rate condition $n r_n^{2d} / (\beta_n^2 \log n) \to \infty$. -/
theorem ae_eventually_forall_plugInBallDensity_sub_lt {d : ℕ} [NeZero d]
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {r β : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hβ_pos : ∀ᶠ n in atTop, 1 ≤ β n)
    (hrate : Tendsto (fun n : ℕ ↦ (n : ℝ) * (r n) ^ (2 * d) / (β n ^ 2 * Real.log n)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν), ∀ᶠ n in atTop, ∀ j : Fin n,
      β n * |plugInBallDensity (fun i : Fin n ↦ ω i.val) (r n) (ω j.val) -
        ν.real (Metric.closedBall (ω j.val) (r n)) / ((r n) ^ d * unitBallVol d)| < ε :=
  ae_eventually_forall_plugInBallDensity_sub_le_of_rate ν hr_pos hr_lim hβ_pos hrate hε

/-- Repaired Theorem `th:esti`: for an i.i.d. sample $X_1, \dots, X_n$ from a Borel probability
measure $\nu$ supported on a compact set $S \subseteq \mathbb{R}^d$ ($d \ge 1$) satisfying
condition `(H1)` and vanishing sphere boundary mass at small radii, if $r_n \to 0^+$,
$\beta_n \to \infty$, $n^{1/d} r_n^{2d} / (\beta_n^2 (\log n)^{1/d}) \to \infty$, and the boundary
discrepancy satisfies $\beta_n \Omega(r_n) \to 0$ together with
$\beta_n \Omega(r_n + K (\log n / n)^{1/d}) \to 0$ for every $K > 0$, then
$\beta_n |\hat{\Upsilon}_n - \Upsilon(S, \nu)| \to 0$ almost surely. -/
theorem tendsto_plugInStandardness_rate_ae {d : ℕ} [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (hS_compact : IsCompact S) (hS_supp : S = ν.support)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsphere : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r < r₀ → ν (frontier (Metric.closedBall x r)) = 0)
    (hH1 : SatisfiesH1 ν)
    {r β : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hβ_lim : Tendsto β atTop atTop)
    (hrate : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (d : ℝ)) * (r n) ^ (2 * d) /
      (β n ^ 2 * (Real.log n) ^ (1 / (d : ℝ)))) atTop atTop)
    (hbias₀ : Tendsto (fun n : ℕ ↦ β n * discrepancyOmega S ν (r n)) atTop (𝓝 0))
    (hbias₁ : ∀ K > 0, Tendsto (fun n : ℕ ↦
      β n * discrepancyOmega S ν (r n + K * (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ))))
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν),
      Tendsto (fun n ↦
        β n * |plugInStandardness (fun i : Fin n ↦ ω i.val) (r n) - standardnessConstant S ν|)
        atTop (𝓝 0) :=
  tendsto_plugInStandardness_rate_ae_of_eventually_one_le hS_compact hS_supp hr₀ hsphere hH1
    hr_pos hr_lim (hβ_lim.eventually (eventually_ge_atTop 1)) hrate hbias₀ hbias₁

/-- Polynomial / Hölder bias-rate corollary to `tendsto_plugInStandardness_rate_ae`: when
$\Omega(r) = O(r^\alpha)$ as $r \to 0^+$ for some $\alpha > 0$ and $\beta_n r_n^\alpha \to 0$,
both shifted bias conditions hold automatically and
$\beta_n |\hat{\Upsilon}_n - \Upsilon(S, \nu)| \to 0$ almost surely. -/
theorem tendsto_plugInStandardness_rate_ae_of_isBigO {d : ℕ} [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (hS_compact : IsCompact S) (hS_supp : S = ν.support)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsphere : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r < r₀ → ν (frontier (Metric.closedBall x r)) = 0)
    (hH1 : SatisfiesH1 ν)
    {r β : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hβ_lim : Tendsto β atTop atTop)
    (hrate : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (d : ℝ)) * (r n) ^ (2 * d) /
      (β n ^ 2 * (Real.log n) ^ (1 / (d : ℝ)))) atTop atTop)
    {α : ℝ} (hα_pos : 0 < α)
    (hΩ_bigO : discrepancyOmega S ν =O[𝓝[>] 0] fun t : ℝ ↦ t ^ α)
    (hβ_rα : Tendsto (fun n : ℕ ↦ β n * (r n) ^ α) atTop (𝓝 0)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν),
      Tendsto (fun n ↦
        β n * |plugInStandardness (fun i : Fin n ↦ ω i.val) (r n) - standardnessConstant S ν|)
        atTop (𝓝 0) := by
  have hβ_one : ∀ᶠ n in atTop, 1 ≤ β n := hβ_lim.eventually (eventually_ge_atTop 1)
  obtain ⟨_, hshift_all⟩ := rate_implies_linear_log_and_shift_ratio hr_pos hr_lim hβ_one hrate
  obtain ⟨C, hC_ev⟩ := hΩ_bigO.bound
  let C' : ℝ := max C 0
  have hC'_pos : 0 < C' + 1 := by positivity
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC_ev
  obtain ⟨δ_C, hδ_C, hC_ball⟩ := hC_ev
  have hbias₀ : Tendsto (fun n : ℕ ↦ β n * discrepancyOmega S ν (r n)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using hβ_rα.const_mul (C' + 1))
    · filter_upwards [hβ_one] with n hβ1
      exact mul_nonneg (zero_le_one.trans hβ1) (abs_nonneg _)
    · filter_upwards [hβ_one, hr_lim.eventually (Metric.ball_mem_nhds 0 hδ_C)] with n hβ1 hr_b
      have hΩ_le : discrepancyOmega S ν (r n) ≤ (C' + 1) * (r n) ^ α := by
        have hb := (Real.le_norm_self _).trans (hC_ball hr_b (Set.mem_Ioi.mpr (hr_pos n)))
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hr_pos n).le α)] at hb
        exact hb.trans (mul_le_mul_of_nonneg_right
          ((le_max_left C 0).trans (le_add_of_nonneg_right zero_le_one))
          (Real.rpow_nonneg (hr_pos n).le α))
      calc
        β n * discrepancyOmega S ν (r n) ≤ β n * ((C' + 1) * (r n) ^ α) :=
          mul_le_mul_of_nonneg_left hΩ_le (zero_le_one.trans hβ1)
        _ = (C' + 1) * (β n * (r n) ^ α) := by ring
  have hbias₁ : ∀ K > 0, Tendsto (fun n : ℕ ↦
      β n * discrepancyOmega S ν (r n + K * (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ))))
      atTop (𝓝 0) := by
    intro K hK_pos
    have heps_div_r := tendsto_eps_div_r_of_shift hr_pos hβ_one hK_pos (hshift_all K hK_pos)
    let εn : ℕ → ℝ := fun n ↦ K * (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ))
    have heps_lim : Tendsto εn atTop (𝓝 0) := tendsto_log_div_self_rpow_const_mul K
    have hrad_lim : Tendsto (fun n ↦ r n + εn n) atTop (𝓝 0) := by
      simpa only [add_zero] using hr_lim.add heps_lim
    refine squeeze_zero' ?_ ?_
      (by simpa only [mul_zero] using hβ_rα.const_mul ((C' + 1) * (2 : ℝ) ^ α))
    · filter_upwards [hβ_one] with n hβ1
      exact mul_nonneg (zero_le_one.trans hβ1) (abs_nonneg _)
    · filter_upwards [eventually_ge_atTop 4, hβ_one,
        hrad_lim.eventually (Metric.ball_mem_nhds 0 hδ_C),
        heps_div_r.eventually (Iio_mem_nhds zero_lt_one)] with n hn4 hβ1 hrad_b heps_r1
      have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_log_of_four_le hn4)
      have heps_pos : 0 < εn n := by dsimp [εn]; positivity
      have hrad_pos : 0 < r n + εn n := add_pos (hr_pos n) heps_pos
      have hrad_le_2r : r n + εn n ≤ 2 * r n := by
        have hle : εn n ≤ r n := (div_le_one (hr_pos n)).mp (Set.mem_Iio.mp heps_r1).le
        linarith
      have hΩ_le : discrepancyOmega S ν (r n + εn n) ≤ (C' + 1) * (2 * r n) ^ α := by
        have hb := (Real.le_norm_self _).trans (hC_ball hrad_b (Set.mem_Ioi.mpr hrad_pos))
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hrad_pos.le α)] at hb
        calc
          discrepancyOmega S ν (r n + εn n) ≤ C * (r n + εn n) ^ α := hb
          _ ≤ (C' + 1) * (r n + εn n) ^ α :=
              mul_le_mul_of_nonneg_right
                ((le_max_left C 0).trans (le_add_of_nonneg_right zero_le_one))
                (Real.rpow_nonneg hrad_pos.le α)
          _ ≤ (C' + 1) * (2 * r n) ^ α :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hrad_pos.le hrad_le_2r hα_pos.le) hC'_pos.le
      calc
        β n * discrepancyOmega S ν (r n + εn n)
          ≤ β n * ((C' + 1) * (2 * r n) ^ α) :=
              mul_le_mul_of_nonneg_left hΩ_le (zero_le_one.trans hβ1)
        _ = (C' + 1) * (2 : ℝ) ^ α * (β n * (r n) ^ α) := by
            rw [Real.mul_rpow zero_le_two (hr_pos n).le]; ring
  exact tendsto_plugInStandardness_rate_ae hS_compact hS_supp hr₀ hsphere hH1
    hr_pos hr_lim hβ_lim hrate hbias₀ hbias₁

/-- Unconditional almost-sure consistency of the plug-in standardness estimator $\hat{\Upsilon}_n$
when $r_n \to 0^+$ and $n^{1/d} r_n^{2d} / (\log n)^{1/d} \to \infty$. -/
theorem tendsto_plugInStandardness_ae {d : ℕ} [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (hS_compact : IsCompact S) (hS_supp : S = ν.support)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsphere : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r < r₀ → ν (frontier (Metric.closedBall x r)) = 0)
    (hH1 : SatisfiesH1 ν)
    {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hrate : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (d : ℝ)) * (r n) ^ (2 * d) /
      (Real.log n) ^ (1 / (d : ℝ))) atTop atTop) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν),
      Tendsto (fun n ↦ plugInStandardness (fun i : Fin n ↦ ω i.val) (r n))
        atTop (𝓝 (standardnessConstant S ν)) := by
  obtain ⟨_, _, _, hΩ_lim⟩ :=
    isStandardWith_and_standardnessConstant_of_satisfiesH1 hS_supp hH1
  have hr_nhdsGT : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr_lim, Eventually.of_forall fun n ↦ Set.mem_Ioi.mpr (hr_pos n)⟩
  have hrate1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (d : ℝ)) * (r n) ^ (2 * d) /
      ((1 : ℝ) ^ 2 * (Real.log n) ^ (1 / (d : ℝ)))) atTop atTop := by
    simpa only [one_pow, one_mul] using hrate
  have hbias₀ : Tendsto (fun n : ℕ ↦ (1 : ℝ) * discrepancyOmega S ν (r n)) atTop (𝓝 0) := by
    simpa only [one_mul, Function.comp_def] using hΩ_lim.comp hr_nhdsGT
  have hbias₁ : ∀ K > 0, Tendsto (fun n : ℕ ↦
      (1 : ℝ) * discrepancyOmega S ν (r n + K * (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ))))
      atTop (𝓝 0) := by
    intro K hK_pos
    let εn : ℕ → ℝ := fun n ↦ K * (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ))
    have heps_lim : Tendsto εn atTop (𝓝 0) := tendsto_log_div_self_rpow_const_mul K
    have hrad_lim : Tendsto (fun n ↦ r n + εn n) atTop (𝓝 0) := by
      simpa only [add_zero] using hr_lim.add heps_lim
    have hrad_nhdsGT : Tendsto (fun n ↦ r n + εn n) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hrad_lim, ?_⟩
      filter_upwards [eventually_ge_atTop 4] with n hn4
      have hlog : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_log_of_four_le hn4)
      have heps_nn : 0 ≤ εn n := by dsimp [εn]; positivity
      exact Set.mem_Ioi.mpr (by linarith [hr_pos n])
    simpa only [one_mul, εn, Function.comp_def] using hΩ_lim.comp hrad_nhdsGT
  filter_upwards [tendsto_plugInStandardness_rate_ae_of_eventually_one_le (β := fun _ ↦ 1)
    hS_compact hS_supp hr₀ hsphere hH1 hr_pos hr_lim (Eventually.of_forall fun _ ↦ le_rfl)
    hrate1 hbias₀ hbias₁] with ω hω
  simp only [one_mul] at hω
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hω)

end MainTheorems

end Papers.arxiv_2306_16295

