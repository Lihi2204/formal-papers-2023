module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Cristina Pignotti,
   "Hegselmann-Krause and Cucker-Smale type models with attractive-repulsive interaction",
   arXiv:2311.13238, https://arxiv.org/abs/2311.13238, DOI:
   https://doi.org/10.4310/CMS.250607103236. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2311_13238.Defs
public import Papers.arxiv_2311_13238.IntervalBounds

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Papers.arxiv_2311_13238.GeneralHKPrelim

/-!
# General Hegselmann--Krause Model: Asymptotic and Exponential Consensus

Global asymptotic consensus and agent-count-uniform exponential consensus for the
attractive--repulsive Hegselmann--Krause opinion-formation system with a general positive bounded
continuous influence kernel $\psi : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$, together with
an intended-domain planar three-agent non-vacuity witness featuring an asymmetric, non-constant,
non-translation-invariant kernel.

## Main declarations

* `hk_tendsto_sum_log_contraction_iff`: compact-radius invariance of divergence to $-\infty$ for the
  logarithmic attractive-interval contraction series.
* `hk_converges_to_consensus`: global asymptotic convergence to consensus under summable logarithmic
  repulsive growth factors and diverging logarithmic attractive contraction factors.
* `hk_tendsto_sum_log_cycle_factor_atBot`: divergence to $-\infty$ of the logarithmic two-step cycle
  series when the supremum of the two-step cycle factors is strictly below $1$.
* `hk_exponential_consensus_uniform_N`: agent-count-uniform global exponential diameter decay for
  all trajectories with `configMaxNorm x₀ ≤ R₀`.
* `hk_exponential_consensus`: global exponential diameter decay for fixed initial data `x₀` under
  the literal single-$K$ cycle-supremum hypothesis.
* `hk_exponential_consensus_repaired_2K`: global exponential diameter decay under the $2K$-radius
  cycle-supremum hypothesis.
* `hk_main_theorems_nonvacuous`: planar three-agent equilateral-triangle witness with an asymmetric,
  non-translation-invariant kernel jointly inhabiting all hypotheses and conclusions of both main
  consensus theorems.

## Source correspondence

* `main.tex` (`arXiv:2311.13238v1`):
  - Section 2, Theorem 2.1 (`\label{cons}`, `\eqref{sum1}`, `\eqref{sum2}`, lines 121--137) and
    Section 4 (`\label{consensus_sec}`, lines 579--593): `hk_tendsto_sum_log_contraction_iff`,
    `hk_converges_to_consensus`.
  - Section 4, Remark 4.2 (`\eqref{sumtot}`, lines 606--615):
    `hk_tendsto_sum_log_cycle_factor_atBot`.
  - Section 4, Theorem 4.1 (`\label{expcons}`, `\eqref{addcond1}`, `\eqref{expest}`,
    lines 595--605 and 616--648): `hk_exponential_consensus_uniform_N`, `hk_exponential_consensus`,
    `hk_exponential_consensus_repaired_2K`.

## Formalization Notes

* Although the single-$K$ trajectory norm bound $M^0$ in Proposition 3.8 requires $2K$ on signed
  configurations (`Papers.arxiv_2311_13238.GeneralHKPrelim`), both Theorem 2.1
  (`hk_converges_to_consensus`) and Theorem 4.1 (`hk_exponential_consensus_uniform_N`,
  `hk_exponential_consensus`) hold with their exact literal single-$K$ constant $\psi_0$:
  `\eqref{sum2}` is invariant under replacing $\psi_0$ by $\psi_{\mathrm{rep}} = \inf_{\|y\|, \|z\|
  \le M^0_{2K}} \psi(y, z)$ (`tendsto_sum_log_hkContractionFactor_iff`), while `\eqref{addcond1}`
  implies both $t_{2n+1} - t_{2n} \le T_0 := \frac{1}{K}\ln\frac{1}{1-c}$ (removing the need for
  any interval-splitting WLOG in Case II of lines 640--647) and $1 - e^{-K(t_{2n+1}-t_{2n})} \ge
  1 - c$, which forces uniform contraction $\le 1 - \frac{\psi_{\mathrm{rep}}}{K}(1 - c) < 1$ across
  every attractive step and combines with $\mathrm{badGrowthFactor}(K, t, n) \to 1$ to yield
  uniform exponential decay with constants $\gamma, T > 0$ independent of $N$.
-/

public section

namespace Papers.arxiv_2311_13238

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology

/-! ### 1. Global Asymptotic Consensus -/

/-- Divergence to `-∞` of the logarithmic attractive-interval contraction series is invariant under
replacing `hkRadiusBound (influenceSupNorm ψ) t x₀` by any nonnegative compact-ball radius
`M ≥ 0`. -/
theorem hk_tendsto_sum_log_contraction_iff {N d : ℕ} {t : ℕ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ))
    (hcont : Continuous ψ) (ht : IsSwitchingSeq t) (hM : 0 ≤ M) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ p ∈ Finset.range n,
        Real.log (hkContractionFactor (influenceSupNorm ψ)
          (hkPsiMin ψ (hkRadiusBound (influenceSupNorm ψ) t x₀)) t p))
      Filter.atTop Filter.atBot ↔
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ p ∈ Finset.range n,
        Real.log (hkContractionFactor (influenceSupNorm ψ) (hkPsiMin ψ M) t p))
      Filter.atTop Filter.atBot :=
  tendsto_sum_log_hkContractionFactor_iff (influenceSupNorm_pos hpos hbdd)
    (hkPsiMin_pos (hkRadiusBound_nonneg _ t x₀) hpos hcont)
    (hkPsiMin_le_influenceSupNorm (hkRadiusBound_nonneg _ t x₀) hpos hbdd hcont)
    (hkPsiMin_pos hM hpos hcont)
    (hkPsiMin_le_influenceSupNorm hM hpos hbdd hcont) ht

/-- **Asymptotic consensus for the general attractive--repulsive Hegselmann--Krause model**: if
`2 ≤ N`, `ψ : ℝᵈ × ℝᵈ → ℝ` is positive, bounded, and continuous, `t` is an admissible switching
sequence satisfying `t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ` for all `n`,
the logarithmic repulsive growth series is summable, and the partial sums of logarithmic attractive
contraction factors diverge to `-∞`, then every solution `x` with initial data `x₀` converges to
consensus. -/
theorem hk_converges_to_consensus {N d : ℕ} {t : ℕ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ N) (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ))
    (hcont : Continuous ψ) (ht : IsSwitchingSeq t)
    (htn : ∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ)
    (hsum1 : Summable fun p : ℕ ↦ Real.log (badGrowthFactor (influenceSupNorm ψ) t p))
    (hsum2 : Filter.Tendsto
      (fun n : ℕ ↦ ∑ p ∈ Finset.range n,
        Real.log (hkContractionFactor (influenceSupNorm ψ)
          (hkPsiMin ψ (hkRadiusBound (influenceSupNorm ψ) t x₀)) t p))
      Filter.atTop Filter.atBot)
    (hsol : IsHKSolution t ψ x₀ x) :
    ConvergesToConsensus x := by
  set K := influenceSupNorm ψ
  have hK : 0 < K := influenceSupNorm_pos hpos hbdd
  have hbad : Summable fun p : ℕ ↦ t (2 * p + 2) - t (2 * p + 1) :=
    summable_bad_of_summable_log_badGrowthFactor hK ht htn hsum1
  set ψ_rep := hkPsiMin ψ (hkRadiusBound (2 * K) t x₀)
  have hsum2_rep : Filter.Tendsto
      (fun n : ℕ ↦ ∑ p ∈ Finset.range n, Real.log (hkContractionFactor K ψ_rep t p))
      Filter.atTop Filter.atBot :=
    (hk_tendsto_sum_log_contraction_iff hpos hbdd hcont ht
      (hkRadiusBound_nonneg (2 * K) t x₀)).mp hsum2
  have hlog_nonneg : ∀ p : ℕ, 0 ≤ Real.log (badGrowthFactor K t p) := fun p ↦
    Real.log_nonneg (one_lt_badGrowthFactor hK ht (htn p)).le
  have hcycle : ∀ n : ℕ, ensembleDiam x (t (2 * n)) ≤
      Real.exp ((∑ p ∈ Finset.range n, Real.log (badGrowthFactor K t p)) +
        ∑ p ∈ Finset.range n, Real.log (hkContractionFactor K ψ_rep t p)) * ensembleDiam x 0 := by
    intro n
    induction n with
    | zero => simp [ht.zero]
    | succ n ih =>
      have hb_pos : 0 < badGrowthFactor K t n := badGrowthFactor_pos hK ht (htn n)
      obtain ⟨⟨hc_pos, _⟩, hgood_n⟩ := hk_good_diam_contraction hN hpos hbdd hcont ht hbad hsol n
      have hstep : ensembleDiam x (t (2 * (n + 1))) ≤
          (badGrowthFactor K t n * hkContractionFactor K ψ_rep t n) *
            ensembleDiam x (t (2 * n)) := by
        calc ensembleDiam x (t (2 * (n + 1)))
          _ ≤ badGrowthFactor K t n * ensembleDiam x (t (2 * n + 1)) :=
              hk_bad_diam_growth hN hpos hbdd ht htn hsol n
          _ ≤ badGrowthFactor K t n *
                (hkContractionFactor K ψ_rep t n * ensembleDiam x (t (2 * n))) :=
              mul_le_mul_of_nonneg_left hgood_n hb_pos.le
          _ = (badGrowthFactor K t n * hkContractionFactor K ψ_rep t n) *
                ensembleDiam x (t (2 * n)) := (mul_assoc _ _ _).symm
      calc ensembleDiam x (t (2 * (n + 1)))
        _ ≤ (badGrowthFactor K t n * hkContractionFactor K ψ_rep t n) *
              (Real.exp ((∑ p ∈ Finset.range n, Real.log (badGrowthFactor K t p)) +
                ∑ p ∈ Finset.range n, Real.log (hkContractionFactor K ψ_rep t p)) *
                  ensembleDiam x 0) :=
            hstep.trans (mul_le_mul_of_nonneg_left ih (mul_pos hb_pos hc_pos).le)
        _ = Real.exp ((∑ p ∈ Finset.range (n + 1), Real.log (badGrowthFactor K t p)) +
              ∑ p ∈ Finset.range (n + 1), Real.log (hkContractionFactor K ψ_rep t p)) *
                ensembleDiam x 0 := by
            have hfactor : badGrowthFactor K t n * hkContractionFactor K ψ_rep t n =
                Real.exp (Real.log (badGrowthFactor K t n) +
                  Real.log (hkContractionFactor K ψ_rep t n)) := by
              rw [Real.exp_add, Real.exp_log hb_pos, Real.exp_log hc_pos]
            rw [hfactor, ← mul_assoc, ← Real.exp_add, Finset.sum_range_succ, Finset.sum_range_succ]
            congr 2
            ring
  have heven_le : ∀ n : ℕ, ensembleDiam x (t (2 * n)) ≤
      Real.exp ((∑' p : ℕ, Real.log (badGrowthFactor K t p)) +
        ∑ p ∈ Finset.range n, Real.log (hkContractionFactor K ψ_rep t p)) * ensembleDiam x 0 :=
    fun n ↦ (hcycle n).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr
        (by linarith [hsum1.sum_le_tsum (Finset.range n) fun p _ ↦ hlog_nonneg p]))
      (ensembleDiam_nonneg x 0))
  have htend_upper : Filter.Tendsto (fun n : ℕ ↦
      Real.exp ((∑' p : ℕ, Real.log (badGrowthFactor K t p)) +
        ∑ p ∈ Finset.range n, Real.log (hkContractionFactor K ψ_rep t p)) * ensembleDiam x 0)
      Filter.atTop (nhds 0) := by
    have hbot : Filter.Tendsto (fun n : ℕ ↦
        (∑' p : ℕ, Real.log (badGrowthFactor K t p)) +
          ∑ p ∈ Finset.range n, Real.log (hkContractionFactor K ψ_rep t p))
        Filter.atTop Filter.atBot :=
      Filter.tendsto_atBot_add_const_left _ _ hsum2_rep
    simpa only [Function.comp_apply, zero_mul] using
      (Real.tendsto_exp_atBot.comp hbot).mul_const (ensembleDiam x 0)
  have htend_even : Filter.Tendsto (fun n : ℕ ↦ ensembleDiam x (t (2 * n)))
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_upper
      (fun n ↦ ensembleDiam_nonneg x (t (2 * n))) heven_le
  rw [convergesToConsensus_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend_even ε hε
  refine ⟨t (2 * N₀), fun s hs ↦ ?_⟩
  have hs0 : 0 ≤ s := (ht.nonneg (2 * N₀)).trans hs
  obtain ⟨n, htn_le, hs_lt⟩ := ht.exists_mem_Ico_even hs0
  have hN₀_le_n : N₀ ≤ n := by
    by_contra hlt
    have hle : t (2 * n + 2) ≤ t (2 * N₀) := ht.strictMono.monotone (by omega)
    linarith
  have hd_lt : ensembleDiam x s < ε := by
    rcases le_or_gt s (t (2 * n + 1)) with hs_good | hs_bad
    · have hn := hN₀ n hN₀_le_n
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ensembleDiam_nonneg _ _)] at hn
      exact (hk_good_diam_le_of_mem_Icc hN hpos hbdd ht hsol n ⟨htn_le, hs_good⟩).trans_lt hn
    · have hn1 := hN₀ (n + 1) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ensembleDiam_nonneg _ _)] at hn1
      exact (hk_bad_diam_le_of_mem_Icc hN hpos hbdd ht hsol n ⟨hs_bad.le, hs_lt.le⟩).trans_lt hn1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ensembleDiam_nonneg x s)]
  exact hd_lt

/-! ### 2. Exponential Consensus and Uniform-in-`N` Decay -/

/-- If the supremum `c` of the two-step cycle factors
`badGrowthFactor K t n * hkContractionFactor K ψ₀ t n` satisfies `c < 1` (with `0 < K` and
`t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / K`), then the partial sums of their logarithms
diverge to `-∞`. -/
theorem hk_tendsto_sum_log_cycle_factor_atBot {K ψ₀ c : ℝ} (hK : 0 < K)
    {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    (htn : ∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / K)
    (hlub : IsLUB (Set.range fun n : ℕ ↦ badGrowthFactor K t n * hkContractionFactor K ψ₀ t n) c)
    (hc : c < 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ p ∈ Finset.range n,
        Real.log (badGrowthFactor K t p * hkContractionFactor K ψ₀ t p))
      Filter.atTop Filter.atBot := by
  have hprod_pos : ∀ p : ℕ, 0 < badGrowthFactor K t p * hkContractionFactor K ψ₀ t p := fun p ↦ by
    refine mul_pos (badGrowthFactor_pos hK ht (htn p)) ?_
    rw [hkContractionFactor_def]
    exact lt_max_of_lt_left
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [ht.good_pos p])))
  have hprod_le_c : ∀ p : ℕ, badGrowthFactor K t p * hkContractionFactor K ψ₀ t p ≤ c :=
    fun p ↦ hlub.1 ⟨p, rfl⟩
  have hc_pos : 0 < c := (hprod_pos 0).trans_le (hprod_le_c 0)
  refine Filter.tendsto_atBot_mono (fun n ↦ ?_)
    (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (Real.log_neg hc_pos hc))
  calc ∑ p ∈ Finset.range n, Real.log (badGrowthFactor K t p * hkContractionFactor K ψ₀ t p)
    _ ≤ ∑ _ ∈ Finset.range n, Real.log c :=
        Finset.sum_le_sum fun p _ ↦ Real.log_le_log (hprod_pos p) (hprod_le_c p)
    _ = (n : ℝ) * Real.log c := by simp

/-- **Agent-count-uniform exponential consensus for the general Hegselmann--Krause model**: for any
initial radius cap `R₀ ≥ 0`, when the repulsive interval lengths are summable and the supremum `c`
of the two-step cycle factors evaluated at the single-`K` radius
`Real.exp (influenceSupNorm ψ * ∑' p, (t (2 * p + 2) - t (2 * p + 1))) * R₀` satisfies `c < 1`,
there exist constants `γ > 0` and `T > 0` (independent of `N`, `x₀`, and `x`) such that every
solution with `2 ≤ N` and `configMaxNorm x₀ ≤ R₀` decays exponentially at rate `γ`. -/
theorem hk_exponential_consensus_uniform_N {d : ℕ} {t : ℕ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {R₀ c : ℝ}
    (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ))
    (hcont : Continuous ψ) (ht : IsSwitchingSeq t)
    (htn : ∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ)
    (hbad : Summable fun p : ℕ ↦ t (2 * p + 2) - t (2 * p + 1))
    (hR₀ : 0 ≤ R₀)
    (hlub : IsLUB (Set.range fun n : ℕ ↦
      badGrowthFactor (influenceSupNorm ψ) t n *
        hkContractionFactor (influenceSupNorm ψ)
          (hkPsiMin ψ
            (Real.exp (influenceSupNorm ψ * ∑' p : ℕ, (t (2 * p + 2) - t (2 * p + 1))) * R₀))
          t n) c)
    (hc : c < 1) :
    ∃ γ > 0, ∃ T > 0, ∀ (N : ℕ), 2 ≤ N →
      ∀ (x₀ : Fin N → EuclideanSpace ℝ (Fin d)), configMaxNorm x₀ ≤ R₀ →
      ∀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d), IsHKSolution t ψ x₀ x →
      ∀ s ≥ 0, ensembleDiam x s ≤
        Real.exp (-γ * (s - Real.log 2 / influenceSupNorm ψ - T)) * ensembleDiam x 0 := by
  set K := influenceSupNorm ψ
  have hK : 0 < K := influenceSupNorm_pos hpos hbdd
  set S_bad := ∑' p : ℕ, (t (2 * p + 2) - t (2 * p + 1))
  set M₁ := Real.exp (K * S_bad) * R₀
  have hM₁ : 0 ≤ M₁ := mul_nonneg (Real.exp_nonneg _) hR₀
  set ψ₀ := hkPsiMin ψ M₁
  have hψ₀_pos : 0 < ψ₀ := hkPsiMin_pos hM₁ hpos hcont
  have hψ₀_le : ψ₀ ≤ K := hkPsiMin_le_influenceSupNorm hM₁ hpos hbdd hcont
  set M₂ := Real.exp ((2 * K) * S_bad) * R₀
  have hM₂ : 0 ≤ M₂ := mul_nonneg (Real.exp_nonneg _) hR₀
  set ψ_rep := hkPsiMin ψ M₂
  have hψ_rep_pos : 0 < ψ_rep := hkPsiMin_pos hM₂ hpos hcont
  have hψ_rep_le : ψ_rep ≤ K := hkPsiMin_le_influenceSupNorm hM₂ hpos hbdd hcont
  have hcf₀_le_c : ∀ n : ℕ, hkContractionFactor K ψ₀ t n ≤ c := fun n ↦ by
    have hbgf : 1 < badGrowthFactor K t n := one_lt_badGrowthFactor hK ht (htn n)
    have hcf_pos : 0 < hkContractionFactor K ψ₀ t n :=
      hkContractionFactor_pos hψ₀_pos hψ₀_le (ht.good_pos n)
    have hprod : badGrowthFactor K t n * hkContractionFactor K ψ₀ t n ≤ c := hlub.1 ⟨n, rfl⟩
    nlinarith
  have hc_pos : 0 < c :=
    (hkContractionFactor_pos hψ₀_pos hψ₀_le (ht.good_pos 0)).trans_le (hcf₀_le_c 0)
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc
  let u : ℕ → ℝ := fun n ↦ 1 - Real.exp (-K * (t (2 * n + 1) - t (2 * n)))
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [ht.good_pos n]))
  have hu_bounds : ∀ n : ℕ, 1 - c ≤ u n ∧ u n ≤ c := fun n ↦ by
    have hcf := hcf₀_le_c n
    rw [hkContractionFactor_def] at hcf
    have hu_le : u n ≤ c := (le_max_left _ _).trans hcf
    have h2_le : 1 - (ψ₀ / K) * u n ≤ c := (le_max_right _ _).trans hcf
    have hratio_le : ψ₀ / K ≤ 1 := (div_le_one hK).mpr hψ₀_le
    have hmul_le : (ψ₀ / K) * u n ≤ u n := mul_le_of_le_one_left (hu_pos n).le hratio_le
    exact ⟨by linarith, hu_le⟩
  let T₀ : ℝ := (1 / K) * Real.log (1 / (1 - c))
  have hT₀_pos : 0 < T₀ :=
    mul_pos (one_div_pos.mpr hK) (Real.log_pos ((one_lt_div h1c_pos).mpr (by linarith)))
  have hgood_le_T₀ : ∀ n : ℕ, t (2 * n + 1) - t (2 * n) ≤ T₀ := fun n ↦ by
    have hexp_ge : 1 - c ≤ Real.exp (-K * (t (2 * n + 1) - t (2 * n))) := by
      linarith [(hu_bounds n).2]
    have hexp_prod : (1 - c) * Real.exp (K * (t (2 * n + 1) - t (2 * n))) ≤ 1 := by
      calc (1 - c) * Real.exp (K * (t (2 * n + 1) - t (2 * n)))
        _ ≤ Real.exp (-K * (t (2 * n + 1) - t (2 * n))) *
              Real.exp (K * (t (2 * n + 1) - t (2 * n))) :=
            mul_le_mul_of_nonneg_right hexp_ge (Real.exp_nonneg _)
        _ = 1 := by
            rw [← Real.exp_add]
            have hzero : -K * (t (2 * n + 1) - t (2 * n)) + K * (t (2 * n + 1) - t (2 * n)) = 0 :=
              by ring
            rw [hzero, Real.exp_zero]
    have hexp_le : Real.exp (K * (t (2 * n + 1) - t (2 * n))) ≤ 1 / (1 - c) :=
      (le_div_iff₀' h1c_pos).mpr hexp_prod
    have hlog : K * (t (2 * n + 1) - t (2 * n)) ≤ Real.log (1 / (1 - c)) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
    calc t (2 * n + 1) - t (2 * n)
      _ = (1 / K) * (K * (t (2 * n + 1) - t (2 * n))) := by field_simp [hK.ne']
      _ ≤ (1 / K) * Real.log (1 / (1 - c)) :=
          mul_le_mul_of_nonneg_left hlog (one_div_pos.mpr hK).le
  let q : ℝ := 1 - (ψ_rep / K) * (1 - c)
  have hratio_rep_pos : 0 < ψ_rep / K := div_pos hψ_rep_pos hK
  have hratio_rep_le : ψ_rep / K ≤ 1 := (div_le_one hK).mpr hψ_rep_le
  have hc_le_q : c ≤ q := by
    have hle : (ψ_rep / K) * (1 - c) ≤ 1 - c := mul_le_of_le_one_left h1c_pos.le hratio_rep_le
    dsimp [q]; linarith
  have hq_pos : 0 < q := hc_pos.trans_le hc_le_q
  have hq_lt1 : q < 1 := by
    have hpos_prod : 0 < (ψ_rep / K) * (1 - c) := mul_pos hratio_rep_pos h1c_pos
    dsimp [q]; linarith
  have hcf_rep_le_q : ∀ n : ℕ, hkContractionFactor K ψ_rep t n ≤ q := fun n ↦ by
    rw [hkContractionFactor_def]
    refine max_le ((hu_bounds n).2.trans hc_le_q) ?_
    have hmul : (ψ_rep / K) * (1 - c) ≤ (ψ_rep / K) * u n :=
      mul_le_mul_of_nonneg_left (hu_bounds n).1 hratio_rep_pos.le
    dsimp [q, u] at hmul ⊢
    linarith
  let c₂ : ℝ := (1 + q) / 2
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; linarith
  have hc₂_lt1 : c₂ < 1 := by dsimp [c₂]; linarith
  have h1_lt_div : 1 < c₂ / q := (one_lt_div hq_pos).mpr (by dsimp [c₂]; linarith)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_badGrowthFactor_one K hbad).eventually (Iio_mem_nhds h1_lt_div))
  have htail_c₂ : ∀ n ≥ N₁,
      badGrowthFactor K t n * hkContractionFactor K ψ_rep t n ≤ c₂ := fun n hn ↦ by
    have hb_le : badGrowthFactor K t n ≤ c₂ / q := le_of_lt (hN₁ n hn)
    have hc_nn : 0 ≤ hkContractionFactor K ψ_rep t n :=
      (hkContractionFactor_pos hψ_rep_pos hψ_rep_le (ht.good_pos n)).le
    calc badGrowthFactor K t n * hkContractionFactor K ψ_rep t n
      _ ≤ (c₂ / q) * q := mul_le_mul hb_le (hcf_rep_le_q n) hc_nn (div_pos hc₂_pos hq_pos).le
      _ = c₂ := div_mul_cancel₀ c₂ hq_pos.ne'
  have hsum_log : Summable fun p : ℕ ↦ Real.log (badGrowthFactor K t p) :=
    summable_log_badGrowthFactor_of_summable_bad hK ht hbad
  have hlog_bgf_nn : ∀ p : ℕ, 0 ≤ Real.log (badGrowthFactor K t p) := fun p ↦
    Real.log_nonneg (one_lt_badGrowthFactor hK ht (htn p)).le
  let B_tot : ℝ := Real.exp (∑' p : ℕ, Real.log (badGrowthFactor K t p))
  have hB_ge1 : 1 ≤ B_tot := Real.one_le_exp (tsum_nonneg hlog_bgf_nn)
  have hB_pos : 0 < B_tot := zero_lt_one.trans_le hB_ge1
  have hbgf_le_B : ∀ n : ℕ, badGrowthFactor K t n ≤ B_tot := fun n ↦ by
    rw [← Real.exp_log (badGrowthFactor_pos hK ht (htn n))]
    exact Real.exp_le_exp.mpr (hsum_log.le_tsum n fun p _ ↦ hlog_bgf_nn p)
  have h1c₂_gt1 : 1 < 1 / c₂ := (one_lt_div hc₂_pos).mpr hc₂_lt1
  let A : ℝ := B_tot ^ 2 * (1 / c₂) ^ N₁
  have hA_ge1 : 1 ≤ A := by
    have hB2 : 1 ≤ B_tot ^ 2 := by nlinarith
    have hpow : 1 ≤ (1 / c₂) ^ N₁ := one_le_pow₀ h1c₂_gt1.le
    dsimp [A]; nlinarith
  have hA_pos : 0 < A := zero_lt_one.trans_le hA_ge1
  let L₀ : ℝ := Real.log 2 / K + T₀
  have hL₀_pos : 0 < L₀ := add_pos (div_pos (Real.log_pos one_lt_two) hK) hT₀_pos
  let γ : ℝ := Real.log (1 / c₂) / L₀
  have hγ_pos : 0 < γ := div_pos (Real.log_pos h1c₂_gt1) hL₀_pos
  let T : ℝ := T₀ + Real.log A / γ
  have hT_pos : 0 < T :=
    add_pos_of_pos_of_nonneg hT₀_pos (div_nonneg (Real.log_nonneg hA_ge1) hγ_pos.le)
  have ht_even_le : ∀ k : ℕ, t (2 * k) ≤ (k : ℝ) * L₀ := by
    intro k
    induction k with
    | zero => simp [ht.zero]
    | succ k ih =>
      have hbad_k := (htn k).le
      have hgood_k := hgood_le_T₀ k
      have hstep_k : t (2 * (k + 1)) - t (2 * k) ≤ L₀ := by
        change t (2 * k + 2) - t (2 * k) ≤ Real.log 2 / K + T₀
        linarith
      push_cast
      linarith
  refine ⟨γ, hγ_pos, T, hT_pos, fun N hN x₀ hx₀ x hsol s hs ↦ ?_⟩
  have hrad_le : hkRadiusBound (2 * K) t x₀ ≤ M₂ := by
    rw [hkRadiusBound_def, ← configMaxNorm_def]
    exact mul_le_mul_of_nonneg_left hx₀ (Real.exp_nonneg _)
  have hgood_contr : ∀ n : ℕ,
      ensembleDiam x (t (2 * n + 1)) ≤
        hkContractionFactor K ψ_rep t n * ensembleDiam x (t (2 * n)) := fun n ↦ by
    have h := posAlignment_diam_contraction_const hN
      (ht.strictMono (by omega : 2 * n < 2 * n + 1)).le hK hψ_rep_pos.le
      (hk_isPosAlignmentOn_good ht hsol n) fun i j r hr ↦ by
        have hM := (hk_uniform_norm_bound_repaired hN hpos hbdd ht hbad hsol
          ((ht.nonneg (2 * n)).trans hr.1.le)).trans hrad_le
        exact ⟨hkPsiMin_le hcont ((norm_le_ensembleMaxNorm x i r).trans hM)
          ((norm_le_ensembleMaxNorm x j r).trans hM), le_influenceSupNorm hbdd _⟩
    simpa [hkContractionFactor_def] using h
  have hcycle_step : ∀ p : ℕ, ensembleDiam x (t (2 * p + 2)) ≤
      (badGrowthFactor K t p * hkContractionFactor K ψ_rep t p) * ensembleDiam x (t (2 * p)) :=
    fun p ↦ by
      have hb_pos : 0 < badGrowthFactor K t p := badGrowthFactor_pos hK ht (htn p)
      calc ensembleDiam x (t (2 * p + 2))
        _ ≤ badGrowthFactor K t p * ensembleDiam x (t (2 * p + 1)) :=
            hk_bad_diam_growth hN hpos hbdd ht htn hsol p
        _ ≤ badGrowthFactor K t p *
              (hkContractionFactor K ψ_rep t p * ensembleDiam x (t (2 * p))) :=
            mul_le_mul_of_nonneg_left (hgood_contr p) hb_pos.le
        _ = (badGrowthFactor K t p * hkContractionFactor K ψ_rep t p) *
              ensembleDiam x (t (2 * p)) := (mul_assoc _ _ _).symm
  have hstep_bgf : ∀ p : ℕ,
      ensembleDiam x (t (2 * p + 2)) ≤ badGrowthFactor K t p * ensembleDiam x (t (2 * p)) :=
    fun p ↦ by
      have hb_nn : 0 ≤ badGrowthFactor K t p := (badGrowthFactor_pos hK ht (htn p)).le
      have hc_le1 : hkContractionFactor K ψ_rep t p ≤ 1 := (hcf_rep_le_q p).trans hq_lt1.le
      have hmul : badGrowthFactor K t p * hkContractionFactor K ψ_rep t p ≤ badGrowthFactor K t p :=
        mul_le_of_le_one_right hb_nn hc_le1
      exact (hcycle_step p).trans (mul_le_mul_of_nonneg_right hmul (ensembleDiam_nonneg _ _))
  have heven_prod : ∀ k : ℕ, ensembleDiam x (t (2 * k)) ≤
      Real.exp (∑ p ∈ Finset.range k, Real.log (badGrowthFactor K t p)) * ensembleDiam x 0 := by
    intro k
    induction k with
    | zero => simp [ht.zero]
    | succ k ih =>
      have hb_pos : 0 < badGrowthFactor K t k := badGrowthFactor_pos hK ht (htn k)
      calc ensembleDiam x (t (2 * (k + 1)))
        _ ≤ badGrowthFactor K t k * ensembleDiam x (t (2 * k)) := hstep_bgf k
        _ ≤ badGrowthFactor K t k *
              (Real.exp (∑ p ∈ Finset.range k, Real.log (badGrowthFactor K t p)) *
                ensembleDiam x 0) :=
            mul_le_mul_of_nonneg_left ih hb_pos.le
        _ = (Real.exp (Real.log (badGrowthFactor K t k)) *
              Real.exp (∑ p ∈ Finset.range k, Real.log (badGrowthFactor K t p))) *
                ensembleDiam x 0 := by
            rw [Real.exp_log hb_pos, mul_assoc]
        _ = Real.exp (∑ p ∈ Finset.range (k + 1), Real.log (badGrowthFactor K t p)) *
              ensembleDiam x 0 := by
            rw [← Real.exp_add, Finset.sum_range_succ, add_comm]
  have heven_B : ∀ k : ℕ, ensembleDiam x (t (2 * k)) ≤ B_tot * ensembleDiam x 0 := fun k ↦
    (heven_prod k).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (hsum_log.sum_le_tsum (Finset.range k) fun p _ ↦ hlog_bgf_nn p))
      (ensembleDiam_nonneg x 0))
  have heven_c₂ : ∀ k : ℕ, ensembleDiam x (t (2 * k)) ≤
      (B_tot * (1 / c₂) ^ N₁) * c₂ ^ k * ensembleDiam x 0 := by
    intro k
    rcases le_or_gt k N₁ with hk_le | hk_gt
    · have h1_eq : (1 / c₂) ^ k * c₂ ^ k = 1 := by
        rw [← mul_pow, one_div_mul_cancel hc₂_pos.ne', one_pow]
      have hpow_le : (1 / c₂) ^ k ≤ (1 / c₂) ^ N₁ := pow_le_pow_right₀ h1c₂_gt1.le hk_le
      have h1_le : 1 ≤ (1 / c₂) ^ N₁ * c₂ ^ k :=
        calc (1 : ℝ)
          _ = (1 / c₂) ^ k * c₂ ^ k := h1_eq.symm
          _ ≤ (1 / c₂) ^ N₁ * c₂ ^ k :=
              mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hc₂_pos.le k)
      calc ensembleDiam x (t (2 * k))
        _ ≤ B_tot * ensembleDiam x 0 := heven_B k
        _ = (B_tot * 1) * ensembleDiam x 0 := by rw [mul_one]
        _ ≤ (B_tot * ((1 / c₂) ^ N₁ * c₂ ^ k)) * ensembleDiam x 0 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le hB_pos.le)
              (ensembleDiam_nonneg x 0)
        _ = (B_tot * (1 / c₂) ^ N₁) * c₂ ^ k * ensembleDiam x 0 := by ring
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk_gt.le
      clear hk_gt
      induction m with
      | zero =>
        rw [Nat.add_zero]
        have hcancel : (B_tot * (1 / c₂) ^ N₁) * c₂ ^ N₁ = B_tot := by
          rw [mul_assoc, ← mul_pow, one_div_mul_cancel hc₂_pos.ne', one_pow, mul_one]
        rw [hcancel]
        exact heven_B N₁
      | succ m ih =>
        have hstep_m : ensembleDiam x (t (2 * (N₁ + (m + 1)))) ≤
            c₂ * ensembleDiam x (t (2 * (N₁ + m))) := by
          have hidx : 2 * (N₁ + (m + 1)) = 2 * (N₁ + m) + 2 := by omega
          rw [hidx]
          exact (hcycle_step (N₁ + m)).trans
            (mul_le_mul_of_nonneg_right (htail_c₂ (N₁ + m) (Nat.le_add_right N₁ m))
              (ensembleDiam_nonneg _ _))
        calc ensembleDiam x (t (2 * (N₁ + (m + 1))))
          _ ≤ c₂ * ensembleDiam x (t (2 * (N₁ + m))) := hstep_m
          _ ≤ c₂ * ((B_tot * (1 / c₂) ^ N₁) * c₂ ^ (N₁ + m) * ensembleDiam x 0) :=
              mul_le_mul_of_nonneg_left ih hc₂_pos.le
          _ = (B_tot * (1 / c₂) ^ N₁) * c₂ ^ (N₁ + (m + 1)) * ensembleDiam x 0 := by
              rw [show N₁ + (m + 1) = (N₁ + m) + 1 by omega, pow_succ]
              ring
  obtain ⟨n, htn_le, hs_lt⟩ := ht.exists_mem_Ico_even hs
  have hs_le_B_even : ensembleDiam x s ≤ B_tot * ensembleDiam x (t (2 * n)) := by
    rcases le_or_gt s (t (2 * n + 1)) with hs_good | hs_bad
    · calc ensembleDiam x s
        _ ≤ ensembleDiam x (t (2 * n)) :=
            hk_good_diam_le_of_mem_Icc hN hpos hbdd ht hsol n ⟨htn_le, hs_good⟩
        _ = 1 * ensembleDiam x (t (2 * n)) := (one_mul _).symm
        _ ≤ B_tot * ensembleDiam x (t (2 * n)) :=
            mul_le_mul_of_nonneg_right hB_ge1 (ensembleDiam_nonneg _ _)
    · calc ensembleDiam x s
        _ ≤ ensembleDiam x (t (2 * n + 2)) :=
            hk_bad_diam_le_of_mem_Icc hN hpos hbdd ht hsol n ⟨hs_bad.le, hs_lt.le⟩
        _ ≤ badGrowthFactor K t n * ensembleDiam x (t (2 * n)) := hstep_bgf n
        _ ≤ B_tot * ensembleDiam x (t (2 * n)) :=
            mul_le_mul_of_nonneg_right (hbgf_le_B n) (ensembleDiam_nonneg _ _)
  have hs_le_A : ensembleDiam x s ≤ A * c₂ ^ n * ensembleDiam x 0 := by
    calc ensembleDiam x s
      _ ≤ B_tot * ensembleDiam x (t (2 * n)) := hs_le_B_even
      _ ≤ B_tot * ((B_tot * (1 / c₂) ^ N₁) * c₂ ^ n * ensembleDiam x 0) :=
          mul_le_mul_of_nonneg_left (heven_c₂ n) hB_pos.le
      _ = A * c₂ ^ n * ensembleDiam x 0 := by dsimp [A]; ring
  have hc₂_eq : c₂ = Real.exp (-Real.log (1 / c₂)) := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hc₂_pos]
  have hAc₂_eq : A * c₂ ^ n = Real.exp (Real.log A - (n : ℝ) * Real.log (1 / c₂)) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hA_pos]
    congr 1
    have hexp_n : Real.exp (-((n : ℝ) * Real.log (1 / c₂))) =
        (Real.exp (-Real.log (1 / c₂))) ^ n := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp_n, ← hc₂_eq]
  have hs_sub_le : s - Real.log 2 / K - T₀ ≤ (n : ℝ) * L₀ := by
    have ht_bound : t (2 * n + 2) ≤ ((n : ℝ) + 1) * L₀ := by
      have h := ht_even_le (n + 1)
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, Nat.cast_add, Nat.cast_one] at h
      exact h
    change s - Real.log 2 / K - T₀ ≤ (n : ℝ) * (Real.log 2 / K + T₀)
    dsimp [L₀] at ht_bound
    linarith
  have hexp_arg : Real.log A - (n : ℝ) * Real.log (1 / c₂) ≤ -γ * (s - Real.log 2 / K - T) := by
    have hγL : γ * L₀ = Real.log (1 / c₂) := div_mul_cancel₀ _ hL₀_pos.ne'
    have hγA : γ * (Real.log A / γ) = Real.log A := mul_div_cancel₀ _ hγ_pos.ne'
    calc Real.log A - (n : ℝ) * Real.log (1 / c₂)
      _ = Real.log A - γ * ((n : ℝ) * L₀) := by rw [← hγL]; ring
      _ ≤ Real.log A - γ * (s - Real.log 2 / K - T₀) := by nlinarith
      _ = -γ * (s - Real.log 2 / K - T) := by dsimp [T]; linarith
  calc ensembleDiam x s
    _ ≤ A * c₂ ^ n * ensembleDiam x 0 := hs_le_A
    _ = Real.exp (Real.log A - (n : ℝ) * Real.log (1 / c₂)) * ensembleDiam x 0 := by rw [hAc₂_eq]
    _ ≤ Real.exp (-γ * (s - Real.log 2 / K - T)) * ensembleDiam x 0 :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_arg) (ensembleDiam_nonneg x 0)

/-- **Exponential convergence to consensus for the general Hegselmann--Krause model**: if `2 ≤ N`,
`ψ : ℝᵈ × ℝᵈ → ℝ` is positive, bounded, and continuous, `t` is an admissible switching sequence
satisfying `t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ` with summable
repulsive interval lengths, and the supremum `c` of the two-step cycle factors evaluated at
`hkPsiMin ψ (hkRadiusBound (influenceSupNorm ψ) t x₀)` satisfies `c < 1`, then there exist
constants `γ > 0` and `T > 0` such that every solution with initial configuration `x₀` satisfies
global exponential diameter decay. -/
theorem hk_exponential_consensus {N d : ℕ} {t : ℕ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hN : 2 ≤ N) (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ))
    (hcont : Continuous ψ) (ht : IsSwitchingSeq t)
    (htn : ∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ)
    (hbad : Summable fun p : ℕ ↦ t (2 * p + 2) - t (2 * p + 1))
    (hlub : IsLUB (Set.range fun n : ℕ ↦
      badGrowthFactor (influenceSupNorm ψ) t n *
        hkContractionFactor (influenceSupNorm ψ)
          (hkPsiMin ψ (hkRadiusBound (influenceSupNorm ψ) t x₀)) t n) c)
    (hc : c < 1) :
    ∃ γ > 0, ∃ T > 0, ∀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d),
      IsHKSolution t ψ x₀ x →
      ∀ s ≥ 0, ensembleDiam x s ≤
        Real.exp (-γ * (s - Real.log 2 / influenceSupNorm ψ - T)) * ensembleDiam x 0 := by
  have hlub' : IsLUB (Set.range fun n : ℕ ↦
      badGrowthFactor (influenceSupNorm ψ) t n *
        hkContractionFactor (influenceSupNorm ψ)
          (hkPsiMin ψ (Real.exp (influenceSupNorm ψ *
            ∑' p : ℕ, (t (2 * p + 2) - t (2 * p + 1))) * configMaxNorm x₀)) t n) c := by
    rwa [configMaxNorm_def, ← hkRadiusBound_def]
  obtain ⟨γ, hγ, T, hT, h⟩ := hk_exponential_consensus_uniform_N hpos hbdd hcont ht htn hbad
    (configMaxNorm_nonneg x₀) hlub' hc
  exact ⟨γ, hγ, T, hT, h N hN x₀ le_rfl⟩

/-- **Exponential convergence to consensus under the `2 * K` radius bound**: when the supremum `c`
of the two-step cycle factors evaluated at
`hkPsiMin ψ (hkRadiusBound (2 * influenceSupNorm ψ) t x₀)` satisfies `c < 1`, global exponential
diameter decay holds with `γ > 0` and `T > 0`. -/
theorem hk_exponential_consensus_repaired_2K {N d : ℕ} {t : ℕ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hN : 2 ≤ N) (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ))
    (hcont : Continuous ψ) (ht : IsSwitchingSeq t)
    (htn : ∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ)
    (hbad : Summable fun p : ℕ ↦ t (2 * p + 2) - t (2 * p + 1))
    (hlub : IsLUB (Set.range fun n : ℕ ↦
      badGrowthFactor (influenceSupNorm ψ) t n *
        hkContractionFactor (influenceSupNorm ψ)
          (hkPsiMin ψ (hkRadiusBound (2 * influenceSupNorm ψ) t x₀)) t n) c)
    (hc : c < 1) :
    ∃ γ > 0, ∃ T > 0, ∀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d),
      IsHKSolution t ψ x₀ x →
      ∀ s ≥ 0, ensembleDiam x s ≤
        Real.exp (-γ * (s - Real.log 2 / influenceSupNorm ψ - T)) * ensembleDiam x 0 := by
  set K := influenceSupNorm ψ
  have hK : 0 < K := influenceSupNorm_pos hpos hbdd
  have hrad_le : hkRadiusBound K t x₀ ≤ hkRadiusBound (2 * K) t x₀ := by
    rw [hkRadiusBound_def, hkRadiusBound_def]
    have hsum_nn : 0 ≤ ∑' p : ℕ, (t (2 * p + 2) - t (2 * p + 1)) :=
      tsum_nonneg fun p ↦ (ht.bad_pos p).le
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith)) (NNReal.coe_nonneg _)
  set ψ₁ := hkPsiMin ψ (hkRadiusBound K t x₀)
  set ψ₂ := hkPsiMin ψ (hkRadiusBound (2 * K) t x₀)
  have hψ₂_le_ψ₁ : ψ₂ ≤ ψ₁ := by
    dsimp only [ψ₁]
    rw [hkPsiMin_def]
    refine le_csInf ⟨ψ (0, 0), (0, 0), ⟨by simp, by simp⟩, rfl⟩ ?_
    rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact hkPsiMin_le hcont (hp1.trans hrad_le) (hp2.trans hrad_le)
  let f₁ : ℕ → ℝ := fun n ↦ badGrowthFactor K t n * hkContractionFactor K ψ₁ t n
  have hf₁_le_c : ∀ n : ℕ, f₁ n ≤ c := fun n ↦ by
    have hb_nn : 0 ≤ badGrowthFactor K t n := (badGrowthFactor_pos hK ht (htn n)).le
    have hu_nn : 0 ≤ 1 - Real.exp (-K * (t (2 * n + 1) - t (2 * n))) :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [ht.good_pos n]))).le
    have hcf_le : hkContractionFactor K ψ₁ t n ≤ hkContractionFactor K ψ₂ t n := by
      rw [hkContractionFactor_def, hkContractionFactor_def]
      refine max_le_max le_rfl (sub_le_sub_left ?_ 1)
      exact mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hK).mpr hψ₂_le_ψ₁) hu_nn
    exact (mul_le_mul_of_nonneg_left hcf_le hb_nn).trans (hlub.1 ⟨n, rfl⟩)
  have hne : (Set.range f₁).Nonempty := ⟨f₁ 0, 0, rfl⟩
  have hbdd_f₁ : BddAbove (Set.range f₁) := ⟨c, by rintro _ ⟨n, rfl⟩; exact hf₁_le_c n⟩
  have hc₁_lt : sSup (Set.range f₁) < 1 :=
    (csSup_le hne (by rintro _ ⟨n, rfl⟩; exact hf₁_le_c n)).trans_lt hc
  exact hk_exponential_consensus hN hpos hbdd hcont ht htn hbad (isLUB_csSup hne hbdd_f₁) hc₁_lt

/-! ### 3. Intended-Domain Planar Three-Agent Non-Vacuity Witness -/

private noncomputable def genPsi
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (max 1 (‖p.1‖ + 2 * ‖p.2‖))⁻¹

private lemma genPsi_pos (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    0 < genPsi p :=
  inv_pos.mpr (zero_lt_one.trans_le (le_max_left 1 _))

private lemma genPsi_le_one (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    genPsi p ≤ 1 :=
  inv_le_one_of_one_le₀ (le_max_left 1 _)

private lemma genPsi_eq_one_of_le {y z : EuclideanSpace ℝ (Fin 2)}
    (h : ‖y‖ + 2 * ‖z‖ ≤ 1) : genPsi (y, z) = 1 := by
  simp [genPsi, max_eq_left h]

private lemma genPsi_continuous : Continuous genPsi :=
  (continuous_const.max (continuous_fst.norm.add (continuous_const.mul continuous_snd.norm))).inv₀
    fun _ ↦ (zero_lt_one.trans_le (le_max_left 1 _)).ne'

private lemma genPsi_isBounded : Bornology.IsBounded (Set.range genPsi) := by
  refine Metric.isBounded_Icc (0 : ℝ) 1 |>.subset ?_
  rintro _ ⟨p, rfl⟩
  exact ⟨(genPsi_pos p).le, genPsi_le_one p⟩

private lemma genPsi_supNorm : influenceSupNorm genPsi = 1 := by
  refine le_antisymm ?_ ?_
  · rw [influenceSupNorm_def]
    refine csSup_le ⟨|genPsi (0, 0)|, ⟨(0, 0), rfl⟩⟩ ?_
    rintro _ ⟨p, rfl⟩
    dsimp only
    rw [abs_of_pos (genPsi_pos p)]
    exact genPsi_le_one p
  · have h0 : genPsi (0, 0) = 1 := genPsi_eq_one_of_le (by simp)
    simpa [h0] using le_influenceSupNorm genPsi_isBounded (0, 0)

private lemma genPsi_asymmetric :
    ∃ y z : EuclideanSpace ℝ (Fin 2), genPsi (y, z) ≠ genPsi (z, y) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨e₀, 0, ?_⟩
  have h1 : genPsi (e₀, 0) = 1 := genPsi_eq_one_of_le (by simp [he₀])
  have h2 : genPsi (0, e₀) = 2⁻¹ := by simp [genPsi, he₀]
  rw [h1, h2]
  norm_num

private lemma genPsi_not_translation_invariant :
    ∃ y₁ z₁ y₂ z₂ : EuclideanSpace ℝ (Fin 2),
      y₁ - z₁ = y₂ - z₂ ∧ genPsi (y₁, z₁) ≠ genPsi (y₂, z₂) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨0, 0, e₀, e₀, by simp, ?_⟩
  have h1 : genPsi (0, 0) = 1 := genPsi_eq_one_of_le (by simp)
  have h2 : genPsi (e₀, e₀) = 3⁻¹ := by simp [genPsi, he₀]; norm_num
  rw [h1, h2]
  norm_num

private noncomputable def genStep (m : ℕ) : ℝ :=
  if m % 2 = 0 then 1 else (1 / 10) * (1 / 2) ^ (m / 2)

private noncomputable def genSeq (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, genStep m

private lemma genStep_pos (m : ℕ) : 0 < genStep m := by
  dsimp [genStep]; split_ifs <;> positivity

private lemma genSeq_succ_sub (m : ℕ) : genSeq (m + 1) - genSeq m = genStep m := by
  simp [genSeq, Finset.sum_range_succ]

private lemma genSeq_good_len (n : ℕ) : genSeq (2 * n + 1) - genSeq (2 * n) = 1 := by
  rw [genSeq_succ_sub]
  have hmod : (2 * n) % 2 = 0 := by omega
  simp [genStep, hmod]

private lemma genSeq_bad_len (n : ℕ) :
    genSeq (2 * n + 2) - genSeq (2 * n + 1) = (1 / 10) * (1 / 2) ^ n := by
  have heq : 2 * n + 2 = (2 * n + 1) + 1 := by omega
  rw [heq, genSeq_succ_sub]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [genStep, hmod, hdiv]

private lemma genSeq_isSwitching : IsSwitchingSeq genSeq := by
  have hmono : StrictMono genSeq :=
    strictMono_nat_of_lt_succ fun m ↦ by linarith [genStep_pos m, genSeq_succ_sub m]
  have heven_ge : ∀ k : ℕ, (k : ℝ) ≤ genSeq (2 * k) := by
    intro k
    induction k with
    | zero => simp [genSeq]
    | succ k ih =>
      have h1 := genSeq_good_len k
      have h2 := genSeq_bad_len k
      have hpos : (0 : ℝ) < (1 / 10) * (1 / 2) ^ k := by positivity
      have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [hidx]
      push_cast
      linarith
  refine isSwitchingSeq_iff.mpr ⟨by simp [genSeq], hmono, Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_ge B
  exact ⟨2 * K, fun m hm ↦ hK.trans ((heven_ge K).trans (hmono.monotone hm))⟩

private lemma exp_one_tenth_le_ten_ninths : Real.exp (1 / 10) ≤ 10 / 9 := by
  have h1 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10)) := by
    linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  have h2 : (9 / 10 : ℝ) * Real.exp (1 / 10) ≤ 1 := by
    calc (9 / 10 : ℝ) * Real.exp (1 / 10)
      _ ≤ Real.exp (-(1 / 10)) * Real.exp (1 / 10) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith

private lemma genSeq_bad_lt_log_two (n : ℕ) :
    genSeq (2 * n + 2) - genSeq (2 * n + 1) < Real.log 2 / influenceSupNorm genPsi := by
  rw [genSeq_bad_len, genPsi_supNorm, div_one]
  have hpow : ((1 / 2 : ℝ) ^ n) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hexp_lt : Real.exp (1 / 10) < 2 := by linarith [exp_one_tenth_le_ten_ninths]
  have hlog : (1 / 10 : ℝ) < Real.log 2 := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos (1 / 10)) hexp_lt
  nlinarith

private lemma genSeq_summable_bad :
    Summable fun p : ℕ ↦ genSeq (2 * p + 2) - genSeq (2 * p + 1) := by
  simp only [genSeq_bad_len]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 10)

private noncomputable def genX0 : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1 / 3, 0]
  | 1 => WithLp.toLp 2 ![-1 / 6, Real.sqrt 3 / 6]
  | 2 => WithLp.toLp 2 ![-1 / 6, -(Real.sqrt 3 / 6)]

private lemma genX0_sum_zero : (∑ j : Fin 3, genX0 j) = 0 := by
  rw [Fin.sum_univ_three]
  ext k
  fin_cases k
  · simp [genX0]; ring
  · simp [genX0]

private lemma genX0_norm (i : Fin 3) : ‖genX0 i‖ = 1 / 3 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two,
    ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  congr 1
  fin_cases i
  · simp only [genX0, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    norm_num
  · simp only [genX0, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [hsq3]
  · simp only [genX0, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [hsq3]

private lemma genX0_dist {i j : Fin 3} (hij : i ≠ j) :
    ‖genX0 i - genX0 j‖ = 1 / Real.sqrt 3 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_third : Real.sqrt (1 / 3) = 1 / Real.sqrt 3 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, ← hsqrt_third]
  congr 1
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp only [genX0, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [hsq3]
  · simp only [genX0, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [hsq3]
  · simp only [genX0, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [hsq3]
  · exact absurd rfl hij
  · simp only [genX0, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [hsq3]
  · simp only [genX0, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [hsq3]
  · simp only [genX0, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [hsq3]
  · exact absurd rfl hij

private lemma genX0_configMaxNorm : configMaxNorm genX0 = 1 / 3 := by
  refine le_antisymm ((configMaxNorm_le_iff (by norm_num)).mpr fun i ↦ (genX0_norm i).le) ?_
  simpa [genX0_norm 0] using norm_le_configMaxNorm genX0 0

private lemma genX0_configDiam : configDiam genX0 = 1 / Real.sqrt 3 := by
  have hpos : 0 ≤ 1 / Real.sqrt 3 := by positivity
  refine le_antisymm ?_ ?_
  · rw [configDiam_le_iff hpos]
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · exact (genX0_dist hij).le
  · simpa [genX0_dist (by decide : (0 : Fin 3) ≠ 1)] using norm_sub_le_configDiam genX0 0 1

private noncomputable def genInt (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, switchingWeight genSeq u

private lemma genInt_piece (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (genSeq n) (genSeq (n + 1))) :
    genInt s = genInt (genSeq n) + (-1 : ℝ) ^ n * (s - genSeq n) := by
  have ht := genSeq_isSwitching
  have h1 := intervalIntegrable_switchingWeight ht le_rfl (ht.nonneg n)
  have h2 := intervalIntegrable_switchingWeight ht (ht.nonneg n) ((ht.nonneg n).trans hs.1)
  dsimp [genInt]
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    integral_switchingWeight_subinterval ht le_rfl hs.1 hs.2]

private lemma genInt_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ genInt s := by
  have ht := genSeq_isSwitching
  have heven : ∀ k : ℕ, 0 ≤ genInt (genSeq (2 * k)) := by
    intro k
    induction k with
    | zero => simp [genInt, ht.zero]
    | succ k ih =>
      have h1 := genInt_piece (2 * k) ⟨(ht.strictMono (by omega)).le, le_rfl⟩
      have h2 := genInt_piece (2 * k + 1) ⟨(ht.strictMono (by omega)).le, le_rfl⟩
      have hp1 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      have hp2 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_add, hp1, pow_one, one_mul]
      rw [hp1, genSeq_good_len] at h1
      rw [hp2, genSeq_bad_len] at h2
      have hpow : ((1 / 2 : ℝ) ^ k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [hidx]
      linarith
  obtain ⟨k, hk_le, hs_lt⟩ := ht.exists_mem_Ico_even hs
  rcases le_or_gt s (genSeq (2 * k + 1)) with hgood | hbad
  · have h1 := genInt_piece (2 * k) ⟨hk_le, hgood⟩
    have hp1 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    rw [hp1, one_mul] at h1
    linarith [heven k]
  · have h0 := genInt_piece (2 * k) ⟨(ht.strictMono (by omega)).le, le_rfl⟩
    have h1 := genInt_piece (2 * k + 1) ⟨hbad.le, hs_lt.le⟩
    have hp0 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    have hp1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_add, hp0, pow_one, one_mul]
    rw [hp0, genSeq_good_len, one_mul] at h0
    rw [hp1] at h1
    have hbad_len := genSeq_bad_len k
    have hpow : ((1 / 2 : ℝ) ^ k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [heven k]

private noncomputable def genX (i : Fin 3) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.exp (-(3 / 2) * genInt s) • genX0 i

private lemma genX_isHKSolution : IsHKSolution genSeq genPsi genX0 genX := by
  have ht := genSeq_isSwitching
  rw [isHKSolution_iff]
  intro i
  refine ⟨?_, by simp [genX, genInt], fun n s hs ↦ ?_⟩
  · exact (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_integral_switchingWeight ht le_rfl))).smul
        continuousOn_const
  · have hs_nn : 0 ≤ s := (ht.nonneg n).trans hs.1.le
    have hInt_deriv : HasDerivAt genInt (switchingWeight genSeq s) s :=
      hasDerivAt_integral_switchingWeight ht le_rfl hs
    have hx_deriv : HasDerivAt (genX i)
        ((Real.exp (-(3 / 2) * genInt s) * (-(3 / 2) * switchingWeight genSeq s)) • genX0 i) s :=
      ((hInt_deriv.const_mul (-(3 / 2))).exp).smul_const (genX0 i)
    refine hx_deriv.congr_deriv ?_
    have hexp_le : Real.exp (-(3 / 2) * genInt s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [genInt_nonneg hs_nn])
    have hnorm_le : ∀ k : Fin 3, ‖genX k s‖ ≤ 1 / 3 := fun k ↦ by
      rw [genX, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), genX0_norm k]
      linarith
    have hpsi_one : ∀ j : Fin 3, genPsi (genX i s, genX j s) = 1 := fun j ↦
      genPsi_eq_one_of_le (by linarith [hnorm_le i, hnorm_le j])
    have hsum_x : ∑ j ∈ Finset.univ.erase i, (genX j s - genX i s) = (-3 : ℝ) • genX i s := by
      have hadd := Finset.add_sum_erase Finset.univ (fun j ↦ genX j s - genX i s)
        (Finset.mem_univ i)
      rw [sub_self, zero_add] at hadd
      rw [hadd, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin]
      have hsum_zero : (∑ k : Fin 3, genX k s) = 0 := by
        simp only [genX, ← Finset.smul_sum, genX0_sum_zero, smul_zero]
      rw [hsum_zero, zero_sub, ← Nat.cast_smul_eq_nsmul ℝ, ← neg_smul]
      norm_num
    rw [hkRHS_apply]
    have hcongr : ∑ j ∈ Finset.univ.erase i,
        (switchingWeight genSeq s * hkRate genPsi genX i j s) • (genX j s - genX i s) =
        (switchingWeight genSeq s * (1 / 2)) •
          ∑ j ∈ Finset.univ.erase i, (genX j s - genX i s) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hkRate_apply, hpsi_one j]
      congr 1
      norm_num
    rw [hcongr, hsum_x, smul_smul]
    dsimp [genX]
    rw [smul_smul]
    congr 1
    ring

private lemma gen_lub_lt_one :
    ∃ c : ℝ, IsLUB (Set.range fun n : ℕ ↦
      badGrowthFactor (influenceSupNorm genPsi) genSeq n *
        hkContractionFactor (influenceSupNorm genPsi)
          (hkPsiMin genPsi (hkRadiusBound (influenceSupNorm genPsi) genSeq genX0))
          genSeq n) c ∧ c < 1 := by
  have ht := genSeq_isSwitching
  have hK1 : influenceSupNorm genPsi = 1 := genPsi_supNorm
  have hbgf_le : ∀ p : ℕ, badGrowthFactor 1 genSeq p ≤ 5 / 4 := fun p ↦ by
    set δ : ℝ := (1 / 10) * (1 / 2) ^ p
    have hpow : ((1 / 2 : ℝ) ^ p) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hexp_le : Real.exp δ ≤ 10 / 9 :=
      (Real.exp_le_exp.mpr (by dsimp [δ]; linarith)).trans exp_one_tenth_le_ten_ninths
    have hden_pos : 0 < 2 - Real.exp δ := by linarith
    rw [badGrowthFactor_def, one_mul, genSeq_bad_len, div_le_iff₀ hden_pos]
    linarith
  have htsum_bad : (∑' p : ℕ, (genSeq (2 * p + 2) - genSeq (2 * p + 1))) = 1 / 5 := by
    simp only [genSeq_bad_len, tsum_mul_left, tsum_geometric_two]
    norm_num
  have hexp_fifth_le : Real.exp (1 / 5) ≤ 5 / 4 := by
    have h1 : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5)) := by
      linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
    have h2 : (4 / 5 : ℝ) * Real.exp (1 / 5) ≤ 1 := by
      calc (4 / 5 : ℝ) * Real.exp (1 / 5)
        _ ≤ Real.exp (-(1 / 5)) * Real.exp (1 / 5) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  have hM0_le : hkRadiusBound 1 genSeq genX0 ≤ 5 / 12 := by
    rw [hkRadiusBound_def, ← configMaxNorm_def, one_mul, htsum_bad, genX0_configMaxNorm]
    linarith
  set ψ₀ := hkPsiMin genPsi (hkRadiusBound 1 genSeq genX0)
  have hψ₀_ge : 1 / 2 ≤ ψ₀ := by
    dsimp only [ψ₀]
    rw [hkPsiMin_def]
    refine le_csInf ⟨genPsi (0, 0), (0, 0), ⟨by simp, by simp⟩, rfl⟩ ?_
    rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
    have hmax : max 1 (‖p.1‖ + 2 * ‖p.2‖) ≤ 2 := max_le (by norm_num) (by linarith)
    simpa [genPsi] using inv_anti₀ (zero_lt_one.trans_le (le_max_left 1 _)) hmax
  have hexp_neg_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp_neg_one_ge : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ Real.exp (-(1 / 2)) * Real.exp (-(1 / 2)) :=
          mul_le_mul hexp_neg_half hexp_neg_half (by norm_num) (Real.exp_nonneg _)
      _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  have hexp_neg_one_le : Real.exp (-1) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hprod : (2 : ℝ) * Real.exp (-1) ≤ 1 := by
      calc (2 : ℝ) * Real.exp (-1)
        _ ≤ Real.exp 1 * Real.exp (-1) := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have hcf_le : ∀ n : ℕ, hkContractionFactor 1 ψ₀ genSeq n ≤ 3 / 4 := fun n ↦ by
    rw [hkContractionFactor_def, genSeq_good_len, show (-1 : ℝ) * 1 = -1 by ring, div_one]
    refine max_le (by linarith) ?_
    have h1 : (1 / 4 : ℝ) ≤ ψ₀ * (1 - Real.exp (-1)) := by nlinarith
    linarith
  let f : ℕ → ℝ := fun n ↦
    badGrowthFactor (influenceSupNorm genPsi) genSeq n *
      hkContractionFactor (influenceSupNorm genPsi)
        (hkPsiMin genPsi (hkRadiusBound (influenceSupNorm genPsi) genSeq genX0)) genSeq n
  have hf_le : ∀ n : ℕ, f n ≤ 15 / 16 := fun n ↦ by
    dsimp [f]
    rw [hK1]
    have hc_nn : 0 ≤ hkContractionFactor 1 ψ₀ genSeq n := by
      rw [hkContractionFactor_def, genSeq_good_len, show (-1 : ℝ) * 1 = -1 by ring]
      exact (by linarith : (0 : ℝ) ≤ 1 - Real.exp (-1)).trans (le_max_left _ _)
    calc badGrowthFactor 1 genSeq n * hkContractionFactor 1 ψ₀ genSeq n
      _ ≤ (5 / 4) * (3 / 4) := mul_le_mul (hbgf_le n) (hcf_le n) hc_nn (by norm_num)
      _ = 15 / 16 := by norm_num
  have hbdd_f : BddAbove (Set.range f) := ⟨15 / 16, by rintro _ ⟨n, rfl⟩; exact hf_le n⟩
  have hne_f : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
  refine ⟨sSup (Set.range f), isLUB_csSup hne_f hbdd_f, ?_⟩
  exact (csSup_le hne_f (by rintro _ ⟨n, rfl⟩; exact hf_le n)).trans_lt (by norm_num)

/-- **Intended-domain non-vacuity of the general Hegselmann--Krause consensus theorems**: there
exist an admissible switching sequence `t`, a positive continuous bounded influence kernel
`ψ : ℝ² × ℝ² → ℝ` that is genuinely asymmetric (`ψ(y, z) ≠ ψ(z, y)`) and non-translation-invariant,
a planar three-agent equilateral-triangle initial configuration `x₀` centered at the origin with
`‖x₀ i‖ = 1 / 3`, a global solution `x` with positive initial diameter `0 < ensembleDiam x 0`, and
a cycle contraction supremum `c < 1` simultaneously satisfying every hypothesis and conclusion of
both `hk_converges_to_consensus` and `hk_exponential_consensus`. -/
theorem hk_main_theorems_nonvacuous :
    ∃ (t : ℕ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (x : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      (∀ p, 0 < ψ p) ∧
      Bornology.IsBounded (Set.range ψ) ∧
      Continuous ψ ∧
      influenceSupNorm ψ = 1 ∧
      (∃ y z, ψ (y, z) ≠ ψ (z, y)) ∧
      (∃ y₁ z₁ y₂ z₂, y₁ - z₁ = y₂ - z₂ ∧ ψ (y₁, z₁) ≠ ψ (y₂, z₂)) ∧
      IsSwitchingSeq t ∧
      (∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ) ∧
      Summable (fun p : ℕ ↦ t (2 * p + 2) - t (2 * p + 1)) ∧
      Summable (fun p : ℕ ↦ Real.log (badGrowthFactor (influenceSupNorm ψ) t p)) ∧
      IsLUB (Set.range fun n : ℕ ↦
        badGrowthFactor (influenceSupNorm ψ) t n *
          hkContractionFactor (influenceSupNorm ψ)
            (hkPsiMin ψ (hkRadiusBound (influenceSupNorm ψ) t x₀)) t n) c ∧
      c < 1 ∧
      Filter.Tendsto (fun n : ℕ ↦ ∑ p ∈ Finset.range n,
        Real.log (hkContractionFactor (influenceSupNorm ψ)
          (hkPsiMin ψ (hkRadiusBound (influenceSupNorm ψ) t x₀)) t p))
        Filter.atTop Filter.atBot ∧
      IsHKSolution t ψ x₀ x ∧
      (∀ i : Fin 3, ‖x₀ i‖ = 1 / 3) ∧
      (∀ i j : Fin 3, i ≠ j → ‖x₀ i - x₀ j‖ = 1 / Real.sqrt 3) ∧
      0 < ensembleDiam x 0 ∧
      ConvergesToConsensus x ∧
      (∃ γ > 0, ∃ T > 0, ∀ s ≥ 0, ensembleDiam x s ≤
        Real.exp (-γ * (s - Real.log 2 / influenceSupNorm ψ - T)) * ensembleDiam x 0) := by
  obtain ⟨c, hlub, hc⟩ := gen_lub_lt_one
  have ht := genSeq_isSwitching
  have hK : 0 < influenceSupNorm genPsi :=
    influenceSupNorm_pos genPsi_pos genPsi_isBounded
  have hsum1 : Summable fun p : ℕ ↦
      Real.log (badGrowthFactor (influenceSupNorm genPsi) genSeq p) :=
    summable_log_badGrowthFactor_of_summable_bad hK ht genSeq_summable_bad
  have hsum2 := tendsto_sum_log_hkContractionFactor_of_lub_lt_one hK ht
    genSeq_bad_lt_log_two hlub hc
  have hsol := genX_isHKSolution
  have hd0 : 0 < ensembleDiam genX 0 := by
    have hx0_eq : (fun i ↦ genX i 0) = genX0 := funext fun i ↦ (isHKSolution_iff.mp hsol i).2.1
    rw [← configDiam_apply_eq, hx0_eq, genX0_configDiam]
    positivity
  have hN : (2 : ℕ) ≤ 3 := by decide
  have hcons := hk_converges_to_consensus hN genPsi_pos genPsi_isBounded genPsi_continuous ht
    genSeq_bad_lt_log_two hsum1 hsum2 hsol
  obtain ⟨γ, hγ, T, hT, hexp⟩ := hk_exponential_consensus hN genPsi_pos genPsi_isBounded
    genPsi_continuous ht genSeq_bad_lt_log_two genSeq_summable_bad hlub hc
  exact ⟨genSeq, genPsi, genX0, genX, c, genPsi_pos, genPsi_isBounded, genPsi_continuous,
    genPsi_supNorm, genPsi_asymmetric, genPsi_not_translation_invariant, ht, genSeq_bad_lt_log_two,
    genSeq_summable_bad, hsum1, hlub, hc, hsum2, hsol, genX0_norm,
    fun _ _ hij ↦ genX0_dist hij, hd0, hcons, γ, hγ, T, hT, hexp genX hsol⟩

end Papers.arxiv_2311_13238
