module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Chico Vazquez, Andrew J. Horning,
   "The limiting distribution of a random variable transformed by Chebyshev Polynomials",
   arXiv:2310.17039, https://arxiv.org/abs/2310.17039. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17039.ChebyshevLaw
public import Papers.arxiv_2310_17039.InvariantMeasure
public import Papers.arxiv_2310_17039.ModeExpansion
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import PaperLib.Probability.Distributions.Scheffe
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Arcsine.Basic

/-!
# Limiting Arcsine Distribution and Quadratic Convergence Rate of `T_k(X)`

This module establishes the main convergence theorem (`\label{eq:cheb_series}`, Section 3,
lines 86–97) and the quadratic asymptotic error bound (`\mathcal{O}(1/k^2)`, Section 3.1,
lines 122–132) of Javier Chico Vázquez and Andrew J. Horning, *The limiting distribution of a
random variable transformed by Chebyshev Polynomials* (`arXiv:2310.17039`).

## Main declarations

- `Papers.«arxiv-2310.17039».tendsto_chebyshevSumEven`: convergence $S_{2m}(z) \to \frac{1}{\pi}$
  as $m \to \infty$ for every $z \in (-1, 1)$ (Section 5, lines 191–227).
- `Papers.«arxiv-2310.17039».tendsto_chebyshevSum`: convergence $S_k(z) \to \frac{1}{\pi}$ across
  all $k \to \infty$ (both even and odd degrees) for every $z \in (-1, 1)$.
- `Papers.«arxiv-2310.17039».tendsto_chebyshevTransformedPDFReal`: pointwise convergence of the
  density $f_k(z) \to \mathrm{equilibriumArcsineDensity}(z)$ for all $z \in \mathbb{R}$.
- `Papers.«arxiv-2310.17039».tendsto_probabilityMeasure_chebyshevT`: weak convergence of the
  pushforward laws $\mathbb{P}_{T_k(X)}$ to `ProbabilityTheory.equilibriumArcsineProbMeasure`
  via Scheffé's theorem.
- `Papers.«arxiv-2310.17039».tendstoInDistribution_chebyshevT`: main theorem
  (`\label{eq:cheb_series}`) that $T_k(X)$ converges in distribution to a random variable $\Gamma$
  with law `ProbabilityTheory.equilibriumArcsineMeasure`.
- `Papers.«arxiv-2310.17039».tendstoInDistribution_chebyshevT_shifted_beta`: specialization to
  $\Gamma = 2Y - 1$ for $Y \sim \mathrm{Beta}(1/2, 1/2)$ (Section 3, line 96).
- `Papers.«arxiv-2310.17039».asymptotic_chebyshevSumEven`: quadratic asymptotic rate
  $S_{2m}(z) - \frac{1}{\pi} = \mathcal{O}((2m)^{-2})$ under summable second Chebyshev moments
  (Section 3.1, lines 122–132).

## Source correspondence

- `main.tex`, Section 3 (lines 86–97), Section 3.1
  (lines 122–132), and Section 5 (lines 191–227).
-/

namespace Papers.arxiv_2310_17039

open MeasureTheory ProbabilityTheory Polynomial.Chebyshev Real Set Filter Asymptotics
open scoped ENNReal Topology

public section

private lemma abs_chebyshevLimitCoeff_le_two (l : ℕ) :
    |if l = 1 then (0 : ℝ) else ((-1 : ℝ) ^ l + 1) / (1 - (l : ℝ) ^ 2)| ≤ 2 := by
  rcases eq_or_ne l 0 with rfl | hl0
  · norm_num
  · rcases eq_or_ne l 1 with rfl | hl1
    · norm_num
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl1)]
      have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 2 ≤ l)
      have hnum : |(-1 : ℝ) ^ l + 1| ≤ 2 := by
        calc
          |(-1 : ℝ) ^ l + 1| ≤ |(-1 : ℝ) ^ l| + |(1 : ℝ)| := abs_add_le _ _
          _ = 2 := by norm_num
      have hden_pos : (1 : ℝ) ≤ (l : ℝ) ^ 2 - 1 := by nlinarith
      have habs_den : |1 - (l : ℝ) ^ 2| = (l : ℝ) ^ 2 - 1 := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [abs_div, habs_den]
      calc
        |(-1 : ℝ) ^ l + 1| / ((l : ℝ) ^ 2 - 1) ≤ 2 / 1 :=
          div_le_div₀ (by norm_num) hnum zero_lt_one hden_pos
        _ = 2 := div_one 2

/-- Convergence of the even-degree branch sum `S_{2m}(z) → 1 / π` as `m → ∞` for every
`z ∈ (-1, 1)` (Section 5, lines 191–227 of `arXiv:2310.17039`). -/
theorem tendsto_chebyshevSumEven {fX : ℝ → ℝ} {μ : ℕ → ℝ}
    (hsum : Summable μ)
    (hf_series : ∀ x ∈ Icc (-1 : ℝ) 1, fX x = ∑' l : ℕ, μ l * (T ℝ l).eval x)
    (hf_int : ∫ x in (-1 : ℝ)..1, fX x = 1)
    {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun m : ℕ ↦ chebyshevSumEven fX m z) atTop (𝓝 (1 / Real.pi)) := by
  let c : ℕ → ℝ := fun l ↦
    (1 / Real.pi) * (if l = 1 then 0 else ((-1 : ℝ) ^ l + 1) / (1 - (l : ℝ) ^ 2))
  have hlim_tsum : Tendsto (fun m : ℕ ↦ ∑' l : ℕ, μ l * chebyshevModeSum m l z)
      atTop (𝓝 (∑' l : ℕ, μ l * c l)) := by
    refine tendsto_tsum_of_dominated_convergence hsum.norm
      (fun l ↦ (tendsto_chebyshevModeSum l z).const_mul (μ l)) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm l
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_chebyshevModeSum_le_one hm l z)
  have hcongr : (fun m : ℕ ↦ ∑' l : ℕ, μ l * chebyshevModeSum m l z) =ᶠ[atTop]
      fun m : ℕ ↦ chebyshevSumEven fX m z := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (chebyshevSumEven_eq_tsum_modeSum hsum hf_series hm hz).symm
  have htsum_val : ∑' l : ℕ, μ l * c l = 1 / Real.pi := by
    let d : ℕ → ℝ := fun l ↦
      μ l * (if l = 1 then 0 else ((-1 : ℝ) ^ l + 1) / (1 - (l : ℝ) ^ 2))
    have hrew : (fun l : ℕ ↦ μ l * c l) = fun l : ℕ ↦ (1 / Real.pi) * d l := by
      ext l; dsimp [c, d]; ring
    rw [hrew, tsum_mul_left]
    have hsumm_d : Summable d := by
      refine Summable.of_norm_bounded (g := fun l ↦ 2 * ‖μ l‖) (hsum.norm.mul_left 2) fun l ↦ ?_
      dsimp [d]
      rw [abs_mul, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (abs_chebyshevLimitCoeff_le_two l) (abs_nonneg _)
    rw [← hsumm_d.sum_add_tsum_nat_add 2]
    simp only [d, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, ne_eq,
      zero_ne_one, not_false_eq_true, ↓reduceIte, pow_zero, one_add_one_eq_two, zero_pow,
      two_ne_zero, sub_zero, div_one, mul_zero, add_zero]
    have htail : (∑' l : ℕ, μ (l + 2) *
        (if l + 2 = 1 then 0 else ((-1 : ℝ) ^ (l + 2) + 1) / (1 - ((l + 2 : ℕ) : ℝ) ^ 2))) =
        ∑' l : ℕ, μ (l + 2) * (((-1 : ℝ) ^ (l + 2) + 1) / (1 - ((l + 2 : ℕ) : ℝ) ^ 2)) := by
      refine tsum_congr fun l ↦ ?_
      have hne : l + 2 ≠ 1 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    rw [htail, mul_comm (μ 0) 2, chebyshevNormalization_constraint hsum hf_series hf_int, mul_one]
  rw [← htsum_val]
  exact Tendsto.congr' hcongr hlim_tsum

private lemma continuousOn_and_bounded_of_chebyshevSeries {fX : ℝ → ℝ} {μ : ℕ → ℝ}
    (hsum : Summable μ)
    (hf_series : ∀ x ∈ Icc (-1 : ℝ) 1, fX x = ∑' l : ℕ, μ l * (T ℝ l).eval x) :
    ContinuousOn fX (Icc (-1 : ℝ) 1) ∧ ∀ x ∈ Icc (-1 : ℝ) 1, |fX x| ≤ ∑' l : ℕ, ‖μ l‖ := by
  have hcont_tsum : ContinuousOn (fun x : ℝ ↦ ∑' l : ℕ, μ l * (T ℝ l).eval x) (Icc (-1 : ℝ) 1) := by
    refine continuousOn_tsum
      (fun l ↦ (continuous_const.mul (T ℝ l).continuous).continuousOn) hsum.norm fun l x hx ↦ ?_
    rw [norm_mul, Real.norm_eq_abs, chebyshevT_eq_cos_arccos l hx]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  refine ⟨hcont_tsum.congr hf_series, fun x hx ↦ ?_⟩
  rw [hf_series x hx, ← Real.norm_eq_abs]
  have hsumm_x : Summable (fun l : ℕ ↦ ‖μ l * (T ℝ l).eval x‖) := by
    refine Summable.of_norm_bounded (g := fun l ↦ ‖μ l‖) hsum.norm fun l ↦ ?_
    rw [norm_norm, norm_mul, Real.norm_eq_abs, chebyshevT_eq_cos_arccos l hx]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  refine (norm_tsum_le_tsum_norm hsumm_x).trans
    (hsumm_x.tsum_le_tsum (fun l ↦ ?_) hsum.norm)
  rw [norm_mul, Real.norm_eq_abs, chebyshevT_eq_cos_arccos l hx]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private lemma tendsto_chebyshevSum_odd_sub_even {fX : ℝ → ℝ} {μ : ℕ → ℝ}
    (hsum : Summable μ)
    (hf_series : ∀ x ∈ Icc (-1 : ℝ) 1, fX x = ∑' l : ℕ, μ l * (T ℝ l).eval x)
    {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun m : ℕ ↦ chebyshevSum fX (2 * m + 1) z - chebyshevSumEven fX m z)
      atTop (𝓝 0) := by
  obtain ⟨hf_cont, hf_bound⟩ := continuousOn_and_bounded_of_chebyshevSeries hsum hf_series
  have hβ0 : 0 < Real.arccos z := Real.arccos_pos.mpr hz.2
  have hβpi : Real.arccos z < Real.pi := Real.arccos_lt_pi.mpr hz.1
  let B : ℝ := (∑' l : ℕ, ‖μ l‖) + 1
  have hB_pos : 0 < B := by
    have : 0 ≤ ∑' l : ℕ, ‖μ l‖ := tsum_nonneg fun _ ↦ norm_nonneg _
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf_cont) (ε / 4) (by positivity)
  let C : ℝ := B * Real.pi + 3 * B
  have hC_pos : 0 < C := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (Real.pi / δ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (C / (ε / 2))
  refine ⟨max (max N₁ N₂) 1, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hmN₁ : N₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hmN₂ : N₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hpi_lt_δ : Real.pi / (2 * (m : ℝ) + 1) < δ := by
    have h1 : Real.pi / δ < (m : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast hmN₁)
    have h2 : Real.pi < (m : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp h1
    exact (div_lt_iff₀ h2m1_pos).mpr (by nlinarith)
  have hC_lt_ε : C / (2 * (m : ℝ) + 1) < ε / 2 := by
    have h1 : C / (ε / 2) < (m : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hmN₂)
    have h2 : C < (m : ℝ) * (ε / 2) := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp h1
    exact (div_lt_iff₀ h2m1_pos).mpr (by nlinarith)
  have hcos_mem : ∀ θ : ℝ, Real.cos θ ∈ Icc (-1 : ℝ) 1 :=
    fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hdiff_pair : ∀ (a : ℝ) (ha0 : 0 < a) (hapi : a ≤ 2 * Real.pi * (m : ℝ)),
      |scaledArccosDensity fX (2 * m + 1) a - scaledArccosDensity fX (2 * m) a| ≤
        (1 / (2 * (m : ℝ))) * (ε / 4 + B * (Real.pi / (2 * (m : ℝ) + 1))) +
          2 * B / ((2 * (m : ℝ)) * (2 * (m : ℝ) + 1)) := by
    intro a ha0 hapi
    have ha_mem1 : a ∈ Ioo 0 (((2 * m + 1 : ℕ) : ℝ) * Real.pi) := by
      refine ⟨ha0, ?_⟩
      push_cast; nlinarith [Real.pi_pos]
    have hc1 : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
    have hc2 : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    rcases lt_or_eq_of_le hapi with hapi_lt | rfl
    · have ha_mem2 : a ∈ Ioo 0 (((2 * m : ℕ) : ℝ) * Real.pi) := by
        refine ⟨ha0, ?_⟩
        push_cast; linarith
      rw [scaledArccosDensity_of_mem_Ioo ha_mem1, scaledArccosDensity_of_mem_Ioo ha_mem2, hc1, hc2]
      set θ' := a / (2 * (m : ℝ) + 1)
      set θ := a / (2 * (m : ℝ))
      have hθ_dist : |θ' - θ| ≤ Real.pi / (2 * (m : ℝ) + 1) := by
        have hrew : θ' - θ = -a / ((2 * (m : ℝ)) * (2 * (m : ℝ) + 1)) := by
          dsimp [θ', θ]; field_simp; ring
        rw [hrew, abs_div, abs_neg, abs_of_pos ha0,
          abs_of_pos (by positivity : 0 < (2 * (m : ℝ)) * (2 * (m : ℝ) + 1))]
        calc
          a / ((2 * (m : ℝ)) * (2 * (m : ℝ) + 1)) ≤
              (2 * Real.pi * (m : ℝ)) / ((2 * (m : ℝ)) * (2 * (m : ℝ) + 1)) :=
            div_le_div_of_nonneg_right hapi (by positivity)
          _ = Real.pi / (2 * (m : ℝ) + 1) := by field_simp
      have hcos_dist : dist (Real.cos θ') (Real.cos θ) < δ := by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt ((Real.abs_cos_sub_cos_le θ' θ).trans hθ_dist) hpi_lt_δ
      have hf_diff : |fX (Real.cos θ') - fX (Real.cos θ)| < ε / 4 := by
        rw [← Real.dist_eq]
        exact huc (Real.cos θ') (hcos_mem θ') (Real.cos θ) (hcos_mem θ) hcos_dist
      have hsin_diff : |Real.sin θ' - Real.sin θ| ≤ Real.pi / (2 * (m : ℝ) + 1) :=
        (Real.abs_sin_sub_sin_le θ' θ).trans hθ_dist
      have hf'_le : |fX (Real.cos θ')| ≤ B :=
        le_trans (hf_bound _ (hcos_mem θ')) (by dsimp [B]; linarith)
      have hf_le : |fX (Real.cos θ)| ≤ B :=
        le_trans (hf_bound _ (hcos_mem θ)) (by dsimp [B]; linarith)
      have hprod_diff : |fX (Real.cos θ') * Real.sin θ' - fX (Real.cos θ) * Real.sin θ| ≤
          ε / 4 + B * (Real.pi / (2 * (m : ℝ) + 1)) := by
        have hsplit : fX (Real.cos θ') * Real.sin θ' - fX (Real.cos θ) * Real.sin θ =
            (fX (Real.cos θ') - fX (Real.cos θ)) * Real.sin θ' +
              fX (Real.cos θ) * (Real.sin θ' - Real.sin θ) := by ring
        rw [hsplit]
        calc
          _ ≤ |(fX (Real.cos θ') - fX (Real.cos θ)) * Real.sin θ'| +
                |fX (Real.cos θ) * (Real.sin θ' - Real.sin θ)| := abs_add_le _ _
          _ = |fX (Real.cos θ') - fX (Real.cos θ)| * |Real.sin θ'| +
                |fX (Real.cos θ)| * |Real.sin θ' - Real.sin θ| := by rw [abs_mul, abs_mul]
          _ ≤ (ε / 4) * 1 + B * (Real.pi / (2 * (m : ℝ) + 1)) := by
            gcongr
            · exact Real.abs_sin_le_one _
          _ = ε / 4 + B * (Real.pi / (2 * (m : ℝ) + 1)) := by ring
      have hsplit2 :
          1 / (2 * (m : ℝ) + 1) * fX (Real.cos θ') * Real.sin θ' -
            1 / (2 * (m : ℝ)) * fX (Real.cos θ) * Real.sin θ =
          (1 / (2 * (m : ℝ))) * (fX (Real.cos θ') * Real.sin θ' - fX (Real.cos θ) * Real.sin θ) -
            (1 / ((2 * (m : ℝ)) * (2 * (m : ℝ) + 1))) * (fX (Real.cos θ') * Real.sin θ') := by
        field_simp; ring
      rw [hsplit2]
      calc
        _ ≤ |(1 / (2 * (m : ℝ))) *
              (fX (Real.cos θ') * Real.sin θ' - fX (Real.cos θ) * Real.sin θ)| +
            |(1 / ((2 * (m : ℝ)) * (2 * (m : ℝ) + 1))) *
              (fX (Real.cos θ') * Real.sin θ')| :=
            abs_sub _ _
        _ = (1 / (2 * (m : ℝ))) * |fX (Real.cos θ') * Real.sin θ' - fX (Real.cos θ) * Real.sin θ| +
              (1 / ((2 * (m : ℝ)) * (2 * (m : ℝ) + 1))) * |fX (Real.cos θ')| * |Real.sin θ'| := by
            rw [abs_mul, abs_mul, abs_mul,
              abs_of_pos (by positivity : 0 < 1 / (2 * (m : ℝ))),
              abs_of_pos (by positivity : 0 < 1 / ((2 * (m : ℝ)) * (2 * (m : ℝ) + 1)))]
            ring
        _ ≤ (1 / (2 * (m : ℝ))) * (ε / 4 + B * (Real.pi / (2 * (m : ℝ) + 1))) +
              (1 / ((2 * (m : ℝ)) * (2 * (m : ℝ) + 1))) * B * 1 := by
            gcongr
            exact Real.abs_sin_le_one _
        _ = (1 / (2 * (m : ℝ))) * (ε / 4 + B * (Real.pi / (2 * (m : ℝ) + 1))) +
              B / ((2 * (m : ℝ)) * (2 * (m : ℝ) + 1)) := by ring
        _ ≤ (1 / (2 * (m : ℝ))) * (ε / 4 + B * (Real.pi / (2 * (m : ℝ) + 1))) +
              2 * B / ((2 * (m : ℝ)) * (2 * (m : ℝ) + 1)) := by
            gcongr
            linarith
    · have hnot_mem2 : ¬ (2 * Real.pi * (m : ℝ) ∈ Ioo 0 (((2 * m : ℕ) : ℝ) * Real.pi)) := by
        rw [hc2]; rintro ⟨_, hlt⟩; linarith
      rw [scaledArccosDensity_of_mem_Ioo ha_mem1, scaledArccosDensity_of_notMem_Ioo hnot_mem2, hc1,
        sub_zero]
      have hsin_eq : Real.sin (2 * Real.pi * (m : ℝ) / (2 * (m : ℝ) + 1)) =
          Real.sin (Real.pi / (2 * (m : ℝ) + 1)) := by
        have harg : 2 * Real.pi * (m : ℝ) / (2 * (m : ℝ) + 1) =
            Real.pi - Real.pi / (2 * (m : ℝ) + 1) := by field_simp; ring
        rw [harg, Real.sin_pi_sub]
      rw [hsin_eq, abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < 1 / (2 * (m : ℝ) + 1))]
      have hf'_le : |fX (Real.cos (2 * Real.pi * (m : ℝ) / (2 * (m : ℝ) + 1)))| ≤ B :=
        le_trans (hf_bound _ (hcos_mem _)) (by dsimp [B]; linarith)
      have hsin_le : |Real.sin (Real.pi / (2 * (m : ℝ) + 1))| ≤ Real.pi / (2 * (m : ℝ) + 1) :=
        le_trans (Real.abs_sin_le_abs) (le_of_eq (abs_of_pos (by positivity)))
      calc
        1 / (2 * (m : ℝ) + 1) * |fX _| * |Real.sin _| ≤
            1 / (2 * (m : ℝ) + 1) * B * (Real.pi / (2 * (m : ℝ) + 1)) := by gcongr
        _ ≤ (1 / (2 * (m : ℝ))) * (ε / 4 + B * (Real.pi / (2 * (m : ℝ) + 1))) +
              2 * B / ((2 * (m : ℝ)) * (2 * (m : ℝ) + 1)) := by
          have h1 : 1 / (2 * (m : ℝ) + 1) ≤ 1 / (2 * (m : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          have h2 : 0 ≤ B * (Real.pi / (2 * (m : ℝ) + 1)) := by positivity
          have h3 : 1 / (2 * (m : ℝ) + 1) * B * (Real.pi / (2 * (m : ℝ) + 1)) ≤
              (1 / (2 * (m : ℝ))) * (B * (Real.pi / (2 * (m : ℝ) + 1))) := by
            nlinarith
          have h4 : 0 ≤ (1 / (2 * (m : ℝ))) * (ε / 4) := by positivity
          have h5 : 0 ≤ 2 * B / ((2 * (m : ℝ)) * (2 * (m : ℝ) + 1)) := by positivity
          linarith
  have hodd_formula : chebyshevSum fX (2 * m + 1) z =
      (∑ j ∈ Finset.Icc (1 : ℕ) m,
        (scaledArccosDensity fX (2 * m + 1) (2 * Real.pi * (j : ℝ) - Real.arccos z) +
          scaledArccosDensity fX (2 * m + 1) (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z))) +
        scaledArccosDensity fX (2 * m + 1) (2 * Real.pi * (m : ℝ) + Real.arccos z) := by
    have hnot_even : ¬ Even (2 * m + 1) := by
      rintro ⟨r, hr⟩
      omega
    have hdiv : (2 * m + 1) / 2 = m := by
      have : 2 * m + 1 = 1 + 2 * m := by ring
      rw [this, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
      norm_num
    rw [chebyshevSum_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_even), hdiv]
  have htail_bound : |scaledArccosDensity fX (2 * m + 1) (2 * Real.pi * (m : ℝ) + Real.arccos z)| ≤
      B / (2 * (m : ℝ) + 1) := by
    have hmem : 2 * Real.pi * (m : ℝ) + Real.arccos z ∈
        Ioo 0 (((2 * m + 1 : ℕ) : ℝ) * Real.pi) := by
      refine ⟨by positivity, ?_⟩
      push_cast; nlinarith [Real.pi_pos]
    rw [scaledArccosDensity_of_mem_Ioo hmem]
    have hc1 : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
    rw [hc1, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * (m : ℝ) + 1))]
    calc
      1 / (2 * (m : ℝ) + 1) *
          |fX (Real.cos ((2 * Real.pi * (m : ℝ) + Real.arccos z) / (2 * (m : ℝ) + 1)))| *
          |Real.sin ((2 * Real.pi * (m : ℝ) + Real.arccos z) / (2 * (m : ℝ) + 1))| ≤
          1 / (2 * (m : ℝ) + 1) * B * 1 := by
        gcongr
        · exact le_trans (hf_bound _ (hcos_mem _)) (by dsimp [B]; linarith)
        · exact Real.abs_sin_le_one _
      _ = B / (2 * (m : ℝ) + 1) := by ring
  rw [Real.dist_eq, sub_zero, hodd_formula, chebyshevSumEven_def]
  have hrew_sub :
      (∑ j ∈ Finset.Icc (1 : ℕ) m,
        (scaledArccosDensity fX (2 * m + 1) (2 * Real.pi * (j : ℝ) - Real.arccos z) +
          scaledArccosDensity fX (2 * m + 1) (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z))) +
        scaledArccosDensity fX (2 * m + 1) (2 * Real.pi * (m : ℝ) + Real.arccos z) -
      ∑ j ∈ Finset.Icc (1 : ℕ) m,
        (scaledArccosDensity fX (2 * m) (2 * Real.pi * (j : ℝ) - Real.arccos z) +
          scaledArccosDensity fX (2 * m) (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z)) =
      (∑ j ∈ Finset.Icc (1 : ℕ) m,
        ((scaledArccosDensity fX (2 * m + 1) (2 * Real.pi * (j : ℝ) - Real.arccos z) -
            scaledArccosDensity fX (2 * m) (2 * Real.pi * (j : ℝ) - Real.arccos z)) +
          (scaledArccosDensity fX (2 * m + 1) (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z) -
            scaledArccosDensity fX (2 * m) (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z)))) +
        scaledArccosDensity fX (2 * m + 1) (2 * Real.pi * (m : ℝ) + Real.arccos z) := by
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew_sub]
  have hsum_bound :
      |∑ j ∈ Finset.Icc (1 : ℕ) m,
        ((scaledArccosDensity fX (2 * m + 1) (2 * Real.pi * (j : ℝ) - Real.arccos z) -
            scaledArccosDensity fX (2 * m) (2 * Real.pi * (j : ℝ) - Real.arccos z)) +
          (scaledArccosDensity fX (2 * m + 1) (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z) -
            scaledArccosDensity fX (2 * m) (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z)))| ≤
      ε / 4 + (B * Real.pi + 2 * B) / (2 * (m : ℝ) + 1) := by
    calc
      _ ≤ ∑ j ∈ Finset.Icc (1 : ℕ) m,
            |(scaledArccosDensity fX (2 * m + 1) (2 * Real.pi * (j : ℝ) - Real.arccos z) -
                scaledArccosDensity fX (2 * m) (2 * Real.pi * (j : ℝ) - Real.arccos z)) +
              (scaledArccosDensity fX (2 * m + 1) (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z) -
                scaledArccosDensity fX (2 * m) (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.Icc (1 : ℕ) m,
            (2 * ((1 / (2 * (m : ℝ))) * (ε / 4 + B * (Real.pi / (2 * (m : ℝ) + 1))) +
              2 * B / ((2 * (m : ℝ)) * (2 * (m : ℝ) + 1)))) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
          have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
          have hj_lem : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
          have hb1 := hdiff_pair (2 * Real.pi * (j : ℝ) - Real.arccos z)
            (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
          have hb2 := hdiff_pair (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z)
            (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
          linarith [abs_add_le
            (scaledArccosDensity fX (2 * m + 1) (2 * Real.pi * (j : ℝ) - Real.arccos z) -
              scaledArccosDensity fX (2 * m) (2 * Real.pi * (j : ℝ) - Real.arccos z))
            (scaledArccosDensity fX (2 * m + 1) (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z) -
              scaledArccosDensity fX (2 * m) (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z))]
      _ = ε / 4 + (B * Real.pi + 2 * B) / (2 * (m : ℝ) + 1) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          field_simp
          ring
  calc
    _ ≤ |∑ j ∈ Finset.Icc (1 : ℕ) m, _| +
          |scaledArccosDensity fX (2 * m + 1) (2 * Real.pi * (m : ℝ) + Real.arccos z)| :=
        abs_add_le _ _
    _ ≤ (ε / 4 + (B * Real.pi + 2 * B) / (2 * (m : ℝ) + 1)) + B / (2 * (m : ℝ) + 1) :=
        add_le_add hsum_bound htail_bound
    _ = ε / 4 + C / (2 * (m : ℝ) + 1) := by dsimp [C]; ring
    _ < ε / 4 + ε / 2 := add_lt_add_right hC_lt_ε (ε / 4)
    _ < ε := by linarith

/-- Convergence of the full branch sum `S_k(z) → 1 / π` across all `k → ∞` (both even and odd
degrees) for every `z ∈ (-1, 1)` (Main Theorem `\label{eq:cheb_series}`, lines 86–93). -/
theorem tendsto_chebyshevSum {fX : ℝ → ℝ} {μ : ℕ → ℝ}
    (hsum : Summable μ)
    (hf_series : ∀ x ∈ Icc (-1 : ℝ) 1, fX x = ∑' l : ℕ, μ l * (T ℝ l).eval x)
    (hf_int : ∫ x in (-1 : ℝ)..1, fX x = 1)
    {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun k : ℕ ↦ chebyshevSum fX k z) atTop (𝓝 (1 / Real.pi)) := by
  have heven := tendsto_chebyshevSumEven hsum hf_series hf_int hz
  have hodd : Tendsto (fun m : ℕ ↦ chebyshevSum fX (2 * m + 1) z) atTop (𝓝 (1 / Real.pi)) := by
    simpa using (tendsto_chebyshevSum_odd_sub_even hsum hf_series hz).add heven
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨Ne, hNe⟩ := heven ε hε
  obtain ⟨No, hNo⟩ := hodd ε hε
  refine ⟨max (2 * Ne) (2 * No + 1), fun k hk ↦ ?_⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : Ne ≤ m := by
      have : 2 * Ne ≤ m + m := le_trans (le_max_left _ _) hk
      omega
    have heq : chebyshevSum fX (m + m) z = chebyshevSumEven fX m z := by
      rw [show m + m = 2 * m by omega, chebyshevSum_two_mul]
    rw [heq]
    exact hNe m hm
  · have hm : No ≤ m := by
      have : 2 * No + 1 ≤ 2 * m + 1 := le_trans (le_max_right _ _) hk
      omega
    exact hNo m hm

/-- Pointwise convergence of the probability density `f_k(z)` of `T_k(X)` to the canonical
equilibrium arcsine density `ProbabilityTheory.equilibriumArcsineDensity z` for every `z ∈ ℝ`. -/
theorem tendsto_chebyshevTransformedPDFReal {fX : ℝ → ℝ} {μ : ℕ → ℝ}
    (hsum : Summable μ)
    (hf_series : ∀ x ∈ Icc (-1 : ℝ) 1, fX x = ∑' l : ℕ, μ l * (T ℝ l).eval x)
    (hf_int : ∫ x in (-1 : ℝ)..1, fX x = 1) (z : ℝ) :
    Tendsto (fun k : ℕ ↦ chebyshevTransformedPDFReal fX k z)
      atTop (𝓝 (equilibriumArcsineDensity z)) := by
  by_cases hz : z ∈ Ioo (-1 : ℝ) 1
  · have hcongr : (fun k : ℕ ↦ √(1 - z ^ 2)⁻¹ * chebyshevSum fX k z) =
        fun k : ℕ ↦ chebyshevTransformedPDFReal fX k z := by
      ext k; exact (chebyshevTransformedPDFReal_of_mem_Ioo hz).symm
    rw [← hcongr, equilibriumArcsineDensity_def]
    have hlim := (tendsto_chebyshevSum hsum hf_series hf_int hz).const_mul (√(1 - z ^ 2)⁻¹)
    have hrew : √(1 - z ^ 2)⁻¹ * (1 / Real.pi) = (Real.pi * √(1 - z ^ 2))⁻¹ := by
      rw [Real.sqrt_inv, one_div, mul_inv, mul_comm]
    rwa [hrew] at hlim
  · have h1 : 1 ≤ |z| := by
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hz
      rcases hz with hle | hgt
      · exact (neg_le_abs z).trans' (by linarith)
      · exact (le_abs_self z).trans' hgt
    have hcongr : (fun _ : ℕ ↦ (0 : ℝ)) = fun k : ℕ ↦ chebyshevTransformedPDFReal fX k z := by
      ext k; exact (chebyshevTransformedPDFReal_of_notMem_Ioo hz).symm
    rw [← hcongr, equilibriumArcsineDensity_eq_zero_of_one_le_abs h1]
    exact tendsto_const_nhds

/-- Weak convergence of the pushforward laws `P.map (fun ω ↦ (T ℝ k).eval (X ω))` to
`ProbabilityTheory.equilibriumArcsineProbMeasure` in `ProbabilityMeasure ℝ` via Scheffé's
theorem. -/
theorem tendsto_probabilityMeasure_chebyshevT
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {fX : ℝ → ℝ} {μ : ℕ → ℝ}
    (hf_meas : Measurable fX)
    (hf_nn : ∀ x : ℝ, 0 ≤ fX x)
    (hf_supp : ∀ x ∉ Icc (-1 : ℝ) 1, fX x = 0)
    (hf_int : ∫ x, fX x = 1)
    (hsum : Summable μ)
    (hf_series : ∀ x ∈ Icc (-1 : ℝ) 1, fX x = ∑' l : ℕ, μ l * (T ℝ l).eval x)
    (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (fX x)) P) :
    Tendsto
      (fun k : ℕ ↦
        @Measure.toProbabilityMeasure ℝ _ (P.map (fun ω ↦ (T ℝ k).eval (X ω)))
          ⟨by
            let fTk : Ω → ℝ := fun ω ↦ (T ℝ k).eval (X ω)
            have hfTk : AEMeasurable fTk P :=
              (Polynomial.continuous (T ℝ k)).measurable.comp_aemeasurable hX.aemeasurable
            change (P.map fTk) Set.univ = 1
            rw [Measure.map_apply_of_aemeasurable hfTk MeasurableSet.univ,
              Set.preimage_univ, measure_univ]⟩)
      atTop
      (𝓝 equilibriumArcsineProbMeasure) := by
  have hf_int_Icc : ∫ x in (-1 : ℝ)..1, fX x = 1 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc]
    conv_rhs => rw [← hf_int]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hf_supp x hx
  have hlaw_k : ∀ k : ℕ,
      Integrable (chebyshevTransformedPDFReal fX (k + 1)) volume ∧
        ∫ z, chebyshevTransformedPDFReal fX (k + 1) z = 1 := by
    intro k
    have hlaw := hasLaw_chebyshevT_of_hasLaw_withDensity hf_meas hf_nn hf_supp hf_int hX
      (Nat.le_add_left 1 k)
    let fTk1 : Ω → ℝ := fun ω ↦ (T ℝ (k + 1)).eval (X ω)
    have hfTk1 : AEMeasurable fTk1 P :=
      (Polynomial.continuous (T ℝ (k + 1))).measurable.comp_aemeasurable hX.aemeasurable
    have hprob_map : IsProbabilityMeasure (P.map fTk1) :=
      ⟨by
        rw [Measure.map_apply_of_aemeasurable hfTk1 MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
    have hprob_dens : IsProbabilityMeasure
        (volume.withDensity fun z ↦ ENNReal.ofReal (chebyshevTransformedPDFReal fX (k + 1) z)) := by
      change IsProbabilityMeasure (volume.withDensity (chebyshevTransformedPDF fX (k + 1)))
      rw [← hlaw.map_eq]
      exact hprob_map
    have hint_k : Integrable (chebyshevTransformedPDFReal fX (k + 1)) volume :=
      TauCeti.Probability.integrable_of_eq_withDensity rfl
        (measurable_chebyshevTransformedPDFReal hf_meas (k + 1)).aemeasurable
        (Filter.Eventually.of_forall (chebyshevTransformedPDFReal_nonneg hf_nn (k + 1)))
    have hone_k : ∫ z, chebyshevTransformedPDFReal fX (k + 1) z = 1 := by
      have huniv := hprob_dens.measure_univ
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hint_k
          (Filter.Eventually.of_forall (chebyshevTransformedPDFReal_nonneg hf_nn (k + 1)))] at huniv
      exact ENNReal.ofReal_eq_one.mp huniv
    exact ⟨hint_k, hone_k⟩
  have harcsine_one : ∫ z, equilibriumArcsineDensity z = 1 := by
    have huniv := isProbabilityMeasure_equilibriumArcsineMeasure.measure_univ
    rw [equilibriumArcsineMeasure_eq_volume_withDensity, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at huniv
    have : IsFiniteMeasure
        (volume.withDensity fun x ↦ ENNReal.ofReal (equilibriumArcsineDensity x)) :=
      ⟨by simp [huniv]⟩
    have harcsine_int : Integrable equilibriumArcsineDensity volume :=
      TauCeti.Probability.integrable_of_eq_withDensity rfl
        measurable_equilibriumArcsineDensity.aemeasurable
        (Filter.Eventually.of_forall equilibriumArcsineDensity_nonneg)
    rw [← ofReal_integral_eq_lintegral_ofReal harcsine_int
      (Filter.Eventually.of_forall equilibriumArcsineDensity_nonneg)] at huniv
    exact ENNReal.ofReal_eq_one.mp huniv
  have harcsine_int : Integrable equilibriumArcsineDensity volume := by
    have : IsFiniteMeasure
        (volume.withDensity fun x ↦ ENNReal.ofReal (equilibriumArcsineDensity x)) := by
      rw [← equilibriumArcsineMeasure_eq_volume_withDensity]
      infer_instance
    exact TauCeti.Probability.integrable_of_eq_withDensity rfl
      measurable_equilibriumArcsineDensity.aemeasurable
      (Filter.Eventually.of_forall equilibriumArcsineDensity_nonneg)
  have hscheffe := tendsto_probabilityMeasure_withDensity_of_tendsto_ae
    (f := fun k ↦ chebyshevTransformedPDFReal fX (k + 1))
    (g := equilibriumArcsineDensity)
    (fun k ↦ (hlaw_k k).1)
    harcsine_int
    (fun k ↦ Filter.Eventually.of_forall (chebyshevTransformedPDFReal_nonneg hf_nn (k + 1)))
    (Filter.Eventually.of_forall equilibriumArcsineDensity_nonneg)
    (fun k ↦ (hlaw_k k).2)
    harcsine_one
    (Filter.Eventually.of_forall fun z ↦
      (tendsto_chebyshevTransformedPDFReal hsum hf_series hf_int_Icc z).comp
        (tendsto_add_atTop_nat 1))
  have hlim_eq :
      (@Measure.toProbabilityMeasure ℝ _
        (volume.withDensity fun x ↦ ENNReal.ofReal (equilibriumArcsineDensity x))
        (by rw [← equilibriumArcsineMeasure_eq_volume_withDensity]; infer_instance)) =
      equilibriumArcsineProbMeasure :=
    Subtype.ext (equilibriumArcsineMeasure_eq_volume_withDensity.symm.trans
      coe_equilibriumArcsineProbMeasure.symm)
  rw [hlim_eq] at hscheffe
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  refine hscheffe.congr fun k ↦ Subtype.ext ?_
  exact (hasLaw_chebyshevT_of_hasLaw_withDensity hf_meas hf_nn hf_supp hf_int hX
    (Nat.le_add_left 1 k)).map_eq.symm

/-- **Main Theorem** (`\label{eq:cheb_series}`, Section 3, lines 86–93 of `arXiv:2310.17039`):
If $X$ is a random variable supported on $[-1, 1]$ with density $f_X(x) = \sum_{l=0}^\infty \mu_l
T_l(x)$ (`\sum |\mu_l| < \infty`), then $T_k(X)$ converges in distribution as $k \to \infty$ to a
random variable $\Gamma$ distributed according to `ProbabilityTheory.equilibriumArcsineMeasure`. -/
theorem tendstoInDistribution_chebyshevT
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PΓ : Measure Ω'} [IsProbabilityMeasure PΓ]
    {X : Ω → ℝ} {Γ : Ω' → ℝ} {fX : ℝ → ℝ} {μ : ℕ → ℝ}
    (hf_meas : Measurable fX)
    (hf_nn : ∀ x : ℝ, 0 ≤ fX x)
    (hf_supp : ∀ x ∉ Icc (-1 : ℝ) 1, fX x = 0)
    (hf_int : ∫ x, fX x = 1)
    (hsum : Summable μ)
    (hf_series : ∀ x ∈ Icc (-1 : ℝ) 1, fX x = ∑' l : ℕ, μ l * (T ℝ l).eval x)
    (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (fX x)) P)
    (hΓ : HasLaw Γ equilibriumArcsineMeasure PΓ) :
    TendstoInDistribution (fun k : ℕ ↦ fun ω ↦ (T ℝ k).eval (X ω)) atTop Γ (fun _ ↦ P) PΓ := by
  have hmeas_seq : ∀ k : ℕ, AEMeasurable (fun ω ↦ (T ℝ k).eval (X ω)) P :=
    fun k ↦ (Polynomial.continuous (T ℝ k)).measurable.comp_aemeasurable hX.aemeasurable
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hmeas_seq hΓ.aemeasurable]
  have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp
    (tendsto_probabilityMeasure_chebyshevT hf_meas hf_nn hf_supp hf_int hsum hf_series hX)
  intro f
  have hlim := hweak f
  simp only [Measure.coe_toProbabilityMeasure, coe_equilibriumArcsineProbMeasure] at hlim
  have hcongr : (fun k : ℕ ↦ ∫ x, f x ∂(P.map (fun ω ↦ (T ℝ k).eval (X ω)))) =
      fun k : ℕ ↦ ∫ ω, f ((T ℝ k).eval (X ω)) ∂P := by
    ext k
    exact integral_map (hmeas_seq k) f.continuous.aestronglyMeasurable
  rw [hcongr, ← hΓ.map_eq, integral_map hΓ.aemeasurable f.continuous.aestronglyMeasurable] at hlim
  exact hlim

/-- Corollary of the Main Theorem (Section 3, line 96): `T_k(X)` converges in distribution to
`2 Y - 1` where `Y ~ Beta(1/2, 1/2)`. -/
theorem tendstoInDistribution_chebyshevT_shifted_beta
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PΓ : Measure Ω'} [IsProbabilityMeasure PΓ]
    {X : Ω → ℝ} {Y : Ω' → ℝ} {fX : ℝ → ℝ} {μ : ℕ → ℝ}
    (hf_meas : Measurable fX)
    (hf_nn : ∀ x : ℝ, 0 ≤ fX x)
    (hf_supp : ∀ x ∉ Icc (-1 : ℝ) 1, fX x = 0)
    (hf_int : ∫ x, fX x = 1)
    (hsum : Summable μ)
    (hf_series : ∀ x ∈ Icc (-1 : ℝ) 1, fX x = ∑' l : ℕ, μ l * (T ℝ l).eval x)
    (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (fX x)) P)
    (hY : HasLaw Y (betaMeasure (1 / 2) (1 / 2)) PΓ) :
    TendstoInDistribution (fun k : ℕ ↦ fun ω ↦ (T ℝ k).eval (X ω)) atTop
      (fun ω ↦ 2 * Y ω - 1) (fun _ ↦ P) PΓ := by
  have haff_meas : Measurable (fun y : ℝ ↦ 2 * y - 1) := by fun_prop
  refine tendstoInDistribution_chebyshevT hf_meas hf_nn hf_supp hf_int hsum hf_series hX
    ⟨haff_meas.comp_aemeasurable hY.aemeasurable, ?_⟩
  rw [← Function.comp_def (fun y : ℝ ↦ 2 * y - 1) Y,
    ← AEMeasurable.map_map_of_aemeasurable haff_meas.aemeasurable hY.aemeasurable, hY.map_eq,
    ← TauCeti.Probability.arcsineMeasure_eq_betaMeasure,
    ← equilibriumArcsineMeasure_eq_map_arcsineMeasure]

private lemma sin_ge_quarter_of_mem_Ioc {u : ℝ} (hu0 : 0 < u) (hupi : u ≤ Real.pi / 2) :
    u / 4 ≤ Real.sin u := by
  by_cases hu1 : u ≤ 1
  · have hsub := Real.abs_sub_sin_le u
    rw [abs_of_pos hu0, abs_le] at hsub
    have hcube : u ^ 3 ≤ u := by nlinarith [sq_nonneg u]
    linarith [hsub.1, hsub.2]
  · push Not at hu1
    have hsin1 : 1 / 2 ≤ Real.sin 1 := by
      have hsub := Real.abs_sub_sin_le 1
      rw [abs_le] at hsub
      norm_num at hsub
      linarith
    have hmono : Real.sin 1 ≤ Real.sin u :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hupi hu1.le
    have hpi2 : Real.pi / 2 ≤ 2 := by linarith [Real.pi_le_four]
    linarith

private lemma abs_cos_div_mul_sin_sub_le {c a K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hcu : c * Real.pi / K ≤ Real.pi / 2) :
    |Real.cos (c * a / K) / (K * Real.sin (c * Real.pi / K)) - 1 / (c * Real.pi)| ≤
      (2 * a ^ 2 / Real.pi + 2 * Real.pi / 3) * c / K ^ 2 := by
  set u := c * Real.pi / K
  have hu_pos : 0 < u := by positivity
  have hsin_ge : u / 4 ≤ Real.sin u := sin_ge_quarter_of_mem_Ioc hu_pos hcu
  have hsin_pos : 0 < Real.sin u := lt_of_lt_of_le (by positivity) hsin_ge
  have hcos_err : |1 - Real.cos (c * a / K)| ≤ (c * a / K) ^ 2 / 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    linarith [Real.one_sub_sq_div_two_le_cos (x := c * a / K)]
  have hsin_err : |u - Real.sin u| ≤ u ^ 3 / 6 := by
    simpa [abs_of_pos hu_pos] using Real.abs_sub_sin_le u
  have hsin_ne : Real.sin (c * Real.pi / K) ≠ 0 := hsin_pos.ne'
  have hrew : Real.cos (c * a / K) / (K * Real.sin u) - 1 / (c * Real.pi) =
      (K * (u - Real.sin u) - (c * Real.pi) * (1 - Real.cos (c * a / K))) /
        ((c * Real.pi) * (K * Real.sin u)) := by
    dsimp [u]
    field_simp
    ring
  rw [hrew, abs_div, abs_of_pos (by positivity : 0 < (c * Real.pi) * (K * Real.sin u))]
  have hnum_le : |K * (u - Real.sin u) - (c * Real.pi) * (1 - Real.cos (c * a / K))| ≤
      (c * Real.pi) * ((c * a / K) ^ 2 / 2) + K * (u ^ 3 / 6) := by
    calc
      _ ≤ |K * (u - Real.sin u)| + |(c * Real.pi) * (1 - Real.cos (c * a / K))| := abs_sub _ _
      _ = K * |u - Real.sin u| + (c * Real.pi) * |1 - Real.cos (c * a / K)| := by
          rw [abs_mul, abs_mul, abs_of_pos hK, abs_of_pos (by positivity : 0 < c * Real.pi)]
      _ ≤ K * (u ^ 3 / 6) + (c * Real.pi) * ((c * a / K) ^ 2 / 2) := by gcongr
      _ = (c * Real.pi) * ((c * a / K) ^ 2 / 2) + K * (u ^ 3 / 6) := by ring
  have hden_ge : (c * Real.pi) * (K * (u / 4)) ≤ (c * Real.pi) * (K * Real.sin u) := by
    gcongr
  calc
    _ ≤ ((c * Real.pi) * ((c * a / K) ^ 2 / 2) + K * (u ^ 3 / 6)) /
          ((c * Real.pi) * (K * (u / 4))) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = (2 * a ^ 2 / Real.pi + 2 * Real.pi / 3) * c / K ^ 2 := by
        dsimp [u]
        field_simp
        ring

/-- **Section 3.1 Quadratic Convergence Rate** (lines 122–132 of `arXiv:2310.17039`):
When the Chebyshev expansion coefficients satisfy $\sum_{l=0}^\infty l^2 |\mu_l| < \infty$, the
even-degree branch sum satisfies $S_{2m}(z) - \frac{1}{\pi} = \mathcal{O}((2m)^{-2})$ as
$m \to \infty$ for every $z \in (-1, 1)$. -/
theorem asymptotic_chebyshevSumEven {fX : ℝ → ℝ} {μ : ℕ → ℝ}
    (hsum : Summable μ)
    (hsum_sq : Summable (fun l : ℕ ↦ (l : ℝ) ^ 2 * ‖μ l‖))
    (hf_series : ∀ x ∈ Icc (-1 : ℝ) 1, fX x = ∑' l : ℕ, μ l * (T ℝ l).eval x)
    (hf_int : ∫ x in (-1 : ℝ)..1, fX x = 1)
    {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    (fun m : ℕ ↦ chebyshevSumEven fX m z - 1 / Real.pi) =O[atTop]
      fun m : ℕ ↦ 1 / ((2 * (m : ℝ)) ^ 2) := by
  let a := Real.pi - Real.arccos z
  let C₀ := 2 * a ^ 2 / Real.pi + 2 * Real.pi / 3
  have hC₀_pos : 0 < C₀ := by positivity
  let c : ℕ → ℝ := fun l ↦
    (1 / Real.pi) * (if l = 1 then 0 else ((-1 : ℝ) ^ l + 1) / (1 - (l : ℝ) ^ 2))
  have htsum_c : ∑' l : ℕ, μ l * c l = 1 / Real.pi := by
    let d : ℕ → ℝ := fun l ↦
      μ l * (if l = 1 then 0 else ((-1 : ℝ) ^ l + 1) / (1 - (l : ℝ) ^ 2))
    have hrew : (fun l : ℕ ↦ μ l * c l) = fun l : ℕ ↦ (1 / Real.pi) * d l := by
      ext l; dsimp [c, d]; ring
    rw [hrew, tsum_mul_left]
    have hsumm_d : Summable d := by
      refine Summable.of_norm_bounded (g := fun l ↦ 2 * ‖μ l‖) (hsum.norm.mul_left 2) fun l ↦ ?_
      dsimp [d]
      rw [abs_mul, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (abs_chebyshevLimitCoeff_le_two l) (abs_nonneg _)
    rw [← hsumm_d.sum_add_tsum_nat_add 2]
    simp only [d, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, ne_eq,
      zero_ne_one, not_false_eq_true, ↓reduceIte, pow_zero, one_add_one_eq_two, zero_pow,
      two_ne_zero, sub_zero, div_one, mul_zero, add_zero]
    have htail : (∑' l : ℕ, μ (l + 2) *
        (if l + 2 = 1 then 0 else ((-1 : ℝ) ^ (l + 2) + 1) / (1 - ((l + 2 : ℕ) : ℝ) ^ 2))) =
        ∑' l : ℕ, μ (l + 2) * (((-1 : ℝ) ^ (l + 2) + 1) / (1 - ((l + 2 : ℕ) : ℝ) ^ 2)) := by
      refine tsum_congr fun l ↦ ?_
      have hne : l + 2 ≠ 1 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    rw [htail, mul_comm (μ 0) 2, chebyshevNormalization_constraint hsum hf_series hf_int, mul_one]
  let M : ℝ := ∑' l : ℕ, (4 * C₀ + 8) * ((1 + (l : ℝ) ^ 2) * ‖μ l‖)
  have hsumm_M : Summable (fun l : ℕ ↦ (4 * C₀ + 8) * ((1 + (l : ℝ) ^ 2) * ‖μ l‖)) := by
    have hrew : ∀ l : ℕ, (1 + (l : ℝ) ^ 2) * ‖μ l‖ = ‖μ l‖ + (l : ℝ) ^ 2 * ‖μ l‖ := fun l ↦ by ring
    simp_rw [hrew]
    exact (hsum.norm.add hsum_sq).mul_left (4 * C₀ + 8)
  refine IsBigO.of_bound M ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1 / ((2 * (m : ℝ)) ^ 2)),
    chebyshevSumEven_eq_tsum_modeSum hsum hf_series hm hz, ← htsum_c]
  have hsumm1 : Summable (fun l : ℕ ↦ μ l * chebyshevModeSum m l z) := by
    refine Summable.of_norm_bounded (g := fun l ↦ ‖μ l‖) hsum.norm fun l ↦ ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_chebyshevModeSum_le_one hm l z)
  have hsumm2 : Summable (fun l : ℕ ↦ μ l * c l) := by
    refine Summable.of_norm_bounded (g := fun l ↦ (2 / Real.pi) * ‖μ l‖)
      (hsum.norm.mul_left _) fun l ↦ ?_
    dsimp [c]
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
    calc
      |μ l| * ((1 / Real.pi) * |if l = 1 then (0 : ℝ) else _|) ≤
          |μ l| * ((1 / Real.pi) * 2) := by
        gcongr
        exact abs_chebyshevLimitCoeff_le_two l
      _ = (2 / Real.pi) * |μ l| := by ring
  rw [← hsumm1.tsum_sub hsumm2, ← Real.norm_eq_abs]
  have hterm_le : ∀ l : ℕ, ‖μ l * chebyshevModeSum m l z - μ l * c l‖ ≤
      ((4 * C₀ + 8) * ((1 + (l : ℝ) ^ 2) * ‖μ l‖)) * (1 / ((2 * (m : ℝ)) ^ 2)) := by
    intro l
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hmode_le : |chebyshevModeSum m l z - c l| ≤
        (4 * C₀ + 8) * (1 + (l : ℝ) ^ 2) / ((2 * (m : ℝ)) ^ 2) := by
      rcases eq_or_ne l 0 with rfl | hl0
      · rw [chebyshevModeSum_zero hm z]
        dsimp [c, a, C₀]
        norm_num
        have hsin_pi_ne : Real.sin (Real.pi / (2 * (m : ℝ))) ≠ 0 :=
          (Real.sin_pos_of_pos_of_lt_pi (by positivity)
            ((div_lt_iff₀ h2m_pos).mpr (by nlinarith [Real.pi_pos]))).ne'
        have hsin_1pi_ne : Real.sin (1 * Real.pi / (2 * (m : ℝ))) ≠ 0 := by
          simpa [one_mul] using hsin_pi_ne
        have hrew0 : 2 * Real.cos ((Real.pi - Real.arccos z) / (2 * (m : ℝ))) /
            ((2 * (m : ℝ)) * Real.sin (Real.pi / (2 * (m : ℝ)))) - Real.pi⁻¹ * 2 =
            2 * (Real.cos (1 * (Real.pi - Real.arccos z) / (2 * (m : ℝ))) /
              ((2 * (m : ℝ)) * Real.sin (1 * Real.pi / (2 * (m : ℝ)))) - 1 / (1 * Real.pi)) := by
          field_simp
        rw [hrew0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hb0 := abs_cos_div_mul_sin_sub_le (a := Real.pi - Real.arccos z) zero_lt_one h2m_pos
          (by
            rw [one_mul]
            exact div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two (by linarith))
        have hposC : 0 ≤ 2 * (Real.pi - Real.arccos z) ^ 2 / Real.pi + 2 * Real.pi / 3 := by
          positivity
        calc
          2 * |_| ≤ 2 * (((2 * (Real.pi - Real.arccos z) ^ 2 / Real.pi +
              2 * Real.pi / 3) * 1) / (2 * (m : ℝ)) ^ 2) := by gcongr
          _ ≤ (4 * (2 * (Real.pi - Real.arccos z) ^ 2 / Real.pi + 2 * Real.pi / 3) + 8) * 1 /
              (2 * (m : ℝ)) ^ 2 := by
            rw [← mul_div_assoc]
            apply div_le_div_of_nonneg_right _ (by positivity)
            nlinarith
          _ = (4 * (2 * (Real.pi - Real.arccos z) ^ 2 / Real.pi + 2 * Real.pi / 3) + 8) /
              (2 * (m : ℝ)) ^ 2 := by ring
      · rcases Nat.even_or_odd l with heven | hodd
        · have hl2 : 2 ≤ l := by obtain ⟨r, rfl⟩ := heven; omega
          have hl_ne1 : l ≠ 1 := by omega
          by_cases hlm : l + 1 ≤ m
          · have hml2 : l + 1 < 2 * m := by omega
            rw [chebyshevModeSum_even_two_term hm heven hl2 hml2 z]
            dsimp [c, a, C₀]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl_ne1), heven.neg_one_pow]
            have hc1 : 0 < (l : ℝ) + 1 := by positivity
            have hc2 : 0 < (l : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
              linarith
            have hne1 : (l : ℝ) + 1 ≠ 0 := hc1.ne'
            have hne2 : (l : ℝ) - 1 ≠ 0 := hc2.ne'
            have hne2' : (-1 + (l : ℝ)) ≠ 0 := by linarith
            have hrew_c : (1 / Real.pi) * ((1 + 1) / (1 - (l : ℝ) ^ 2)) =
                1 / (((l : ℝ) + 1) * Real.pi) - 1 / (((l : ℝ) - 1) * Real.pi) := by
              have hsq : 1 - (l : ℝ) ^ 2 = -(((l : ℝ) + 1) * ((l : ℝ) - 1)) := by ring
              rw [hsq]
              field_simp
              ring
            rw [hrew_c]
            have hb1 := abs_cos_div_mul_sin_sub_le (a := Real.pi - Real.arccos z) hc1 h2m_pos
              (by
                have hle : (l : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlm
                rw [div_le_div_iff₀ h2m_pos zero_lt_two]
                nlinarith [Real.pi_pos])
            have hb2 := abs_cos_div_mul_sin_sub_le (a := Real.pi - Real.arccos z) hc2 h2m_pos
              (by
                have hle : (l : ℝ) - 1 ≤ (m : ℝ) := by
                  have : (l : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlm
                  linarith
                rw [div_le_div_iff₀ h2m_pos zero_lt_two]
                nlinarith [Real.pi_pos])
            have hdiff_split :
                Real.cos (((l : ℝ) + 1) * (Real.pi - Real.arccos z) / (2 * (m : ℝ))) /
                    ((2 * (m : ℝ)) * Real.sin (((l : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))) -
                  Real.cos (((l : ℝ) - 1) * (Real.pi - Real.arccos z) / (2 * (m : ℝ))) /
                    ((2 * (m : ℝ)) * Real.sin (((l : ℝ) - 1) * Real.pi / (2 * (m : ℝ)))) -
                  (1 / (((l : ℝ) + 1) * Real.pi) - 1 / (((l : ℝ) - 1) * Real.pi)) =
                (Real.cos (((l : ℝ) + 1) * (Real.pi - Real.arccos z) / (2 * (m : ℝ))) /
                    ((2 * (m : ℝ)) * Real.sin (((l : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))) -
                  1 / (((l : ℝ) + 1) * Real.pi)) -
                (Real.cos (((l : ℝ) - 1) * (Real.pi - Real.arccos z) / (2 * (m : ℝ))) /
                    ((2 * (m : ℝ)) * Real.sin (((l : ℝ) - 1) * Real.pi / (2 * (m : ℝ)))) -
                  1 / (((l : ℝ) - 1) * Real.pi)) := by ring
            rw [hdiff_split]
            calc
              _ ≤ |Real.cos (((l : ℝ) + 1) * (Real.pi - Real.arccos z) / (2 * (m : ℝ))) /
                    ((2 * (m : ℝ)) * Real.sin (((l : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))) -
                  1 / (((l : ℝ) + 1) * Real.pi)| +
                |Real.cos (((l : ℝ) - 1) * (Real.pi - Real.arccos z) / (2 * (m : ℝ))) /
                    ((2 * (m : ℝ)) * Real.sin (((l : ℝ) - 1) * Real.pi / (2 * (m : ℝ)))) -
                  1 / (((l : ℝ) - 1) * Real.pi)| := abs_sub _ _
              _ ≤ ((2 * (Real.pi - Real.arccos z) ^ 2 / Real.pi + 2 * Real.pi / 3) *
                    ((l : ℝ) + 1) / (2 * (m : ℝ)) ^ 2) +
                  ((2 * (Real.pi - Real.arccos z) ^ 2 / Real.pi + 2 * Real.pi / 3) *
                    ((l : ℝ) - 1) / (2 * (m : ℝ)) ^ 2) := add_le_add hb1 hb2
              _ ≤ (4 * (2 * (Real.pi - Real.arccos z) ^ 2 / Real.pi + 2 * Real.pi / 3) + 8) *
                    (1 + (l : ℝ) ^ 2) / (2 * (m : ℝ)) ^ 2 := by
                  have hposC :
                      0 ≤ 2 * (Real.pi - Real.arccos z) ^ 2 / Real.pi + 2 * Real.pi / 3 := by
                    positivity
                  have hl_bound : ((l : ℝ) + 1) + ((l : ℝ) - 1) ≤ 4 * (1 + (l : ℝ) ^ 2) := by
                    nlinarith
                  have hnum_ineq :
                      (2 * (Real.pi - Real.arccos z) ^ 2 / Real.pi + 2 * Real.pi / 3) *
                        ((l : ℝ) + 1) +
                      (2 * (Real.pi - Real.arccos z) ^ 2 / Real.pi + 2 * Real.pi / 3) *
                        ((l : ℝ) - 1) ≤
                      (4 * (2 * (Real.pi - Real.arccos z) ^ 2 / Real.pi + 2 * Real.pi / 3) + 8) *
                        (1 + (l : ℝ) ^ 2) := by
                    calc
                      _ = (2 * (Real.pi - Real.arccos z) ^ 2 / Real.pi + 2 * Real.pi / 3) *
                            (((l : ℝ) + 1) + ((l : ℝ) - 1)) := by ring
                      _ ≤ (2 * (Real.pi - Real.arccos z) ^ 2 / Real.pi + 2 * Real.pi / 3) *
                            (4 * (1 + (l : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hl_bound hposC
                      _ ≤ (4 * (2 * (Real.pi - Real.arccos z) ^ 2 / Real.pi +
                            2 * Real.pi / 3) + 8) *
                          (1 + (l : ℝ) ^ 2) := by nlinarith
                  rw [← add_div]
                  exact div_le_div_of_nonneg_right hnum_ineq (by positivity)
          · push Not at hlm
            have hm_le_l : (m : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : m ≤ l)
            have hbase : |chebyshevModeSum m l z - c l| ≤ 2 := by
              have hc_le : |c l| ≤ 1 := by
                dsimp [c]
                rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
                calc
                  1 / Real.pi * |if l = 1 then (0 : ℝ) else _| ≤ (1 / Real.pi) * 2 := by
                    gcongr; exact abs_chebyshevLimitCoeff_le_two l
                  _ ≤ 1 := by
                    rw [one_div_mul_eq_div, div_le_one Real.pi_pos]
                    linarith [Real.two_le_pi]
              calc
                |chebyshevModeSum m l z - c l| ≤ |chebyshevModeSum m l z| + |c l| := abs_sub _ _
                _ ≤ 1 + 1 := add_le_add (abs_chebyshevModeSum_le_one hm l z) hc_le
                _ = 2 := by norm_num
            have hscale : (2 : ℝ) ≤ (4 * C₀ + 8) * (1 + (l : ℝ) ^ 2) / ((2 * (m : ℝ)) ^ 2) := by
              rw [le_div_iff₀ (by positivity)]
              nlinarith
            exact hbase.trans hscale
        · rw [chebyshevModeSum_odd hm hodd z]
          have hc0 : c l = 0 := by
            dsimp [c]
            split_ifs with h1
            · simp
            · rw [hodd.neg_one_pow]; ring
          rw [hc0, sub_zero, abs_zero]
          positivity
    calc
      |μ l| * |chebyshevModeSum m l z - c l| ≤
          |μ l| * ((4 * C₀ + 8) * (1 + (l : ℝ) ^ 2) / ((2 * (m : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hmode_le (abs_nonneg _)
      _ = ((4 * C₀ + 8) * ((1 + (l : ℝ) ^ 2) * |μ l|)) * (1 / ((2 * (m : ℝ)) ^ 2)) := by ring
  refine (norm_tsum_le_tsum_norm (hsumm1.sub hsumm2).norm).trans ?_
  rw [← tsum_mul_right]
  exact (hsumm1.sub hsumm2).norm.tsum_le_tsum hterm_le (hsumm_M.mul_right _)

end

end Papers.arxiv_2310_17039
