module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Shi, Li Shen, Kang Wei, Yan Sun, Bo
   Yuan, Xueqian Wang, Dacheng Tao, "Improving the Model Consistency of Decentralized Federated
   Learning", arXiv:2302.04083 (v2), https://arxiv.org/abs/2302.04083. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2302_04083.Convergence

/-!
# Repaired Asymptotic Convergence Rate Corollaries for DFedSAM and DFedSAM-MGS

Asymptotic `Asymptotics.IsBigO Filter.atTop` convergence rates as the communication horizon
`T → ∞` for single-gossip `DFedSAM` (`Q = 1`) and multiple-gossip `DFedSAM-MGS` (`Q ≥ 1`) under
learning-rate schedule `η_T = c_η / (L √(K T))`, bounded client gradient homogeneity, and two
SAM perturbation-radius schedules (`ρ_T = O(1 / √T)` and `ρ_T = O(1 / (K^(1/4) T^(3/4)))`) in
`arXiv:2302.04083v2` (*Improving the Model Consistency of Decentralized Federated Learning*).

## Main declarations

* `Papers.arxiv_2302_04083.hasBoundedVariance_homogeneityParam`: transfers
  `HasBoundedVariance 𝒟 F σ_l σ_g` and `HasBoundedHomogeneity (localObj 𝒟 F)` to
  `HasBoundedVariance 𝒟 F σ_l (homogeneityParam (localObj 𝒟 F))`.
* `Papers.arxiv_2302_04083.dfedSAMMGS_rate_sqrt_inv`,
  `Papers.arxiv_2302_04083.dfedSAM_rate_sqrt_inv`,
  `Papers.arxiv_2302_04083.dfedSAMMGS_rate_sqrt_inv_range`,
  `Papers.arxiv_2302_04083.dfedSAM_rate_sqrt_inv_range`: repaired `O(1 / √(K T) + 1 / T)`
  asymptotic convergence rates under `ρ_T = O(1 / √T)` for `DFedSAM-MGS` and `DFedSAM`.
* `Papers.arxiv_2302_04083.dfedSAMMGS_rate_three_quarters`,
  `Papers.arxiv_2302_04083.dfedSAM_rate_three_quarters`,
  `Papers.arxiv_2302_04083.dfedSAMMGS_rate_three_quarters_range`,
  `Papers.arxiv_2302_04083.dfedSAM_rate_three_quarters_range`: asymptotic convergence rates
  under accelerated perturbation decay `ρ_T = O(1 / (K^(1/4) T^(3/4)))`, recovering the
  `L^2 / (√K T^(3/2))` perturbation term.

## Source correspondence

From `main.tex` (`arXiv:2302.04083v2`):

* Definition `\label{noniid_para}` and Assumption `\label{Bounded_variance}` (`main.tex:350-373`):
  `hasBoundedVariance_homogeneityParam`.
* Repaired Corollary `\label{proc:DFedSAM}` (`main.tex:412-423`, Appendix `main.tex:1091-1111`):
  `dfedSAM_rate_sqrt_inv`, `dfedSAM_rate_sqrt_inv_range`,
  `dfedSAM_rate_three_quarters`, `dfedSAM_rate_three_quarters_range`.
* Repaired Corollary `\label{co:mgs}` (`main.tex:478-488`, Appendix `main.tex:1231-1246`):
  `dfedSAMMGS_rate_sqrt_inv`, `dfedSAMMGS_rate_sqrt_inv_range`,
  `dfedSAMMGS_rate_three_quarters`, `dfedSAMMGS_rate_three_quarters_range`.

## Formalization notes

In `arXiv:2302.04083v2`, Corollaries `\label{proc:DFedSAM}` and `\label{co:mgs}` print
`L^2 / (K^(1/2) T^(3/2))` under `ρ = O(1 / √T)` (refuted in `Counterexamples.lean`, where a
`1`-smooth family with `ρ_T = 1 / √T` has stationary gradient norm squared `Ω(1 / T)`) and omit a
factor of `K` on the consensus-variance term `Φ(λ, m, Q) * (K * β^2 + σ_l^2) / T`. Here
`dfedSAMMGS_rate_sqrt_inv` and `dfedSAM_rate_sqrt_inv` establish the sharp repaired rate under
`ρ_T = O(1 / √T)`, while `dfedSAMMGS_rate_three_quarters` and `dfedSAM_rate_three_quarters`
recover the `L^2 / (√K T^(3/2))` perturbation order under `ρ_T = O(1 / (K^(1/4) T^(3/4)))`. See
`Papers/arxiv_2302_04083/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_04083

open Asymptotics Filter MeasureTheory
open scoped Matrix BigOperators

/-! ### 1. Homogeneity-to-variance bridge and scalar asymptotic helpers -/

section HomogeneityBridge

/-- Replaces the global variance parameter `σ_g` in `HasBoundedVariance` by the client gradient
homogeneity parameter `homogeneityParam (localObj 𝒟 F)` whenever `localObj 𝒟 F` has bounded
homogeneity. -/
theorem hasBoundedVariance_homogeneityParam {m d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {𝒟 : Fin m → Measure Ξ} {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {σ_l σ_g : ℝ}
    (hv : HasBoundedVariance 𝒟 F σ_l σ_g) (hbdd : HasBoundedHomogeneity (localObj 𝒟 F)) :
    HasBoundedVariance 𝒟 F σ_l (homogeneityParam (localObj 𝒟 F)) := by
  have hv' := hasBoundedVariance_iff.mp hv
  have hg := hasBoundedGlobalVariance_of_homogeneityParam hbdd
  exact hasBoundedVariance_iff.mpr
    ⟨hv'.1, (hasBoundedGlobalVariance_iff.mp hg).1, hv'.2.2.1, hv'.2.2.2.1, hv'.2.2.2.2.1,
      hv'.2.2.2.2.2.1, hv'.2.2.2.2.2.2.1, hg⟩

end HomogeneityBridge

section ScalarScheduleHelpers

private theorem eventually_stepSize_valid {K : ℕ} (hK : 1 ≤ K) {L c_η : ℝ}
    (hL : 0 < L) (hc : 0 < c_η) (ψ : ℝ)
    {η : ℕ → ℝ} (hη : ∀ T : ℕ, η T = c_η / (L * Real.sqrt ((K : ℝ) * (T : ℝ)))) :
    ∀ᶠ T : ℕ in atTop, 1 ≤ T ∧ 0 < η T ∧ η T * (K : ℝ) * L ≤ 1 / 10 ∧
      1024 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * ψ ≤ 1 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((10 * c_η) ^ 2 * (K : ℝ))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1024 * c_η ^ 2 * (K : ℝ) * ψ)
  refine eventually_atTop.mpr ⟨max 1 (max N₁ N₂), fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := le_trans (le_max_left 1 _) hT
  have hTN1 : (N₁ : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast le_trans (le_max_left N₁ N₂) (le_trans (le_max_right 1 _) hT)
  have hTN2 : (N₂ : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast le_trans (le_max_right N₁ N₂) (le_trans (le_max_right 1 _) hT)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hKT_pos : 0 < (K : ℝ) * (T : ℝ) := mul_pos hKpos hTpos
  have hsqrt_pos : 0 < Real.sqrt ((K : ℝ) * (T : ℝ)) := Real.sqrt_pos.mpr hKT_pos
  have hden_pos : 0 < L * Real.sqrt ((K : ℝ) * (T : ℝ)) := mul_pos hL hsqrt_pos
  have hη_pos : 0 < η T := by rw [hη T]; exact div_pos hc hden_pos
  have hprod : η T * (K : ℝ) * L = c_η * Real.sqrt (K : ℝ) / Real.sqrt (T : ℝ) := by
    rw [hη T, Real.sqrt_mul hKpos.le]
    have hL0 : L ≠ 0 := hL.ne'
    have hsK0 : Real.sqrt (K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hKpos).ne'
    have hsT0 : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hTpos).ne'
    have hsqK : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt hKpos.le
    field_simp [hL0, hsK0, hsT0]
    nlinarith [hsqK]
  have hprod_sq : (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 = c_η ^ 2 * (K : ℝ) / (T : ℝ) := by
    have heq : (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 = (η T * (K : ℝ) * L) ^ 2 := by ring
    rw [heq, hprod, div_pow, mul_pow, Real.sq_sqrt hKpos.le, Real.sq_sqrt hTpos.le]
  have hstep1 : η T * (K : ℝ) * L ≤ 1 / 10 := by
    rw [hprod, div_le_iff₀ (Real.sqrt_pos.mpr hTpos)]
    have hlt : (10 * c_η) ^ 2 * (K : ℝ) < (T : ℝ) := lt_of_lt_of_le hN₁ hTN1
    have hsq_le : (10 * c_η * Real.sqrt (K : ℝ)) ^ 2 ≤ (Real.sqrt (T : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hKpos.le, Real.sq_sqrt hTpos.le]
      exact hlt.le
    have habs := sq_le_sq.mp hsq_le
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (Real.sqrt_nonneg _)] at habs
    linarith
  have hstep2 : 1024 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * ψ ≤ 1 := by
    have heq : 1024 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * ψ =
        1024 * ((η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 2) * ψ := by ring
    rw [heq, hprod_sq]
    have heq2 : 1024 * (c_η ^ 2 * (K : ℝ) / (T : ℝ)) * ψ =
        (1024 * c_η ^ 2 * (K : ℝ) * ψ) / (T : ℝ) := by ring
    rw [heq2, div_le_iff₀ hTpos, one_mul]
    exact (lt_of_lt_of_le hN₂ hTN2).le
  exact ⟨hT1, hη_pos, hstep1, hstep2⟩

private theorem schedule_identities {K T : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T)
    {L c_η : ℝ} (hL : 0 < L) (hc : 0 < c_η)
    {η : ℕ → ℝ} (hη : ∀ S : ℕ, η S = c_η / (L * Real.sqrt ((K : ℝ) * (S : ℝ)))) :
    1 / (η T * (K : ℝ) * (T : ℝ)) =
        (1 / c_η) * (L / Real.sqrt ((K : ℝ) * (T : ℝ))) ∧
      η T * L = c_η / Real.sqrt ((K : ℝ) * (T : ℝ)) ∧
      (η T) ^ 2 * L ^ 2 = c_η ^ 2 / ((K : ℝ) * (T : ℝ)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hKT_pos : 0 < (K : ℝ) * (T : ℝ) := mul_pos hKpos hTpos
  have hsKT : 0 < Real.sqrt ((K : ℝ) * (T : ℝ)) := Real.sqrt_pos.mpr hKT_pos
  have hL0 : L ≠ 0 := hL.ne'
  have hc0 : c_η ≠ 0 := hc.ne'
  have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
  have hT0 : (T : ℝ) ≠ 0 := hTpos.ne'
  have hs0 : Real.sqrt ((K : ℝ) * (T : ℝ)) ≠ 0 := hsKT.ne'
  have hsq : Real.sqrt ((K : ℝ) * (T : ℝ)) * Real.sqrt ((K : ℝ) * (T : ℝ)) =
      (K : ℝ) * (T : ℝ) := Real.mul_self_sqrt hKT_pos.le
  refine ⟨?_, ?_, ?_⟩
  · rw [hη T]
    field_simp [hL0, hc0, hK0, hT0, hs0]
    nlinarith [hsq]
  · rw [hη T]
    field_simp [hL0, hs0]
  · have h2 : η T * L = c_η / Real.sqrt ((K : ℝ) * (T : ℝ)) := by
      rw [hη T]; field_simp [hL0, hs0]
    calc (η T) ^ 2 * L ^ 2 = (η T * L) ^ 2 := by ring
      _ = (c_η / Real.sqrt ((K : ℝ) * (T : ℝ))) ^ 2 := by rw [h2]
      _ = c_η ^ 2 / ((K : ℝ) * (T : ℝ)) := by rw [div_pow, Real.sq_sqrt hKT_pos.le]

private theorem rpow_three_quarters_sq (K T : ℕ) :
    ((K : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 =
      Real.sqrt (K : ℝ) * (T : ℝ) ^ ((3 : ℝ) / 2) := by
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  rw [mul_pow, ← Real.rpow_natCast ((K : ℝ) ^ ((1 : ℝ) / 4)) 2,
    ← Real.rpow_natCast ((T : ℝ) ^ ((3 : ℝ) / 4)) 2,
    ← Real.rpow_mul hK0, ← Real.rpow_mul hT0]
  norm_num [Real.sqrt_eq_rpow]

private theorem rpow_three_halves_pos {T : ℕ} (hT : 1 ≤ T) :
    0 < (T : ℝ) ^ ((3 : ℝ) / 2) :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hT) _

private theorem range_inf_le_Icc_inf {T : ℕ} (hT : 1 ≤ T) (g : ℕ → ℝ) :
    (Finset.range (T + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos T)⟩ g ≤
      (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT) g :=
  Finset.inf'_mono g (fun _ ht ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp ht).2))
    (Finset.nonempty_Icc.mpr hT)

end ScalarScheduleHelpers

/-! ### 2. Asymptotic convergence rates under `ρ_T = O(1 / √T)` and `ρ_T = O(K^(-1/4) * T^(-3/4))`
-/

section RateCorollaries

variable {m d : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]

/-- Repaired asymptotic convergence rate over `1 ≤ t ≤ T` for `DFedSAM-MGS` as `T → ∞` under
learning-rate schedule `η T = c_η / (L * √(K * T))` and perturbation schedule
`ρ =O[atTop] (1 / √T)`. -/
theorem dfedSAMMGS_rate_sqrt_inv {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ_l σ_g fStar c_η : ℝ} {K Q : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    {η ρ : ℕ → ℝ}
    (hm : 0 < m) (hK : 1 ≤ K) (hQ : 1 ≤ Q) (hL : 0 < L) (hc_η : 0 < c_η)
    (hW : IsGossipMatrix G W) (hx₀ : IsConsensusInit x₀)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hbdd : HasBoundedHomogeneity (localObj 𝒟 F))
    (hlow : IsLowerBoundedBy (globalObj 𝒟 F) fStar)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ)
    (hη : ∀ T : ℕ, η T = c_η / (L * Real.sqrt ((K : ℝ) * (T : ℝ))))
    (hρ_nn : ∀ T : ℕ, 0 ≤ ρ T)
    (hρ : ρ =O[atTop] fun T : ℕ ↦ 1 / Real.sqrt (T : ℝ)) :
    (fun T : ℕ ↦ if hT : 1 ≤ T then
        (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
          (expectedGradNormSq μ 𝒟 W F (η T) (ρ T) K Q ξ x₀)
      else 0) =O[atTop]
      fun T : ℕ ↦
        ((globalObj 𝒟 F (avgModel x₀) - fStar) * L + σ_l ^ 2) /
          Real.sqrt ((K : ℝ) * (T : ℝ)) +
        ((K : ℝ) * (homogeneityParam (localObj 𝒟 F) ^ 2 + σ_l ^ 2) + L ^ 2) / (T : ℝ) +
        phiMetric (spectralParam hW) m Q *
          ((K : ℝ) * homogeneityParam (localObj 𝒟 F) ^ 2 + σ_l ^ 2) / (T : ℝ) := by
  let β : ℝ := homogeneityParam (localObj 𝒟 F)
  let Δ : ℝ := globalObj 𝒟 F (avgModel x₀) - fStar
  let ψ : ℝ := spectralParam hW ^ (2 * Q) / (1 - spectralParam hW ^ Q) ^ 2
  let Φ : ℝ := phiMetric (spectralParam hW) m Q
  have hvβ : HasBoundedVariance 𝒟 F σ_l β := hasBoundedVariance_homogeneityParam hv hbdd
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr (isLowerBoundedBy_iff.mp hlow (avgModel x₀))
  have hΦ_nn : 0 ≤ Φ := phiMetric_nonneg (spectralParam_nonneg hW) m Q
  obtain ⟨C_ρ, hC_ρ_pos, hC_ρ_ev⟩ := hρ.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC_ρ_ev
  have hev_step := eventually_stepSize_valid hK hL hc_η ψ hη
  let C : ℝ := max 1 (max (16 / c_η + 64 * c_η)
    (max (768 * c_η ^ 2 + 288 * c_η ^ 2 +
      (72 + 2048 * c_η ^ 2 * (K : ℝ) * Φ) * C_ρ ^ 2) (2048 * c_η ^ 2)))
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hev_step, hC_ρ_ev] with T ⟨hT1, hη0, hη_loc, hη_net⟩ hρT
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
  have hT0 : (T : ℝ) ≠ 0 := hTpos.ne'
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have hρ_sq : (ρ T) ^ 2 ≤ C_ρ ^ 2 / (T : ℝ) := by
    rw [Real.norm_of_nonneg (hρ_nn T), Real.norm_of_nonneg (by positivity)] at hρT
    have hsq := pow_le_pow_left₀ (hρ_nn T) hρT 2
    rwa [mul_pow, div_pow, one_pow, Real.sq_sqrt hTpos.le, mul_one_div] at hsq
  obtain ⟨hid1, hid2, hid3⟩ := schedule_identities hK hT1 hL hc_η hη
  have hconv := dfedSAMMGS_convergence_Icc_phiMetric hm hK hQ hT1 hW hx₀ hs hvβ hlow hξ
    (hρ_nn T) hη0 hη_loc hη_net
  have hlhs_nn : 0 ≤ (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT1)
      (expectedGradNormSq μ 𝒟 W F (η T) (ρ T) K Q ξ x₀) :=
    Finset.le_inf' _ _ fun _ _ ↦ expectedGradNormSq_nonneg ..
  let R1 : ℝ := (Δ * L + σ_l ^ 2) / Real.sqrt ((K : ℝ) * (T : ℝ))
  let R2 : ℝ := ((K : ℝ) * (β ^ 2 + σ_l ^ 2) + L ^ 2) / (T : ℝ)
  let R3 : ℝ := Φ * ((K : ℝ) * β ^ 2 + σ_l ^ 2) / (T : ℝ)
  have hR1_nn : 0 ≤ R1 := by dsimp [R1]; positivity
  have hR2_nn : 0 ≤ R2 := by dsimp [R2]; positivity
  have hR3_nn : 0 ≤ R3 := by dsimp [R3]; positivity
  have hrhs_nn : 0 ≤ R1 + R2 + R3 := by positivity
  simp only [hT1, ↓reduceDIte]
  rw [Real.norm_of_nonneg hlhs_nn, Real.norm_of_nonneg hrhs_nn]
  have hC1 : 16 / c_η + 64 * c_η ≤ C := le_trans (le_max_left _ _) (le_max_right 1 _)
  have hC2 : 768 * c_η ^ 2 + 288 * c_η ^ 2 +
      (72 + 2048 * c_η ^ 2 * (K : ℝ) * Φ) * C_ρ ^ 2 ≤ C :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right 1 _))
  have hC3 : 2048 * c_η ^ 2 ≤ C :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right 1 _))
  have ht1 : 16 * Δ / (η T * (K : ℝ) * (T : ℝ)) + 64 * (η T) * L * σ_l ^ 2 ≤ C * R1 := by
    have heq : 16 * Δ / (η T * (K : ℝ) * (T : ℝ)) + 64 * (η T) * L * σ_l ^ 2 =
        (16 / c_η) * (Δ * L / Real.sqrt ((K : ℝ) * (T : ℝ))) +
        (64 * c_η) * (σ_l ^ 2 / Real.sqrt ((K : ℝ) * (T : ℝ))) := by
      rw [show 16 * Δ / (η T * (K : ℝ) * (T : ℝ)) =
          16 * Δ * (1 / (η T * (K : ℝ) * (T : ℝ))) by ring,
        show 64 * η T * L * σ_l ^ 2 = 64 * (η T * L) * σ_l ^ 2 by ring, hid1, hid2]
      ring
    have hsplit : C * R1 = C * (Δ * L / Real.sqrt ((K : ℝ) * (T : ℝ))) +
        C * (σ_l ^ 2 / Real.sqrt ((K : ℝ) * (T : ℝ))) := by dsimp [R1]; rw [add_div, mul_add]
    have ha := mul_le_mul_of_nonneg_right
      (show 16 / c_η ≤ C by linarith [hc_η])
      (show 0 ≤ Δ * L / Real.sqrt ((K : ℝ) * (T : ℝ)) by positivity)
    have hb := mul_le_mul_of_nonneg_right
      (show 64 * c_η ≤ C by linarith [div_pos (by norm_num : (0 : ℝ) < 16) hc_η])
      (show 0 ≤ σ_l ^ 2 / Real.sqrt ((K : ℝ) * (T : ℝ)) by positivity)
    linarith
  have ht2 : 288 * (η T) ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
      768 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * β ^ 2 +
      72 * L ^ 2 * (ρ T) ^ 2 +
      Φ * (2048 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * (ρ T) ^ 2) ≤ C * R2 := by
    have hsigl : 288 * (η T) ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 ≤
        C * ((K : ℝ) * σ_l ^ 2 / (T : ℝ)) := by
      have heq : 288 * (η T) ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 =
          (288 * c_η ^ 2) * (σ_l ^ 2 / (T : ℝ)) := by
        calc 288 * (η T) ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2
            = 288 * ((η T) ^ 2 * L ^ 2) * (K : ℝ) * σ_l ^ 2 := by ring
          _ = 288 * (c_η ^ 2 / ((K : ℝ) * (T : ℝ))) * (K : ℝ) ^ 2 / (K : ℝ) * σ_l ^ 2 := by
              rw [hid3]; field_simp [hK0, hT0]
          _ = (288 * c_η ^ 2) * (σ_l ^ 2 / (T : ℝ)) := by field_simp [hK0, hT0]
      rw [heq]
      have h1 : σ_l ^ 2 / (T : ℝ) ≤ (K : ℝ) * σ_l ^ 2 / (T : ℝ) :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) hK_ge1) hTpos.le
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 288 * c_η ^ 2 by positivity)
      have hnonneg_extra : 0 ≤ (72 + 2048 * c_η ^ 2 * (K : ℝ) * Φ) * C_ρ ^ 2 := by positivity
      have h288 : 288 * c_η ^ 2 ≤ C := by linarith [sq_nonneg c_η, hnonneg_extra, hC2]
      have h3 := mul_le_mul_of_nonneg_right h288
        (show 0 ≤ (K : ℝ) * σ_l ^ 2 / (T : ℝ) by positivity)
      linarith
    have hbeta : 768 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * β ^ 2 ≤
        C * ((K : ℝ) * β ^ 2 / (T : ℝ)) := by
      have heq : 768 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * β ^ 2 =
          (768 * c_η ^ 2) * ((K : ℝ) * β ^ 2 / (T : ℝ)) := by
        calc 768 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * β ^ 2
            = 768 * ((η T) ^ 2 * L ^ 2) * (K : ℝ) ^ 2 * β ^ 2 := by ring
          _ = 768 * (c_η ^ 2 / ((K : ℝ) * (T : ℝ))) * (K : ℝ) ^ 2 * β ^ 2 := by rw [hid3]
          _ = (768 * c_η ^ 2) * ((K : ℝ) * β ^ 2 / (T : ℝ)) := by field_simp [hK0, hT0]
      rw [heq]
      have hnonneg_extra : 0 ≤ (72 + 2048 * c_η ^ 2 * (K : ℝ) * Φ) * C_ρ ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg c_η, hnonneg_extra, hC2])
        (by positivity)
    have hrho_sum : 72 * L ^ 2 * (ρ T) ^ 2 +
        Φ * (2048 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * (ρ T) ^ 2) ≤
        C * (L ^ 2 / (T : ℝ)) := by
      have heq2 : Φ * (2048 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * (ρ T) ^ 2) =
          (2048 * c_η ^ 2 * (K : ℝ) * Φ / (T : ℝ)) * (L ^ 2 * (ρ T) ^ 2) := by
        calc Φ * (2048 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * (ρ T) ^ 2)
            = 2048 * Φ * ((η T) ^ 2 * L ^ 2) * (K : ℝ) ^ 2 * L ^ 2 * (ρ T) ^ 2 := by ring
          _ = 2048 * Φ * (c_η ^ 2 / ((K : ℝ) * (T : ℝ))) * (K : ℝ) ^ 2 * L ^ 2 * (ρ T) ^ 2 := by
              rw [hid3]
          _ = (2048 * c_η ^ 2 * (K : ℝ) * Φ / (T : ℝ)) * (L ^ 2 * (ρ T) ^ 2) := by
              field_simp [hK0, hT0]
      have hdiv_le : 2048 * c_η ^ 2 * (K : ℝ) * Φ / (T : ℝ) ≤
          2048 * c_η ^ 2 * (K : ℝ) * Φ :=
        div_le_self (by positivity) hT_ge1
      have h1 := mul_le_mul_of_nonneg_right hdiv_le (show 0 ≤ L ^ 2 * (ρ T) ^ 2 by positivity)
      have h2 := mul_le_mul_of_nonneg_left hρ_sq
        (show 0 ≤ (72 + 2048 * c_η ^ 2 * (K : ℝ) * Φ) * L ^ 2 by positivity)
      have h3 : (72 + 2048 * c_η ^ 2 * (K : ℝ) * Φ) * L ^ 2 * (C_ρ ^ 2 / (T : ℝ)) =
          ((72 + 2048 * c_η ^ 2 * (K : ℝ) * Φ) * C_ρ ^ 2) * (L ^ 2 / (T : ℝ)) := by ring
      have h4 := mul_le_mul_of_nonneg_right hC2 (show 0 ≤ L ^ 2 / (T : ℝ) by positivity)
      have h5 : 72 * L ^ 2 * (ρ T) ^ 2 +
          (2048 * c_η ^ 2 * (K : ℝ) * Φ) * (L ^ 2 * (ρ T) ^ 2) =
          (72 + 2048 * c_η ^ 2 * (K : ℝ) * Φ) * L ^ 2 * (ρ T) ^ 2 := by ring
      have hnonneg72 : 0 ≤ (768 * c_η ^ 2 + 288 * c_η ^ 2) * (L ^ 2 / (T : ℝ)) := by positivity
      have hmul_c : (768 * c_η ^ 2 + 288 * c_η ^ 2 +
          (72 + 2048 * c_η ^ 2 * (K : ℝ) * Φ) * C_ρ ^ 2) * (L ^ 2 / (T : ℝ)) =
          (768 * c_η ^ 2 + 288 * c_η ^ 2) * (L ^ 2 / (T : ℝ)) +
          ((72 + 2048 * c_η ^ 2 * (K : ℝ) * Φ) * C_ρ ^ 2) * (L ^ 2 / (T : ℝ)) := by ring
      linarith
    have hsplit : C * R2 = C * ((K : ℝ) * β ^ 2 / (T : ℝ)) +
        C * ((K : ℝ) * σ_l ^ 2 / (T : ℝ)) + C * (L ^ 2 / (T : ℝ)) := by
      dsimp [R2]; field_simp [hT0]
    linarith
  have ht3 : Φ * (768 * (η T) ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
      2048 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * β ^ 2) ≤ C * R3 := by
    have heq : Φ * (768 * (η T) ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
        2048 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * β ^ 2) =
        (768 * c_η ^ 2) * (Φ * σ_l ^ 2 / (T : ℝ)) +
        (2048 * c_η ^ 2) * (Φ * (K : ℝ) * β ^ 2 / (T : ℝ)) := by
      calc Φ * (768 * (η T) ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
            2048 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * β ^ 2)
          = 768 * Φ * ((η T) ^ 2 * L ^ 2) * (K : ℝ) * σ_l ^ 2 +
            2048 * Φ * ((η T) ^ 2 * L ^ 2) * (K : ℝ) ^ 2 * β ^ 2 := by ring
        _ = 768 * Φ * (c_η ^ 2 / ((K : ℝ) * (T : ℝ))) * (K : ℝ) * σ_l ^ 2 +
            2048 * Φ * (c_η ^ 2 / ((K : ℝ) * (T : ℝ))) * (K : ℝ) ^ 2 * β ^ 2 := by rw [hid3]
        _ = (768 * c_η ^ 2) * (Φ * σ_l ^ 2 / (T : ℝ)) +
            (2048 * c_η ^ 2) * (Φ * (K : ℝ) * β ^ 2 / (T : ℝ)) := by field_simp [hK0, hT0]
    have hsplit : C * R3 = C * (Φ * (K : ℝ) * β ^ 2 / (T : ℝ)) +
        C * (Φ * σ_l ^ 2 / (T : ℝ)) := by dsimp [R3]; field_simp [hT0]
    have ha := mul_le_mul_of_nonneg_right
      (show 768 * c_η ^ 2 ≤ C by linarith [sq_nonneg c_η, hC3])
      (show 0 ≤ Φ * σ_l ^ 2 / (T : ℝ) by positivity)
    have hb := mul_le_mul_of_nonneg_right hC3
      (show 0 ≤ Φ * (K : ℝ) * β ^ 2 / (T : ℝ) by positivity)
    linarith
  have hphi_split : Φ * (2048 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * (ρ T) ^ 2 +
      768 * (η T) ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
      2048 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * β ^ 2) =
      Φ * (2048 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * (ρ T) ^ 2) +
      Φ * (768 * (η T) ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
        2048 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * β ^ 2) := by ring
  dsimp only [Δ, β, Φ] at hconv ht1 ht2 ht3 hphi_split
  linarith

/-- Repaired asymptotic convergence rate over `1 ≤ t ≤ T` for single-gossip `DFedSAM` (`Q = 1`) as
`T → ∞` under `η T = c_η / (L * √(K * T))` and `ρ =O[atTop] (1 / √T)`. -/
theorem dfedSAM_rate_sqrt_inv {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ_l σ_g fStar c_η : ℝ} {K : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    {η ρ : ℕ → ℝ}
    (hm : 0 < m) (hK : 1 ≤ K) (hL : 0 < L) (hc_η : 0 < c_η)
    (hW : IsGossipMatrix G W) (hx₀ : IsConsensusInit x₀)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hbdd : HasBoundedHomogeneity (localObj 𝒟 F))
    (hlow : IsLowerBoundedBy (globalObj 𝒟 F) fStar)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ)
    (hη : ∀ T : ℕ, η T = c_η / (L * Real.sqrt ((K : ℝ) * (T : ℝ))))
    (hρ_nn : ∀ T : ℕ, 0 ≤ ρ T)
    (hρ : ρ =O[atTop] fun T : ℕ ↦ 1 / Real.sqrt (T : ℝ)) :
    (fun T : ℕ ↦ if hT : 1 ≤ T then
        (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
          (expectedGradNormSq μ 𝒟 W F (η T) (ρ T) K 1 ξ x₀)
      else 0) =O[atTop]
      fun T : ℕ ↦
        ((globalObj 𝒟 F (avgModel x₀) - fStar) * L + σ_l ^ 2) /
          Real.sqrt ((K : ℝ) * (T : ℝ)) +
        ((K : ℝ) * (homogeneityParam (localObj 𝒟 F) ^ 2 + σ_l ^ 2) + L ^ 2) / (T : ℝ) +
        ((K : ℝ) * homogeneityParam (localObj 𝒟 F) ^ 2 + σ_l ^ 2) /
          ((1 - spectralParam hW) ^ 2 * (T : ℝ)) := by
  have hbase := dfedSAMMGS_rate_sqrt_inv hm hK (Q := 1) le_rfl hL hc_η hW hx₀ hs hv hbdd hlow hξ
    hη hρ_nn hρ
  refine hbase.trans (Asymptotics.isBigO_iff.mpr ⟨4, ?_⟩)
  filter_upwards [eventually_ge_atTop 1] with T hT1
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hΔ_nn : 0 ≤ globalObj 𝒟 F (avgModel x₀) - fStar :=
    sub_nonneg.mpr (isLowerBoundedBy_iff.mp hlow (avgModel x₀))
  have hphi := phiMetric_one_le (spectralParam_lt_one hW) m
  have hphi_nn := phiMetric_nonneg (spectralParam_nonneg hW) m 1
  have hgap_pos : 0 < (1 - spectralParam hW) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (spectralParam_lt_one hW))
  let A : ℝ := ((globalObj 𝒟 F (avgModel x₀) - fStar) * L + σ_l ^ 2) /
      Real.sqrt ((K : ℝ) * (T : ℝ)) +
    ((K : ℝ) * (homogeneityParam (localObj 𝒟 F) ^ 2 + σ_l ^ 2) + L ^ 2) / (T : ℝ)
  let V : ℝ := (K : ℝ) * homogeneityParam (localObj 𝒟 F) ^ 2 + σ_l ^ 2
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hV_nn : 0 ≤ V := by dsimp [V]; positivity
  have hl_nn : 0 ≤ A + phiMetric (spectralParam hW) m 1 * V / (T : ℝ) := by positivity
  have hr_nn : 0 ≤ A + V / ((1 - spectralParam hW) ^ 2 * (T : ℝ)) := by positivity
  rw [Real.norm_of_nonneg hl_nn, Real.norm_of_nonneg hr_nn]
  have hterm : phiMetric (spectralParam hW) m 1 * V / (T : ℝ) ≤
      4 * (V / ((1 - spectralParam hW) ^ 2 * (T : ℝ))) := by
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hphi hV_nn) hTpos.le
    have h2 : 4 / (1 - spectralParam hW) ^ 2 * V / (T : ℝ) =
        4 * (V / ((1 - spectralParam hW) ^ 2 * (T : ℝ))) := by
      field_simp [hgap_pos.ne', hTpos.ne']
    linarith
  linarith

/-- Repaired asymptotic convergence rate over `Finset.range (T + 1)` for `DFedSAM-MGS` under
`η T = c_η / (L * √(K * T))` and `ρ =O[atTop] (1 / √T)`. -/
theorem dfedSAMMGS_rate_sqrt_inv_range {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ_l σ_g fStar c_η : ℝ} {K Q : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    {η ρ : ℕ → ℝ}
    (hm : 0 < m) (hK : 1 ≤ K) (hQ : 1 ≤ Q) (hL : 0 < L) (hc_η : 0 < c_η)
    (hW : IsGossipMatrix G W) (hx₀ : IsConsensusInit x₀)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hbdd : HasBoundedHomogeneity (localObj 𝒟 F))
    (hlow : IsLowerBoundedBy (globalObj 𝒟 F) fStar)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ)
    (hη : ∀ T : ℕ, η T = c_η / (L * Real.sqrt ((K : ℝ) * (T : ℝ))))
    (hρ_nn : ∀ T : ℕ, 0 ≤ ρ T)
    (hρ : ρ =O[atTop] fun T : ℕ ↦ 1 / Real.sqrt (T : ℝ)) :
    (fun T : ℕ ↦ (Finset.range (T + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos T)⟩
        (expectedGradNormSq μ 𝒟 W F (η T) (ρ T) K Q ξ x₀)) =O[atTop]
      fun T : ℕ ↦
        ((globalObj 𝒟 F (avgModel x₀) - fStar) * L + σ_l ^ 2) /
          Real.sqrt ((K : ℝ) * (T : ℝ)) +
        ((K : ℝ) * (homogeneityParam (localObj 𝒟 F) ^ 2 + σ_l ^ 2) + L ^ 2) / (T : ℝ) +
        phiMetric (spectralParam hW) m Q *
          ((K : ℝ) * homogeneityParam (localObj 𝒟 F) ^ 2 + σ_l ^ 2) / (T : ℝ) := by
  refine (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩).trans
    (dfedSAMMGS_rate_sqrt_inv hm hK hQ hL hc_η hW hx₀ hs hv hbdd hlow hξ hη hρ_nn hρ)
  filter_upwards [eventually_ge_atTop 1] with T hT1
  have hl_nn : 0 ≤ (Finset.range (T + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos T)⟩
      (expectedGradNormSq μ 𝒟 W F (η T) (ρ T) K Q ξ x₀) :=
    Finset.le_inf' _ _ fun _ _ ↦ expectedGradNormSq_nonneg ..
  have hr_nn : 0 ≤ (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT1)
      (expectedGradNormSq μ 𝒟 W F (η T) (ρ T) K Q ξ x₀) :=
    Finset.le_inf' _ _ fun _ _ ↦ expectedGradNormSq_nonneg ..
  simp only [hT1, ↓reduceDIte, one_mul, Real.norm_of_nonneg hl_nn, Real.norm_of_nonneg hr_nn]
  exact range_inf_le_Icc_inf hT1 _

/-- Repaired asymptotic convergence rate over `Finset.range (T + 1)` for single-gossip `DFedSAM`
(`Q = 1`) under `η T = c_η / (L * √(K * T))` and `ρ =O[atTop] (1 / √T)`. -/
theorem dfedSAM_rate_sqrt_inv_range {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ_l σ_g fStar c_η : ℝ} {K : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    {η ρ : ℕ → ℝ}
    (hm : 0 < m) (hK : 1 ≤ K) (hL : 0 < L) (hc_η : 0 < c_η)
    (hW : IsGossipMatrix G W) (hx₀ : IsConsensusInit x₀)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hbdd : HasBoundedHomogeneity (localObj 𝒟 F))
    (hlow : IsLowerBoundedBy (globalObj 𝒟 F) fStar)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ)
    (hη : ∀ T : ℕ, η T = c_η / (L * Real.sqrt ((K : ℝ) * (T : ℝ))))
    (hρ_nn : ∀ T : ℕ, 0 ≤ ρ T)
    (hρ : ρ =O[atTop] fun T : ℕ ↦ 1 / Real.sqrt (T : ℝ)) :
    (fun T : ℕ ↦ (Finset.range (T + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos T)⟩
        (expectedGradNormSq μ 𝒟 W F (η T) (ρ T) K 1 ξ x₀)) =O[atTop]
      fun T : ℕ ↦
        ((globalObj 𝒟 F (avgModel x₀) - fStar) * L + σ_l ^ 2) /
          Real.sqrt ((K : ℝ) * (T : ℝ)) +
        ((K : ℝ) * (homogeneityParam (localObj 𝒟 F) ^ 2 + σ_l ^ 2) + L ^ 2) / (T : ℝ) +
        ((K : ℝ) * homogeneityParam (localObj 𝒟 F) ^ 2 + σ_l ^ 2) /
          ((1 - spectralParam hW) ^ 2 * (T : ℝ)) := by
  refine (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩).trans
    (dfedSAM_rate_sqrt_inv hm hK hL hc_η hW hx₀ hs hv hbdd hlow hξ hη hρ_nn hρ)
  filter_upwards [eventually_ge_atTop 1] with T hT1
  have hl_nn : 0 ≤ (Finset.range (T + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos T)⟩
      (expectedGradNormSq μ 𝒟 W F (η T) (ρ T) K 1 ξ x₀) :=
    Finset.le_inf' _ _ fun _ _ ↦ expectedGradNormSq_nonneg ..
  have hr_nn : 0 ≤ (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT1)
      (expectedGradNormSq μ 𝒟 W F (η T) (ρ T) K 1 ξ x₀) :=
    Finset.le_inf' _ _ fun _ _ ↦ expectedGradNormSq_nonneg ..
  simp only [hT1, ↓reduceDIte, one_mul, Real.norm_of_nonneg hl_nn, Real.norm_of_nonneg hr_nn]
  exact range_inf_le_Icc_inf hT1 _

/-- Asymptotic convergence rate over `1 ≤ t ≤ T` for `DFedSAM-MGS` under accelerated perturbation
schedule `ρ =O[atTop] (1 / (K^(1/4) * T^(3/4)))`, recovering the exact
`L ^ 2 / (√K * T ^ (3 / 2))` perturbation rate. -/
theorem dfedSAMMGS_rate_three_quarters {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ_l σ_g fStar c_η : ℝ} {K Q : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    {η ρ : ℕ → ℝ}
    (hm : 0 < m) (hK : 1 ≤ K) (hQ : 1 ≤ Q) (hL : 0 < L) (hc_η : 0 < c_η)
    (hW : IsGossipMatrix G W) (hx₀ : IsConsensusInit x₀)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hbdd : HasBoundedHomogeneity (localObj 𝒟 F))
    (hlow : IsLowerBoundedBy (globalObj 𝒟 F) fStar)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ)
    (hη : ∀ T : ℕ, η T = c_η / (L * Real.sqrt ((K : ℝ) * (T : ℝ))))
    (hρ_nn : ∀ T : ℕ, 0 ≤ ρ T)
    (hρ : ρ =O[atTop] fun T : ℕ ↦ 1 / ((K : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((3 : ℝ) / 4))) :
    (fun T : ℕ ↦ if hT : 1 ≤ T then
        (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
          (expectedGradNormSq μ 𝒟 W F (η T) (ρ T) K Q ξ x₀)
      else 0) =O[atTop]
      fun T : ℕ ↦
        ((globalObj 𝒟 F (avgModel x₀) - fStar) * L + σ_l ^ 2) /
          Real.sqrt ((K : ℝ) * (T : ℝ)) +
        (K : ℝ) * (homogeneityParam (localObj 𝒟 F) ^ 2 + σ_l ^ 2) / (T : ℝ) +
        L ^ 2 / (Real.sqrt (K : ℝ) * (T : ℝ) ^ ((3 : ℝ) / 2)) +
        phiMetric (spectralParam hW) m Q *
          ((K : ℝ) * homogeneityParam (localObj 𝒟 F) ^ 2 + σ_l ^ 2) / (T : ℝ) := by
  let β : ℝ := homogeneityParam (localObj 𝒟 F)
  let Δ : ℝ := globalObj 𝒟 F (avgModel x₀) - fStar
  let ψ : ℝ := spectralParam hW ^ (2 * Q) / (1 - spectralParam hW ^ Q) ^ 2
  let Φ : ℝ := phiMetric (spectralParam hW) m Q
  have hvβ : HasBoundedVariance 𝒟 F σ_l β := hasBoundedVariance_homogeneityParam hv hbdd
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr (isLowerBoundedBy_iff.mp hlow (avgModel x₀))
  have hΦ_nn : 0 ≤ Φ := phiMetric_nonneg (spectralParam_nonneg hW) m Q
  obtain ⟨C_ρ, hC_ρ_pos, hC_ρ_ev⟩ := hρ.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC_ρ_ev
  have hev_step := eventually_stepSize_valid hK hL hc_η ψ hη
  let C : ℝ := max 1 (max (16 / c_η + 64 * c_η)
    (max (768 * c_η ^ 2 + 288 * c_η ^ 2)
      (max ((72 + 2048 * c_η ^ 2 * (K : ℝ) * Φ) * C_ρ ^ 2) (2048 * c_η ^ 2))))
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hev_step, hC_ρ_ev] with T ⟨hT1, hη0, hη_loc, hη_net⟩ hρT
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
  have hT0 : (T : ℝ) ≠ 0 := hTpos.ne'
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have hT32_pos : 0 < (T : ℝ) ^ ((3 : ℝ) / 2) := rpow_three_halves_pos hT1
  have hρ_sq : (ρ T) ^ 2 ≤ C_ρ ^ 2 / (Real.sqrt (K : ℝ) * (T : ℝ) ^ ((3 : ℝ) / 2)) := by
    have hrhs_pos : 0 < 1 / ((K : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((3 : ℝ) / 4)) :=
      div_pos zero_lt_one (mul_pos (Real.rpow_pos_of_pos hKpos _) (Real.rpow_pos_of_pos hTpos _))
    rw [Real.norm_of_nonneg (hρ_nn T), Real.norm_of_nonneg hrhs_pos.le] at hρT
    have hsq := pow_le_pow_left₀ (hρ_nn T) hρT 2
    rwa [mul_pow, div_pow, one_pow, rpow_three_quarters_sq K T, mul_one_div] at hsq
  obtain ⟨hid1, hid2, hid3⟩ := schedule_identities hK hT1 hL hc_η hη
  have hconv := dfedSAMMGS_convergence_Icc_phiMetric hm hK hQ hT1 hW hx₀ hs hvβ hlow hξ
    (hρ_nn T) hη0 hη_loc hη_net
  have hlhs_nn : 0 ≤ (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT1)
      (expectedGradNormSq μ 𝒟 W F (η T) (ρ T) K Q ξ x₀) :=
    Finset.le_inf' _ _ fun _ _ ↦ expectedGradNormSq_nonneg ..
  let R1 : ℝ := (Δ * L + σ_l ^ 2) / Real.sqrt ((K : ℝ) * (T : ℝ))
  let R2 : ℝ := (K : ℝ) * (β ^ 2 + σ_l ^ 2) / (T : ℝ)
  let Rρ : ℝ := L ^ 2 / (Real.sqrt (K : ℝ) * (T : ℝ) ^ ((3 : ℝ) / 2))
  let R3 : ℝ := Φ * ((K : ℝ) * β ^ 2 + σ_l ^ 2) / (T : ℝ)
  have hR1_nn : 0 ≤ R1 := by dsimp [R1]; positivity
  have hR2_nn : 0 ≤ R2 := by dsimp [R2]; positivity
  have hRρ_nn : 0 ≤ Rρ := by dsimp [Rρ]; positivity
  have hR3_nn : 0 ≤ R3 := by dsimp [R3]; positivity
  have hrhs_nn : 0 ≤ R1 + R2 + Rρ + R3 := by positivity
  simp only [hT1, ↓reduceDIte]
  rw [Real.norm_of_nonneg hlhs_nn, Real.norm_of_nonneg hrhs_nn]
  have hC1 : 16 / c_η + 64 * c_η ≤ C := le_trans (le_max_left _ _) (le_max_right 1 _)
  have hC2 : 768 * c_η ^ 2 + 288 * c_η ^ 2 ≤ C :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right 1 _))
  have hCρ : (72 + 2048 * c_η ^ 2 * (K : ℝ) * Φ) * C_ρ ^ 2 ≤ C :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right 1 _)))
  have hC3 : 2048 * c_η ^ 2 ≤ C :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right 1 _)))
  have ht1 : 16 * Δ / (η T * (K : ℝ) * (T : ℝ)) + 64 * (η T) * L * σ_l ^ 2 ≤ C * R1 := by
    have heq : 16 * Δ / (η T * (K : ℝ) * (T : ℝ)) + 64 * (η T) * L * σ_l ^ 2 =
        (16 / c_η) * (Δ * L / Real.sqrt ((K : ℝ) * (T : ℝ))) +
        (64 * c_η) * (σ_l ^ 2 / Real.sqrt ((K : ℝ) * (T : ℝ))) := by
      rw [show 16 * Δ / (η T * (K : ℝ) * (T : ℝ)) =
          16 * Δ * (1 / (η T * (K : ℝ) * (T : ℝ))) by ring,
        show 64 * η T * L * σ_l ^ 2 = 64 * (η T * L) * σ_l ^ 2 by ring, hid1, hid2]
      ring
    have hsplit : C * R1 = C * (Δ * L / Real.sqrt ((K : ℝ) * (T : ℝ))) +
        C * (σ_l ^ 2 / Real.sqrt ((K : ℝ) * (T : ℝ))) := by dsimp [R1]; rw [add_div, mul_add]
    have ha := mul_le_mul_of_nonneg_right (show 16 / c_η ≤ C by linarith [hc_η])
      (show 0 ≤ Δ * L / Real.sqrt ((K : ℝ) * (T : ℝ)) by positivity)
    have hb := mul_le_mul_of_nonneg_right
      (show 64 * c_η ≤ C by linarith [div_pos (by norm_num : (0 : ℝ) < 16) hc_η])
      (show 0 ≤ σ_l ^ 2 / Real.sqrt ((K : ℝ) * (T : ℝ)) by positivity)
    linarith
  have ht2 : 288 * (η T) ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
      768 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * β ^ 2 ≤ C * R2 := by
    have hsigl : 288 * (η T) ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 ≤
        C * ((K : ℝ) * σ_l ^ 2 / (T : ℝ)) := by
      have heq : 288 * (η T) ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 =
          (288 * c_η ^ 2) * (σ_l ^ 2 / (T : ℝ)) := by
        calc 288 * (η T) ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2
            = 288 * ((η T) ^ 2 * L ^ 2) * (K : ℝ) * σ_l ^ 2 := by ring
          _ = 288 * (c_η ^ 2 / ((K : ℝ) * (T : ℝ))) * (K : ℝ) * σ_l ^ 2 := by rw [hid3]
          _ = (288 * c_η ^ 2) * (σ_l ^ 2 / (T : ℝ)) := by field_simp [hK0, hT0]
      rw [heq]
      have h1 : σ_l ^ 2 / (T : ℝ) ≤ (K : ℝ) * σ_l ^ 2 / (T : ℝ) :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) hK_ge1) hTpos.le
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 288 * c_η ^ 2 by positivity)
      have h3 := mul_le_mul_of_nonneg_right (show 288 * c_η ^ 2 ≤ C by linarith [sq_nonneg c_η])
        (show 0 ≤ (K : ℝ) * σ_l ^ 2 / (T : ℝ) by positivity)
      linarith
    have hbeta : 768 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * β ^ 2 ≤
        C * ((K : ℝ) * β ^ 2 / (T : ℝ)) := by
      have heq : 768 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * β ^ 2 =
          (768 * c_η ^ 2) * ((K : ℝ) * β ^ 2 / (T : ℝ)) := by
        calc 768 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * β ^ 2
            = 768 * ((η T) ^ 2 * L ^ 2) * (K : ℝ) ^ 2 * β ^ 2 := by ring
          _ = 768 * (c_η ^ 2 / ((K : ℝ) * (T : ℝ))) * (K : ℝ) ^ 2 * β ^ 2 := by rw [hid3]
          _ = (768 * c_η ^ 2) * ((K : ℝ) * β ^ 2 / (T : ℝ)) := by field_simp [hK0, hT0]
      rw [heq]
      exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg c_η]) (by positivity)
    have hsplit : C * R2 = C * ((K : ℝ) * β ^ 2 / (T : ℝ)) +
        C * ((K : ℝ) * σ_l ^ 2 / (T : ℝ)) := by dsimp [R2]; field_simp [hT0]
    linarith
  have htρ : 72 * L ^ 2 * (ρ T) ^ 2 +
      Φ * (2048 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * (ρ T) ^ 2) ≤ C * Rρ := by
    have heq2 : Φ * (2048 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * (ρ T) ^ 2) =
        (2048 * c_η ^ 2 * (K : ℝ) * Φ / (T : ℝ)) * (L ^ 2 * (ρ T) ^ 2) := by
      calc Φ * (2048 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * (ρ T) ^ 2)
          = 2048 * Φ * ((η T) ^ 2 * L ^ 2) * (K : ℝ) ^ 2 * L ^ 2 * (ρ T) ^ 2 := by ring
        _ = 2048 * Φ * (c_η ^ 2 / ((K : ℝ) * (T : ℝ))) * (K : ℝ) ^ 2 * L ^ 2 * (ρ T) ^ 2 := by
            rw [hid3]
        _ = (2048 * c_η ^ 2 * (K : ℝ) * Φ / (T : ℝ)) * (L ^ 2 * (ρ T) ^ 2) := by
            field_simp [hK0, hT0]
    have hdiv_le : 2048 * c_η ^ 2 * (K : ℝ) * Φ / (T : ℝ) ≤
        2048 * c_η ^ 2 * (K : ℝ) * Φ := div_le_self (by positivity) hT_ge1
    have h1 := mul_le_mul_of_nonneg_right hdiv_le (show 0 ≤ L ^ 2 * (ρ T) ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hρ_sq
      (show 0 ≤ (72 + 2048 * c_η ^ 2 * (K : ℝ) * Φ) * L ^ 2 by positivity)
    have h3 : (72 + 2048 * c_η ^ 2 * (K : ℝ) * Φ) * L ^ 2 *
        (C_ρ ^ 2 / (Real.sqrt (K : ℝ) * (T : ℝ) ^ ((3 : ℝ) / 2))) =
        ((72 + 2048 * c_η ^ 2 * (K : ℝ) * Φ) * C_ρ ^ 2) * Rρ := by dsimp [Rρ]; ring
    have h4 := mul_le_mul_of_nonneg_right hCρ hRρ_nn
    have h5 : 72 * L ^ 2 * (ρ T) ^ 2 +
        (2048 * c_η ^ 2 * (K : ℝ) * Φ) * (L ^ 2 * (ρ T) ^ 2) =
        (72 + 2048 * c_η ^ 2 * (K : ℝ) * Φ) * L ^ 2 * (ρ T) ^ 2 := by ring
    linarith
  have ht3 : Φ * (768 * (η T) ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
      2048 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * β ^ 2) ≤ C * R3 := by
    have heq : Φ * (768 * (η T) ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
        2048 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * β ^ 2) =
        (768 * c_η ^ 2) * (Φ * σ_l ^ 2 / (T : ℝ)) +
        (2048 * c_η ^ 2) * (Φ * (K : ℝ) * β ^ 2 / (T : ℝ)) := by
      calc Φ * (768 * (η T) ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
            2048 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * β ^ 2)
          = 768 * Φ * ((η T) ^ 2 * L ^ 2) * (K : ℝ) * σ_l ^ 2 +
            2048 * Φ * ((η T) ^ 2 * L ^ 2) * (K : ℝ) ^ 2 * β ^ 2 := by ring
        _ = 768 * Φ * (c_η ^ 2 / ((K : ℝ) * (T : ℝ))) * (K : ℝ) * σ_l ^ 2 +
            2048 * Φ * (c_η ^ 2 / ((K : ℝ) * (T : ℝ))) * (K : ℝ) ^ 2 * β ^ 2 := by rw [hid3]
        _ = (768 * c_η ^ 2) * (Φ * σ_l ^ 2 / (T : ℝ)) +
            (2048 * c_η ^ 2) * (Φ * (K : ℝ) * β ^ 2 / (T : ℝ)) := by field_simp [hK0, hT0]
    have hsplit : C * R3 = C * (Φ * (K : ℝ) * β ^ 2 / (T : ℝ)) +
        C * (Φ * σ_l ^ 2 / (T : ℝ)) := by dsimp [R3]; field_simp [hT0]
    have ha := mul_le_mul_of_nonneg_right
      (show 768 * c_η ^ 2 ≤ C by linarith [sq_nonneg c_η, hC3])
      (show 0 ≤ Φ * σ_l ^ 2 / (T : ℝ) by positivity)
    have hb := mul_le_mul_of_nonneg_right hC3
      (show 0 ≤ Φ * (K : ℝ) * β ^ 2 / (T : ℝ) by positivity)
    linarith
  have hphi_split : Φ * (2048 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * (ρ T) ^ 2 +
      768 * (η T) ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
      2048 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * β ^ 2) =
      Φ * (2048 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * (ρ T) ^ 2) +
      Φ * (768 * (η T) ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
        2048 * (η T) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * β ^ 2) := by ring
  dsimp only [Δ, β, Φ] at hconv ht1 ht2 htρ ht3 hphi_split
  linarith

/-- Asymptotic convergence rate over `1 ≤ t ≤ T` for single-gossip `DFedSAM` (`Q = 1`) under
accelerated perturbation schedule `ρ =O[atTop] (1 / (K^(1/4) * T^(3/4)))`. -/
theorem dfedSAM_rate_three_quarters {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ_l σ_g fStar c_η : ℝ} {K : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    {η ρ : ℕ → ℝ}
    (hm : 0 < m) (hK : 1 ≤ K) (hL : 0 < L) (hc_η : 0 < c_η)
    (hW : IsGossipMatrix G W) (hx₀ : IsConsensusInit x₀)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hbdd : HasBoundedHomogeneity (localObj 𝒟 F))
    (hlow : IsLowerBoundedBy (globalObj 𝒟 F) fStar)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ)
    (hη : ∀ T : ℕ, η T = c_η / (L * Real.sqrt ((K : ℝ) * (T : ℝ))))
    (hρ_nn : ∀ T : ℕ, 0 ≤ ρ T)
    (hρ : ρ =O[atTop] fun T : ℕ ↦ 1 / ((K : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((3 : ℝ) / 4))) :
    (fun T : ℕ ↦ if hT : 1 ≤ T then
        (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
          (expectedGradNormSq μ 𝒟 W F (η T) (ρ T) K 1 ξ x₀)
      else 0) =O[atTop]
      fun T : ℕ ↦
        ((globalObj 𝒟 F (avgModel x₀) - fStar) * L + σ_l ^ 2) /
          Real.sqrt ((K : ℝ) * (T : ℝ)) +
        (K : ℝ) * (homogeneityParam (localObj 𝒟 F) ^ 2 + σ_l ^ 2) / (T : ℝ) +
        L ^ 2 / (Real.sqrt (K : ℝ) * (T : ℝ) ^ ((3 : ℝ) / 2)) +
        ((K : ℝ) * homogeneityParam (localObj 𝒟 F) ^ 2 + σ_l ^ 2) /
          ((1 - spectralParam hW) ^ 2 * (T : ℝ)) := by
  have hbase := dfedSAMMGS_rate_three_quarters hm hK (Q := 1) le_rfl hL hc_η hW hx₀ hs hv hbdd
    hlow hξ hη hρ_nn hρ
  refine hbase.trans (Asymptotics.isBigO_iff.mpr ⟨4, ?_⟩)
  filter_upwards [eventually_ge_atTop 1] with T hT1
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hT32_pos : 0 < (T : ℝ) ^ ((3 : ℝ) / 2) := rpow_three_halves_pos hT1
  have hΔ_nn : 0 ≤ globalObj 𝒟 F (avgModel x₀) - fStar :=
    sub_nonneg.mpr (isLowerBoundedBy_iff.mp hlow (avgModel x₀))
  have hphi := phiMetric_one_le (spectralParam_lt_one hW) m
  have hphi_nn := phiMetric_nonneg (spectralParam_nonneg hW) m 1
  have hgap_pos : 0 < (1 - spectralParam hW) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (spectralParam_lt_one hW))
  let A : ℝ := ((globalObj 𝒟 F (avgModel x₀) - fStar) * L + σ_l ^ 2) /
      Real.sqrt ((K : ℝ) * (T : ℝ)) +
    (K : ℝ) * (homogeneityParam (localObj 𝒟 F) ^ 2 + σ_l ^ 2) / (T : ℝ) +
    L ^ 2 / (Real.sqrt (K : ℝ) * (T : ℝ) ^ ((3 : ℝ) / 2))
  let V : ℝ := (K : ℝ) * homogeneityParam (localObj 𝒟 F) ^ 2 + σ_l ^ 2
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hV_nn : 0 ≤ V := by dsimp [V]; positivity
  have hl_nn : 0 ≤ A + phiMetric (spectralParam hW) m 1 * V / (T : ℝ) := by positivity
  have hr_nn : 0 ≤ A + V / ((1 - spectralParam hW) ^ 2 * (T : ℝ)) := by positivity
  rw [Real.norm_of_nonneg hl_nn, Real.norm_of_nonneg hr_nn]
  have hterm : phiMetric (spectralParam hW) m 1 * V / (T : ℝ) ≤
      4 * (V / ((1 - spectralParam hW) ^ 2 * (T : ℝ))) := by
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hphi hV_nn) hTpos.le
    have h2 : 4 / (1 - spectralParam hW) ^ 2 * V / (T : ℝ) =
        4 * (V / ((1 - spectralParam hW) ^ 2 * (T : ℝ))) := by
      field_simp [hgap_pos.ne', hTpos.ne']
    linarith
  linarith

/-- Asymptotic convergence rate over `Finset.range (T + 1)` for `DFedSAM-MGS` under accelerated
perturbation schedule `ρ =O[atTop] (1 / (K^(1/4) * T^(3/4)))`. -/
theorem dfedSAMMGS_rate_three_quarters_range {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ_l σ_g fStar c_η : ℝ} {K Q : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    {η ρ : ℕ → ℝ}
    (hm : 0 < m) (hK : 1 ≤ K) (hQ : 1 ≤ Q) (hL : 0 < L) (hc_η : 0 < c_η)
    (hW : IsGossipMatrix G W) (hx₀ : IsConsensusInit x₀)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hbdd : HasBoundedHomogeneity (localObj 𝒟 F))
    (hlow : IsLowerBoundedBy (globalObj 𝒟 F) fStar)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ)
    (hη : ∀ T : ℕ, η T = c_η / (L * Real.sqrt ((K : ℝ) * (T : ℝ))))
    (hρ_nn : ∀ T : ℕ, 0 ≤ ρ T)
    (hρ : ρ =O[atTop] fun T : ℕ ↦ 1 / ((K : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((3 : ℝ) / 4))) :
    (fun T : ℕ ↦ (Finset.range (T + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos T)⟩
        (expectedGradNormSq μ 𝒟 W F (η T) (ρ T) K Q ξ x₀)) =O[atTop]
      fun T : ℕ ↦
        ((globalObj 𝒟 F (avgModel x₀) - fStar) * L + σ_l ^ 2) /
          Real.sqrt ((K : ℝ) * (T : ℝ)) +
        (K : ℝ) * (homogeneityParam (localObj 𝒟 F) ^ 2 + σ_l ^ 2) / (T : ℝ) +
        L ^ 2 / (Real.sqrt (K : ℝ) * (T : ℝ) ^ ((3 : ℝ) / 2)) +
        phiMetric (spectralParam hW) m Q *
          ((K : ℝ) * homogeneityParam (localObj 𝒟 F) ^ 2 + σ_l ^ 2) / (T : ℝ) := by
  refine (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩).trans
    (dfedSAMMGS_rate_three_quarters hm hK hQ hL hc_η hW hx₀ hs hv hbdd hlow hξ hη hρ_nn hρ)
  filter_upwards [eventually_ge_atTop 1] with T hT1
  have hl_nn : 0 ≤ (Finset.range (T + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos T)⟩
      (expectedGradNormSq μ 𝒟 W F (η T) (ρ T) K Q ξ x₀) :=
    Finset.le_inf' _ _ fun _ _ ↦ expectedGradNormSq_nonneg ..
  have hr_nn : 0 ≤ (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT1)
      (expectedGradNormSq μ 𝒟 W F (η T) (ρ T) K Q ξ x₀) :=
    Finset.le_inf' _ _ fun _ _ ↦ expectedGradNormSq_nonneg ..
  simp only [hT1, ↓reduceDIte, one_mul, Real.norm_of_nonneg hl_nn, Real.norm_of_nonneg hr_nn]
  exact range_inf_le_Icc_inf hT1 _

/-- Asymptotic convergence rate over `Finset.range (T + 1)` for single-gossip `DFedSAM` (`Q = 1`)
under accelerated perturbation schedule `ρ =O[atTop] (1 / (K^(1/4) * T^(3/4)))`. -/
theorem dfedSAM_rate_three_quarters_range {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ_l σ_g fStar c_η : ℝ} {K : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    {η ρ : ℕ → ℝ}
    (hm : 0 < m) (hK : 1 ≤ K) (hL : 0 < L) (hc_η : 0 < c_η)
    (hW : IsGossipMatrix G W) (hx₀ : IsConsensusInit x₀)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hbdd : HasBoundedHomogeneity (localObj 𝒟 F))
    (hlow : IsLowerBoundedBy (globalObj 𝒟 F) fStar)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ)
    (hη : ∀ T : ℕ, η T = c_η / (L * Real.sqrt ((K : ℝ) * (T : ℝ))))
    (hρ_nn : ∀ T : ℕ, 0 ≤ ρ T)
    (hρ : ρ =O[atTop] fun T : ℕ ↦ 1 / ((K : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((3 : ℝ) / 4))) :
    (fun T : ℕ ↦ (Finset.range (T + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos T)⟩
        (expectedGradNormSq μ 𝒟 W F (η T) (ρ T) K 1 ξ x₀)) =O[atTop]
      fun T : ℕ ↦
        ((globalObj 𝒟 F (avgModel x₀) - fStar) * L + σ_l ^ 2) /
          Real.sqrt ((K : ℝ) * (T : ℝ)) +
        (K : ℝ) * (homogeneityParam (localObj 𝒟 F) ^ 2 + σ_l ^ 2) / (T : ℝ) +
        L ^ 2 / (Real.sqrt (K : ℝ) * (T : ℝ) ^ ((3 : ℝ) / 2)) +
        ((K : ℝ) * homogeneityParam (localObj 𝒟 F) ^ 2 + σ_l ^ 2) /
          ((1 - spectralParam hW) ^ 2 * (T : ℝ)) := by
  refine (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩).trans
    (dfedSAM_rate_three_quarters hm hK hL hc_η hW hx₀ hs hv hbdd hlow hξ hη hρ_nn hρ)
  filter_upwards [eventually_ge_atTop 1] with T hT1
  have hl_nn : 0 ≤ (Finset.range (T + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos T)⟩
      (expectedGradNormSq μ 𝒟 W F (η T) (ρ T) K 1 ξ x₀) :=
    Finset.le_inf' _ _ fun _ _ ↦ expectedGradNormSq_nonneg ..
  have hr_nn : 0 ≤ (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT1)
      (expectedGradNormSq μ 𝒟 W F (η T) (ρ T) K 1 ξ x₀) :=
    Finset.le_inf' _ _ fun _ _ ↦ expectedGradNormSq_nonneg ..
  simp only [hT1, ↓reduceDIte, one_mul, Real.norm_of_nonneg hl_nn, Real.norm_of_nonneg hr_nn]
  exact range_inf_le_Icc_inf hT1 _

end RateCorollaries

end Papers.arxiv_2302_04083
