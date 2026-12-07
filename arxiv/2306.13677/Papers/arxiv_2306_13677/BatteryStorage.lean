module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Lang Tong, "Dynamic Net
   Metering for Energy Communities", arXiv:2306.13677 (v3), https://arxiv.org/abs/2306.13677v3,
   DOI: https://doi.org/10.1109/TEMPR.2024.3354162. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Papers.arxiv_2306_13677.PricingPolicy

/-!
# Battery Energy Storage Modeling, Virtual Shares, and Multi-Interval Welfare

This module formalizes Section V-A.1–2 (`DNEM2_v2.tex` lines 6–35) of Ahmed S. Alahmed and Lang
Tong, *Dynamic Net Metering for Energy Communities* (`arXiv:2306.13677v3`), under standard Lean
axioms:

1. **BESS State-of-Charge Dynamics (`DNEM2_v2.tex`)**: single-step
   transition `bessNextSoC` and multi-interval trajectory `bessSoCTrajectory` using Mathlib's
   `b⁺`/`b⁻`, plus telescoping closed form `bessSoCTrajectory_eq_add_sum`.
2. **Virtual Storage Shares and Effective Net Consumption (`DNEM2_v2.tex` lines 12–17)**:
   storage-share simplex `IsStorageShareSimplex` (with canonical equivalences to Mathlib's
   `Convexity.StdSimplex ℝ`), uniform simplex shares, capacity and output shares
   `memberStorageCapacity` / `memberStorageShare`, and BESS-augmented net consumptions
   `memberNetConsumptionWithBESS` and `coalitionNetConsumptionWithBESS`.
3. **Storage Salvage Value, Member/Benchmark Rewards, and Multi-Interval Welfare
(`DNEM2_v2.tex`)**: `storageSalvageValue`, telescoping sum
   across shares and time (`sum_storageSalvageValue_trajectory`), `memberReward`, `nemReward`,
   `multiIntervalWelfare`, `expectedMultiIntervalWelfare`, and salvage-rate non-triviality bounds
   `salvagePrice_chain`.

## Main declarations

* `Papers.arxiv_2306_13677.bessNextSoC`, `Papers.arxiv_2306_13677.bessSoCTrajectory`,
  `Papers.arxiv_2306_13677.bessSoCTrajectory_eq_add_sum`
* `Papers.arxiv_2306_13677.IsStorageShareSimplex`,
  `Papers.arxiv_2306_13677.toStdSimplexOfIsStorageShareSimplex`,
  `Papers.arxiv_2306_13677.storageShareSimplexUnivEquivStdSimplex`,
  `Papers.arxiv_2306_13677.isStorageShareSimplex_uniform`,
  `Papers.arxiv_2306_13677.memberStorageCapacity`, `Papers.arxiv_2306_13677.memberStorageShare`,
  `Papers.arxiv_2306_13677.memberNetConsumptionWithBESS`,
  `Papers.arxiv_2306_13677.coalitionNetConsumptionWithBESS`
* `Papers.arxiv_2306_13677.storageSalvageValue`,
  `Papers.arxiv_2306_13677.sum_storageSalvageValue_shares`,
  `Papers.arxiv_2306_13677.sum_storageSalvageValue_trajectory`
* `Papers.arxiv_2306_13677.memberReward`, `Papers.arxiv_2306_13677.nemReward`,
  `Papers.arxiv_2306_13677.multiIntervalWelfare`,
  `Papers.arxiv_2306_13677.expectedMultiIntervalWelfare`,
  `Papers.arxiv_2306_13677.salvagePrice_chain`

## Source correspondence

* Section V-A (`DNEM2_v2.tex` lines 6–35): all declarations in this module.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_13677

open MeasureTheory

variable {ι κ Ω : Type*}

/-! ### Section V-A: BESS state-of-charge evolution and virtual shares -/

/-- BESS state-of-charge transition `x_{t+1} = x_t + \tau [b]^+ - [b]^- / \rho` for step `b`. -/
noncomputable def bessNextSoC (τ ρ x_t b_Nt : ℝ) : ℝ :=
  x_t + τ * b_Nt⁺ - b_Nt⁻ / ρ

theorem bessNextSoC_def (τ ρ x_t b_Nt : ℝ) :
    bessNextSoC τ ρ x_t b_Nt = x_t + τ * b_Nt⁺ - b_Nt⁻ / ρ := by rfl

@[simp]
theorem bessNextSoC_zero (τ ρ x_t : ℝ) : bessNextSoC τ ρ x_t 0 = x_t := by
  simp [bessNextSoC]

/-- When charging (`0 \le b`), `bessNextSoC` reduces to `x_t + \tau b`. -/
theorem bessNextSoC_of_nonneg (τ ρ x_t : ℝ) {b_Nt : ℝ} (hb : 0 ≤ b_Nt) :
    bessNextSoC τ ρ x_t b_Nt = x_t + τ * b_Nt := by
  rw [bessNextSoC, posPart_eq_self.mpr hb, negPart_eq_zero.mpr hb, zero_div, sub_zero]

/-- When discharging (`b \le 0`), `bessNextSoC` reduces to `x_t + b / \rho`. -/
theorem bessNextSoC_of_nonpos (τ ρ x_t : ℝ) {b_Nt : ℝ} (hb : b_Nt ≤ 0) :
    bessNextSoC τ ρ x_t b_Nt = x_t + b_Nt / ρ := by
  rw [bessNextSoC, posPart_eq_zero.mpr hb, negPart_eq_neg.mpr hb, mul_zero, add_zero]; ring

/-- Multi-interval BESS state-of-charge trajectory `x_t` starting from `x_0`. -/
noncomputable def bessSoCTrajectory (τ ρ x0 : ℝ) (bN : ℕ → ℝ) : ℕ → ℝ
  | 0 => x0
  | t + 1 => bessNextSoC τ ρ (bessSoCTrajectory τ ρ x0 bN t) (bN t)

@[simp]
theorem bessSoCTrajectory_zero (τ ρ x0 : ℝ) (bN : ℕ → ℝ) :
    bessSoCTrajectory τ ρ x0 bN 0 = x0 := by rfl

@[simp]
theorem bessSoCTrajectory_succ (τ ρ x0 : ℝ) (bN : ℕ → ℝ) (t : ℕ) :
    bessSoCTrajectory τ ρ x0 bN (t + 1) =
      bessNextSoC τ ρ (bessSoCTrajectory τ ρ x0 bN t) (bN t) := by rfl

/-- Telescoping closed-form formula for the BESS state of charge at horizon `T`. -/
theorem bessSoCTrajectory_eq_add_sum (τ ρ x0 : ℝ) (bN : ℕ → ℝ) (T : ℕ) :
    bessSoCTrajectory τ ρ x0 bN T =
      x0 + ∑ t ∈ Finset.range T, (τ * (bN t)⁺ - (bN t)⁻ / ρ) := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [bessSoCTrajectory_succ, bessNextSoC, ih, Finset.sum_range_succ]
    ring

/-- Storage capacity share simplex `\Xi := \{\xi \in [0, 1]^S : \sum_{i \in S} \xi_i = 1\}` over
a coalition `S : Finset ι`. -/
def IsStorageShareSimplex (S : Finset ι) (ξ : ι → ℝ) : Prop :=
  (∀ i ∈ S, ξ i ∈ Set.Icc 0 1) ∧ ∑ i ∈ S, ξ i = 1

theorem isStorageShareSimplex_iff {S : Finset ι} {ξ : ι → ℝ} :
    IsStorageShareSimplex S ξ ↔ (∀ i ∈ S, ξ i ∈ Set.Icc 0 1) ∧ ∑ i ∈ S, ξ i = 1 := by rfl

theorem IsStorageShareSimplex.nonneg {S : Finset ι} {ξ : ι → ℝ}
    (hξ : IsStorageShareSimplex S ξ) {i : ι} (hi : i ∈ S) : 0 ≤ ξ i :=
  (hξ.1 i hi).1

theorem IsStorageShareSimplex.le_one {S : Finset ι} {ξ : ι → ℝ}
    (hξ : IsStorageShareSimplex S ξ) {i : ι} (hi : i ∈ S) : ξ i ≤ 1 :=
  (hξ.1 i hi).2

theorem IsStorageShareSimplex.sum_eq_one {S : Finset ι} {ξ : ι → ℝ}
    (hξ : IsStorageShareSimplex S ξ) : ∑ i ∈ S, ξ i = 1 := hξ.2

/-- Uniform ownership shares `1 / |S|` lie in `IsStorageShareSimplex S` for every nonempty
coalition `S`. -/
theorem isStorageShareSimplex_uniform {S : Finset ι} (hS : S.Nonempty) :
    IsStorageShareSimplex S (fun _ ↦ (1 : ℝ) / S.card) := by
  have hc : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hc1 : (1 : ℝ) ≤ S.card := Nat.one_le_cast.mpr hS.card_pos
  refine ⟨fun _ _ ↦ ⟨div_nonneg zero_le_one hc.le, div_le_one_of_le₀ hc1 hc.le⟩, ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hc.ne']

/-- Virtual storage capacity `e_i := \xi_i E` allocated to member `i`. -/
def memberStorageCapacity (ξ_i E : ℝ) : ℝ := ξ_i * E

theorem memberStorageCapacity_def (ξ_i E : ℝ) :
    memberStorageCapacity ξ_i E = ξ_i * E := by rfl

/-- Virtual storage output `b_{it} := \xi_i b_{\mathcal{N}t}` allocated to member `i`. -/
def memberStorageShare (ξ_i b_Nt : ℝ) : ℝ := ξ_i * b_Nt

theorem memberStorageShare_def (ξ_i b_Nt : ℝ) : memberStorageShare ξ_i b_Nt = ξ_i * b_Nt := by rfl

/-- When `0 \le \xi_i` and `b_{\mathcal{N}t} \in [-bMin, bMax]`, member `i`'s virtual storage
output lies in `[-\xi_i bMin, \xi_i bMax]`. -/
theorem memberStorageShare_mem_Icc {ξ_i bMin bMax b_Nt : ℝ} (hξ : 0 ≤ ξ_i)
    (hb : b_Nt ∈ Set.Icc (-bMin) bMax) :
    memberStorageShare ξ_i b_Nt ∈ Set.Icc (-(ξ_i * bMin)) (ξ_i * bMax) := by
  rw [memberStorageShare_def]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hb.1 hξ], mul_le_mul_of_nonneg_left hb.2 hξ⟩

/-- Member net consumption with BESS `z_{it} := \mathbf{1}^\top \bm{d}_{it} + b_{it} - g_{it}`. -/
def memberNetConsumptionWithBESS (K : Finset κ) (d_i : κ → ℝ) (b_i g_i : ℝ) : ℝ :=
  memberConsumption K d_i + b_i - g_i

theorem memberNetConsumptionWithBESS_def (K : Finset κ) (d_i : κ → ℝ) (b_i g_i : ℝ) :
    memberNetConsumptionWithBESS K d_i b_i g_i = memberConsumption K d_i + b_i - g_i := by rfl

theorem memberNetConsumptionWithBESS_eq_memberNetConsumption (K : Finset κ)
    (d_i : κ → ℝ) (b_i g_i : ℝ) :
    memberNetConsumptionWithBESS K d_i b_i g_i = memberNetConsumption K d_i (g_i - b_i) := by
  rw [memberNetConsumptionWithBESS_def, memberNetConsumption_def]; ring

/-- Aggregate community net consumption with BESS `z_{St} := \sum_{i \in S} z_{it}`. -/
def coalitionNetConsumptionWithBESS (S : Finset ι) (K : Finset κ)
    (d : ι → κ → ℝ) (b g : ι → ℝ) : ℝ :=
  ∑ i ∈ S, memberNetConsumptionWithBESS K (d i) (b i) (g i)

theorem coalitionNetConsumptionWithBESS_def (S : Finset ι) (K : Finset κ)
    (d : ι → κ → ℝ) (b g : ι → ℝ) :
    coalitionNetConsumptionWithBESS S K d b g =
      ∑ i ∈ S, memberNetConsumptionWithBESS K (d i) (b i) (g i) := by rfl

/-- Under storage shares summing to `1`, aggregate net consumption with BESS equals
`d_S + b_{\mathcal{N}t} - g_S`. -/
theorem coalitionNetConsumptionWithBESS_eq {S : Finset ι} (K : Finset κ)
    (d : ι → κ → ℝ) {ξ b g : ι → ℝ} {b_Nt : ℝ}
    (hξ : ∑ i ∈ S, ξ i = 1) (hb : ∀ i ∈ S, b i = ξ i * b_Nt) :
    coalitionNetConsumptionWithBESS S K d b g =
      coalitionConsumption S K d + b_Nt - coalitionGeneration S g := by
  have hsum_b : ∑ i ∈ S, b i = b_Nt := by
    rw [Finset.sum_congr rfl hb, ← Finset.sum_mul, hξ, one_mul]
  rw [coalitionNetConsumptionWithBESS_def]
  simp only [memberNetConsumptionWithBESS_def, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← coalitionConsumption_def S K d, ← coalitionGeneration_def S g, hsum_b]

/-! ### Section V-A: Storage salvage value, member rewards, and multi-interval welfare -/

/-- Storage salvage reward `\gamma (\tau [b]^+ - [b]^- / \rho)` for charging/discharging action
`b`. -/
noncomputable def storageSalvageValue (γ τ ρ b : ℝ) : ℝ :=
  γ * (τ * b⁺ - b⁻ / ρ)

theorem storageSalvageValue_def (γ τ ρ b : ℝ) :
    storageSalvageValue γ τ ρ b = γ * (τ * b⁺ - b⁻ / ρ) := by rfl

@[simp]
theorem storageSalvageValue_zero (γ τ ρ : ℝ) : storageSalvageValue γ τ ρ 0 = 0 := by
  simp [storageSalvageValue]

/-- Aggregating member storage salvage values across `\xi \in \Xi` yields the central BESS salvage
value `\gamma (\tau [b_{\mathcal{N}t}]^+ - [b_{\mathcal{N}t}]^- / \rho)`. -/
theorem sum_storageSalvageValue_shares {S : Finset ι} {ξ : ι → ℝ}
    (hξ : IsStorageShareSimplex S ξ) (γ τ ρ b_Nt : ℝ) :
    ∑ i ∈ S, storageSalvageValue γ τ ρ (ξ i * b_Nt) = storageSalvageValue γ τ ρ b_Nt := by
  have h1 : ∑ i ∈ S, storageSalvageValue γ τ ρ (ξ i * b_Nt) =
      ∑ i ∈ S, ξ i * storageSalvageValue γ τ ρ b_Nt := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [storageSalvageValue_def, storageSalvageValue_def,
      real_posPart_mul_of_nonneg (hξ.nonneg hi), real_negPart_mul_of_nonneg (hξ.nonneg hi)]
    ring
  rw [h1, ← Finset.sum_mul, hξ.sum_eq_one, one_mul]

/-- Summing member storage salvage values over `T` intervals equals `\gamma (x_T - x_0)`. -/
theorem sum_storageSalvageValue_trajectory {S : Finset ι} {ξ : ι → ℝ}
    (hξ : IsStorageShareSimplex S ξ) (γ τ ρ x0 : ℝ) (bN : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∑ i ∈ S, storageSalvageValue γ τ ρ (ξ i * bN t) =
      γ * (bessSoCTrajectory τ ρ x0 bN T - x0) := by
  simp_rw [sum_storageSalvageValue_shares hξ, storageSalvageValue_def, ← Finset.mul_sum,
    bessSoCTrajectory_eq_add_sum]
  ring

/-- Community member reward `Q_{it}^\chi(\bm{d}_{it}, b_{it}, g_{it}) = S_{it}^\chi +
\gamma (\tau [b_{it}]^+ - [b_{it}]^- / \rho)`. -/
noncomputable def memberReward (K : Finset κ) (U_i : κ → ℝ → ℝ) (P_i : ℝ → ℝ)
    (γ τ ρ : ℝ) (d_i : κ → ℝ) (b_i g_i : ℝ) : ℝ :=
  memberUtility K U_i d_i - P_i (memberNetConsumptionWithBESS K d_i b_i g_i) +
    storageSalvageValue γ τ ρ b_i

theorem memberReward_def (K : Finset κ) (U_i : κ → ℝ → ℝ) (P_i : ℝ → ℝ)
    (γ τ ρ : ℝ) (d_i : κ → ℝ) (b_i g_i : ℝ) :
    memberReward K U_i P_i γ τ ρ d_i b_i g_i =
      memberUtility K U_i d_i - P_i (memberNetConsumptionWithBESS K d_i b_i g_i) +
        storageSalvageValue γ τ ρ b_i := by rfl

theorem memberReward_eq_memberSurplus_add (K : Finset κ) (U_i : κ → ℝ → ℝ) (P_i : ℝ → ℝ)
    (γ τ ρ : ℝ) (d_i : κ → ℝ) (b_i g_i : ℝ) :
    memberReward K U_i P_i γ τ ρ d_i b_i g_i =
      memberSurplus K U_i P_i d_i (g_i - b_i) + storageSalvageValue γ τ ρ b_i := by
  rw [memberReward_def, memberSurplus_def, memberNetConsumptionWithBESS_eq_memberNetConsumption]

/-- Standalone benchmark prosumer reward `Q_{it}^{\mathrm{NEM}}` under DSO NEM X pricing. -/
noncomputable def nemReward (K : Finset κ) (U_i : κ → ℝ → ℝ) (πPlus πMinus γ τ ρ : ℝ)
    (d_i : κ → ℝ) (b_i g_i : ℝ) : ℝ :=
  memberUtility K U_i d_i - nemPayment πPlus πMinus (memberNetConsumptionWithBESS K d_i b_i g_i) +
    storageSalvageValue γ τ ρ b_i

theorem nemReward_def (K : Finset κ) (U_i : κ → ℝ → ℝ) (πPlus πMinus γ τ ρ : ℝ)
    (d_i : κ → ℝ) (b_i g_i : ℝ) :
    nemReward K U_i πPlus πMinus γ τ ρ d_i b_i g_i =
      memberUtility K U_i d_i -
        nemPayment πPlus πMinus (memberNetConsumptionWithBESS K d_i b_i g_i) +
        storageSalvageValue γ τ ρ b_i := by rfl

theorem nemReward_eq_nemSurplus_add (K : Finset κ) (U_i : κ → ℝ → ℝ) (πPlus πMinus γ τ ρ : ℝ)
    (d_i : κ → ℝ) (b_i g_i : ℝ) :
    nemReward K U_i πPlus πMinus γ τ ρ d_i b_i g_i =
      nemSurplus K U_i πPlus πMinus d_i (g_i - b_i) + storageSalvageValue γ τ ρ b_i := by
  rw [nemReward_def, nemSurplus_def, memberNetConsumptionWithBESS_eq_memberNetConsumption]

/-- Deterministic multi-interval community social welfare over `T` intervals. -/
noncomputable def multiIntervalWelfare (T : ℕ) (S : Finset ι) (K : Finset κ)
    (U : ℕ → ι → κ → ℝ → ℝ) (P : ℕ → ι → ℝ → ℝ) (γ τ ρ : ℝ)
    (d : ℕ → ι → κ → ℝ) (b g : ℕ → ι → ℝ) : ℝ :=
  ∑ t ∈ Finset.range T, ∑ i ∈ S,
    memberReward K (U t i) (P t i) γ τ ρ (d t i) (b t i) (g t i)

theorem multiIntervalWelfare_def (T : ℕ) (S : Finset ι) (K : Finset κ)
    (U : ℕ → ι → κ → ℝ → ℝ) (P : ℕ → ι → ℝ → ℝ) (γ τ ρ : ℝ)
    (d : ℕ → ι → κ → ℝ) (b g : ℕ → ι → ℝ) :
    multiIntervalWelfare T S K U P γ τ ρ d b g =
      ∑ t ∈ Finset.range T, ∑ i ∈ S,
        memberReward K (U t i) (P t i) γ τ ρ (d t i) (b t i) (g t i) := by rfl

/-- Expected multi-interval community social welfare
`W^{\chi, \psi} := \sum_{t=0}^{T-1} \sum_{i \in S} \mathbb{E}[Q_{it}^\chi]` over measure `\mu` on
`\Omega`. -/
noncomputable def expectedMultiIntervalWelfare [MeasurableSpace Ω] (μ : Measure Ω)
    (T : ℕ) (S : Finset ι) (K : Finset κ)
    (U : ℕ → ι → κ → ℝ → ℝ) (P : Ω → ℕ → ι → ℝ → ℝ) (γ τ ρ : ℝ)
    (d : Ω → ℕ → ι → κ → ℝ) (b g : Ω → ℕ → ι → ℝ) : ℝ :=
  ∑ t ∈ Finset.range T, ∑ i ∈ S,
    ∫ ω, memberReward K (U t i) (P ω t i) γ τ ρ (d ω t i) (b ω t i) (g ω t i) ∂μ

theorem expectedMultiIntervalWelfare_def [MeasurableSpace Ω] (μ : Measure Ω)
    (T : ℕ) (S : Finset ι) (K : Finset κ)
    (U : ℕ → ι → κ → ℝ → ℝ) (P : Ω → ℕ → ι → ℝ → ℝ) (γ τ ρ : ℝ)
    (d : Ω → ℕ → ι → κ → ℝ) (b g : Ω → ℕ → ι → ℝ) :
    expectedMultiIntervalWelfare μ T S K U P γ τ ρ d b g =
      ∑ t ∈ Finset.range T, ∑ i ∈ S,
        ∫ ω, memberReward K (U t i) (P ω t i) γ τ ρ (d ω t i) (b ω t i) (g ω t i) ∂μ := by rfl

/-- Equivalence between a uniform salvage rate `\gamma` satisfying the horizon-wide non-triviality
condition `\frac{1}{\tau} \sup_{t < T} \pi_t^- \le \gamma \le \rho \inf_{t < T} \pi_t^+` and the
stage-wise interval inclusions `\gamma \in [\pi_t^- / \tau, \rho \pi_t^+]` for all `t < T`. -/
theorem salvageRate_mem_Icc_sup_inf_iff {T : ℕ} (hT : 0 < T) {τ ρ : ℝ}
    (hτ0 : 0 < τ) (hρ0 : 0 ≤ ρ) {πMinus πPlus : ℕ → ℝ} {γ : ℝ} :
    ((∀ t ∈ Finset.range T, πMinus t / τ ≤ γ) ∧ (∀ t ∈ Finset.range T, γ ≤ ρ * πPlus t)) ↔
      (Finset.sup' (Finset.range T) ⟨0, Finset.mem_range.mpr hT⟩ (fun t ↦ πMinus t) / τ ≤ γ ∧
       γ ≤ ρ * Finset.inf' (Finset.range T) ⟨0, Finset.mem_range.mpr hT⟩ (fun t ↦ πPlus t)) := by
  let hne : (Finset.range T).Nonempty := ⟨0, Finset.mem_range.mpr hT⟩
  constructor
  · rintro ⟨hmin, hmax⟩
    refine ⟨(div_le_iff₀ hτ0).mpr
      (Finset.sup'_le hne _ fun t ht ↦ (div_le_iff₀ hτ0).mp (hmin t ht)), ?_⟩
    obtain ⟨t, ht, hteq⟩ := Finset.exists_mem_eq_inf' hne (fun t ↦ πPlus t)
    change γ ≤ ρ * (Finset.range T).inf' hne (fun t ↦ πPlus t)
    rw [hteq]
    exact hmax t ht
  · rintro ⟨hmin, hmax⟩
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hle : πMinus t / τ ≤ Finset.sup' (Finset.range T) hne (fun s ↦ πMinus s) / τ :=
        div_le_div_of_nonneg_right (Finset.le_sup' (fun s ↦ πMinus s) ht) hτ0.le
      exact hle.trans hmin
    · have hle : ρ * Finset.inf' (Finset.range T) hne (fun s ↦ πPlus s) ≤ ρ * πPlus t :=
        mul_le_mul_of_nonneg_left (Finset.inf'_le (fun s ↦ πPlus s) ht) hρ0
      exact hmax.trans hle

/-- Ordering of the four constant prices `\pi_t^- \le \gamma \tau \le \gamma / \rho \le \pi_t^+`
under `\gamma \in [\pi_t^- / \tau, \rho \pi_t^+]`. -/
theorem salvagePrice_chain {πPlus πMinus γ τ ρ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ∈ Set.Icc (πMinus / τ) (ρ * πPlus)) :
    πMinus ≤ γ * τ ∧ γ * τ ≤ γ / ρ ∧ γ / ρ ≤ πPlus := by
  refine ⟨(div_le_iff₀ hτ0).mp hγ.1, ?_, (div_le_iff₀ hρ0).mpr (by linarith [hγ.2])⟩
  calc
    γ * τ ≤ γ * 1 := mul_le_mul_of_nonneg_left hτ1 hγ0
    _ = γ / 1 := by ring
    _ ≤ γ / ρ := div_le_div_of_nonneg_left hγ0 hρ0 hρ1

/-! ### Canonical `Convexity.StdSimplex` bridge -/

section StdSimplexBridge

/-- Canonical injection from a coalition storage-share vector `ξ` satisfying
`IsStorageShareSimplex S ξ` into Mathlib's `Convexity.StdSimplex ℝ {i : ι // i ∈ S}`. -/
noncomputable def toStdSimplexOfIsStorageShareSimplex {S : Finset ι} {ξ : ι → ℝ}
    (hξ : IsStorageShareSimplex S ξ) : Convexity.StdSimplex ℝ {i : ι // i ∈ S} where
  weights :=
    by
      classical
      exact Finsupp.equivFunOnFinite.symm (fun i : {i : ι // i ∈ S} ↦ ξ i.1)
  nonneg i := by
    classical
    simpa [Finsupp.equivFunOnFinite] using hξ.nonneg i.2
  total := by
    classical
    rw [Finsupp.sum_fintype _ _ (by intro; rfl)]
    simpa [Finsupp.equivFunOnFinite, Finset.univ_eq_attach, Finset.sum_attach] using hξ.sum_eq_one

@[simp]
theorem toStdSimplexOfIsStorageShareSimplex_weights {S : Finset ι} {ξ : ι → ℝ}
    (hξ : IsStorageShareSimplex S ξ) (i : {i : ι // i ∈ S}) :
    (toStdSimplexOfIsStorageShareSimplex hξ).weights i = ξ i.1 := by
  classical
  change (Finsupp.equivFunOnFinite.symm (fun j : {j : ι // j ∈ S} ↦ ξ j.1)) i = ξ i.1
  simp

/-- Canonical equivalence between the full-community storage-share simplex
`{ξ : ι → ℝ // IsStorageShareSimplex Finset.univ ξ}` and `Convexity.StdSimplex ℝ ι`. -/
noncomputable def storageShareSimplexUnivEquivStdSimplex [Fintype ι] :
    {ξ : ι → ℝ // IsStorageShareSimplex Finset.univ ξ} ≃ Convexity.StdSimplex ℝ ι where
  toFun ξ :=
    { weights := by classical exact Finsupp.equivFunOnFinite.symm ξ.1
      nonneg := fun i ↦ by
        classical
        simpa [Finsupp.equivFunOnFinite] using ξ.2.nonneg (Finset.mem_univ i)
      total := by
        classical
        rw [Finsupp.sum_fintype _ _ (by intro; rfl)]
        simpa [Finsupp.equivFunOnFinite] using ξ.2.sum_eq_one }
  invFun w :=
    ⟨fun i ↦ w.weights i,
      ⟨fun i _ ↦ ⟨w.weights_nonneg i, w.weights_apply_le_one i⟩, by
        simp⟩⟩
  left_inv ξ := by
    classical
    ext i
    change (Finsupp.equivFunOnFinite.symm ξ.1) i = ξ.1 i
    simp
  right_inv w := by
    classical
    ext i
    change (Finsupp.equivFunOnFinite.symm fun j ↦ w.weights j) i = w.weights i
    simp

@[simp]
theorem storageShareSimplexUnivEquivStdSimplex_weights [Fintype ι]
    (ξ : {ξ : ι → ℝ // IsStorageShareSimplex Finset.univ ξ}) (i : ι) :
    (storageShareSimplexUnivEquivStdSimplex ξ).weights i = ξ.1 i := by
  classical
  change (Finsupp.equivFunOnFinite.symm ξ.1) i = ξ.1 i
  simp

@[simp]
theorem storageShareSimplexUnivEquivStdSimplex_symm_apply [Fintype ι]
    (w : Convexity.StdSimplex ℝ ι) (i : ι) :
    (storageShareSimplexUnivEquivStdSimplex.symm w).1 i = w.weights i := by rfl

end StdSimplexBridge

end Papers.arxiv_2306_13677

end
