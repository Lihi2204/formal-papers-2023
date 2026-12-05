module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanny Ramirez, Maaike Odijk, Dario
   Bauso, "Cascading failures: dynamics, stability and control", arXiv:2305.00838,
   https://arxiv.org/abs/2305.00838. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2305_00838.Analysis
public import Papers.arxiv_2305_00838.ControlLP

/-!
# Cascading Failures in Financial Networks: Large-Scale Network Analysis and Benchmarks

This module formalizes Subsection 3.1 (`Large-scale network`, lines 512–562) and the exact
parametric benchmark setup of Section 5 (`Numerical analysis`, Table 1 `\label{tbl:data1}`,
lines 897–918) of Stefanny Ramirez, Maaike Odijk, and Dario Bauso, *Cascading failures: dynamics,
stability and control* (`arXiv:2305.00838v1`):

1. **Homogeneous large-scale network couplings and safety link threshold (Subsection 3.1)**:
   homogeneous healthy-to-failed coupling predicate `IsHomogeneousPosNegCoupling`
   ($a^{(r)}_{il} \in \{0, -\alpha\}$), exact block product evaluation
   `submatrixPosNeg_mulVec_const_eq_neg_mul` under uniform failed-state bound
   $\bar{X}_l = \bar{\xi}$, maximum safe failed-neighbor count `safetyLinkThreshold`
   ($\hat{k}_i = \lfloor b_i / (\alpha \bar{\xi}) \rfloor$), worst-case threshold equivalence
   `safetyLinkThreshold_worstCase_iff`, and exact link to Theorem 3
   (`safetyLinkThreshold_iff_thm3_condition`).
2. **Binomial link distribution and cumulative safety probability (Subsection 3.1)**:
   failed-link probability `failedLinkProb` ($\Theta = |\mathcal{N}^{(r)}| / n$), expected degree
   `expectedNodeDegree` ($\Delta_i = \tilde{\Theta}_i n$), binomial link probability
   `binomialLinkProb`, cumulative distribution `binomialLinkCdf`, nonnegativity, upper bound `≤ 1`,
   full-sum identity `binomialLinkCdf_self_eq_one`, and canonical bridge to Mathlib's
   `ProbabilityTheory.binomial` (`binomialLinkProb_eq_binomial_real_singleton`,
   `binomialLinkCdf_eq_binomial_real_Iic`).
3. **Cascade exceedance function and cascade size estimate (Subsection 3.1)**:
   exceedance count `cascadeExceedanceCount`
   ($\hat{F}_n(\tau) = \sum_{i=1}^n \mathbf{1}_{\{\hat{k}_i < \tilde{\Theta}_i \tau\}}$),
   monotonicity in both $\tau$ and connectivity $\tilde{\Theta}_i$, and upper
   cascade size estimate `cascadeSizeEstimate`
   ($\widehat{|\mathcal{N}^{(r)}|} = \max_{\tau = 0, \dots, n} \{\hat{F}_n(\tau) \ge \tau\}$)
   with maximality and connectivity-monotonicity
   (`cascadeSizeEstimate_mono_thetaTilde`).
4. **Numerical benchmark specification and joint non-vacuity witness (Section 5)**:
   exact formalization of Table 1 for `n = 100` companies, initial-state
   bounds `benchmarkInitState_bounds`, verification of the exact `17` / `83` company partition
   with respect to condition `(14)` (`benchmark_condition14_split`,
   `benchmark_condition14_split_zero`), and a concrete non-degenerate two-company joint witness
   (`exists_nontrivial_stability_and_control_witness`) for the stability and linear-programming
   control results.

## Main declarations

- **Homogeneous couplings and safety threshold**: `FinancialNetwork.IsHomogeneousPosNegCoupling`,
  `FinancialNetwork.submatrixPosNeg_mulVec_const_eq_neg_mul`,
  `FinancialNetwork.safetyLinkThreshold`, `FinancialNetwork.safetyLinkThreshold_worstCase_iff`,
  `FinancialNetwork.safetyLinkThreshold_iff_thm3_condition`.
- **Binomial failed-neighbor distribution**: `FinancialNetwork.failedLinkProb`,
  `FinancialNetwork.expectedNodeDegree`, `FinancialNetwork.binomialLinkProb`,
  `FinancialNetwork.binomialLinkCdf`, `FinancialNetwork.binomialLinkCdf_nonneg`,
  `FinancialNetwork.binomialLinkCdf_self_eq_one`, `FinancialNetwork.binomialLinkCdf_le_one`,
  `FinancialNetwork.binomialLinkProb_eq_binomial_real_singleton`,
  `FinancialNetwork.binomialLinkCdf_eq_binomial_real_Iic`.
- **Cascade exceedance count and cascade size estimate**:
  `FinancialNetwork.cascadeExceedanceCount`,
  `FinancialNetwork.cascadeExceedanceCount_eq_sum_ite`,
  `FinancialNetwork.cascadeExceedanceCount_mono_tau`,
  `FinancialNetwork.cascadeExceedanceCount_mono_thetaTilde`,
  `FinancialNetwork.cascadeSizeEstimate`, `FinancialNetwork.cascadeSizeEstimate_le`,
  `FinancialNetwork.cascadeSizeEstimate_le_cascadeExceedanceCount`,
  `FinancialNetwork.lt_cascadeExceedanceCount_of_gt`,
  `FinancialNetwork.cascadeSizeEstimate_mono_thetaTilde`.
- **Section 5 benchmark parameters and non-vacuity**:
  `FinancialNetwork.benchmarkDim`, `FinancialNetwork.benchmarkInitState`,
  `FinancialNetwork.benchmarkThreshold`, `FinancialNetwork.benchmarkPenalty`,
  `FinancialNetwork.benchmarkPrices`, `FinancialNetwork.benchmarkInvestments`,
  `FinancialNetwork.benchmarkInitState_bounds`,
  `FinancialNetwork.benchmark_condition14_split`,
  `FinancialNetwork.benchmark_condition14_split_zero`,
  `FinancialNetwork.exists_nontrivial_stability_and_control_witness`.

## Source correspondence

- `templateArxiv.tex` (`arXiv:2305.00838v1`), Subsection 3.1
  (`Large-scale network`, lines 512–562):
  - Homogeneous couplings and safety threshold $\hat{k}_i = \lfloor b_i^{(r)}(X) / (\alpha
    \bar{\xi}) \rfloor$ (lines 514–530): `IsHomogeneousPosNegCoupling`,
    `submatrixPosNeg_mulVec_const_eq_neg_mul`, `safetyLinkThreshold`,
    `safetyLinkThreshold_worstCase_iff`, `safetyLinkThreshold_iff_thm3_condition`.
  - Binomial link probabilities and cumulative distribution (lines 532–539): `failedLinkProb`,
    `expectedNodeDegree`, `binomialLinkProb`, `binomialLinkCdf`, `binomialLinkCdf_nonneg`,
    `binomialLinkCdf_self_eq_one`, `binomialLinkCdf_le_one`,
    `binomialLinkProb_eq_binomial_real_singleton`, `binomialLinkCdf_eq_binomial_real_Iic`.
  - Cascade exceedance function $\hat{F}_n(\tau)$ (`\label{hatF}`, lines 541–555) and cascade
    size estimate $\widehat{|\mathcal{N}^{(r)}|}$ (`\label{est}`, lines 556–561):
    `cascadeExceedanceCount`, `cascadeExceedanceCount_eq_sum_ite`,
    `cascadeExceedanceCount_mono_tau`, `cascadeExceedanceCount_mono_thetaTilde`,
    `cascadeSizeEstimate`, `cascadeSizeEstimate_le`,
    `cascadeSizeEstimate_le_cascadeExceedanceCount`, `lt_cascadeExceedanceCount_of_gt`,
    `cascadeSizeEstimate_mono_thetaTilde`.
- `templateArxiv.tex` (`arXiv:2305.00838v1`), Section 5
  (`\label{sec:num}`, Table 1 `\label{tbl:data1}`, lines 897–918): `benchmarkDim`,
  `benchmarkInitState`, `benchmarkThreshold`, `benchmarkPenalty`, `benchmarkPrices`,
  `benchmarkInvestments`, `benchmarkInitState_bounds`, `benchmark_condition14_split`,
  `benchmark_condition14_split_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped Matrix unitInterval

namespace Papers.arxiv_2305_00838

namespace FinancialNetwork

/-! ### 1. Homogeneous large-scale couplings and safety link threshold -/

/-- Homogeneous healthy-to-failed coupling condition: every entry of `submatrixPosNeg C r` equals
either `0` or `-α` (corresponding to $|a^{(r)}_{il}| \in \{0, \alpha\}$). -/
def IsHomogeneousPosNegCoupling {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n)
    (α : ℝ) : Prop :=
  ∀ (i : {i // i ∈ posIndexSet r}) (l : {l // l ∈ negIndexSet r}),
    submatrixPosNeg C r i l = 0 ∨ submatrixPosNeg C r i l = -α

theorem isHomogeneousPosNegCoupling_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (r : Orthant n)
    (α : ℝ) :
    IsHomogeneousPosNegCoupling C r α ↔
      ∀ (i : {i // i ∈ posIndexSet r}) (l : {l // l ∈ negIndexSet r}),
        submatrixPosNeg C r i l = 0 ∨ submatrixPosNeg C r i l = -α := Iff.rfl

@[simp, grind =]
theorem isHomogeneousPosNegCoupling_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {r : Orthant n}
    {α : ℝ} :
    IsHomogeneousPosNegCoupling C r α ↔
      ∀ (i : {i // i ∈ posIndexSet r}) (l : {l // l ∈ negIndexSet r}),
        submatrixPosNeg C r i l = 0 ∨ submatrixPosNeg C r i l = -α := Iff.rfl

/-- Under `IsHomogeneousPosNegCoupling C r α` with uniform failed-state upper bound
`XBar = fun _ ↦ ξBar`, `(submatrixPosNeg C r *ᵥ XBar) i` equals `-((k : ℝ) * (α * ξBar))`, where
`k` is the number of failed neighbors `l` with `submatrixPosNeg C r i l = -α`. -/
theorem submatrixPosNeg_mulVec_const_eq_neg_mul {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {r : Orthant n} {α : ℝ} (hhom : IsHomogeneousPosNegCoupling C r α)
    (ξBar : ℝ) (i : {i // i ∈ posIndexSet r}) :
    let failedNeighbors := Finset.univ.filter fun l : {l // l ∈ negIndexSet r} ↦
      submatrixPosNeg C r i l = -α
    (submatrixPosNeg C r *ᵥ (fun _ ↦ ξBar)) i = -((failedNeighbors.card : ℝ) * (α * ξBar)) := by
  intro failedNeighbors
  have hzero : ∀ l ∈ (Finset.univ : Finset {l // l ∈ negIndexSet r}),
      l ∉ failedNeighbors → submatrixPosNeg C r i l * ξBar = 0 := by
    intro l _ hl
    have hne : submatrixPosNeg C r i l ≠ -α :=
      fun heq ↦ hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, heq⟩)
    rcases hhom i l with h0 | hneg
    · rw [h0, zero_mul]
    · exact False.elim (hne hneg)
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ failedNeighbors) hzero]
  have hconst : (∑ l ∈ failedNeighbors, submatrixPosNeg C r i l * ξBar) =
      ∑ _l ∈ failedNeighbors, -(α * ξBar) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hval : submatrixPosNeg C r i l = -α := (Finset.mem_filter.mp hl).2
    rw [hval, neg_mul]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Maximum integer number of failed neighbors $\hat{k}_i := \lfloor b_i / (\alpha \bar{\xi})
\rfloor$ for which company `i` satisfies the worst-case safety margin. -/
noncomputable def safetyLinkThreshold (α ξBar b : ℝ) : ℤ :=
  ⌊b / (α * ξBar)⌋

theorem safetyLinkThreshold_def (α ξBar b : ℝ) :
    safetyLinkThreshold α ξBar b = ⌊b / (α * ξBar)⌋ := rfl

/-- Worst-case threshold equivalence (line 530): for `0 < α * ξBar` and any integer `k : ℤ`,
`k ≤ safetyLinkThreshold α ξBar b` holds if and only if `(k : ℝ) * (α * ξBar) ≤ b`. -/
theorem safetyLinkThreshold_worstCase_iff {α ξBar b : ℝ} (hpos : 0 < α * ξBar) (k : ℤ) :
    k ≤ safetyLinkThreshold α ξBar b ↔ (k : ℝ) * (α * ξBar) ≤ b := by
  rw [safetyLinkThreshold_def, Int.le_floor, le_div_iff₀ hpos]

/-- Connection between `safetyLinkThreshold` and Theorem 3: when
`0 ≤ X i.1`, `0 < α * ξBar`, and `(submatrixPosNeg C r *ᵥ (fun _ ↦ ξBar)) i = -((k : ℝ) * (α *
ξBar))`, the repaired Theorem 3 condition holds at `i` if and only if
`(k : ℤ) ≤ safetyLinkThreshold α ξBar (offsetVec C D p vThreshold β r X i.1)`. -/
theorem safetyLinkThreshold_iff_thm3_condition {n m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCrossHoldingMatrix C)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (vThreshold : Fin n → ℝ) (β : ℝ)
    {r : Orthant n} {X : Fin n → ℝ} (i : {i // i ∈ posIndexSet r}) (hXi : 0 ≤ X i.1)
    {α ξBar : ℝ} (hpos : 0 < α * ξBar) (k : ℕ)
    (hblock : (submatrixPosNeg C r *ᵥ (fun _ ↦ ξBar)) i = -((k : ℝ) * (α * ξBar))) :
    (k : ℤ) ≤ safetyLinkThreshold α ξBar (offsetVec C D p vThreshold β r X i.1) ↔
      (((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ vThreshold) i.1 -
        (externalShare C i.1)⁻¹ * (submatrixPosNeg C r *ᵥ (fun _ ↦ ξBar)) i ≤ (D *ᵥ p) i.1 := by
  rw [safetyLinkThreshold_worstCase_iff hpos,
    offsetVec_apply_of_mem_posIndexSet hC D p vThreshold β i.2 hXi, hblock]
  have hci_pos : 0 < externalShare C i.1 := hC.externalShare_pos i.1
  have hci_ne : externalShare C i.1 ≠ 0 := hC.externalShare_ne_zero i.1
  simp only [Int.cast_natCast, mul_neg, sub_neg_eq_add]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hci_pos.le)
    rw [← mul_assoc (externalShare C i.1)⁻¹ (externalShare C i.1), inv_mul_cancel₀ hci_ne,
      one_mul] at hmul
    linarith
  · have hmul := mul_le_mul_of_nonneg_left h hci_pos.le
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hci_ne, one_mul] at hmul
    linarith

/-! ### 2. Binomial failed-link probability distribution -/

/-- Fraction $\Theta = |\mathcal{N}^{(r)}| / n$ of failed companies in orthant `r`. -/
noncomputable def failedLinkProb {n : ℕ} (r : Orthant n) : ℝ :=
  ((negIndexSet r).card : ℝ) / (n : ℝ)

theorem failedLinkProb_def {n : ℕ} (r : Orthant n) :
    failedLinkProb r = ((negIndexSet r).card : ℝ) / (n : ℝ) := rfl

/-- When `0 < n`, `failedLinkProb r` lies in `[0, 1]`. -/
theorem failedLinkProb_mem_Icc {n : ℕ} (hn : 0 < n) (r : Orthant n) :
    failedLinkProb r ∈ Set.Icc (0 : ℝ) 1 := by
  rw [failedLinkProb_def, Set.mem_Icc]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le, (div_le_one hn_pos).mpr ?_⟩
  exact_mod_cast le_trans (Finset.card_le_univ _) (by simp)

/-- Expected node degree $\Delta_i = \tilde{\Theta}_i n$ in a network of size `n`. -/
def expectedNodeDegree (n : ℕ) (thetaTilde : ℝ) : ℝ :=
  thetaTilde * (n : ℝ)

theorem expectedNodeDegree_def (n : ℕ) (thetaTilde : ℝ) :
    expectedNodeDegree n thetaTilde = thetaTilde * (n : ℝ) := rfl

/-- Binomial probability $\binom{\Delta}{j} \Theta^j (1 - \Theta)^{\Delta - j}$ of having `j`
links to failed companies among `Δ` incident links. -/
noncomputable def binomialLinkProb (Δ j : ℕ) (θ : ℝ) : ℝ :=
  (Nat.choose Δ j : ℝ) * θ ^ j * (1 - θ) ^ (Δ - j)

theorem binomialLinkProb_def (Δ j : ℕ) (θ : ℝ) :
    binomialLinkProb Δ j θ = (Nat.choose Δ j : ℝ) * θ ^ j * (1 - θ) ^ (Δ - j) := rfl

/-- Nonnegativity of `binomialLinkProb Δ j θ` when `θ ∈ [0, 1]`. -/
theorem binomialLinkProb_nonneg (Δ j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ binomialLinkProb Δ j θ := by
  rw [binomialLinkProb_def]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hθ.1 j))
    (pow_nonneg (sub_nonneg.mpr hθ.2) (Δ - j))

/-- Cumulative binomial probability $\sum_{j=0}^{k} \binom{\Delta}{j} \Theta^j
(1 - \Theta)^{\Delta - j}$ of having at most `k` links to failed companies. -/
noncomputable def binomialLinkCdf (Δ : ℕ) (θ : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), binomialLinkProb Δ j θ

theorem binomialLinkCdf_def (Δ : ℕ) (θ : ℝ) (k : ℕ) :
    binomialLinkCdf Δ θ k = ∑ j ∈ Finset.range (k + 1), binomialLinkProb Δ j θ := rfl

/-- Nonnegativity of `binomialLinkCdf Δ θ k` when `θ ∈ [0, 1]`. -/
theorem binomialLinkCdf_nonneg (Δ : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    0 ≤ binomialLinkCdf Δ θ k :=
  Finset.sum_nonneg fun j _ ↦ binomialLinkProb_nonneg Δ j hθ

/-- Total binomial probability identity `binomialLinkCdf Δ θ Δ = 1`. -/
theorem binomialLinkCdf_self_eq_one (Δ : ℕ) (θ : ℝ) :
    binomialLinkCdf Δ θ Δ = 1 := by
  rw [binomialLinkCdf_def]
  have hbinom := add_pow θ (1 - θ) Δ
  simp only [add_sub_cancel, one_pow] at hbinom
  rw [hbinom]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [binomialLinkProb_def]
  ring

/-- Upper bound `binomialLinkCdf Δ θ k ≤ 1` for `k ≤ Δ` and `θ ∈ [0, 1]`. -/
theorem binomialLinkCdf_le_one {Δ k : ℕ} (hk : k ≤ Δ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    binomialLinkCdf Δ θ k ≤ 1 := by
  rw [← binomialLinkCdf_self_eq_one Δ θ, binomialLinkCdf_def, binomialLinkCdf_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hk))
    fun j _ _ ↦ binomialLinkProb_nonneg Δ j hθ

/-- Exact agreement between `binomialLinkProb Δ j (p : ℝ)` and the singleton probability
`(ProbabilityTheory.binomial Δ p).real {j}` of Mathlib's canonical binomial distribution
for `p : unitInterval`. -/
theorem binomialLinkProb_eq_binomial_real_singleton (Δ j : ℕ) (p : I) :
    binomialLinkProb Δ j (p : ℝ) = (ProbabilityTheory.binomial Δ p).real {j} := by
  rw [binomialLinkProb_def, ProbabilityTheory.binomial_real_singleton]

/-- Exact agreement between `binomialLinkCdf Δ (p : ℝ) k` and the cumulative probability
`(ProbabilityTheory.binomial Δ p).real (Finset.Iic k)` of Mathlib's canonical binomial
distribution for `p : unitInterval`. -/
theorem binomialLinkCdf_eq_binomial_real_Iic (Δ k : ℕ) (p : I) :
    binomialLinkCdf Δ (p : ℝ) k = (ProbabilityTheory.binomial Δ p).real (Finset.Iic k) := by
  rw [binomialLinkCdf_def, Nat.range_succ_eq_Iic, ← MeasureTheory.sum_measureReal_singleton]
  exact Finset.sum_congr rfl fun j _ ↦ binomialLinkProb_eq_binomial_real_singleton Δ j p

/-! ### 3. Cascade exceedance function `\hat{F}_n(\tau)` and cascade size estimate -/

/-- Cascade exceedance function `\label{hatF}`:
$$\hat{F}_n(\tau) = \sum_{i=1}^n \mathbf{1}_{\{\hat{k}_i < \tilde{\Theta}_i \tau\}},$$
counting companies whose safety threshold $\hat{k}_i$ is strictly smaller than their expected
number of links $\tilde{\Theta}_i \tau$ to a failed population of size $\tau$. -/
noncomputable def cascadeExceedanceCount {n : ℕ} (kHat : Fin n → ℤ) (thetaTilde : Fin n → ℝ)
    (τ : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ (kHat i : ℝ) < thetaTilde i * (τ : ℝ)).card

theorem cascadeExceedanceCount_def {n : ℕ} (kHat : Fin n → ℤ) (thetaTilde : Fin n → ℝ)
    (τ : ℕ) :
    cascadeExceedanceCount kHat thetaTilde τ =
      (Finset.univ.filter fun i : Fin n ↦ (kHat i : ℝ) < thetaTilde i * (τ : ℝ)).card := rfl

/-- Indicator-sum expansion of `cascadeExceedanceCount`. -/
theorem cascadeExceedanceCount_eq_sum_ite {n : ℕ} (kHat : Fin n → ℤ) (thetaTilde : Fin n → ℝ)
    (τ : ℕ) :
    cascadeExceedanceCount kHat thetaTilde τ =
      ∑ i : Fin n, if (kHat i : ℝ) < thetaTilde i * (τ : ℝ) then 1 else 0 := by
  rw [cascadeExceedanceCount_def, Finset.card_filter]

/-- `cascadeExceedanceCount kHat thetaTilde τ` is always bounded above by `n`. -/
theorem cascadeExceedanceCount_le {n : ℕ} (kHat : Fin n → ℤ) (thetaTilde : Fin n → ℝ) (τ : ℕ) :
    cascadeExceedanceCount kHat thetaTilde τ ≤ n := by
  rw [cascadeExceedanceCount_def]
  exact le_trans (Finset.card_filter_le _ _) (by simp)

/-- Monotonicity of `cascadeExceedanceCount` in the failed-population size `τ` when
`0 ≤ thetaTilde i` for all `i`. -/
theorem cascadeExceedanceCount_mono_tau {n : ℕ} (kHat : Fin n → ℤ) {thetaTilde : Fin n → ℝ}
    (htheta : ∀ i : Fin n, 0 ≤ thetaTilde i) {τ₁ τ₂ : ℕ} (hτ : τ₁ ≤ τ₂) :
    cascadeExceedanceCount kHat thetaTilde τ₁ ≤ cascadeExceedanceCount kHat thetaTilde τ₂ := by
  rw [cascadeExceedanceCount_def, cascadeExceedanceCount_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have hcast : (τ₁ : ℝ) ≤ (τ₂ : ℝ) := Nat.cast_le.mpr hτ
  exact hi.trans_le (mul_le_mul_of_nonneg_left hcast (htheta i))

/-- Monotonicity of `cascadeExceedanceCount` in the link-probability vector `thetaTilde`. -/
theorem cascadeExceedanceCount_mono_thetaTilde {n : ℕ} (kHat : Fin n → ℤ)
    {thetaTilde₁ thetaTilde₂ : Fin n → ℝ} (hle : ∀ i : Fin n, thetaTilde₁ i ≤ thetaTilde₂ i)
    (τ : ℕ) :
    cascadeExceedanceCount kHat thetaTilde₁ τ ≤ cascadeExceedanceCount kHat thetaTilde₂ τ := by
  rw [cascadeExceedanceCount_def, cascadeExceedanceCount_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans_le (mul_le_mul_of_nonneg_right (hle i) (Nat.cast_nonneg τ))

/-- Estimate of an upper bound on the number of failed companies:
$$\widehat{|\mathcal{N}^{(r)}|} := \max_{\tau = 0, \dots, n} \{\hat{F}_n(\tau) \ge \tau\}.$$ -/
noncomputable def cascadeSizeEstimate {n : ℕ} (kHat : Fin n → ℤ) (thetaTilde : Fin n → ℝ) : ℕ :=
  ((Finset.range (n + 1)).filter fun τ ↦ τ ≤ cascadeExceedanceCount kHat thetaTilde τ).max'
    ⟨0, by simp⟩

/-- `cascadeSizeEstimate kHat thetaTilde` is at most `n`. -/
theorem cascadeSizeEstimate_le {n : ℕ} (kHat : Fin n → ℤ) (thetaTilde : Fin n → ℝ) :
    cascadeSizeEstimate kHat thetaTilde ≤ n := by
  have hmem := Finset.max'_mem
    ((Finset.range (n + 1)).filter fun τ ↦ τ ≤ cascadeExceedanceCount kHat thetaTilde τ)
    ⟨0, by simp⟩
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)

/-- The estimate $\tau^* = \widehat{|\mathcal{N}^{(r)}|}$ satisfies
$\tau^* \le \hat{F}_n(\tau^*)$. -/
theorem cascadeSizeEstimate_le_cascadeExceedanceCount {n : ℕ} (kHat : Fin n → ℤ)
    (thetaTilde : Fin n → ℝ) :
    cascadeSizeEstimate kHat thetaTilde ≤
      cascadeExceedanceCount kHat thetaTilde (cascadeSizeEstimate kHat thetaTilde) := by
  have hmem := Finset.max'_mem
    ((Finset.range (n + 1)).filter fun τ ↦ τ ≤ cascadeExceedanceCount kHat thetaTilde τ)
    ⟨0, by simp⟩
  exact (Finset.mem_filter.mp hmem).2

/-- Maximality of `cascadeSizeEstimate`: any `τ ≤ n` strictly exceeding
`cascadeSizeEstimate kHat thetaTilde` satisfies `cascadeExceedanceCount kHat thetaTilde τ < τ`. -/
theorem lt_cascadeExceedanceCount_of_gt {n : ℕ} (kHat : Fin n → ℤ) (thetaTilde : Fin n → ℝ)
    {τ : ℕ} (hτ_le : τ ≤ n) (hgt : cascadeSizeEstimate kHat thetaTilde < τ) :
    cascadeExceedanceCount kHat thetaTilde τ < τ := by
  by_contra hnot
  push Not at hnot
  have hmem : τ ∈ (Finset.range (n + 1)).filter
      fun t ↦ t ≤ cascadeExceedanceCount kHat thetaTilde t :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hτ_le), hnot⟩
  have hle : τ ≤ cascadeSizeEstimate kHat thetaTilde := Finset.le_max' _ _ hmem
  exact not_lt.mpr hle hgt

/-- Monotonicity of `cascadeSizeEstimate` with respect to network connectivity `thetaTilde`
(line 561: $\widehat{|\mathcal{N}^{(r)}|}$ grows with increasing average connectivity
$\tilde{\Theta} n$). -/
theorem cascadeSizeEstimate_mono_thetaTilde {n : ℕ} (kHat : Fin n → ℤ)
    {thetaTilde₁ thetaTilde₂ : Fin n → ℝ} (hle : ∀ i : Fin n, thetaTilde₁ i ≤ thetaTilde₂ i) :
    cascadeSizeEstimate kHat thetaTilde₁ ≤ cascadeSizeEstimate kHat thetaTilde₂ := by
  have hmem₁ := Finset.max'_mem
    ((Finset.range (n + 1)).filter fun τ ↦ τ ≤ cascadeExceedanceCount kHat thetaTilde₁ τ)
    ⟨0, by simp⟩
  obtain ⟨hrange, hcond₁⟩ := Finset.mem_filter.mp hmem₁
  have hcond₂ : cascadeSizeEstimate kHat thetaTilde₁ ≤
      cascadeExceedanceCount kHat thetaTilde₂ (cascadeSizeEstimate kHat thetaTilde₁) :=
    hcond₁.trans (cascadeExceedanceCount_mono_thetaTilde kHat hle _)
  exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hrange, hcond₂⟩)

/-! ### 4. Section 5 numerical benchmark parameters and joint non-vacuity witness -/

/-- Number of companies `n = 100` in Table 1 (`\label{tbl:data1}`, line 908). -/
def benchmarkDim : ℕ := 100

/-- Alternating initial error vector $X(0) = [1\ 5000]^{50}$ in Table 1 (line 909). -/
def benchmarkInitState : Fin benchmarkDim → ℝ :=
  fun i ↦ if Even i.1 then 1 else 5000

/-- Uniform threshold market value $\underline{v} = 100$ in Table 1 (line 910). -/
def benchmarkThreshold : Fin benchmarkDim → ℝ :=
  fun _ ↦ 100

/-- Incurred failure cost $\beta = 5000$ in Table 1 (line 911). -/
def benchmarkPenalty : ℝ := 5000

/-- Primitive asset prices $p = [1, 7, 13, \dots, 595]'$ (`p_h = 1 + 6h`) in Table 1 (line 912).
-/
def benchmarkPrices : Fin benchmarkDim → ℝ :=
  fun h ↦ 1 + 6 * (h.1 : ℝ)

/-- Diagonal external-asset investment matrix $D = \mathbb{I}_{100 \times 100}$ in Table 1
(line 913). -/
def benchmarkInvestments : Matrix (Fin benchmarkDim) (Fin benchmarkDim) ℝ := 1

/-- Verification of the Table 1 initial-state bounds (`1 ≤ X(0)_i ≤ 5000`, maximum `X(0)^+ = 5000 =
\beta`, and threshold ratio `\underline{v}_i = (2 / 100) \beta = 100`). -/
theorem benchmarkInitState_bounds :
    (∀ i : Fin benchmarkDim, benchmarkInitState i ∈ Set.Icc (1 : ℝ) benchmarkPenalty) ∧
      (∃ i : Fin benchmarkDim, benchmarkInitState i = benchmarkPenalty) ∧
      (∀ i : Fin benchmarkDim, benchmarkThreshold i = (2 / 100 : ℝ) * benchmarkPenalty) := by
  refine ⟨fun i ↦ ?_, ⟨⟨1, by decide⟩, ?_⟩, fun _ ↦ ?_⟩
  · by_cases hev : Even i.1 <;> simp [benchmarkInitState, benchmarkPenalty, hev]
  · simp [benchmarkInitState, benchmarkPenalty]
  · norm_num [benchmarkThreshold, benchmarkPenalty]

/-- **Exact `17` / `83` company split in Section 5 (line 900)**: for any cross-holding matrix
`C : Matrix (Fin 100) (Fin 100) ℝ` with uniform external share `cHat` (`externalShare C i = cHat`)
and uniform row sum `1 - cHat` (`∑ l, C i l = 1 - cHat`, e.g. `C = 0` or any regular cross-holding
graph), the threshold vector `(((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ benchmarkThreshold)`
is identically `100`, so condition `(14)` fails for `17` companies (`i = 0, ..., 16`) and holds
for `83` companies (`i = 17, ..., 99`). -/
theorem benchmark_condition14_split {C : Matrix (Fin benchmarkDim) (Fin benchmarkDim) ℝ}
    (hC : IsCrossHoldingMatrix C) (cHat : ℝ)
    (hshare : ∀ i : Fin benchmarkDim, externalShare C i = cHat)
    (hrow : ∀ i : Fin benchmarkDim, ∑ l : Fin benchmarkDim, C i l = 1 - cHat) :
    let thresh := ((externalDiag C)⁻¹ - C * (externalDiag C)⁻¹) *ᵥ benchmarkThreshold
    (∀ i : Fin benchmarkDim, thresh i = 100) ∧
      (Finset.univ.filter fun i : Fin benchmarkDim ↦
        (benchmarkInvestments *ᵥ benchmarkPrices) i < thresh i).card = 17 ∧
      (Finset.univ.filter fun i : Fin benchmarkDim ↦
        thresh i ≤ (benchmarkInvestments *ᵥ benchmarkPrices) i).card = 83 := by
  intro thresh
  have hcHat_ne : cHat ≠ 0 := by
    rw [← hshare ⟨0, by decide⟩]
    exact hC.externalShare_ne_zero ⟨0, by decide⟩
  have hinv_vec : (externalDiag C)⁻¹ *ᵥ benchmarkThreshold = fun _ ↦ cHat⁻¹ * 100 := by
    ext l
    simp only [hC.inv_externalDiag_mulVec_apply, hshare, benchmarkThreshold]
  have hthresh : ∀ i : Fin benchmarkDim, thresh i = 100 := by
    intro i
    have heval : thresh i =
        cHat⁻¹ * 100 - ∑ l : Fin benchmarkDim, C i l * (cHat⁻¹ * 100) := by
      dsimp only [thresh]
      rw [Matrix.sub_mulVec, Pi.sub_apply, hinv_vec, ← Matrix.mulVec_mulVec, hinv_vec]
      simp only [Matrix.mulVec, dotProduct]
    rw [heval, ← Finset.sum_mul, hrow i]
    calc cHat⁻¹ * 100 - (1 - cHat) * (cHat⁻¹ * 100)
        = (cHat * cHat⁻¹) * 100 := by ring
      _ = 100 := by rw [mul_inv_cancel₀ hcHat_ne, one_mul]
  have hlt_iff : ∀ i : Fin benchmarkDim,
      (benchmarkInvestments *ᵥ benchmarkPrices) i < thresh i ↔ i.1 < 17 := by
    intro i
    rw [hthresh i, benchmarkInvestments, Matrix.one_mulVec, benchmarkPrices]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · by_contra hge
      push Not at hge
      have hcast : (17 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_le.mpr hge
      linarith
    · have hle : i.1 ≤ 16 := Nat.lt_succ_iff.mp h
      have hcast : (i.1 : ℝ) ≤ (16 : ℝ) := Nat.cast_le.mpr hle
      linarith
  have hle_iff : ∀ i : Fin benchmarkDim,
      thresh i ≤ (benchmarkInvestments *ᵥ benchmarkPrices) i ↔ 17 ≤ i.1 := by
    intro i
    rw [← not_lt, hlt_iff i, not_lt]
  have hcard17 : (Finset.univ.filter fun i : Fin benchmarkDim ↦ i.1 < 17).card = 17 := by
    decide
  have hcard83 : (Finset.univ.filter fun i : Fin benchmarkDim ↦ 17 ≤ i.1).card = 83 := by
    decide
  refine ⟨hthresh, ?_, ?_⟩
  · have hfilt : (Finset.univ.filter fun i : Fin benchmarkDim ↦
        (benchmarkInvestments *ᵥ benchmarkPrices) i < thresh i) =
        Finset.univ.filter fun i : Fin benchmarkDim ↦ i.1 < 17 := by
      ext i; simp [hlt_iff]
    rw [hfilt, hcard17]
  · have hfilt : (Finset.univ.filter fun i : Fin benchmarkDim ↦
        thresh i ≤ (benchmarkInvestments *ᵥ benchmarkPrices) i) =
        Finset.univ.filter fun i : Fin benchmarkDim ↦ 17 ≤ i.1 := by
      ext i; simp [hle_iff]
    rw [hfilt, hcard83]

/-- Specialization of `benchmark_condition14_split` to `C = 0` (`cHat = 1`). -/
theorem benchmark_condition14_split_zero :
    let thresh := ((externalDiag (0 : Matrix (Fin benchmarkDim) (Fin benchmarkDim) ℝ))⁻¹ -
      0 * (externalDiag (0 : Matrix (Fin benchmarkDim) (Fin benchmarkDim) ℝ))⁻¹) *ᵥ
        benchmarkThreshold
    (∀ i : Fin benchmarkDim, thresh i = 100) ∧
      (Finset.univ.filter fun i : Fin benchmarkDim ↦
        (benchmarkInvestments *ᵥ benchmarkPrices) i < thresh i).card = 17 ∧
      (Finset.univ.filter fun i : Fin benchmarkDim ↦
        thresh i ≤ (benchmarkInvestments *ᵥ benchmarkPrices) i).card = 83 :=
  benchmark_condition14_split (isCrossHoldingMatrix_zero benchmarkDim) 1
    (fun _ ↦ externalShare_zero _) (fun _ ↦ by simp)

/-- **Joint non-vacuity witness across Sections 2, 3, and 4**: on a non-degenerate two-company
network (`c₀₁ = 1 / 2`, `c₁₀ = 1 / 4`, strictly positive mutual cross-holdings), Theorem 2's
row-sum contraction condition `(19)` holds, `structureMatrix C r` is Schur stable, repaired `(LP1)`
admits an optimal stabilizing feedback matrix, and `(LP2)` admits an optimal external-asset
investment allocation. -/
theorem exists_nontrivial_stability_and_control_witness :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (r : Orthant 2) (KTilde : Matrix (Fin 2) (Fin 2) ℝ)
      (D : Matrix (Fin 2) (Fin 2) ℝ),
      IsCrossHoldingMatrix C ∧
      0 < C 0 1 ∧
      0 < C 1 0 ∧
      (∀ i : Fin 2,
        ∑ l ∈ Finset.univ.erase i,
          externalShare C i * C i l * (externalShare C l)⁻¹ < 1) ∧
      (structureMatrix C r).IsSchurStable ∧
      IsRepairedLP1Optimal C r (1 / 8) KTilde ∧
      IsLP2Optimal (![10, 10]) (![1, 1]) D := by
  let C : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else if i = 1 ∧ j = 0 then 1 / 4 else 0
  let r : Orthant 2 := fun _ ↦ true
  have hc0 : externalShare C 0 = 3 / 4 := by
    norm_num [C, externalShare_def, Fin.sum_univ_two]
  have hc1 : externalShare C 1 = 1 / 2 := by
    norm_num [C, externalShare_def, Fin.sum_univ_two]
  have hC : IsCrossHoldingMatrix C := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> simp [C]
    · fin_cases i <;> fin_cases j <;> simp_all [C] <;> norm_num
    · fin_cases i
      · simp only [Fin.zero_eta]; linarith [hc0]
      · simp only [Fin.mk_one]; linarith [hc1]
  have hsuff0 : ∑ l ∈ Finset.univ.erase (0 : Fin 2),
      externalShare C 0 * C 0 l * (externalShare C l)⁻¹ < 1 := by
    have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [herase, Finset.sum_singleton, hc0, hc1]
    norm_num [C]
  have hsuff1 : ∑ l ∈ Finset.univ.erase (1 : Fin 2),
      externalShare C 1 * C 1 l * (externalShare C l)⁻¹ < 1 := by
    have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [herase, Finset.sum_singleton, hc1, hc0]
    norm_num [C]
  have hsuff : ∀ i : Fin 2,
      ∑ l ∈ Finset.univ.erase i,
        externalShare C i * C i l * (externalShare C l)⁻¹ < 1 := by
    intro i
    fin_cases i
    · exact hsuff0
    · exact hsuff1
  obtain ⟨-, -, hschur⟩ := structureMatrix_opNorm_lt_one_and_schurStable hC r hsuff
  obtain ⟨KTilde, hKTilde⟩ :=
    exists_isRepairedLP1Optimal hC r (ε := 1 / 8) ⟨by norm_num, by norm_num⟩
  obtain ⟨D, hD⟩ :=
    exists_isLP2Optimal_of_demand_le_price (p := ![10, 10]) (u := ![1, 1])
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num)
  exact ⟨C, r, KTilde, D, hC, by norm_num [C], by norm_num [C], hsuff, hschur, hKTilde, hD⟩

end FinancialNetwork

end Papers.arxiv_2305_00838
