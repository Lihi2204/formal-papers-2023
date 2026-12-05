module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Lang Tong, "Dynamic Net
   Metering for Energy Communities", arXiv:2306.13677 (v1), https://arxiv.org/abs/2306.13677v1,
   DOI: https://doi.org/10.1109/TEMPR.2024.3354162. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Energy Community Resources, Concave Device Utilities, and DSO NEM X Benchmark

This module formalizes the foundational definitions and structural lemmas from Sections I-C and
II-A–C of Ahmed S. Alahmed and Lang Tong, *Dynamic Net Metering for Energy Communities*
(`arXiv:2306.13677v1`), under standard Lean axioms:

1. **Section I-C Notations (`intro_v2.tex`)**: real-number characterizations of Mathlib's canonical
   positive and negative part operators `x⁺` (`PosPart.posPart`) and `x⁻` (`NegPart.negPart`),
   including `x⁺ = max 0 x`, `x⁻ = -min 0 x`, complementarity `x⁺ * x⁻ = 0`, and non-negative
   homogeneity `(c * x)⁺ = c * x⁺`, `(c * x)⁻ = c * x⁻`.
2. **Section II-A Member Resources (`formulation_v2.tex`)**: device consumption bundles,
feasible consumption sets `\mathcal{D}_i`,
   member and coalition aggregate consumption (`d_{\mathcal{N}}`), renewable generation
   (`g_{\mathcal{N}}`), net consumption (`z_i`, `z_{\mathcal{N}}`), and net-consuming /
   net-producing states.
3. **Section II-B Community Pricing and Member Surplus (`formulation_v2.tex`;
   `AppProofs/IndRationality_ProofPayment.tex`)**: additive device
   utilities `U_i(\bm{d}_i)`, member surplus `S_i^\chi(\bm{d}_i, g_i)`, concave continuously
   differentiable device utilities `IsConcaveDeviceUtility` and community regularity
   `IsConcaveCommunity` built on Mathlib's `ConcaveOn`, `MonotoneOn`, `ContDiffOn`, and
   `HasDerivWithinAt`, derivation of the first-order concave supergradient and two-sided secant
   inequalities, clipped optimal device demand
   `optimalDeviceDemand`, pointwise device surplus maximization, and inverse-marginal, quadratic,
   and logarithmic utility constructors.
4. **Section II-C Standalone Prosumer Under DSO Pricing (`formulation_v2.tex`)**: the DSO's
regulated NEM X payment rule
   `nemPayment` (`P^{\mathrm{NEM}}(z) = \pi^+ z^+ - \pi^- z^-`), NEM 1.0 linearity when
   `\pi^- = \pi^+`, convex maximum representation `P^{\mathrm{NEM}}(z) = \max(\pi^+ z, \pi^- z)`,
   the linear supporting-hyperplane bound `mul_le_nemPayment`, and standalone benchmark surplus
   `nemSurplus`.

## Main declarations

* `Papers.arxiv_2306_13677.real_posPart_eq_max`,
  `Papers.arxiv_2306_13677.real_negPart_eq_neg_min`,
  `Papers.arxiv_2306_13677.real_posPart_mul_negPart`
* `Papers.arxiv_2306_13677.IsFeasibleBundle`, `Papers.arxiv_2306_13677.feasibleBundles`,
  `Papers.arxiv_2306_13677.IsFeasibleProfile`
* `Papers.arxiv_2306_13677.memberConsumption`, `Papers.arxiv_2306_13677.coalitionConsumption`,
  `Papers.arxiv_2306_13677.coalitionGeneration`, `Papers.arxiv_2306_13677.memberNetConsumption`,
  `Papers.arxiv_2306_13677.coalitionNetConsumption`,
  `Papers.arxiv_2306_13677.coalitionNetConsumption_eq_sub`
* `Papers.arxiv_2306_13677.IsNetConsuming`, `Papers.arxiv_2306_13677.IsNetProducing`
* `Papers.arxiv_2306_13677.memberUtility`, `Papers.arxiv_2306_13677.memberSurplus`
* `Papers.arxiv_2306_13677.IsConcaveDeviceUtility`, `Papers.arxiv_2306_13677.IsConcaveCommunity`
* `Papers.arxiv_2306_13677.concavity_secant_bounds`,
  `Papers.arxiv_2306_13677.optimalDeviceDemand`,
  `Papers.arxiv_2306_13677.optimalDeviceDemand_of_lt`,
  `Papers.arxiv_2306_13677.optimalDeviceDemand_of_mem_Icc`,
  `Papers.arxiv_2306_13677.optimalDeviceDemand_of_gt`,
  `Papers.arxiv_2306_13677.device_surplus_le_optimalDeviceDemand`
* `Papers.arxiv_2306_13677.isConcaveDeviceUtility_of_invOn`,
  `Papers.arxiv_2306_13677.isConcaveDeviceUtility_quadratic`,
  `Papers.arxiv_2306_13677.isConcaveDeviceUtility_log`
* `Papers.arxiv_2306_13677.nemPayment`, `Papers.arxiv_2306_13677.nemPayment_of_eq`,
  `Papers.arxiv_2306_13677.mul_le_nemPayment`, `Papers.arxiv_2306_13677.nemPayment_eq_max`,
  `Papers.arxiv_2306_13677.nemSurplus`

## Source correspondence

* Section I-C (`intro_v2.tex` line 65): `real_posPart_eq_max`, `real_negPart_eq_neg_min`,
  `real_posPart_mul_negPart` (building on Mathlib's `posPart_sub_negPart` and
  `posPart_add_negPart`).
* Section II-A (`formulation_v2.tex`):
  `IsFeasibleBundle`, `feasibleBundles`, `memberConsumption`, `coalitionConsumption`,
  `coalitionGeneration`, `memberNetConsumption`, `coalitionNetConsumption`,
  `coalitionNetConsumption_eq_sub`, `IsNetConsuming`, `IsNetProducing`.
* Section II-B & Appendix C (`formulation_v2.tex`;
  `AppProofs/IndRationality_ProofPayment.tex`):
  `memberUtility`, `memberSurplus`, `IsConcaveDeviceUtility`, `IsConcaveCommunity`,
  `concavity_secant_bounds`, `optimalDeviceDemand`, `device_surplus_le_optimalDeviceDemand`.
* Section II-C (`formulation_v2.tex`):
  `nemPayment`, `nemPayment_of_eq`, `nemSurplus`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_13677

/-! ### Section I-C: Positive and negative parts on `ℝ` -/

/-- For `x : ℝ`, the positive part `x⁺` agrees with `\max(0, x)`. -/
theorem real_posPart_eq_max (x : ℝ) : x⁺ = max 0 x := by
  rcases le_total 0 x with hx | hx
  · rw [posPart_eq_self.mpr hx, max_eq_right hx]
  · rw [posPart_eq_zero.mpr hx, max_eq_left hx]

/-- For `x : ℝ`, the negative part `x⁻` agrees with `-\min(0, x)`. -/
theorem real_negPart_eq_neg_min (x : ℝ) : x⁻ = -min 0 x := by
  rcases le_total 0 x with hx | hx
  · rw [negPart_eq_zero.mpr hx, min_eq_left hx, neg_zero]
  · rw [negPart_eq_neg.mpr hx, min_eq_right hx]

/-- Complementarity of the positive and negative parts on `ℝ`: `x⁺ * x⁻ = 0`. -/
theorem real_posPart_mul_negPart (x : ℝ) : x⁺ * x⁻ = 0 := by
  rcases le_total 0 x with hx | hx
  · rw [negPart_eq_zero.mpr hx, mul_zero]
  · rw [posPart_eq_zero.mpr hx, zero_mul]

/-- Non-negative homogeneity of the positive part on `ℝ`: `(c * x)⁺ = c * x⁺` for `0 ≤ c`. -/
theorem real_posPart_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : (c * x)⁺ = c * x⁺ := by
  rcases le_total 0 x with hx | hx
  · rw [posPart_eq_self.mpr (mul_nonneg hc hx), posPart_eq_self.mpr hx]
  · rw [posPart_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos hc hx),
      posPart_eq_zero.mpr hx, mul_zero]

/-- Non-negative homogeneity of the negative part on `ℝ`: `(c * x)⁻ = c * x⁻` for `0 ≤ c`. -/
theorem real_negPart_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : (c * x)⁻ = c * x⁻ := by
  rcases le_total 0 x with hx | hx
  · rw [negPart_eq_zero.mpr (mul_nonneg hc hx), negPart_eq_zero.mpr hx, mul_zero]
  · rw [negPart_eq_neg.mpr (mul_nonpos_of_nonneg_of_nonpos hc hx),
      negPart_eq_neg.mpr hx, mul_neg]

/-! ### Section II-A: Member and community resources -/

section Resources

variable {ι κ : Type*}

/-- Device consumption bundle feasibility `\bm{d}_i \in \mathcal{D}_i`, requiring
`\underline{d}_{ik} \le d_{ik} \le \overline{d}_{ik}` for all devices `k \in K`. -/
def IsFeasibleBundle (K : Finset κ) (dMin dMax d_i : κ → ℝ) : Prop :=
  ∀ k ∈ K, dMin k ≤ d_i k ∧ d_i k ≤ dMax k

@[simp]
theorem isFeasibleBundle_iff {K : Finset κ} {dMin dMax d_i : κ → ℝ} :
    IsFeasibleBundle K dMin dMax d_i ↔ ∀ k ∈ K, dMin k ≤ d_i k ∧ d_i k ≤ dMax k := by rfl

/-- The feasible consumption bundle set
`\mathcal{D}_i := \{\bm{d}_i : \underline{\bm{d}}_i \preceq \bm{d}_i \preceq \overline{\bm{d}}_i\}`.
-/
def feasibleBundles (K : Finset κ) (dMin dMax : κ → ℝ) : Set (κ → ℝ) :=
  {d_i | IsFeasibleBundle K dMin dMax d_i}

@[simp]
theorem mem_feasibleBundles_iff {K : Finset κ} {dMin dMax d_i : κ → ℝ} :
    d_i ∈ feasibleBundles K dMin dMax ↔ IsFeasibleBundle K dMin dMax d_i := by rfl

/-- When `0 ≤ dMin k` for all `k ∈ K`, every feasible bundle in `\mathcal{D}_i` is componentwise
non-negative. -/
theorem nonneg_of_mem_feasibleBundles {K : Finset κ} {dMin dMax d_i : κ → ℝ}
    (hd0 : ∀ k ∈ K, 0 ≤ dMin k) (hd : d_i ∈ feasibleBundles K dMin dMax) {k : κ} (hk : k ∈ K) :
    0 ≤ d_i k := by
  exact (hd0 k hk).trans ((mem_feasibleBundles_iff.mp hd k hk).1)

/-- A coalition consumption profile `d` is feasible on `S` if every member `i \in S` selects a
feasible device consumption bundle in `\mathcal{D}_i`. -/
def IsFeasibleProfile (S : Finset ι) (K : Finset κ) (dMin dMax d : ι → κ → ℝ) : Prop :=
  ∀ i ∈ S, IsFeasibleBundle K (dMin i) (dMax i) (d i)

@[simp]
theorem isFeasibleProfile_iff {S : Finset ι} {K : Finset κ} {dMin dMax d : ι → κ → ℝ} :
    IsFeasibleProfile S K dMin dMax d ↔ ∀ i ∈ S, IsFeasibleBundle K (dMin i) (dMax i) (d i) := by
  rfl

/-- Total consumption `\bm{1}^\top \bm{d}_i := \sum_{k \in K} d_{ik}` of member `i` across
devices `K`. -/
def memberConsumption (K : Finset κ) (d_i : κ → ℝ) : ℝ := ∑ k ∈ K, d_i k

theorem memberConsumption_def (K : Finset κ) (d_i : κ → ℝ) :
    memberConsumption K d_i = ∑ k ∈ K, d_i k := by rfl

/-- Aggregate consumption `d_S := \sum_{i \in S} \bm{1}^\top \bm{d}_i` of coalition `S`. -/
def coalitionConsumption (S : Finset ι) (K : Finset κ) (d : ι → κ → ℝ) : ℝ :=
  ∑ i ∈ S, memberConsumption K (d i)

theorem coalitionConsumption_def (S : Finset ι) (K : Finset κ) (d : ι → κ → ℝ) :
    coalitionConsumption S K d = ∑ i ∈ S, memberConsumption K (d i) := by rfl

/-- Aggregate renewable distributed generation `g_S := \sum_{i \in S} g_i` of coalition `S`. -/
def coalitionGeneration (S : Finset ι) (g : ι → ℝ) : ℝ := ∑ i ∈ S, g i

theorem coalitionGeneration_def (S : Finset ι) (g : ι → ℝ) :
    coalitionGeneration S g = ∑ i ∈ S, g i := by rfl

/-- Net energy consumption `z_i := \bm{1}^\top \bm{d}_i - g_i` of member `i`. -/
def memberNetConsumption (K : Finset κ) (d_i : κ → ℝ) (g_i : ℝ) : ℝ :=
  memberConsumption K d_i - g_i

theorem memberNetConsumption_def (K : Finset κ) (d_i : κ → ℝ) (g_i : ℝ) :
    memberNetConsumption K d_i g_i = memberConsumption K d_i - g_i := by rfl

/-- Aggregate net energy consumption `z_S := \sum_{i \in S} z_i` of coalition `S`. -/
def coalitionNetConsumption (S : Finset ι) (K : Finset κ) (d : ι → κ → ℝ) (g : ι → ℝ) : ℝ :=
  ∑ i ∈ S, memberNetConsumption K (d i) (g i)

theorem coalitionNetConsumption_def (S : Finset ι) (K : Finset κ) (d : ι → κ → ℝ) (g : ι → ℝ) :
    coalitionNetConsumption S K d g = ∑ i ∈ S, memberNetConsumption K (d i) (g i) := by rfl

/-- Aggregate net consumption equals aggregate consumption minus aggregate renewable generation:
`z_S = \sum_{i \in S} z_i = d_S - g_S`. -/
@[simp]
theorem coalitionNetConsumption_eq_sub (S : Finset ι) (K : Finset κ) (d : ι → κ → ℝ) (g : ι → ℝ) :
    coalitionNetConsumption S K d g = coalitionConsumption S K d - coalitionGeneration S g := by
  simp only [coalitionNetConsumption, memberNetConsumption, coalitionConsumption,
    coalitionGeneration, Finset.sum_sub_distrib]

/-- Predicate for a net-consuming state `0 \le z_i`. -/
def IsNetConsuming (z_i : ℝ) : Prop := 0 ≤ z_i

@[simp]
theorem isNetConsuming_iff {z_i : ℝ} : IsNetConsuming z_i ↔ 0 ≤ z_i := by rfl

/-- Predicate for a net-producing state `z_i < 0`. -/
def IsNetProducing (z_i : ℝ) : Prop := z_i < 0

@[simp]
theorem isNetProducing_iff {z_i : ℝ} : IsNetProducing z_i ↔ z_i < 0 := by rfl

end Resources

/-! ### Section II-B: Community pricing, concave device utilities, and member surplus -/

section UtilityAndSurplus

variable {ι κ : Type*}

/-- Additive consumption utility `U_i(\bm{d}_i) := \sum_{k \in K} U_{ik}(d_{ik})` of member `i`. -/
def memberUtility (K : Finset κ) (U_i : κ → ℝ → ℝ) (d_i : κ → ℝ) : ℝ :=
  ∑ k ∈ K, U_i k (d_i k)

theorem memberUtility_def (K : Finset κ) (U_i : κ → ℝ → ℝ) (d_i : κ → ℝ) :
    memberUtility K U_i d_i = ∑ k ∈ K, U_i k (d_i k) := by rfl

/-- Surplus `S_i^\chi(\bm{d}_i, g_i) := U_i(\bm{d}_i) - P_i^\chi(z_i)` of member `i` under payment
function `P_i`. -/
def memberSurplus (K : Finset κ) (U_i : κ → ℝ → ℝ) (P_i : ℝ → ℝ) (d_i : κ → ℝ) (g_i : ℝ) : ℝ :=
  memberUtility K U_i d_i - P_i (memberNetConsumption K d_i g_i)

theorem memberSurplus_def (K : Finset κ) (U_i : κ → ℝ → ℝ) (P_i : ℝ → ℝ)
    (d_i : κ → ℝ) (g_i : ℝ) :
    memberSurplus K U_i P_i d_i g_i =
      memberUtility K U_i d_i - P_i (memberNetConsumption K d_i g_i) := by rfl

/-- Concave continuously differentiable device utility specification on `[dMin, dMax]` (`0 \le dMin
\le dMax`) with marginal utility `L = U'` and inverse marginal utility `f = L^{-1}` over price
interval `[\piMin, \piMax]`:
* `U` is concave (`ConcaveOn ℝ (Set.Icc dMin dMax) U`), non-decreasing
  (`MonotoneOn U (Set.Icc dMin dMax)`), and continuously differentiable
  (`ContDiffOn ℝ 1 U (Set.Icc dMin dMax)`) with derivative `L` within `[dMin, dMax]`;
* `f` is continuous and antitone on `[\piMin, \piMax]`, inverting `L` on `[dMin, dMax]` with
  consistent endpoint slopes when clipped below `dMin` or above `dMax`. -/
def IsConcaveDeviceUtility (πMin πMax dMin dMax : ℝ) (U L f : ℝ → ℝ) : Prop :=
  0 ≤ dMin ∧ dMin ≤ dMax ∧
  ConcaveOn ℝ (Set.Icc dMin dMax) U ∧
  MonotoneOn U (Set.Icc dMin dMax) ∧
  ContDiffOn ℝ 1 U (Set.Icc dMin dMax) ∧
  (∀ x ∈ Set.Icc dMin dMax, HasDerivWithinAt U (L x) (Set.Icc dMin dMax) x) ∧
  ContinuousOn f (Set.Icc πMin πMax) ∧
  AntitoneOn f (Set.Icc πMin πMax) ∧
  ∀ y ∈ Set.Icc πMin πMax,
    (f y ∈ Set.Icc dMin dMax → L (f y) = y) ∧
    (f y < dMin → L dMin ≤ y) ∧
    (dMax < f y → y ≤ L dMax)

theorem isConcaveDeviceUtility_iff {πMin πMax dMin dMax : ℝ} {U L f : ℝ → ℝ} :
    IsConcaveDeviceUtility πMin πMax dMin dMax U L f ↔
      0 ≤ dMin ∧ dMin ≤ dMax ∧
      ConcaveOn ℝ (Set.Icc dMin dMax) U ∧
      MonotoneOn U (Set.Icc dMin dMax) ∧
      ContDiffOn ℝ 1 U (Set.Icc dMin dMax) ∧
      (∀ x ∈ Set.Icc dMin dMax, HasDerivWithinAt U (L x) (Set.Icc dMin dMax) x) ∧
      ContinuousOn f (Set.Icc πMin πMax) ∧
      AntitoneOn f (Set.Icc πMin πMax) ∧
      ∀ y ∈ Set.Icc πMin πMax,
        (f y ∈ Set.Icc dMin dMax → L (f y) = y) ∧
        (f y < dMin → L dMin ≤ y) ∧
        (dMax < f y → y ≤ L dMax) := by rfl

theorem IsConcaveDeviceUtility.dMin_nonneg {πMin πMax dMin dMax : ℝ} {U L f : ℝ → ℝ}
    (h : IsConcaveDeviceUtility πMin πMax dMin dMax U L f) : 0 ≤ dMin := h.1

theorem IsConcaveDeviceUtility.dMin_le_dMax {πMin πMax dMin dMax : ℝ} {U L f : ℝ → ℝ}
    (h : IsConcaveDeviceUtility πMin πMax dMin dMax U L f) : dMin ≤ dMax := h.2.1

theorem IsConcaveDeviceUtility.concaveOn {πMin πMax dMin dMax : ℝ} {U L f : ℝ → ℝ}
    (h : IsConcaveDeviceUtility πMin πMax dMin dMax U L f) :
    ConcaveOn ℝ (Set.Icc dMin dMax) U := h.2.2.1

theorem IsConcaveDeviceUtility.monotoneOn {πMin πMax dMin dMax : ℝ} {U L f : ℝ → ℝ}
    (h : IsConcaveDeviceUtility πMin πMax dMin dMax U L f) :
    MonotoneOn U (Set.Icc dMin dMax) := h.2.2.2.1

theorem IsConcaveDeviceUtility.contDiffOn {πMin πMax dMin dMax : ℝ} {U L f : ℝ → ℝ}
    (h : IsConcaveDeviceUtility πMin πMax dMin dMax U L f) :
    ContDiffOn ℝ 1 U (Set.Icc dMin dMax) := h.2.2.2.2.1

theorem IsConcaveDeviceUtility.hasDerivWithinAt {πMin πMax dMin dMax : ℝ} {U L f : ℝ → ℝ}
    (h : IsConcaveDeviceUtility πMin πMax dMin dMax U L f)
    {x : ℝ} (hx : x ∈ Set.Icc dMin dMax) :
    HasDerivWithinAt U (L x) (Set.Icc dMin dMax) x := h.2.2.2.2.2.1 x hx

theorem IsConcaveDeviceUtility.continuousOn_invMarginal {πMin πMax dMin dMax : ℝ} {U L f : ℝ → ℝ}
    (h : IsConcaveDeviceUtility πMin πMax dMin dMax U L f) :
    ContinuousOn f (Set.Icc πMin πMax) := h.2.2.2.2.2.2.1

theorem IsConcaveDeviceUtility.antitoneOn_invMarginal {πMin πMax dMin dMax : ℝ} {U L f : ℝ → ℝ}
    (h : IsConcaveDeviceUtility πMin πMax dMin dMax U L f) :
    AntitoneOn f (Set.Icc πMin πMax) := h.2.2.2.2.2.2.2.1

theorem IsConcaveDeviceUtility.marginal_invMarginal {πMin πMax dMin dMax : ℝ} {U L f : ℝ → ℝ}
    (h : IsConcaveDeviceUtility πMin πMax dMin dMax U L f)
    {y : ℝ} (hy : y ∈ Set.Icc πMin πMax) (hfy : f y ∈ Set.Icc dMin dMax) :
    L (f y) = y := (h.2.2.2.2.2.2.2.2 y hy).1 hfy

theorem IsConcaveDeviceUtility.marginal_dMin_le {πMin πMax dMin dMax : ℝ} {U L f : ℝ → ℝ}
    (h : IsConcaveDeviceUtility πMin πMax dMin dMax U L f)
    {y : ℝ} (hy : y ∈ Set.Icc πMin πMax) (hfy : f y < dMin) :
    L dMin ≤ y := (h.2.2.2.2.2.2.2.2 y hy).2.1 hfy

theorem IsConcaveDeviceUtility.le_marginal_dMax {πMin πMax dMin dMax : ℝ} {U L f : ℝ → ℝ}
    (h : IsConcaveDeviceUtility πMin πMax dMin dMax U L f)
    {y : ℝ} (hy : y ∈ Set.Icc πMin πMax) (hfy : dMax < f y) :
    y ≤ L dMax := (h.2.2.2.2.2.2.2.2 y hy).2.2 hfy

/-- Any function `U` that is concave on `[dMin, dMax]` with derivative `L(x)` within `[dMin, dMax]`
satisfies the first-order supergradient inequality `U(y) - U(x) \le L(x) (y - x)`. -/
theorem sub_le_mul_sub_of_concaveOn_hasDerivWithinAt {dMin dMax : ℝ} {U L : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc dMin dMax) U)
    (hderiv : ∀ x ∈ Set.Icc dMin dMax, HasDerivWithinAt U (L x) (Set.Icc dMin dMax) x)
    {x y : ℝ} (hx : x ∈ Set.Icc dMin dMax) (hy : y ∈ Set.Icc dMin dMax) :
    U y - U x ≤ L x * (y - x) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hsl : slope U x y ≤ L x :=
      hconc.slope_le_of_hasDerivWithinAt hx hy hxy (hderiv x hx)
    rwa [slope_def_field, div_le_iff₀ (sub_pos.mpr hxy)] at hsl
  · simp
  · have hsl : L x ≤ slope U y x :=
      hconc.le_slope_of_hasDerivWithinAt hy hx hyx (hderiv x hx)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hyx)] at hsl
    linarith

/-- First-order concave supergradient inequality for a concave differentiable device utility:
`U(y) - U(x) \le L(x) (y - x)` for all `x, y \in [dMin, dMax]`. -/
theorem IsConcaveDeviceUtility.sub_le_mul_sub {πMin πMax dMin dMax : ℝ} {U L f : ℝ → ℝ}
    (h : IsConcaveDeviceUtility πMin πMax dMin dMax U L f)
    {x y : ℝ} (hx : x ∈ Set.Icc dMin dMax) (hy : y ∈ Set.Icc dMin dMax) :
    U y - U x ≤ L x * (y - x) :=
  sub_le_mul_sub_of_concaveOn_hasDerivWithinAt h.concaveOn
    (fun _ hz ↦ h.hasDerivWithinAt hz) hx hy

/-- Upper secant bound from concavity: for `x < y` in `[dMin, dMax]`,
`(U(y) - U(x)) / (y - x) \le L(x)`. -/
theorem secant_le_marginal {πMin πMax dMin dMax : ℝ} {U L f : ℝ → ℝ}
    (h : IsConcaveDeviceUtility πMin πMax dMin dMax U L f)
    {x y : ℝ} (hx : x ∈ Set.Icc dMin dMax) (hy : y ∈ Set.Icc dMin dMax) (hxy : x < y) :
    (U y - U x) / (y - x) ≤ L x := by
  rw [div_le_iff₀ (sub_pos.mpr hxy)]
  exact h.sub_le_mul_sub hx hy

/-- Lower secant bound from concavity: for `x < y` in `[dMin, dMax]`,
`L(y) \le (U(y) - U(x)) / (y - x)`. -/
theorem marginal_le_secant {πMin πMax dMin dMax : ℝ} {U L f : ℝ → ℝ}
    (h : IsConcaveDeviceUtility πMin πMax dMin dMax U L f)
    {x y : ℝ} (hx : x ∈ Set.Icc dMin dMax) (hy : y ∈ Set.Icc dMin dMax) (hxy : x < y) :
    L y ≤ (U y - U x) / (y - x) := by
  rw [le_div_iff₀ (sub_pos.mpr hxy)]
  have h1 : U x - U y ≤ L y * (x - y) := h.sub_le_mul_sub hy hx
  linarith

/-- Two-sided concavity secant inequality `L(y) \le (U(y) - U(x)) / (y - x) \le L(x)` for `x < y`
in `[dMin, dMax]`. -/
theorem concavity_secant_bounds {πMin πMax dMin dMax : ℝ} {U L f : ℝ → ℝ}
    (h : IsConcaveDeviceUtility πMin πMax dMin dMax U L f)
    {x y : ℝ} (hx : x ∈ Set.Icc dMin dMax) (hy : y ∈ Set.Icc dMin dMax) (hxy : x < y) :
    L y ≤ (U y - U x) / (y - x) ∧ (U y - U x) / (y - x) ≤ L x :=
  ⟨marginal_le_secant h hx hy hxy, secant_le_marginal h hx hy hxy⟩

/-- The marginal utility `L` of a concave differentiable device is antitone on `[dMin, dMax]`. -/
theorem antitoneOn_marginal {πMin πMax dMin dMax : ℝ} {U L f : ℝ → ℝ}
    (h : IsConcaveDeviceUtility πMin πMax dMin dMax U L f) :
    AntitoneOn L (Set.Icc dMin dMax) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · exact (marginal_le_secant h hx hy hlt).trans (secant_le_marginal h hx hy hlt)

/-- Community-level regularity predicate for coalition `S` with devices `K` under regulated NEM X
rates `0 \le \piMin \le \piMax`, requiring every member device `(i, k) \in S \times K` to satisfy
`IsConcaveDeviceUtility`. -/
def IsConcaveCommunity (S : Finset ι) (K : Finset κ) (πMin πMax : ℝ)
    (dMin dMax : ι → κ → ℝ) (U L f : ι → κ → ℝ → ℝ) : Prop :=
  0 ≤ πMin ∧ πMin ≤ πMax ∧
    ∀ i ∈ S, ∀ k ∈ K,
      IsConcaveDeviceUtility πMin πMax (dMin i k) (dMax i k) (U i k) (L i k) (f i k)

theorem isConcaveCommunity_iff {S : Finset ι} {K : Finset κ} {πMin πMax : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ} :
    IsConcaveCommunity S K πMin πMax dMin dMax U L f ↔
      0 ≤ πMin ∧ πMin ≤ πMax ∧
        ∀ i ∈ S, ∀ k ∈ K,
          IsConcaveDeviceUtility πMin πMax (dMin i k) (dMax i k) (U i k) (L i k) (f i k) := by
  rfl

theorem IsConcaveCommunity.piMin_nonneg {S : Finset ι} {K : Finset κ} {πMin πMax : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (h : IsConcaveCommunity S K πMin πMax dMin dMax U L f) : 0 ≤ πMin := h.1

theorem IsConcaveCommunity.piMin_le_piMax {S : Finset ι} {K : Finset κ} {πMin πMax : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (h : IsConcaveCommunity S K πMin πMax dMin dMax U L f) : πMin ≤ πMax := h.2.1

theorem IsConcaveCommunity.device {S : Finset ι} {K : Finset κ} {πMin πMax : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (h : IsConcaveCommunity S K πMin πMax dMin dMax U L f)
    {i : ι} (hi : i ∈ S) {k : κ} (hk : k ∈ K) :
    IsConcaveDeviceUtility πMin πMax (dMin i k) (dMax i k) (U i k) (L i k) (f i k) :=
  h.2.2 i hi k hk

/-- Any sub-coalition `H \subseteq S` of a concave community `S` is itself a concave community. -/
theorem IsConcaveCommunity.mono {S H : Finset ι} {K : Finset κ} {πMin πMax : ℝ}
    {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (h : IsConcaveCommunity S K πMin πMax dMin dMax U L f) (hHS : H ⊆ S) :
    IsConcaveCommunity H K πMin πMax dMin dMax U L f :=
  ⟨h.piMin_nonneg, h.piMin_le_piMax, fun _ hi _ hk ↦ h.device (hHS hi) hk⟩

/-- Clipped optimal device consumption demand
`\max(\underline{d}_{ik}, \min(f_{ik}(y), \overline{d}_{ik}))` at price `y`. -/
def optimalDeviceDemand (dMin dMax : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  max dMin (min (f y) dMax)

theorem optimalDeviceDemand_def (dMin dMax : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    optimalDeviceDemand dMin dMax f y = max dMin (min (f y) dMax) := by rfl

/-- When `f(y) < dMin` and `dMin \le dMax`, `optimalDeviceDemand` clips to `dMin`. -/
theorem optimalDeviceDemand_of_lt {dMin dMax : ℝ} (hd : dMin ≤ dMax) {f : ℝ → ℝ} {y : ℝ}
    (hfy : f y < dMin) : optimalDeviceDemand dMin dMax f y = dMin := by
  rw [optimalDeviceDemand, min_eq_left (hfy.le.trans hd), max_eq_left hfy.le]

/-- When `f(y) \in [dMin, dMax]`, `optimalDeviceDemand` equals the unclipped value `f(y)`. -/
theorem optimalDeviceDemand_of_mem_Icc {dMin dMax : ℝ} {f : ℝ → ℝ} {y : ℝ}
    (hfy : f y ∈ Set.Icc dMin dMax) : optimalDeviceDemand dMin dMax f y = f y := by
  rw [optimalDeviceDemand, min_eq_left hfy.2, max_eq_right hfy.1]

/-- When `dMax < f(y)` and `dMin \le dMax`, `optimalDeviceDemand` clips to `dMax`. -/
theorem optimalDeviceDemand_of_gt {dMin dMax : ℝ} (hd : dMin ≤ dMax) {f : ℝ → ℝ} {y : ℝ}
    (hfy : dMax < f y) : optimalDeviceDemand dMin dMax f y = dMax := by
  rw [optimalDeviceDemand, min_eq_right hfy.le, max_eq_right hd]

/-- Clipped optimal device demand always lies in `[dMin, dMax]` when `dMin \le dMax`. -/
theorem optimalDeviceDemand_mem_Icc {dMin dMax : ℝ} (hd : dMin ≤ dMax) (f : ℝ → ℝ) (y : ℝ) :
    optimalDeviceDemand dMin dMax f y ∈ Set.Icc dMin dMax :=
  ⟨le_max_left _ _, max_le hd (min_le_right _ _)⟩

/-- Clipped optimal device demand is continuous on any set where `f` is continuous. -/
theorem continuousOn_optimalDeviceDemand {dMin dMax : ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) :
    ContinuousOn (optimalDeviceDemand dMin dMax f) s :=
  continuousOn_const.sup (hf.inf continuousOn_const)

/-- Clipped optimal device demand is antitone on any set where `f` is antitone. -/
theorem antitoneOn_optimalDeviceDemand {dMin dMax : ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    (hf : AntitoneOn f s) :
    AntitoneOn (optimalDeviceDemand dMin dMax f) s :=
  fun _ hx _ hy hxy ↦ max_le_max_left dMin (min_le_min_right dMax (hf hx hy hxy))

/-- First-order variational inequality for clipped optimal device demand: for any concave device,
price `y \in [\piMin, \piMax]`, and feasible consumption `x \in [dMin, dMax]`,
`U(x) - U(d^*(y)) \le y (x - d^*(y))`. -/
theorem utility_sub_optimalDeviceDemand_le {πMin πMax dMin dMax : ℝ} {U L f : ℝ → ℝ}
    (h : IsConcaveDeviceUtility πMin πMax dMin dMax U L f)
    {y : ℝ} (hy : y ∈ Set.Icc πMin πMax) {x : ℝ} (hx : x ∈ Set.Icc dMin dMax) :
    U x - U (optimalDeviceDemand dMin dMax f y) ≤
      y * (x - optimalDeviceDemand dMin dMax f y) := by
  have hd : dMin ≤ dMax := h.dMin_le_dMax
  have hd_mem : optimalDeviceDemand dMin dMax f y ∈ Set.Icc dMin dMax :=
    optimalDeviceDemand_mem_Icc hd f y
  have hconc :
      U x - U (optimalDeviceDemand dMin dMax f y) ≤
        L (optimalDeviceDemand dMin dMax f y) * (x - optimalDeviceDemand dMin dMax f y) :=
    h.sub_le_mul_sub hd_mem hx
  rcases lt_or_ge (f y) dMin with hlt | hge
  · have hopt := optimalDeviceDemand_of_lt hd hlt
    rw [hopt] at hconc ⊢
    exact hconc.trans
      (mul_le_mul_of_nonneg_right (h.marginal_dMin_le hy hlt) (sub_nonneg.mpr hx.1))
  · rcases lt_or_ge dMax (f y) with hgt | hle
    · have hopt := optimalDeviceDemand_of_gt hd hgt
      rw [hopt] at hconc ⊢
      exact hconc.trans
        (mul_le_mul_of_nonpos_right (h.le_marginal_dMax hy hgt) (sub_nonpos.mpr hx.2))
    · have hfy_mem : f y ∈ Set.Icc dMin dMax := ⟨hge, hle⟩
      have hopt := optimalDeviceDemand_of_mem_Icc hfy_mem
      rw [hopt, h.marginal_invMarginal hy hfy_mem] at hconc
      rwa [hopt]

/-- Pointwise device surplus optimality of `optimalDeviceDemand`: at price `y \in [\piMin, \piMax]`,
`d^*(y) = \max(dMin, \min(f(y), dMax))` maximizes `U(x) - y x` over all `x \in [dMin, dMax]`. -/
theorem device_surplus_le_optimalDeviceDemand {πMin πMax dMin dMax : ℝ} {U L f : ℝ → ℝ}
    (h : IsConcaveDeviceUtility πMin πMax dMin dMax U L f)
    {y : ℝ} (hy : y ∈ Set.Icc πMin πMax) {x : ℝ} (hx : x ∈ Set.Icc dMin dMax) :
    U x - y * x ≤
      U (optimalDeviceDemand dMin dMax f y) - y * optimalDeviceDemand dMin dMax f y := by
  linarith [utility_sub_optimalDeviceDemand_le h hy hx]

/-- Constructor for `IsConcaveDeviceUtility` when `f = L^{-1}` is a right-inverse of an antitone
marginal utility `L` on an ambient domain `D \supseteq [dMin, dMax]`. -/
theorem isConcaveDeviceUtility_of_invOn {πMin πMax dMin dMax : ℝ} {U L f : ℝ → ℝ} {D : Set ℝ}
    (hd0 : 0 ≤ dMin) (hd : dMin ≤ dMax) (hD : Set.Icc dMin dMax ⊆ D)
    (hconc : ConcaveOn ℝ (Set.Icc dMin dMax) U)
    (hmono : MonotoneOn U (Set.Icc dMin dMax))
    (hc1 : ContDiffOn ℝ 1 U (Set.Icc dMin dMax))
    (hderiv : ∀ x ∈ Set.Icc dMin dMax, HasDerivWithinAt U (L x) (Set.Icc dMin dMax) x)
    (hL_anti : AntitoneOn L D)
    (hf_cont : ContinuousOn f (Set.Icc πMin πMax))
    (hf_anti : AntitoneOn f (Set.Icc πMin πMax))
    (hinv : ∀ y ∈ Set.Icc πMin πMax, f y ∈ D ∧ L (f y) = y) :
    IsConcaveDeviceUtility πMin πMax dMin dMax U L f := by
  refine ⟨hd0, hd, hconc, hmono, hc1, hderiv, hf_cont, hf_anti, fun y hy ↦ ?_⟩
  obtain ⟨hfD, hLf⟩ := hinv y hy
  refine ⟨fun _ ↦ hLf, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · exact (hL_anti hfD (hD ⟨le_rfl, hd⟩) hlt.le).trans_eq hLf
  · exact hLf.symm.trans_le (hL_anti (hD ⟨hd, le_rfl⟩) hfD hgt.le)

/-- Concavity criterion from a first-order supergradient inequality on a convex set `s`. -/
theorem concaveOn_of_sub_le_mul_sub {s : Set ℝ} (hs : Convex ℝ s) {U L : ℝ → ℝ}
    (hsub : ∀ x ∈ s, ∀ y ∈ s, U y - U x ≤ L x * (y - x)) :
    ConcaveOn ℝ s U := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y
  have hz : z ∈ s := hs hx hy ha hb hab
  have hxz : U x - U z ≤ L z * (x - z) := hsub z hz x hx
  have hyz : U y - U z ≤ L z * (y - z) := hsub z hz y hy
  have hax := mul_le_mul_of_nonneg_left hxz ha
  have hby := mul_le_mul_of_nonneg_left hyz hb
  simp only [z, smul_eq_mul] at hax hby ⊢
  have hlin : a * (L (a * x + b * y) * (x - (a * x + b * y))) +
      b * (L (a * x + b * y) * (y - (a * x + b * y))) =
      L (a * x + b * y) * ((1 - (a + b)) * (a * x + b * y)) := by ring
  rw [hab, sub_self, zero_mul, mul_zero] at hlin
  have hsum : a * U x + b * U y - (a + b) * U (a * x + b * y) ≤ 0 := by linarith
  rw [hab, one_mul] at hsum
  linarith

/-- Quadratic device utility constructor for `U(d) = \alpha d - \frac{1}{2} \beta d^2` with
marginal utility `L(d) = \alpha - \beta d` and inverse marginal `f(y) = (\alpha - y) / \beta`
when `0 < \beta`, `0 \le dMin \le dMax`, and `0 \le \alpha - \beta dMax`. -/
theorem isConcaveDeviceUtility_quadratic (πMin πMax dMin dMax α β : ℝ)
    (hβ : 0 < β) (hd0 : 0 ≤ dMin) (hd : dMin ≤ dMax) (hL_nonneg : 0 ≤ α - β * dMax) :
    IsConcaveDeviceUtility πMin πMax dMin dMax
      (fun d ↦ α * d - 1 / 2 * β * d ^ 2)
      (fun d ↦ α - β * d)
      (fun y ↦ (α - y) / β) := by
  have hsub : ∀ x y : ℝ,
      (α * y - 1 / 2 * β * y ^ 2) - (α * x - 1 / 2 * β * x ^ 2) ≤ (α - β * x) * (y - x) := by
    intro x y
    have hsq : 0 ≤ 1 / 2 * β * (y - x) ^ 2 := by positivity
    linarith [show (α * y - 1 / 2 * β * y ^ 2) - (α * x - 1 / 2 * β * x ^ 2) =
        (α - β * x) * (y - x) - 1 / 2 * β * (y - x) ^ 2 by ring]
  refine isConcaveDeviceUtility_of_invOn (D := Set.univ) hd0 hd (Set.subset_univ _)
    (concaveOn_of_sub_le_mul_sub (convex_Icc dMin dMax) fun x _ y _ ↦ hsub x y) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x _ y hy hxy
    have h1 := hsub y x
    have hLy : 0 ≤ α - β * y := by linarith [mul_le_mul_of_nonneg_left hy.2 hβ.le]
    have h2 : (α - β * y) * (x - y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hLy (sub_nonpos.mpr hxy)
    linarith
  · exact ((contDiff_const.mul contDiff_id).sub
      (contDiff_const.mul (contDiff_id.pow 2))).contDiffOn
  · intro x _
    have hd1 : HasDerivAt (fun d : ℝ ↦ α * d) (α * 1) x := (hasDerivAt_id x).const_mul α
    have hd2 : HasDerivAt (fun d : ℝ ↦ 1 / 2 * β * d ^ 2) (1 / 2 * β * (2 * x ^ 1)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (1 / 2 * β)
    convert (hd1.sub hd2).hasDerivWithinAt using 1
    ring
  · intro x _ y _ hxy
    linarith [mul_le_mul_of_nonneg_left hxy hβ.le]
  · exact (continuousOn_const.sub continuousOn_id).div_const β
  · intro x _ y _ hxy
    exact div_le_div_of_nonneg_right (sub_le_sub_left hxy α) hβ.le
  · intro y _
    refine ⟨trivial, ?_⟩
    rw [mul_div_cancel₀ _ hβ.ne', sub_sub_cancel]

/-- Logarithmic device utility constructor for `U(d) = \alpha \ln d` with marginal utility
`L(d) = \alpha / d` and inverse marginal utility `f(y) = \alpha / y` when `0 < \alpha`,
`0 < \piMin`, and `0 < dMin \le dMax`. -/
theorem isConcaveDeviceUtility_log (πMin πMax dMin dMax α : ℝ)
    (hα : 0 < α) (hπ0 : 0 < πMin) (hd0 : 0 < dMin) (hd : dMin ≤ dMax) :
    IsConcaveDeviceUtility πMin πMax dMin dMax
      (fun d ↦ α * Real.log d)
      (fun d ↦ α / d)
      (fun y ↦ α / y) := by
  have hsub_Ioi : Set.Icc dMin dMax ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le hd0 hx.1
  refine isConcaveDeviceUtility_of_invOn (D := Set.Ioi 0) hd0.le hd hsub_Ioi ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine concaveOn_of_sub_le_mul_sub (L := fun d ↦ α / d)
      (convex_Icc dMin dMax) fun x hx y hy ↦ ?_
    have hx_pos : 0 < x := hsub_Ioi hx
    have hy_pos : 0 < y := hsub_Ioi hy
    have hlog := Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
    rw [Real.log_div hy_pos.ne' hx_pos.ne'] at hlog
    have hmul : α * (Real.log y - Real.log x) ≤ α * (y / x - 1) :=
      mul_le_mul_of_nonneg_left hlog hα.le
    have hrew : α * (y / x - 1) = α / x * (y - x) := by field_simp [hx_pos.ne']
    linarith
  · intro x hx y _ hxy
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (hsub_Ioi hx) hxy) hα.le
  · exact (contDiffOn_const (c := α)).mul
      (Real.contDiffOn_log.mono fun x hx ↦ (hsub_Ioi hx).ne')
  · intro x hx
    have hx_ne : x ≠ 0 := (hsub_Ioi hx).ne'
    convert ((Real.hasDerivAt_log hx_ne).const_mul α).hasDerivWithinAt using 1
    ring
  · intro x hx y _ hxy
    exact div_le_div_of_nonneg_left hα.le hx hxy
  · exact continuousOn_const.div continuousOn_id fun y hy ↦ (lt_of_lt_of_le hπ0 hy.1).ne'
  · intro x hx y _ hxy
    exact div_le_div_of_nonneg_left hα.le (lt_of_lt_of_le hπ0 hx.1) hxy
  · intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hπ0 hy.1
    exact ⟨div_pos hα hy_pos, div_div_cancel₀ hα.ne'⟩

end UtilityAndSurplus

/-! ### Section II-C: Standalone prosumer under DSO pricing -/

section StandaloneNEM

variable {κ : Type*}

/-- Regulated net energy metering payment rule `P^{\mathrm{NEM}}(z) := \pi^+ z^+ - \pi^- z^-`
with retail import rate `\pi^+` and export rate `\pi^-`. -/
def nemPayment (πPlus πMinus z : ℝ) : ℝ := πPlus * z⁺ - πMinus * z⁻

theorem nemPayment_def (πPlus πMinus z : ℝ) :
    nemPayment πPlus πMinus z = πPlus * z⁺ - πMinus * z⁻ := by rfl

@[simp]
theorem nemPayment_zero (πPlus πMinus : ℝ) : nemPayment πPlus πMinus 0 = 0 := by
  simp [nemPayment]

/-- When import and export rates coincide (`\pi^- = \pi^+`), `nemPayment` reduces to the linear
tariff `P^{\mathrm{NEM}}(z) = \pi z`. -/
theorem nemPayment_of_eq (π z : ℝ) : nemPayment π π z = π * z := by
  rw [nemPayment, ← mul_sub, posPart_sub_negPart]

theorem nemPayment_of_nonneg (πPlus πMinus : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    nemPayment πPlus πMinus z = πPlus * z := by
  rw [nemPayment, posPart_eq_self.mpr hz, negPart_eq_zero.mpr hz, mul_zero, sub_zero]

theorem nemPayment_of_nonpos (πPlus πMinus : ℝ) {z : ℝ} (hz : z ≤ 0) :
    nemPayment πPlus πMinus z = πMinus * z := by
  rw [nemPayment, posPart_eq_zero.mpr hz, negPart_eq_neg.mpr hz, mul_zero, zero_sub,
    mul_neg, neg_neg]

theorem nemPayment_of_neg (πPlus πMinus : ℝ) {z : ℝ} (hz : z < 0) :
    nemPayment πPlus πMinus z = πMinus * z :=
  nemPayment_of_nonpos πPlus πMinus hz.le

/-- Any linear payment rate `\mu \in [\pi^-, \pi^+]` is bounded above by the piecewise linear NEM
payment: `\mu z \le P^{\mathrm{NEM}}(z)` for all `z \in \mathbb{R}`. -/
theorem mul_le_nemPayment {πPlus πMinus μ : ℝ} (hμ : μ ∈ Set.Icc πMinus πPlus) (z : ℝ) :
    μ * z ≤ nemPayment πPlus πMinus z := by
  rcases le_total 0 z with hz | hz
  · rw [nemPayment_of_nonneg πPlus πMinus hz]
    exact mul_le_mul_of_nonneg_right hμ.2 hz
  · rw [nemPayment_of_nonpos πPlus πMinus hz]
    exact mul_le_mul_of_nonpos_right hμ.1 hz

/-- Convex maximum representation of `nemPayment` when `\pi^- \le \pi^+`:
`P^{\mathrm{NEM}}(z) = \max(\pi^+ z, \pi^- z)`. -/
theorem nemPayment_eq_max {πPlus πMinus : ℝ} (hπ : πMinus ≤ πPlus) (z : ℝ) :
    nemPayment πPlus πMinus z = max (πPlus * z) (πMinus * z) := by
  rcases le_total 0 z with hz | hz
  · rw [nemPayment_of_nonneg πPlus πMinus hz, max_eq_left (mul_le_mul_of_nonneg_right hπ hz)]
  · rw [nemPayment_of_nonpos πPlus πMinus hz, max_eq_right (mul_le_mul_of_nonpos_right hπ hz)]

/-- Standalone prosumer benchmark surplus
`S_i^{\mathrm{NEM}}(\bm{d}_i, g_i) := U_i(\bm{d}_i) - P^{\mathrm{NEM}}(z_i)`. -/
def nemSurplus (K : Finset κ) (U_i : κ → ℝ → ℝ) (πPlus πMinus : ℝ) (d_i : κ → ℝ) (g_i : ℝ) : ℝ :=
  memberUtility K U_i d_i - nemPayment πPlus πMinus (memberNetConsumption K d_i g_i)

theorem nemSurplus_def (K : Finset κ) (U_i : κ → ℝ → ℝ) (πPlus πMinus : ℝ)
    (d_i : κ → ℝ) (g_i : ℝ) :
    nemSurplus K U_i πPlus πMinus d_i g_i =
      memberUtility K U_i d_i - nemPayment πPlus πMinus (memberNetConsumption K d_i g_i) := by rfl

theorem nemSurplus_eq_memberSurplus (K : Finset κ) (U_i : κ → ℝ → ℝ) (πPlus πMinus : ℝ)
    (d_i : κ → ℝ) (g_i : ℝ) :
    nemSurplus K U_i πPlus πMinus d_i g_i =
      memberSurplus K U_i (nemPayment πPlus πMinus) d_i g_i := by rfl

end StandaloneNEM

end Papers.arxiv_2306_13677

end
