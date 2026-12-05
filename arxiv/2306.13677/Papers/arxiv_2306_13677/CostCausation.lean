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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2306_13677.Defs

import Mathlib.Topology.Order.IntermediateValue

/-!
# Axiomatic Community Pricing, Bi-Level Welfare Maximization, and Threshold Primitives

This module formalizes Section II-D, Section III, and the threshold primitives of Section IV-A of
Ahmed S. Alahmed and Lang Tong, *Dynamic Net Metering for Energy Communities*
(`arXiv:2306.13677v1`), under standard Lean axioms:

1. **Section II-D Axiomatic Community Pricing (`formulation_v2.tex`, Axioms 1–4 and Definition 1)**:
   uniform payment functions (`IsUniformPayment`), monotonicity and
   cost-causation (`IsMonotoneCostCausation`), individual rationality
   (`IsIndividuallyRational`), profit neutrality (`IsProfitNeutral`), conformity with the
   cost-causation principle
   (`IsCostCausationConforming` and `costCausationSet`), and the
   proof that the DSO's regulated NEM X tariff violates profit neutrality when `\pi^- < \pi^+` and
   two members have opposite net consumption signs.
2. **Section III Decentralized Welfare Maximization (`DECWel_v2.tex`)**: lower-level member
bundle optimality `IsOptimalMemberBundle`,
   pointwise and measure-theoretic expected community social welfare (`communitySocialWelfare`,
   `centralizedWelfareObjective`, `expectedCommunityWelfare`, `expectedCentralizedWelfare`), and
   pointwise and expected Stackelberg equilibrium (`IsStackelbergEquilibrium`,
   `IsExpectedStackelbergEquilibrium`).
3. **Section IV-A Coalition Threshold and Net-Zero Price (`DNEM1_v2.tex`)**: the coalition
consumption threshold function `coalitionThreshold`
   (`f_{\mathcal{N}}(y)`), Intermediate Value Theorem solvability on `[f_S(\pi^+), f_S(\pi^-)]`, and
   the net-zero zone price `netZeroPrice` (`\pi^z(g_S)`).

## Main declarations

* `Papers.arxiv_2306_13677.IsUniformPayment`, `Papers.arxiv_2306_13677.IsMonotoneCostCausation`,
  `Papers.arxiv_2306_13677.IsIndividuallyRational`, `Papers.arxiv_2306_13677.IsProfitNeutral`
* `Papers.arxiv_2306_13677.IsCostCausationConforming`,
  `Papers.arxiv_2306_13677.costCausationSet`,
  `Papers.arxiv_2306_13677.not_isProfitNeutral_nemPayment`,
  `Papers.arxiv_2306_13677.not_mem_costCausationSet_nemPayment`
* `Papers.arxiv_2306_13677.IsOptimalMemberBundle`,
  `Papers.arxiv_2306_13677.communitySocialWelfare`,
  `Papers.arxiv_2306_13677.centralizedWelfareObjective`,
  `Papers.arxiv_2306_13677.expectedCommunityWelfare`,
  `Papers.arxiv_2306_13677.expectedCentralizedWelfare`
* `Papers.arxiv_2306_13677.IsStackelbergEquilibrium`,
  `Papers.arxiv_2306_13677.IsExpectedStackelbergEquilibrium`
* `Papers.arxiv_2306_13677.coalitionThreshold`, `Papers.arxiv_2306_13677.netZeroPrice`,
  `Papers.arxiv_2306_13677.netZeroPrice_mem_Icc`,
  `Papers.arxiv_2306_13677.coalitionThreshold_netZeroPrice`

## Source correspondence

* Section II-D (`formulation_v2.tex`):
  `IsUniformPayment`, `IsMonotoneCostCausation`, `IsIndividuallyRational`, `IsProfitNeutral`,
  `IsCostCausationConforming`, `costCausationSet`, `not_isProfitNeutral_nemPayment`.
* Section III (`DECWel_v2.tex`):
  `IsOptimalMemberBundle`, `communitySocialWelfare`, `centralizedWelfareObjective`,
  `expectedCommunityWelfare`, `expectedCentralizedWelfare`, `IsStackelbergEquilibrium`,
  `IsExpectedStackelbergEquilibrium`.
* Section IV-A (`DNEM1_v2.tex`):
  `coalitionThreshold`, `netZeroPrice`, `netZeroPrice_mem_Icc`, `coalitionThreshold_netZeroPrice`.

## Formalization Notes

* `DECWel_v2.tex` line 44 (`arXiv:2306.13677v1`): the prose definition of Stackelberg equilibrium
  drops `"for"` in `(a)` (`all \chi \in \mathcal{X}`) and writes `\chi`-independent `\psi^*` with
  `\forall \psi \in \Psi` in `(b)` on an expression with free `\chi`. `IsStackelbergEquilibrium`
  and `IsExpectedStackelbergEquilibrium` formalize the coherent bi-level problem defined in
  `\label{eq:LowerLevel}`–`\label{eq:UpperLevel}` and `AppProofs/Equilibrium_proof.tex`.
-/

public section

namespace Papers.arxiv_2306_13677

open MeasureTheory

/-! ### Section II-D: Axiomatic community pricing -/

section AxiomaticPricing

variable {ι κ : Type*}

/-- Uniform payment function property: any two community members `i, j \in S` with equal net
consumption `z_i = z_j` face equal payments `P_i(z_i) = P_j(z_j)`. -/
def IsUniformPayment (S : Finset ι) (P : ι → ℝ → ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ z_i z_j : ℝ, z_i = z_j → P i z_i = P j z_j

@[simp]
theorem isUniformPayment_iff {S : Finset ι} {P : ι → ℝ → ℝ} :
    IsUniformPayment S P ↔ ∀ i ∈ S, ∀ j ∈ S, ∀ z_i z_j : ℝ, z_i = z_j → P i z_i = P j z_j := by
  rfl

/-- Restricting uniform payment equality to distinct members `i \ne j` is equivalent to
`IsUniformPayment`. -/
theorem isUniformPayment_iff_ne {S : Finset ι} {P : ι → ℝ → ℝ} :
    IsUniformPayment S P ↔
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ z_i z_j : ℝ, z_i = z_j → P i z_i = P j z_j := by
  refine ⟨fun h i hi j hj _ z_i z_j hz ↦ h i hi j hj z_i z_j hz, fun h i hi j hj z_i z_j hz ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; exact congrArg (P i) hz
  · exact h i hi j hj hij z_i z_j hz

/-- Any member-independent payment function `P_i(z) = p(z)` satisfies `IsUniformPayment`. -/
theorem isUniformPayment_const (S : Finset ι) (p : ℝ → ℝ) :
    IsUniformPayment S (fun _ ↦ p) :=
  fun _ _ _ _ _ _ h ↦ congrArg p h

/-- Monotonicity and cost-causation property: every member's payment function `P_i` on coalition
`S` is monotonically non-decreasing and satisfies `P_i(0) = 0`. -/
def IsMonotoneCostCausation (S : Finset ι) (P : ι → ℝ → ℝ) : Prop :=
  ∀ i ∈ S, Monotone (P i) ∧ P i 0 = 0

@[simp]
theorem isMonotoneCostCausation_iff {S : Finset ι} {P : ι → ℝ → ℝ} :
    IsMonotoneCostCausation S P ↔ ∀ i ∈ S, Monotone (P i) ∧ P i 0 = 0 := by rfl

/-- Under `IsMonotoneCostCausation`, any member with non-negative net consumption (`0 \le z_i`)
pays a non-negative amount (`0 \le P_i(z_i)`). -/
theorem nonneg_of_nonneg_of_isMonotoneCostCausation {S : Finset ι} {P : ι → ℝ → ℝ}
    (hP : IsMonotoneCostCausation S P) {i : ι} (hi : i ∈ S) {z_i : ℝ} (hz : 0 ≤ z_i) :
    0 ≤ P i z_i := by
  have ⟨hmono, hzero⟩ := hP i hi
  rw [← hzero]
  exact hmono hz

/-- Under `IsMonotoneCostCausation`, any strictly net-consuming member (`0 < z_i`) faces a
non-negative payment (`0 \le P_i(z_i)`). -/
theorem nonneg_of_pos_of_isMonotoneCostCausation {S : Finset ι} {P : ι → ℝ → ℝ}
    (hP : IsMonotoneCostCausation S P) {i : ι} (hi : i ∈ S) {z_i : ℝ} (hz : 0 < z_i) :
    0 ≤ P i z_i :=
  nonneg_of_nonneg_of_isMonotoneCostCausation hP hi hz.le

/-- Under `IsMonotoneCostCausation`, any member with non-positive net consumption (`z_i \le 0`)
receives non-negative compensation (`P_i(z_i) \le 0`). -/
theorem nonpos_of_nonpos_of_isMonotoneCostCausation {S : Finset ι} {P : ι → ℝ → ℝ}
    (hP : IsMonotoneCostCausation S P) {i : ι} (hi : i ∈ S) {z_i : ℝ} (hz : z_i ≤ 0) :
    P i z_i ≤ 0 := by
  have ⟨hmono, hzero⟩ := hP i hi
  rw [← hzero]
  exact hmono hz

/-- Under `IsMonotoneCostCausation`, any strictly net-producing member (`z_i < 0`) receives
non-negative compensation (`P_i(z_i) \le 0`). -/
theorem nonpos_of_neg_of_isMonotoneCostCausation {S : Finset ι} {P : ι → ℝ → ℝ}
    (hP : IsMonotoneCostCausation S P) {i : ι} (hi : i ∈ S) {z_i : ℝ} (hz : z_i < 0) :
    P i z_i ≤ 0 :=
  nonpos_of_nonpos_of_isMonotoneCostCausation hP hi hz.le

/-- Under `IsUniformPayment` and `IsMonotoneCostCausation`, when two members `i, j \in S` have the
same net consumption sign (`0 \le z_i z_j`) and `|z_j| \le |z_i|`, `|P_j(z_j)| \le |P_i(z_i)|`. -/
theorem abs_le_abs_of_same_sign_of_isMonotoneCostCausation {S : Finset ι} {P : ι → ℝ → ℝ}
    (hunif : IsUniformPayment S P) (hmono : IsMonotoneCostCausation S P)
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) {z_i z_j : ℝ}
    (hsign : 0 ≤ z_i * z_j) (habs : |z_j| ≤ |z_i|) :
    |P j z_j| ≤ |P i z_i| := by
  rw [hunif j hj i hi z_j z_j rfl]
  have ⟨hm, _⟩ := hmono i hi
  rcases le_or_gt 0 z_i with hzi | hzi
  · rcases le_or_gt 0 z_j with hzj | hzj
    · rw [abs_of_nonneg hzj, abs_of_nonneg hzi] at habs
      have hPi_j : 0 ≤ P i z_j := nonneg_of_nonneg_of_isMonotoneCostCausation hmono hi hzj
      have hPi_i : 0 ≤ P i z_i := nonneg_of_nonneg_of_isMonotoneCostCausation hmono hi hzi
      rw [abs_of_nonneg hPi_j, abs_of_nonneg hPi_i]
      exact hm habs
    · have hzi0 : z_i = 0 := by
        by_contra hne
        have hmul : z_i * z_j < 0 :=
          mul_neg_of_pos_of_neg (lt_of_le_of_ne hzi (Ne.symm hne)) hzj
        linarith
      subst hzi0
      rw [abs_zero] at habs
      have hzj0 : z_j = 0 := abs_nonpos_iff.mp habs
      linarith
  · have hzj : z_j ≤ 0 := by
      by_contra! hzj_pos
      have hmul : z_i * z_j < 0 := mul_neg_of_neg_of_pos hzi hzj_pos
      linarith
    rw [abs_of_nonpos hzj, abs_of_neg hzi] at habs
    have hij : z_i ≤ z_j := by linarith
    have hPi_j : P i z_j ≤ 0 := nonpos_of_nonpos_of_isMonotoneCostCausation hmono hi hzj
    have hPi_i : P i z_i ≤ 0 := nonpos_of_neg_of_isMonotoneCostCausation hmono hi hzi
    rw [abs_of_nonpos hPi_j, abs_of_nonpos hPi_i]
    exact neg_le_neg (hm hij)

/-- Individual rationality property: for every member `i \in S`, the member's community surplus
`S_i^\chi(\bm{d}_i, g_i)` is at least the standalone benchmark surplus
`S_i^{\mathrm{NEM}}(\bm{d}_i', g_i)` for every feasible consumption bundle
`\bm{d}_i' \in \mathcal{D}_i`. -/
def IsIndividuallyRational (S : Finset ι) (K : Finset κ) (dMin dMax : ι → κ → ℝ)
    (U : ι → κ → ℝ → ℝ) (πPlus πMinus : ℝ) (P : ι → ℝ → ℝ) (d : ι → κ → ℝ) (g : ι → ℝ) : Prop :=
  ∀ i ∈ S, ∀ d_i ∈ feasibleBundles K (dMin i) (dMax i),
    nemSurplus K (U i) πPlus πMinus d_i (g i) ≤ memberSurplus K (U i) (P i) (d i) (g i)

@[simp]
theorem isIndividuallyRational_iff {S : Finset ι} {K : Finset κ} {dMin dMax : ι → κ → ℝ}
    {U : ι → κ → ℝ → ℝ} {πPlus πMinus : ℝ} {P : ι → ℝ → ℝ} {d : ι → κ → ℝ} {g : ι → ℝ} :
    IsIndividuallyRational S K dMin dMax U πPlus πMinus P d g ↔
      ∀ i ∈ S, ∀ d_i ∈ feasibleBundles K (dMin i) (dMax i),
        nemSurplus K (U i) πPlus πMinus d_i (g i) ≤ memberSurplus K (U i) (P i) (d i) (g i) := by
  rfl

/-- Under `IsIndividuallyRational` and a feasible profile `d`, every member `i \in S` achieves at
least its standalone NEM surplus evaluated at `d i`. -/
theorem nemSurplus_le_memberSurplus_of_isIndividuallyRational {S : Finset ι} {K : Finset κ}
    {dMin dMax : ι → κ → ℝ} {U : ι → κ → ℝ → ℝ} {πPlus πMinus : ℝ} {P : ι → ℝ → ℝ}
    {d : ι → κ → ℝ} {g : ι → ℝ}
    (hir : IsIndividuallyRational S K dMin dMax U πPlus πMinus P d g)
    (hfeas : IsFeasibleProfile S K dMin dMax d) {i : ι} (hi : i ∈ S) :
    nemSurplus K (U i) πPlus πMinus (d i) (g i) ≤ memberSurplus K (U i) (P i) (d i) (g i) :=
  hir i hi (d i) (mem_feasibleBundles_iff.mpr (isFeasibleProfile_iff.mp hfeas i hi))

/-- Profit neutrality (budget balance) property: the sum of community members' payments equals the
regulated NEM payment on the aggregate net consumption:
`\sum_{i \in S} P_i^\chi(z_i) = P^{\mathrm{NEM}}(\sum_{i \in S} z_i)`. -/
def IsProfitNeutral (S : Finset ι) (πPlus πMinus : ℝ) (P : ι → ℝ → ℝ) (z : ι → ℝ) : Prop :=
  ∑ i ∈ S, P i (z i) = nemPayment πPlus πMinus (∑ i ∈ S, z i)

@[simp]
theorem isProfitNeutral_iff {S : Finset ι} {πPlus πMinus : ℝ} {P : ι → ℝ → ℝ} {z : ι → ℝ} :
    IsProfitNeutral S πPlus πMinus P z ↔
      ∑ i ∈ S, P i (z i) = nemPayment πPlus πMinus (∑ i ∈ S, z i) := by rfl

/-- Cost-causation principle: a community payment rule `P` conforms with the cost-causation
principle if it satisfies uniform payment, monotonicity and cost-causation, individual rationality,
and profit neutrality. -/
def IsCostCausationConforming (S : Finset ι) (K : Finset κ) (dMin dMax : ι → κ → ℝ)
    (U : ι → κ → ℝ → ℝ) (πPlus πMinus : ℝ) (P : ι → ℝ → ℝ) (d : ι → κ → ℝ) (g : ι → ℝ) : Prop :=
  IsUniformPayment S P ∧
  IsMonotoneCostCausation S P ∧
  IsIndividuallyRational S K dMin dMax U πPlus πMinus P d g ∧
  IsProfitNeutral S πPlus πMinus P (fun i ↦ memberNetConsumption K (d i) (g i))

@[simp]
theorem isCostCausationConforming_iff {S : Finset ι} {K : Finset κ} {dMin dMax : ι → κ → ℝ}
    {U : ι → κ → ℝ → ℝ} {πPlus πMinus : ℝ} {P : ι → ℝ → ℝ} {d : ι → κ → ℝ} {g : ι → ℝ} :
    IsCostCausationConforming S K dMin dMax U πPlus πMinus P d g ↔
      IsUniformPayment S P ∧
      IsMonotoneCostCausation S P ∧
      IsIndividuallyRational S K dMin dMax U πPlus πMinus P d g ∧
      IsProfitNeutral S πPlus πMinus P (fun i ↦ memberNetConsumption K (d i) (g i)) := by rfl

/-- The set `\mathcal{A}` of cost-causation conforming community payment rules. -/
def costCausationSet (S : Finset ι) (K : Finset κ) (dMin dMax : ι → κ → ℝ)
    (U : ι → κ → ℝ → ℝ) (πPlus πMinus : ℝ) (d : ι → κ → ℝ) (g : ι → ℝ) : Set (ι → ℝ → ℝ) :=
  {P | IsCostCausationConforming S K dMin dMax U πPlus πMinus P d g}

@[simp]
theorem mem_costCausationSet_iff {S : Finset ι} {K : Finset κ} {dMin dMax : ι → κ → ℝ}
    {U : ι → κ → ℝ → ℝ} {πPlus πMinus : ℝ} {P : ι → ℝ → ℝ} {d : ι → κ → ℝ} {g : ι → ℝ} :
    P ∈ costCausationSet S K dMin dMax U πPlus πMinus d g ↔
      IsCostCausationConforming S K dMin dMax U πPlus πMinus P d g := by rfl

/-- When `\pi^- < \pi^+`, `nemPayment` is strictly subadditive whenever `z_1 > 0` and `z_2 < 0`. -/
theorem nemPayment_add_lt_of_pos_of_neg {πPlus πMinus z₁ z₂ : ℝ}
    (hπ : πMinus < πPlus) (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) :
    nemPayment πPlus πMinus (z₁ + z₂) <
      nemPayment πPlus πMinus z₁ + nemPayment πPlus πMinus z₂ := by
  rw [nemPayment_of_nonneg πPlus πMinus hz₁.le, nemPayment_of_neg πPlus πMinus hz₂]
  rcases le_total 0 (z₁ + z₂) with hsum | hsum
  · rw [nemPayment_of_nonneg πPlus πMinus hsum]
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hπ) hz₂]
  · rw [nemPayment_of_nonpos πPlus πMinus hsum]
    linarith [mul_pos (sub_pos.mpr hπ) hz₁]

/-- The regulated NEM tariff `P^{\mathrm{NEM}}` fails profit neutrality whenever `\pi^- < \pi^+`
and a two-member coalition `{i, j}` has one strictly net-consuming member (`z_i > 0`) and one
strictly net-producing member (`z_j < 0`). -/
theorem not_isProfitNeutral_nemPayment [DecidableEq ι] {πPlus πMinus : ℝ} (hπ : πMinus < πPlus)
    {i j : ι} (hij : i ≠ j) {z : ι → ℝ} (hzi : 0 < z i) (hzj : z j < 0) :
    ¬ IsProfitNeutral ({i, j} : Finset ι) πPlus πMinus (fun _ ↦ nemPayment πPlus πMinus) z := by
  rw [isProfitNeutral_iff, Finset.sum_pair hij, Finset.sum_pair hij]
  exact (nemPayment_add_lt_of_pos_of_neg hπ hzi hzj).ne'

/-- Consequently, `P^{\mathrm{NEM}} \notin \mathcal{A}` whenever `\pi^- < \pi^+` and two members
have opposite net consumption signs. -/
theorem not_mem_costCausationSet_nemPayment [DecidableEq ι] {K : Finset κ}
    {dMin dMax : ι → κ → ℝ} {U : ι → κ → ℝ → ℝ} {πPlus πMinus : ℝ}
    (hπ : πMinus < πPlus) {i j : ι} (hij : i ≠ j) {d : ι → κ → ℝ} {g : ι → ℝ}
    (hzi : 0 < memberNetConsumption K (d i) (g i))
    (hzj : memberNetConsumption K (d j) (g j) < 0) :
    (fun _ ↦ nemPayment πPlus πMinus) ∉
      costCausationSet ({i, j} : Finset ι) K dMin dMax U πPlus πMinus d g := by
  rw [mem_costCausationSet_iff, isCostCausationConforming_iff]
  rintro ⟨_, _, _, hpn⟩
  exact not_isProfitNeutral_nemPayment hπ hij hzi hzj hpn

end AxiomaticPricing

/-! ### Section III: Decentralized welfare maximization and Stackelberg equilibrium -/

section DecentralizedWelfare

variable {ι κ Ω : Type*}

/-- Lower-level member consumption optimality: a bundle `\bm{d}_i` is optimal for member `i` under
payment function `P_i` and generation `g_i` if it is feasible (`\bm{d}_i \in \mathcal{D}_i`) and
maximizes `S_i^\chi(\bm{d}_i, g_i)` over all `\bm{d}_i' \in \mathcal{D}_i`. -/
def IsOptimalMemberBundle (K : Finset κ) (dMin_i dMax_i : κ → ℝ) (U_i : κ → ℝ → ℝ)
    (P_i : ℝ → ℝ) (g_i : ℝ) (d_i : κ → ℝ) : Prop :=
  IsFeasibleBundle K dMin_i dMax_i d_i ∧
    ∀ d' ∈ feasibleBundles K dMin_i dMax_i,
      memberSurplus K U_i P_i d' g_i ≤ memberSurplus K U_i P_i d_i g_i

@[simp]
theorem isOptimalMemberBundle_iff {K : Finset κ} {dMin_i dMax_i : κ → ℝ} {U_i : κ → ℝ → ℝ}
    {P_i : ℝ → ℝ} {g_i : ℝ} {d_i : κ → ℝ} :
    IsOptimalMemberBundle K dMin_i dMax_i U_i P_i g_i d_i ↔
      IsFeasibleBundle K dMin_i dMax_i d_i ∧
        ∀ d' ∈ feasibleBundles K dMin_i dMax_i,
          memberSurplus K U_i P_i d' g_i ≤ memberSurplus K U_i P_i d_i g_i := by rfl

/-- Realized community social welfare `W^{\chi, \psi} := \sum_{i \in S} S_i^\chi(\bm{d}_i, g_i)`. -/
def communitySocialWelfare (S : Finset ι) (K : Finset κ) (U : ι → κ → ℝ → ℝ)
    (P : ι → ℝ → ℝ) (d : ι → κ → ℝ) (g : ι → ℝ) : ℝ :=
  ∑ i ∈ S, memberSurplus K (U i) (P i) (d i) (g i)

theorem communitySocialWelfare_def (S : Finset ι) (K : Finset κ) (U : ι → κ → ℝ → ℝ)
    (P : ι → ℝ → ℝ) (d : ι → κ → ℝ) (g : ι → ℝ) :
    communitySocialWelfare S K U P d g = ∑ i ∈ S, memberSurplus K (U i) (P i) (d i) (g i) := by
  rfl

/-- Centralized community social welfare objective
`\sum_{i \in S} U_i(\bm{d}_i) - P^{\mathrm{NEM}}(z_S)`. -/
def centralizedWelfareObjective (S : Finset ι) (K : Finset κ) (U : ι → κ → ℝ → ℝ)
    (πPlus πMinus : ℝ) (d : ι → κ → ℝ) (g : ι → ℝ) : ℝ :=
  (∑ i ∈ S, memberUtility K (U i) (d i)) -
    nemPayment πPlus πMinus (coalitionNetConsumption S K d g)

theorem centralizedWelfareObjective_def (S : Finset ι) (K : Finset κ) (U : ι → κ → ℝ → ℝ)
    (πPlus πMinus : ℝ) (d : ι → κ → ℝ) (g : ι → ℝ) :
    centralizedWelfareObjective S K U πPlus πMinus d g =
      (∑ i ∈ S, memberUtility K (U i) (d i)) -
        nemPayment πPlus πMinus (coalitionNetConsumption S K d g) := by rfl

/-- Under `IsProfitNeutral`, community social welfare equals the centralized welfare objective
`\sum_{i \in S} U_i(\bm{d}_i) - P^{\mathrm{NEM}}(z_S)`. -/
theorem communitySocialWelfare_eq_centralizedWelfareObjective (S : Finset ι) (K : Finset κ)
    (U : ι → κ → ℝ → ℝ) (πPlus πMinus : ℝ) (P : ι → ℝ → ℝ) (d : ι → κ → ℝ) (g : ι → ℝ)
    (hpn : IsProfitNeutral S πPlus πMinus P (fun i ↦ memberNetConsumption K (d i) (g i))) :
    communitySocialWelfare S K U P d g = centralizedWelfareObjective S K U πPlus πMinus d g := by
  simp only [communitySocialWelfare, memberSurplus_def, Finset.sum_sub_distrib,
    centralizedWelfareObjective]
  rw [isProfitNeutral_iff.mp hpn, coalitionNetConsumption_def]

/-- Expected community social welfare `W^{\chi, \psi} := \sum_{i \in S} \mathbb{E}[S_i^\chi]`
with respect to measure `\mu` over renewable realizations `\omega : \Omega`. -/
noncomputable def expectedCommunityWelfare [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Finset ι) (K : Finset κ) (U : ι → κ → ℝ → ℝ)
    (P : Ω → ι → ℝ → ℝ) (d : Ω → ι → κ → ℝ) (g : Ω → ι → ℝ) : ℝ :=
  ∑ i ∈ S, ∫ ω, memberSurplus K (U i) (P ω i) (d ω i) (g ω i) ∂μ

theorem expectedCommunityWelfare_def [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Finset ι) (K : Finset κ) (U : ι → κ → ℝ → ℝ)
    (P : Ω → ι → ℝ → ℝ) (d : Ω → ι → κ → ℝ) (g : Ω → ι → ℝ) :
    expectedCommunityWelfare μ S K U P d g =
      ∑ i ∈ S, ∫ ω, memberSurplus K (U i) (P ω i) (d ω i) (g ω i) ∂μ := by rfl

/-- Expected centralized community social welfare
`\mathbb{E}[\sum_{i \in S} U_i(\bm{d}_i) - P^{\mathrm{NEM}}(z_S)]`. -/
noncomputable def expectedCentralizedWelfare [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Finset ι) (K : Finset κ) (U : ι → κ → ℝ → ℝ) (πPlus πMinus : ℝ)
    (d : Ω → ι → κ → ℝ) (g : Ω → ι → ℝ) : ℝ :=
  ∫ ω, centralizedWelfareObjective S K U πPlus πMinus (d ω) (g ω) ∂μ

theorem expectedCentralizedWelfare_def [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Finset ι) (K : Finset κ) (U : ι → κ → ℝ → ℝ) (πPlus πMinus : ℝ)
    (d : Ω → ι → κ → ℝ) (g : Ω → ι → ℝ) :
    expectedCentralizedWelfare μ S K U πPlus πMinus d g =
      ∫ ω, centralizedWelfareObjective S K U πPlus πMinus (d ω) (g ω) ∂μ := by rfl

/-- Under realization-wise profit neutrality (`IsProfitNeutral` for every `\omega`) and
integrability of each member's surplus, `expectedCommunityWelfare` equals
`expectedCentralizedWelfare`. -/
theorem expectedCommunityWelfare_eq_expectedCentralizedWelfare [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Finset ι) (K : Finset κ) (U : ι → κ → ℝ → ℝ) (πPlus πMinus : ℝ)
    (P : Ω → ι → ℝ → ℝ) (d : Ω → ι → κ → ℝ) (g : Ω → ι → ℝ)
    (hint : ∀ i ∈ S, Integrable (fun ω ↦ memberSurplus K (U i) (P ω i) (d ω i) (g ω i)) μ)
    (hpn : ∀ ω, IsProfitNeutral S πPlus πMinus (P ω)
      (fun i ↦ memberNetConsumption K (d ω i) (g ω i))) :
    expectedCommunityWelfare μ S K U P d g =
      expectedCentralizedWelfare μ S K U πPlus πMinus d g := by
  rw [expectedCommunityWelfare, ← integral_finsetSum S hint, expectedCentralizedWelfare]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact communitySocialWelfare_eq_centralizedWelfareObjective S K U πPlus πMinus (P ω) (d ω) (g ω)
    (hpn ω)

/-- Pointwise Stackelberg equilibrium of the bi-level community optimization: `(P^*, d^*)` is a
Stackelberg equilibrium if every member `i \in S` optimally responds to `P_i^*` via `d_i^*` and
`(P^*, d^*)` achieves at least the community social welfare of every feasible profit-neutral pair
`(P, d)`. -/
def IsStackelbergEquilibrium (S : Finset ι) (K : Finset κ) (dMin dMax : ι → κ → ℝ)
    (U : ι → κ → ℝ → ℝ) (πPlus πMinus : ℝ) (PStar : ι → ℝ → ℝ) (dStar : ι → κ → ℝ)
    (g : ι → ℝ) : Prop :=
  (∀ i ∈ S, IsOptimalMemberBundle K (dMin i) (dMax i) (U i) (PStar i) (g i) (dStar i)) ∧
    ∀ (P : ι → ℝ → ℝ) (d : ι → κ → ℝ),
      IsFeasibleProfile S K dMin dMax d →
      IsProfitNeutral S πPlus πMinus P (fun i ↦ memberNetConsumption K (d i) (g i)) →
      communitySocialWelfare S K U P d g ≤ communitySocialWelfare S K U PStar dStar g

@[simp]
theorem isStackelbergEquilibrium_iff {S : Finset ι} {K : Finset κ} {dMin dMax : ι → κ → ℝ}
    {U : ι → κ → ℝ → ℝ} {πPlus πMinus : ℝ} {PStar : ι → ℝ → ℝ} {dStar : ι → κ → ℝ}
    {g : ι → ℝ} :
    IsStackelbergEquilibrium S K dMin dMax U πPlus πMinus PStar dStar g ↔
      (∀ i ∈ S, IsOptimalMemberBundle K (dMin i) (dMax i) (U i) (PStar i) (g i) (dStar i)) ∧
        ∀ (P : ι → ℝ → ℝ) (d : ι → κ → ℝ),
          IsFeasibleProfile S K dMin dMax d →
          IsProfitNeutral S πPlus πMinus P (fun i ↦ memberNetConsumption K (d i) (g i)) →
          communitySocialWelfare S K U P d g ≤ communitySocialWelfare S K U PStar dStar g := by
  rfl

/-- Stochastic Stackelberg equilibrium of the expected bi-level community optimization:
`(P^*, d^*)` is an expected Stackelberg equilibrium over measure `\mu` if (a) every member
optimally responds in every realization `\omega`, (b) every member's realized surplus under
`(P^*, d^*)` is `\mu`-integrable, and (c) `(P^*, d^*)` achieves at least the expected community
social welfare of any integrable feasible profit-neutral pair `(P, d)`. -/
def IsExpectedStackelbergEquilibrium [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Finset ι) (K : Finset κ) (dMin dMax : ι → κ → ℝ)
    (U : ι → κ → ℝ → ℝ) (πPlus πMinus : ℝ)
    (PStar : Ω → ι → ℝ → ℝ) (dStar : Ω → ι → κ → ℝ) (g : Ω → ι → ℝ) : Prop :=
  (∀ ω, ∀ i ∈ S,
    IsOptimalMemberBundle K (dMin i) (dMax i) (U i) (PStar ω i) (g ω i) (dStar ω i)) ∧
  (∀ i ∈ S, Integrable (fun ω ↦ memberSurplus K (U i) (PStar ω i) (dStar ω i) (g ω i)) μ) ∧
  ∀ (P : Ω → ι → ℝ → ℝ) (d : Ω → ι → κ → ℝ),
    (∀ ω, IsFeasibleProfile S K dMin dMax (d ω)) →
    (∀ ω, IsProfitNeutral S πPlus πMinus (P ω)
      (fun i ↦ memberNetConsumption K (d ω i) (g ω i))) →
    (∀ i ∈ S, Integrable (fun ω ↦ memberSurplus K (U i) (P ω i) (d ω i) (g ω i)) μ) →
    expectedCommunityWelfare μ S K U P d g ≤ expectedCommunityWelfare μ S K U PStar dStar g

@[simp]
theorem isExpectedStackelbergEquilibrium_iff [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Finset ι} {K : Finset κ} {dMin dMax : ι → κ → ℝ}
    {U : ι → κ → ℝ → ℝ} {πPlus πMinus : ℝ}
    {PStar : Ω → ι → ℝ → ℝ} {dStar : Ω → ι → κ → ℝ} {g : Ω → ι → ℝ} :
    IsExpectedStackelbergEquilibrium μ S K dMin dMax U πPlus πMinus PStar dStar g ↔
      (∀ ω, ∀ i ∈ S,
        IsOptimalMemberBundle K (dMin i) (dMax i) (U i) (PStar ω i) (g ω i) (dStar ω i)) ∧
      (∀ i ∈ S, Integrable (fun ω ↦ memberSurplus K (U i) (PStar ω i) (dStar ω i) (g ω i)) μ) ∧
      ∀ (P : Ω → ι → ℝ → ℝ) (d : Ω → ι → κ → ℝ),
        (∀ ω, IsFeasibleProfile S K dMin dMax (d ω)) →
        (∀ ω, IsProfitNeutral S πPlus πMinus (P ω)
          (fun i ↦ memberNetConsumption K (d ω i) (g ω i))) →
        (∀ i ∈ S, Integrable (fun ω ↦ memberSurplus K (U i) (P ω i) (d ω i) (g ω i)) μ) →
        expectedCommunityWelfare μ S K U P d g ≤
          expectedCommunityWelfare μ S K U PStar dStar g := by
  rfl

end DecentralizedWelfare

/-! ### Section IV-A: Coalition threshold and net-zero zone price primitives -/

section ThresholdPrimitives

variable {ι κ : Type*}

/-- Coalition consumption threshold function
`f_S(y) := \sum_{i \in S} \sum_{k \in K}
\max(\underline{d}_{ik}, \min(f_{ik}(y), \overline{d}_{ik}))`. -/
def coalitionThreshold (S : Finset ι) (K : Finset κ) (dMin dMax : ι → κ → ℝ)
    (f : ι → κ → ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ i ∈ S, ∑ k ∈ K, optimalDeviceDemand (dMin i k) (dMax i k) (f i k) y

theorem coalitionThreshold_def (S : Finset ι) (K : Finset κ) (dMin dMax : ι → κ → ℝ)
    (f : ι → κ → ℝ → ℝ) (y : ℝ) :
    coalitionThreshold S K dMin dMax f y =
      ∑ i ∈ S, ∑ k ∈ K, optimalDeviceDemand (dMin i k) (dMax i k) (f i k) y := by rfl

private lemma continuousOn_sum_finset {α : Type*} (s : Finset α) {g : α → ℝ → ℝ} {t : Set ℝ}
    (hg : ∀ a ∈ s, ContinuousOn (g a) t) :
    ContinuousOn (fun x ↦ ∑ a ∈ s, g a x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h1 : ContinuousOn (g a) t := hg a (Finset.mem_insert_self a s)
    have h2 : ContinuousOn (fun x ↦ ∑ b ∈ s, g b x) t :=
      ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
    exact (h1.add h2).congr fun x _ ↦ Finset.sum_insert ha

/-- `coalitionThreshold` is continuous on any set `s` on which every device's inverse marginal
utility `f_{ik}` is continuous. -/
theorem continuousOn_coalitionThreshold {S : Finset ι} {K : Finset κ} {dMin dMax : ι → κ → ℝ}
    {f : ι → κ → ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) s) :
    ContinuousOn (coalitionThreshold S K dMin dMax f) s := by
  unfold coalitionThreshold
  exact continuousOn_sum_finset S fun i hi ↦
    continuousOn_sum_finset K fun k hk ↦ continuousOn_optimalDeviceDemand (hf i hi k hk)

/-- `coalitionThreshold` is antitone on any set `s` on which every device's inverse marginal
utility `f_{ik}` is antitone. -/
theorem antitoneOn_coalitionThreshold {S : Finset ι} {K : Finset κ} {dMin dMax : ι → κ → ℝ}
    {f : ι → κ → ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) s) :
    AntitoneOn (coalitionThreshold S K dMin dMax f) s := by
  unfold coalitionThreshold
  exact fun _ hx _ hy hxy ↦ Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun k hk ↦
    antitoneOn_optimalDeviceDemand (hf i hi k hk) hx hy hxy

/-- When `\pi^- \le \pi^+` and every device inverse marginal utility is antitone on
`[\pi^-, \pi^+]`, the thresholds satisfy `f_S(\pi^+) \le f_S(\pi^-)`. -/
theorem coalitionThreshold_le_of_le {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    (hπ : πMinus ≤ πPlus) {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hf : ∀ i ∈ S, ∀ k ∈ K, AntitoneOn (f i k) (Set.Icc πMinus πPlus)) :
    coalitionThreshold S K dMin dMax f πPlus ≤ coalitionThreshold S K dMin dMax f πMinus :=
  antitoneOn_coalitionThreshold hf ⟨le_rfl, hπ⟩ ⟨hπ, le_rfl⟩ hπ

/-- By the Intermediate Value Theorem, for any aggregate generation
`g_S \in [f_S(\pi^+), f_S(\pi^-)]`, there exists `\mu \in [\pi^-, \pi^+]` solving
`f_S(\mu) = g_S`. -/
theorem exists_coalitionThreshold_eq {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    (hπ : πMinus ≤ πPlus) {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hf : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus)) {gS : ℝ}
    (hg : gS ∈ Set.Icc (coalitionThreshold S K dMin dMax f πPlus)
      (coalitionThreshold S K dMin dMax f πMinus)) :
    ∃ μ ∈ Set.Icc πMinus πPlus, coalitionThreshold S K dMin dMax f μ = gS :=
  intermediate_value_Icc' hπ (continuousOn_coalitionThreshold hf) hg

/-- Net-zero zone clearing price `\pi^z(g_S)`, choosing a solution `\mu \in [\pi^-, \pi^+]` to
`f_S(\mu) = g_S` whenever one exists and clipping to `\pi^+` or `\pi^-` outside the net-zero
zone. -/
noncomputable def netZeroPrice (S : Finset ι) (K : Finset κ) (πPlus πMinus : ℝ)
    (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) : ℝ := by
  classical
  exact
    if h : ∃ μ ∈ Set.Icc πMinus πPlus, coalitionThreshold S K dMin dMax f μ = gS then
      Classical.choose h
    else if gS < coalitionThreshold S K dMin dMax f πPlus then
      πPlus
    else
      πMinus

/-- The net-zero zone price `\pi^z(g_S)` always lies in `[\pi^-, \pi^+]` whenever
`\pi^- \le \pi^+`. -/
theorem netZeroPrice_mem_Icc {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    (hπ : πMinus ≤ πPlus) (dMin dMax : ι → κ → ℝ) (f : ι → κ → ℝ → ℝ) (gS : ℝ) :
    netZeroPrice S K πPlus πMinus dMin dMax f gS ∈ Set.Icc πMinus πPlus := by
  classical
  unfold netZeroPrice
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact ⟨hπ, le_rfl⟩
  · exact ⟨le_rfl, hπ⟩

/-- Whenever `f_S(\mu) = g_S` has a solution in `[\pi^-, \pi^+]`, `\pi^z(g_S)` satisfies
`f_S(\pi^z(g_S)) = g_S`. -/
theorem coalitionThreshold_netZeroPrice_of_exists {S : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ} {gS : ℝ}
    (h : ∃ μ ∈ Set.Icc πMinus πPlus, coalitionThreshold S K dMin dMax f μ = gS) :
    coalitionThreshold S K dMin dMax f (netZeroPrice S K πPlus πMinus dMin dMax f gS) = gS := by
  classical
  unfold netZeroPrice
  split_ifs
  exact (Classical.choose_spec h).2

/-- For any aggregate generation `g_S \in [f_S(\pi^+), f_S(\pi^-)]` in the net-zero zone, the
net-zero zone price `\pi^z(g_S)` solves `f_S(\pi^z(g_S)) = g_S`. -/
theorem coalitionThreshold_netZeroPrice {S : Finset ι} {K : Finset κ} {πPlus πMinus : ℝ}
    (hπ : πMinus ≤ πPlus) {dMin dMax : ι → κ → ℝ} {f : ι → κ → ℝ → ℝ}
    (hf : ∀ i ∈ S, ∀ k ∈ K, ContinuousOn (f i k) (Set.Icc πMinus πPlus)) {gS : ℝ}
    (hg : gS ∈ Set.Icc (coalitionThreshold S K dMin dMax f πPlus)
      (coalitionThreshold S K dMin dMax f πMinus)) :
    coalitionThreshold S K dMin dMax f (netZeroPrice S K πPlus πMinus dMin dMax f gS) = gS :=
  coalitionThreshold_netZeroPrice_of_exists (exists_coalitionThreshold_eq hπ hf hg)

end ThresholdPrimitives

end Papers.arxiv_2306_13677

end
