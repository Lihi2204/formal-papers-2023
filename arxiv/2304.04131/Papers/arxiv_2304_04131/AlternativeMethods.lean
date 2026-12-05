module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jezdimir Milosevic, Mathieu Dahan, Saurabh
   Amin, Henrik Sandberg, "Strategic Monitoring of Networked Systems with Heterogeneous Security
   Levels", arXiv:2304.04131, https://arxiv.org/abs/2304.04131v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2304_04131.RelaxedFormulation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternative Monitoring Algorithms: Column Generation and Multiplicative Weights Update

Column generation and multiplicative weights update (MWU) algorithms for strategic network
monitoring under standard Lean axioms for Milosevic–Dahan–Amin–Sandberg (`arXiv:2304.04131v1`).

## Main declarations

- `Papers.arxiv_2304_04131.embedMasterStrategy`, `IsMasterLPFeasible`, `IsMasterLPOptimal`,
  `masterLPValue`, `IsMasterDualFeasible`, `IsMasterDualOptimal`, `masterDualValue`,
  `exists_masterLP_primal_dual_optimal`, `masterLP_strong_duality`,
  `IsWeightedCoverIPFeasible`, `IsWeightedCoverIPOptimal`, `weightedCoverIPValue`,
  `weightedCoverIPValue_eq_maxPricingReducedCost`, `columnGeneration_termination_and_improvement`.
- `Papers.arxiv_2304_04131.bestResponseIPValue`, `bestResponseIPValue_eq_max_expectation`,
  `mwuRate`, `mwuIterations_pos`, `uniformEmpiricalStrategy`, `mwuAttackerDist`,
  `mwu_approx_guarantee`, `mwu_exact_guarantee`, `mwu_iteration_complexity`, `greedySensorAction`,
  `greedySensorAction_approx`, `greedyMWUActions`, `mwu_greedy_guarantee`.

## Source correspondence

- `TCNS_Manuscript.tex` Section 4.1 (`\label{sec:Alt}`, lines 791–817, `\eqref{eq:P_I}`,
  `\eqref{dual1}`, `\eqref{dual2}`, `\eqref{eq:O}`,
  `\eqref{covering_pb_1}`–`\eqref{covering_pb_4}`).
- `TCNS_Manuscript.tex` Section 4.2 (lines 819–858, `\eqref{eq:W'}`).

## Formalization Notes
None in this module.
-/

public section
namespace Papers.arxiv_2304_04131
open Convexity
private noncomputable def mkSimplexOfFintype {α : Type*} [Fintype α] (s : α → ℝ)
    (hs0 : ∀ a, 0 ≤ s a) (hs1 : ∑ a, s a = 1) : StdSimplex ℝ α :=
  ⟨Finsupp.equivFunOnFinite.symm s, fun m ↦ by simpa using hs0 m,
    by simpa [Finsupp.sum_fintype] using hs1⟩
@[simp] private lemma weights_mkSimplexOfFintype {α : Type*} [Fintype α] (s : α → ℝ)
    (hs0 : ∀ a, 0 ≤ s a) (hs1 : ∑ a, s a = 1) (a : α) :
    (mkSimplexOfFintype s hs0 hs1).weights a = s a := by rfl
private lemma expectedPostSecurity_map {α 𝒰 𝒳 : Type*} [Fintype α] [DecidableEq 𝒰] [Fintype 𝒳]
    (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ} (g : α → Action 𝒳 r) (σ : StdSimplex ℝ α) (u : 𝒰) :
    expectedPostSecurity U φ (σ.map g) u = ∑ a, σ.weights a * postSecurity U φ (g a).1 u := by
  rw [expectedPostSecurity_apply,
    ← Finsupp.sum_fintype (σ.map g).weights (fun Y w ↦ w * postSecurity U φ Y.1 u) (by simp),
    StdSimplex.weights_map, Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by ring),
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
variable {𝒰 𝒳 : Type*}
/-- Canonical pushforward embedding $\Delta(\mathcal{I})$ into $\Delta(\mathcal{A})$. -/
noncomputable def embedMasterStrategy {r : ℕ} (ℐ : Finset (Action 𝒳 r))
    (σ : StdSimplex ℝ ↥ℐ) : StdSimplex ℝ (Action 𝒳 r) := σ.map Subtype.val
/-- Expected post-security under `embedMasterStrategy ℐ σ` sums over $\mathcal{I}$. -/
theorem expectedPostSecurity_embedMasterStrategy [DecidableEq 𝒰] [Fintype 𝒳] (U : 𝒳 → Finset 𝒰)
    (φ : 𝒰 → ℝ) {r : ℕ} (ℐ : Finset (Action 𝒳 r)) (σ : StdSimplex ℝ ↥ℐ) (u : 𝒰) :
    expectedPostSecurity U φ (embedMasterStrategy ℐ σ) u =
      ∑ X : ↥ℐ, σ.weights X * postSecurity U φ X.1.1 u :=
  expectedPostSecurity_map U φ Subtype.val σ u
section MasterLP
variable [DecidableEq 𝒰]
/-- Primal feasibility of $(z, \sigma)$ for $(\mathcal{M}_{\mathcal{I}})$. -/
def IsMasterLPFeasible (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ} (ℐ : Finset (Action 𝒳 r))
    (z : ℝ) (σ : StdSimplex ℝ ↥ℐ) : Prop :=
  ∀ u : 𝒰, z - ∑ X : ↥ℐ, σ.weights X * postSecurity U φ X.1.1 u ≤ 0
/-- Primal optimality of $(z, \sigma)$ for $(\mathcal{M}_{\mathcal{I}})$. -/
def IsMasterLPOptimal (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ} (ℐ : Finset (Action 𝒳 r))
    (z : ℝ) (σ : StdSimplex ℝ ↥ℐ) : Prop :=
  IsMasterLPFeasible U φ ℐ z σ ∧ ∀ z' σ', IsMasterLPFeasible U φ ℐ z' σ' → z' ≤ z
/-- Optimal primal value of the restricted master LP $(\mathcal{M}_{\mathcal{I}})$. -/
noncomputable def masterLPValue (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ}
    (ℐ : Finset (Action 𝒳 r)) : ℝ :=
  sSup {z : ℝ | ∃ σ : StdSimplex ℝ ↥ℐ, IsMasterLPFeasible U φ ℐ z σ}
variable [Fintype 𝒰]
private lemma isMasterLPFeasible_iff_le_monitoringObj [Nonempty 𝒰] [Fintype 𝒳]
    {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ} {ℐ : Finset (Action 𝒳 r)} {z} {σ} :
    IsMasterLPFeasible U φ ℐ z σ ↔ z ≤ monitoringObj U φ r (embedMasterStrategy ℐ σ) := by
  rw [IsMasterLPFeasible, le_monitoringObj_iff]
  exact forall_congr' fun _ ↦ by rw [expectedPostSecurity_embedMasterStrategy, sub_nonpos]
/-- Dual feasibility of $(\alpha, \beta)$ for $(\mathcal{M}_{\mathcal{I}})$. -/
def IsMasterDualFeasible (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ} (ℐ : Finset (Action 𝒳 r))
    (α : 𝒰 → ℝ) (β : ℝ) : Prop :=
  (∀ u, 0 ≤ α u) ∧ (∑ u, α u = 1) ∧ ∀ X ∈ ℐ, -β + ∑ u, α u * postSecurity U φ X.1 u ≤ 0
/-- Dual optimality of $(\alpha, \beta)$ for $(\mathcal{M}_{\mathcal{I}})$. -/
def IsMasterDualOptimal (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ} (ℐ : Finset (Action 𝒳 r))
    (α : 𝒰 → ℝ) (β : ℝ) : Prop :=
  IsMasterDualFeasible U φ ℐ α β ∧ ∀ α' β', IsMasterDualFeasible U φ ℐ α' β' → β ≤ β'
/-- Optimal dual value of the restricted master LP $(\mathcal{M}_{\mathcal{I}})$. -/
noncomputable def masterDualValue (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ}
    (ℐ : Finset (Action 𝒳 r)) : ℝ := sInf {β : ℝ | ∃ α, IsMasterDualFeasible U φ ℐ α β}
private lemma le_bilinear_of_masterLPFeasible {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ}
    {ℐ : Finset (Action 𝒳 r)} {z : ℝ} {σ : StdSimplex ℝ ↥ℐ} {α : 𝒰 → ℝ}
    (hp : IsMasterLPFeasible U φ ℐ z σ) (hα0 : ∀ u, 0 ≤ α u) (hα1 : ∑ u, α u = 1) :
    z ≤ ∑ X : ↥ℐ, σ.weights X * ∑ u : 𝒰, α u * postSecurity U φ X.1.1 u := calc
  z = ∑ u : 𝒰, α u * z := by rw [← Finset.sum_mul, hα1, one_mul]
  _ ≤ ∑ u : 𝒰, α u * ∑ X : ↥ℐ, σ.weights X * postSecurity U φ X.1.1 u :=
    Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (sub_nonpos.mp (hp u)) (hα0 u)
  _ = ∑ X : ↥ℐ, σ.weights X * ∑ u : 𝒰, α u * postSecurity U φ X.1.1 u := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Weak LP duality for $(\mathcal{M}_{\mathcal{I}})$: primal $z$ is at most dual $\beta$. -/
theorem masterLP_weak_duality {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ} {ℐ : Finset (Action 𝒳 r)}
    {z : ℝ} {σ : StdSimplex ℝ ↥ℐ} {α : 𝒰 → ℝ} {β : ℝ}
    (hp : IsMasterLPFeasible U φ ℐ z σ) (hd : IsMasterDualFeasible U φ ℐ α β) : z ≤ β := by
  refine (le_bilinear_of_masterLPFeasible hp hd.1 hd.2.1).trans ((Finset.sum_le_sum fun X _ ↦
    mul_le_mul_of_nonneg_left (by linarith [hd.2.2 X.1 X.2] : _ ≤ β)
      (σ.weights_nonneg X)).trans_eq ?_)
  rw [← Finset.sum_mul, σ.total_of_fintype, one_mul]
/-- Strong LP duality and attainment for $(\mathcal{M}_{\mathcal{I}})$ on nonempty sets. -/
theorem exists_masterLP_primal_dual_optimal [Nonempty 𝒰] (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ}
    {ℐ : Finset (Action 𝒳 r)} (hℐ : ℐ.Nonempty) :
    ∃ z σ α β, IsMasterLPOptimal U φ ℐ z σ ∧ IsMasterDualOptimal U φ ℐ α β ∧
      z = β ∧ z = masterLPValue U φ ℐ ∧ β = masterDualValue U φ ℐ := by
  have hℐ_ne := hℐ.to_subtype; set B : 𝒰 → ↥ℐ → ℝ := fun u X ↦ postSecurity U φ X.1.1 u
  obtain ⟨q, σ, hsaddle⟩ := GameTheory.exists_isSaddlePointOn_matrixBilinearPayoff B
  set v : ℝ := GameTheory.matrixBilinearPayoff B q σ
  have hp_feas : IsMasterLPFeasible U φ ℐ v σ := fun u ↦ by
    have hle := hsaddle (StdSimplex.single u) (Set.mem_univ _) σ (Set.mem_univ _)
    rw [GameTheory.matrixBilinearPayoff_single_left] at hle
    linarith [Finset.sum_congr rfl fun X (_ : X ∈ Finset.univ) ↦ mul_comm (B u X) (σ.weights X)]
  have hd_feas : IsMasterDualFeasible U φ ℐ (fun u ↦ q.weights u) v :=
    ⟨q.weights_nonneg, q.total_of_fintype, fun X hX ↦ by
      have hle := hsaddle q (Set.mem_univ _) (StdSimplex.single ⟨X, hX⟩) (Set.mem_univ _)
      rw [GameTheory.matrixBilinearPayoff_single_right] at hle; linarith⟩
  have hp_opt : IsMasterLPOptimal U φ ℐ v σ :=
    ⟨hp_feas, fun _ _ h ↦ masterLP_weak_duality h hd_feas⟩
  have hd_opt : IsMasterDualOptimal U φ ℐ (fun u ↦ q.weights u) v :=
    ⟨hd_feas, fun _ _ h ↦ masterLP_weak_duality hp_feas h⟩
  exact ⟨v, σ, fun u ↦ q.weights u, v, hp_opt, hd_opt, rfl,
    le_antisymm (le_csSup ⟨v, fun _ ⟨_, h⟩ ↦ hp_opt.2 _ _ h⟩ ⟨σ, hp_feas⟩)
      (csSup_le ⟨v, σ, hp_feas⟩ fun _ ⟨_, h⟩ ↦ hp_opt.2 _ _ h),
    le_antisymm (le_csInf ⟨v, _, hd_feas⟩ fun _ ⟨_, h⟩ ↦ hd_opt.2 _ _ h)
      (csInf_le ⟨v, fun _ ⟨_, h⟩ ↦ hd_opt.2 _ _ h⟩ ⟨_, hd_feas⟩)⟩
/-- Strong LP duality identity for $(\mathcal{M}_{\mathcal{I}})$. -/
theorem masterLP_strong_duality [Nonempty 𝒰] {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ}
    {ℐ : Finset (Action 𝒳 r)} (hℐ : ℐ.Nonempty) : masterLPValue U φ ℐ = masterDualValue U φ ℐ ∧
      (∀ z σ, IsMasterLPOptimal U φ ℐ z σ → z = masterLPValue U φ ℐ) ∧
      (∀ α β, IsMasterDualOptimal U φ ℐ α β → β = masterDualValue U φ ℐ) := by
  obtain ⟨z₀, σ₀, α₀, β₀, hp₀, hd₀, hzb, hzv, hbv⟩ := exists_masterLP_primal_dual_optimal U φ hℐ
  exact ⟨hzv.symm.trans (hzb.trans hbv),
    fun z σ hp ↦ hzv ▸ le_antisymm (hp₀.2 z σ hp.1) (hp.2 z₀ σ₀ hp₀.1),
    fun α β hd ↦ hbv ▸ le_antisymm (hd.2 α₀ β₀ hd₀.1) (hd₀.2 α β hd.1)⟩
/-- `masterLPValue` equals `sSup` of `monitoringObj` over embedded strategies. -/
theorem masterLPValue_eq_sSup_monitoringObj [Nonempty 𝒰] [Fintype 𝒳] (U : 𝒳 → Finset 𝒰)
    (φ : 𝒰 → ℝ) {r : ℕ} {ℐ : Finset (Action 𝒳 r)} (hℐ : ℐ.Nonempty) :
    masterLPValue U φ ℐ = sSup ((monitoringObj U φ r ∘ embedMasterStrategy ℐ) '' Set.univ) := by
  have hℐ_ne : Nonempty ↥ℐ := hℐ.to_subtype
  obtain ⟨z₀, σ₀, _, _, hp₀, _, _, hzv, _⟩ := exists_masterLP_primal_dual_optimal U φ hℐ
  have hself :
      ∀ σ, IsMasterLPFeasible U φ ℐ (monitoringObj U φ r (embedMasterStrategy ℐ σ)) σ :=
    fun _ ↦ isMasterLPFeasible_iff_le_monitoringObj.mpr le_rfl
  have hz₀ : z₀ = monitoringObj U φ r (embedMasterStrategy ℐ σ₀) :=
    le_antisymm (isMasterLPFeasible_iff_le_monitoringObj.mp hp₀.1) (hp₀.2 _ σ₀ (hself σ₀))
  rw [← hzv]; refine le_antisymm
    (hz₀ ▸ le_csSup ⟨z₀, by rintro _ ⟨σ, -, rfl⟩; exact hp₀.2 _ σ (hself σ)⟩ ⟨σ₀, trivial, rfl⟩)
    (csSup_le (Set.Nonempty.image _ Set.univ_nonempty) ?_)
  rintro _ ⟨σ, -, rfl⟩; exact hp₀.2 _ σ (hself σ)
end MasterLP
section PricingAndWeightedCoverIP
/-- Support set $\mathrm{supp}(z) = \{x \in \mathcal{X} \mid z_x = 1\}$. -/
noncomputable def binarySupport [Fintype 𝒳] (z : 𝒳 → ℝ) : Finset 𝒳 := by
  classical exact Finset.univ.filter fun x ↦ z x = 1
/-- Membership in `binarySupport z` holds iff $z_x = 1$. -/
@[simp] theorem mem_binarySupport [Fintype 𝒳] {z : 𝒳 → ℝ} {x : 𝒳} :
    x ∈ binarySupport z ↔ z x = 1 := by classical simp [binarySupport]
private lemma card_binarySupport_eq [Fintype 𝒳] {z : 𝒳 → ℝ} {r : ℕ}
    (hz01 : ∀ x, z x = 0 ∨ z x = 1) (hz : ∑ x, z x = (r : ℝ)) : (binarySupport z).card = r := by
  classical
  have hpt : ∀ x, z x = if x ∈ binarySupport z then 1 else 0 := fun x ↦ by
    rcases hz01 x with h | h <;> simp [h]
  simp_rw [hpt, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, mul_one] at hz; exact Nat.cast_inj.mp hz
/-- Feasibility predicate for the weighted covering integer program $(\mathcal{W})$. -/
def IsWeightedCoverIPFeasible [DecidableEq 𝒰] [Fintype 𝒳] (U : 𝒳 → Finset 𝒰) (r : ℕ)
    (y : 𝒰 → ℝ) (z : 𝒳 → ℝ) : Prop :=
  (∀ u, y u = 0 ∨ y u = 1) ∧ (∀ x, z x = 0 ∨ z x = 1) ∧
    (∀ u, y u ≤ ∑ x ∈ Finset.univ.filter (fun x ↦ u ∈ U x), z x) ∧ (∑ x, z x = (r : ℝ))
/-- Feasible sensor placement $\mathrm{supp}(z) \in \mathcal{A}$ extracted from $(y, z)$. -/
noncomputable def ipSupportAction [DecidableEq 𝒰] [Fintype 𝒳] {U : 𝒳 → Finset 𝒰} {r : ℕ}
    {y : 𝒰 → ℝ} {z : 𝒳 → ℝ} (hfeas : IsWeightedCoverIPFeasible U r y z) : Action 𝒳 r :=
  ⟨binarySupport z, (card_binarySupport_eq hfeas.2.1 hfeas.2.2.2).le⟩
/-- The underlying sensor set of `ipSupportAction hfeas` is `binarySupport z`. -/
@[simp] theorem val_ipSupportAction [DecidableEq 𝒰] [Fintype 𝒳] {U : 𝒳 → Finset 𝒰} {r : ℕ}
    {y : 𝒰 → ℝ} {z : 𝒳 → ℝ} (hfeas : IsWeightedCoverIPFeasible U r y z) :
    (ipSupportAction hfeas).1 = binarySupport z := by rfl
variable [Fintype 𝒰]
/-- Weighted covering IP objective $-\beta + \sum_u \alpha_u (\varphi_u + (1 - \varphi_u) y_u)$. -/
def weightedCoverIPObj (φ : 𝒰 → ℝ) (α : 𝒰 → ℝ) (β : ℝ) (y : 𝒰 → ℝ) : ℝ :=
  -β + ∑ u : 𝒰, α u * (φ u + (1 - φ u) * y u)
variable [DecidableEq 𝒰]
/-- Pricing reduced cost $-\beta + \sum_{u \in \mathcal{U}} \alpha_u f(X, u)$. -/
def pricingReducedCost (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ} (α : 𝒰 → ℝ) (β : ℝ)
    (X : Action 𝒳 r) : ℝ := -β + ∑ u : 𝒰, α u * postSecurity U φ X.1 u
variable [Fintype 𝒳]
/-- Maximum pricing reduced cost $\max_{X \in \mathcal{A}} (-\beta + \sum_u \alpha_u f(X, u))$. -/
noncomputable def maxPricingReducedCost (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) (α : 𝒰 → ℝ)
    (β : ℝ) : ℝ :=
  (Finset.univ : Finset (Action 𝒳 r)).sup' Finset.univ_nonempty (pricingReducedCost U φ α β)
private lemma le_maxPricingReducedCost (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) (α : 𝒰 → ℝ)
    (β : ℝ) (X : Action 𝒳 r) : pricingReducedCost U φ α β X ≤ maxPricingReducedCost U φ r α β :=
  Finset.le_sup' (pricingReducedCost U φ (r := r) α β) (Finset.mem_univ X)
/-- Optimality of $(y, z)$ for the weighted covering IP $(\mathcal{W})$. -/
abbrev IsWeightedCoverIPOptimal (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) (α : 𝒰 → ℝ) (β : ℝ)
    (y : 𝒰 → ℝ) (z : 𝒳 → ℝ) : Prop := IsWeightedCoverIPFeasible U r y z ∧
      ∀ y' z', IsWeightedCoverIPFeasible U r y' z' →
        weightedCoverIPObj φ α β y' ≤ weightedCoverIPObj φ α β y
/-- Optimal value $z^*_{(\mathcal{W})}$ of the weighted covering IP $(\mathcal{W})$. -/
noncomputable def weightedCoverIPValue (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) (α : 𝒰 → ℝ)
    (β : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ y z, IsWeightedCoverIPFeasible U r y z ∧ weightedCoverIPObj φ α β y = v}
private lemma weightedCoverIPObj_le_pricingReducedCost {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ}
    {α : 𝒰 → ℝ} {β : ℝ} {y : 𝒰 → ℝ} {z : 𝒳 → ℝ} (hα : ∀ u, 0 ≤ α u) (hφ1 : ∀ u, φ u ≤ 1)
    (hfeas : IsWeightedCoverIPFeasible U r y z) :
    weightedCoverIPObj φ α β y ≤ pricingReducedCost U φ α β (ipSupportAction hfeas) := by
  rw [weightedCoverIPObj, pricingReducedCost, add_le_add_iff_left]
  refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_ (hα u)
  rw [val_ipSupportAction, postSecurity_apply]; rcases hfeas.1 u with hy0 | hy1
  · rw [hy0, mul_zero, add_zero]; split_ifs; exacts [hφ1 u, le_rfl]
  · have hmem : u ∈ monitoredSet U (binarySupport z) := by
      by_contra hnot; have hzero : ∑ x ∈ Finset.univ.filter (fun x ↦ u ∈ U x), z x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ (hfeas.2.1 x).resolve_right fun h1 ↦ hnot
          (mem_monitoredSet_iff.mpr ⟨x, mem_binarySupport.mpr h1, (Finset.mem_filter.mp hx).2⟩)
      linarith [hfeas.2.2.1 u]
    simp only [hy1, hmem, ↓reduceIte]; linarith
/-- When $r \le |\mathcal{X}|$, $\alpha \ge 0$, $\varphi \le 1$, $(\mathcal{W})$ attains max. -/
theorem exists_isWeightedCoverIPOptimal (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ}
    (hr : r ≤ Fintype.card 𝒳) {α : 𝒰 → ℝ} (hα : ∀ u, 0 ≤ α u) (β : ℝ) (hφ1 : ∀ u, φ u ≤ 1) :
    ∃ y z, IsWeightedCoverIPOptimal U φ r α β y z ∧
      weightedCoverIPObj φ α β y = maxPricingReducedCost U φ r α β := by
  classical
  obtain ⟨X₀, _, hX₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Action 𝒳 r))
    (pricingReducedCost U φ (r := r) α β)
  obtain ⟨Z, hXZ, -, hZcard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ X₀.1) X₀.2
    (by simpa using hr)
  let y : 𝒰 → ℝ := fun u ↦ if u ∈ monitoredSet U Z then 1 else 0
  let z : 𝒳 → ℝ := fun x ↦ if x ∈ Z then 1 else 0
  have hz0 : ∀ x, 0 ≤ z x := fun x ↦ by dsimp [z]; split_ifs <;> norm_num
  have hfeas : IsWeightedCoverIPFeasible U r y z :=
    ⟨fun u ↦ by dsimp [y]; split_ifs <;> simp, fun x ↦ by dsimp [z]; split_ifs <;> simp,
      fun u ↦ by dsimp [y]; split_ifs with hu
                 · rcases mem_monitoredSet_iff.mp hu with ⟨x₀, hx₀Z, huU⟩
                   exact le_trans (by simp [z, hx₀Z]) (Finset.single_le_sum (fun x _ ↦ hz0 x)
                     (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huU⟩))
                 · exact Finset.sum_nonneg fun x _ ↦ hz0 x,
      by dsimp [z]; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
           Finset.sum_const, nsmul_eq_mul, mul_one, hZcard]⟩
  have hobj : weightedCoverIPObj φ α β y = pricingReducedCost U φ α β ⟨Z, hZcard.le⟩ := by
    rw [weightedCoverIPObj, pricingReducedCost]; congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp [y]; rw [postSecurity_apply]; split_ifs <;> ring
  have hmono : pricingReducedCost U φ α β X₀ ≤ pricingReducedCost U φ α β ⟨Z, hZcard.le⟩ :=
    add_le_add_right (Finset.sum_le_sum fun u _ ↦
      mul_le_mul_of_nonneg_left (postSecurity_mono_subset hφ1 hXZ u) (hα u)) (-β)
  have hub : ∀ y' z', IsWeightedCoverIPFeasible U r y' z' →
      weightedCoverIPObj φ α β y' ≤ maxPricingReducedCost U φ r α β := fun _ _ hf' ↦
    (weightedCoverIPObj_le_pricingReducedCost hα hφ1 hf').trans
      (le_maxPricingReducedCost U φ r α β _)
  have heq : weightedCoverIPObj φ α β y = maxPricingReducedCost U φ r α β :=
    le_antisymm (hub y z hfeas) (by rw [maxPricingReducedCost, hX₀, hobj]; exact hmono)
  exact ⟨y, z, ⟨hfeas, fun y' z' hf' ↦ (hub y' z' hf').trans heq.symm.le⟩, heq⟩
/-- Exact equivalence between $(\mathcal{W})$ and pricing: optimal values coincide and
`ipSupportAction` of any optimal solution of $(\mathcal{W})$ maximizes reduced cost. -/
theorem weightedCoverIPValue_eq_maxPricingReducedCost (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ}
    (hr : r ≤ Fintype.card 𝒳) {α : 𝒰 → ℝ} (hα : ∀ u, 0 ≤ α u) (β : ℝ) (hφ1 : ∀ u, φ u ≤ 1) :
    weightedCoverIPValue U φ r α β = maxPricingReducedCost U φ r α β ∧
      ∀ y z (hopt : IsWeightedCoverIPOptimal U φ r α β y z),
        pricingReducedCost U φ α β (ipSupportAction hopt.1) = maxPricingReducedCost U φ r α β := by
  obtain ⟨y₀, z₀, hopt₀, heq₀⟩ := exists_isWeightedCoverIPOptimal U φ hr hα β hφ1
  have hbdd : ∀ v ∈ {v | ∃ y z, IsWeightedCoverIPFeasible U r y z ∧ weightedCoverIPObj φ α β y = v},
      v ≤ maxPricingReducedCost U φ r α β := by
    rintro _ ⟨y', z', hf', rfl⟩; exact (hopt₀.2 y' z' hf').trans heq₀.le
  refine ⟨le_antisymm (csSup_le ⟨_, y₀, z₀, hopt₀.1, rfl⟩ hbdd)
    (heq₀ ▸ le_csSup ⟨_, hbdd⟩ ⟨y₀, z₀, hopt₀.1, rfl⟩), fun y z hopt ↦ ?_⟩
  have hobj_eq : weightedCoverIPObj φ α β y = maxPricingReducedCost U φ r α β :=
    le_antisymm ((hopt₀.2 y z hopt.1).trans heq₀.le) (heq₀ ▸ hopt.2 y₀ z₀ hopt₀.1)
  exact le_antisymm (le_maxPricingReducedCost U φ r α β _)
    (hobj_eq.symm.trans_le (weightedCoverIPObj_le_pricingReducedCost hα hφ1 hopt.1))
/-- Column generation termination and improvement: for optimal primal-dual pairs of
$(\mathcal{M}_{\mathcal{I}})$ ($r \le |\mathcal{X}|$, $\varphi \le 1$), $z^*_{(\mathcal{W})} \ge 0$;
if $z^*_{(\mathcal{W})} = 0$, `embedMasterStrategy ℐ σ*` solves $(\mathcal{M})$; if
$z^*_{(\mathcal{W})} > 0$, optimal $(y, z)$ gives $X^* \notin \mathcal{I}$ with positive cost. -/
theorem columnGeneration_termination_and_improvement [Nonempty 𝒰] {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    {r : ℕ} {ℐ : Finset (Action 𝒳 r)} (hℐ : ℐ.Nonempty) (hr : r ≤ Fintype.card 𝒳)
    (hφ1 : ∀ u, φ u ≤ 1) {z_star : ℝ} {σ_star : StdSimplex ℝ ↥ℐ} {α_star : 𝒰 → ℝ} {β_star : ℝ}
    (hp_opt : IsMasterLPOptimal U φ ℐ z_star σ_star)
    (hd_opt : IsMasterDualOptimal U φ ℐ α_star β_star) :
    0 ≤ weightedCoverIPValue U φ r α_star β_star ∧
      (weightedCoverIPValue U φ r α_star β_star = 0 →
        IsMaxOn (monitoringObj U φ r) Set.univ (embedMasterStrategy ℐ σ_star) ∧
          monitoringObj U φ r (embedMasterStrategy ℐ σ_star) = monitoringValue U φ r ∧
          z_star = monitoringValue U φ r) ∧
      (0 < weightedCoverIPValue U φ r α_star β_star →
        ∀ y z (hopt : IsWeightedCoverIPOptimal U φ r α_star β_star y z),
          ipSupportAction hopt.1 ∉ ℐ ∧
            0 < pricingReducedCost U φ α_star β_star (ipSupportAction hopt.1)) := by
  rcases hd_opt.1 with ⟨hα0, hα1, hcol⟩
  obtain ⟨hstrong, hp_eq, hd_eq⟩ := masterLP_strong_duality (U := U) (φ := φ) hℐ
  have hzb := (hp_eq z_star σ_star hp_opt).trans (hstrong.trans (hd_eq α_star β_star hd_opt).symm)
  obtain ⟨hval_eq, hcol_opt⟩ := weightedCoverIPValue_eq_maxPricingReducedCost U φ hr hα0 β_star hφ1
  have hnonneg : 0 ≤ weightedCoverIPValue U φ r α_star β_star := by
    rw [hval_eq]; have hle : ∀ X : ↥ℐ, ∑ u : 𝒰, α_star u * postSecurity U φ X.1.1 u ≤
        β_star + maxPricingReducedCost U φ r α_star β_star := fun X ↦ by
      have hrc_le := le_maxPricingReducedCost U φ r α_star β_star X.1
      rw [pricingReducedCost] at hrc_le; linarith
    have hsum := (hzb ▸ le_bilinear_of_masterLPFeasible hp_opt.1 hα0 hα1).trans
      (Finset.sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_left (hle X) (σ_star.weights_nonneg X))
    rw [← Finset.sum_mul, σ_star.total_of_fintype, one_mul] at hsum; linarith
  refine ⟨hnonneg, fun hzero ↦ ?_, fun hpos y z hopt ↦ ?_⟩
  · have hmax_zero : maxPricingReducedCost U φ r α_star β_star = 0 := hval_eq ▸ hzero
    let q_star : StdSimplex ℝ 𝒰 := mkSimplexOfFintype α_star hα0 hα1
    have hval_ub : monitoringValue U φ r ≤ β_star :=
      (monitoringValue_le_expectation U φ r q_star).trans (Finset.sup'_le _ _ fun X _ ↦ by
        have hrc : pricingReducedCost U φ α_star β_star X ≤ 0 :=
          hmax_zero ▸ le_maxPricingReducedCost U φ r α_star β_star X
        simp only [q_star, weights_mkSimplexOfFintype]; rw [pricingReducedCost] at hrc; linarith)
    have hobj_z : monitoringObj U φ r (embedMasterStrategy ℐ σ_star) = z_star :=
      le_antisymm (hp_opt.2 _ σ_star (isMasterLPFeasible_iff_le_monitoringObj.mpr le_rfl))
        (isMasterLPFeasible_iff_le_monitoringObj.mp hp_opt.1)
    have hz_eq : z_star = monitoringValue U φ r :=
      le_antisymm (hobj_z ▸ monitoringObj_le_monitoringValue U φ r _) (hzb ▸ hval_ub)
    have hobj_val := hobj_z.trans hz_eq
    exact ⟨fun σ _ ↦ hobj_val.symm ▸ monitoringObj_le_monitoringValue U φ r σ, hobj_val, hz_eq⟩
  · have hrc_pos : 0 < pricingReducedCost U φ α_star β_star (ipSupportAction hopt.1) := by
      rwa [hcol_opt y z hopt, ← hval_eq]
    exact ⟨fun hm ↦ by have hcm := hcol _ hm; rw [pricingReducedCost] at hrc_pos; linarith, hrc_pos⟩
end PricingAndWeightedCoverIP
section BestResponseIP
variable [Fintype 𝒰]
/-- Pure best-response IP objective $\sum_u q_u (\varphi_u + (1 - \varphi_u) y_u)$. -/
def bestResponseIPObj (φ : 𝒰 → ℝ) (q : StdSimplex ℝ 𝒰) (y : 𝒰 → ℝ) : ℝ :=
  ∑ u : 𝒰, q.weights u * (φ u + (1 - φ u) * y u)
variable [DecidableEq 𝒰] [Fintype 𝒳]
/-- Optimality of $(y, z)$ for the pure best-response IP $(\mathcal{W}')$. -/
abbrev IsBestResponseIPOptimal (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) (q : StdSimplex ℝ 𝒰)
    (y : 𝒰 → ℝ) (z : 𝒳 → ℝ) : Prop := IsWeightedCoverIPFeasible U r y z ∧
      ∀ y' z', IsWeightedCoverIPFeasible U r y' z' →
        bestResponseIPObj φ q y' ≤ bestResponseIPObj φ q y
/-- Optimal value of the pure best-response IP $(\mathcal{W}')$. -/
noncomputable def bestResponseIPValue (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ)
    (q : StdSimplex ℝ 𝒰) : ℝ :=
  sSup {v : ℝ | ∃ y z, IsWeightedCoverIPFeasible U r y z ∧ bestResponseIPObj φ q y = v}
/-- Exact equivalence between $(\mathcal{W}')$ and pure best response ($r \le |\mathcal{X}|$,
$\varphi \le 1$). -/
theorem bestResponseIPValue_eq_max_expectation (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ}
    (hr : r ≤ Fintype.card 𝒳) (hφ1 : ∀ u, φ u ≤ 1) (q : StdSimplex ℝ 𝒰) :
    (∃ y z, IsBestResponseIPOptimal U φ r q y z) ∧
      bestResponseIPValue U φ r q = Finset.univ.sup' Finset.univ_nonempty
        (fun X : Action 𝒳 r ↦ ∑ u : 𝒰, q.weights u * postSecurity U φ X.1 u) ∧
      ∀ y z (hopt : IsBestResponseIPOptimal U φ r q y z),
        ∑ u : 𝒰, q.weights u * postSecurity U φ (ipSupportAction hopt.1).1 u =
          Finset.univ.sup' Finset.univ_nonempty
            (fun X : Action 𝒳 r ↦ ∑ u : 𝒰, q.weights u * postSecurity U φ X.1 u) := by
  have hobj : bestResponseIPObj φ q = weightedCoverIPObj φ q.weights 0 := by
    ext y; simp [bestResponseIPObj, weightedCoverIPObj]
  have hopt_iff : ∀ y z, IsBestResponseIPOptimal U φ r q y z ↔
      IsWeightedCoverIPOptimal U φ r q.weights 0 y z := fun _ _ ↦ by
    simp only [IsBestResponseIPOptimal, IsWeightedCoverIPOptimal, hobj]
  have hrc : pricingReducedCost U φ (r := r) q.weights 0 =
      fun X : Action 𝒳 r ↦ ∑ u : 𝒰, q.weights u * postSecurity U φ X.1 u := by
    ext X; simp [pricingReducedCost]
  obtain ⟨y₀, z₀, hopt₀, _⟩ := exists_isWeightedCoverIPOptimal U φ hr q.weights_nonneg 0 hφ1
  obtain ⟨hval, hsupp⟩ :=
    weightedCoverIPValue_eq_maxPricingReducedCost U φ hr q.weights_nonneg 0 hφ1
  exact ⟨⟨y₀, z₀, (hopt_iff y₀ z₀).mpr hopt₀⟩, by
    simpa [bestResponseIPValue, weightedCoverIPValue, hobj, maxPricingReducedCost, hrc] using hval,
    fun y z h ↦ by simpa [maxPricingReducedCost, hrc] using hsupp y z ((hopt_iff y z).mp h)⟩
end BestResponseIP
/-- Multiplicative weights learning rate $\eta = (1 + \sqrt{2 \ln |\mathcal{U}| / N})^{-1}$. -/
noncomputable def mwuRate (𝒰 : Type*) [Fintype 𝒰] (N : ℕ) : ℝ :=
  (1 + Real.sqrt (2 * Real.log (Fintype.card 𝒰) / N))⁻¹
/-- `mwuRate 𝒰 N` is strictly positive for all $N \in \mathbb{N}$. -/
theorem mwuRate_pos (𝒰 : Type*) [Fintype 𝒰] (N : ℕ) : 0 < mwuRate 𝒰 N := by
  rw [mwuRate, inv_pos]; linarith [Real.sqrt_nonneg (2 * Real.log (Fintype.card 𝒰) / N)]
/-- `mwuRate 𝒰 N` is at most $1$ for all $N \in \mathbb{N}$. -/
theorem mwuRate_le_one (𝒰 : Type*) [Fintype 𝒰] (N : ℕ) : mwuRate 𝒰 N ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [Real.sqrt_nonneg (2 * Real.log (Fintype.card 𝒰) / N)])
/-- Positive MWU iteration count when $|\mathcal{U}| \ge 2$ and $\varepsilon > 0$. -/
theorem mwuIterations_pos [Fintype 𝒰] (hcard : 2 ≤ Fintype.card 𝒰) {ε : ℝ} (hε : 0 < ε) :
    0 < 4 * ⌈Real.log (Fintype.card 𝒰) / ε ^ 2⌉₊ :=
  Nat.mul_pos (by decide)
    (Nat.ceil_pos.mpr (div_pos (Real.log_pos (by exact_mod_cast hcard)) (sq_pos_of_pos hε)))
/-- Uniform empirical strategy $\bar{\sigma}^1 \in \Delta(\mathcal{A})$ over $N$ actions. -/
noncomputable def uniformEmpiricalStrategy {r N : ℕ} (hN : 0 < N) (X : Fin N → Action 𝒳 r) :
    StdSimplex ℝ (Action 𝒳 r) :=
  have _hfin : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩; StdSimplex.barycenter.map X
/-- Expected post-security under `uniformEmpiricalStrategy` equals the empirical average. -/
theorem expectedPostSecurity_uniformEmpiricalStrategy [DecidableEq 𝒰] [Fintype 𝒳]
    (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r N : ℕ} (hN : 0 < N) (X : Fin N → Action 𝒳 r) (u : 𝒰) :
    expectedPostSecurity U φ (uniformEmpiricalStrategy hN X) u =
      (∑ t : Fin N, postSecurity U φ (X t).1 u) / (N : ℝ) := by
  have _h : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩; rw [uniformEmpiricalStrategy, expectedPostSecurity_map]
  simp_rw [StdSimplex.weights_barycenter_apply, Fintype.card_fin]
  rw [← Finset.mul_sum, inv_mul_eq_div]
section MWUSequence
variable [Fintype 𝒰] [DecidableEq 𝒰]
private lemma mwuDenominator_pos (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ} (N : ℕ)
    (q : StdSimplex ℝ 𝒰) (Xt : Action 𝒳 r) :
    0 < ∑ u' : 𝒰, q.weights u' * (mwuRate 𝒰 N) ^ postSecurity U φ Xt.1 u' := by
  obtain ⟨u₀, hu₀⟩ := q.support_weights_nonempty
  have hq := lt_of_le_of_ne (q.weights_nonneg u₀) (Finsupp.mem_support_iff.mp hu₀).symm
  exact lt_of_lt_of_le (mul_pos hq (Real.rpow_pos_of_pos (mwuRate_pos 𝒰 N) _))
    (Finset.single_le_sum (fun u' _ ↦ mul_nonneg (q.weights_nonneg u')
      (Real.rpow_nonneg (mwuRate_pos 𝒰 N).le _)) (Finset.mem_univ u₀))
private noncomputable def mwuUpdate (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ} (N : ℕ)
    (q : StdSimplex ℝ 𝒰) (Xt : Action 𝒳 r) : StdSimplex ℝ 𝒰 :=
  mkSimplexOfFintype (fun u ↦ q.weights u * (mwuRate 𝒰 N) ^ postSecurity U φ Xt.1 u /
      ∑ u' : 𝒰, q.weights u' * (mwuRate 𝒰 N) ^ postSecurity U φ Xt.1 u')
    (fun u ↦ div_nonneg (mul_nonneg (q.weights_nonneg u)
      (Real.rpow_nonneg (mwuRate_pos 𝒰 N).le _)) (mwuDenominator_pos U φ N q Xt).le)
    (by simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ (mwuDenominator_pos U φ N q Xt).ne')
variable [Nonempty 𝒰]
private noncomputable def mwuSeq (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r N : ℕ}
    (X : Fin N → Action 𝒳 r) : ℕ → StdSimplex ℝ 𝒰
  | 0 => StdSimplex.barycenter
  | k + 1 => if hk : k < N then mwuUpdate U φ N (mwuSeq U φ X k) (X ⟨k, hk⟩) else mwuSeq U φ X k
/-- Attacker strategy sequence $\sigma^{2,0}, \dots, \sigma^{2,N}$ generated by MWU. -/
noncomputable def mwuAttackerDist (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ} (N : ℕ)
    (X : Fin N → Action 𝒳 r) (t : Fin (N + 1)) : StdSimplex ℝ 𝒰 := mwuSeq U φ X t.1
/-- `mwuAttackerDist` starts at the uniform distribution $1 / |\mathcal{U}|$. -/
@[simp] theorem mwuAttackerDist_zero_weights (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ} (N : ℕ)
    (X : Fin N → Action 𝒳 r) (u : 𝒰) :
    (mwuAttackerDist U φ N X 0).weights u = 1 / (Fintype.card 𝒰 : ℝ) := by
  simp [mwuAttackerDist, mwuSeq, StdSimplex.weights_barycenter_apply]
/-- At step $t$, `mwuAttackerDist` updates weights multiplicatively by $\eta^{f(X^t, u)}$. -/
@[simp] theorem mwuAttackerDist_succ_weights (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ} (N : ℕ)
    (X : Fin N → Action 𝒳 r) (t : Fin N) (u : 𝒰) : (mwuAttackerDist U φ N X t.succ).weights u =
      (mwuAttackerDist U φ N X t.castSucc).weights u *
          (mwuRate 𝒰 N) ^ postSecurity U φ (X t).1 u /
        ∑ u' : 𝒰, (mwuAttackerDist U φ N X t.castSucc).weights u' *
          (mwuRate 𝒰 N) ^ postSecurity U φ (X t).1 u' := by
  simp [mwuAttackerDist, mwuSeq, t.2, mwuUpdate]
private lemma mwuSeq_telescoping (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r N : ℕ}
    (X : Fin N → Action 𝒳 r) (u : 𝒰) : ∀ (k : ℕ) (hk : k ≤ N), (mwuSeq U φ X k).weights u *
        ∏ i : Fin k, (∑ u' : 𝒰, (mwuSeq U φ X i.1).weights u' *
          (mwuRate 𝒰 N) ^ postSecurity U φ (X ⟨i.1, i.2.trans_le hk⟩).1 u') =
      (Fintype.card 𝒰 : ℝ)⁻¹ *
        (mwuRate 𝒰 N) ^ (∑ i : Fin k, postSecurity U φ (X ⟨i.1, i.2.trans_le hk⟩).1 u)
  | 0, _ => by simp [mwuSeq, StdSimplex.weights_barycenter_apply]
  | k + 1, hk => by
      have hklt : k < N := Nat.lt_of_succ_le hk; have ih := mwuSeq_telescoping U φ X u k hklt.le
      rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      set Dk := ∑ u', (mwuSeq U φ X k).weights u' *
        (mwuRate 𝒰 N) ^ postSecurity U φ (X ⟨k, hklt⟩).1 u'
      have hDk : Dk ≠ 0 := (mwuDenominator_pos U φ N _ _).ne'
      have hstep : (mwuSeq U φ X (k + 1)).weights u = (mwuSeq U φ X k).weights u *
          (mwuRate 𝒰 N) ^ postSecurity U φ (X ⟨k, hklt⟩).1 u / Dk := by
        simp [mwuSeq, hklt, mwuUpdate, Dk]
      rw [hstep, Real.rpow_add (mwuRate_pos 𝒰 N), div_mul_eq_mul_div, mul_div_assoc,
        mul_div_cancel_right₀ _ hDk, mul_right_comm _ (_ ^ _) _, ih, mul_assoc]
end MWUSequence
private lemma log_one_add_mul_sub_le {c v : ℝ} (hc : 0 < c) (hv1 : v ≤ 1) :
    Real.log (1 + c) * (v - c - c ^ 2 / 2) ≤ c / (1 + c) * v - c ^ 2 / 2 := by
  have h1c : 0 < 1 + c := by linarith
  set A : ℝ := (1 + c) * Real.log (1 + c); have hA_lo : c ≤ A := by
    have h := Real.one_sub_inv_le_log_of_pos h1c
    rw [show 1 - (1 + c)⁻¹ = c / (1 + c) by field_simp; ring, div_le_iff₀ h1c] at h
    simpa [A, mul_comm] using h
  have hA_hi : A ≤ c + c ^ 2 / 2 := by
    let f : ℝ → ℝ := fun x ↦ x + x ^ 2 / 2 - (1 + x) * Real.log (1 + x)
    have hderiv : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (x - Real.log (1 + x)) x := fun x hx ↦ by
      have h1x : 0 < 1 + x := by linarith
      have hd1 : HasDerivAt (fun z : ℝ ↦ z + z ^ 2 / 2) (1 + x) x :=
        ((hasDerivAt_id' x).add ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)
      have hlin : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 x := by
        simpa using (hasDerivAt_id' x).const_add 1
      convert hd1.sub (hlin.mul (hlin.log h1x.ne')) using 1
      have h1x_ne : 1 + x ≠ 0 := h1x.ne'; field_simp; ring
    have h0 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt) (fun x hx ↦ by
        have hx0 : 0 ≤ x := interior_subset hx
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)])
      (le_rfl : (0 : ℝ) ≤ 0) hc.le hc.le
    simp only [f, add_zero, zero_pow (by decide : 2 ≠ 0), zero_div, Real.log_one, mul_zero,
      sub_zero] at h0; dsimp [A]; linarith
  have hkey1 : A * (1 - c - c ^ 2 / 2) ≤ c - c ^ 2 / 2 - c ^ 3 / 2 := by
    by_cases hsign : 0 ≤ 1 - c - c ^ 2 / 2
    · nlinarith [mul_le_mul_of_nonneg_right hA_hi hsign, sq_nonneg c, sq_nonneg (c ^ 2)]
    · rw [not_le] at hsign; nlinarith [mul_le_mul_of_nonpos_right hA_lo hsign.le, sq_nonneg c]
  have hdiv := div_le_div_of_nonneg_right
    (by nlinarith [show (A - c) * v ≤ A - c by nlinarith] :
      A * (v - c - c ^ 2 / 2) ≤ c * v - (1 + c) * (c ^ 2 / 2)) h1c.le
  rwa [show A * (v - c - c ^ 2 / 2) / (1 + c) = Real.log (1 + c) * (v - c - c ^ 2 / 2) by
      dsimp [A]; field_simp,
    show (c * v - (1 + c) * (c ^ 2 / 2)) / (1 + c) = c / (1 + c) * v - c ^ 2 / 2 by field_simp]
    at hdiv
section MWUGuarantees
variable [Fintype 𝒰] [DecidableEq 𝒰] [Nonempty 𝒰] [Fintype 𝒳]
/-- General $\alpha$-approximate best-response MWU guarantee ($\alpha \in [0, 1]$). -/
theorem mwu_approx_guarantee {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r N : ℕ} (hN : 0 < N)
    (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : ∀ u, φ u ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {X : Fin N → Action 𝒳 r} (hBR : ∀ t : Fin N, ∀ Y : Action 𝒳 r,
      α * ∑ u : 𝒰, (mwuAttackerDist U φ N X t.castSucc).weights u * postSecurity U φ Y.1 u ≤
        ∑ u : 𝒰, (mwuAttackerDist U φ N X t.castSucc).weights u * postSecurity U φ (X t).1 u) :
    α * monitoringValue U φ r - Real.sqrt (2 * Real.log (Fintype.card 𝒰) / N) -
        Real.log (Fintype.card 𝒰) / N ≤
      monitoringObj U φ r (uniformEmpiricalStrategy hN X) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let qt (t : Fin N) := mwuAttackerDist U φ N X t.castSucc; have hstep : ∀ t : Fin N,
      α * monitoringValue U φ r ≤ ∑ u : 𝒰, (qt t).weights u * postSecurity U φ (X t).1 u := by
    intro t; obtain ⟨Y, hY⟩ := monitoringValue_le_max_pure_response U φ r (qt t)
    exact (mul_le_mul_of_nonneg_left hY hα0).trans (hBR t Y)
  rw [le_monitoringObj_iff]; intro u₀; rw [expectedPostSecurity_uniformEmpiricalStrategy]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos (α := 𝒰))) with hcard1 | hcard2
  · have hsub_u : Subsingleton 𝒰 := Fintype.card_le_one_iff_subsingleton.mp hcard1.symm.le
    rw [show Real.log (Fintype.card 𝒰) = 0 by rw [← hcard1]; simp]
    simp only [mul_zero, zero_div, Real.sqrt_zero, sub_zero, le_div_iff₀ hN_pos]
    refine (by simp [mul_comm] : α * monitoringValue U φ r * (N : ℝ) =
      ∑ _t : Fin N, α * monitoringValue U φ r).trans_le (Finset.sum_le_sum fun t _ ↦ ?_)
    have ht := hstep t
    rwa [Finset.sum_eq_single u₀ (fun u _ hne ↦ absurd (Subsingleton.elim u u₀) hne)
      (fun hm ↦ absurd (Finset.mem_univ u₀) hm), StdSimplex.weights_apply_eq_one, one_mul] at ht
  · set L : ℝ := Real.log (Fintype.card 𝒰)
    have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast hcard2)
    set c : ℝ := Real.sqrt (2 * L / N); set η : ℝ := mwuRate 𝒰 N
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hc_sq : c ^ 2 = 2 * L / N := Real.sq_sqrt (by positivity)
    have hrpow : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → η ^ y ≤ 1 - (1 - η) * y := fun y hy0 hy1 ↦ by
      have h := (convexOn_rpow_left (mwuRate_pos 𝒰 N)).2 (Set.mem_univ 0) (Set.mem_univ 1)
        (sub_nonneg.mpr hy1) hy0 (sub_add_cancel 1 y)
      simp [smul_eq_mul] at h; linarith
    let Z (t : Fin N) := ∑ u', (qt t).weights u' * η ^ postSecurity U φ (X t).1 u'
    let V (t : Fin N) := ∑ u', (qt t).weights u' * postSecurity U φ (X t).1 u'
    have hZ_le : ∀ t : Fin N, Z t ≤ Real.exp (-(1 - η) * V t) := fun t ↦ by
      have h1 : Z t ≤ ∑ u', (qt t).weights u' * (1 - (1 - η) * postSecurity U φ (X t).1 u') :=
        Finset.sum_le_sum fun u' _ ↦ mul_le_mul_of_nonneg_left
          (hrpow _ (postSecurity_nonneg hφ0 _ _) (postSecurity_le_one hφ1 _ _))
          ((qt t).weights_nonneg u')
      have h2 : ∑ u', (qt t).weights u' * (1 - (1 - η) * postSecurity U φ (X t).1 u') =
          1 - (1 - η) * V t := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, (qt t).total_of_fintype]
        congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith [h1.trans_eq h2, Real.add_one_le_exp (-(1 - η) * V t)]
    have hprod_le : ∏ t, Z t ≤ Real.exp (-(1 - η) * ∑ t, V t) :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ (mwuDenominator_pos U φ N _ _).le)
        (fun t _ ↦ hZ_le t)).trans_eq (by rw [← Real.exp_sum, ← Finset.mul_sum])
    set S : ℝ := ∑ t : Fin N, postSecurity U φ (X t).1 u₀
    have hlow : (Fintype.card 𝒰 : ℝ)⁻¹ * η ^ S ≤ ∏ t, Z t :=
      mwuSeq_telescoping U φ X u₀ N le_rfl ▸ mul_le_of_le_one_left
        (Finset.prod_pos fun _ _ ↦ mwuDenominator_pos U φ N _ _).le
        (StdSimplex.weights_apply_le_one _ u₀)
    have hexp_lhs : (Fintype.card 𝒰 : ℝ)⁻¹ * η ^ S = Real.exp (-L - Real.log (1 + c) * S) := by
      rw [show (Fintype.card 𝒰 : ℝ)⁻¹ = Real.exp (-L) by
          rw [Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < Fintype.card 𝒰)],
        show η ^ S = Real.exp (-Real.log (1 + c) * S) by
          rw [Real.rpow_def_of_pos (mwuRate_pos 𝒰 N), show mwuRate 𝒰 N = (1 + c)⁻¹ from rfl,
            Real.log_inv], ← Real.exp_add]; ring_nf
    have hexp_ineq := Real.exp_le_exp.mp (hexp_lhs ▸ hlow.trans hprod_le)
    have h1_sub_η : 1 - η = c / (1 + c) := by change 1 - (1 + c)⁻¹ = _; field_simp; ring
    have hsum_V : (N : ℝ) * (α * monitoringValue U φ r) ≤ ∑ t, V t := by
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun t _ ↦ hstep t
    have hL_eq : L = (N : ℝ) * (c ^ 2 / 2) := by rw [hc_sq]; field_simp
    have hmain_log : (N : ℝ) * (c / (1 + c) * (α * monitoringValue U φ r) - c ^ 2 / 2) ≤
        Real.log (1 + c) * S := by
      have h1 := mul_le_mul_of_nonneg_left hsum_V (by rw [h1_sub_η]; positivity : 0 ≤ 1 - η)
      rw [h1_sub_η] at h1 hexp_ineq; linarith
    have hv1 : α * monitoringValue U φ r ≤ 1 := by
      nlinarith [monitoringValue_nonneg (U := U) hφ0 r, monitoringValue_le_one (U := U) hφ1 r]
    have hN_log :=
      (mul_le_mul_of_nonneg_left (log_one_add_mul_sub_le hc_pos hv1) hN_pos.le).trans hmain_log
    rw [show L / (N : ℝ) = c ^ 2 / 2 by rw [hc_sq]; ring, le_div_iff₀ hN_pos]
    exact le_of_mul_le_mul_left (by linarith) (Real.log_pos (by linarith : 1 < 1 + c))
/-- Freund–Schapire exact best-response MWU guarantee ($\alpha = 1$). -/
theorem mwu_exact_guarantee {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r N : ℕ} (hN : 0 < N)
    (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : ∀ u, φ u ≤ 1) {X : Fin N → Action 𝒳 r}
    (hBR : ∀ t : Fin N, ∀ Y : Action 𝒳 r,
      ∑ u : 𝒰, (mwuAttackerDist U φ N X t.castSucc).weights u * postSecurity U φ Y.1 u ≤
        ∑ u : 𝒰, (mwuAttackerDist U φ N X t.castSucc).weights u * postSecurity U φ (X t).1 u) :
    monitoringValue U φ r - Real.sqrt (2 * Real.log (Fintype.card 𝒰) / N) -
        Real.log (Fintype.card 𝒰) / N ≤
      monitoringObj U φ r (uniformEmpiricalStrategy hN X) := by
  simpa using mwu_approx_guarantee hN hφ0 hφ1 zero_le_one le_rfl
    (fun t Y ↦ by simpa using hBR t Y)
private lemma mwu_approx_eps_bound {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r N : ℕ}
    (hcard : 2 ≤ Fintype.card 𝒰) {ε : ℝ} (hε : 0 < ε)
    (hN_eq : N = 4 * ⌈Real.log (Fintype.card 𝒰) / ε ^ 2⌉₊) (hφ0 : ∀ u, 0 ≤ φ u)
    (hφ1 : ∀ u, φ u ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {X : Fin N → Action 𝒳 r}
    (hBR : ∀ t : Fin N, ∀ Y : Action 𝒳 r,
      α * ∑ u : 𝒰, (mwuAttackerDist U φ N X t.castSucc).weights u * postSecurity U φ Y.1 u ≤
        ∑ u : 𝒰, (mwuAttackerDist U φ N X t.castSucc).weights u * postSecurity U φ (X t).1 u) :
    α * monitoringValue U φ r - ε ≤
      monitoringObj U φ r
        (uniformEmpiricalStrategy (hN_eq ▸ mwuIterations_pos hcard hε) X) := by
  have hN : 0 < N := hN_eq ▸ mwuIterations_pos hcard hε; by_cases hε1 : ε ≤ 1
  · have hbase := mwu_approx_guarantee hN hφ0 hφ1 hα0 hα1 hBR
    set L := Real.log (Fintype.card 𝒰); have hL : 0 < L := Real.log_pos (by exact_mod_cast hcard)
    have hN_ge : 4 * (L / ε ^ 2) ≤ (N : ℝ) := by
      have hN_cast : (N : ℝ) = 4 * (⌈L / ε ^ 2⌉₊ : ℝ) := by exact_mod_cast hN_eq
      linarith [Nat.le_ceil (L / ε ^ 2)]
    have hLN : L / (N : ℝ) ≤ ε ^ 2 / 4 := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hN) (by norm_num)]
      have h1 := mul_le_mul_of_nonneg_right hN_ge (sq_nonneg ε)
      linarith [show 4 * (L / ε ^ 2) * ε ^ 2 = L * 4 by field_simp]
    have hsqrt_le : Real.sqrt (2 * L / (N : ℝ)) ≤ 3 / 4 * ε :=
      Real.sqrt_le_iff.mpr ⟨by positivity,
        by rw [show 2 * L / (N : ℝ) = 2 * (L / (N : ℝ)) by ring]; nlinarith [sq_nonneg ε]⟩
    linarith [show L / (N : ℝ) ≤ 1 / 4 * ε by nlinarith]
  · nlinarith [not_le.mp hε1, monitoringValue_nonneg (U := U) hφ0 r,
      monitoringValue_le_one (U := U) hφ1 r, monitoringObj_nonneg (U := U) hφ0 r
        (uniformEmpiricalStrategy hN X)]
/-- Exact MWU iteration complexity: for $|\mathcal{U}| \ge 2$, $\varepsilon > 0$, and
$N = 4 \lceil \ln |\mathcal{U}| / \varepsilon^2 \rceil$, the optimality gap is $\le \varepsilon$. -/
theorem mwu_iteration_complexity {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r N : ℕ}
    (hcard : 2 ≤ Fintype.card 𝒰) {ε : ℝ} (hε : 0 < ε)
    (hN_eq : N = 4 * ⌈Real.log (Fintype.card 𝒰) / ε ^ 2⌉₊) (hφ0 : ∀ u, 0 ≤ φ u)
    (hφ1 : ∀ u, φ u ≤ 1) {X : Fin N → Action 𝒳 r} (hBR : ∀ t : Fin N, ∀ Y : Action 𝒳 r,
      ∑ u : 𝒰, (mwuAttackerDist U φ N X t.castSucc).weights u * postSecurity U φ Y.1 u ≤
        ∑ u : 𝒰, (mwuAttackerDist U φ N X t.castSucc).weights u * postSecurity U φ (X t).1 u) :
    monitoringValue U φ r -
      monitoringObj U φ r
        (uniformEmpiricalStrategy (hN_eq ▸ mwuIterations_pos hcard hε) X) ≤ ε := by
  linarith [mwu_approx_eps_bound hcard hε hN_eq hφ0 hφ1 zero_le_one le_rfl
    (fun t Y ↦ by simpa using hBR t Y)]
end MWUGuarantees
section GreedyMWU
variable [Fintype 𝒰] [DecidableEq 𝒰] [Fintype 𝒳] [DecidableEq 𝒳] [Nonempty 𝒳]
/-- Greedy location choice maximizing expected post-security when inserted into $S$. -/
noncomputable def greedyNextLoc (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (q : StdSimplex ℝ 𝒰)
    (S : Finset 𝒳) : 𝒳 := (Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun x : 𝒳 ↦ ∑ u : 𝒰, q.weights u * postSecurity U φ (insert x S) u)).choose
private lemma le_greedyNextLoc (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (q : StdSimplex ℝ 𝒰)
    (S : Finset 𝒳) (x : 𝒳) : ∑ u : 𝒰, q.weights u * postSecurity U φ (insert x S) u ≤
      ∑ u : 𝒰, q.weights u * postSecurity U φ (insert (greedyNextLoc U φ q S) S) u := by
  rw [greedyNextLoc, ← (Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun y : 𝒳 ↦ ∑ u : 𝒰, q.weights u * postSecurity U φ (insert y S) u)).choose_spec.2]
  exact Finset.le_sup' (fun y : 𝒳 ↦ ∑ u : 𝒰, q.weights u * postSecurity U φ (insert y S) u)
    (Finset.mem_univ x)
/-- Sensor set constructed after $k$ greedy insertions against $q \in \Delta(\mathcal{U})$. -/
noncomputable def greedySensorSet (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ)
    (q : StdSimplex ℝ 𝒰) : ℕ → Finset 𝒳
  | 0 => ∅
  | k + 1 => let S := greedySensorSet U φ q k; insert (greedyNextLoc U φ q S) S
private lemma card_greedySensorSet_le (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (q : StdSimplex ℝ 𝒰) :
    ∀ k : ℕ, (greedySensorSet U φ q k).card ≤ k
  | 0 => by simp [greedySensorSet]
  | k + 1 =>
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_greedySensorSet_le U φ q k))
/-- Greedy $r$-step sensor placement iteratively adding `greedyNextLoc` against $q$. -/
noncomputable def greedySensorAction (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ)
    (q : StdSimplex ℝ 𝒰) : Action 𝒳 r :=
  ⟨greedySensorSet U φ q r, card_greedySensorSet_le U φ q r⟩
/-- Nemhauser–Wolsey–Fisher $(1 - e^{-1})$-approximation guarantee for `greedySensorAction`. -/
theorem greedySensorAction_approx {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ0 : ∀ u, 0 ≤ φ u)
    (hφ1 : ∀ u, φ u ≤ 1) (r : ℕ) (q : StdSimplex ℝ 𝒰) (X : Action 𝒳 r) :
    (1 - Real.exp (-1)) * ∑ u : 𝒰, q.weights u * postSecurity U φ X.1 u ≤
      ∑ u : 𝒰, q.weights u * postSecurity U φ (greedySensorAction U φ r q).1 u := by
  have hsub_pt : ∀ S : Finset 𝒳, ∀ u : 𝒰, postSecurity U φ X.1 u - postSecurity U φ S u ≤
      ∑ x ∈ X.1, (postSecurity U φ (insert x S) u - postSecurity U φ S u) := fun S u ↦ by
    have hnn : ∀ x : 𝒳, 0 ≤ postSecurity U φ (insert x S) u - postSecurity U φ S u :=
      fun x ↦ sub_nonneg.mpr (postSecurity_mono_subset hφ1 (Finset.subset_insert x S) u)
    by_cases huS : u ∈ monitoredSet U S
    · have h1 : postSecurity U φ S u = 1 := by simp [postSecurity_apply, huS]
      exact (sub_nonpos.mpr (h1 ▸ postSecurity_le_one hφ1 X.1 u)).trans
        (Finset.sum_nonneg fun x _ ↦ hnn x)
    · by_cases huX : u ∈ monitoredSet U X.1
      · rcases mem_monitoredSet_iff.mp huX with ⟨x₀, hx₀X, huUx₀⟩
        have hu_ins := mem_monitoredSet_iff.mpr ⟨x₀, Finset.mem_insert_self x₀ S, huUx₀⟩
        exact (by simp [postSecurity_apply, huS, huX, hu_ins] :
          postSecurity U φ X.1 u - postSecurity U φ S u ≤
            postSecurity U φ (insert x₀ S) u - postSecurity U φ S u).trans
          (Finset.single_le_sum (fun x _ ↦ hnn x) hx₀X)
      · rw [show postSecurity U φ X.1 u - postSecurity U φ S u = 0 by
          simp [postSecurity_apply, huX, huS]]
        exact Finset.sum_nonneg fun x _ ↦ hnn x
  let F0 : ℝ := ∑ u : 𝒰, q.weights u * φ u
  have hF0 : 0 ≤ F0 := Finset.sum_nonneg fun u _ ↦ mul_nonneg (q.weights_nonneg u) (hφ0 u)
  let G (A : Finset 𝒳) : ℝ := ∑ u : 𝒰, q.weights u * (postSecurity U φ A u - φ u)
  have hG0 : ∀ A, 0 ≤ G A := fun A ↦ Finset.sum_nonneg fun u _ ↦ mul_nonneg (q.weights_nonneg u)
    (sub_nonneg.mpr (by
      simpa [postSecurity_apply] using
        postSecurity_mono_subset (U := U) hφ1 (Finset.empty_subset A) u))
  have hFG : ∀ A, ∑ u : 𝒰, q.weights u * postSecurity U φ A u = F0 + G A := fun A ↦ by
    simp only [F0, G, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hGdiff : ∀ A B,
      G A - G B = ∑ u : 𝒰, q.weights u * (postSecurity U φ A u - postSecurity U φ B u) :=
    fun _ _ ↦ by
      simp only [G, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hexp_le : 1 - Real.exp (-1) ≤ 1 := by linarith [Real.exp_pos (-1)]
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero X.2),
      show (greedySensorAction U φ 0 q).1 = ∅ from rfl, hFG ∅,
      show G ∅ = 0 by simp [G, postSecurity_apply], add_zero]
    exact mul_le_of_le_one_left hF0 hexp_le
  · have hr_real : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
    have h1r_nonneg : 0 ≤ 1 - 1 / (r : ℝ) := by
      linarith [div_le_one_of_le₀ (by exact_mod_cast hr_pos : (1 : ℝ) ≤ r) hr_real.le]
    have hind : ∀ k : ℕ, G X.1 - G (greedySensorSet U φ q k) ≤
        (1 - 1 / (r : ℝ)) ^ k * G X.1 := fun k ↦ by
      induction k with
      | zero => simp [greedySensorSet, G, postSecurity_apply]
      | succ k ih =>
        set Sk := greedySensorSet U φ q k; set Sk1 := greedySensorSet U φ q (k + 1)
        have hle_G : ∀ x : 𝒳, G (insert x Sk) ≤ G Sk1 := fun x ↦ by
          have h := le_greedyNextLoc U φ q Sk x
          rw [hFG, hFG] at h; change _ ≤ G (insert (greedyNextLoc U φ q Sk) Sk); linarith
        have hgain_nonneg : 0 ≤ G Sk1 - G Sk := by
          obtain ⟨x₀⟩ := ‹Nonempty 𝒳›
          have hmono : G Sk ≤ G (insert x₀ Sk) := Finset.sum_le_sum fun u _ ↦
            mul_le_mul_of_nonneg_left (sub_le_sub_right
              (postSecurity_mono_subset hφ1 (Finset.subset_insert x₀ Sk) u) _)
              (q.weights_nonneg u)
          linarith [hle_G x₀]
        have hsub : G X.1 - G Sk ≤ ∑ x ∈ X.1, (G (insert x Sk) - G Sk) := by
          rw [hGdiff]; simp_rw [hGdiff _ Sk]; refine (Finset.sum_le_sum fun u _ ↦
            mul_le_mul_of_nonneg_left (hsub_pt Sk u) (q.weights_nonneg u)).trans_eq ?_
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        have hsum_le : G X.1 - G Sk ≤ (r : ℝ) * (G Sk1 - G Sk) :=
          (hsub.trans (Finset.sum_le_sum fun x _ ↦ sub_le_sub_right (hle_G x) _)).trans
            (by rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr X.2) hgain_nonneg)
        have hstep : G X.1 - G Sk1 ≤ (1 - 1 / (r : ℝ)) * (G X.1 - G Sk) := by
          have hd := (div_le_iff₀ hr_real).mpr (by linarith : G X.1 - G Sk ≤ (G Sk1 - G Sk) * r)
          rw [sub_mul, one_mul, one_div_mul_eq_div]; linarith
        exact (hstep.trans (mul_le_mul_of_nonneg_left ih h1r_nonneg)).trans_eq
          (by rw [pow_succ']; ring)
    have hpow_exp : (1 - 1 / (r : ℝ)) ^ r ≤ Real.exp (-1) := calc
      (1 - 1 / (r : ℝ)) ^ r ≤ (Real.exp (-(1 / (r : ℝ)))) ^ r :=
        pow_le_pow_left₀ h1r_nonneg (by linarith [Real.add_one_le_exp (-(1 / (r : ℝ)))]) r
      _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; congr 1; field_simp
    rw [hFG X.1, greedySensorAction, hFG (greedySensorSet U φ q r)]
    linarith [hind r, mul_le_mul_of_nonneg_right hpow_exp (hG0 X.1),
      mul_le_of_le_one_left hF0 hexp_le]
variable [Nonempty 𝒰]
private noncomputable def mwuFeedbackState (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ}
    (π : StdSimplex ℝ 𝒰 → Action 𝒳 r) (T : ℕ) : ℕ → StdSimplex ℝ 𝒰
  | 0 => StdSimplex.barycenter
  | k + 1 => let q := mwuFeedbackState U φ π T k; mwuUpdate U φ T q (π q)
/-- Closed-loop greedy sensor trajectory $X^0, \dots, X^{T-1} \in \mathcal{A}$ generated by
running `greedySensorAction` against `mwuAttackerDist` at every step. -/
noncomputable def greedyMWUActions (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r T : ℕ) (t : Fin T) :
    Action 𝒳 r :=
  greedySensorAction U φ r (mwuFeedbackState U φ (greedySensorAction U φ r) T t.1)
private lemma mwuSeq_greedyMWUActions (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r T : ℕ) :
    ∀ (k : ℕ), k ≤ T →
      mwuSeq U φ (greedyMWUActions U φ r T) k =
        mwuFeedbackState U φ (greedySensorAction U φ r) T k
  | 0, _ => rfl
  | k + 1, hk => by
      have hklt : k < T := Nat.lt_of_succ_le hk
      simp only [mwuSeq, hklt, ↓reduceDIte, mwuFeedbackState, greedyMWUActions]
      rw [mwuSeq_greedyMWUActions U φ r T k hklt.le]
/-- At step $t$, `greedyMWUActions` selects `greedySensorAction` against `mwuAttackerDist`. -/
theorem greedyMWUActions_eq (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r T : ℕ) (t : Fin T) :
    greedyMWUActions U φ r T t =
      greedySensorAction U φ r
        (mwuAttackerDist U φ T (greedyMWUActions U φ r T) t.castSucc) := by
  simp only [greedyMWUActions, mwuAttackerDist, Fin.val_castSucc]
  rw [mwuSeq_greedyMWUActions U φ r T t.1 t.2.le]
/-- Krause et al. greedy MWU guarantee: for $|\mathcal{U}| \ge 2$, $\varepsilon > 0$,
$0 \le \varphi_u \le 1$, and $T = 4 \lceil \ln |\mathcal{U}| / \varepsilon^2 \rceil$,
`uniformEmpiricalStrategy` of `greedyMWUActions` achieves at least
$(1 - e^{-1}) z^*_{(\mathcal{M})} - \varepsilon$. -/
theorem mwu_greedy_guarantee {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r T : ℕ}
    (hcard : 2 ≤ Fintype.card 𝒰) {ε : ℝ} (hε : 0 < ε)
    (hT_eq : T = 4 * ⌈Real.log (Fintype.card 𝒰) / ε ^ 2⌉₊)
    (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : ∀ u, φ u ≤ 1) :
    (1 - Real.exp (-1)) * monitoringValue U φ r - ε ≤
      monitoringObj U φ r
        (uniformEmpiricalStrategy (hT_eq ▸ mwuIterations_pos hcard hε)
          (greedyMWUActions U φ r T)) := by
  have hα0 : 0 ≤ 1 - Real.exp (-1) := by
    linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
  have hα1 : 1 - Real.exp (-1) ≤ 1 := by linarith [Real.exp_pos (-1)]
  refine mwu_approx_eps_bound hcard hε hT_eq hφ0 hφ1 hα0 hα1 fun t Y ↦ ?_
  rw [greedyMWUActions_eq]; exact greedySensorAction_approx hφ0 hφ1 r _ Y
end GreedyMWU
end Papers.arxiv_2304_04131
