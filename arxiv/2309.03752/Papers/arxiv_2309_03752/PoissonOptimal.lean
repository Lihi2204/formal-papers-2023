module

/- Source paper attribution (adapted work):
M. N. M. van Lieshout, "Optimal decision rules for marked point process models",
arXiv:2309.03752 (v1, 2023-09-07), https://arxiv.org/abs/2309.03752.
Copyright © 2023 M. N. M. van Lieshout.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Sec. 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import Papers.arxiv_2309_03752.PoissonKernel

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Optimal French Thinning for Marked Poisson Birth-Death-Growth Models

Formalizes Section 2.2 of van Lieshout (`arXiv:2309.03752v1`): dynamic programming and
stationary optimality equations, finite-horizon
closed-form value iteration and optimal French thinning, infinite-horizon optimal value formula
and optimality of stationary French thinning, divergence at `α = 1`, and an intended-domain
witness on `[0, 5]²`.

## Main declarations

* `Papers.arxiv_2309_03752.poissonOptValue_eq_iSup_markovPolicy`,
  `Papers.arxiv_2309_03752.poissonOptValue_eq_bellmanOp`,
  `Papers.arxiv_2309_03752.tendsto_poissonDpIter_optValue`,
  `Papers.arxiv_2309_03752.poissonPolicyValue_stationaryPolicy_eq_optValue_iff`.
* `Papers.arxiv_2309_03752.poissonDpIter_eq`,
  `Papers.arxiv_2309_03752.poissonBellman_frenchThinRetained_dpIter`,
  `Papers.arxiv_2309_03752.finiteFrenchMarkovPolicy`,
  `Papers.arxiv_2309_03752.ennrealTruncPolicyValue_finiteFrenchMarkovPolicy`.
* `Papers.arxiv_2309_03752.optimalFrenchStationaryPolicy`,
  `Papers.arxiv_2309_03752.poissonOptValue_eq`,
  `Papers.arxiv_2309_03752.ennrealPolicyValue_optimalFrench_eq_ennrealOptValue`,
  `Papers.arxiv_2309_03752.poissonPolicyValue_optimalFrench_eq_optValue`,
  `Papers.arxiv_2309_03752.poissonTheoremOne`.
* `Papers.arxiv_2309_03752.poissonEnnrealOptValue_one_eq_top`,
  `Papers.arxiv_2309_03752.poissonEnnrealOptValue_one_empty_eq_zero_of_volume_zero`,
  `Papers.arxiv_2309_03752.poissonEnnrealOptValue_one_empty_eq_zero_of_dirac_zero`,
  `Papers.arxiv_2309_03752.exists_poissonOptimal_intended_domain`.

## Source correspondence

* `mdp-arxiv.tex` (`arXiv:2309.03752v1`), Section 2.2
  (Theorem 1, Eqs. (7)–(8), lines 293–518): `poissonOptValue_eq_iSup_markovPolicy`,
  `poissonOptValue_eq_bellmanOp`, `tendsto_poissonDpIter_optValue`,
  `poissonPolicyValue_stationaryPolicy_eq_optValue_iff`, `poissonDpIter_eq`,
  `poissonBellman_frenchThinRetained_dpIter`, `finiteFrenchMarkovPolicy`,
  `ennrealTruncPolicyValue_finiteFrenchMarkovPolicy`, `optimalFrenchStationaryPolicy`,
  `poissonOptValue_eq`, `ennrealPolicyValue_optimalFrench_eq_ennrealOptValue`,
  `poissonPolicyValue_optimalFrench_eq_optValue`, `poissonTheoremOne`,
  `poissonEnnrealOptValue_one_eq_top`,
  `poissonEnnrealOptValue_one_empty_eq_zero_of_volume_zero`,
  `poissonEnnrealOptValue_one_empty_eq_zero_of_dirac_zero`,
  `exists_poissonOptimal_intended_domain`.

## Formalization Notes

* For the $\alpha = 1$ divergence remark (`mdp-arxiv.tex`, line 364),
  `poissonEnnrealOptValue_one_eq_top` explicitly requires `0 < volume W` and
  `0 < ∫ m : Mark K, (m : ℝ) ∂ν`, which are implicitly assumed in the source prose and strictly
  necessary: `poissonEnnrealOptValue_one_empty_eq_zero_of_volume_zero` and
  `poissonEnnrealOptValue_one_empty_eq_zero_of_dirac_zero` prove that when `volume W = 0` or
  `ν = Measure.dirac 0`, the `1`-discounted optimal value at the empty configuration is `0 ≠ ⊤`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_03752

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 3. Dynamic programming and stationary optimality equations -/

private lemma poissonGreedySelector {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
    (R : ℝ) {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    (β : ℝ) (ν : Measure (Mark K)) [IsProbabilityMeasure ν] (α : ℝ) :
    ∀ u : SimpleMarkedPattern W K → ℝ≥0∞, Measurable u →
      ∃ π : StationaryPolicy (SimpleMarkedPattern.actions hW), ∀ x,
        ENNReal.ofReal (markReward hW R x (π.act x)) +
          ENNReal.ofReal α * ∫⁻ x', u x' ∂poissonBDGKernel hW hK hlam hpd β ν (x, π.act x) =
        ennrealBellmanOp (SimpleMarkedPattern.actions_nonempty hW)
          (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α u x := fun u hu ↦ by
  obtain ⟨π_fn, hπ_meas, hπ_mem, hπ_max⟩ := SimpleMarkedPattern.exists_measurable_argmax_actions hW
    (Q := fun q ↦ ENNReal.ofReal (markReward hW R q.1 q.2) +
      ENNReal.ofReal α * ∫⁻ x', u x' ∂poissonBDGKernel hW hK hlam hpd β ν q)
    ((ENNReal.measurable_ofReal.comp (measurable_markReward hW R)).add
      (measurable_const.mul hu.lintegral_kernel))
  exact ⟨⟨π_fn, hπ_meas, hπ_mem⟩, fun x ↦ (hπ_max x).trans
    (ennrealBellmanOp_def (SimpleMarkedPattern.actions_nonempty hW) _ _ _ _ _).symm⟩

/-- Sufficiency of deterministic Markov policies for `poissonBDGKernel`. -/
theorem poissonOptValue_eq_iSup_markovPolicy {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
    {R : ℝ} (hR : 0 < R) {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    {β : ℝ} (hβ : 0 < β) {ν : Measure (Mark K)} [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (x : SimpleMarkedPattern W K) :
    optValue (feasibleActions := SimpleMarkedPattern.actions hW)
        (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α x =
      ⨆ π : MarkovPolicy (SimpleMarkedPattern.actions hW),
        policyValue (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α π.toRandPolicy x :=
  optValue_eq_iSup_markovPolicy (SimpleMarkedPattern.actions_nonempty hW)
    (poissonBDGKernel hW hK hlam hpd β ν) (measurable_markReward hW R) hα₀
    (poissonGreedySelector hW hK R hlam hpd β ν α)
    (poissonEnnrealOptValue_lt_top hW hK hR hlam hpd hβ hα₀ hα₁ x)

/-- Real-valued Bellman optimality equation for `poissonBDGKernel`. -/
theorem poissonOptValue_eq_bellmanOp {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
    {R : ℝ} (hR : 0 < R) {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    {β : ℝ} (hβ : 0 < β) {ν : Measure (Mark K)} [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (x : SimpleMarkedPattern W K) :
    optValue (feasibleActions := SimpleMarkedPattern.actions hW)
        (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α x =
      bellmanOp (SimpleMarkedPattern.actions_nonempty hW) (poissonBDGKernel hW hK hlam hpd β ν)
        (markReward hW R) α (optValue (feasibleActions := SimpleMarkedPattern.actions hW)
          (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α) x :=
  optValue_eq_bellmanOp (SimpleMarkedPattern.actions_nonempty hW)
    (poissonBDGKernel hW hK hlam hpd β ν) (measurable_markReward hW R) hα₀
    (poissonGreedySelector hW hK R hlam hpd β ν α) (fun y a _ ↦ markReward_nonneg hW hR.le y a)
    (poissonEnnrealOptValue_lt_top hW hK hR hlam hpd hβ hα₀ hα₁) x

/-- Pointwise convergence of `dpIter` to `optValue` for `poissonBDGKernel`. -/
theorem tendsto_poissonDpIter_optValue {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
    {R : ℝ} (hR : 0 < R) {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    {β : ℝ} (hβ : 0 < β) {ν : Measure (Mark K)} [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (x : SimpleMarkedPattern W K) :
    Tendsto (fun n ↦ dpIter (SimpleMarkedPattern.actions_nonempty hW)
        (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α n x) atTop
      (𝓝 (optValue (feasibleActions := SimpleMarkedPattern.actions hW)
        (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α x)) :=
  tendsto_dpIter_optValue (SimpleMarkedPattern.actions_nonempty hW)
    (poissonBDGKernel hW hK hlam hpd β ν) (measurable_markReward hW R) hα₀
    (poissonGreedySelector hW hK R hlam hpd β ν α) (fun y a _ ↦ markReward_nonneg hW hR.le y a)
    (poissonEnnrealOptValue_lt_top hW hK hR hlam hpd hβ hα₀ hα₁) x

/-- Stationary Bellman optimality criterion for `poissonBDGKernel`. -/
theorem poissonPolicyValue_stationaryPolicy_eq_optValue_iff {W : Set Plane} (hW : IsCompact W)
    {K : ℝ} (hK : 0 < K) {R : ℝ} (hR : 0 < R) {lam : ℝ} (hlam : 0 < lam)
    {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) {β : ℝ} (hβ : 0 < β)
    {ν : Measure (Mark K)} [IsProbabilityMeasure ν] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (π : StationaryPolicy (SimpleMarkedPattern.actions hW)) :
    (∀ x, policyValue (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α π.toRandPolicy x =
        optValue (feasibleActions := SimpleMarkedPattern.actions hW)
          (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α x) ↔
      (∀ x, policyValue (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α π.toRandPolicy x =
        bellmanOp (SimpleMarkedPattern.actions_nonempty hW) (poissonBDGKernel hW hK hlam hpd β ν)
          (markReward hW R) α (policyValue (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α
            π.toRandPolicy) x) :=
  policyValue_stationaryPolicy_eq_optValue_iff (SimpleMarkedPattern.actions_nonempty hW)
    (poissonBDGKernel hW hK hlam hpd β ν) (measurable_markReward hW R) hα₀
    (poissonGreedySelector hW hK R hlam hpd β ν α) (fun y a _ ↦ markReward_nonneg hW hR.le y a)
    (poissonEnnrealOptValue_lt_top hW hK hR hlam hpd hβ hα₀ hα₁) π

/-! ### 4. Finite-horizon closed-form value iteration and optimal French thinning -/

private lemma finitePointFactor_mem_Icc {K α pd lam : ℝ} (hK : 0 < K) (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) K) :
    finitePointFactor K α pd lam n m ∈ Set.Icc (0 : ℝ) K :=
  have hmono := monotone_finitePointFactor hK α pd lam hm
  ⟨by simpa using hmono (Nat.zero_le n),
   (ge_of_tendsto (tendsto_finitePointFactor_atTop hK hα₀ hα₁ hpd hm)
      ((eventually_ge_atTop n).mono fun _ hnk ↦ hmono hnk)).trans
     (optimalPointFactor_mem_Icc hK hα₀ hα₁ hpd hm).2⟩

private lemma measurable_finitePointFactor_mark {K : ℝ} (hK : 0 < K) (α pd lam : ℝ) (n : ℕ) :
    Measurable fun m : Mark K ↦ finitePointFactor K α pd lam n (m : ℝ) :=
  ((continuousOn_finitePointFactor hK α pd lam n).comp_continuous
    continuous_subtype_val Subtype.prop).measurable

private lemma birthConst_succ_eq (R β volW α : ℝ) (I : ℕ → ℝ) (hI0 : I 0 = 0) (n : ℕ) :
    α * (R * β * volW * ∑ k ∈ Finset.Ico 1 n, α ^ k * I (n - k)) + α * (R * β * volW * I n) =
      R * β * volW * ∑ k ∈ Finset.Ico 1 (n + 1), α ^ k * I (n + 1 - k) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hI0]
  · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n + 1)]
    have hshift : (∑ k ∈ Finset.Ico 2 (n + 1), α ^ k * I (n + 1 - k)) =
        ∑ j ∈ Finset.Ico 1 n, α * (α ^ j * I (n - j)) := by
      simpa only [Nat.add_comm 1 n, pow_succ', mul_assoc, Nat.add_sub_add_right] using
        (Finset.sum_Ico_add' (fun k ↦ α ^ k * I (n + 1 - k)) 1 n 1).symm
    rw [hshift, ← Finset.mul_sum, pow_one, Nat.add_sub_cancel]; ring

private lemma oneStep_action_decomp {W : Set Plane} {K : ℝ} (hW : IsCompact W)
    (R α pd c : ℝ) (g : Mark K → ℝ) {x a : SimpleMarkedPattern W K} (ha : a ∈ x.actions hW) :
    markReward hW R x a + α * (c + R * (1 - pd) * ∑ p ∈ a.toFinset hW, g p.2) =
      α * c + R * ∑ p ∈ x.toFinset hW,
        (if p ∈ a.toFinset hW then α * (1 - pd) * g p.2 else (p.2 : ℝ)) := by
  classical
  have hsub := (SimpleMarkedPattern.toFinset_subset_iff_le hW).mpr
    ((SimpleMarkedPattern.mem_actions_iff hW).mp ha)
  rw [markReward_def, show (∑ p ∈ x.toFinset hW,
      (if p ∈ a.toFinset hW then α * (1 - pd) * g p.2 else (p.2 : ℝ))) =
      (∑ p ∈ x.toFinset hW \ a.toFinset hW, (p.2 : ℝ)) +
        ∑ p ∈ a.toFinset hW, α * (1 - pd) * g p.2 by
    rw [← Finset.sum_sdiff hsub]; congr 1
    · exact Finset.sum_congr rfl fun p hp ↦ ite_eq_right_iff.mpr fun hpa ↦
        False.elim ((Finset.mem_sdiff.mp hp).2 hpa)
    · exact Finset.sum_congr rfl fun p hp ↦ ite_eq_left_iff.mpr fun hna ↦ False.elim (hna hp),
    ← Finset.mul_sum]; ring

private lemma dpIter_oneStep_of_closedForm {W : Set Plane} (hW : IsCompact W)
    {K : ℝ} (hK : 0 < K) {R : ℝ} (hR : 0 ≤ R) {lam : ℝ} (hlam : 0 < lam)
    {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) {β : ℝ} (hβ : 0 ≤ β)
    (ν : Measure (Mark K)) [IsProbabilityMeasure ν] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {n : ℕ}
    (heq : ∀ y, dpIter (SimpleMarkedPattern.actions_nonempty hW)
        (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α n y =
      R * β * volume.real W *
          (∑ k ∈ Finset.Ico 1 n, α ^ k * ∫ m : Mark K, finitePointFactor K α pd lam (n - k) ↑m ∂ν) +
        R * ∑ p ∈ y.toFinset hW, finitePointFactor K α pd lam n (p.2 : ℝ))
    {x a : SimpleMarkedPattern W K} (ha : a ∈ x.actions hW) :
    markReward hW R x a + α * (∫ x', dpIter (SimpleMarkedPattern.actions_nonempty hW)
        (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α n x'
        ∂poissonBDGKernel hW hK hlam hpd β ν (x, a)) =
      R * β * volume.real W *
          (∑ k ∈ Finset.Ico 1 (n + 1),
            α ^ k * ∫ m : Mark K, finitePointFactor K α pd lam (n + 1 - k) (m : ℝ) ∂ν) +
        R * ∑ p ∈ x.toFinset hW, (if p ∈ a.toFinset hW then
          α * (1 - pd) * finitePointFactor K α pd lam n (logisticGrowth K lam 1 (p.2 : ℝ))
          else (p.2 : ℝ)) := by
  let I : ℕ → ℝ := fun r ↦ ∫ m : Mark K, finitePointFactor K α pd lam r (m : ℝ) ∂ν
  have hc_nn : 0 ≤ R * β * volume.real W * ∑ k ∈ Finset.Ico 1 n, α ^ k * I (n - k) :=
    mul_nonneg (mul_nonneg (mul_nonneg hR hβ) measureReal_nonneg)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hα₀ k)
        (integral_nonneg fun m ↦ (finitePointFactor_mem_Icc hK hα₀ hα₁ hpd _ m.2).1))
  rw [funext heq, (integral_sum_poissonBDGKernel hW hK hlam hpd hβ ν hc_nn hR
    (measurable_finitePointFactor_mark hK α pd lam n)
    (fun m ↦ (finitePointFactor_mem_Icc hK hα₀ hα₁ hpd n m.2).1)
    (fun m ↦ (finitePointFactor_mem_Icc hK hα₀ hα₁ hpd n m.2).2) x a).2,
    show R * β * volume.real W * (∑ k ∈ Finset.Ico 1 n, α ^ k * I (n - k)) + R * (1 - pd) *
        (∑ p ∈ a.toFinset hW,
          finitePointFactor K α pd lam n (logisticMarkMap K hK lam hlam.le p.2 : ℝ)) +
        R * β * volume.real W * I n =
      (R * β * volume.real W * (∑ k ∈ Finset.Ico 1 n, α ^ k * I (n - k)) +
        R * β * volume.real W * I n) + R * (1 - pd) * ∑ p ∈ a.toFinset hW,
          finitePointFactor K α pd lam n (logisticMarkMap K hK lam hlam.le p.2 : ℝ) by ring,
    oneStep_action_decomp hW R α pd
      (R * β * volume.real W * (∑ k ∈ Finset.Ico 1 n, α ^ k * I (n - k)) +
        R * β * volume.real W * I n)
      (fun m ↦ finitePointFactor K α pd lam n (logisticMarkMap K hK lam hlam.le m : ℝ)) ha,
    mul_add, birthConst_succ_eq R β (volume.real W) α I (by simp [I]) n]
  simp only [coe_logisticMarkMap]; rfl

/-- Closed-form finite-horizon dynamic programming value formula for `poissonBDGKernel`. -/
theorem poissonDpIter_eq {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
    {R : ℝ} (hR : 0 ≤ R) {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    {β : ℝ} (hβ : 0 ≤ β) (ν : Measure (Mark K)) [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ∀ (n : ℕ) (x : SimpleMarkedPattern W K),
      dpIter (SimpleMarkedPattern.actions_nonempty hW)
          (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α n x =
        R * β * volume.real W *
            (∑ k ∈ Finset.Ico 1 n,
              α ^ k * ∫ m : Mark K, finitePointFactor K α pd lam (n - k) (m : ℝ) ∂ν) +
          R * ∑ p ∈ x.toFinset hW, finitePointFactor K α pd lam n (p.2 : ℝ)
  | 0, x => by simp
  | n + 1, x => by
    have ih := poissonDpIter_eq hW hK hR hlam hpd hβ ν hα₀ hα₁ n
    rw [dpIter_succ]
    let aStar := frenchThinRetained (finiteFrenchThreshold K α pd lam (n + 1)) x
    have haStar : aStar ∈ x.actions hW := frenchThinRetained_mem_actions hW _ x
    have hattain := dpIter_oneStep_of_closedForm hW hK hR hlam hpd hβ ν hα₀ hα₁ ih haStar
    have hsum_star : (∑ p ∈ x.toFinset hW, (if p ∈ aStar.toFinset hW then
        α * (1 - pd) * finitePointFactor K α pd lam n (logisticGrowth K lam 1 (p.2 : ℝ))
        else (p.2 : ℝ))) = ∑ p ∈ x.toFinset hW, finitePointFactor K α pd lam (n + 1) (p.2 : ℝ) :=
      Finset.sum_congr rfl fun p hp ↦ by
        have hmem : p ∈ aStar.toFinset hW ↔
            (p.2 : ℝ) < finiteFrenchThreshold K α pd lam (n + 1) := by simp [aStar, hp]
        simp only [hmem]; exact frenchThinning_step_eq_finitePointFactor hK hlam hα₀ hpd n p.2.2
    rw [hsum_star] at hattain
    refine le_antisymm ?_ ((le_bellmanOp _ _ _ _ _ haStar).trans_eq' hattain)
    rw [bellmanOp_le_iff]; intro a ha
    rw [dpIter_oneStep_of_closedForm hW hK hR hlam hpd hβ ν hα₀ hα₁ ih ha]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) hR)
    rw [← max_mark_mul_finitePointFactor_eq_succ hK hα₀ hpd n p.2.2]
    split_ifs <;> [exact le_max_right _ _; exact le_max_left _ _]

/-- One-step Bellman optimality attainment by French thinning at threshold `d_{n+1}`. -/
theorem poissonBellman_frenchThinRetained_dpIter {W : Set Plane} (hW : IsCompact W)
    {K : ℝ} (hK : 0 < K) {R : ℝ} (hR : 0 ≤ R) {lam : ℝ} (hlam : 0 < lam)
    {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) {β : ℝ} (hβ : 0 ≤ β)
    (ν : Measure (Mark K)) [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (n : ℕ) (x : SimpleMarkedPattern W K) :
    markReward hW R x (frenchThinRetained (finiteFrenchThreshold K α pd lam (n + 1)) x) +
      α * (∫ x', dpIter (SimpleMarkedPattern.actions_nonempty hW)
          (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α n x'
        ∂poissonBDGKernel hW hK hlam hpd β ν
          (x, frenchThinRetained (finiteFrenchThreshold K α pd lam (n + 1)) x)) =
      dpIter (SimpleMarkedPattern.actions_nonempty hW)
        (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α (n + 1) x := by
  rw [dpIter_oneStep_of_closedForm hW hK hR hlam hpd hβ ν hα₀ hα₁
      (poissonDpIter_eq hW hK hR hlam hpd hβ ν hα₀ hα₁ n) (frenchThinRetained_mem_actions hW _ x),
    poissonDpIter_eq hW hK hR hlam hpd hβ ν hα₀ hα₁ (n + 1) x]
  congr 2; refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hmem : p ∈ (frenchThinRetained (finiteFrenchThreshold K α pd lam (n + 1)) x).toFinset hW ↔
      (p.2 : ℝ) < finiteFrenchThreshold K α pd lam (n + 1) := by simp [hp]
  simp only [hmem]; exact frenchThinning_step_eq_finitePointFactor hK hlam hα₀ hpd n p.2.2

/-- Finite-horizon deterministic Markov policy applying French thinning at threshold `d_{N - i}`. -/
def finiteFrenchMarkovPolicy {W : Set Plane} (hW : IsCompact W) (K α pd lam : ℝ) (N : ℕ) :
    MarkovPolicy (SimpleMarkedPattern.actions (K := K) hW) where
  act i := frenchThinRetained (finiteFrenchThreshold K α pd lam (N - i))
  measurable_act _ := measurable_frenchThinRetained _
  mem_feasible _ x := frenchThinRetained_mem_actions hW _ x

/-- Defining equation for `finiteFrenchMarkovPolicy`. -/
theorem finiteFrenchMarkovPolicy_def {W : Set Plane} (hW : IsCompact W) (K α pd lam : ℝ) (N : ℕ) :
    finiteFrenchMarkovPolicy hW K α pd lam N =
      ⟨fun i ↦ frenchThinRetained (finiteFrenchThreshold K α pd lam (N - i)),
       fun _ ↦ measurable_frenchThinRetained _,
       fun _ x ↦ frenchThinRetained_mem_actions hW _ x⟩ := by rw [finiteFrenchMarkovPolicy]

@[simp, grind =]
theorem finiteFrenchMarkovPolicy_act {W : Set Plane} (hW : IsCompact W) (K α pd lam : ℝ)
    (N i : ℕ) (x : SimpleMarkedPattern W K) :
    (finiteFrenchMarkovPolicy hW K α pd lam N).act i x =
      frenchThinRetained (finiteFrenchThreshold K α pd lam (N - i)) x := by
  exact congrArg (fun π ↦ π.act i x) (finiteFrenchMarkovPolicy_def hW K α pd lam N)

@[simp, grind =]
theorem finiteFrenchMarkovPolicy_shift {W : Set Plane} (hW : IsCompact W) (K α pd lam : ℝ)
    (n : ℕ) : (finiteFrenchMarkovPolicy hW K α pd lam (n + 1)).shift =
      finiteFrenchMarkovPolicy hW K α pd lam n := by ext i x; simp

/-- Finite-horizon optimality of `finiteFrenchMarkovPolicy`. -/
theorem ennrealTruncPolicyValue_finiteFrenchMarkovPolicy {W : Set Plane} (hW : IsCompact W)
    {K : ℝ} (hK : 0 < K) {R : ℝ} (hR : 0 < R) {lam : ℝ} (hlam : 0 < lam)
    {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) {β : ℝ} (hβ : 0 < β)
    {ν : Measure (Mark K)} [IsProbabilityMeasure ν] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ∀ (n : ℕ) (x : SimpleMarkedPattern W K),
      ennrealTruncPolicyValue (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α
          (finiteFrenchMarkovPolicy hW K α pd lam n).toRandPolicy n x =
        ennrealDpIter (SimpleMarkedPattern.actions_nonempty hW)
          (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α n x
  | 0, x => by simp
  | n + 1, x => by
    let trans := poissonBDGKernel hW hK hlam hpd β ν
    have ih := ennrealTruncPolicyValue_finiteFrenchMarkovPolicy
      (ν := ν) hW hK hR hlam hpd hβ hα₀ hα₁ n
    have hdp_ofReal := ennrealDpIter_eq_ofReal_dpIter_of_optValue_lt_top
      (SimpleMarkedPattern.actions_nonempty hW) trans (measurable_markReward hW R) hα₀
      (poissonGreedySelector hW hK R hlam hpd β ν α) (fun y a _ ↦ markReward_nonneg hW hR.le y a)
      (poissonEnnrealOptValue_lt_top hW hK hR hlam hpd hβ hα₀ hα₁)
    rw [ennrealTruncPolicyValue_succ _ (measurable_markReward hW R) hα₀ _ n x,
      MarkovPolicy.toRandPolicy_actKernel_apply]
    simp_rw [MarkovPolicy.toRandPolicy_shift, finiteFrenchMarkovPolicy_shift, ih]
    have hp : Measurable fun a : SimpleMarkedPattern W K ↦ (x, a) :=
      measurable_const.prodMk measurable_id
    have hm_int : Measurable fun a : SimpleMarkedPattern W K ↦
        ENNReal.ofReal (markReward hW R x a) + ENNReal.ofReal α *
          ∫⁻ x₁, ennrealDpIter (SimpleMarkedPattern.actions_nonempty hW)
            trans (markReward hW R) α n x₁ ∂trans (x, a) :=
      (ENNReal.measurable_ofReal.comp ((measurable_markReward hW R).comp hp)).add
        (measurable_const.mul ((measurable_ennrealDpIter (SimpleMarkedPattern.actions_nonempty hW)
          trans (measurable_markReward hW R) (poissonGreedySelector hW hK R hlam hpd β ν α)
          n).lintegral_kernel.comp hp))
    rw [lintegral_dirac' _ hm_int, finiteFrenchMarkovPolicy_act, Nat.sub_zero]
    let aStar := frenchThinRetained (finiteFrenchThreshold K α pd lam (n + 1)) x
    have hv_nn := dpIter_nonneg (SimpleMarkedPattern.actions_nonempty hW) trans
      (fun y a _ ↦ markReward_nonneg hW hR.le y a) hα₀ n
    have hv_int : Integrable (dpIter (SimpleMarkedPattern.actions_nonempty hW) trans
        (markReward hW R) α n) (trans (x, aStar)) := by
      rw [funext (poissonDpIter_eq hW hK hR.le hlam hpd hβ.le ν hα₀ hα₁ n)]
      exact (integral_sum_poissonBDGKernel hW hK hlam hpd hβ.le ν
        (mul_nonneg (mul_nonneg (mul_nonneg hR.le hβ.le) measureReal_nonneg)
          (Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hα₀ k)
            (integral_nonneg fun m ↦ (finitePointFactor_mem_Icc hK hα₀ hα₁ hpd _ m.2).1)))
        hR.le (measurable_finitePointFactor_mark hK α pd lam n)
        (fun m ↦ (finitePointFactor_mem_Icc hK hα₀ hα₁ hpd n m.2).1)
        (fun m ↦ (finitePointFactor_mem_Icc hK hα₀ hα₁ hpd n m.2).2) x aStar).1
    simp_rw [hdp_ofReal n]
    rw [← ofReal_integral_eq_lintegral_ofReal hv_int (Eventually.of_forall hv_nn),
      ← ENNReal.ofReal_mul hα₀, ← ENNReal.ofReal_add (markReward_nonneg hW hR.le x aStar)
        (mul_nonneg hα₀ (integral_nonneg hv_nn)),
      poissonBellman_frenchThinRetained_dpIter hW hK hR.le hlam hpd hβ.le ν hα₀ hα₁ n x,
      hdp_ofReal (n + 1) x]

/-! ### 5. Infinite-horizon optimal value and optimality of stationary French thinning -/

/-- Optimal infinite-horizon deterministic stationary French thinning policy. -/
def optimalFrenchStationaryPolicy {W : Set Plane} (hW : IsCompact W) (K α pd lam : ℝ) :
    StationaryPolicy (SimpleMarkedPattern.actions (K := K) hW) where
  act := frenchThinRetained (optimalFrenchThreshold K α pd lam)
  measurable_act := measurable_frenchThinRetained _
  mem_feasible x := frenchThinRetained_mem_actions hW _ x

/-- Defining equation for `optimalFrenchStationaryPolicy`. -/
theorem optimalFrenchStationaryPolicy_def {W : Set Plane} (hW : IsCompact W) (K α pd lam : ℝ) :
    optimalFrenchStationaryPolicy hW K α pd lam =
      ⟨frenchThinRetained (optimalFrenchThreshold K α pd lam), measurable_frenchThinRetained _,
       fun x ↦ frenchThinRetained_mem_actions hW _ x⟩ := by rw [optimalFrenchStationaryPolicy]

@[simp, grind =]
theorem optimalFrenchStationaryPolicy_act {W : Set Plane} (hW : IsCompact W) (K α pd lam : ℝ)
    (x : SimpleMarkedPattern W K) : (optimalFrenchStationaryPolicy hW K α pd lam).act x =
      frenchThinRetained (optimalFrenchThreshold K α pd lam) x := by
  exact congrArg (fun π ↦ π.act x) (optimalFrenchStationaryPolicy_def hW K α pd lam)

/-- Closed-form infinite-horizon `α`-discounted optimal value formula (`0 ≤ α < 1`). -/
theorem poissonOptValue_eq {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
    {R : ℝ} (hR : 0 < R) {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    {β : ℝ} (hβ : 0 < β) {ν : Measure (Mark K)} [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (x : SimpleMarkedPattern W K) :
    optValue (feasibleActions := SimpleMarkedPattern.actions hW)
        (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α x =
      R * β * volume.real W *
          (∑' k : ℕ, α ^ (k + 1) * ∫ m : Mark K, optimalPointFactor K α pd lam (m : ℝ) ∂ν) +
        R * ∑ p ∈ x.toFinset hW, optimalPointFactor K α pd lam (p.2 : ℝ) := by
  let I : ℕ → ℝ := fun r ↦ ∫ m : Mark K, finitePointFactor K α pd lam r (m : ℝ) ∂ν
  let IStar : ℝ := ∫ m : Mark K, optimalPointFactor K α pd lam (m : ℝ) ∂ν
  have hnorm_s : ∀ (r : ℕ) (m : Mark K), ‖finitePointFactor K α pd lam r (m : ℝ)‖ ≤ K :=
    fun r m ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (finitePointFactor_mem_Icc hK hα₀ hα₁ hpd r m.2).1]
      exact (finitePointFactor_mem_Icc hK hα₀ hα₁ hpd r m.2).2
  have hI_lim : Tendsto I atTop (𝓝 IStar) :=
    tendsto_integral_of_dominated_convergence (fun _ : Mark K ↦ K)
      (fun r ↦ (measurable_finitePointFactor_mark hK α pd lam r).aestronglyMeasurable)
      (integrable_const K) (fun r ↦ Eventually.of_forall (hnorm_s r))
      (Eventually.of_forall fun m ↦ tendsto_finitePointFactor_atTop hK hα₀ hα₁ hpd m.2)
  have hI_bdd : ∀ r : ℕ, 0 ≤ I r ∧ I r ≤ K := fun r ↦
    ⟨integral_nonneg fun m ↦ (finitePointFactor_mem_Icc hK hα₀ hα₁ hpd r m.2).1,
     (integral_mono ((integrable_const K).mono'
        (measurable_finitePointFactor_mark hK α pd lam r).aestronglyMeasurable
        (Eventually.of_forall (hnorm_s r)))
      (integrable_const K) fun m ↦ (finitePointFactor_mem_Icc hK hα₀ hα₁ hpd r m.2).2).trans_eq
        (by simp)⟩
  let a : ℕ → ℕ → ℝ := fun n j ↦ if j + 1 < n then α ^ (j + 1) * I (n - (j + 1)) else 0
  have ha_sum_eq : ∀ n : ℕ,
      (∑ k ∈ Finset.Ico 1 n, α ^ k * I (n - k)) = ∑' j : ℕ, a n j := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [a]
    · rw [tsum_eq_sum (s := Finset.Ico 0 (n - 1)) fun j hj ↦ by
          have hnj : ¬ j + 1 < n := by simp at hj; omega
          simp [a, hnj],
        ← show (∑ j ∈ Finset.Ico 0 (n - 1), α ^ (j + 1) * I (n - (j + 1))) =
            ∑ k ∈ Finset.Ico 1 n, α ^ k * I (n - k) by
          simpa only [Nat.zero_add, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)] using
            Finset.sum_Ico_add' (fun k ↦ α ^ k * I (n - k)) 0 (n - 1) 1]
      exact Finset.sum_congr rfl fun j hj ↦ by
        have hlt : j + 1 < n := by simp at hj; omega
        simp [a, hlt]
  have htsum_lim : Tendsto (fun n : ℕ ↦ ∑' j : ℕ, a n j) atTop
      (𝓝 (∑' j : ℕ, α ^ (j + 1) * IStar)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j : ℕ ↦ α ^ (j + 1) * K)
      ((((summable_geometric_of_lt_one hα₀ hα₁).mul_left α).mul_right K).congr
        fun j ↦ by rw [pow_succ']) (fun j ↦ ?_) (Eventually.of_forall fun n j ↦ ?_)
    · refine ((hI_lim.comp (tendsto_sub_atTop_nat (j + 1))).const_mul (α ^ (j + 1))).congr' ?_
      filter_upwards [eventually_gt_atTop (j + 1)] with n hn; simp [a, hn]
    · dsimp only [a]; split_ifs with hlt
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hα₀ _) (hI_bdd _).1)]
        exact mul_le_mul_of_nonneg_left (hI_bdd _).2 (pow_nonneg hα₀ _)
      · rw [norm_zero]; exact mul_nonneg (pow_nonneg hα₀ _) hK.le
  have hrhs_lim : Tendsto
      (fun n : ℕ ↦ R * β * volume.real W * (∑ k ∈ Finset.Ico 1 n, α ^ k * I (n - k)) +
        R * ∑ p ∈ x.toFinset hW, finitePointFactor K α pd lam n (p.2 : ℝ)) atTop
      (𝓝 (R * β * volume.real W * (∑' k : ℕ, α ^ (k + 1) * IStar) +
        R * ∑ p ∈ x.toFinset hW, optimalPointFactor K α pd lam (p.2 : ℝ))) := by
    simp_rw [ha_sum_eq]; exact (htsum_lim.const_mul (R * β * volume.real W)).add
      ((tendsto_finsetSum _ fun p _ ↦
        tendsto_finitePointFactor_atTop hK hα₀ hα₁ hpd p.2.2).const_mul R)
  exact tendsto_nhds_unique (tendsto_poissonDpIter_optValue hW hK hR hlam hpd hβ hα₀ hα₁ x)
    ((funext fun n ↦ (poissonDpIter_eq hW hK hR.le hlam hpd hβ.le ν hα₀ hα₁ n x).symm) ▸ hrhs_lim)

private lemma truncPolicyValue_finiteFrench_eq_optimalFrench {W : Set Plane} (hW : IsCompact W)
    {K : ℝ} (hK : 0 < K) (R : ℝ) {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    (β : ℝ) (ν : Measure (Mark K)) [IsProbabilityMeasure ν] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ∀ (k m : ℕ), k < m → ∀ x : SimpleMarkedPattern W K,
      ennrealTruncPolicyValue (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α
          (finiteFrenchMarkovPolicy hW K α pd lam m).toRandPolicy k x =
        ennrealTruncPolicyValue (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α
          (optimalFrenchStationaryPolicy hW K α pd lam).toRandPolicy k x
  | 0, _, _, _ => by simp
  | _ + 1, 0, hkm, _ => absurd hkm (Nat.not_lt_zero _)
  | k + 1, m + 1, hkm, x => by
    have ih := truncPolicyValue_finiteFrench_eq_optimalFrench
      hW hK R hlam hpd β ν hα₀ hα₁ k m (Nat.lt_of_succ_lt_succ hkm)
    rw [ennrealTruncPolicyValue_succ _ (measurable_markReward hW R) hα₀ _ k x,
      ennrealTruncPolicyValue_succ _ (measurable_markReward hW R) hα₀ _ k x,
      MarkovPolicy.toRandPolicy_actKernel_apply, StationaryPolicy.toRandPolicy_actKernel_apply]
    simp_rw [MarkovPolicy.toRandPolicy_shift, finiteFrenchMarkovPolicy_shift,
      StationaryPolicy.toRandPolicy_shift, ih]
    rw [finiteFrenchMarkovPolicy_act, Nat.sub_zero,
      finiteFrenchThreshold_eq_optimalFrenchThreshold hK hlam hα₀ hα₁ hpd (by omega : 2 ≤ m + 1),
      optimalFrenchStationaryPolicy_act]

private lemma ennrealTruncPolicyValue_range_succ {W : Set Plane} (hW : IsCompact W)
    {K : ℝ} (hK : 0 < K) (R : ℝ) {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    (β : ℝ) (ν : Measure (Mark K)) [IsProbabilityMeasure ν] (α : ℝ)
    (ϕ : RandPolicy (SimpleMarkedPattern.actions hW)) (k : ℕ) (x : SimpleMarkedPattern W K) :
    ennrealTruncPolicyValue (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α ϕ (k + 1) x =
      ennrealTruncPolicyValue (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α ϕ k x +
        ∫⁻ ω, ennrealStepReward (markReward hW R) α k (ω k)
          ∂trajLaw (poissonBDGKernel hW hK hlam hpd β ν) ϕ x := by
  have hm : Measurable fun ω : ℕ → SimpleMarkedPattern W K × SimpleMarkedPattern W K ↦
      ennrealStepReward (markReward hW R) α k (ω k) := by
    rw [funext fun ω ↦ ennrealStepReward_def _ _ _ _]
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((measurable_markReward hW R).comp (measurable_pi_apply k)))
  rw [ennrealTruncPolicyValue_def, ennrealTruncPolicyValue_def]
  simp_rw [Finset.sum_range_succ]; exact lintegral_add_right _ hm

/-- Extended-nonnegative optimality of `optimalFrenchStationaryPolicy`. -/
theorem ennrealPolicyValue_optimalFrench_eq_ennrealOptValue {W : Set Plane} (hW : IsCompact W)
    {K : ℝ} (hK : 0 < K) {R : ℝ} (hR : 0 < R) {lam : ℝ} (hlam : 0 < lam)
    {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) {β : ℝ} (hβ : 0 < β)
    {ν : Measure (Mark K)} [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (x : SimpleMarkedPattern W K) :
    ennrealPolicyValue (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α
        (optimalFrenchStationaryPolicy hW K α pd lam).toRandPolicy x =
      ennrealOptValue (feasibleActions := SimpleMarkedPattern.actions hW)
        (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α x := by
  let trans := poissonBDGKernel hW hK hlam hpd β ν
  let πStar := optimalFrenchStationaryPolicy hW K α pd lam
  refine le_antisymm (ennrealPolicyValue_le_ennrealOptValue trans (markReward hW R) α
    πStar.toRandPolicy x) ?_
  rw [← iSup_ennrealDpIter_eq_ennrealOptValue (SimpleMarkedPattern.actions_nonempty hW) trans
    (measurable_markReward hW R) hα₀ (poissonGreedySelector hW hK R hlam hpd β ν α) x]
  have ht_zero : Tendsto
      (fun k : ℕ ↦ ENNReal.ofReal (stepBoundTerm K R pd β (volume.real W) α x.card k))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (hasSum_stepBoundTerm (K := K) (R := R) (β := β) (volW := volume.real W)
          hpd hα₀ hα₁ x.card).summable.tendsto_atTop_zero
  have hlim : Tendsto (fun k : ℕ ↦
      ennrealPolicyValue trans (markReward hW R) α πStar.toRandPolicy x +
        ENNReal.ofReal (stepBoundTerm K R pd β (volume.real W) α x.card k)) atTop
      (𝓝 (ennrealPolicyValue trans (markReward hW R) α πStar.toRandPolicy x)) := by
    simpa only [add_zero] using tendsto_const_nhds.add ht_zero
  refine iSup_le fun n ↦ ge_of_tendsto hlim ((eventually_ge_atTop n).mono fun k hnk ↦ ?_)
  let ϕk := (finiteFrenchMarkovPolicy hW K α pd lam (k + 1)).toRandPolicy
  calc ennrealDpIter (SimpleMarkedPattern.actions_nonempty hW) trans (markReward hW R) α n x
      ≤ ennrealDpIter (SimpleMarkedPattern.actions_nonempty hW) trans
          (markReward hW R) α (k + 1) x :=
        ennrealDpIter_mono (SimpleMarkedPattern.actions_nonempty hW) trans (markReward hW R) α
          (Nat.le_succ_of_le hnk) x
    _ = ennrealTruncPolicyValue trans (markReward hW R) α ϕk (k + 1) x :=
        (ennrealTruncPolicyValue_finiteFrenchMarkovPolicy hW hK hR hlam hpd hβ hα₀ hα₁ (k + 1)
          x).symm
    _ = ennrealTruncPolicyValue trans (markReward hW R) α πStar.toRandPolicy k x +
          ∫⁻ ω, ennrealStepReward (markReward hW R) α k (ω k) ∂trajLaw trans ϕk x := by
        rw [ennrealTruncPolicyValue_range_succ hW hK R hlam hpd β ν α ϕk k x,
          truncPolicyValue_finiteFrench_eq_optimalFrench hW hK R hlam hpd β ν hα₀ hα₁ k (k + 1)
            (Nat.lt_succ_self k) x]
    _ ≤ ennrealPolicyValue trans (markReward hW R) α πStar.toRandPolicy x +
          ENNReal.ofReal (stepBoundTerm K R pd β (volume.real W) α x.card k) :=
        add_le_add (ennrealTruncPolicyValue_le_ennrealPolicyValue trans (markReward hW R) α
          πStar.toRandPolicy k x)
          (lintegral_stepReward_poissonBDGKernel_le hW hK hR.le hlam hpd hβ.le ν hα₀ ϕk x k)

/-- Real-valued optimality of `optimalFrenchStationaryPolicy`. -/
theorem poissonPolicyValue_optimalFrench_eq_optValue {W : Set Plane} (hW : IsCompact W)
    {K : ℝ} (hK : 0 < K) {R : ℝ} (hR : 0 < R) {lam : ℝ} (hlam : 0 < lam)
    {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) {β : ℝ} (hβ : 0 < β)
    {ν : Measure (Mark K)} [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (x : SimpleMarkedPattern W K) :
    policyValue (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α
        (optimalFrenchStationaryPolicy hW K α pd lam).toRandPolicy x =
      optValue (feasibleActions := SimpleMarkedPattern.actions hW)
        (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α x := by
  rw [policyValue_def, optValue_def,
    ennrealPolicyValue_optimalFrench_eq_ennrealOptValue hW hK hR hlam hpd hβ hα₀ hα₁ x]

/-- Combined closed-form optimal value formula and optimality of stationary French thinning
(`0 ≤ α < 1`). -/
theorem poissonTheoremOne {W : Set Plane} (hW : IsCompact W) {K : ℝ} (hK : 0 < K)
    {R : ℝ} (hR : 0 < R) {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    {β : ℝ} (hβ : 0 < β) {ν : Measure (Mark K)} [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (x : SimpleMarkedPattern W K) :
    optValue (feasibleActions := SimpleMarkedPattern.actions hW)
        (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α x =
      R * β * volume.real W *
          (∑' k : ℕ, α ^ (k + 1) * ∫ m : Mark K, optimalPointFactor K α pd lam (m : ℝ) ∂ν) +
        R * ∑ p ∈ x.toFinset hW, optimalPointFactor K α pd lam (p.2 : ℝ) ∧
    policyValue (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α
        (optimalFrenchStationaryPolicy hW K α pd lam).toRandPolicy x =
      optValue (feasibleActions := SimpleMarkedPattern.actions hW)
        (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α x :=
  ⟨poissonOptValue_eq hW hK hR hlam hpd hβ hα₀ hα₁ x,
   poissonPolicyValue_optimalFrench_eq_optValue hW hK hR hlam hpd hβ hα₀ hα₁ x⟩

/-! ### 6. Divergence at `α = 1` and concrete non-degenerate intended-domain witness -/

private lemma lintegral_empty_markReward_poissonBDGKernel {W : Set Plane} (hW : IsCompact W)
    {K : ℝ} (hK : 0 < K) {R : ℝ} (hR : 0 ≤ R) {lam : ℝ} (hlam : 0 < lam)
    {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1) {β : ℝ} (hβ : 0 ≤ β)
    (ν : Measure (Mark K)) [IsProbabilityMeasure ν] (z : SimpleMarkedPattern W K) :
    ∫⁻ x₁, ENNReal.ofReal (markReward hW R x₁ SimpleMarkedPattern.empty)
      ∂poissonBDGKernel hW hK hlam hpd β ν (z, SimpleMarkedPattern.empty) =
      ENNReal.ofReal (R * β * volume.real W * ∫ m : Mark K, (m : ℝ) ∂ν) := by
  have hpair := integral_sum_poissonBDGKernel hW hK hlam hpd hβ ν le_rfl hR
    measurable_subtype_coe (fun m ↦ m.2.1) (fun m ↦ m.2.2) z SimpleMarkedPattern.empty
  have hpt : ∀ x₁ : SimpleMarkedPattern W K, (0 : ℝ) + R * ∑ p ∈ x₁.toFinset hW, (p.2 : ℝ) =
      markReward hW R x₁ SimpleMarkedPattern.empty := fun x₁ ↦ by
    rw [zero_add, markReward_empty_right]
  rw [← ofReal_integral_eq_lintegral_ofReal (hpair.1.congr (Eventually.of_forall hpt))
    (Eventually.of_forall fun x₁ ↦ markReward_nonneg hW hR x₁ _),
    ← integral_congr_ae (Eventually.of_forall hpt), hpair.2]
  simp [SimpleMarkedPattern.toFinset_empty]

private lemma ennrealDpIter_ge_add_mul {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    {feasibleActions : X → Finset A} (h_ne : ∀ z, (feasibleActions z).Nonempty)
    (trans : Kernel (X × A) X) [IsMarkovKernel trans]
    {reward : X → A → ℝ} (hr : Measurable (Function.uncurry reward))
    (a₀ : A) (ha₀ : ∀ z, a₀ ∈ feasibleActions z) (c : ℝ≥0∞)
    (hc : ∀ z, ∫⁻ x₁, ENNReal.ofReal (reward x₁ a₀) ∂trans (z, a₀) = c) :
    ∀ (k : ℕ) (z : X), ENNReal.ofReal (reward z a₀) + (k : ℝ≥0∞) * c ≤
      ennrealDpIter h_ne trans reward 1 (k + 1) z
  | 0, z => by
    rw [Nat.cast_zero, zero_mul, add_zero, ennrealDpIter_succ]
    exact le_self_add.trans (le_ennrealBellmanOp h_ne trans reward 1 _ (ha₀ z))
  | k + 1, z => by
    have ih := ennrealDpIter_ge_add_mul h_ne trans hr a₀ ha₀ c hc k
    rw [ennrealDpIter_succ]
    refine (le_ennrealBellmanOp h_ne trans reward 1 _ (ha₀ z)).trans' ?_
    rw [ENNReal.ofReal_one, one_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm ((k : ℝ≥0∞) * c) c]
    exact add_le_add le_rfl ((lintegral_mono (μ := trans (z, a₀)) (ih ·)).trans_eq' (by
      rw [lintegral_add_right _ measurable_const, hc z, lintegral_const, measure_univ, mul_one]))

/-- At `α = 1`, when `0 < volume W` and `0 < ∫ m : Mark K, (m : ℝ) ∂ν`, `ennrealOptValue` is `⊤`. -/
theorem poissonEnnrealOptValue_one_eq_top {W : Set Plane} (hW : IsCompact W)
    (hvol : 0 < volume W) {K : ℝ} (hK : 0 < K) {R : ℝ} (hR : 0 < R)
    {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    {β : ℝ} (hβ : 0 < β) {ν : Measure (Mark K)} [IsProbabilityMeasure ν]
    (hν : 0 < ∫ m : Mark K, (m : ℝ) ∂ν) (x : SimpleMarkedPattern W K) :
    ennrealOptValue (feasibleActions := SimpleMarkedPattern.actions hW)
      (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) 1 x = ⊤ := by
  have hc_pos : 0 < R * β * volume.real W * ∫ m : Mark K, (m : ℝ) ∂ν :=
    mul_pos (mul_pos (mul_pos hR hβ) (ENNReal.toReal_pos hvol.ne' hW.measure_lt_top.ne)) hν
  by_contra hne_top
  obtain ⟨k, hk⟩ := exists_nat_gt
    ((ennrealOptValue (feasibleActions := SimpleMarkedPattern.actions hW)
      (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) 1 x).toReal /
        (R * β * volume.real W * ∫ m : Mark K, (m : ℝ) ∂ν))
  have hkc_le : (k : ℝ≥0∞) * ENNReal.ofReal (R * β * volume.real W * ∫ m : Mark K, (m : ℝ) ∂ν) ≤
      ennrealOptValue (feasibleActions := SimpleMarkedPattern.actions hW)
        (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) 1 x := by
    rw [← iSup_ennrealDpIter_eq_ennrealOptValue (SimpleMarkedPattern.actions_nonempty hW)
      (poissonBDGKernel hW hK hlam hpd β ν) (measurable_markReward hW R) zero_le_one
      (poissonGreedySelector hW hK R hlam hpd β ν 1) x]
    exact (le_add_self.trans (ennrealDpIter_ge_add_mul (SimpleMarkedPattern.actions_nonempty hW)
      (poissonBDGKernel hW hK hlam hpd β ν) (measurable_markReward hW R) SimpleMarkedPattern.empty
      (SimpleMarkedPattern.empty_mem_actions hW) _
      (lintegral_empty_markReward_poissonBDGKernel hW hK hR.le hlam hpd hβ.le ν) k x)).trans
      (le_iSup (fun n ↦ ennrealDpIter (SimpleMarkedPattern.actions_nonempty hW)
        (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) 1 n x) (k + 1))
  have h1 := ENNReal.toReal_mono hne_top hkc_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hc_pos.le] at h1
  exact not_lt_of_ge h1 ((div_lt_iff₀ hc_pos).mp hk)

/-- Necessity of `0 < volume W` in `poissonEnnrealOptValue_one_eq_top`: when `volume W = 0`,
the optimal `1`-discounted value from the empty configuration is `0 ≠ ⊤`. -/
theorem poissonEnnrealOptValue_one_empty_eq_zero_of_volume_zero {W : Set Plane}
    (hW : IsCompact W) (hvol0 : volume W = 0) {K : ℝ} (hK : 0 < K) {R : ℝ} (hR : 0 ≤ R)
    {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    {β : ℝ} (hβ : 0 ≤ β) (ν : Measure (Mark K)) [IsProbabilityMeasure ν] :
    ennrealOptValue (feasibleActions := SimpleMarkedPattern.actions hW)
      (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) 1
      SimpleMarkedPattern.empty = 0 := by
  refine le_antisymm (iSup_le fun ϕ ↦ ?_) zero_le
  rw [ennrealPolicyValue_eq_tsum_lintegral _ (measurable_markReward hW R) 1 ϕ]
  refine le_of_eq (tsum_eq_zero_iff.mpr fun i ↦ le_antisymm ?_ zero_le)
  have hcard : ∫⁻ ω, ((ω i).1.card : ℝ≥0∞)
      ∂trajLaw (poissonBDGKernel hW hK hlam hpd β ν) ϕ SimpleMarkedPattern.empty = 0 := by
    have hle := lintegral_card_trajLaw_poissonBDGKernel_le hW hK hlam hpd hβ ν ϕ
      SimpleMarkedPattern.empty i
    rw [SimpleMarkedPattern.card_empty, Nat.cast_zero, zero_mul, zero_add,
      Measure.real_def, hvol0, ENNReal.toReal_zero, mul_zero, zero_mul, ENNReal.ofReal_zero] at hle
    exact le_antisymm hle zero_le
  have hpt : ∀ ω : ℕ → SimpleMarkedPattern W K × SimpleMarkedPattern W K,
      ennrealStepReward (markReward hW R) 1 i (ω i) ≤
        ENNReal.ofReal (R * K) * ((ω i).1.card : ℝ≥0∞) := fun ω ↦ by
    rw [ennrealStepReward_def, one_pow, one_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (mul_nonneg hR hK.le)]
    exact ENNReal.ofReal_le_ofReal (markReward_le_mul_card hW hR (ω i).1 (ω i).2)
  have hcm : Measurable fun ω : ℕ → SimpleMarkedPattern W K × SimpleMarkedPattern W K ↦
      ((ω i).1.card : ℝ≥0∞) :=
    ((Measurable.of_discrete (f := Nat.cast)).comp SimpleMarkedPattern.measurable_card).comp
      (measurable_fst.comp (measurable_pi_apply i))
  exact (lintegral_mono hpt).trans_eq (by rw [lintegral_const_mul _ hcm, hcard, mul_zero])

/-- Necessity of `0 < ∫ m : Mark K, (m : ℝ) ∂ν` in `poissonEnnrealOptValue_one_eq_top`: when
`ν = Measure.dirac ⟨0, le_rfl, hK.le⟩` (so `∫ m : Mark K, (m : ℝ) ∂ν = 0`), the optimal
`1`-discounted value from the empty configuration is `0 ≠ ⊤`. -/
theorem poissonEnnrealOptValue_one_empty_eq_zero_of_dirac_zero {W : Set Plane}
    (hW : IsCompact W) {K : ℝ} (hK : 0 < K) (R : ℝ)
    {lam : ℝ} (hlam : 0 < lam) {pd : ℝ} (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
    (β : ℝ) :
    ennrealOptValue (feasibleActions := SimpleMarkedPattern.actions hW)
      (poissonBDGKernel hW hK hlam hpd β (Measure.dirac ⟨0, le_rfl, hK.le⟩))
      (markReward hW R) 1 SimpleMarkedPattern.empty = 0 := by
  let ν : Measure (Mark K) := Measure.dirac ⟨0, le_rfl, hK.le⟩
  let u : SimpleMarkedPattern W K → ℝ≥0∞ :=
    fun y ↦ ⊤ * ENNReal.ofReal (markReward hW 1 y SimpleMarkedPattern.empty)
  have hm1 : Measurable fun y : SimpleMarkedPattern W K ↦
      markReward hW 1 y SimpleMarkedPattern.empty :=
    (measurable_markReward hW 1).of_uncurry_right (y := SimpleMarkedPattern.empty)
  have hu_meas : Measurable u := measurable_const.mul (ENNReal.measurable_ofReal.comp hm1)
  have hu_eq_top : ∀ {y : SimpleMarkedPattern W K},
      markReward hW 1 y SimpleMarkedPattern.empty ≠ 0 → u y = ⊤ := fun hy ↦
    ENNReal.top_mul (ENNReal.ofReal_pos.mpr
      (lt_of_le_of_ne (markReward_nonneg hW zero_le_one _ _) hy.symm)).ne'
  have hker : ∀ y a, a ∈ y.actions hW →
      ∫⁻ x', u x' ∂poissonBDGKernel hW hK hlam hpd β ν (y, a) ≤ u y := by
    intro y a ha
    by_cases hy : markReward hW 1 y SimpleMarkedPattern.empty = 0
    · have ha_sub : a.toFinset hW ⊆ y.toFinset hW := fun p hp ↦
        (SimpleMarkedPattern.mem_toFinset hW y).mpr
          ((SimpleMarkedPattern.mem_actions_iff hW).mp ha
            ((SimpleMarkedPattern.mem_toFinset hW a).mp hp))
      have hy_zero : ∀ p ∈ y.toFinset hW, (p.2 : ℝ) = 0 := by
        rw [markReward_empty_right, one_mul] at hy
        exact fun p hp ↦ (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ q.2.2.1).mp hy p hp
      have hφ_meas : Measurable fun p : Plane × Mark K ↦ ENNReal.ofReal (p.2 : ℝ) :=
        ENNReal.measurable_ofReal.comp (measurable_subtype_coe.comp measurable_snd)
      have hsum_int :
          ∫⁻ x', (∑ p ∈ x'.toFinset hW, ENNReal.ofReal (p.2 : ℝ))
            ∂poissonBDGKernel hW hK hlam hpd β ν (y, a) = 0 := by
        rw [lintegral_sum_poissonBDGKernel hW hK hlam hpd β ν y a hφ_meas]
        have ha_sum : (∑ p ∈ a.toFinset hW,
            ENNReal.ofReal (logisticMarkMap K hK lam hlam.le p.2 : ℝ)) = 0 :=
          Finset.sum_eq_zero fun p hp ↦ by
            have hp0 : (p.2 : ℝ) = 0 := hy_zero p (ha_sub hp)
            simp [coe_logisticMarkMap, hp0]
        have hprod : ∫⁻ p : Plane × Mark K, ENNReal.ofReal (p.2 : ℝ)
            ∂((volume.restrict W).prod ν) = 0 := by
          rw [MeasureTheory.lintegral_prod _ hφ_meas.aemeasurable]
          simp [ν]
        rw [ha_sum, hprod, mul_zero, mul_zero, add_zero]
      have hsum_meas : Measurable fun x' : SimpleMarkedPattern W K ↦
          ∑ p ∈ x'.toFinset hW, ENNReal.ofReal (p.2 : ℝ) := by
        have h1 : ∀ x' : SimpleMarkedPattern W K,
            (∑ p ∈ x'.toFinset hW, ENNReal.ofReal (p.2 : ℝ)) =
              ENNReal.ofReal (markReward hW 1 x' SimpleMarkedPattern.empty) := fun x' ↦ by
          rw [markReward_empty_right, one_mul, ENNReal.ofReal_sum_of_nonneg fun q _ ↦ q.2.2.1]
        simp_rw [h1]
        exact ENNReal.measurable_ofReal.comp hm1
      have hae : (fun x' ↦ u x') =ᵐ[poissonBDGKernel hW hK hlam hpd β ν (y, a)]
          fun _ ↦ (0 : ℝ≥0∞) := by
        filter_upwards [(lintegral_eq_zero_iff hsum_meas).mp hsum_int] with x' hx'
        have hmr : markReward hW 1 x' SimpleMarkedPattern.empty = 0 := by
          rw [markReward_empty_right, one_mul]
          exact Finset.sum_eq_zero fun p hp ↦
            (ENNReal.ofReal_eq_zero.mp (Finset.sum_eq_zero_iff.mp hx' p hp)).antisymm p.2.2.1
        dsimp only [u]; rw [hmr, ENNReal.ofReal_zero, mul_zero]
      rw [lintegral_congr_ae hae]; simp
    · rw [hu_eq_top hy]; exact le_top
  have hu_traj : ∀ (ϕ : RandPolicy (SimpleMarkedPattern.actions hW)) (i : ℕ),
      ∫⁻ ω, u (ω i).1 ∂trajLaw (poissonBDGKernel hW hK hlam hpd β ν) ϕ
        SimpleMarkedPattern.empty = 0 := by
    intro ϕ i
    induction i with
    | zero =>
      rw [lintegral_trajLaw_zero _ ϕ SimpleMarkedPattern.empty
        (f := fun xa ↦ u xa.1) (hu_meas.comp measurable_fst)]
      simp [u]
    | succ i ih =>
      rw [lintegral_trajLaw_succ_fst _ ϕ SimpleMarkedPattern.empty i hu_meas]
      refine le_antisymm ?_ zero_le
      exact (lintegral_trajLaw_le_of_feasible _ ϕ SimpleMarkedPattern.empty
        hu_meas.lintegral_kernel hu_meas (fun y a ha ↦ hker y a ha) i).trans_eq ih
  refine le_antisymm (iSup_le fun ϕ ↦ ?_) zero_le
  rw [ennrealPolicyValue_eq_tsum_lintegral _ (measurable_markReward hW R) 1 ϕ]
  refine le_of_eq (tsum_eq_zero_iff.mpr fun i ↦ le_antisymm ?_ zero_le)
  have hstep_le : ∀ ω : ℕ → SimpleMarkedPattern W K × SimpleMarkedPattern W K,
      ennrealStepReward (markReward hW R) 1 i (ω i) ≤ u (ω i).1 := fun ω ↦ by
    by_cases hy : markReward hW 1 (ω i).1 SimpleMarkedPattern.empty = 0
    · have hy_zero : ∀ p ∈ (ω i).1.toFinset hW, (p.2 : ℝ) = 0 := by
        rw [markReward_empty_right, one_mul] at hy
        exact fun p hp ↦ (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ q.2.2.1).mp hy p hp
      have hrew : markReward hW R (ω i).1 (ω i).2 = 0 := by
        rw [markReward_def]
        have : (∑ p ∈ (ω i).1.toFinset hW \ (ω i).2.toFinset hW, (p.2 : ℝ)) = 0 :=
          Finset.sum_eq_zero fun p hp ↦ hy_zero p (Finset.sdiff_subset hp)
        rw [this, mul_zero]
      simp [ennrealStepReward_def, hrew]
    · rw [hu_eq_top hy]; exact le_top
  exact (lintegral_mono hstep_le).trans_eq (hu_traj ϕ i)

/-- Concrete non-degenerate intended-domain witness on `W = [0, 5]²` with uniform mark law `ν` on
`Mark 1`. -/
theorem exists_poissonOptimal_intended_domain :
    ∃ (W : Set Plane) (hW : IsCompact W) (K R lam pd β α : ℝ)
      (hK : 0 < K) (_ : 0 < R) (hlam : 0 < lam) (hpd : pd ∈ Set.Ioo (0 : ℝ) 1)
      (_ : 0 < β) (_ : 0 ≤ α) (_ : α < 1)
      (ν : Measure (Mark K)) (_ : IsProbabilityMeasure ν) (_ : NullSingletonClass ν),
      0 < volume W ∧ 0 < ∫ m : Mark K, (m : ℝ) ∂ν ∧
      0 < optimalFrenchThreshold K α pd lam ∧ optimalFrenchThreshold K α pd lam < K ∧
      (∀ x : SimpleMarkedPattern W K,
        0 < optValue (feasibleActions := SimpleMarkedPattern.actions hW)
          (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) α x) ∧
      (∀ x : SimpleMarkedPattern W K,
        ennrealOptValue (feasibleActions := SimpleMarkedPattern.actions hW)
          (poissonBDGKernel hW hK hlam hpd β ν) (markReward hW R) 1 x = ⊤) := by
  let W : Set Plane := {w | ∀ i, w i ∈ Set.Icc (0 : ℝ) 5}
  have hW : IsCompact W := by
    rw [show W = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
        (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 5) from Set.ext fun w ↦
      ⟨fun hw ↦ ⟨w.ofLp, fun i _ ↦ hw i, rfl⟩, fun ⟨f, hf, hfw⟩ i ↦ hfw ▸ hf i trivial⟩]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
  have hvol : 0 < volume W := by
    let c : Plane := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
    refine (Metric.isOpen_ball.measure_pos volume
      ((Metric.nonempty_ball (x := c)).mpr (by norm_num : (0 : ℝ) < 1 / 2))).trans_le
      (measure_mono fun w hw i ↦ ?_)
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hi : |w i - 1| ≤ ‖w - c‖ := by
      simpa [c, Real.norm_eq_abs] using PiLp.norm_apply_le (w - c) i
    have habs := abs_lt.mp (hi.trans_lt hw); exact ⟨by linarith, by linarith⟩
  let emb := MeasurableEmbedding.subtype_coe (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))
  let ν : Measure (Mark 1) := volume.comap (Subtype.val : Mark 1 → ℝ)
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [emb.comap_apply, Subtype.coe_image_univ, Real.volume_Icc]; norm_num⟩
  have hν_null : NullSingletonClass ν :=
    ⟨fun m ↦ by rw [emb.comap_apply, image_singleton, measure_singleton]⟩
  have hint_m : Integrable (fun m : Mark 1 ↦ (m : ℝ)) ν :=
    (integrable_const (1 : ℝ)).mono' measurable_subtype_coe.aestronglyMeasurable
      (Eventually.of_forall fun m ↦ by rw [Real.norm_eq_abs, abs_of_nonneg m.2.1]; exact m.2.2)
  have hν_mean : 0 < ∫ m : Mark 1, (m : ℝ) ∂ν := by
    let A : Set (Mark 1) := {m | (1 / 2 : ℝ) ≤ (m : ℝ)}
    have hAm : MeasurableSet A := measurableSet_le measurable_const measurable_subtype_coe
    have hνA : ν A = ENNReal.ofReal (1 / 2) := by
      rw [emb.comap_apply, show Subtype.val '' A = Set.Icc (1 / 2 : ℝ) 1 from Set.ext fun r ↦
        ⟨fun ⟨x, hxh, hxr⟩ ↦ ⟨hxr ▸ hxh, hxr ▸ x.2.2⟩,
         fun ⟨hrh, hr1⟩ ↦ ⟨⟨r, ⟨by linarith, hr1⟩⟩, hrh, rfl⟩⟩, Real.volume_Icc]; norm_num
    exact ENNReal.ofReal_pos.mp ((ofReal_integral_eq_lintegral_ofReal hint_m
      (Eventually.of_forall fun m ↦ m.2.1)).symm ▸
      ((by positivity : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2)).trans_le
        ((by rw [setLIntegral_const, hνA] : _ = ∫⁻ _m in A, ENNReal.ofReal (1 / 2) ∂ν).le.trans
          ((setLIntegral_mono' hAm fun m hm ↦ ENNReal.ofReal_le_ofReal hm).trans
            (lintegral_mono' Measure.restrict_le_self le_rfl)))))
  have hK : (0 : ℝ) < 1 := zero_lt_one
  have hlam : (0 : ℝ) < 2 := by norm_num
  have hpd : (1 / 20 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hα₀ : (0 : ℝ) ≤ 9 / 10 := by norm_num
  have hα₁ : (9 / 10 : ℝ) < 1 := by norm_num
  have hd_pos : 0 < optimalFrenchThreshold 1 (9 / 10) (1 / 20) 2 := by
    rw [optimalFrenchThreshold_eq_max_zero_step_one hK hlam hα₀ hα₁ hpd]
    refine lt_of_lt_of_le ?_ (le_max_right 0 _)
    rw [logisticThresholdTerm_def]
    simp only [Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, neg_mul, one_mul, pow_one]
    have hexp : Real.exp (-2) ≤ 1 / 3 := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos 2) (by norm_num)]
      linarith [Real.add_one_le_exp 2]
    exact mul_pos (div_pos zero_lt_one (by linarith)) (by linarith)
  refine ⟨W, hW, 1, 1, 2, 1 / 20, 1, 9 / 10, hK, zero_lt_one, hlam, hpd, zero_lt_one, hα₀, hα₁,
    ν, hν_prob, hν_null, hvol, hν_mean, hd_pos,
    (optimalFrenchThreshold_mem_Ico hK hlam hα₀ hα₁ hpd).2, fun x ↦ ?_,
    fun x ↦ poissonEnnrealOptValue_one_eq_top hW hvol hK zero_lt_one hlam hpd
      zero_lt_one hν_mean x⟩
  rw [poissonOptValue_eq hW hK zero_lt_one hlam hpd zero_lt_one hα₀ hα₁ x]
  have hs_ge : ∀ m : Mark 1, (m : ℝ) ≤ optimalPointFactor 1 (9 / 10) (1 / 20) 2 (m : ℝ) :=
    fun m ↦ (show (m : ℝ) ≤ finitePointFactor 1 (9 / 10) (1 / 20) 2 1 (m : ℝ) by
      rw [← max_mark_mul_finitePointFactor_eq_succ hK hα₀ hpd 0 m.2]; exact le_max_left _ _).trans
      (ge_of_tendsto (tendsto_finitePointFactor_atTop hK hα₀ hα₁ hpd m.2)
        ((eventually_ge_atTop 1).mono fun n hn ↦
          monotone_finitePointFactor hK (9 / 10) (1 / 20) 2 m.2 hn))
  have hs_int : Integrable (fun m : Mark 1 ↦ optimalPointFactor 1 (9 / 10) (1 / 20) 2 (m : ℝ)) ν :=
    (integrable_const (1 : ℝ)).mono'
      ((measurable_optimalPointFactor 1 (9 / 10) (1 / 20) 2).comp
        measurable_subtype_coe).aestronglyMeasurable
      (Eventually.of_forall fun m ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (optimalPointFactor_mem_Icc hK hα₀ hα₁ hpd m.2).1]
        exact (optimalPointFactor_mem_Icc hK hα₀ hα₁ hpd m.2).2)
  have hI_pos : 0 < ∫ m : Mark 1, optimalPointFactor 1 (9 / 10) (1 / 20) 2 (m : ℝ) ∂ν :=
    hν_mean.trans_le (integral_mono hint_m hs_int hs_ge)
  have hsum_α : Summable fun k : ℕ ↦
      (9 / 10 : ℝ) ^ (k + 1) * ∫ m : Mark 1, optimalPointFactor 1 (9 / 10) (1 / 20) 2 (m : ℝ) ∂ν :=
    (((summable_geometric_of_lt_one hα₀ hα₁).mul_left (9 / 10)).mul_right _).congr
      fun k ↦ by rw [pow_succ']
  have htsum_pos : 0 < ∑' k : ℕ,
      (9 / 10 : ℝ) ^ (k + 1) * ∫ m : Mark 1, optimalPointFactor 1 (9 / 10) (1 / 20) 2 (m : ℝ) ∂ν :=
    lt_of_lt_of_le (by positivity : 0 < (9 / 10 : ℝ) ^ (0 + 1) * _)
      (hsum_α.le_tsum 0 fun _ _ ↦ mul_nonneg (pow_nonneg hα₀ _) hI_pos.le)
  exact add_pos_of_pos_of_nonneg
    (mul_pos (mul_pos (mul_pos zero_lt_one zero_lt_one)
      (ENNReal.toReal_pos hvol.ne' hW.measure_lt_top.ne)) htsum_pos)
    (mul_nonneg zero_le_one
      (Finset.sum_nonneg fun p _ ↦ (optimalPointFactor_mem_Icc hK hα₀ hα₁ hpd p.2.2).1))

end Papers.arxiv_2309_03752
