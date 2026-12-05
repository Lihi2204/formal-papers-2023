module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Budhiraja, Adam Waterbury, Pavlos
   Zoubouloglou, "Large deviations for empirical measures of self-interacting Markov chains",
   arXiv:2304.01384, https://arxiv.org/abs/2304.01384, DOI:
   https://doi.org/10.1016/j.spa.2025.104640. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.LaplacePrinciple
public import Papers.arxiv_2304_01384.RateFunction

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Stochastic Control Representation for Self-Interacting Markov Chains

This module formalizes the controlled Markov chain framework and Dupuis–Ellis discrete-time
variational representation from Section 3 (*A Stochastic Control Representation*) of Amarjit
Budhiraja, Adam Waterbury, and Pavlos Zoubouloglou, *Large deviations for empirical measures of
self-interacting Markov chains* (`arXiv:2304.01384`). All results hold under standard Lean axioms.

## Main declarations and source correspondence

- `main.tex`, Section 3 (`\label{sec:controlproc}`,
  lines 438–496):
  `unitCoord`, `UnitCoordSpace`, `unitCoordHomeomorph`, `unitCoordKernel`, `unitCoordOperator`,
  `probVec_empiricalMeasure_succ`, `pairEmpiricalMeasure`, `probVec_pairEmpiricalMeasure_succ`,
  `comap_empiricalMeasure_prefix_eq`, `IsFiltrationControlledChain`, `IsAdaptedControlledChain`,
  `IsSupportAdmissibleControl`, `FeedbackPolicy`, `IsSupportFeedbackPolicy`,
  `feedbackCanonicalLaw`, `isAdaptedControlledChain_feedbackCanonicalLaw`.
- Finite-state Gibbs duality and Dupuis–Ellis discrete-time variational representation
  `\eqref{eq:varrep}` (lines 533–540):
  `prodProb`, `klDiv_prodProb_diracProba_semiDirectProb`, `gibbsTiltedProb`,
  `neg_mul_log_sum_exp_eq_gibbsTiltedProb`, `neg_mul_log_sum_exp_le_add_klDiv`, `bellmanIter`,
  `optimalFeedbackPolicy`, `scaledNegLogLaplace_le_of_isAdaptedControlledChain`,
  `scaledNegLogLaplace_eq_of_optimalFeedbackPolicy`,
  `scaledNegLogLaplace_eq_iInf_feedbackPolicy`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01384

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped BoundedContinuousFunction ENNReal NNReal

/-! ### 1. Unit Coordinate Space $\mathcal{V}^d$ and Empirical Measure Recursions -/

section UnitCoordAndRecursions

/-- Unit coordinate vector $e_x \in \mathbb{R}^S$ taking value $1$ at $x$ and $0$ elsewhere. -/
noncomputable def unitCoord {S : Type*} (x : S) : S → ℝ :=
  @Pi.single S (fun _ ↦ ℝ) _ (Classical.decEq S) x 1

@[simp] theorem unitCoord_apply {S : Type*} (x y : S) :
    unitCoord x y = ({x} : Set S).indicator 1 y := by
  classical
  by_cases hxy : y = x
  · subst hxy; simp [unitCoord]
  · simp [unitCoord, hxy]

theorem unitCoord_self {S : Type*} (x : S) : unitCoord x x = 1 := by simp

theorem unitCoord_of_ne {S : Type*} {x y : S} (h : y ≠ x) : unitCoord x y = 0 := by simp [h]

theorem unitCoord_injective {S : Type*} : Function.Injective (unitCoord (S := S)) := fun x y h ↦ by
  by_contra hne
  have h1 : unitCoord x x = unitCoord y x := congrFun h x
  rw [unitCoord_self, unitCoord_of_ne hne] at h1
  exact one_ne_zero h1

@[simp] theorem probVec_diracProba {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (x : S) : probVec (diracProba x) = unitCoord x := by ext y; simp

/-- Unit coordinate state space $\mathcal{V}^d = \{e_x : x \in S\} \subseteq \mathbb{R}^S$. -/
noncomputable def UnitCoordSpace (S : Type*) : Set (S → ℝ) := Set.range (unitCoord (S := S))

/-- Canonical bijection between $S$ and the unit coordinate space $\mathcal{V}^d$. -/
noncomputable def unitCoordEquiv (S : Type*) : S ≃ UnitCoordSpace S :=
  Equiv.ofInjective (unitCoord (S := S)) unitCoord_injective

/-- Homeomorphism between a finite discrete state space $S$ and $\mathcal{V}^d$. -/
noncomputable def unitCoordHomeomorph (S : Type*) [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] : S ≃ₜ UnitCoordSpace S where
  toEquiv := unitCoordEquiv S
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := by
    have : Finite (UnitCoordSpace S) := Set.finite_range _
    have : DiscreteTopology (UnitCoordSpace S) := Finite.instDiscreteTopology
    exact continuous_of_discreteTopology

/-- Transition kernel $K^{\mathcal{V}}$ on $\mathcal{V}^d$ associated with $K$ via
$K^{\mathcal{V}}_{e_x, e_y} = K_{x, y}$. -/
noncomputable def unitCoordKernel {S : Type*} (K : Matrix S S ℝ) :
    Matrix (UnitCoordSpace S) (UnitCoordSpace S) ℝ :=
  Matrix.of fun u v ↦ K ((unitCoordEquiv S).symm u) ((unitCoordEquiv S).symm v)

@[simp] theorem unitCoordKernel_apply {S : Type*} (K : Matrix S S ℝ) (x y : S) :
    unitCoordKernel K (unitCoordEquiv S x) (unitCoordEquiv S y) = K x y := by simp [unitCoordKernel]

/-- Transition operator $G^{\mathcal{V}} : \mathcal{P}(S) \to \mathbb{R}^{\mathcal{V}^d \times
\mathcal{V}^d}$ associated with $G$ via $G^{\mathcal{V}}(m)_{e_x, e_y} = G(m)_{x, y}$. -/
noncomputable def unitCoordOperator {S : Type*} [MeasurableSpace S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (m : ProbabilityMeasure S) :
    Matrix (UnitCoordSpace S) (UnitCoordSpace S) ℝ := unitCoordKernel (G m)

@[simp] theorem unitCoordOperator_apply {S : Type*} [MeasurableSpace S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (m : ProbabilityMeasure S) (x y : S) :
    unitCoordOperator G m (unitCoordEquiv S x) (unitCoordEquiv S y) = G m x y := by
  simp [unitCoordOperator]

/-- One-step recursion $L^{k+2} = L^{k+1} + (k + 2)^{-1}(e_{x_{k+1}} - L^{k+1})$ for the
coordinate vector of `empiricalMeasure`. -/
theorem probVec_empiricalMeasure_succ {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (ω : ℕ → S) (k : ℕ) :
    probVec (empiricalMeasure ω (k + 1)) =
      probVec (empiricalMeasure ω k) +
        ((k : ℝ) + 2)⁻¹ • (unitCoord (ω (k + 1)) - probVec (empiricalMeasure ω k)) := by
  ext x
  simp only [probVec_apply, probMass_empiricalMeasure, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, unitCoord_apply, Finset.sum_range_succ]
  rw [show ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 by push_cast; ring,
    show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  by_cases hx : ω (k + 1) = x
  · subst hx; simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply]
    field_simp [hk1, hk2]; ring
  · have hne : x ≠ ω (k + 1) := Ne.symm hx
    simp only [Set.mem_singleton_iff, hx, hne, not_false_eq_true, Set.indicator_of_notMem]
    field_simp [hk1, hk2]; ring

/-- One-step $\ell^1$ increment bound $\|L^{k+2} - L^{k+1}\| \le 2 / (k + 2)$. -/
theorem l1Dist_empiricalMeasure_succ_le {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (ω : ℕ → S) (k : ℕ) :
    l1Dist (empiricalMeasure ω (k + 1)) (empiricalMeasure ω k) ≤ 2 / ((k : ℝ) + 2) := by
  rw [l1Dist_def, probVec_empiricalMeasure_succ, add_sub_cancel_left, l1Norm_smul,
    abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 2)⁻¹), ← probVec_diracProba]
  calc ((k : ℝ) + 2)⁻¹ * l1Dist (diracProba (ω (k + 1))) (empiricalMeasure ω k)
      ≤ ((k : ℝ) + 2)⁻¹ * 2 := mul_le_mul_of_nonneg_left (l1Dist_le_two _ _) (by positivity)
    _ = 2 / ((k : ℝ) + 2) := by ring

/-- Pair empirical measure $\bar{\mathcal{T}}^{k+1} = (k + 1)^{-1} \sum_{i=0}^k
\delta_{(\omega_i, \omega_{i+1})}$ on $S \times S$. -/
noncomputable def pairEmpiricalMeasure {S : Type*} [MeasurableSpace S] (ω : ℕ → S) (k : ℕ) :
    ProbabilityMeasure (S × S) := empiricalMeasure (fun i ↦ (ω i, ω (i + 1))) k

theorem pairEmpiricalMeasure_def {S : Type*} [MeasurableSpace S] (ω : ℕ → S) (k : ℕ) :
    pairEmpiricalMeasure ω k = empiricalMeasure (fun i ↦ (ω i, ω (i + 1))) k := rfl

@[simp] theorem pairEmpiricalMeasure_zero {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (ω : ℕ → S) :
    pairEmpiricalMeasure ω 0 = diracProba (ω 0, ω 1) := by
  apply ProbabilityMeasure.toMeasure_injective
  ext A hA; simp [pairEmpiricalMeasure, empiricalMeasure_toMeasure]

/-- One-step recursion $\bar{\mathcal{T}}^{k+2} = \bar{\mathcal{T}}^{k+1} +
(k + 2)^{-1}(\delta_{(\omega_{k+1}, \omega_{k+2})} - \bar{\mathcal{T}}^{k+1})$. -/
theorem probVec_pairEmpiricalMeasure_succ {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (ω : ℕ → S) (k : ℕ) :
    probVec (pairEmpiricalMeasure ω (k + 1)) =
      probVec (pairEmpiricalMeasure ω k) +
        ((k : ℝ) + 2)⁻¹ •
          (unitCoord (ω (k + 1), ω (k + 2)) - probVec (pairEmpiricalMeasure ω k)) :=
  probVec_empiricalMeasure_succ (fun i ↦ (ω i, ω (i + 1))) k

/-- One-step $\ell^1$ increment bound $\|\bar{\mathcal{T}}^{k+2} - \bar{\mathcal{T}}^{k+1}\| \le
2 / (k + 2)$. -/
theorem l1Dist_pairEmpiricalMeasure_succ_le {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (ω : ℕ → S) (k : ℕ) :
    l1Dist (pairEmpiricalMeasure ω (k + 1)) (pairEmpiricalMeasure ω k) ≤ 2 / ((k : ℝ) + 2) :=
  l1Dist_empiricalMeasure_succ_le (fun i ↦ (ω i, ω (i + 1))) k

/-- The first marginal of `pairEmpiricalMeasure ω k` equals `empiricalMeasure ω k`. -/
@[simp] theorem fstProb_pairEmpiricalMeasure {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (ω : ℕ → S) (k : ℕ) :
    fstProb (pairEmpiricalMeasure ω k) = empiricalMeasure ω k := by
  classical
  cases nonempty_fintype S
  refine ext_probMass fun x ↦ ?_
  rw [probMass_fstProb, probMass_empiricalMeasure]
  simp_rw [pairEmpiricalMeasure_def, probMass_empiricalMeasure, ← Finset.mul_sum]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxi : ω i = x
  · subst hxi
    have h1 : ∀ y : S, ({(ω i, y)} : Set (S × S)).indicator (1 : S × S → ℝ) (ω i, ω (i + 1)) =
        if ω (i + 1) = y then 1 else 0 := fun y ↦ by split_ifs with hy <;> simp [hy]
    simp [h1]
  · simp [hxi]

/-- Telescoping marginal bound $\|(\bar{\mathcal{T}}^{k+1})_{(2)} -
(\bar{\mathcal{T}}^{k+1})_{(1)}\| \le 2 / (k + 1)$. -/
theorem l1Dist_sndProb_fstProb_pairEmpiricalMeasure_le {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (ω : ℕ → S) (k : ℕ) :
    l1Dist (sndProb (pairEmpiricalMeasure ω k)) (fstProb (pairEmpiricalMeasure ω k)) ≤
      2 / ((k : ℝ) + 1) := by
  classical
  have hsnd : ∀ y : S, probMass (sndProb (pairEmpiricalMeasure ω k)) y =
      ((k + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i ∈ Finset.range (k + 1), ({y} : Set S).indicator 1 (ω (i + 1)) := fun y ↦ by
    rw [probMass_sndProb]
    simp_rw [pairEmpiricalMeasure_def, probMass_empiricalMeasure, ← Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hy : ω (i + 1) = y
    · subst hy
      have h1 : ∀ x : S, ({(x, ω (i + 1))} : Set (S × S)).indicator (1 : S × S → ℝ)
          (ω i, ω (i + 1)) = if ω i = x then 1 else 0 := fun x ↦ by split_ifs with hx <;> simp [hx]
      simp [h1]
    · simp [hy]
  have htele : ∀ y : S, probMass (sndProb (pairEmpiricalMeasure ω k)) y -
      probMass (fstProb (pairEmpiricalMeasure ω k)) y =
      ((k + 1 : ℕ) : ℝ)⁻¹ * (probMass (diracProba (ω (k + 1))) y -
        probMass (diracProba (ω 0)) y) := fun y ↦ by
    rw [hsnd y, fstProb_pairEmpiricalMeasure, probMass_empiricalMeasure, ← mul_sub,
      ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun i ↦ ({y} : Set S).indicator 1 (ω i))]
    congr 1; simp only [probMass_dirac]
    by_cases h1 : ω (k + 1) = y <;> by_cases h0 : ω 0 = y <;> simp [h1, h0]
  rw [l1Dist_eq_sum]
  calc ∑ y : S, |probMass (sndProb (pairEmpiricalMeasure ω k)) y -
          probMass (fstProb (pairEmpiricalMeasure ω k)) y|
      = ((k + 1 : ℕ) : ℝ)⁻¹ * l1Dist (diracProba (ω (k + 1))) (diracProba (ω 0)) := by
        simp_rw [htele, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹),
          ← Finset.mul_sum, l1Dist_eq_sum]
    _ ≤ ((k + 1 : ℕ) : ℝ)⁻¹ * 2 := mul_le_mul_of_nonneg_left (l1Dist_le_two _ _) (by positivity)
    _ = 2 / ((k : ℝ) + 1) := by push_cast; ring

/-- Equality of generated $\sigma$-algebras $\sigma(\bar L_0, \ldots, \bar L_k) =
\sigma(\bar X_0, \ldots, \bar X_k)$. -/
theorem comap_empiricalMeasure_prefix_eq {S Ω' : Type*} [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] (Xbar : ℕ → Ω' → S) (k : ℕ) :
    MeasurableSpace.comap
        (fun ω (i : Fin (k + 1)) ↦ empiricalMeasure (fun j ↦ Xbar j ω) i.1) inferInstance =
      MeasurableSpace.comap (fun ω (i : Fin (k + 1)) ↦ Xbar i ω) inferInstance := by
  cases nonempty_fintype S
  let extZero : (Fin (k + 1) → S) → ℕ → S := fun u j ↦
    if hj : j < k + 1 then u ⟨j, hj⟩ else u ⟨0, Nat.zero_lt_succ k⟩
  let f : (Fin (k + 1) → S) → (Fin (k + 1) → ProbabilityMeasure S) :=
    fun u i ↦ empiricalMeasure (extZero u) i.1
  have hf_apply : ∀ (u : Fin (k + 1) → S) (i : Fin (k + 1)), f u i =
      empiricalMeasureOfFintype (fun j : Fin (i.1 + 1) ↦
        u ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)⟩) := fun u i ↦ by
    dsimp only [f]; rw [empiricalMeasure_eq_empiricalMeasureOfFintype]
    congr 1; ext j
    dsimp only [extZero]; split_ifs <;> [rfl; omega]
  have hf_meas : Measurable f := Measurable.of_discrete
  have hcomp : (fun ω (i : Fin (k + 1)) ↦ empiricalMeasure (fun j ↦ Xbar j ω) i.1) =
      f ∘ fun ω (i : Fin (k + 1)) ↦ Xbar i ω := by
    ext ω i : 2
    rw [empiricalMeasure_eq_empiricalMeasureOfFintype]
    exact (hf_apply (fun i : Fin (k + 1) ↦ Xbar i ω) i).symm
  have hf_inj : Function.Injective f := fun u₁ u₂ h ↦ by
    have hrec : ∀ m : ℕ, (hm : m < k + 1) → u₁ ⟨m, hm⟩ = u₂ ⟨m, hm⟩ := fun m ↦ by
      induction m with
      | zero =>
        intro hm
        have h0 := congrArg (fun m ↦ probMass m (u₁ ⟨0, hm⟩)) (congrFun h ⟨0, hm⟩)
        dsimp only [f] at h0
        rw [probMass_empiricalMeasure, probMass_empiricalMeasure] at h0
        by_contra hne
        have hne' : u₂ 0 ≠ u₁ 0 := Ne.symm hne
        simp [extZero, Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne')] at h0
      | succ m ih =>
        intro hm
        have hm0 : m < k + 1 := Nat.lt_of_succ_lt hm
        have h_curr := congrFun h ⟨m + 1, hm⟩
        have h_prev := congrFun h ⟨m, hm0⟩
        have hdiff : ∀ u : Fin (k + 1) → S,
            ((m + 2 : ℕ) : ℝ) • probVec (f u ⟨m + 1, hm⟩) -
              ((m + 1 : ℕ) : ℝ) • probVec (f u ⟨m, hm0⟩) = unitCoord (u ⟨m + 1, hm⟩) := fun u ↦ by
          have hs := probVec_empiricalMeasure_succ (extZero u) m
          have hext : extZero u (m + 1) = u ⟨m + 1, hm⟩ := by
            dsimp only [extZero]; split_ifs; rfl
          rw [hext] at hs; dsimp only [f]
          rw [hs, smul_add, smul_smul,
            show ((m + 2 : ℕ) : ℝ) * ((m : ℝ) + 2)⁻¹ = 1 by
              rw [show ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 by push_cast; ring]
              exact mul_inv_cancel₀ (by positivity),
            one_smul]
          ext x; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          push_cast; ring
        have hu_eq : unitCoord (u₁ ⟨m + 1, hm⟩) = unitCoord (u₂ ⟨m + 1, hm⟩) := by
          rw [← hdiff u₁, ← hdiff u₂, h_curr, h_prev]
        exact unitCoord_injective hu_eq
    ext ⟨m, hm⟩; exact hrec m hm
  have hsing_meas : ∀ L₀ : Fin (k + 1) → ProbabilityMeasure S,
      MeasurableSet ({L₀} : Set (Fin (k + 1) → ProbabilityMeasure S)) := fun L₀ ↦ by
    have heq : ({L₀} : Set (Fin (k + 1) → ProbabilityMeasure S)) =
        ⋂ (i : Fin (k + 1)) (x : S),
          (fun L : Fin (k + 1) → ProbabilityMeasure S ↦ probMass (L i) x) ⁻¹'
            {probMass (L₀ i) x} := by
      ext L; simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage]
      exact ⟨fun h i x ↦ by rw [h], fun h ↦ funext fun i ↦ ext_probMass (h i)⟩
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun x ↦
      ((measurable_iff_forall_probMass.mp (measurable_pi_apply i)) x) (measurableSet_singleton _)
  refine le_antisymm ?_ ?_
  · rw [hcomp, ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hf_meas.comap_le
  · rintro _ ⟨A, _, rfl⟩
    refine ⟨⋃ u ∈ A.toFinite.toFinset, {f u},
      Finset.measurableSet_biUnion _ fun u _ ↦ hsing_meas (f u), ?_⟩
    rw [hcomp]; ext ω; simp [hf_inj.eq_iff]

end UnitCoordAndRecursions

/-! ### 2. Adapted Controlled Chains and Canonical History-Feedback Policies -/

section ControlledChains

/-- Controlled discrete-time chain $(\bar X_k, \bar\mu_k)$ adapted to an explicit filtration
$(\mathcal{G}_k)_{k \in \mathbb{N}}$ on $(\Omega', \mathcal{F}', P')$. -/
structure IsFiltrationControlledChain {S Ω' : Type*} [MeasurableSpace S]
    {mΩ' : MeasurableSpace Ω'} (𝒢 : ℕ → MeasurableSpace Ω') (x₀ : S) (P' : Measure Ω')
    [IsProbabilityMeasure P'] (Xbar : ℕ → Ω' → S)
    (mubar : ℕ → Ω' → ProbabilityMeasure S) : Prop where
  le_ambient : ∀ k : ℕ, 𝒢 k ≤ mΩ'
  mono : Monotone 𝒢
  measurable_Xbar : ∀ k : ℕ, Measurable[𝒢 k] (Xbar k)
  measurable_mubar_zero : Measurable (mubar 0)
  measurable_mubar_succ : ∀ k : ℕ, Measurable[𝒢 k] (mubar (k + 1))
  init_ae : ∀ᵐ ω ∂P', Xbar 0 ω = x₀
  condProb_step : ∀ (k : ℕ) (y : S) (B : Set Ω'), MeasurableSet[𝒢 k] B →
    P'.real (B ∩ {ω | Xbar (k + 1) ω = y}) = ∫ ω in B, probMass (mubar (k + 1) ω) y ∂P'

/-- Adapted controlled discrete-time chain $(\bar X_k, \bar\mu_k)$ on an arbitrary probability
space $(\Omega', P')$ with initial state $x_0 \in S$. -/
def IsAdaptedControlledChain {S Ω' : Type*} [MeasurableSpace S] [mΩ' : MeasurableSpace Ω']
    (x₀ : S) (P' : Measure Ω') [IsProbabilityMeasure P'] (Xbar : ℕ → Ω' → S)
    (mubar : ℕ → Ω' → ProbabilityMeasure S) : Prop :=
  ∃ 𝒢 : ℕ → MeasurableSpace Ω', IsFiltrationControlledChain 𝒢 x₀ P' Xbar mubar

theorem IsFiltrationControlledChain.isAdaptedControlledChain {S Ω' : Type*} [MeasurableSpace S]
    {mΩ' : MeasurableSpace Ω'} {𝒢 : ℕ → MeasurableSpace Ω'} {x₀ : S} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Xbar : ℕ → Ω' → S} {mubar : ℕ → Ω' → ProbabilityMeasure S}
    (h : IsFiltrationControlledChain 𝒢 x₀ P' Xbar mubar) :
    IsAdaptedControlledChain x₀ P' Xbar mubar := ⟨𝒢, h⟩

theorem IsFiltrationControlledChain.measurable_step {S Ω' : Type*} [MeasurableSpace S]
    {mΩ' : MeasurableSpace Ω'} {𝒢 : ℕ → MeasurableSpace Ω'} {x₀ : S} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Xbar : ℕ → Ω' → S} {mubar : ℕ → Ω' → ProbabilityMeasure S}
    (h : IsFiltrationControlledChain 𝒢 x₀ P' Xbar mubar) (k : ℕ) :
    Measurable (Xbar k) := (h.measurable_Xbar k).mono (h.le_ambient k) le_rfl

theorem IsFiltrationControlledChain.measurable_mubar {S Ω' : Type*} [MeasurableSpace S]
    {mΩ' : MeasurableSpace Ω'} {𝒢 : ℕ → MeasurableSpace Ω'} {x₀ : S} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Xbar : ℕ → Ω' → S} {mubar : ℕ → Ω' → ProbabilityMeasure S}
    (h : IsFiltrationControlledChain 𝒢 x₀ P' Xbar mubar) : ∀ k : ℕ, Measurable (mubar k)
  | 0 => h.measurable_mubar_zero
  | k + 1 => (h.measurable_mubar_succ k).mono (h.le_ambient k) le_rfl

theorem IsFiltrationControlledChain.measurable_prefix {S Ω' : Type*} [MeasurableSpace S]
    {mΩ' : MeasurableSpace Ω'} {𝒢 : ℕ → MeasurableSpace Ω'} {x₀ : S} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Xbar : ℕ → Ω' → S} {mubar : ℕ → Ω' → ProbabilityMeasure S}
    (h : IsFiltrationControlledChain 𝒢 x₀ P' Xbar mubar) (k : ℕ) :
    @Measurable Ω' (Fin (k + 1) → S) (𝒢 k) inferInstance (fun ω i ↦ Xbar i ω) :=
  @measurable_pi_iff Ω' (Fin (k + 1)) (fun _ ↦ S) (𝒢 k) _ _ |>.mpr fun i ↦
    (h.measurable_Xbar i.1).mono (h.mono (Nat.le_of_lt_succ i.2)) le_rfl

theorem IsAdaptedControlledChain.measurable_step {S Ω' : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω'] {x₀ : S} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Xbar : ℕ → Ω' → S} {mubar : ℕ → Ω' → ProbabilityMeasure S}
    (h : IsAdaptedControlledChain x₀ P' Xbar mubar) (k : ℕ) : Measurable (Xbar k) :=
  let ⟨_, h𝒢⟩ := h; h𝒢.measurable_step k

theorem IsAdaptedControlledChain.measurable_mubar {S Ω' : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω'] {x₀ : S} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Xbar : ℕ → Ω' → S} {mubar : ℕ → Ω' → ProbabilityMeasure S}
    (h : IsAdaptedControlledChain x₀ P' Xbar mubar) (k : ℕ) : Measurable (mubar k) :=
  let ⟨_, h𝒢⟩ := h; h𝒢.measurable_mubar k

theorem IsAdaptedControlledChain.init_ae {S Ω' : Type*} [MeasurableSpace S] [MeasurableSpace Ω']
    {x₀ : S} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Xbar : ℕ → Ω' → S}
    {mubar : ℕ → Ω' → ProbabilityMeasure S} (h : IsAdaptedControlledChain x₀ P' Xbar mubar) :
    ∀ᵐ ω ∂P', Xbar 0 ω = x₀ := let ⟨_, h𝒢⟩ := h; h𝒢.init_ae

/-- Constructor for `IsAdaptedControlledChain` with respect to the natural prefix filtration
$\mathcal{F}_k = \sigma(\bar X_0, \ldots, \bar X_k)$. -/
theorem IsAdaptedControlledChain.of_naturalFiltration {S Ω' : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω'] {x₀ : S} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Xbar : ℕ → Ω' → S} {mubar : ℕ → Ω' → ProbabilityMeasure S}
    (hX : ∀ k : ℕ, Measurable (Xbar k)) (hμ0 : Measurable (mubar 0))
    (hμ_succ : ∀ k : ℕ,
      Measurable[MeasurableSpace.comap (fun ω (i : Fin (k + 1)) ↦ Xbar i ω) inferInstance]
        (mubar (k + 1)))
    (hinit : ∀ᵐ ω ∂P', Xbar 0 ω = x₀)
    (hcond : ∀ (k : ℕ) (y : S) (B : Set Ω'),
      MeasurableSet[MeasurableSpace.comap (fun ω (i : Fin (k + 1)) ↦ Xbar i ω) inferInstance] B →
      P'.real (B ∩ {ω | Xbar (k + 1) ω = y}) = ∫ ω in B, probMass (mubar (k + 1) ω) y ∂P') :
    IsAdaptedControlledChain x₀ P' Xbar mubar := by
  let 𝒢 : ℕ → MeasurableSpace Ω' := fun k ↦
    MeasurableSpace.comap (fun ω (i : Fin (k + 1)) ↦ Xbar i ω) inferInstance
  refine ⟨𝒢, fun k ↦ (measurable_pi_iff.mpr fun (i : Fin (k + 1)) ↦ hX i.1).comap_le,
    ?_, ?_, hμ0, hμ_succ, hinit, hcond⟩
  · intro j k hjk
    let proj : (Fin (k + 1) → S) → (Fin (j + 1) → S) :=
      fun u i ↦ u (Fin.castLE (Nat.add_le_add_right hjk 1) i)
    have hproj : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
    have hcomp : (fun ω (i : Fin (j + 1)) ↦ Xbar i ω) =
        proj ∘ fun ω (i : Fin (k + 1)) ↦ Xbar i ω := rfl
    dsimp only [𝒢]; rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hproj.comap_le
  · intro k
    have heval : Xbar k = (fun u : Fin (k + 1) → S ↦ u (Fin.last k)) ∘
        fun ω (i : Fin (k + 1)) ↦ Xbar i ω := rfl
    rw [heval]
    exact (measurable_pi_apply (Fin.last k)).comp (Measurable.of_comap_le le_rfl)

/-- Every self-interacting Markov chain is an adapted controlled chain under its own feedback
transition rows $G(L^{k+1})(X_k, \cdot)$. -/
theorem IsSelfInteractingChain.isAdaptedControlledChain {S Ω : Type*} [Fintype S]
    [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace Ω] {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) {x₀ : S} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → S} (hX : IsSelfInteractingChain G x₀ P X) :
    IsAdaptedControlledChain x₀ P X (fun k ω ↦
      match k with
      | 0 => diracProba x₀
      | k + 1 => kernelRowProb (G (empiricalMeasure (fun i ↦ X i ω) k)) (hG _) (X k ω)) := by
  refine IsAdaptedControlledChain.of_naturalFiltration hX.measurable_step measurable_const
    (fun k ↦ ?_) hX.init_ae fun k y B hB ↦ ?_
  · let rowFn : (Fin (k + 1) → S) → ProbabilityMeasure S := fun u ↦
      kernelRowProb (G (empiricalMeasureOfFintype u)) (hG _) (u (Fin.last k))
    have hcomp : (fun ω ↦ kernelRowProb (G (empiricalMeasure (fun i ↦ X i ω) k)) (hG _) (X k ω)) =
        rowFn ∘ fun ω (i : Fin (k + 1)) ↦ X i ω := by
      ext ω; dsimp [rowFn]; rw [empiricalMeasure_eq_empiricalMeasureOfFintype]
    rw [hcomp]
    exact (Measurable.of_discrete (f := rowFn)).comp (Measurable.of_comap_le le_rfl)
  · simpa [probMass_kernelRowProb] using hX.condProb_step k y B hB

/-- Finite-horizon $A_+$-support admissibility condition `\eqref{eq:prodmzrnumu0}`: for every step
$0 \le k < n$, $P'$-a.s., $\bar\mu_{k+1}(y) = 0$ whenever $(\bar X_k, y) \notin A_+$. -/
def IsSupportAdmissibleControl {S Ω' : Type*} [MeasurableSpace S] [MeasurableSpace Ω']
    (A : Matrix S S ℝ) (P' : Measure Ω') (Xbar : ℕ → Ω' → S)
    (mubar : ℕ → Ω' → ProbabilityMeasure S) (n : ℕ) : Prop :=
  ∀ k < n, ∀ᵐ ω ∂P', ∀ y : S, (Xbar k ω, y) ∉ posSupport A → probMass (mubar (k + 1) ω) y = 0

/-- Under an $A_+$-admissible adapted control, every transition $(\bar X_k, \bar X_{k+1})$ for
$k < n$ almost surely belongs to $A_+$. -/
theorem IsAdaptedControlledChain.ae_step_mem_posSupport {S Ω' : Type*} [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω'] {A : Matrix S S ℝ}
    {x₀ : S} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Xbar : ℕ → Ω' → S}
    {mubar : ℕ → Ω' → ProbabilityMeasure S} (hchain : IsAdaptedControlledChain x₀ P' Xbar mubar)
    {n : ℕ} (hadm : IsSupportAdmissibleControl A P' Xbar mubar n) {k : ℕ} (hk : k < n) :
    ∀ᵐ ω ∂P', (Xbar k ω, Xbar (k + 1) ω) ∈ posSupport A := by
  obtain ⟨𝒢, h𝒢⟩ := hchain
  have hpair_null : ∀ p : S × S, p ∉ posSupport A →
      P' {ω | Xbar k ω = p.1 ∧ Xbar (k + 1) ω = p.2} = 0 := fun ⟨x, y⟩ hxy ↦ by
    let Bx : Set Ω' := {ω | Xbar k ω = x}
    have hBx : MeasurableSet[𝒢 k] Bx := (h𝒢.measurable_Xbar k) (measurableSet_singleton x)
    have hBx_amb : MeasurableSet Bx := h𝒢.le_ambient k Bx hBx
    have hreal : P'.real (Bx ∩ {ω | Xbar (k + 1) ω = y}) = 0 := by
      rw [h𝒢.condProb_step k y Bx hBx]
      refine integral_eq_zero_of_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' hBx_amb]
      filter_upwards [hadm k hk] with ω hω hx_eq using hω y (hx_eq.symm ▸ hxy)
    exact ((ENNReal.toReal_eq_zero_iff _).mp hreal).resolve_right (measure_ne_top P' _)
  rw [ae_iff]
  have hsub : {ω | (Xbar k ω, Xbar (k + 1) ω) ∉ posSupport A} ⊆
      ⋃ p ∈ (posSupport A)ᶜ.toFinite.toFinset, {ω | Xbar k ω = p.1 ∧ Xbar (k + 1) ω = p.2} := by
    intro ω hω; simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_compl_iff]
    exact ⟨(Xbar k ω, Xbar (k + 1) ω), hω, rfl, rfl⟩
  exact measure_mono_null hsub (measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr
    fun p hp ↦ hpair_null p (by simpa using hp))

/-- Under `IsSupportAdmissibleControl` at horizon $n$, for all $j < n$ the pair empirical measure
`pairEmpiricalMeasure (Xbar · ω) j` vanishes off $A_+$ almost surely, and at index $n$ its mass at
any $p \notin A_+$ is at most $(n + 1)^{-1}$ almost surely. -/
theorem IsAdaptedControlledChain.ae_pairEmpiricalMeasure_off_posSupport {S Ω' : Type*} [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω'] {A : Matrix S S ℝ}
    {x₀ : S} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Xbar : ℕ → Ω' → S}
    {mubar : ℕ → Ω' → ProbabilityMeasure S} (hchain : IsAdaptedControlledChain x₀ P' Xbar mubar)
    {n : ℕ} (hadm : IsSupportAdmissibleControl A P' Xbar mubar n) :
    ∀ᵐ ω ∂P', (∀ j < n, ∀ p ∉ posSupport A,
        probMass (pairEmpiricalMeasure (fun i ↦ Xbar i ω) j) p = 0) ∧
      (∀ p ∉ posSupport A,
        probMass (pairEmpiricalMeasure (fun i ↦ Xbar i ω) n) p ≤ ((n + 1 : ℕ) : ℝ)⁻¹) := by
  have hall : ∀ᵐ ω ∂P', ∀ i < n, (Xbar i ω, Xbar (i + 1) ω) ∈ posSupport A := by
    induction n with
    | zero => exact Filter.Eventually.of_forall fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      filter_upwards [ih fun i hi ↦ hadm i (Nat.lt_succ_of_lt hi),
        hchain.ae_step_mem_posSupport hadm (Nat.lt_succ_self m)]
        with ω h1 h2 i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact h1 i hlt
      · exact h2
  filter_upwards [hall] with ω hω
  refine ⟨fun j hj p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [pairEmpiricalMeasure_def, probMass_empiricalMeasure]
    have hsum0 : ∑ i ∈ Finset.range (j + 1),
        ({p} : Set (S × S)).indicator (1 : S × S → ℝ) (Xbar i ω, Xbar (i + 1) ω) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (fun heq ↦ hp (by
        rw [Set.mem_singleton_iff] at heq; rw [← heq]
        exact hω i (Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) hj))) _
    rw [hsum0, mul_zero]
  · rw [pairEmpiricalMeasure_def, probMass_empiricalMeasure, Finset.sum_range_succ]
    have hsum0 : ∑ i ∈ Finset.range n,
        ({p} : Set (S × S)).indicator (1 : S × S → ℝ) (Xbar i ω, Xbar (i + 1) ω) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (fun heq ↦ hp (by
        rw [Set.mem_singleton_iff] at heq; rw [← heq]; exact hω i (Finset.mem_range.mp hi))) _
    rw [hsum0, zero_add]
    have hind : ({p} : Set (S × S)).indicator (1 : S × S → ℝ) (Xbar n ω, Xbar (n + 1) ω) ≤ 1 := by
      by_cases hm : (Xbar n ω, Xbar (n + 1) ω) = p <;> simp [hm]
    exact mul_le_of_le_one_right (by positivity) hind

/-- Canonical finite-horizon history-feedback control policy
$\pi = (\pi_k)_{0 \le k < n}$, mapping each history $(x_0, \ldots, x_k) \in S^{k+1}$ to a
next-step distribution in $\mathcal{P}(S)$. -/
def FeedbackPolicy (S : Type*) [MeasurableSpace S] (n : ℕ) : Type _ :=
  (k : Fin n) → (Fin (k.1 + 1) → S) → ProbabilityMeasure S

/-- Support-admissible feedback policy predicate ($\Theta^n$): for every $k < n$, history $u$, and
state $y$, $(u_k, y) \notin A_+$ implies $\pi_k(u)(y) = 0$. -/
def IsSupportFeedbackPolicy {S : Type*} [MeasurableSpace S] (A : Matrix S S ℝ) {n : ℕ}
    (π : FeedbackPolicy S n) : Prop :=
  ∀ (k : Fin n) (u : Fin (k.1 + 1) → S) (y : S),
    (u (Fin.last k.1), y) ∉ posSupport A → probMass (π k u) y = 0

section CanonicalFeedbackLaw

variable {S : Type*} [Fintype S] [MeasurableSpace S]

/-- Step transition distribution extending a finite-horizon `FeedbackPolicy S n` beyond step $n$
using the nominal transition operator $G$. -/
noncomputable def feedbackStepProb (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) {n : ℕ} (π : FeedbackPolicy S n) (k : ℕ)
    (u : Fin (k + 1) → S) : ProbabilityMeasure S :=
  if hk : k < n then π ⟨k, hk⟩ u
  else kernelRowProb (G (empiricalMeasureOfFintype u)) (hG _) (u (Fin.last k))

@[simp] theorem feedbackStepProb_of_lt (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) {n : ℕ} (π : FeedbackPolicy S n) {k : ℕ} (hk : k < n)
    (u : Fin (k + 1) → S) : feedbackStepProb G hG π k u = π ⟨k, hk⟩ u := by
  simp [feedbackStepProb, hk]

/-- Finite-prefix PMF on $S^{k+1}$ induced by $(x_0, \pi)$ and extended past horizon $n$ by $G$. -/
noncomputable def feedbackPrefixPMF [MeasurableSingletonClass S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S)
    {n : ℕ} (π : FeedbackPolicy S n) : ∀ k : ℕ, PMF (Fin (k + 1) → S)
  | 0 => PMF.pure (fun _ : Fin 1 ↦ x₀)
  | k + 1 => (feedbackPrefixPMF G hG x₀ π k).bind fun u ↦
      (PMF.ofFintype (fun y ↦ ENNReal.ofReal (probMass (feedbackStepProb G hG π k u) y))
        (by rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ probMass_nonneg _ _),
              sum_probMass, ENNReal.ofReal_one])).map (Fin.snoc (α := fun _ ↦ S) u)

@[simp] theorem feedbackPrefixPMF_zero [MeasurableSingletonClass S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S)
    {n : ℕ} (π : FeedbackPolicy S n) :
    feedbackPrefixPMF G hG x₀ π 0 = PMF.pure (fun _ : Fin 1 ↦ x₀) := rfl

theorem feedbackPrefixPMF_succ_apply_snoc [MeasurableSingletonClass S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S)
    {n : ℕ} (π : FeedbackPolicy S n) (k : ℕ) (u : Fin (k + 1) → S) (y : S) :
    feedbackPrefixPMF G hG x₀ π (k + 1) (Fin.snoc (α := fun _ ↦ S) u y) =
      feedbackPrefixPMF G hG x₀ π k u *
        ENNReal.ofReal (probMass (feedbackStepProb G hG π k u) y) := by
  classical
  rw [feedbackPrefixPMF, PMF.bind_apply, tsum_fintype]
  have hterm : ∀ v : Fin (k + 1) → S,
      feedbackPrefixPMF G hG x₀ π k v *
        ((PMF.ofFintype (fun z ↦ ENNReal.ofReal (probMass (feedbackStepProb G hG π k v) z))
          (by rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ probMass_nonneg _ _),
                sum_probMass, ENNReal.ofReal_one])).map
          (Fin.snoc (α := fun _ ↦ S) v)) (Fin.snoc (α := fun _ ↦ S) u y) =
      if v = u then feedbackPrefixPMF G hG x₀ π k u *
        ENNReal.ofReal (probMass (feedbackStepProb G hG π k u) y) else 0 := fun v ↦ by
    rw [PMF.map_apply, tsum_fintype]; simp only [PMF.ofFintype_apply]
    by_cases hvu : v = u
    · subst hvu
      have hsnoc : ∀ z : S,
          (Fin.snoc (α := fun _ ↦ S) v y = Fin.snoc (α := fun _ ↦ S) v z) ↔ y = z := fun z ↦
        ⟨fun h ↦ by simpa [Fin.snoc_last] using congrFun h (Fin.last (k + 1)), fun h ↦ h ▸ rfl⟩
      simp [hsnoc]
    · simp only [Fin.snoc_inj, Ne.symm hvu, false_and, ↓reduceIte, Finset.sum_const_zero,
        mul_zero, hvu]
  simp_rw [hterm]; simp

@[simp] theorem feedbackPrefixPMF_map_init [MeasurableSingletonClass S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S)
    {n : ℕ} (π : FeedbackPolicy S n) (k : ℕ) :
    (feedbackPrefixPMF G hG x₀ π (k + 1)).map (fun w : Fin (k + 2) → S ↦ Fin.init w) =
      feedbackPrefixPMF G hG x₀ π k := by
  change (PMF.bind (feedbackPrefixPMF G hG x₀ π k) _).map
    (fun w : Fin (k + 2) → S ↦ Fin.init w) = _
  rw [PMF.map_bind]
  have hcomp : ∀ u : Fin (k + 1) → S,
      (fun w : Fin (k + 2) → S ↦ Fin.init w) ∘ Fin.snoc (α := fun _ ↦ S) u =
        Function.const S u := fun u ↦ by ext y i; simp [Fin.init]
  simp_rw [PMF.map_comp, hcomp, PMF.map_const, PMF.bind_pure]

theorem feedbackPrefixPMF_map_castLE [MeasurableSingletonClass S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S)
    {n : ℕ} (π : FeedbackPolicy S n) {j m : ℕ} (hjm : j ≤ m) :
    (feedbackPrefixPMF G hG x₀ π m).map (fun (w : Fin (m + 1) → S) (i : Fin (j + 1)) ↦
      w (Fin.castLE (Nat.add_le_add_right hjm 1) i)) = feedbackPrefixPMF G hG x₀ π j := by
  induction m, hjm using Nat.le_induction with
  | base => exact PMF.map_id _
  | succ k _ ih => rw [← ih, ← feedbackPrefixPMF_map_init G hG x₀ π k, PMF.map_comp]; rfl

/-- Finite-dimensional marginal PMF on $S^J$ induced by `feedbackPrefixPMF` at horizon $\sup J$. -/
noncomputable def feedbackFinsetPMF [MeasurableSingletonClass S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S)
    {n : ℕ} (π : FeedbackPolicy S n) (J : Finset ℕ) : PMF (∀ _ : J, S) :=
  (feedbackPrefixPMF G hG x₀ π (J.sup id)).map fun u j ↦
    u ⟨j.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) j.2)⟩

theorem feedbackFinsetPMF_eq_of_le [MeasurableSingletonClass S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S)
    {n : ℕ} (π : FeedbackPolicy S n) (J : Finset ℕ) {m : ℕ} (hm : J.sup id ≤ m) :
    feedbackFinsetPMF G hG x₀ π J =
      (feedbackPrefixPMF G hG x₀ π m).map fun u j ↦
        u ⟨j.1, Nat.lt_succ_of_le ((Finset.le_sup (f := id) j.2).trans hm)⟩ := by
  rw [feedbackFinsetPMF, ← feedbackPrefixPMF_map_castLE G hG x₀ π hm, PMF.map_comp]; rfl

end CanonicalFeedbackLaw

section FeedbackPathSpace

variable {S : Type*} [Fintype S] [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S]
  [BorelSpace S]

/-- Projectivity of the finite-dimensional marginals of `feedbackFinsetPMF`. -/
theorem isProjectiveMeasureFamily_feedback (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S) {n : ℕ} (π : FeedbackPolicy S n) :
    IsProjectiveMeasureFamily (α := fun _ : ℕ ↦ S)
      (fun J : Finset ℕ ↦ (feedbackFinsetPMF G hG x₀ π J).toMeasure) := by
  intro I J hJI; dsimp only
  have hsup : J.sup id ≤ I.sup id := Finset.sup_mono hJI
  have hmeas : Measurable (Finset.restrict₂ (π := fun _ : ℕ ↦ S) hJI) := Measurable.of_discrete
  refine (congrArg PMF.toMeasure ?_).trans
    ((PMF.toMeasure_map (Finset.restrict₂ (π := fun _ : ℕ ↦ S) hJI)
      (feedbackFinsetPMF G hG x₀ π I) hmeas).symm)
  rw [feedbackFinsetPMF_eq_of_le G hG x₀ π J hsup, feedbackFinsetPMF, PMF.map_comp]; rfl

/-- Canonical controlled path-space law on $S^{\mathbb{N}}$ induced by a feedback policy
$\pi : \text{FeedbackPolicy } S \, n$ started at $x_0$. -/
noncomputable def feedbackCanonicalLaw (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S) {n : ℕ} (π : FeedbackPolicy S n) :
    Measure (ℕ → S) :=
  projectiveLimitExtension (α := fun _ : ℕ ↦ S)
    (fun J : Finset ℕ ↦ (feedbackFinsetPMF G hG x₀ π J).toMeasure)
    (isProjectiveMeasureFamily_feedback G hG x₀ π)

instance instIsProbabilityMeasureFeedbackCanonicalLaw (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S) {n : ℕ} (π : FeedbackPolicy S n) :
    IsProbabilityMeasure (feedbackCanonicalLaw G hG x₀ π) := by
  dsimp [feedbackCanonicalLaw]; infer_instance

@[simp] theorem map_prefix_feedbackCanonicalLaw (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S) {n : ℕ} (π : FeedbackPolicy S n) (k : ℕ) :
    (feedbackCanonicalLaw G hG x₀ π).map (fun (ω : ℕ → S) (i : Fin (k + 1)) ↦ ω i) =
      (feedbackPrefixPMF G hG x₀ π k).toMeasure := by
  let J : Finset ℕ := Finset.range (k + 1)
  have hsup : J.sup id ≤ k := Finset.sup_le fun j hj ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  let e : (∀ _ : J, S) → (Fin (k + 1) → S) := fun f i ↦ f ⟨i.1, Finset.mem_range.mpr i.2⟩
  have he_meas : Measurable e := Measurable.of_discrete
  rw [show (fun (ω : ℕ → S) (i : Fin (k + 1)) ↦ ω i) = e ∘ J.restrict from rfl,
    ← Measure.map_map he_meas (Finset.measurable_restrict J), feedbackCanonicalLaw,
    map_restrict_projectiveLimit]
  refine (PMF.toMeasure_map e (feedbackFinsetPMF G hG x₀ π J) he_meas).trans
    (congrArg PMF.toMeasure ?_)
  rw [feedbackFinsetPMF_eq_of_le G hG x₀ π J hsup, PMF.map_comp]; exact PMF.map_id _

/-- Canonical control process $\bar\mu_k$ on $S^{\mathbb{N}}$ associated with `π`. -/
noncomputable def feedbackControlSeq (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S) {n : ℕ} (π : FeedbackPolicy S n) :
    ℕ → (ℕ → S) → ProbabilityMeasure S
  | 0 => fun _ ↦ diracProba x₀
  | k + 1 => fun ω ↦ feedbackStepProb G hG π k (fun i : Fin (k + 1) ↦ ω i)

omit [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S] in
@[simp] theorem feedbackControlSeq_succ_of_lt (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S) {n : ℕ} (π : FeedbackPolicy S n) {k : ℕ}
    (hk : k < n) (ω : ℕ → S) :
    feedbackControlSeq G hG x₀ π (k + 1) ω = π ⟨k, hk⟩ (fun i : Fin (k + 1) ↦ ω i) := by
  simp [feedbackControlSeq, hk]

/-- The canonical coordinate process under `feedbackCanonicalLaw` is an adapted controlled chain
with respect to $\bar{\mathcal{F}}_k = \sigma(\bar L_0, \ldots, \bar L_k) =
\sigma(\bar X_0, \ldots, \bar X_k)$. -/
theorem isAdaptedControlledChain_feedbackCanonicalLaw (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S) {n : ℕ} (π : FeedbackPolicy S n) :
    IsAdaptedControlledChain x₀ (feedbackCanonicalLaw G hG x₀ π) (fun k ω ↦ ω k)
      (feedbackControlSeq G hG x₀ π) := by
  classical
  refine IsAdaptedControlledChain.of_naturalFiltration (fun k ↦ measurable_pi_apply k)
    measurable_const (fun k ↦ ?_) ?_ fun k y B hB ↦ ?_
  · exact (Measurable.of_discrete (f := feedbackStepProb G hG π k)).comp
      (Measurable.of_comap_le le_rfl)
  · let π₀ : (ℕ → S) → (Fin 1 → S) := fun ω i ↦ ω i
    have hπ₀ : Measurable π₀ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    rw [ae_iff, show {ω : ℕ → S | ω 0 ≠ x₀} = π₀ ⁻¹' ({fun _ : Fin 1 ↦ x₀} : Set (Fin 1 → S))ᶜ by
      ext ω; simp [π₀, funext_iff], ← Measure.map_apply hπ₀ MeasurableSet.of_discrete,
      map_prefix_feedbackCanonicalLaw, feedbackPrefixPMF_zero, PMF.toMeasure_pure,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp
  · obtain ⟨A_set, hA_meas, rfl⟩ := hB
    let πk : (ℕ → S) → (Fin (k + 1) → S) := fun ω i ↦ ω i
    let πk1 : (ℕ → S) → (Fin (k + 2) → S) := fun ω i ↦ ω i
    have hπk : Measurable πk := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    have hπk1 : Measurable πk1 := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    let A' : Set (Fin (k + 2) → S) := {w | Fin.init w ∈ A_set ∧ w (Fin.last (k + 1)) = y}
    let K : (Fin (k + 1) → S) → S → ℝ := fun u z ↦ probMass (feedbackStepProb G hG π k u) z
    have hpre : πk ⁻¹' A_set ∩ {ω : ℕ → S | ω (k + 1) = y} = πk1 ⁻¹' A' := by
      ext ω; have hinit : Fin.init (πk1 ω) = πk ω := rfl; simp [A', hinit, πk1]
    change (feedbackCanonicalLaw G hG x₀ π).real (πk ⁻¹' A_set ∩ {ω | ω (k + 1) = y}) =
      ∫ ω in πk ⁻¹' A_set, K (πk ω) y ∂feedbackCanonicalLaw G hG x₀ π
    rw [hpre, ← map_measureReal_apply hπk1 MeasurableSet.of_discrete,
      map_prefix_feedbackCanonicalLaw]
    have hlhs : ((feedbackPrefixPMF G hG x₀ π (k + 1)).toMeasure).real A' =
        ∑ u : Fin (k + 1) → S, if u ∈ A_set then
          (feedbackPrefixPMF G hG x₀ π k u).toReal * K u y else 0 := by
      rw [Measure.real, PMF.toMeasure_apply_fintype,
        ENNReal.toReal_sum (fun w _ ↦ ne_of_lt (lt_of_le_of_lt
          (Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le)) (PMF.apply_lt_top _ w))),
        ← (Fin.snocEquiv (fun _ : Fin (k + 2) ↦ S)).sum_comp
          (fun w ↦ (A'.indicator (feedbackPrefixPMF G hG x₀ π (k + 1)) w).toReal),
        Fintype.sum_prod_type_right _]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hrow : ∀ z : S,
          (A'.indicator (feedbackPrefixPMF G hG x₀ π (k + 1))
            (Fin.snoc (α := fun _ ↦ S) u z)).toReal =
            if u ∈ A_set ∧ z = y then (feedbackPrefixPMF G hG x₀ π k u).toReal * K u z
            else 0 := fun z ↦ by
        have hmem : Fin.snoc (α := fun _ ↦ S) u z ∈ A' ↔ u ∈ A_set ∧ z = y := by
          simp [A', Fin.init_snoc, Fin.snoc_last]
        by_cases hz : u ∈ A_set ∧ z = y
        · rw [Set.indicator_of_mem (hmem.mpr hz), feedbackPrefixPMF_succ_apply_snoc,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (probMass_nonneg _ _),
            ite_eq_left_iff.mpr fun h ↦ absurd hz h]
        · rw [Set.indicator_of_notMem (mt hmem.mp hz), ENNReal.toReal_zero,
            ite_eq_right_iff.mpr fun h ↦ absurd h hz]
      exact (Finset.sum_congr rfl fun z _ ↦ hrow z).trans (by by_cases hu : u ∈ A_set <;> simp [hu])
    rw [hlhs]
    let g : (Fin (k + 1) → S) → ℝ := fun u ↦ K u y
    rw [← setIntegral_map hA_meas (Measurable.of_discrete (f := g)).aestronglyMeasurable
      hπk.aemeasurable, map_prefix_feedbackCanonicalLaw, ← integral_indicator hA_meas,
      integral_fintype (Integrable.of_finite (f := A_set.indicator g)
        (μ := (feedbackPrefixPMF G hG x₀ π k).toMeasure))]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Measure.real, (feedbackPrefixPMF G hG x₀ π k).toMeasure_apply_singleton u
      MeasurableSet.of_discrete, smul_eq_mul]
    by_cases hu : u ∈ A_set <;> simp [hu, g]

theorem isSupportAdmissibleControl_feedbackCanonicalLaw (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S) {A : Matrix S S ℝ} {n : ℕ}
    {π : FeedbackPolicy S n} (hπ : IsSupportFeedbackPolicy A π) :
    IsSupportAdmissibleControl A (feedbackCanonicalLaw G hG x₀ π) (fun k ω ↦ ω k)
      (feedbackControlSeq G hG x₀ π) n := fun k hk ↦
  Filter.Eventually.of_forall fun ω y hy ↦ by
    rw [feedbackControlSeq_succ_of_lt G hG x₀ π hk]
    exact hπ ⟨k, hk⟩ (fun i ↦ ω i) y hy

end FeedbackPathSpace
end ControlledChains

/-! ### 3. Finite-State Gibbs Variational Duality and Dupuis–Ellis Representation -/

section VariationalRepresentation

/-- Product probability measure $m_1 \otimes m_2 \in \mathcal{P}(S_1 \times S_2)$. -/
noncomputable def prodProb {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    (m₁ : ProbabilityMeasure S₁) (m₂ : ProbabilityMeasure S₂) : ProbabilityMeasure (S₁ × S₂) :=
  ⟨(m₁ : Measure S₁).prod (m₂ : Measure S₂), inferInstance⟩

@[simp] theorem probMass_prodProb {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    (m₁ : ProbabilityMeasure S₁) (m₂ : ProbabilityMeasure S₂) (p : S₁ × S₂) :
    probMass (prodProb m₁ m₂) p = probMass m₁ p.1 * probMass m₂ p.2 := by
  have hsing : ({p} : Set (S₁ × S₂)) = {p.1} ×ˢ {p.2} := by ext ⟨a, b⟩; simp [Prod.ext_iff]
  rw [probMass_def, prodProb, ProbabilityMeasure.coe_mk]
  dsimp only
  rw [hsing, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  rfl

@[simp] theorem semiDirectProb_diracProba {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (x : S) (K : Matrix S S ℝ) (hK : IsStochasticMatrix K) :
    semiDirectProb (diracProba x) K hK = prodProb (diracProba x) (kernelRowProb K hK x) := by
  refine ext_probMass fun ⟨a, b⟩ ↦ ?_
  by_cases hax : a = x
  · subst hax; simp
  · simp [hax]

/-- Relative-entropy identity $R(\delta_x \otimes \mu \| \delta_x \otimes \nu) = R(\mu \| \nu)$. -/
@[simp] theorem klDiv_prodProb_diracProba_left {S : Type*} [MeasurableSpace S] (x : S)
    (μ ν : ProbabilityMeasure S) :
    klDiv (prodProb (diracProba x) μ : Measure (S × S))
        (prodProb (diracProba x) ν : Measure (S × S)) =
      klDiv (μ : Measure S) (ν : Measure S) := by
  change klDiv ((diracProba x : Measure S).prod (μ : Measure S))
    ((diracProba x : Measure S).prod (ν : Measure S)) = _
  rw [Measure.klDiv_prod_right, measure_univ, one_mul]

/-- Relative-entropy identity $R(\delta_x \otimes \mu \| \delta_x \otimes K(x, \cdot)) =
R(\mu \| K(x, \cdot))$ matching `\eqref{eq:varrep}`. -/
theorem klDiv_prodProb_diracProba_semiDirectProb {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (x : S) (μ : ProbabilityMeasure S)
    (K : Matrix S S ℝ) (hK : IsStochasticMatrix K) :
    klDiv (prodProb (diracProba x) μ : Measure (S × S))
        (semiDirectProb (diracProba x) K hK : Measure (S × S)) =
      klDiv (μ : Measure S) (kernelRowProb K hK x : Measure S) := by
  rw [semiDirectProb_diracProba, klDiv_prodProb_diracProba_left]

section FiniteGibbs

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Partition sum $\sum_{y \in S} p(y) \exp(-\alpha g(y))$ is strictly positive for every
$p \in \mathcal{P}(S)$. -/
theorem sum_probMass_mul_exp_pos (p : ProbabilityMeasure S) (α : ℝ) (g : S → ℝ) :
    0 < ∑ y : S, probMass p y * Real.exp (-α * g y) := by
  have hex : ∃ y₀ : S, 0 < probMass p y₀ := by
    by_contra! hall
    have h0 : ∀ y : S, probMass p y = 0 :=
      fun y ↦ le_antisymm (hall y) (probMass_nonneg p y)
    have hsum := sum_probMass p; simp [h0] at hsum
  obtain ⟨y₀, hy₀⟩ := hex
  exact Finset.sum_pos' (fun y _ ↦ mul_nonneg (probMass_nonneg p y) (Real.exp_pos _).le)
    ⟨y₀, Finset.mem_univ y₀, mul_pos hy₀ (Real.exp_pos _)⟩

/-- Gibbs exponentially tilted probability measure $\mu^*(y) \propto p(y) \exp(-\alpha g(y))$. -/
noncomputable def gibbsTiltedProb (p : ProbabilityMeasure S) (α : ℝ) (g : S → ℝ) :
    ProbabilityMeasure S :=
  probOfWeights
    (fun y ↦ probMass p y * Real.exp (-α * g y) / ∑ z : S, probMass p z * Real.exp (-α * g z))
    (fun y ↦ div_nonneg (mul_nonneg (probMass_nonneg p y) (Real.exp_pos _).le)
      (sum_probMass_mul_exp_pos p α g).le)
    (by rw [← Finset.sum_div, div_self (sum_probMass_mul_exp_pos p α g).ne'])

@[simp] theorem probMass_gibbsTiltedProb (p : ProbabilityMeasure S) (α : ℝ) (g : S → ℝ) (y : S) :
    probMass (gibbsTiltedProb p α g) y =
      probMass p y * Real.exp (-α * g y) / ∑ z : S, probMass p z * Real.exp (-α * g z) :=
  probMass_probOfWeights _ _ _ y

theorem probMass_gibbsTiltedProb_eq_zero_iff (p : ProbabilityMeasure S) (α : ℝ) (g : S → ℝ)
    (y : S) : probMass (gibbsTiltedProb p α g) y = 0 ↔ probMass p y = 0 := by
  rw [probMass_gibbsTiltedProb, div_eq_zero_iff, mul_eq_zero]
  refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim id fun h2 ↦ absurd h2 (Real.exp_pos _).ne')
    (fun h3 ↦ absurd h3 (sum_probMass_mul_exp_pos p α g).ne'), fun hy ↦ Or.inl (Or.inl hy)⟩

theorem klDiv_gibbsTiltedProb_ne_top (p : ProbabilityMeasure S) (α : ℝ) (g : S → ℝ) :
    klDiv (gibbsTiltedProb p α g : Measure S) (p : Measure S) ≠ ∞ :=
  (klDiv_probMeasure_ne_top_iff _ _).mpr
    fun y hy ↦ (probMass_gibbsTiltedProb_eq_zero_iff p α g y).mpr hy

/-- Exact 1-step Gibbs variational attainment for $\alpha > 0$. -/
theorem neg_mul_log_sum_exp_eq_gibbsTiltedProb (p : ProbabilityMeasure S) {α : ℝ} (hα : 0 < α)
    (g : S → ℝ) :
    -α⁻¹ * Real.log (∑ y : S, probMass p y * Real.exp (-α * g y)) =
      (∑ y : S, probMass (gibbsTiltedProb p α g) y * g y) +
        α⁻¹ * (klDiv (gibbsTiltedProb p α g : Measure S) (p : Measure S)).toReal := by
  set Z : ℝ := ∑ y : S, probMass p y * Real.exp (-α * g y)
  have hZ_pos : 0 < Z := sum_probMass_mul_exp_pos p α g
  let μs : ProbabilityMeasure S := gibbsTiltedProb p α g
  have hac : ∀ y : S, probMass p y = 0 → probMass μs y = 0 :=
    fun y hy ↦ (probMass_gibbsTiltedProb_eq_zero_iff p α g y).mpr hy
  rw [klDiv_probMeasure_eq_ofReal_sum hac,
    ENNReal.toReal_ofReal (sum_probMass_mul_log_div_nonneg hac)]
  have hterm : ∀ y : S,
      probMass μs y * Real.log (probMass μs y / probMass p y) =
        probMass μs y * (-α * g y - Real.log Z) := fun y ↦ by
    by_cases hpy : probMass p y = 0
    · simp [hac y hpy]
    · have hdiv : probMass μs y / probMass p y = Real.exp (-α * g y) / Z := by
        dsimp [μs]; rw [probMass_gibbsTiltedProb, div_right_comm, mul_div_cancel_left₀ _ hpy]
      rw [hdiv, Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
  simp_rw [hterm]
  have hsum : ∑ y : S, probMass μs y * (-α * g y - Real.log Z) =
      -α * (∑ y : S, probMass μs y * g y) - Real.log Z := by
    have h1 : ∀ y : S, probMass μs y * (-α * g y - Real.log Z) =
        -α * (probMass μs y * g y) - probMass μs y * Real.log Z := fun _ ↦ by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_probMass, one_mul]
  rw [hsum, mul_sub]
  have hinv : α⁻¹ * (-α * ∑ y : S, probMass μs y * g y) = -(∑ y : S, probMass μs y * g y) := by
    rw [← mul_assoc, mul_neg, inv_mul_cancel₀ hα.ne', neg_one_mul]
  rw [hinv]; ring

/-- 1-step Gibbs variational lower bound (finite-KL `ℝ` version). -/
theorem neg_mul_log_sum_exp_le_add_toReal_klDiv (p μ : ProbabilityMeasure S) {α : ℝ} (hα : 0 < α)
    (g : S → ℝ) (hac : ∀ y : S, probMass p y = 0 → probMass μ y = 0) :
    -α⁻¹ * Real.log (∑ y : S, probMass p y * Real.exp (-α * g y)) ≤
      (∑ y : S, probMass μ y * g y) + α⁻¹ * (klDiv (μ : Measure S) (p : Measure S)).toReal := by
  set Z : ℝ := ∑ y : S, probMass p y * Real.exp (-α * g y)
  have hZ_pos : 0 < Z := sum_probMass_mul_exp_pos p α g
  let μs : ProbabilityMeasure S := gibbsTiltedProb p α g
  have hac_s : ∀ y : S, probMass μs y = 0 → probMass μ y = 0 :=
    fun y hy ↦ hac y ((probMass_gibbsTiltedProb_eq_zero_iff p α g y).mp hy)
  have hnonneg := sum_probMass_mul_log_div_nonneg hac_s
  have hident : ∀ y : S,
      probMass μ y * Real.log (probMass μ y / probMass μs y) =
        probMass μ y * Real.log (probMass μ y / probMass p y) +
          α * (probMass μ y * g y) + probMass μ y * Real.log Z := fun y ↦ by
    by_cases hμy : probMass μ y = 0
    · simp [hμy]
    · have hpy : probMass p y ≠ 0 := fun h0 ↦ hμy (hac y h0)
      have hμ_pos : 0 < probMass μ y := lt_of_le_of_ne (probMass_nonneg μ y) (Ne.symm hμy)
      have hp_pos : 0 < probMass p y := lt_of_le_of_ne (probMass_nonneg p y) (Ne.symm hpy)
      have hratio : probMass μ y / probMass μs y =
          (probMass μ y / probMass p y) * (Z / Real.exp (-α * g y)) := by
        dsimp [μs]; rw [probMass_gibbsTiltedProb]
        change probMass μ y / (probMass p y * Real.exp (-α * g y) / Z) = _
        field_simp [hpy, (Real.exp_pos (-α * g y)).ne', hZ_pos.ne']
      rw [hratio, Real.log_mul (div_pos hμ_pos hp_pos).ne' (div_pos hZ_pos (Real.exp_pos _)).ne',
        Real.log_div hZ_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
  simp_rw [hident, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_probMass,
    one_mul] at hnonneg
  rw [klDiv_probMeasure_eq_ofReal_sum hac,
    ENNReal.toReal_ofReal (sum_probMass_mul_log_div_nonneg hac)]
  have hmul := mul_le_mul_of_nonneg_left hnonneg (inv_pos.mpr hα).le
  rw [mul_zero, mul_add, mul_add, ← mul_assoc α⁻¹ α, inv_mul_cancel₀ hα.ne', one_mul] at hmul
  linarith

/-- Unconditional 1-step Gibbs variational lower bound in `EReal`. -/
theorem neg_mul_log_sum_exp_le_add_klDiv (p μ : ProbabilityMeasure S) {α : ℝ} (hα : 0 < α)
    (g : S → ℝ) :
    ((-α⁻¹ * Real.log (∑ y : S, probMass p y * Real.exp (-α * g y)) : ℝ) : EReal) ≤
      ((∑ y : S, probMass μ y * g y : ℝ) : EReal) +
        ((α⁻¹ : ℝ) : EReal) * ((klDiv (μ : Measure S) (p : Measure S) : ℝ≥0∞) : EReal) := by
  by_cases htop : klDiv (μ : Measure S) (p : Measure S) = ∞
  · rw [htop, EReal.coe_ennreal_top,
      EReal.mul_top_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hα)),
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  · have hac := (klDiv_probMeasure_ne_top_iff μ p).mp htop
    have hreal := neg_mul_log_sum_exp_le_add_toReal_klDiv p μ hα g hac
    rw [← ENNReal.ofReal_toReal htop, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul, ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr hreal

end FiniteGibbs

section DynamicProgramming

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Backward dynamic programming Bellman operator iterated `rem` steps from terminal payoff `Φ`. -/
noncomputable def bellmanIter (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (α : ℝ) (Φ : ∀ j : ℕ, (Fin (j + 1) → S) → ℝ) :
    ℕ → ∀ k : ℕ, (Fin (k + 1) → S) → ℝ
  | 0, k, u => Φ k u
  | rem + 1, k, u =>
      -α⁻¹ * Real.log (∑ y : S,
        probMass (kernelRowProb (G (empiricalMeasureOfFintype u)) (hG _) (u (Fin.last k))) y *
          Real.exp (-α * bellmanIter G hG α Φ rem (k + 1) (Fin.snoc (α := fun _ ↦ S) u y)))

/-- Backward dynamic programming value function $W_k(u)$ at horizon $n$ and step $k \le n$. -/
noncomputable def simcValueFun (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (n : ℕ) (F : ProbabilityMeasure S → ℝ) (k : ℕ)
    (u : Fin (k + 1) → S) : ℝ :=
  bellmanIter G hG (n : ℝ) (fun _ v ↦ F (empiricalMeasureOfFintype v)) (n - k) k u

omit [MeasurableSingletonClass S] in
@[simp] theorem simcValueFun_self (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (n : ℕ) (F : ProbabilityMeasure S → ℝ)
    (u : Fin (n + 1) → S) :
    simcValueFun G hG n F n u = F (empiricalMeasureOfFintype u) := by
  simp [simcValueFun, bellmanIter]

omit [MeasurableSingletonClass S] in
theorem simcValueFun_of_lt (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) {n k : ℕ} (hk : k < n) (F : ProbabilityMeasure S → ℝ)
    (u : Fin (k + 1) → S) :
    simcValueFun G hG n F k u =
      -(n : ℝ)⁻¹ * Real.log (∑ y : S,
        probMass (kernelRowProb (G (empiricalMeasureOfFintype u)) (hG _) (u (Fin.last k))) y *
          Real.exp (-(n : ℝ) * simcValueFun G hG n F (k + 1) (Fin.snoc (α := fun _ ↦ S) u y))) := by
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  dsimp [simcValueFun]; rw [hsub]; rfl

private theorem sum_simcPrefixPMF_exp_simcValueFun (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) {n : ℕ} (hn : 1 ≤ n) (x₀ : S)
    (F : ProbabilityMeasure S → ℝ) {k : ℕ} (hkn : k ≤ n) :
    (∑ u : Fin (k + 1) → S,
        (simcPrefixPMF G hG x₀ k u).toReal * Real.exp (-(n : ℝ) * simcValueFun G hG n F k u)) =
      ∑ w : Fin (n + 1) → S,
        (simcPrefixPMF G hG x₀ n w).toReal *
          Real.exp (-(n : ℝ) * F (empiricalMeasureOfFintype w)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  suffices ∀ m k : ℕ, k + m = n →
      (∑ u : Fin (k + 1) → S,
          (simcPrefixPMF G hG x₀ k u).toReal * Real.exp (-(n : ℝ) * simcValueFun G hG n F k u)) =
        ∑ w : Fin (n + 1) → S,
          (simcPrefixPMF G hG x₀ n w).toReal *
            Real.exp (-(n : ℝ) * F (empiricalMeasureOfFintype w)) from
    this (n - k) k (Nat.add_sub_of_le hkn)
  intro m
  induction m with
  | zero => intro k hk; subst hk; simp only [Nat.add_zero, simcValueFun_self]
  | succ m ih =>
    intro k hkm
    have hk_lt : k < n := by omega
    have hstep : ∀ u : Fin (k + 1) → S,
        Real.exp (-(n : ℝ) * simcValueFun G hG n F k u) =
          ∑ y : S, G (empiricalMeasureOfFintype u) (u (Fin.last k)) y *
            Real.exp (-(n : ℝ) *
              simcValueFun G hG n F (k + 1) (Fin.snoc (α := fun _ ↦ S) u y)) := fun u ↦ by
      rw [simcValueFun_of_lt G hG hk_lt F u, ← mul_assoc, neg_mul_neg,
        mul_inv_cancel₀ hn_pos.ne', one_mul,
        Real.exp_log (sum_probMass_mul_exp_pos _ (n : ℝ) _)]
      simp_rw [probMass_kernelRowProb]
    have hsnoc_pmf : ∀ (u : Fin (k + 1) → S) (y : S),
        (simcPrefixPMF G hG x₀ k u).toReal *
            G (empiricalMeasureOfFintype u) (u (Fin.last k)) y =
          (simcPrefixPMF G hG x₀ (k + 1) (Fin.snoc (α := fun _ ↦ S) u y)).toReal := fun u y ↦ by
      rw [simcPrefixPMF_succ_apply_snoc, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal ((hG _).nonneg _ _)]
    calc (∑ u : Fin (k + 1) → S,
            (simcPrefixPMF G hG x₀ k u).toReal *
              Real.exp (-(n : ℝ) * simcValueFun G hG n F k u))
        = ∑ u : Fin (k + 1) → S, ∑ y : S,
            (simcPrefixPMF G hG x₀ (k + 1) (Fin.snoc (α := fun _ ↦ S) u y)).toReal *
              Real.exp (-(n : ℝ) *
                simcValueFun G hG n F (k + 1) (Fin.snoc (α := fun _ ↦ S) u y)) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [hstep u, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by rw [← mul_assoc, hsnoc_pmf]
      _ = ∑ w : Fin (k + 2) → S,
            (simcPrefixPMF G hG x₀ (k + 1) w).toReal *
              Real.exp (-(n : ℝ) * simcValueFun G hG n F (k + 1) w) := by
          rw [← Fintype.sum_prod_type_right (fun p : S × (Fin (k + 1) → S) ↦
            (simcPrefixPMF G hG x₀ (k + 1) (Fin.snoc (α := fun _ ↦ S) p.2 p.1)).toReal *
              Real.exp (-(n : ℝ) * simcValueFun G hG n F (k + 1)
                (Fin.snoc (α := fun _ ↦ S) p.2 p.1)))]
          exact (Fin.snocEquiv (fun _ : Fin (k + 2) ↦ S)).sum_comp
            (fun w ↦ (simcPrefixPMF G hG x₀ (k + 1) w).toReal *
              Real.exp (-(n : ℝ) * simcValueFun G hG n F (k + 1) w))
      _ = ∑ w : Fin (n + 1) → S,
            (simcPrefixPMF G hG x₀ n w).toReal *
              Real.exp (-(n : ℝ) * F (empiricalMeasureOfFintype w)) := ih (k + 1) (by omega)

/-- Evaluation of `scaledNegLogLaplace` on $P.\text{map}(L^{n+1})$ via `simcValueFun` at $k = 0$. -/
theorem scaledNegLogLaplace_eq_simcValueFun_zero {Ω : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S]
    {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m)) {x₀ : S}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hX : IsSelfInteractingChain G x₀ P X) {n : ℕ} (hn : 1 ≤ n)
    {F : ProbabilityMeasure S → ℝ} (hFm : Measurable F) :
    scaledNegLogLaplace ((n : ℝ≥0)⁻¹)
        (P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) F =
      ((simcValueFun G hG n F 0 (fun _ ↦ x₀) : ℝ) : EReal) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [map_empiricalMeasure_eq_of_isSelfInteractingChain hG hX n, scaledNegLogLaplace_def]
  have hfun_meas : Measurable (fun m : ProbabilityMeasure S ↦
      ENNReal.ofReal (Real.exp (-F m / (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (hFm.neg.div_const _))
  rw [lintegral_map hfun_meas (measurable_empiricalMeasureOfFintype (κ := Fin (n + 1)) (α := S)),
    lintegral_fintype]
  have hterm : ∀ w : Fin (n + 1) → S,
      ENNReal.ofReal (Real.exp (-F (empiricalMeasureOfFintype w) / (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ))) *
          (simcPrefixPMF G hG x₀ n).toMeasure {w} =
        ENNReal.ofReal ((simcPrefixPMF G hG x₀ n w).toReal *
          Real.exp (-(n : ℝ) * F (empiricalMeasureOfFintype w))) := fun w ↦ by
    rw [(simcPrefixPMF G hG x₀ n).toMeasure_apply_singleton w (measurableSet_singleton w),
      NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul, mul_comm (-(F _)) (n : ℝ), mul_neg,
      neg_mul, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ w), mul_comm]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun w _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le),
    ← sum_simcPrefixPMF_exp_simcValueFun G hG hn x₀ F (Nat.zero_le n)]
  have hzero_sum : (∑ u : Fin 1 → S,
      (simcPrefixPMF G hG x₀ 0 u).toReal * Real.exp (-(n : ℝ) * simcValueFun G hG n F 0 u)) =
      Real.exp (-(n : ℝ) * simcValueFun G hG n F 0 (fun _ ↦ x₀)) := by
    rw [Fintype.sum_eq_single (fun _ : Fin 1 ↦ x₀)]
    · simp [simcPrefixPMF_zero]
    · intro u hu; simp [simcPrefixPMF_zero, hu]
  rw [hzero_sum, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, NNReal.coe_inv,
    NNReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_neg]
  congr 1; field_simp [hn_pos.ne']

private theorem integral_sum_mubar_snoc_eq {Ω' : Type*} [MeasurableSpace Ω'] {x₀ : S}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Xbar : ℕ → Ω' → S}
    {mubar : ℕ → Ω' → ProbabilityMeasure S}
    (hchain : IsAdaptedControlledChain x₀ P' Xbar mubar) (k : ℕ)
    (H : (Fin (k + 2) → S) → ℝ) :
    (∫ ω, (∑ y : S, probMass (mubar (k + 1) ω) y *
        H (Fin.snoc (α := fun _ ↦ S) (fun i : Fin (k + 1) ↦ Xbar i ω) y)) ∂P') =
      ∫ ω, H (fun i : Fin (k + 2) ↦ Xbar i ω) ∂P' := by
  classical
  obtain ⟨𝒢, h𝒢⟩ := hchain
  let πk : Ω' → (Fin (k + 1) → S) := fun ω i ↦ Xbar i ω
  let πk1 : Ω' → (Fin (k + 2) → S) := fun ω i ↦ Xbar i ω
  have hπk_𝒢 : Measurable[𝒢 k] πk := h𝒢.measurable_prefix k
  have hπk : Measurable πk := hπk_𝒢.mono (h𝒢.le_ambient k) le_rfl
  have hπk1 : Measurable πk1 := (h𝒢.measurable_prefix (k + 1)).mono (h𝒢.le_ambient (k + 1)) le_rfl
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ w : Fin (k + 2) → S, |H w| ≤ C :=
    ⟨Finset.univ.sup' ⟨fun _ ↦ x₀, Finset.mem_univ _⟩ (fun w ↦ |H w|),
      fun w ↦ Finset.le_sup' (fun v ↦ |H v|) (Finset.mem_univ w)⟩
  let B : (Fin (k + 1) → S) → Set Ω' := fun u ↦ {ω | πk ω = u}
  have hB_𝒢 : ∀ u, MeasurableSet[𝒢 k] (B u) := fun u ↦ hπk_𝒢 (measurableSet_singleton u)
  have hB_amb : ∀ u, MeasurableSet (B u) := fun u ↦ h𝒢.le_ambient k _ (hB_𝒢 u)
  have hint_uy : ∀ (u : Fin (k + 1) → S) (y : S),
      Integrable ((B u).indicator (fun ω' ↦ probMass (mubar (k + 1) ω') y *
        H (Fin.snoc (α := fun _ ↦ S) u y))) P' := fun u y ↦ by
    have hm : Measurable (fun ω' ↦ probMass (mubar (k + 1) ω') y *
        H (Fin.snoc (α := fun _ ↦ S) u y)) :=
      ((measurable_iff_forall_probMass.mp (h𝒢.measurable_mubar (k + 1))) y).mul measurable_const
    refine Integrable.indicator ⟨hm.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := max C 0) (Eventually.of_forall fun ω ↦ ?_)⟩ (hB_amb u)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (probMass_nonneg _ y)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (probMass_le_one _ y)).trans
      ((hC _).trans (le_max_left C 0))
  have hlhs_part : (fun ω ↦ ∑ y : S, probMass (mubar (k + 1) ω) y *
      H (Fin.snoc (α := fun _ ↦ S) (πk ω) y)) =
      fun ω ↦ ∑ u : Fin (k + 1) → S, ∑ y : S,
        (B u).indicator (fun ω' ↦ probMass (mubar (k + 1) ω') y *
          H (Fin.snoc (α := fun _ ↦ S) u y)) ω := funext fun ω ↦ by
    rw [Finset.sum_eq_single (πk ω)]; · simp [B]
    · intro u _ hu; simp [B, hu.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs_part, integral_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun y _ ↦ hint_uy u y]
  have hlhs_eval : ∀ u : Fin (k + 1) → S,
      (∫ ω, ∑ y : S, (B u).indicator (fun ω' ↦ probMass (mubar (k + 1) ω') y *
          H (Fin.snoc (α := fun _ ↦ S) u y)) ω ∂P') =
        ∑ y : S, P'.real (B u ∩ {ω | Xbar (k + 1) ω = y}) *
          H (Fin.snoc (α := fun _ ↦ S) u y) := fun u ↦ by
    rw [integral_finsetSum _ fun y _ ↦ hint_uy u y]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [integral_indicator (hB_amb u), integral_mul_const, h𝒢.condProb_step k y (B u) (hB_𝒢 u)]
  simp_rw [hlhs_eval]
  have hint_w : ∀ w : Fin (k + 2) → S,
      Integrable (fun ω ↦ ({w} : Set (Fin (k + 2) → S)).indicator (fun _ ↦ H w) (πk1 ω)) P' :=
    fun w ↦ by
      have heq : (fun ω ↦ ({w} : Set (Fin (k + 2) → S)).indicator (fun _ ↦ H w) (πk1 ω)) =
          (πk1 ⁻¹' {w}).indicator (fun _ ↦ H w) := by ext ω; simp [Set.indicator]
      rw [heq]; exact (integrable_const (H w)).indicator (hπk1 (measurableSet_singleton w))
  have hrhs_part : (fun ω ↦ H (πk1 ω)) = fun ω ↦ ∑ w : Fin (k + 2) → S,
      ({w} : Set (Fin (k + 2) → S)).indicator (fun _ ↦ H w) (πk1 ω) := funext fun ω ↦ by
    rw [Finset.sum_eq_single (πk1 ω)]; · simp
    · intro w _ hw; simp [hw.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrhs_part, integral_finsetSum _ fun w _ ↦ hint_w w]
  have hrhs_eval : ∀ w : Fin (k + 2) → S,
      (∫ ω, ({w} : Set (Fin (k + 2) → S)).indicator (fun _ ↦ H w) (πk1 ω) ∂P') =
        P'.real (πk1 ⁻¹' {w}) * H w := fun w ↦ by
    have heq : (fun ω ↦ ({w} : Set (Fin (k + 2) → S)).indicator (fun _ ↦ H w) (πk1 ω)) =
        (πk1 ⁻¹' {w}).indicator (fun _ ↦ H w) := by ext ω; simp [Set.indicator]
    rw [heq, integral_indicator (hπk1 (measurableSet_singleton w)), setIntegral_const, smul_eq_mul]
  simp_rw [hrhs_eval]
  rw [← (Fin.snocEquiv (fun _ : Fin (k + 2) ↦ S)).sum_comp
    (fun w ↦ P'.real (πk1 ⁻¹' {w}) * H w), Fintype.sum_prod_type_right _]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hpre_eq : πk1 ⁻¹' {Fin.snoc (α := fun _ ↦ S) u y} = B u ∩ {ω | Xbar (k + 1) ω = y} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      B, πk, πk1]
    exact ⟨fun h ↦ ⟨by ext i; simpa [Fin.snoc_castSucc] using congrFun h i.castSucc,
        by simpa [Fin.snoc_last] using congrFun h (Fin.last (k + 1))⟩,
      fun ⟨h1, h2⟩ ↦ funext (Fin.lastCases (by simpa [Fin.snoc_last] using h2)
        fun j ↦ by simpa [Fin.snoc_castSucc] using congrFun h1 j)⟩
  change P'.real (B u ∩ {ω | Xbar (k + 1) ω = y}) * H (Fin.snoc u y) =
    P'.real (πk1 ⁻¹' {Fin.snoc u y}) * H (Fin.snoc u y)
  rw [hpre_eq]

/-- Measurability of the step relative entropy along any adapted controlled chain. -/
theorem IsAdaptedControlledChain.measurable_step_klDiv {Ω' : Type*} [MeasurableSpace Ω']
    {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m)) {x₀ : S}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Xbar : ℕ → Ω' → S}
    {mubar : ℕ → Ω' → ProbabilityMeasure S}
    (hchain : IsAdaptedControlledChain x₀ P' Xbar mubar) (k : ℕ) :
    Measurable (fun ω ↦
      klDiv (mubar (k + 1) ω : Measure S)
        (kernelRowProb (G (empiricalMeasure (fun i ↦ Xbar i ω) k)) (hG _) (Xbar k ω) :
          Measure S)) := by
  let rowFn : (Fin (k + 1) → S) → ProbabilityMeasure S := fun u ↦
    kernelRowProb (G (empiricalMeasureOfFintype u)) (hG _) (u (Fin.last k))
  have hrow_meas : Measurable (fun ω ↦
      kernelRowProb (G (empiricalMeasure (fun i ↦ Xbar i ω) k)) (hG _) (Xbar k ω)) := by
    have heq : (fun ω ↦
        kernelRowProb (G (empiricalMeasure (fun i ↦ Xbar i ω) k)) (hG _) (Xbar k ω)) =
        rowFn ∘ fun ω (i : Fin (k + 1)) ↦ Xbar i ω := by
      ext ω; dsimp [rowFn]; rw [empiricalMeasure_eq_empiricalMeasureOfFintype]
    rw [heq]
    exact (Measurable.of_discrete (f := rowFn)).comp
      (measurable_pi_iff.mpr fun i ↦ hchain.measurable_step i.1)
  exact measurable_klDiv_probMeasure.comp ((hchain.measurable_mubar (k + 1)).prodMk hrow_meas)

/-- Shared dynamic programming telescoping helper: under finite total KL cost,
`W_0(x_0) ≤ E'[F(\bar L^{n+1})] + n⁻¹ E'[∑_{k < n} R(\bar\mu_{k+1} ‖
G(\bar L^{k+1})(\bar X_k, ·))]`, with equality when every step attains the 1-step Gibbs
identity. -/
private theorem simcValueFun_zero_le_and_eq_of_finite {Ω' : Type*} [MeasurableSpace Ω']
    {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m)) {x₀ : S}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Xbar : ℕ → Ω' → S}
    {mubar : ℕ → Ω' → ProbabilityMeasure S}
    (hchain : IsAdaptedControlledChain x₀ P' Xbar mubar) {n : ℕ} (hn : 1 ≤ n)
    (F : ProbabilityMeasure S → ℝ)
    (htop : (∫⁻ ω, ∑ k ∈ Finset.range n,
      klDiv (mubar (k + 1) ω : Measure S)
        (kernelRowProb (G (empiricalMeasure (fun i ↦ Xbar i ω) k)) (hG _) (Xbar k ω) :
          Measure S) ∂P') ≠ ∞) :
    let klTerm : ℕ → Ω' → ℝ≥0∞ := fun k ω ↦
      klDiv (mubar (k + 1) ω : Measure S)
        (kernelRowProb (G (empiricalMeasure (fun i ↦ Xbar i ω) k)) (hG _) (Xbar k ω) :
          Measure S)
    ((simcValueFun G hG n F 0 (fun _ ↦ x₀) : ℝ) : EReal) ≤
      ((∫ ω, F (empiricalMeasure (fun i ↦ Xbar i ω) n) ∂P' : ℝ) : EReal) +
        (((n : ℝ)⁻¹ : ℝ) : EReal) * ((∫⁻ ω, ∑ k ∈ Finset.range n, klTerm k ω ∂P' : ℝ≥0∞) : EReal) ∧
    ((∀ k < n, ∀ᵐ ω ∂P',
      simcValueFun G hG n F k (fun i : Fin (k + 1) ↦ Xbar i ω) =
        (∑ y : S, probMass (mubar (k + 1) ω) y *
          simcValueFun G hG n F (k + 1)
            (Fin.snoc (α := fun _ ↦ S) (fun i : Fin (k + 1) ↦ Xbar i ω) y)) +
          (n : ℝ)⁻¹ * (klTerm k ω).toReal) →
      ((simcValueFun G hG n F 0 (fun _ ↦ x₀) : ℝ) : EReal) =
        ((∫ ω, F (empiricalMeasure (fun i ↦ Xbar i ω) n) ∂P' : ℝ) : EReal) +
          (((n : ℝ)⁻¹ : ℝ) : EReal) *
            ((∫⁻ ω, ∑ k ∈ Finset.range n, klTerm k ω ∂P' : ℝ≥0∞) : EReal)) := by
  intro klTerm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hkl_meas : ∀ k, Measurable (klTerm k) := hchain.measurable_step_klDiv hG
  have hsum_lint : (∫⁻ ω, ∑ k ∈ Finset.range n, klTerm k ω ∂P') =
      ∑ k ∈ Finset.range n, ∫⁻ ω, klTerm k ω ∂P' := lintegral_finsetSum _ fun k _ ↦ hkl_meas k
  have hk_ne_top : ∀ k ∈ Finset.range n, (∫⁻ ω, klTerm k ω ∂P') ≠ ∞ := fun k hk hk_top ↦
    htop (hsum_lint.trans (ENNReal.sum_eq_top.mpr ⟨k, hk, hk_top⟩))
  have hk_int : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ (klTerm k ω).toReal) P' := fun k hk ↦
    integrable_toReal_of_lintegral_ne_top (hkl_meas k).aemeasurable (hk_ne_top k hk)
  have hk_ae : ∀ k ∈ Finset.range n, ∀ᵐ ω ∂P', klTerm k ω ≠ ∞ := fun k hk ↦
    ae_lt_top' (hkl_meas k).aemeasurable (hk_ne_top k hk) |>.mono fun _ h ↦ h.ne
  let W := simcValueFun G hG n F
  have hW_int : ∀ j : ℕ, Integrable (fun ω ↦ W j (fun i : Fin (j + 1) ↦ Xbar i ω)) P' := fun j ↦ by
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ u : Fin (j + 1) → S, |W j u| ≤ C :=
      ⟨Finset.univ.sup' ⟨fun _ ↦ x₀, Finset.mem_univ _⟩ (fun u ↦ |W j u|),
        fun u ↦ Finset.le_sup' (fun v ↦ |W j v|) (Finset.mem_univ u)⟩
    have hm : Measurable (fun ω ↦ W j (fun i : Fin (j + 1) ↦ Xbar i ω)) :=
      (Measurable.of_discrete (f := W j)).comp
        (measurable_pi_iff.mpr fun i ↦ hchain.measurable_step i.1)
    exact ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := max C 0)
      (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _ ▸ hC _).trans (le_max_left C 0))⟩
  have hfst_int : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ ∑ y : S, probMass (mubar (k + 1) ω) y *
      W (k + 1) (Fin.snoc (α := fun _ ↦ S) (fun i : Fin (k + 1) ↦ Xbar i ω) y)) P' := fun k _ ↦ by
    refine integrable_finsetSum _ fun y _ ↦ ?_
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ w : Fin (k + 2) → S, |W (k + 1) w| ≤ C :=
      ⟨Finset.univ.sup' ⟨fun _ ↦ x₀, Finset.mem_univ _⟩ (fun w ↦ |W (k + 1) w|),
        fun w ↦ Finset.le_sup' (fun v ↦ |W (k + 1) v|) (Finset.mem_univ w)⟩
    have hm1 : Measurable (fun ω ↦ probMass (mubar (k + 1) ω) y) :=
      (measurable_iff_forall_probMass.mp (hchain.measurable_mubar (k + 1))) y
    have hm2 : Measurable (fun ω ↦
        W (k + 1) (Fin.snoc (α := fun _ ↦ S) (fun i : Fin (k + 1) ↦ Xbar i ω) y)) :=
      (Measurable.of_discrete (f := fun u : Fin (k + 1) → S ↦
        W (k + 1) (Fin.snoc (α := fun _ ↦ S) u y))).comp
        (measurable_pi_iff.mpr fun i ↦ hchain.measurable_step i.1)
    refine ⟨(hm1.mul hm2).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := max C 0)
      (Eventually.of_forall fun ω ↦ ?_)⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (probMass_nonneg _ y)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (probMass_le_one _ y)).trans
      ((hC _).trans (le_max_left C 0))
  have hrhs_int_eq : ∀ k ∈ Finset.range n,
      (∫ ω, ((∑ y : S, probMass (mubar (k + 1) ω) y *
          W (k + 1) (Fin.snoc (α := fun _ ↦ S) (fun i : Fin (k + 1) ↦ Xbar i ω) y)) +
        (n : ℝ)⁻¹ * (klTerm k ω).toReal) ∂P') =
      (∫ ω, W (k + 1) (fun i : Fin (k + 2) ↦ Xbar i ω) ∂P') +
        (n : ℝ)⁻¹ * ∫ ω, (klTerm k ω).toReal ∂P' := fun k hk ↦ by
    rw [integral_add (hfst_int k hk) ((hk_int k hk).const_mul _),
      integral_sum_mubar_snoc_eq hchain k (W (k + 1)), integral_const_mul]
  have hW0_eq : (∫ ω, W 0 (fun i : Fin 1 ↦ Xbar i ω) ∂P') = W 0 (fun _ ↦ x₀) := by
    have hae0 : (fun ω ↦ W 0 (fun i : Fin 1 ↦ Xbar i ω)) =ᵐ[P'] fun _ ↦ W 0 (fun _ ↦ x₀) := by
      filter_upwards [hchain.init_ae] with ω hω
      congr 1; ext i; rw [Fin.eq_zero i]; exact hω
    rw [integral_congr_ae hae0, integral_const, probReal_univ, one_smul]
  have hWn_eq : (∫ ω, W n (fun i : Fin (n + 1) ↦ Xbar i ω) ∂P') =
      ∫ ω, F (empiricalMeasure (fun i ↦ Xbar i ω) n) ∂P' :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp [W]
      rw [simcValueFun_self, ← empiricalMeasure_eq_empiricalMeasureOfFintype (fun i ↦ Xbar i ω) n])
  have hlint_toReal : ((∫⁻ ω, ∑ k ∈ Finset.range n, klTerm k ω ∂P').toReal : ℝ) =
      ∑ k ∈ Finset.range n, ∫ ω, (klTerm k ω).toReal ∂P' := by
    rw [hsum_lint, ENNReal.toReal_sum fun k hk ↦ hk_ne_top k hk]
    exact Finset.sum_congr rfl fun k hk ↦
      (integral_toReal (hkl_meas k).aemeasurable
        (ae_lt_top' (hkl_meas k).aemeasurable (hk_ne_top k hk))).symm
  have hcoe_rhs : ((∫ ω, F (empiricalMeasure (fun i ↦ Xbar i ω) n) ∂P' : ℝ) : EReal) +
      (((n : ℝ)⁻¹ : ℝ) : EReal) * ((∫⁻ ω, ∑ k ∈ Finset.range n, klTerm k ω ∂P' : ℝ≥0∞) : EReal) =
      (((∫ ω, W n (fun i : Fin (n + 1) ↦ Xbar i ω) ∂P') +
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∫ ω, (klTerm k ω).toReal ∂P' : ℝ) : EReal) := by
    rw [← ENNReal.ofReal_toReal htop, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul, ← EReal.coe_add, hWn_eq, hlint_toReal]
  change ((W 0 (fun _ ↦ x₀) : ℝ) : EReal) ≤ _ ∧ (_ → ((W 0 (fun _ ↦ x₀) : ℝ) : EReal) = _)
  simp_rw [hcoe_rhs, ← hW0_eq]
  refine ⟨?_, fun heq_step ↦ ?_⟩
  · have hstep_le : ∀ k ∈ Finset.range n,
        (∫ ω, W k (fun i : Fin (k + 1) ↦ Xbar i ω) ∂P') ≤
          (∫ ω, W (k + 1) (fun i : Fin (k + 2) ↦ Xbar i ω) ∂P') +
            (n : ℝ)⁻¹ * ∫ ω, (klTerm k ω).toReal ∂P' := fun k hk ↦ by
      have hae_le : (fun ω ↦ W k (fun i : Fin (k + 1) ↦ Xbar i ω)) ≤ᵐ[P']
          fun ω ↦ (∑ y : S, probMass (mubar (k + 1) ω) y *
            W (k + 1) (Fin.snoc (α := fun _ ↦ S) (fun i : Fin (k + 1) ↦ Xbar i ω) y)) +
            (n : ℝ)⁻¹ * (klTerm k ω).toReal := by
        filter_upwards [hk_ae k hk] with ω hω
        dsimp [W]
        rw [simcValueFun_of_lt G hG (Finset.mem_range.mp hk) F,
          ← empiricalMeasure_eq_empiricalMeasureOfFintype (fun i ↦ Xbar i ω) k]
        exact neg_mul_log_sum_exp_le_add_toReal_klDiv _ _ hn_pos _
          ((klDiv_probMeasure_ne_top_iff _ _).mp hω)
      exact (integral_mono_ae (hW_int k) ((hfst_int k hk).add ((hk_int k hk).const_mul _))
        hae_le).trans_eq (hrhs_int_eq k hk)
    have htele : ∀ m ≤ n, (∫ ω, W 0 (fun i : Fin 1 ↦ Xbar i ω) ∂P') ≤
        (∫ ω, W m (fun i : Fin (m + 1) ↦ Xbar i ω) ∂P') +
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range m, ∫ ω, (klTerm k ω).toReal ∂P' := fun m hm ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 := ih (Nat.lt_of_succ_le hm).le
        have h2 := hstep_le m (Finset.mem_range.mpr hm)
        rw [Finset.sum_range_succ, mul_add]; linarith
    exact EReal.coe_le_coe_iff.mpr (htele n le_rfl)
  · have htele_eq : ∀ m ≤ n, (∫ ω, W 0 (fun i : Fin 1 ↦ Xbar i ω) ∂P') =
        (∫ ω, W m (fun i : Fin (m + 1) ↦ Xbar i ω) ∂P') +
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range m, ∫ ω, (klTerm k ω).toReal ∂P' := fun m hm ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep_eq : (∫ ω, W m (fun i : Fin (m + 1) ↦ Xbar i ω) ∂P') =
            (∫ ω, W (m + 1) (fun i : Fin (m + 2) ↦ Xbar i ω) ∂P') +
              (n : ℝ)⁻¹ * ∫ ω, (klTerm m ω).toReal ∂P' :=
          (integral_congr_ae (heq_step m hm)).trans
            (hrhs_int_eq m (Finset.mem_range.mpr hm))
        rw [ih (Nat.lt_of_succ_le hm).le, hstep_eq, Finset.sum_range_succ, mul_add]; ring
    exact EReal.coe_eq_coe_iff.mpr (htele_eq n le_rfl)

/-- **General Dupuis–Ellis discrete-time controlled upper bound**: for any self-interacting Markov
chain $(X_k)$, any $n \ge 1$, any measurable $F : \mathcal{P}(S) \to \mathbb{R}$, and any adapted
controlled chain $(\bar X_k, \bar\mu_k)$ on an arbitrary probability space $(\Omega', P')$,
`-n⁻¹ log E[exp(-n F(L^{n+1}))] ≤ E'[F(\bar L^{n+1})] + n⁻¹ E'[∑_{k < n} R(\bar\mu_{k+1} ‖
G(\bar L^{k+1})(\bar X_k, ·))]`. -/
theorem scaledNegLogLaplace_le_of_isAdaptedControlledChain {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S]
    {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) {x₀ : S} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → S} (hX : IsSelfInteractingChain G x₀ P X) {n : ℕ} (hn : 1 ≤ n)
    {F : ProbabilityMeasure S → ℝ} (hFm : Measurable F) {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Xbar : ℕ → Ω' → S} {mubar : ℕ → Ω' → ProbabilityMeasure S}
    (hchain : IsAdaptedControlledChain x₀ P' Xbar mubar) :
    scaledNegLogLaplace ((n : ℝ≥0)⁻¹)
        (P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) F ≤
      ((∫ ω, F (empiricalMeasure (fun i ↦ Xbar i ω) n) ∂P' : ℝ) : EReal) +
        (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ((∫⁻ ω, ∑ k ∈ Finset.range n,
              klDiv (mubar (k + 1) ω : Measure S)
                (kernelRowProb (G (empiricalMeasure (fun i ↦ Xbar i ω) k)) (hG _)
                  (Xbar k ω) : Measure S) ∂P' : ℝ≥0∞) : EReal) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [scaledNegLogLaplace_eq_simcValueFun_zero hG hX hn hFm]
  by_cases htop : (∫⁻ ω, ∑ k ∈ Finset.range n,
      klDiv (mubar (k + 1) ω : Measure S)
        (kernelRowProb (G (empiricalMeasure (fun i ↦ Xbar i ω) k)) (hG _) (Xbar k ω) :
          Measure S) ∂P') = ∞
  · rw [htop, EReal.coe_ennreal_top,
      EReal.mul_top_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hn_pos)),
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  · exact (simcValueFun_zero_le_and_eq_of_finite hG hchain hn F htop).1

/-- Optimal Gibbs-tilted feedback policy attaining the Dupuis–Ellis variational infimum at horizon
$n$. -/
noncomputable def optimalFeedbackPolicy (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (n : ℕ) (F : ProbabilityMeasure S → ℝ) :
    FeedbackPolicy S n :=
  fun k u ↦ gibbsTiltedProb
    (kernelRowProb (G (empiricalMeasureOfFintype u)) (hG _) (u (Fin.last k.1)))
    (n : ℝ) (fun y ↦ simcValueFun G hG n F (k.1 + 1) (Fin.snoc (α := fun _ ↦ S) u y))

/-- Under any compatible adjacency matrix $A \in \mathcal{A}$, `optimalFeedbackPolicy` belongs to
$\Theta^n$ (`IsSupportFeedbackPolicy A`). -/
theorem isSupportFeedbackPolicy_optimalFeedbackPolicy {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) {A : Matrix S S ℝ} (hA : IsCompatibleAdjacency G A)
    (n : ℕ) (F : ProbabilityMeasure S → ℝ) :
    IsSupportFeedbackPolicy A (optimalFeedbackPolicy G hG n F) := fun k u y hy ↦ by
  dsimp [optimalFeedbackPolicy]
  rw [probMass_gibbsTiltedProb_eq_zero_iff, probMass_kernelRowProb]
  exact hA.2 _ y (hA.1.notMem_posSupport_iff.mp hy) _

/-- Exact attainment of `scaledNegLogLaplace` at `optimalFeedbackPolicy` (with finite KL cost). -/
theorem scaledNegLogLaplace_eq_of_optimalFeedbackPolicy {Ω : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S]
    {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m)) {x₀ : S}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hX : IsSelfInteractingChain G x₀ P X) {n : ℕ} (hn : 1 ≤ n)
    {F : ProbabilityMeasure S → ℝ} (hFm : Measurable F) :
    let πs := optimalFeedbackPolicy G hG n F
    let P' := feedbackCanonicalLaw G hG x₀ πs
    let mubar := feedbackControlSeq G hG x₀ πs
    (∫⁻ ω, ∑ k ∈ Finset.range n,
        klDiv (mubar (k + 1) ω : Measure S)
          (kernelRowProb (G (empiricalMeasure ω k)) (hG _) (ω k) : Measure S) ∂P') ≠ ∞ ∧
      scaledNegLogLaplace ((n : ℝ≥0)⁻¹)
          (P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) F =
        ((∫ ω, F (empiricalMeasure ω n) ∂P' : ℝ) : EReal) +
          (((n : ℝ)⁻¹ : ℝ) : EReal) *
            ((∫⁻ ω, ∑ k ∈ Finset.range n,
                klDiv (mubar (k + 1) ω : Measure S)
                  (kernelRowProb (G (empiricalMeasure ω k)) (hG _) (ω k) : Measure S) ∂P' :
                ℝ≥0∞) : EReal) := by
  intro πs P' mubar
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hchain := isAdaptedControlledChain_feedbackCanonicalLaw G hG x₀ πs
  have hP'_prob : IsProbabilityMeasure P' :=
    instIsProbabilityMeasureFeedbackCanonicalLaw G hG x₀ πs
  let klTerm : ℕ → (ℕ → S) → ℝ≥0∞ := fun k ω ↦
    klDiv (mubar (k + 1) ω : Measure S)
      (kernelRowProb (G (empiricalMeasure ω k)) (hG _) (ω k) : Measure S)
  have hkl_meas : ∀ k, Measurable (klTerm k) := hchain.measurable_step_klDiv hG
  have hsum_ne_top : (∫⁻ ω, ∑ k ∈ Finset.range n, klTerm k ω ∂P') ≠ ∞ := by
    rw [lintegral_finsetSum _ fun k _ ↦ hkl_meas k]
    refine fun h ↦ ?_
    rcases ENNReal.sum_eq_top.mp h with ⟨k, hk, htop⟩
    have hk_lt := Finset.mem_range.mp hk
    let fk : (Fin (k + 1) → S) → ℝ≥0∞ := fun u ↦
      klDiv (πs ⟨k, hk_lt⟩ u : Measure S)
        (kernelRowProb (G (empiricalMeasureOfFintype u)) (hG _) (u (Fin.last k)) : Measure S)
    have hfk_fin : ∀ u, fk u ≠ ∞ := fun u ↦ klDiv_gibbsTiltedProb_ne_top _ _ _
    have hB_fin : Finset.univ.sup fk ≠ ∞ := by
      rw [ne_eq, Finset.sup_eq_top_iff]; push Not; exact fun u _ ↦ hfk_fin u
    have hle_B : ∀ ω : ℕ → S, klTerm k ω ≤ Finset.univ.sup fk := fun ω ↦ by
      have heq : klTerm k ω = fk (fun i : Fin (k + 1) ↦ ω i) := by
        dsimp [klTerm, fk, mubar]
        rw [feedbackControlSeq_succ_of_lt G hG x₀ πs hk_lt,
          empiricalMeasure_eq_empiricalMeasureOfFintype]
      rw [heq]; exact Finset.le_sup (Finset.mem_univ _)
    have hlint_le : (∫⁻ ω, klTerm k ω ∂P') ≤ Finset.univ.sup fk :=
      (lintegral_mono hle_B).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    exact absurd (lt_of_le_of_lt hlint_le hB_fin.lt_top) (by simp [htop])
  refine ⟨hsum_ne_top, ?_⟩
  rw [scaledNegLogLaplace_eq_simcValueFun_zero hG hX hn hFm]
  refine (simcValueFun_zero_le_and_eq_of_finite hG hchain hn F hsum_ne_top).2 fun k hk ↦ ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  dsimp [klTerm, mubar]
  rw [simcValueFun_of_lt G hG hk F, feedbackControlSeq_succ_of_lt G hG x₀ πs hk,
    empiricalMeasure_eq_empiricalMeasureOfFintype]
  exact neg_mul_log_sum_exp_eq_gibbsTiltedProb _ hn_pos _

/-- **Dupuis–Ellis discrete-time variational representation `\eqref{eq:varrep}`** over
$A_+$-supported feedback policies $\Theta^n$ when $A \in \mathcal{A}$. -/
theorem scaledNegLogLaplace_eq_iInf_feedbackPolicy {Ω : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S]
    {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m))
    {A : Matrix S S ℝ} (hA : IsCompatibleAdjacency G A) {x₀ : S} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → S} (hX : IsSelfInteractingChain G x₀ P X)
    {n : ℕ} (hn : 1 ≤ n) {F : ProbabilityMeasure S → ℝ} (hFm : Measurable F) :
    scaledNegLogLaplace ((n : ℝ≥0)⁻¹)
        (P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) F =
      ⨅ (π : FeedbackPolicy S n) (_ : IsSupportFeedbackPolicy A π),
        (((∫ ω, F (empiricalMeasure ω n) ∂feedbackCanonicalLaw G hG x₀ π : ℝ) : EReal) +
          (((n : ℝ)⁻¹ : ℝ) : EReal) *
            ((∫⁻ ω, ∑ k ∈ Finset.range n,
                klDiv
                  (prodProb (diracProba (ω k))
                    (feedbackControlSeq G hG x₀ π (k + 1) ω) : Measure (S × S))
                  (semiDirectProb (diracProba (ω k))
                    (G (empiricalMeasure ω k)) (hG _) : Measure (S × S))
              ∂feedbackCanonicalLaw G hG x₀ π : ℝ≥0∞) : EReal)) := by
  simp_rw [klDiv_prodProb_diracProba_semiDirectProb]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun π _ ↦ ?_
    exact scaledNegLogLaplace_le_of_isAdaptedControlledChain hG hX hn hFm
      (isAdaptedControlledChain_feedbackCanonicalLaw G hG x₀ π)
  · have hatt := (scaledNegLogLaplace_eq_of_optimalFeedbackPolicy hG hX hn hFm).2
    have hsupp := isSupportFeedbackPolicy_optimalFeedbackPolicy hG hA n F
    exact iInf₂_le_of_le (optimalFeedbackPolicy G hG n F) hsupp hatt.symm.le

end DynamicProgramming
end VariationalRepresentation
end Papers.arxiv_2304_01384
