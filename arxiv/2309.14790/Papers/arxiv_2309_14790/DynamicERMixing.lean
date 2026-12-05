module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Erb, "Bounds on Mixing Time for
   Time-Inhomogeneous Markov Chains", arXiv:2309.14790, https://arxiv.org/abs/2309.14790v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14790.DynamicERPiBounds
public import Papers.arxiv_2309_14790.RandomEnvironment

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Conductance Bound and Logarithmic Mixing Time Bounds for Dynamic Erdős–Rényi Walks

This module formalizes Sections 5.2 and 5.3 together with the main mixing-time theorem of Section 5
of Raphael Erb, *"Bounds on Mixing Time for Time-Inhomogeneous Markov Chains"*
(`arXiv:2309.14790v1`, `markovMixingBounds.tex`, lines 620–626 and
963–1113), under standard Lean axioms:

1. **Measurability of minimum mass and bottleneck parameter events** (`measurableSet_piMinEvent`,
   `measurableSet_thetaBoundEvent`): shows that the uniform lower-bound events on
   $\pi_t^{\mathrm{min}}$ and $\Theta_t$ over $0 \le t \le n$ are measurable on
   $\mathbb{Z} \to \mathrm{SimpleGraph}(\mathrm{Fin}\,n)$.
2. **Uniform lower bound on $\Theta_t$** (`thetaBoundProp`): combines stationary-window target
   distribution concentration (`piconcequation2`), two-sided degree regularity (`degreeLemma`), and
   single-graph large-set cut-edge and small-set internal-edge concentration to prove that
   $\Theta_t \ge \left(\frac{\alpha_1^*}{2\alpha_2^* - \alpha_1^*} \cdot
   \frac{\alpha_1^*}{32(\alpha_2^*)^2}\right)^2$ holds simultaneously for all $0 \le t \le n$ with
   probability tending to $1$.
3. **Logarithmic mixing-time upper bound** (`logUpperBound`): applies `probabilisticMainThCor` to
   obtain $t_{\mathrm{mix}}(\varepsilon, 0) \le c'(\log n + \log \varepsilon^{-1})$ with high
   probability for every $\varepsilon \in (0, 1)$, and establishes finite mixing-time existence
   (`whp_exists_mixingDist_le`) via `MainThCor`.
4. **Logarithmic mixing-time lower bound** (`logLowerBound`): uses dynamic reachability volume
   growth under maximum degree bounds (`dynamicReachable_card_le_pow`) and target-distribution
   upper bounds to show $t_{\mathrm{mix}}(\varepsilon, 0) \ge c \frac{\log n}{\log \log n}$ with
   high probability for every $\varepsilon \in (0, 1/2)$.

## Main declarations

* `measurableSet_piMinEvent`, `measurableSet_thetaBoundEvent`: measurability of the uniform
  $\pi_t^{\mathrm{min}}$ and $\Theta_t$ lower-bound events.
* `thetaBoundProp`: high-probability uniform lower bound on $\Theta_t$ for $0 \le t \le n$.
* `logUpperBound`: high-probability $O(\log n + \log \varepsilon^{-1})$ mixing-time upper bound.
* `whp_exists_mixingDist_le`: high-probability existence of a finite time achieving mixing
  distance at most $\varepsilon$.
* `logLowerBound`: high-probability $\Omega(\log n / \log \log n)$ mixing-time lower bound.

## Source correspondence

* `markovMixingBounds.tex`:
  * Section 5.2, Proposition 5.7 (`\label{thetaBoundProp}`, lines 963–1083): `thetaBoundProp`.
  * Section 5, Theorem 5.1 (`\label{logUpperBound}`, lines 620–626, 1084–1087): `logUpperBound`.
  * Section 5.3, Theorem 5.8 (`\label{logLowerBound}`, lines 1093–1113): `logLowerBound`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_14790

public section

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

/-! ### 1. Measurability of Conductance and Minimum-Mass Events -/

section Measurability

private lemma measurable_finset_inf' {Ω ι : Type*} [MeasurableSpace Ω]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.inf' hs (fun i ↦ f i ω)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa [Finset.inf'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have heq : (fun ω ↦ (s.cons a ha).inf' ⟨a, Finset.mem_cons_self a s⟩ (fun i ↦ f i ω)) =
        fun ω ↦ min (f a ω) (s.inf' hs (fun i ↦ f i ω)) := by
      ext ω
      exact Finset.inf'_cons (H := hs) (f := fun i ↦ f i ω)
    rw [heq]
    exact (hf a (Finset.mem_cons_self a s)).min
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma measurable_piMin (n : ℕ) [Nonempty (Fin n)] (t : ℤ) :
    Measurable (fun ω : ℤ → SimpleGraph (Fin n) ↦ piMin (erTargetDist n ω) t) := by
  have heq : (fun ω : ℤ → SimpleGraph (Fin n) ↦ piMin (erTargetDist n ω) t) =
      fun ω ↦ Finset.univ.inf' Finset.univ_nonempty (fun z : Fin n ↦ erTargetDist n ω t z) := by
    ext ω; rw [piMin_def]
  rw [heq]
  exact measurable_finset_inf' Finset.univ_nonempty fun z _ ↦ measurable_erTargetDist n t z

private lemma measurable_rateOfChange (n : ℕ) [Nonempty (Fin n)] (s : ℤ) :
    Measurable (fun ω : ℤ → SimpleGraph (Fin n) ↦
      rateOfChange (dynamicERWalkSeq ω) (erTargetDist n ω) s) := by
  have heq : (fun ω : ℤ → SimpleGraph (Fin n) ↦
        rateOfChange (dynamicERWalkSeq ω) (erTargetDist n ω) s) =
      fun ω ↦ Finset.univ.inf' Finset.univ_nonempty
        (fun z : Fin n ↦ erTargetDist n ω (s - 1) z / erTargetDist n ω s z) := by
    ext ω; rw [rateOfChange_def]
  rw [heq]
  exact measurable_finset_inf' Finset.univ_nonempty fun z _ ↦
    (measurable_erTargetDist n (s - 1) z).div (measurable_erTargetDist n s z)

private lemma measurable_stationaryFlowSet (n : ℕ) (t : ℤ) (A B : Finset (Fin n)) :
    Measurable (fun ω : ℤ → SimpleGraph (Fin n) ↦
      stationaryFlowSet (dynamicERWalkSeq ω) (erTargetDist n ω) t A B) := by
  have heq : (fun ω : ℤ → SimpleGraph (Fin n) ↦
        stationaryFlowSet (dynamicERWalkSeq ω) (erTargetDist n ω) t A B) =
      fun ω ↦ ∑ y ∈ B, ∑ x ∈ A, erTargetDist n ω t x * lazyGraphWalkMatrix (ω (t + 1)) x y := by
    ext ω; simp [stationaryFlowSet_apply, stationaryFlowPt_apply, dynamicERWalkSeq_def]
  rw [heq]
  exact Finset.measurable_sum B fun y _ ↦ Finset.measurable_sum A fun x _ ↦
    (measurable_erTargetDist n t x).mul
      ((show Measurable (fun G : SimpleGraph (Fin n) ↦ lazyGraphWalkMatrix G x y) from
          fun _ _ ↦ (Set.toFinite _).measurableSet).comp
        (measurable_pi_apply (t + 1)))

private lemma measurable_evoPhi (n : ℕ) (s : ℤ) (S : Finset (Fin n)) :
    Measurable (fun ω : ℤ → SimpleGraph (Fin n) ↦
      evoPhi (dynamicERWalkSeq ω) (erTargetDist n ω) s S) := by
  have heq : (fun ω : ℤ → SimpleGraph (Fin n) ↦
        evoPhi (dynamicERWalkSeq ω) (erTargetDist n ω) s S) =
      fun ω ↦
        (stationaryFlowSet (dynamicERWalkSeq ω) (erTargetDist n ω) (s - 1) S Sᶜ +
          stationaryFlowSet (dynamicERWalkSeq ω) (erTargetDist n ω) (s - 1) Sᶜ S) /
        (2 * ∑ z ∈ S, erTargetDist n ω (s - 1) z) := by
    ext ω; rw [evoPhi_def]
  rw [heq]
  exact ((measurable_stationaryFlowSet n (s - 1) S Sᶜ).add
    (measurable_stationaryFlowSet n (s - 1) Sᶜ S)).div
    (measurable_const.mul (Finset.measurable_sum S fun z _ ↦ measurable_erTargetDist n (s - 1) z))

private lemma measurable_bottleneckRatio (n : ℕ) (s : ℤ) :
    Measurable (fun ω : ℤ → SimpleGraph (Fin n) ↦
      bottleneckRatio (dynamicERWalkSeq ω) (erTargetDist n ω) s) := by
  classical
  let validOf : (ℤ → SimpleGraph (Fin n)) → Finset (Finset (Fin n)) := fun ω ↦
    Finset.univ.filter fun S : Finset (Fin n) ↦
      S.Nonempty ∧ ∑ z ∈ S, erTargetDist n ω (s - 1) z ≤ (1 / 2 : ℝ)
  let branch : Finset (Finset (Fin n)) → (ℤ → SimpleGraph (Fin n)) → ℝ := fun A ω ↦
    if h : A.Nonempty then A.inf' h (fun S ↦ evoPhi (dynamicERWalkSeq ω) (erTargetDist n ω) s S)
    else 1
  have hbranch_meas : ∀ A : Finset (Finset (Fin n)), Measurable (branch A) := fun A ↦ by
    dsimp only [branch]
    split_ifs with h
    · exact measurable_finset_inf' h fun S _ ↦ measurable_evoPhi n s S
    · exact measurable_const
  have hfiber_meas : ∀ A : Finset (Finset (Fin n)),
      MeasurableSet {ω : ℤ → SimpleGraph (Fin n) | validOf ω = A} := fun A ↦ by
    have heq : {ω : ℤ → SimpleGraph (Fin n) | validOf ω = A} =
        ⋂ S : Finset (Fin n),
          if S ∈ A then
            {ω | S.Nonempty ∧ ∑ z ∈ S, erTargetDist n ω (s - 1) z ≤ (1 / 2 : ℝ)}
          else
            {ω | ¬ (S.Nonempty ∧ ∑ z ∈ S, erTargetDist n ω (s - 1) z ≤ (1 / 2 : ℝ))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, validOf, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun h S ↦ ?_, fun h S ↦ ?_⟩
      · split_ifs with hS
        · exact (h S).mpr hS
        · exact fun hcond ↦ hS ((h S).mp hcond)
      · have hS := h S
        split_ifs at hS with hmem
        · exact ⟨fun _ ↦ hmem, fun _ ↦ hS⟩
        · exact ⟨fun hcond ↦ (hS hcond).elim, fun h' ↦ (hmem h').elim⟩
    rw [heq]
    refine MeasurableSet.iInter fun S ↦ ?_
    have hcond_meas : MeasurableSet
        {ω : ℤ → SimpleGraph (Fin n) |
          S.Nonempty ∧ ∑ z ∈ S, erTargetDist n ω (s - 1) z ≤ (1 / 2 : ℝ)} := by
      by_cases hS : S.Nonempty
      · have hset : {ω : ℤ → SimpleGraph (Fin n) |
            S.Nonempty ∧ ∑ z ∈ S, erTargetDist n ω (s - 1) z ≤ (1 / 2 : ℝ)} =
            (fun ω ↦ ∑ z ∈ S, erTargetDist n ω (s - 1) z) ⁻¹' Set.Iic (1 / 2 : ℝ) := by
          ext ω; simp [hS]
        rw [hset]
        exact measurableSet_Iic.preimage
          (Finset.measurable_sum S fun z _ ↦ measurable_erTargetDist n (s - 1) z)
      · have hset : {ω : ℤ → SimpleGraph (Fin n) |
            S.Nonempty ∧ ∑ z ∈ S, erTargetDist n ω (s - 1) z ≤ (1 / 2 : ℝ)} = ∅ := by
          ext ω; simp [hS]
        rw [hset]; exact MeasurableSet.empty
    split_ifs
    · exact hcond_meas
    · exact hcond_meas.compl
  intro U hU
  have hpre : (fun ω : ℤ → SimpleGraph (Fin n) ↦
        bottleneckRatio (dynamicERWalkSeq ω) (erTargetDist n ω) s) ⁻¹' U =
      ⋃ A : Finset (Finset (Fin n)),
        {ω | validOf ω = A} ∩ (branch A ⁻¹' U) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun hω ↦ ⟨validOf ω, rfl, ?_⟩, fun ⟨A, hA, hω⟩ ↦ ?_⟩
    · simpa only [branch, bottleneckRatio_def, validOf] using hω
    · rw [bottleneckRatio_def]
      simpa only [branch, ← hA] using hω
  rw [hpre]
  exact MeasurableSet.iUnion fun A ↦ (hfiber_meas A).inter (hbranch_meas A hU)

private lemma measurable_thetaSeq (n : ℕ) [Nonempty (Fin n)] (t : ℕ) :
    Measurable (fun ω : ℤ → SimpleGraph (Fin n) ↦
      thetaSeq (dynamicERWalkSeq ω) (erTargetDist n ω) t) := by
  have heq : (fun ω : ℤ → SimpleGraph (Fin n) ↦
        thetaSeq (dynamicERWalkSeq ω) (erTargetDist n ω) t) =
      fun ω ↦ (Finset.Icc 1 (max t 1)).inf' (Finset.nonempty_Icc.mpr (le_max_right t 1))
        fun s : ℕ ↦
          ((1 / 2 : ℝ) *
            (rateOfChange (dynamicERWalkSeq ω) (erTargetDist n ω) s /
              (1 - (1 / 2 : ℝ) * rateOfChange (dynamicERWalkSeq ω) (erTargetDist n ω) s)) *
            bottleneckRatio (dynamicERWalkSeq ω) (erTargetDist n ω) s) ^ 2 := by
    ext ω; rw [thetaSeq_def]
  rw [heq]
  refine measurable_finset_inf' _ fun s _ ↦ ?_
  have hg := measurable_rateOfChange n (s : ℤ)
  have hphi := measurable_bottleneckRatio n (s : ℤ)
  exact ((measurable_const.mul (hg.div (measurable_const.sub (measurable_const.mul hg)))).mul
    hphi).pow_const 2

/-- Measurability of the uniform lower-bound event on $\pi_t^{\mathrm{min}}$ over
$0 \le t \le n$. -/
theorem measurableSet_piMinEvent (n : ℕ) (c : ℝ) :
    MeasurableSet {ω : ℤ → SimpleGraph (Fin n) |
      ∀ [Nonempty (Fin n)] (t : ℕ), t ≤ n → c ≤ piMin (erTargetDist n ω) t} := by
  by_cases hn : 0 < n
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have heq : {ω : ℤ → SimpleGraph (Fin n) |
          ∀ [Nonempty (Fin n)] (t : ℕ), t ≤ n → c ≤ piMin (erTargetDist n ω) t} =
        ⋂ t ∈ Finset.Icc 0 n,
          (fun ω ↦ piMin (erTargetDist n ω) (t : ℤ)) ⁻¹' Set.Ici c := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici, Finset.mem_Icc,
        Nat.zero_le, true_and]
      exact ⟨fun h t ht ↦ h t ht, fun h _ t ht ↦ h t ht⟩
    rw [heq]
    exact Finset.measurableSet_biInter _ fun t _ ↦
      measurableSet_Ici.preimage (measurable_piMin n (t : ℤ))
  · have hemp : IsEmpty (Fin n) := ⟨fun x ↦ hn (Nat.lt_of_le_of_lt (Nat.zero_le x.val) x.isLt)⟩
    have heq : {ω : ℤ → SimpleGraph (Fin n) |
          ∀ [Nonempty (Fin n)] (t : ℕ), t ≤ n → c ≤ piMin (erTargetDist n ω) t} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro hne; exact (hemp.false (Classical.choice hne)).elim
    rw [heq]; exact MeasurableSet.univ

/-- Measurability of the uniform lower-bound event on $\Theta_t$ over $0 \le t \le n$. -/
theorem measurableSet_thetaBoundEvent (n : ℕ) (κ : ℝ) :
    MeasurableSet {ω : ℤ → SimpleGraph (Fin n) |
      ∀ [Nonempty (Fin n)] (t : ℕ), t ≤ n →
        κ ≤ thetaSeq (dynamicERWalkSeq ω) (erTargetDist n ω) t} := by
  by_cases hn : 0 < n
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have heq : {ω : ℤ → SimpleGraph (Fin n) |
          ∀ [Nonempty (Fin n)] (t : ℕ), t ≤ n →
            κ ≤ thetaSeq (dynamicERWalkSeq ω) (erTargetDist n ω) t} =
        ⋂ t ∈ Finset.Icc 0 n,
          (fun ω ↦ thetaSeq (dynamicERWalkSeq ω) (erTargetDist n ω) t) ⁻¹' Set.Ici κ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici, Finset.mem_Icc,
        Nat.zero_le, true_and]
      exact ⟨fun h t ht ↦ h t ht, fun h _ t ht ↦ h t ht⟩
    rw [heq]
    exact Finset.measurableSet_biInter _ fun t _ ↦
      measurableSet_Ici.preimage (measurable_thetaSeq n t)
  · have hemp : IsEmpty (Fin n) := ⟨fun x ↦ hn (Nat.lt_of_le_of_lt (Nat.zero_le x.val) x.isLt)⟩
    have heq : {ω : ℤ → SimpleGraph (Fin n) |
          ∀ [Nonempty (Fin n)] (t : ℕ), t ≤ n →
            κ ≤ thetaSeq (dynamicERWalkSeq ω) (erTargetDist n ω) t} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro hne; exact (hemp.false (Classical.choice hne)).elim
    rw [heq]; exact MeasurableSet.univ

end Measurability

/-! ### 2. Good Trajectory Event and Uniform Lower Bound on $\Theta_t$ -/

section ConductanceBound

private def erWindowEvent (n : ℕ) : Set (ℤ → SimpleGraph (Fin n)) :=
  {ω | ∀ t ∈ Finset.Icc 0 n, ∀ x : Fin n,
    erAlpha1Star / (n : ℝ) ≤ erTargetDist n ω (t : ℤ) x ∧
    erTargetDist n ω (t : ℤ) x ≤ erAlpha2Star / (n : ℝ)}

private def erDegAllEvent (η : ℝ) (n : ℕ) : Set (ℤ → SimpleGraph (Fin n)) :=
  ⋂ t ∈ Finset.Icc 1 n, eventD η n (t : ℤ)

private def erLargeCutEvent (η : ℝ) (n : ℕ) : Set (ℤ → SimpleGraph (Fin n)) :=
  ⋂ t ∈ Finset.Icc 1 n,
    {ω : ℤ → SimpleGraph (Fin n) | ∀ S : Finset (Fin n),
      (n : ℝ) / (η * Real.log (n : ℝ)) ≤ (S.card : ℝ) →
      (S.card : ℝ) ≤ (1 - 1 / (2 * erAlpha2Star)) * (n : ℝ) →
      (S.card : ℝ) * η * Real.log (n : ℝ) / (4 * erAlpha2Star) ≤
        (cutEdges (ω (t : ℤ)) S : ℝ)}

private def erSmallIntEvent (η : ℝ) (n : ℕ) : Set (ℤ → SimpleGraph (Fin n)) :=
  ⋂ t ∈ Finset.Icc 1 n,
    {ω : ℤ → SimpleGraph (Fin n) | ∀ S : Finset (Fin n),
      1 ≤ S.card →
      (S.card : ℝ) ≤ (n : ℝ) / (η * Real.log (n : ℝ)) →
      (internalEdges (ω (t : ℤ)) S : ℝ) ≤
        (S.card : ℝ) * Real.log (Real.log (n : ℝ))}

private def erGoodEvent (η : ℝ) (n : ℕ) : Set (ℤ → SimpleGraph (Fin n)) :=
  erWindowEvent n ∩ erDegAllEvent η n ∩ erLargeCutEvent η n ∩ erSmallIntEvent η n

private lemma measurableSet_erWindowEvent (n : ℕ) : MeasurableSet (erWindowEvent n) := by
  have heq : erWindowEvent n =
      ⋂ t ∈ Finset.Icc 0 n, ⋂ x : Fin n,
        (fun ω ↦ erTargetDist n ω (t : ℤ) x) ⁻¹'
          Set.Icc (erAlpha1Star / (n : ℝ)) (erAlpha2Star / (n : ℝ)) := by
    ext ω; simp [erWindowEvent, Set.mem_Icc]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun t _ ↦ MeasurableSet.iInter fun x ↦
    measurableSet_Icc.preimage (measurable_erTargetDist n (t : ℤ) x)

private lemma measurableSet_erDegAllEvent (η : ℝ) (n : ℕ) :
    MeasurableSet (erDegAllEvent η n) :=
  Finset.measurableSet_biInter _ fun t _ ↦ measurableSet_eventD η n (t : ℤ)

private lemma measurableSet_erLargeCutEvent (η : ℝ) (n : ℕ) :
    MeasurableSet (erLargeCutEvent η n) := by
  refine Finset.measurableSet_biInter _ fun t _ ↦ ?_
  have heq : {ω : ℤ → SimpleGraph (Fin n) | ∀ S : Finset (Fin n),
        (n : ℝ) / (η * Real.log (n : ℝ)) ≤ (S.card : ℝ) →
        (S.card : ℝ) ≤ (1 - 1 / (2 * erAlpha2Star)) * (n : ℝ) →
        (S.card : ℝ) * η * Real.log (n : ℝ) / (4 * erAlpha2Star) ≤
          (cutEdges (ω (t : ℤ)) S : ℝ)} =
      (fun ω : ℤ → SimpleGraph (Fin n) ↦ ω (t : ℤ)) ⁻¹'
        {G : SimpleGraph (Fin n) | ∀ S : Finset (Fin n),
          (n : ℝ) / (η * Real.log (n : ℝ)) ≤ (S.card : ℝ) →
          (S.card : ℝ) ≤ (1 - 1 / (2 * erAlpha2Star)) * (n : ℝ) →
          (S.card : ℝ) * η * Real.log (n : ℝ) / (4 * erAlpha2Star) ≤
            (cutEdges G S : ℝ)} := rfl
  rw [heq]
  exact (Set.toFinite _).measurableSet.preimage (measurable_pi_apply (t : ℤ))

private lemma measurableSet_erSmallIntEvent (η : ℝ) (n : ℕ) :
    MeasurableSet (erSmallIntEvent η n) := by
  refine Finset.measurableSet_biInter _ fun t _ ↦ ?_
  have heq : {ω : ℤ → SimpleGraph (Fin n) | ∀ S : Finset (Fin n),
        1 ≤ S.card →
        (S.card : ℝ) ≤ (n : ℝ) / (η * Real.log (n : ℝ)) →
        (internalEdges (ω (t : ℤ)) S : ℝ) ≤
          (S.card : ℝ) * Real.log (Real.log (n : ℝ))} =
      (fun ω : ℤ → SimpleGraph (Fin n) ↦ ω (t : ℤ)) ⁻¹'
        {G : SimpleGraph (Fin n) | ∀ S : Finset (Fin n),
          1 ≤ S.card →
          (S.card : ℝ) ≤ (n : ℝ) / (η * Real.log (n : ℝ)) →
          (internalEdges G S : ℝ) ≤
            (S.card : ℝ) * Real.log (Real.log (n : ℝ))} := rfl
  rw [heq]
  exact (Set.toFinite _).measurableSet.preimage (measurable_pi_apply (t : ℤ))

private lemma measurableSet_erGoodEvent (η : ℝ) (n : ℕ) : MeasurableSet (erGoodEvent η n) :=
  (((measurableSet_erWindowEvent n).inter (measurableSet_erDegAllEvent η n)).inter
    (measurableSet_erLargeCutEvent η n)).inter (measurableSet_erSmallIntEvent η n)

private lemma measureReal_inter_of_ae_full {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {E S : Set Ω} (hS : ∀ᵐ ω ∂μ, ω ∈ S) :
    μ.real (E ∩ S) = μ.real E := by
  have hSc : μ Sᶜ = 0 := ae_iff.mp hS
  have hle : μ E ≤ μ (E ∩ S) := by
    calc μ E ≤ μ ((E ∩ S) ∪ Sᶜ) := measure_mono fun ω hω ↦ by
          by_cases hs : ω ∈ S
          · exact Or.inl ⟨hω, hs⟩
          · exact Or.inr hs
      _ ≤ μ (E ∩ S) + μ Sᶜ := measure_union_le _ _
      _ = μ (E ∩ S) := by rw [hSc, add_zero]
  rw [measureReal_def, measureReal_def, le_antisymm (measure_mono Set.inter_subset_left) hle]

private lemma isStochasticMatrix_dynamicERWalkSeq {n : ℕ} (ω : ℤ → SimpleGraph (Fin n)) (s : ℤ) :
    IsStochasticMatrix (dynamicERWalkSeq ω s) := by
  rw [dynamicERWalkSeq_def]
  exact isStochasticMatrix_lazyGraphWalkMatrix (ω s)

private lemma dynamicERWalkSeq_self_ge_half {n : ℕ} (ω : ℤ → SimpleGraph (Fin n)) (s : ℤ)
    (x : Fin n) : (1 / 2 : ℝ) ≤ dynamicERWalkSeq ω s x x := by
  rw [dynamicERWalkSeq_def]
  exact lazyGraphWalkMatrix_self_ge_half (ω s) x

private lemma eventually_two_mul_log_log_le {η : ℝ} (hη : 50 < η) :
    ∀ᶠ n : ℕ in atTop,
      2 * Real.log (Real.log (n : ℝ)) ≤ erC1 η * Real.log (n : ℝ) / 2 := by
  have hη_pos : 0 < η := by linarith
  have hc1_pos : 0 < erC1 η := by rw [erC1_def]; positivity
  have hL_tend : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlo : (fun x : ℝ ↦ Real.log x) =o[atTop] (fun x : ℝ ↦ x) := Real.isLittleO_log_id_atTop
  have hbd : ∀ᶠ x : ℝ in atTop, Real.log x ≤ (erC1 η / 4) * x := by
    filter_upwards [hlo.bound (by positivity : (0 : ℝ) < erC1 η / 4),
      eventually_gt_atTop (1 : ℝ)] with x hx hx1
    rw [Real.norm_of_nonneg (Real.log_nonneg hx1.le), Real.norm_of_nonneg (by linarith)] at hx
    exact hx
  filter_upwards [hL_tend.eventually hbd] with n hn
  linarith

private lemma tendsto_dynamicERMeasure_erGoodEvent {η : ℝ} (hη : 50 < η) :
    Tendsto (fun n : ℕ ↦ (dynamicERMeasure η n).real (erGoodEvent η n)) atTop (𝓝 1) := by
  have hη_pos : 0 < η := by linarith
  obtain ⟨ρD, hρD, hdeg⟩ := degreeLemma hη
  have hlarge := binomialRandom_real_exists_largeSet_cutEdges_lt_le hη
    (erEdgeProb_eq_of_large hη_pos)
  have hsmall := binomialRandom_real_exists_smallSet_internalEdges_gt_le hη
    (erEdgeProb_eq_of_large hη_pos)
  have h1mρD : 0 < ρD - 1 := by rw [erBeta_def] at hρD; linarith
  have hβ_pos : 0 < erBeta := by rw [erBeta_def]; norm_num
  have htend_lb : Tendsto (fun n : ℕ ↦
      1 - ((n : ℝ) ^ (-erBeta) + (n : ℝ) ^ (-(ρD - 1)) +
        2 * (n : ℝ) ^ (-(13 / 10 : ℝ)))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-erBeta)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hβ_pos).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(ρD - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop h1mρD).comp tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(13 / 10 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 13 / 10)).comp tendsto_natCast_atTop_atTop
    have hsum := (h1.add h2).add ((tendsto_const_nhds (x := (2 : ℝ))).mul h3)
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hsum
    simpa using hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lb tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ measureReal_le_one)
  filter_upwards [piconcequation2 hη, hdeg, hlarge, hsmall, eventually_ge_atTop (2 : ℕ)] with
    n hpi hdeg_n hlarge_n hsmall_n hn2
  set μ := dynamicERMeasure η n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hE_compl : μ.real (erWindowEvent n)ᶜ ≤ (n : ℝ) ^ (-erBeta) := by
    rw [measureReal_compl (measurableSet_erWindowEvent n), probReal_univ]
    change 1 - (n : ℝ) ^ (-erBeta) ≤ μ.real (erWindowEvent n) at hpi
    linarith
  have hD_compl : μ.real (erDegAllEvent η n)ᶜ ≤ (n : ℝ) ^ (-(ρD - 1)) := by
    have hceq : (erDegAllEvent η n)ᶜ = ⋃ t ∈ Finset.Icc 1 n, (eventD η n (t : ℤ))ᶜ := by
      ext ω; simp [erDegAllEvent]
    rw [hceq]
    calc μ.real (⋃ t ∈ Finset.Icc 1 n, (eventD η n (t : ℤ))ᶜ)
        ≤ ∑ t ∈ Finset.Icc 1 n, μ.real (eventD η n (t : ℤ))ᶜ :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _t ∈ Finset.Icc 1 n, (n : ℝ) ^ (-ρD) :=
          Finset.sum_le_sum fun t _ ↦ hdeg_n (t : ℤ)
      _ = (n : ℝ) * (n : ℝ) ^ (-ρD) := by
          rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul]
      _ = (n : ℝ) ^ (-(ρD - 1)) := by
          nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hB_compl : μ.real (erLargeCutEvent η n)ᶜ ≤ (n : ℝ) ^ (-(13 / 10 : ℝ)) := by
    let badB : Set (SimpleGraph (Fin n)) :=
      {G | ∃ S : Finset (Fin n),
        (n : ℝ) / (η * Real.log (n : ℝ)) ≤ (S.card : ℝ) ∧
        (S.card : ℝ) ≤ (1 - 1 / (2 * (7 : ℝ))) * (n : ℝ) ∧
        (cutEdges G S : ℝ) < (S.card : ℝ) * η * Real.log (n : ℝ) / (4 * 7)}
    have hceq : (erLargeCutEvent η n)ᶜ =
        ⋃ t ∈ Finset.Icc 1 n, (fun ω : ℤ → SimpleGraph (Fin n) ↦ ω (t : ℤ)) ⁻¹' badB := by
      ext ω
      simp only [erLargeCutEvent, Set.mem_compl_iff, Set.mem_iInter, Set.mem_iUnion,
        Set.mem_preimage, Set.mem_ofPred_eq, badB, erAlpha2Star_def, not_forall, not_le,
        exists_prop]
    rw [hceq]
    calc μ.real (⋃ t ∈ Finset.Icc 1 n, (fun ω ↦ ω (t : ℤ)) ⁻¹' badB)
        ≤ ∑ t ∈ Finset.Icc 1 n, μ.real ((fun ω ↦ ω (t : ℤ)) ⁻¹' badB) :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ _t ∈ Finset.Icc 1 n, (G(Fin n, erEdgeProb η n)).real badB := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [measureReal_def,
            (measurePreserving_eval_dynamicERMeasure η n (t : ℤ)).measure_preimage
              (Set.toFinite badB).measurableSet.nullMeasurableSet,
            ← measureReal_def]
      _ ≤ ∑ _t ∈ Finset.Icc 1 n, (n : ℝ) ^ (-(23 / 10 : ℝ)) :=
          Finset.sum_le_sum fun _ _ ↦ hlarge_n
      _ = (n : ℝ) * (n : ℝ) ^ (-(23 / 10 : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul]
      _ = (n : ℝ) ^ (-(13 / 10 : ℝ)) := by
          nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hA_compl : μ.real (erSmallIntEvent η n)ᶜ ≤ (n : ℝ) ^ (-(13 / 10 : ℝ)) := by
    let badA : Set (SimpleGraph (Fin n)) :=
      {G | ∃ S : Finset (Fin n),
        1 ≤ S.card ∧
        (S.card : ℝ) ≤ (n : ℝ) / (η * Real.log (n : ℝ)) ∧
        (S.card : ℝ) * Real.log (Real.log (n : ℝ)) < (internalEdges G S : ℝ)}
    have hceq : (erSmallIntEvent η n)ᶜ =
        ⋃ t ∈ Finset.Icc 1 n, (fun ω : ℤ → SimpleGraph (Fin n) ↦ ω (t : ℤ)) ⁻¹' badA := by
      ext ω
      simp only [erSmallIntEvent, Set.mem_compl_iff, Set.mem_iInter, Set.mem_iUnion,
        Set.mem_preimage, Set.mem_ofPred_eq, badA, not_forall, not_le, exists_prop]
    rw [hceq]
    calc μ.real (⋃ t ∈ Finset.Icc 1 n, (fun ω ↦ ω (t : ℤ)) ⁻¹' badA)
        ≤ ∑ t ∈ Finset.Icc 1 n, μ.real ((fun ω ↦ ω (t : ℤ)) ⁻¹' badA) :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ _t ∈ Finset.Icc 1 n, (G(Fin n, erEdgeProb η n)).real badA := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [measureReal_def,
            (measurePreserving_eval_dynamicERMeasure η n (t : ℤ)).measure_preimage
              (Set.toFinite badA).measurableSet.nullMeasurableSet,
            ← measureReal_def]
      _ ≤ ∑ _t ∈ Finset.Icc 1 n, (n : ℝ) ^ (-(23 / 10 : ℝ)) :=
          Finset.sum_le_sum fun _ _ ↦ hsmall_n
      _ = (n : ℝ) * (n : ℝ) ^ (-(23 / 10 : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul]
      _ = (n : ℝ) ^ (-(13 / 10 : ℝ)) := by
          nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hG_compl : μ.real (erGoodEvent η n)ᶜ ≤
      μ.real (erWindowEvent n)ᶜ + μ.real (erDegAllEvent η n)ᶜ +
      μ.real (erLargeCutEvent η n)ᶜ + μ.real (erSmallIntEvent η n)ᶜ := by
    rw [erGoodEvent, Set.compl_inter, Set.compl_inter, Set.compl_inter]
    have h1 := measureReal_union_le (μ := μ)
      ((erWindowEvent n)ᶜ ∪ (erDegAllEvent η n)ᶜ ∪ (erLargeCutEvent η n)ᶜ)
      (erSmallIntEvent η n)ᶜ
    have h2 := measureReal_union_le (μ := μ)
      ((erWindowEvent n)ᶜ ∪ (erDegAllEvent η n)ᶜ) (erLargeCutEvent η n)ᶜ
    have h3 := measureReal_union_le (μ := μ) (erWindowEvent n)ᶜ (erDegAllEvent η n)ᶜ
    linarith
  have hcompl_eq : μ.real (erGoodEvent η n)ᶜ = 1 - μ.real (erGoodEvent η n) := by
    rw [measureReal_compl (measurableSet_erGoodEvent η n), probReal_univ]
  linarith

private lemma rateOfChange_factor_ge_of_erWindow {n s : ℕ} [Nonempty (Fin n)]
    {ω : ℤ → SimpleGraph (Fin n)} (hs : s ∈ Finset.Icc 1 n) (hE : ω ∈ erWindowEvent n)
    (hlim : ∀ u : ℤ, HasRankOneLimitAt (dynamicERWalkSeq ω) u (erTargetDist n ω u)) :
    erAlpha1Star / (2 * erAlpha2Star - erAlpha1Star) ≤
      (1 / 2 : ℝ) * (rateOfChange (dynamicERWalkSeq ω) (erTargetDist n ω) s /
        (1 - (1 / 2 : ℝ) * rateOfChange (dynamicERWalkSeq ω) (erTargetDist n ω) s)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := Fintype.card_pos_iff.mpr inferInstance |>.trans_eq (Fintype.card_fin n)
    exact_mod_cast this
  obtain ⟨hs1, hsn⟩ := Finset.mem_Icc.mp hs
  have hs_prev : s - 1 ∈ Finset.Icc 0 n := Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
  have hs_cur : s ∈ Finset.Icc 0 n := Finset.mem_Icc.mpr ⟨Nat.zero_le _, hsn⟩
  have ha1_pos : 0 < erAlpha1Star := by rw [erAlpha1Star_def]; norm_num
  have ha2_pos : 0 < erAlpha2Star := by rw [erAlpha2Star_def]; norm_num
  have hg_ge : erAlpha1Star / erAlpha2Star ≤
      rateOfChange (dynamicERWalkSeq ω) (erTargetDist n ω) (s : ℤ) := by
    rw [rateOfChange_def, Finset.le_inf'_iff]
    intro z _
    have hlo := (hE (s - 1) hs_prev z).1
    have hhi := (hE s hs_cur z).2
    have hpos_cur : 0 < erTargetDist n ω (s : ℤ) z :=
      lt_of_lt_of_le (div_pos ha1_pos hn_pos) (hE s hs_cur z).1
    have hcast : ((s : ℤ) - 1) = ((s - 1 : ℕ) : ℤ) := by omega
    rw [hcast]
    calc erAlpha1Star / erAlpha2Star
        = (erAlpha1Star / (n : ℝ)) / (erAlpha2Star / (n : ℝ)) := by
          field_simp [hn_pos.ne']
      _ ≤ erTargetDist n ω ((s - 1 : ℕ) : ℤ) z / (erAlpha2Star / (n : ℝ)) :=
          div_le_div_of_nonneg_right hlo (div_pos ha2_pos hn_pos).le
      _ ≤ erTargetDist n ω ((s - 1 : ℕ) : ℤ) z / erTargetDist n ω (s : ℤ) z :=
          div_le_div_of_nonneg_left (le_trans (div_pos ha1_pos hn_pos).le hlo) hpos_cur hhi
  have hg_le : rateOfChange (dynamicERWalkSeq ω) (erTargetDist n ω) (s : ℤ) ≤ 1 :=
    rateOfChange_le_one (dynamicERWalkSeq ω) hlim (s : ℤ)
  set g := rateOfChange (dynamicERWalkSeq ω) (erTargetDist n ω) (s : ℤ)
  have hden1 : 0 < 2 * erAlpha2Star - erAlpha1Star := by
    rw [erAlpha1Star_def, erAlpha2Star_def]; norm_num
  have hden2 : 0 < 1 - (1 / 2 : ℝ) * g := by linarith
  have hcross : erAlpha1Star * (1 - (1 / 2 : ℝ) * g) ≤
      (1 / 2 : ℝ) * g * (2 * erAlpha2Star - erAlpha1Star) := by
    have h1 : erAlpha1Star ≤ g * erAlpha2Star := (div_le_iff₀ ha2_pos).mp hg_ge
    linarith
  rw [mul_div_assoc', div_le_div_iff₀ hden1 hden2]
  linarith

private lemma card_le_of_sum_erTargetDist_le_half {n s : ℕ} {ω : ℤ → SimpleGraph (Fin n)}
    (hs : s ∈ Finset.Icc 1 n) (hE : ω ∈ erWindowEvent n)
    (hlim : ∀ u : ℤ, HasRankOneLimitAt (dynamicERWalkSeq ω) u (erTargetDist n ω u))
    {S : Finset (Fin n)} (hS : ∑ z ∈ S, erTargetDist n ω ((s : ℤ) - 1) z ≤ (1 / 2 : ℝ)) :
    (S.card : ℝ) ≤ (1 - 1 / (2 * erAlpha2Star)) * (n : ℝ) := by
  obtain ⟨hs1, hsn⟩ := Finset.mem_Icc.mp hs
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ha2_pos : 0 < erAlpha2Star := by rw [erAlpha2Star_def]; norm_num
  have hs_prev : s - 1 ∈ Finset.Icc 0 n := Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
  have hcast : ((s : ℤ) - 1) = ((s - 1 : ℕ) : ℤ) := by omega
  have hsum_compl : ∑ z ∈ Sᶜ, erTargetDist n ω ((s : ℤ) - 1) z ≤
      (Sᶜ.card : ℝ) * (erAlpha2Star / (n : ℝ)) := by
    calc ∑ z ∈ Sᶜ, erTargetDist n ω ((s : ℤ) - 1) z
        ≤ ∑ _z ∈ Sᶜ, (erAlpha2Star / (n : ℝ)) :=
          Finset.sum_le_sum fun z _ ↦ by rw [hcast]; exact (hE (s - 1) hs_prev z).2
      _ = (Sᶜ.card : ℝ) * (erAlpha2Star / (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_tot : ∑ z ∈ S, erTargetDist n ω ((s : ℤ) - 1) z +
      ∑ z ∈ Sᶜ, erTargetDist n ω ((s : ℤ) - 1) z = 1 := by
    rw [Finset.sum_add_sum_compl, (hlim ((s : ℤ) - 1)).1.sum_eq_one]
  have hhalf_le : (1 / 2 : ℝ) ≤ (Sᶜ.card : ℝ) * (erAlpha2Star / (n : ℝ)) := by linarith
  have hcard_compl : (n : ℝ) / (2 * erAlpha2Star) ≤ (Sᶜ.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hhalf_le hn_pos.le
    field_simp [hn_pos.ne'] at h1
    linarith
  have hcard_sum : (S.card : ℝ) + (Sᶜ.card : ℝ) = (n : ℝ) := by
    exact_mod_cast (Finset.card_add_card_compl S).trans (Fintype.card_fin n)
  have hsub : (1 - 1 / (2 * erAlpha2Star)) * (n : ℝ) =
      (n : ℝ) - (n : ℝ) / (2 * erAlpha2Star) := by ring
  linarith

private lemma stationaryFlowSet_ge_cutEdges {η : ℝ} {n s : ℕ} {ω : ℤ → SimpleGraph (Fin n)}
    (hs : s ∈ Finset.Icc 1 n) (hc1_pos : 0 < erC1 η * Real.log (n : ℝ))
    (hE : ω ∈ erWindowEvent n) (hD : ω ∈ eventD η n (s : ℤ))
    (S : Finset (Fin n)) :
    (erAlpha1Star / (2 * erC2 η * Real.log (n : ℝ) * (n : ℝ))) * (cutEdges (ω (s : ℤ)) S : ℝ) ≤
      stationaryFlowSet (dynamicERWalkSeq ω) (erTargetDist n ω) ((s : ℤ) - 1) S Sᶜ := by
  classical
  obtain ⟨hs1, hsn⟩ := Finset.mem_Icc.mp hs
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs_prev : s - 1 ∈ Finset.Icc 0 n := Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
  have hcast : ((s : ℤ) - 1) = ((s - 1 : ℕ) : ℤ) := by omega
  have hD_deg := (mem_eventD_iff (η := η) (n := n) (t := (s : ℤ)) (ω := ω)).mp hD
  have ha1_pos : 0 < erAlpha1Star := by rw [erAlpha1Star_def]; norm_num
  have hP_nn : ∀ x y : Fin n, 0 ≤ erTargetDist n ω ((s : ℤ) - 1) x *
      lazyGraphWalkMatrix (ω (s : ℤ)) x y := fun x y ↦
    mul_nonneg ((div_pos ha1_pos hn_pos).le.trans (by rw [hcast]; exact (hE (s - 1) hs_prev x).1))
      ((isStochasticMatrix_lazyGraphWalkMatrix (ω (s : ℤ))).nonneg x y)
  rw [stationaryFlowSet_apply]
  simp_rw [stationaryFlowPt_apply, sub_add_cancel, dynamicERWalkSeq_def]
  rw [Finset.sum_comm]
  calc (erAlpha1Star / (2 * erC2 η * Real.log (n : ℝ) * (n : ℝ))) *
        (cutEdges (ω (s : ℤ)) S : ℝ)
      = ∑ x ∈ S, ((Sᶜ.filter (fun y ↦ (ω (s : ℤ)).Adj x y)).card : ℝ) *
          (erAlpha1Star / (2 * erC2 η * Real.log (n : ℝ) * (n : ℝ))) := by
        rw [cutEdges_def, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
    _ ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ.filter (fun y ↦ (ω (s : ℤ)).Adj x y),
          erTargetDist n ω ((s : ℤ) - 1) x * lazyGraphWalkMatrix (ω (s : ℤ)) x y := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun y hy ↦ ?_
        have hadj : (ω (s : ℤ)).Adj x y := (Finset.mem_filter.mp hy).2
        have hdeg_pos : 0 < ((ω (s : ℤ)).degree x : ℝ) :=
          hc1_pos.trans_le (hD_deg x).1
        have hdeg_le : ((ω (s : ℤ)).degree x : ℝ) ≤ erC2 η * Real.log (n : ℝ) := (hD_deg x).2
        have hpi_ge : erAlpha1Star / (n : ℝ) ≤ erTargetDist n ω ((s : ℤ) - 1) x := by
          rw [hcast]; exact (hE (s - 1) hs_prev x).1
        rw [lazyGraphWalkMatrix_apply_of_adj (ω (s : ℤ)) hadj]
        have hstep_ge : 1 / (2 * erC2 η * Real.log (n : ℝ)) ≤
            1 / (2 * ((ω (s : ℤ)).degree x : ℝ)) := by
          rw [one_div_le_one_div (by linarith) (by linarith)]
          linarith
        have hstep_nn : 0 ≤ 1 / (2 * erC2 η * Real.log (n : ℝ)) :=
          one_div_nonneg.mpr (by linarith)
        have hmul := mul_le_mul hpi_ge hstep_ge hstep_nn
          ((div_pos ha1_pos hn_pos).le.trans hpi_ge)
        calc erAlpha1Star / (2 * erC2 η * Real.log (n : ℝ) * (n : ℝ))
            = (erAlpha1Star / (n : ℝ)) * (1 / (2 * erC2 η * Real.log (n : ℝ))) := by ring
          _ ≤ erTargetDist n ω ((s : ℤ) - 1) x * (1 / (2 * ((ω (s : ℤ)).degree x : ℝ))) := hmul
    _ ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ,
          erTargetDist n ω ((s : ℤ) - 1) x * lazyGraphWalkMatrix (ω (s : ℤ)) x y :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun y _ _ ↦ hP_nn x y

private lemma evoPhi_ge_of_erGoodEvent {η : ℝ} (hη : 50 < η) {n s : ℕ}
    {ω : ℤ → SimpleGraph (Fin n)} (hs : s ∈ Finset.Icc 1 n)
    (hlog_pos : 0 < Real.log (n : ℝ))
    (hll_le : 2 * Real.log (Real.log (n : ℝ)) ≤ erC1 η * Real.log (n : ℝ) / 2)
    (hgood : ω ∈ erGoodEvent η n)
    (hlim : ∀ u : ℤ, HasRankOneLimitAt (dynamicERWalkSeq ω) u (erTargetDist n ω u))
    {S : Finset (Fin n)} (hSne : S.Nonempty)
    (hShalf : ∑ z ∈ S, erTargetDist n ω ((s : ℤ) - 1) z ≤ (1 / 2 : ℝ)) :
    erAlpha1Star / (32 * erAlpha2Star ^ 2) ≤
      evoPhi (dynamicERWalkSeq ω) (erTargetDist n ω) (s : ℤ) S := by
  classical
  obtain ⟨⟨⟨hE, hDall⟩, hBall⟩, hAall⟩ := hgood
  have hD : ω ∈ eventD η n (s : ℤ) := Set.mem_iInter₂.mp hDall s hs
  have hB := Set.mem_iInter₂.mp hBall s hs
  have hA := Set.mem_iInter₂.mp hAall s hs
  obtain ⟨hs1, hsn⟩ := Finset.mem_Icc.mp hs
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hη_pos : 0 < η := by linarith
  have hc1_pos : 0 < erC1 η * Real.log (n : ℝ) := by rw [erC1_def]; positivity
  have hc2_pos' : 0 < erC2 η := by rw [erC2_def]; positivity
  have hc2_pos : 0 < erC2 η * Real.log (n : ℝ) := mul_pos hc2_pos' hlog_pos
  have ha1_pos : 0 < erAlpha1Star := by rw [erAlpha1Star_def]; norm_num
  have ha2_pos : 0 < erAlpha2Star := by rw [erAlpha2Star_def]; norm_num
  have hS_card_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSne.card_pos
  have hs_prev : s - 1 ∈ Finset.Icc 0 n := Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
  have hcast : ((s : ℤ) - 1) = ((s - 1 : ℕ) : ℤ) := by omega
  have hP_stoch : ∀ u : ℤ, IsStochasticMatrix (dynamicERWalkSeq ω u) := fun u ↦
    isStochasticMatrix_dynamicERWalkSeq ω u
  have hpiS_pos : 0 < ∑ z ∈ S, erTargetDist n ω ((s : ℤ) - 1) z := by
    have hlo : (S.card : ℝ) * (erAlpha1Star / (n : ℝ)) ≤
        ∑ z ∈ S, erTargetDist n ω ((s : ℤ) - 1) z := by
      calc (S.card : ℝ) * (erAlpha1Star / (n : ℝ))
          = ∑ _z ∈ S, (erAlpha1Star / (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ S, erTargetDist n ω ((s : ℤ) - 1) z :=
            Finset.sum_le_sum fun z _ ↦ by rw [hcast]; exact (hE (s - 1) hs_prev z).1
    exact lt_of_lt_of_le (by positivity) hlo
  have hpiS_le : ∑ z ∈ S, erTargetDist n ω ((s : ℤ) - 1) z ≤
      (S.card : ℝ) * (erAlpha2Star / (n : ℝ)) := by
    calc ∑ z ∈ S, erTargetDist n ω ((s : ℤ) - 1) z
        ≤ ∑ _z ∈ S, (erAlpha2Star / (n : ℝ)) :=
          Finset.sum_le_sum fun z _ ↦ by rw [hcast]; exact (hE (s - 1) hs_prev z).2
      _ = (S.card : ℝ) * (erAlpha2Star / (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hQ_ge := stationaryFlowSet_ge_cutEdges hs hc1_pos hE hD S
  have hQ_compl_nn : 0 ≤
      stationaryFlowSet (dynamicERWalkSeq ω) (erTargetDist n ω) ((s : ℤ) - 1) Sᶜ S :=
    stationaryFlowSet_nonneg hP_stoch hlim ((s : ℤ) - 1) Sᶜ S
  have hphi_cut :
      (erAlpha1Star / (4 * erAlpha2Star * erC2 η * Real.log (n : ℝ) * (S.card : ℝ))) *
          (cutEdges (ω (s : ℤ)) S : ℝ) ≤
        evoPhi (dynamicERWalkSeq ω) (erTargetDist n ω) (s : ℤ) S := by
    rw [evoPhi_def]
    have hnum_ge : (erAlpha1Star / (2 * erC2 η * Real.log (n : ℝ) * (n : ℝ))) *
        (cutEdges (ω (s : ℤ)) S : ℝ) ≤
        stationaryFlowSet (dynamicERWalkSeq ω) (erTargetDist n ω) ((s : ℤ) - 1) S Sᶜ +
          stationaryFlowSet (dynamicERWalkSeq ω) (erTargetDist n ω) ((s : ℤ) - 1) Sᶜ S := by
      linarith
    have hden_le : 2 * ∑ z ∈ S, erTargetDist n ω ((s : ℤ) - 1) z ≤
        2 * ((S.card : ℝ) * (erAlpha2Star / (n : ℝ))) := by linarith
    calc (erAlpha1Star / (4 * erAlpha2Star * erC2 η * Real.log (n : ℝ) * (S.card : ℝ))) *
          (cutEdges (ω (s : ℤ)) S : ℝ)
        = ((erAlpha1Star / (2 * erC2 η * Real.log (n : ℝ) * (n : ℝ))) *
            (cutEdges (ω (s : ℤ)) S : ℝ)) /
          (2 * ((S.card : ℝ) * (erAlpha2Star / (n : ℝ)))) := by
          field_simp [hn_pos.ne', hS_card_pos.ne', ha2_pos.ne', hc2_pos.ne']
          ring
      _ ≤ (stationaryFlowSet (dynamicERWalkSeq ω) (erTargetDist n ω) ((s : ℤ) - 1) S Sᶜ +
            stationaryFlowSet (dynamicERWalkSeq ω) (erTargetDist n ω) ((s : ℤ) - 1) Sᶜ S) /
          (2 * ((S.card : ℝ) * (erAlpha2Star / (n : ℝ)))) :=
          div_le_div_of_nonneg_right hnum_ge (by positivity)
      _ ≤ (stationaryFlowSet (dynamicERWalkSeq ω) (erTargetDist n ω) ((s : ℤ) - 1) S Sᶜ +
            stationaryFlowSet (dynamicERWalkSeq ω) (erTargetDist n ω) ((s : ℤ) - 1) Sᶜ S) /
          (2 * ∑ z ∈ S, erTargetDist n ω ((s : ℤ) - 1) z) :=
          div_le_div_of_nonneg_left (le_trans (by positivity) hnum_ge) (by positivity) hden_le
  by_cases hsmall : (S.card : ℝ) ≤ (n : ℝ) / (η * Real.log (n : ℝ))
  · have hD_deg := (mem_eventD_iff (η := η) (n := n) (t := (s : ℤ)) (ω := ω)).mp hD
    have hdeg_sum : (S.card : ℝ) * (erC1 η * Real.log (n : ℝ)) ≤
        ∑ x ∈ S, ((ω (s : ℤ)).degree x : ℝ) := by
      calc (S.card : ℝ) * (erC1 η * Real.log (n : ℝ))
          = ∑ _x ∈ S, (erC1 η * Real.log (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ S, ((ω (s : ℤ)).degree x : ℝ) := Finset.sum_le_sum fun x _ ↦ (hD_deg x).1
    have hhand : ∑ x ∈ S, ((ω (s : ℤ)).degree x : ℝ) =
        (cutEdges (ω (s : ℤ)) S : ℝ) + 2 * (internalEdges (ω (s : ℤ)) S : ℝ) := by
      exact_mod_cast sum_degree_eq_cutEdges_add_two_mul_internalEdges (ω (s : ℤ)) S
    have hint_le : (internalEdges (ω (s : ℤ)) S : ℝ) ≤
        (S.card : ℝ) * Real.log (Real.log (n : ℝ)) :=
      hA S hSne.card_pos hsmall
    have hcut_ge : (S.card : ℝ) * (erC1 η * Real.log (n : ℝ) / 2) ≤
        (cutEdges (ω (s : ℤ)) S : ℝ) := by
      have h1 : (S.card : ℝ) * (2 * Real.log (Real.log (n : ℝ))) ≤
          (S.card : ℝ) * (erC1 η * Real.log (n : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hll_le hS_card_pos.le
      linarith
    have hconst_cmp : erAlpha1Star / (32 * erAlpha2Star ^ 2) ≤
        erAlpha1Star * erC1 η / (8 * erAlpha2Star * erC2 η) := by
      rw [erAlpha1Star_def, erAlpha2Star_def, erC1_def, erC2_def]
      have hne : η ≠ 0 := hη_pos.ne'
      field_simp [hne]
      norm_num
    refine hconst_cmp.trans ((le_trans ?_ (mul_le_mul_of_nonneg_left hcut_ge (by positivity))).trans
      hphi_cut)
    have heq : (erAlpha1Star / (4 * erAlpha2Star * erC2 η * Real.log (n : ℝ) * (S.card : ℝ))) *
        ((S.card : ℝ) * (erC1 η * Real.log (n : ℝ) / 2)) =
        erAlpha1Star * erC1 η / (8 * erAlpha2Star * erC2 η) := by
      have hc2_ne : erC2 η ≠ 0 := by rw [erC2_def]; positivity
      field_simp [hS_card_pos.ne', hlog_pos.ne', ha2_pos.ne', hc2_ne]
      ring
    exact heq.ge
  · have hlo : (n : ℝ) / (η * Real.log (n : ℝ)) ≤ (S.card : ℝ) := le_of_not_ge hsmall
    have hhi : (S.card : ℝ) ≤ (1 - 1 / (2 * erAlpha2Star)) * (n : ℝ) :=
      card_le_of_sum_erTargetDist_le_half hs hE hlim hShalf
    have hcut_ge : (S.card : ℝ) * η * Real.log (n : ℝ) / (4 * erAlpha2Star) ≤
        (cutEdges (ω (s : ℤ)) S : ℝ) := hB S hlo hhi
    refine (le_trans ?_ (mul_le_mul_of_nonneg_left hcut_ge (by positivity))).trans hphi_cut
    have heq : (erAlpha1Star / (4 * erAlpha2Star * erC2 η * Real.log (n : ℝ) * (S.card : ℝ))) *
        ((S.card : ℝ) * η * Real.log (n : ℝ) / (4 * erAlpha2Star)) =
        erAlpha1Star / (32 * erAlpha2Star ^ 2) := by
      rw [erC2_def]
      field_simp [hS_card_pos.ne', hlog_pos.ne', ha2_pos.ne', hη_pos.ne']
      ring
    exact heq.ge

private lemma thetaSeq_ge_of_erGoodEvent {η : ℝ} (hη : 50 < η) {n : ℕ} [Nonempty (Fin n)]
    {ω : ℤ → SimpleGraph (Fin n)} (hn1 : 1 ≤ n)
    (hlog_pos : 0 < Real.log (n : ℝ))
    (hll_le : 2 * Real.log (Real.log (n : ℝ)) ≤ erC1 η * Real.log (n : ℝ) / 2)
    (hgood : ω ∈ erGoodEvent η n)
    (hlim : ∀ u : ℤ, HasRankOneLimitAt (dynamicERWalkSeq ω) u (erTargetDist n ω u))
    {t : ℕ} (ht : t ≤ n) :
    ((erAlpha1Star / (2 * erAlpha2Star - erAlpha1Star)) *
      (erAlpha1Star / (32 * erAlpha2Star ^ 2))) ^ 2 ≤
    thetaSeq (dynamicERWalkSeq ω) (erTargetDist n ω) t := by
  rw [thetaSeq_def, Finset.le_inf'_iff]
  intro s hs
  obtain ⟨hs1, hst⟩ := Finset.mem_Icc.mp hs
  have hsn : s ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hs1, hst.trans (max_le ht hn1)⟩
  have hg := rateOfChange_factor_ge_of_erWindow hsn hgood.1.1.1 hlim
  have hphi : erAlpha1Star / (32 * erAlpha2Star ^ 2) ≤
      bottleneckRatio (dynamicERWalkSeq ω) (erTargetDist n ω) (s : ℤ) := by
    rw [bottleneckRatio_def]
    dsimp only
    split_ifs with hvalid
    · rw [Finset.le_inf'_iff]
      intro S hS
      obtain ⟨_, hSne, hShalf⟩ := Finset.mem_filter.mp hS
      exact evoPhi_ge_of_erGoodEvent hη hsn hlog_pos hll_le hgood hlim hSne hShalf
    · rw [erAlpha1Star_def, erAlpha2Star_def]; norm_num
  have hc1_nn : 0 ≤ erAlpha1Star / (2 * erAlpha2Star - erAlpha1Star) := by
    rw [erAlpha1Star_def, erAlpha2Star_def]; norm_num
  have hc2_nn : 0 ≤ erAlpha1Star / (32 * erAlpha2Star ^ 2) := by
    rw [erAlpha1Star_def, erAlpha2Star_def]; norm_num
  exact pow_le_pow_left₀ (mul_nonneg hc1_nn hc2_nn) (mul_le_mul hg hphi hc2_nn (hc1_nn.trans hg)) 2

private lemma tendsto_dynamicERMeasure_of_erGoodEvent {η : ℝ} (hη : 50 < η)
    {E : ∀ n : ℕ, Set (ℤ → SimpleGraph (Fin n))}
    (hsub : ∀ᶠ n : ℕ in atTop,
      erGoodEvent η n ∩
        {ω | ∀ u : ℤ, HasRankOneLimitAt (dynamicERWalkSeq ω) u (erTargetDist n ω u)} ⊆ E n) :
    Tendsto (fun n : ℕ ↦ (dynamicERMeasure η n).real (E n)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_dynamicERMeasure_erGoodEvent hη)
    tendsto_const_nhds ?_ (Eventually.of_forall fun n ↦ measureReal_le_one)
  filter_upwards [ae_exists_hasRankOneLimitAt_dynamicER (by linarith : 0 < η), hsub] with
    n hae hsub_n
  have hae' : ∀ᵐ ω ∂dynamicERMeasure η n,
      ω ∈ {ω | ∀ u : ℤ, HasRankOneLimitAt (dynamicERWalkSeq ω) u (erTargetDist n ω u)} := hae
  rw [← measureReal_inter_of_ae_full hae']
  exact measureReal_mono hsub_n (measure_ne_top _ _)

/-- **Uniform high-probability lower bound on $\Theta_t$**: for $\eta > 50$, the dynamic
Erdős–Rényi lazy walk satisfies
$\Theta_t \ge \left(\frac{\alpha_1^*}{2\alpha_2^* - \alpha_1^*} \cdot
\frac{\alpha_1^*}{32(\alpha_2^*)^2}\right)^2$ simultaneously for all $t \in \{0, \dots, n\}$
with probability tending to $1$ as $n \to \infty$. -/
theorem thetaBoundProp {η : ℝ} (hη : 50 < η) :
    Filter.Tendsto (fun n : ℕ ↦ (dynamicERMeasure η n).real
      {ω | ∀ [Nonempty (Fin n)] (t : ℕ), t ≤ n →
        ((erAlpha1Star / (2 * erAlpha2Star - erAlpha1Star)) *
          (erAlpha1Star / (32 * erAlpha2Star ^ 2))) ^ 2 ≤
        thetaSeq (dynamicERWalkSeq ω) (erTargetDist n ω) t})
      Filter.atTop (nhds 1) := by
  refine tendsto_dynamicERMeasure_of_erGoodEvent hη ?_
  have hL_tend : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_two_mul_log_log_le hη, eventually_ge_atTop (2 : ℕ),
    (tendsto_atTop.mp hL_tend) 1] with n hll hn2 hL1
  rintro ω ⟨hgood, hlim⟩ hne t ht
  exact thetaSeq_ge_of_erGoodEvent hη (by omega) (by linarith) hll hgood hlim ht

end ConductanceBound

/-! ### 3. Logarithmic Mixing-Time Upper Bound -/

section UpperBound

private noncomputable def erThetaKappa : ℝ :=
  ((erAlpha1Star / (2 * erAlpha2Star - erAlpha1Star)) *
    (erAlpha1Star / (32 * erAlpha2Star ^ 2))) ^ 2

private lemma erThetaKappa_pos : 0 < erThetaKappa := by
  rw [erThetaKappa, erAlpha1Star_def, erAlpha2Star_def]; norm_num

private lemma tendsto_piMin_ge_inv_sq {η : ℝ} (hη : 50 < η) :
    Tendsto (fun n : ℕ ↦ (dynamicERMeasure η n).real
      {ω : ℤ → SimpleGraph (Fin n) |
        ∀ [Nonempty (Fin n)] (t : ℕ), t ≤ n →
          (n : ℝ) ^ (-(2 : ℝ)) ≤ piMin (erTargetDist n ω) t}) atTop (𝓝 1) := by
  have hβ_pos : 0 < erBeta := by rw [erBeta_def]; norm_num
  have hlb : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ) ^ (-erBeta)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_rpow_neg_atTop hβ_pos).comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ measureReal_le_one)
  filter_upwards [piconcequation2 hη, eventually_ge_atTop (500 : ℕ)] with n hpi hn500
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h500 : (500 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn500
  have hsub : erWindowEvent n ⊆
      {ω : ℤ → SimpleGraph (Fin n) |
        ∀ [Nonempty (Fin n)] (t : ℕ), t ≤ n →
          (n : ℝ) ^ (-(2 : ℝ)) ≤ piMin (erTargetDist n ω) t} := by
    intro ω hE hne t ht
    rw [piMin_def, Finset.le_inf'_iff]
    intro z _
    have hinv_le : (n : ℝ) ^ (-(2 : ℝ)) ≤ erAlpha1Star / (n : ℝ) := by
      rw [Real.rpow_neg hn_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        erAlpha1Star_def, show (1 / 500 : ℝ) / (n : ℝ) = ((500 : ℝ) * (n : ℝ))⁻¹ by
          field_simp [hn_pos.ne']]
      exact inv_anti₀ (by positivity) (by nlinarith)
    exact hinv_le.trans (hE t (Finset.mem_Icc.mpr ⟨Nat.zero_le t, ht⟩) z).1
  exact hpi.trans (measureReal_mono hsub (measure_ne_top _ _))

/-- **Logarithmic mixing-time upper bound for dynamic Erdős–Rényi walks**: for $\eta > 50$, there
exists a constant $c' > 0$ depending only on $\eta$ such that for every $\varepsilon \in (0, 1)$,
$t_{\mathrm{mix}}(\varepsilon, 0) \le c' (\log n + \log \varepsilon^{-1})$ holds with probability
tending to $1$ as $n \to \infty$. -/
theorem logUpperBound {η : ℝ} (hη : 50 < η) :
    ∃ c' > 0, ∀ ε : ℝ, 0 < ε → ε < 1 →
      Filter.Tendsto (fun n : ℕ ↦ (dynamicERMeasure η n).real
        {ω | (inhomogMixingTime (dynamicERWalkSeq ω) (erTargetDist n ω) ε 0 : ℝ) ≤
          c' * (Real.log (n : ℝ) + Real.log ε⁻¹)})
        Filter.atTop (nhds 1) := by
  have hκ_pos : 0 < erThetaKappa := erThetaKappa_pos
  refine ⟨1 + 4 / erThetaKappa, by positivity, fun ε hε0 hε1 ↦ ?_⟩
  have hcor := probabilisticMainThCor
    (Ω := fun n ↦ ℤ → SimpleGraph (Fin n))
    (μ := fun n ↦ dynamicERMeasure η n)
    (P := fun _ ω ↦ dynamicERWalkSeq ω)
    (π := fun n ω ↦ erTargetDist n ω)
    (Eventually.of_forall fun n ↦ ae_of_all _ fun ω s ↦
      isStochasticMatrix_dynamicERWalkSeq ω s)
    (Eventually.of_forall fun n ↦ ae_of_all _ fun ω s x ↦
      dynamicERWalkSeq_self_ge_half ω s x)
    (ae_exists_hasRankOneLimitAt_dynamicER (by linarith))
    (β := (2 : ℝ)) (κ := erThetaKappa) (by norm_num) hκ_pos
    (Eventually.of_forall fun n ↦
      (measurableSet_piMinEvent n ((n : ℝ) ^ (-(2 : ℝ)))).nullMeasurableSet)
    (Eventually.of_forall fun n ↦
      (measurableSet_thetaBoundEvent n erThetaKappa).nullMeasurableSet)
    (tendsto_piMin_ge_inv_sq hη)
    (thetaBoundProp hη)
    hε0 hε1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcor tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ measureReal_le_one)
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h3_le : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he3 : Real.exp 1 ≤ (n : ℝ) :=
      (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans h3_le
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he3
  have hlogε_pos : 0 < Real.log ε⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hε0, hε1⟩)
  have hlog_sq_le : Real.log ((n : ℝ) ^ (2 : ℝ) / 2) ≤ 2 * Real.log (n : ℝ) := by
    rw [Real.log_div (Real.rpow_pos_of_pos hn_pos 2).ne' two_ne_zero, Real.log_rpow hn_pos]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have hbd : 1 + (2 / erThetaKappa) * (Real.log ((n : ℝ) ^ (2 : ℝ) / 2) + Real.log ε⁻¹) ≤
      (1 + 4 / erThetaKappa) * (Real.log (n : ℝ) + Real.log ε⁻¹) := by
    have hmul : (2 / erThetaKappa) * (Real.log ((n : ℝ) ^ (2 : ℝ) / 2) + Real.log ε⁻¹) ≤
        (2 / erThetaKappa) * (2 * Real.log (n : ℝ) + Real.log ε⁻¹) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : 4 / erThetaKappa = 2 * (2 / erThetaKappa) := by ring
    have h2 : (2 / erThetaKappa) * (2 * Real.log (n : ℝ) + Real.log ε⁻¹) ≤
        (4 / erThetaKappa) * (Real.log (n : ℝ) + Real.log ε⁻¹) := by
      have hdiv_nn : 0 ≤ 2 / erThetaKappa := by positivity
      rw [h4]
      nlinarith
    linarith
  exact measureReal_mono (fun ω hω ↦ hω.trans hbd) (measure_ne_top _ _)

end UpperBound

/-! ### 4. Finite Mixing-Time Existence and Logarithmic Lower Bound -/

section LowerBound

private lemma eventually_mixingCeil_bounds {κ ε : ℝ} (hκ : 0 < κ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧
      0 < (2 / κ) * (Real.log ((n : ℝ) ^ (2 : ℝ) / 2) + Real.log ε⁻¹) ∧
      (2 / κ) * (Real.log ((n : ℝ) ^ (2 : ℝ) / 2) + Real.log ε⁻¹) ≤ (n : ℝ) := by
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hconst_div : Tendsto (fun n : ℕ ↦ Real.log ε⁻¹ / (n : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun n : ℕ ↦
      (2 / κ) * (2 * (Real.log (n : ℝ) / (n : ℝ)) + Real.log ε⁻¹ / (n : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ((tendsto_const_nhds.mul hlog_div).add hconst_div)
  filter_upwards [hratio.eventually (Iic_mem_nhds zero_lt_one),
    eventually_ge_atTop (2 : ℕ)] with n hle hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hlogε : 0 < Real.log ε⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hε0, hε1⟩)
  have hsq2 : (1 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) / 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
  have hlog_sq_nn : 0 ≤ Real.log ((n : ℝ) ^ (2 : ℝ) / 2) := Real.log_nonneg hsq2
  have hlog_sq_le : Real.log ((n : ℝ) ^ (2 : ℝ) / 2) ≤ 2 * Real.log (n : ℝ) := by
    rw [Real.log_div (Real.rpow_pos_of_pos hn_pos 2).ne' two_ne_zero, Real.log_rpow hn_pos]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  refine ⟨hn2, mul_pos (div_pos two_pos hκ) (by linarith), ?_⟩
  have h1 := mul_le_mul_of_nonneg_right hle hn_pos.le
  have h2 : (2 / κ) * (2 * (Real.log (n : ℝ) / (n : ℝ)) + Real.log ε⁻¹ / (n : ℝ)) * (n : ℝ) =
      (2 / κ) * (2 * Real.log (n : ℝ) + Real.log ε⁻¹) := by
    field_simp [hn_pos.ne']
  have h3 : (2 / κ) * (Real.log ((n : ℝ) ^ (2 : ℝ) / 2) + Real.log ε⁻¹) ≤
      (2 / κ) * (2 * Real.log (n : ℝ) + Real.log ε⁻¹) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_pos two_pos hκ).le
  linarith

private lemma exists_inhomogMixingDist_le_of_erGoodEvent {η ε : ℝ} (hη : 50 < η)
    (hε0 : 0 < ε) {n : ℕ} (hn500 : 500 ≤ n) (hlog_pos : 0 < Real.log (n : ℝ))
    (hll_le : 2 * Real.log (Real.log (n : ℝ)) ≤ erC1 η * Real.log (n : ℝ) / 2)
    (hM_pos : 0 < (2 / erThetaKappa) * (Real.log ((n : ℝ) ^ (2 : ℝ) / 2) + Real.log ε⁻¹))
    (hM_le : (2 / erThetaKappa) * (Real.log ((n : ℝ) ^ (2 : ℝ) / 2) + Real.log ε⁻¹) ≤ (n : ℝ))
    {ω : ℤ → SimpleGraph (Fin n)} (hgood : ω ∈ erGoodEvent η n)
    (hlim : ∀ u : ℤ, HasRankOneLimitAt (dynamicERWalkSeq ω) u (erTargetDist n ω u)) :
    ∃ t : ℕ, inhomogMixingDist (dynamicERWalkSeq ω) (erTargetDist n ω) 0 (t : ℤ) ≤ ε := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h500 : (500 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn500
  set M : ℝ := (2 / erThetaKappa) * (Real.log ((n : ℝ) ^ (2 : ℝ) / 2) + Real.log ε⁻¹)
  let t : ℕ := Nat.ceil M
  refine ⟨t, ?_⟩
  have ht_pos : 0 < t := Nat.ceil_pos.mpr hM_pos
  have ht_le_n : t ≤ n := Nat.ceil_le.mpr hM_le
  have hM_le_t : M ≤ (t : ℝ) := Nat.le_ceil M
  have hinv_le : (n : ℝ) ^ (-(2 : ℝ)) ≤ erAlpha1Star / (n : ℝ) := by
    rw [Real.rpow_neg hn_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      erAlpha1Star_def, show (1 / 500 : ℝ) / (n : ℝ) = ((500 : ℝ) * (n : ℝ))⁻¹ by
        field_simp [hn_pos.ne']]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hpiMin_ge : ∀ u : ℕ, u ≤ n → (n : ℝ) ^ (-(2 : ℝ)) ≤ piMin (erTargetDist n ω) (u : ℤ) :=
    fun u hu ↦ by
      rw [piMin_def, Finset.le_inf'_iff]
      intro z _
      exact hinv_le.trans (hgood.1.1.1 u (Finset.mem_Icc.mpr ⟨Nat.zero_le u, hu⟩) z).1
  have hpi0_min : (n : ℝ) ^ (-(2 : ℝ)) ≤ piMin (erTargetDist n ω) 0 := hpiMin_ge 0 (Nat.zero_le n)
  have hpit_min : (n : ℝ) ^ (-(2 : ℝ)) ≤ piMin (erTargetDist n ω) t := hpiMin_ge t ht_le_n
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos hn_pos (-2)
  have hpi0_pos : ∀ x : Fin n, 0 < erTargetDist n ω 0 x := fun x ↦
    lt_of_lt_of_le hrpow_pos (hpi0_min.trans (piMin_le (erTargetDist n ω) 0 x))
  have hθ_ge : erThetaKappa ≤ thetaSeq (dynamicERWalkSeq ω) (erTargetDist n ω) t :=
    thetaSeq_ge_of_erGoodEvent hη (by omega) hlog_pos hll_le hgood hlim ht_le_n
  have hθ_pos : 0 < thetaSeq (dynamicERWalkSeq ω) (erTargetDist n ω) t :=
    erThetaKappa_pos.trans_le hθ_ge
  have hsqrt_ge : (n : ℝ) ^ (-(2 : ℝ)) ≤
      Real.sqrt (piMin (erTargetDist n ω) 0 * piMin (erTargetDist n ω) t) := by
    have hsq : ((n : ℝ) ^ (-(2 : ℝ))) ^ 2 ≤
        piMin (erTargetDist n ω) 0 * piMin (erTargetDist n ω) t := by
      rw [sq]
      exact mul_le_mul hpi0_min hpit_min hrpow_pos.le (hrpow_pos.le.trans hpi0_min)
    calc (n : ℝ) ^ (-(2 : ℝ)) = Real.sqrt (((n : ℝ) ^ (-(2 : ℝ))) ^ 2) :=
          (Real.sqrt_sq hrpow_pos.le).symm
      _ ≤ Real.sqrt (piMin (erTargetDist n ω) 0 * piMin (erTargetDist n ω) t) :=
          Real.sqrt_le_sqrt hsq
  have harg_pos :
      0 < 1 / (2 * Real.sqrt (piMin (erTargetDist n ω) 0 * piMin (erTargetDist n ω) t)) :=
    one_div_pos.mpr (mul_pos two_pos (hrpow_pos.trans_le hsqrt_ge))
  have harg_le :
      1 / (2 * Real.sqrt (piMin (erTargetDist n ω) 0 * piMin (erTargetDist n ω) t)) ≤
        (n : ℝ) ^ (2 : ℝ) / 2 := by
    have h1 : 1 / (2 * Real.sqrt (piMin (erTargetDist n ω) 0 * piMin (erTargetDist n ω) t)) ≤
        1 / (2 * (n : ℝ) ^ (-(2 : ℝ))) :=
      one_div_le_one_div_of_le (mul_pos two_pos hrpow_pos)
        (mul_le_mul_of_nonneg_left hsqrt_ge (by norm_num))
    have h2 : 1 / (2 * (n : ℝ) ^ (-(2 : ℝ))) = (n : ℝ) ^ (2 : ℝ) / 2 := by
      rw [Real.rpow_neg hn_pos.le]
      field_simp [(Real.rpow_pos_of_pos hn_pos 2).ne']
    linarith
  have hlog_le :
      Real.log (1 / (2 * Real.sqrt (piMin (erTargetDist n ω) 0 * piMin (erTargetDist n ω) t))) +
        Real.log ε⁻¹ ≤ Real.log ((n : ℝ) ^ (2 : ℝ) / 2) + Real.log ε⁻¹ :=
    add_le_add (Real.log_le_log harg_pos harg_le) le_rfl
  have ht_bound :
      (t : ℝ) ≥ (2 / thetaSeq (dynamicERWalkSeq ω) (erTargetDist n ω) t) *
        (Real.log (1 / (2 * Real.sqrt
          (piMin (erTargetDist n ω) 0 * piMin (erTargetDist n ω) t))) + Real.log ε⁻¹) := by
    set L : ℝ :=
      Real.log (1 / (2 * Real.sqrt
        (piMin (erTargetDist n ω) 0 * piMin (erTargetDist n ω) t))) + Real.log ε⁻¹
    rcases le_or_gt L 0 with hL | hL
    · have hnonpos : (2 / thetaSeq (dynamicERWalkSeq ω) (erTargetDist n ω) t) * L ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_pos two_pos hθ_pos).le hL
      have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      linarith
    · have hdiv : 2 / thetaSeq (dynamicERWalkSeq ω) (erTargetDist n ω) t ≤ 2 / erThetaKappa :=
        div_le_div_of_nonneg_left (by norm_num) erThetaKappa_pos hθ_ge
      have hprod : (2 / thetaSeq (dynamicERWalkSeq ω) (erTargetDist n ω) t) * L ≤ M :=
        mul_le_mul hdiv hlog_le hL.le (div_pos two_pos erThetaKappa_pos).le
      exact hprod.trans hM_le_t
  exact MainThCor (isStochasticMatrix_dynamicERWalkSeq ω)
    (dynamicERWalkSeq_self_ge_half ω) hlim hpi0_pos hε0 ht_pos hθ_pos ht_bound

/-- **High-probability finite mixing-time attainment**: for $\eta > 50$ and
$\varepsilon \in (0, 1)$, the probability that there exists $t \in \mathbb{N}$ with
$d(0, t) \le \varepsilon$ tends to $1$ as $n \to \infty$. -/
theorem whp_exists_mixingDist_le {η : ℝ} (hη : 50 < η) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Filter.Tendsto (fun n : ℕ ↦ (dynamicERMeasure η n).real
      {ω | ∃ t : ℕ, inhomogMixingDist (dynamicERWalkSeq ω) (erTargetDist n ω) 0 t ≤ ε})
      Filter.atTop (nhds 1) := by
  refine tendsto_dynamicERMeasure_of_erGoodEvent hη ?_
  have hL_tend : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_two_mul_log_log_le hη,
    eventually_mixingCeil_bounds erThetaKappa_pos hε0 hε1,
    eventually_ge_atTop (500 : ℕ), (tendsto_atTop.mp hL_tend) 1] with
      n hll ⟨_, hM_pos, hM_le⟩ hn500 hL1
  rintro ω ⟨hgood, hlim⟩
  exact exists_inhomogMixingDist_le_of_erGoodEvent hη hε0 hn500 (by linarith) hll hM_pos hM_le
    hgood hlim

private lemma one_sub_sum_le_tvDistVec {V : Type*} [Fintype V]
    {μ ν : V → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν)
    {R : Finset V} (hsupp : ∀ y : V, y ∉ R → μ y = 0) :
    1 - ∑ y ∈ R, ν y ≤ tvDistVec μ ν := by
  classical
  have hμR : ∑ y ∈ R, μ y = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ R) (fun y _ hy ↦ hsupp y hy), hμ.sum_eq_one]
  have hνRc : ∑ y ∈ Rᶜ, ν y = 1 - ∑ y ∈ R, ν y := by
    linarith [Finset.sum_add_sum_compl R ν, hν.sum_eq_one]
  have hR_le : ∑ y ∈ R, (μ y - ν y) ≤ ∑ y ∈ R, |μ y - ν y| :=
    Finset.sum_le_sum fun y _ ↦ le_abs_self _
  have hRc_eq : ∑ y ∈ Rᶜ, |μ y - ν y| = ∑ y ∈ Rᶜ, ν y := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [hsupp y (Finset.mem_compl.mp hy), zero_sub, abs_neg, abs_of_nonneg (hν.nonneg y)]
  have htot : 2 * (1 - ∑ y ∈ R, ν y) ≤ ∑ y : V, |μ y - ν y| := by
    rw [← Finset.sum_add_sum_compl R (fun y ↦ |μ y - ν y|), hRc_eq, hνRc]
    rw [Finset.sum_sub_distrib, hμR] at hR_le
    linarith
  rw [tvDistVec_apply]
  linarith

private lemma eventually_reach_vol_lt {η : ℝ} (hη : 50 < η) :
    ∀ᶠ n : ℕ in atTop,
      let L := Real.log (n : ℝ)
      let LL := Real.log L
      let M := Nat.floor ((1 / 2 : ℝ) * (L / LL))
      M ≤ n ∧ (1 + erC2 η * L) ^ M < (n : ℝ) / (2 * erAlpha2Star) := by
  have hη_pos : 0 < η := by linarith
  have hL_tend : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL_tend : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL_tend
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    (tendsto_atTop.mp hL_tend) (max 1 (max (1 / erC2 η) (4 * Real.log (2 * erAlpha2Star) + 1))),
    (tendsto_atTop.mp hLL_tend) (max 1 (2 * Real.log (4 * η)))] with n hn3 hL_ge hLL_ge
  intro L LL M
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL1 : (1 : ℝ) ≤ L := (le_max_left _ _).trans hL_ge
  have hL_c2 : 1 / erC2 η ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
  have hL_a2 : 4 * Real.log (2 * erAlpha2Star) + 1 ≤ L :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge
  have hLL1 : (1 : ℝ) ≤ LL := (le_max_left _ _).trans hLL_ge
  have hLL_η : 2 * Real.log (4 * η) ≤ LL := (le_max_right _ _).trans hLL_ge
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL := by linarith
  have hc2_pos : 0 < erC2 η := by rw [erC2_def]; positivity
  have ha2_pos : 0 < erAlpha2Star := by rw [erAlpha2Star_def]; norm_num
  have hM_le_real : (M : ℝ) ≤ (1 / 2 : ℝ) * (L / LL) := Nat.floor_le (by positivity)
  have hM_le_n : M ≤ n := by
    have hlog_le_n : L ≤ (n : ℝ) := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    have hdiv_le : L / LL ≤ L := div_le_self hL_pos.le hLL1
    exact_mod_cast (by linarith : (M : ℝ) ≤ (n : ℝ))
  refine ⟨hM_le_n, ?_⟩
  have h1c2 : 1 ≤ erC2 η * L := (div_le_iff₀' hc2_pos).mp hL_c2
  have hbase_pos : 0 < 1 + erC2 η * L := by linarith
  have hbase_le : 1 + erC2 η * L ≤ 4 * η * L := by rw [erC2_def] at h1c2 ⊢; linarith
  have hlog_base_nn : 0 ≤ Real.log (1 + erC2 η * L) := Real.log_nonneg (by linarith)
  have hlog_base_le : Real.log (1 + erC2 η * L) ≤ (3 / 2 : ℝ) * LL := by
    have h1 : Real.log (1 + erC2 η * L) ≤ Real.log (4 * η * L) :=
      Real.log_le_log hbase_pos hbase_le
    rw [Real.log_mul (by positivity : (4 * η) ≠ 0) hL_pos.ne'] at h1
    change Real.log (1 + erC2 η * L) ≤ Real.log (4 * η) + LL at h1
    linarith
  have hlog_lhs_lt : Real.log ((1 + erC2 η * L) ^ M) < Real.log ((n : ℝ) / (2 * erAlpha2Star)) := by
    rw [Real.log_pow, Real.log_div hn_pos.ne' (by positivity : (2 * erAlpha2Star) ≠ 0)]
    have hprod : (M : ℝ) * Real.log (1 + erC2 η * L) ≤
        ((1 / 2 : ℝ) * (L / LL)) * ((3 / 2 : ℝ) * LL) :=
      mul_le_mul hM_le_real hlog_base_le hlog_base_nn (by positivity)
    have hcancel : ((1 / 2 : ℝ) * (L / LL)) * ((3 / 2 : ℝ) * LL) = (3 / 4 : ℝ) * L := by
      field_simp [hLL_pos.ne']; ring
    linarith
  have hexp := Real.exp_lt_exp.mpr hlog_lhs_lt
  rwa [Real.exp_log (pow_pos hbase_pos M), Real.exp_log (div_pos hn_pos (by positivity))] at hexp

private lemma half_lt_inhomogMixingDist_of_erGoodEvent {η : ℝ} {n M k : ℕ}
    (hn_pos : 0 < n) (hMn : M ≤ n) (hkM : k ≤ M)
    (hη_pos : 0 < η)
    (hvol : (1 + erC2 η * Real.log (n : ℝ)) ^ M < (n : ℝ) / (2 * erAlpha2Star))
    {ω : ℤ → SimpleGraph (Fin n)} (hgood : ω ∈ erGoodEvent η n)
    (hlim : ∀ u : ℤ, HasRankOneLimitAt (dynamicERWalkSeq ω) u (erTargetDist n ω u)) :
    (1 / 2 : ℝ) < inhomogMixingDist (dynamicERWalkSeq ω) (erTargetDist n ω) 0 (k : ℤ) := by
  classical
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have ha2_pos : 0 < erAlpha2Star := by rw [erAlpha2Star_def]; norm_num
  have hc2_nn : 0 ≤ erC2 η * Real.log (n : ℝ) := by rw [erC2_def]; positivity
  let x₀ : Fin n := ⟨0, hn_pos⟩
  let R : Finset (Fin n) := dynamicReachable ω 0 x₀ k
  let D : ℕ := Nat.floor (erC2 η * Real.log (n : ℝ))
  have hdeg : ∀ j < k, ∀ v : Fin n, (ω (0 + (j : ℤ) + 1)).degree v ≤ D := by
    intro j hj v
    have hs_Icc : j + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hD := Set.mem_iInter₂.mp hgood.1.1.2 (j + 1) hs_Icc
    have hD_deg := (mem_eventD_iff (η := η) (n := n) (t := ((j + 1 : ℕ) : ℤ)) (ω := ω)).mp hD
    have hcast : (0 : ℤ) + (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by omega
    rw [hcast]
    exact Nat.le_floor (hD_deg v).2
  have hR_card : (R.card : ℝ) < (n : ℝ) / (2 * erAlpha2Star) := by
    have h1 : (R.card : ℝ) ≤ ((D : ℝ) + 1) ^ k := by
      exact_mod_cast dynamicReachable_card_le_pow ω 0 x₀ k D hdeg
    have hD_le : (D : ℝ) ≤ erC2 η * Real.log (n : ℝ) := Nat.floor_le hc2_nn
    have h2 : ((D : ℝ) + 1) ^ k ≤ (1 + erC2 η * Real.log (n : ℝ)) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    have h3 : (1 + erC2 η * Real.log (n : ℝ)) ^ k ≤ (1 + erC2 η * Real.log (n : ℝ)) ^ M :=
      pow_le_pow_right₀ (by linarith) hkM
    exact (h1.trans (h2.trans h3)).trans_lt hvol
  have hsupp : ∀ y : Fin n, y ∉ R →
      inhomogTransition (dynamicERWalkSeq ω) 0 (k : ℤ) x₀ y = 0 := by
    intro y hy
    have h0 := inhomogTransition_eq_zero_of_notMem_dynamicReachable ω (dynamicERWalkSeq ω) 0 x₀ k
      (fun j _ z v hne hnadj ↦ by
        rw [dynamicERWalkSeq_def]
        exact lazyGraphWalkMatrix_apply_of_not_adj (ω (0 + (j : ℤ) + 1)) hne hnadj) hy
    simpa only [zero_add] using h0
  have hP_stoch := isStochasticMatrix_inhomogTransition
    (isStochasticMatrix_dynamicERWalkSeq ω) 0 (k : ℤ)
  have htv_ge : 1 - ∑ y ∈ R, erTargetDist n ω (k : ℤ) y ≤
      tvDistVec (inhomogTransition (dynamicERWalkSeq ω) 0 (k : ℤ) x₀) (erTargetDist n ω (k : ℤ)) :=
    one_sub_sum_le_tvDistVec ⟨hP_stoch.nonneg x₀, hP_stoch.row_sum x₀⟩ (hlim (k : ℤ)).1 hsupp
  have hsum_R_lt : ∑ y ∈ R, erTargetDist n ω (k : ℤ) y < (1 / 2 : ℝ) := by
    have hle : ∑ y ∈ R, erTargetDist n ω (k : ℤ) y ≤ (R.card : ℝ) * (erAlpha2Star / (n : ℝ)) := by
      calc ∑ y ∈ R, erTargetDist n ω (k : ℤ) y
          ≤ ∑ _y ∈ R, (erAlpha2Star / (n : ℝ)) := Finset.sum_le_sum fun y _ ↦
            (hgood.1.1.1 k (Finset.mem_Icc.mpr ⟨Nat.zero_le k, hkM.trans hMn⟩) y).2
        _ = (R.card : ℝ) * (erAlpha2Star / (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hlt : (R.card : ℝ) * (erAlpha2Star / (n : ℝ)) <
        ((n : ℝ) / (2 * erAlpha2Star)) * (erAlpha2Star / (n : ℝ)) :=
      mul_lt_mul_of_pos_right hR_card (div_pos ha2_pos hn_rpos)
    have hhalf : ((n : ℝ) / (2 * erAlpha2Star)) * (erAlpha2Star / (n : ℝ)) = (1 / 2 : ℝ) := by
      field_simp [hn_rpos.ne', ha2_pos.ne']
    linarith
  have hdist_ge := tvDistVec_inhomogTransition_le_inhomogMixingDist
    (dynamicERWalkSeq ω) (erTargetDist n ω) 0 (k : ℤ) x₀
  linarith

/-- **Logarithmic mixing-time lower bound for dynamic Erdős–Rényi walks**: for $\eta > 50$ and
$\varepsilon \in (0, 1/2)$, there exists $c > 0$ such that
$t_{\mathrm{mix}}(\varepsilon, 0) \ge c \frac{\log n}{\log \log n}$ holds with probability tending
to $1$ as $n \to \infty$. -/
theorem logLowerBound {η : ℝ} (hη : 50 < η) {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    ∃ c > 0, Filter.Tendsto (fun n : ℕ ↦ (dynamicERMeasure η n).real
      {ω | c * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
        (inhomogMixingTime (dynamicERWalkSeq ω) (erTargetDist n ω) ε 0 : ℝ)})
      Filter.atTop (nhds 1) := by
  refine ⟨1 / 2, by norm_num, tendsto_dynamicERMeasure_of_erGoodEvent hη ?_⟩
  have hη_pos : 0 < η := by linarith
  have hε1 : ε < 1 := by linarith
  have hL_tend : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_two_mul_log_log_le hη,
    eventually_mixingCeil_bounds erThetaKappa_pos hε0 hε1,
    eventually_reach_vol_lt hη, eventually_ge_atTop (500 : ℕ),
    (tendsto_atTop.mp hL_tend) 1] with n hll ⟨_, hM_pos, hM_le⟩ ⟨hMn, hvol⟩ hn500 hL1
  rintro ω ⟨hgood, hlim⟩
  have hex : ∃ t : ℕ,
      inhomogMixingDist (dynamicERWalkSeq ω) (erTargetDist n ω) 0 (0 + (t : ℤ)) ≤ ε := by
    simpa only [zero_add] using exists_inhomogMixingDist_le_of_erGoodEvent hη hε0 hn500
      (by linarith) hll hM_pos hM_le hgood hlim
  have hmix_le : inhomogMixingDist (dynamicERWalkSeq ω) (erTargetDist n ω) 0
      (inhomogMixingTime (dynamicERWalkSeq ω) (erTargetDist n ω) ε 0 : ℤ) ≤ ε := by
    simpa only [zero_add] using inhomogMixingDist_inhomogMixingTime_le
      (dynamicERWalkSeq ω) (erTargetDist n ω) hex
  let M : ℕ := Nat.floor ((1 / 2 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))
  have hgt : M < inhomogMixingTime (dynamicERWalkSeq ω) (erTargetDist n ω) ε 0 := by
    by_contra hle
    have hle' : inhomogMixingTime (dynamicERWalkSeq ω) (erTargetDist n ω) ε 0 ≤ M := by omega
    have hhalf := half_lt_inhomogMixingDist_of_erGoodEvent (by omega) hMn hle'
      hη_pos hvol hgood hlim
    linarith
  have hlt_floor : (1 / 2 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) <
      (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcast : (M : ℝ) + 1 ≤
      (inhomogMixingTime (dynamicERWalkSeq ω) (erTargetDist n ω) ε 0 : ℝ) := by
    exact_mod_cast hgt
  exact (hlt_floor.trans_le hcast).le

end LowerBound

end

end Papers.arxiv_2309_14790
