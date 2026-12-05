module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanina Y. Shkel, Anuj Kumar Yadav,
   "Information Spectrum Converse for Minimum Entropy Couplings and Functional Representations",
   arXiv:2305.05745 (v1), https://arxiv.org/abs/2305.05745v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.InformationSpectrum.Greedy
public import Papers.arxiv_2305_05745.CouplingEquivalence
public import Papers.arxiv_2305_05745.SpectrumConverse

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Analytical Comparison of Lower Bounds on Minimum Entropy Functional Representations

Formalization of the Cicalese–Vaccaro majorization greatest-lower-bound converse, the conditional
Rényi entropy supremum bound, the greedy information-spectrum maximal distribution $Q^\ast$, its
optimality over the information-spectrum feasible family $\mathcal{F}$ for base-$2$ Rényi entropies
and general separable concave functionals, the analytical comparison of all four lower bounds
across $\alpha \in [0, \infty)$, and an explicit strict-separation witness.

## Main declarations

- `condFamily`, `condMajorizationGLB`, `greedyLowerBoundDist`,
  `greedyLowerBoundDist_support_ncard_le`, `infoSpectrumLe_map`,
  `pmfRenyiEntropyBits_condMajorizationGLB_le_minEntropyFunctionalRep`,
  `pmfRenyiEntropyBits_majorizationGLB_le_minEntropyCoupling`,
  `iSup_condRenyiEntropyBits_le_minEntropyFunctionalRep`,
  `iSup_pmfRenyiEntropyBits_le_minEntropyCoupling`.
- `iInf_infoSpectrumFeasible_nat_eq_greedyLowerBoundDist`,
  `sInf_infoSpectrumFeasible_eq_greedyLowerBoundDist`, `corollary_two_greedy_lower_bound`,
  `iInf_infoSpectrumFeasible_eq_greedyInfoMaximal`, `greedyInfoMaximal_le_minEntropyCoupling`.
- `separableFunctional`, `separableFunctional_map_le`, `separableFunctional_le_of_majorizedBy`,
  `iInf_separableFunctional_eq_greedyLowerBoundDist`,
  `separableFunctional_greedyLowerBoundDist_le_of_isFunctionalRep`.
- `lowerBound_comparison_general`, `lowerBound_comparison_of_exists_infoSpectrumLe_min`,
  `lowerBound_comparison_of_exists_infoSpectrumLe_min_of_support`,
  `lowerBound_comparison_of_exists_majorizedBy_min`,
  `lowerBound_comparison_of_exists_majorizedBy_min_of_support`,
  `exists_strict_separation_majorizedBy_min`.

## Source correspondence

In `main.tex` (arXiv:2305.05745v1, Sections II-C, III, IV-A):
- Prior-work bounds (`\eqref{eq:cheuk}`, `\eqref{eq:yana2}`), Lemma 2, and
  Lemma 3: `condFamily`, `condMajorizationGLB`, `greedyLowerBoundDist`,
  `greedyLowerBoundDist_support_ncard_le`, `infoSpectrumLe_map`,
  `pmfRenyiEntropyBits_condMajorizationGLB_le_minEntropyFunctionalRep`,
  `iSup_condRenyiEntropyBits_le_minEntropyFunctionalRep`.
- Corollary 2 and Remark 1:
  `sInf_infoSpectrumFeasible_eq_greedyLowerBoundDist`, `corollary_two_greedy_lower_bound`,
  `iInf_infoSpectrumFeasible_eq_greedyInfoMaximal`, `greedyInfoMaximal_le_minEntropyCoupling`,
  `separableFunctional`, `separableFunctional_map_le`, `separableFunctional_le_of_majorizedBy`,
  `iInf_separableFunctional_eq_greedyLowerBoundDist`,
  `separableFunctional_greedyLowerBoundDist_le_of_isFunctionalRep`.
- Theorem 2 (`\label{thm:compare}`, Parts 1–3) and witness: `lowerBound_comparison_general`,
  `lowerBound_comparison_of_exists_infoSpectrumLe_min`,
  `lowerBound_comparison_of_exists_majorizedBy_min`, `exists_strict_separation_majorizedBy_min`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open InformationTheory MeasureTheory Filter PaperLib PaperLib.InformationTheory

universe u v w

namespace Papers.arxiv_2305_05745

local instance instNonemptySupportSnd {X Y : Type*} (P : PMF (X × Y)) :
    Nonempty {y : Y // P.map Prod.snd y ≠ 0} := by
  obtain ⟨⟨x, y⟩, hxy⟩ := P.support_nonempty; refine ⟨⟨y, ?_⟩⟩; rw [PMF.map_snd_apply]
  exact ne_of_gt ((pos_iff_ne_zero.mpr ((P.mem_support_iff (x, y)).mp hxy)).trans_le
    (le_tsum (fun x' ↦ P (x', y)) x))

/-- Family of conditional distributions $\{P_{X \mid Y = y}\}_{y : P_Y(y) \ne 0}$. -/
def condFamily {X Y : Type*} (P : PMF (X × Y)) (y : {y : Y // P.map Prod.snd y ≠ 0}) : PMF X :=
  condPMF P y.1 y.2

/-- Definitional unfolding of `condFamily`. -/
lemma condFamily_def {X Y : Type*} (P : PMF (X × Y)) :
    condFamily P = fun y ↦ condPMF P y.1 y.2 := by rfl

/-- Pointwise evaluation of `condFamily`. -/
@[simp, grind =]
lemma condFamily_apply {X Y : Type*} (P : PMF (X × Y)) (y : {y : Y // P.map Prod.snd y ≠ 0}) :
    condFamily P y = condPMF P y.1 y.2 := by rfl

/-- Greatest lower bound $\bigwedge_{y : P_Y(y) \ne 0} P_{X \mid Y = y}$ under majorization. -/
def condMajorizationGLB {X Y : Type*} [Finite Y] (P : PMF (X × Y)) : PMF ℕ :=
  let _ := Fintype.ofFinite {y : Y // P.map Prod.snd y ≠ 0}
  PMF.majorizationGLB (condFamily P)

/-- Definitional unfolding of `condMajorizationGLB`. -/
lemma condMajorizationGLB_def {X Y : Type*} [Finite Y] (P : PMF (X × Y)) :
    condMajorizationGLB P = (let _ := Fintype.ofFinite {y : Y // P.map Prod.snd y ≠ 0}
      PMF.majorizationGLB (condFamily P)) := by rfl

/-- Sorted decreasing masses of `condMajorizationGLB P`. -/
theorem condMajorizationGLB_sortedMass {X Y : Type*} [Finite Y] (P : PMF (X × Y)) (k : ℕ) :
    (condMajorizationGLB P).sortedMass k =
      (⨅ y : {y : Y // P.map Prod.snd y ≠ 0},
        ∑ j ∈ Finset.range (k + 1), (condPMF P y.1 y.2).sortedMass j) -
      (⨅ y : {y : Y // P.map Prod.snd y ≠ 0},
        ∑ j ∈ Finset.range k, (condPMF P y.1 y.2).sortedMass j) := by
  let _ := Fintype.ofFinite {y : Y // P.map Prod.snd y ≠ 0}
  exact PMF.majorizationGLB_sortedMass (condFamily P) k

/-- `condMajorizationGLB P` is majorized by every conditional distribution $P_{X \mid Y = y}$. -/
theorem condMajorizationGLB_majorizedBy {X Y : Type*} [Finite Y] (P : PMF (X × Y))
    (y : {y : Y // P.map Prod.snd y ≠ 0}) :
    (condMajorizationGLB P).MajorizedBy (condPMF P y.1 y.2) := by
  let _ := Fintype.ofFinite {y : Y // P.map Prod.snd y ≠ 0}
  exact PMF.majorizationGLB_majorizedBy (condFamily P) y

/-- Universal property of `condMajorizationGLB P` with respect to majorization. -/
theorem majorizedBy_condMajorizationGLB {X Y Z : Type*} [Finite Y] (P : PMF (X × Y)) {Q : PMF Z}
    (hQ : ∀ y : {y : Y // P.map Prod.snd y ≠ 0}, Q.MajorizedBy (condPMF P y.1 y.2)) :
    Q.MajorizedBy (condMajorizationGLB P) := by
  let _ := Fintype.ofFinite {y : Y // P.map Prod.snd y ≠ 0}
  exact PMF.majorizedBy_majorizationGLB (condFamily P) hQ

/-- Greedy information-spectrum maximal distribution $Q^\ast \in \mathcal{F}$. -/
def greedyLowerBoundDist {X Y : Type*} [Finite X] [Finite Y] (P : PMF (X × Y)) : PMF ℕ :=
  let _ := Fintype.ofFinite {y : Y // P.map Prod.snd y ≠ 0}
  PMF.greedyInfoMaximal (condFamily P) (fun y ↦ Set.toFinite (condFamily P y).support)

/-- Definitional unfolding of `greedyLowerBoundDist`. -/
lemma greedyLowerBoundDist_def {X Y : Type*} [Finite X] [Finite Y] (P : PMF (X × Y)) :
    greedyLowerBoundDist P = (let _ := Fintype.ofFinite {y : Y // P.map Prod.snd y ≠ 0}
      PMF.greedyInfoMaximal (condFamily P) (fun y ↦ Set.toFinite (condFamily P y).support)) := by
  rfl

/-- Feasibility of `greedyLowerBoundDist P`: $Q^\ast \preceq_\imath P_{X \mid Y = y}$. -/
theorem greedyLowerBoundDist_infoSpectrumLe {X Y : Type*} [Finite X] [Finite Y] (P : PMF (X × Y))
    (y : {y : Y // P.map Prod.snd y ≠ 0}) :
    (greedyLowerBoundDist P).InfoSpectrumLe (condPMF P y.1 y.2) := by
  let _ := Fintype.ofFinite {y : Y // P.map Prod.snd y ≠ 0}
  exact PMF.greedyInfoMaximal_infoSpectrumLe (condFamily P) (fun _ ↦ Set.toFinite _) y

/-- Maximality of `greedyLowerBoundDist P`: every $Q \in \mathcal{F}$ is majorized by $Q^\ast$. -/
theorem majorizedBy_greedyLowerBoundDist {X Y Z : Type*} [Finite X] [Finite Y] (P : PMF (X × Y))
    (Q : PMF Z) (hQ : ∀ y : {y : Y // P.map Prod.snd y ≠ 0}, Q.InfoSpectrumLe (condPMF P y.1 y.2)) :
    Q.MajorizedBy (greedyLowerBoundDist P) := by
  let _ := Fintype.ofFinite {y : Y // P.map Prod.snd y ≠ 0}
  exact PMF.majorizedBy_greedyInfoMaximal (condFamily P) (fun _ ↦ Set.toFinite _) Q hQ

/-- Linear support-size bound $|\mathrm{supp}(Q^\ast)| \le 2 |\mathrm{supp}(P_Y)| \cdot |X|$. -/
theorem greedyLowerBoundDist_support_ncard_le {X Y : Type*} [Finite X] [Finite Y]
    (P : PMF (X × Y)) : (greedyLowerBoundDist P).support.ncard ≤
      2 * (Nat.card {y : Y // P.map Prod.snd y ≠ 0} * Nat.card X) := by
  let _ := Fintype.ofFinite {y : Y // P.map Prod.snd y ≠ 0}
  refine (PMF.greedyInfoMaximal_support_card_le (condFamily P)).trans (Nat.mul_le_mul_left 2 ?_)
  refine (Finset.sum_le_sum fun y _ ↦ (Set.ncard_le_ncard (Set.subset_univ _)
    Set.finite_univ).trans_eq (Set.ncard_univ X)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]

/-- Any `p : PMF Z` dominates every deterministic pushforward `p.map f` in $\preceq_\imath$. -/
theorem infoSpectrumLe_map {Z X : Type*} (p : PMF Z) (f : Z → X) : p.InfoSpectrumLe (p.map f) := by
  classical
  rw [PMF.infoSpectrumLe_iff_upperTail]; intro u _ _
  have hrhs : (∑' x : X, if u ≤ (p.map f x).toReal then p.map f x else 0) =
      ∑' z : Z, if u ≤ (p.map f (f z)).toReal then p z else 0 := by
    calc
      (∑' x : X, if u ≤ (p.map f x).toReal then p.map f x else 0)
        = ∑' x : X, ∑' z : Z, if u ≤ (p.map f x).toReal ∧ x = f z then p z else 0 := by
          refine tsum_congr fun x ↦ ?_; split_ifs with hx
          · conv_lhs => rw [PMF.map_apply]
            exact tsum_congr fun z ↦ by simp only [hx, true_and]
          · simp only [hx, false_and, ↓reduceIte, tsum_zero]
      _ = ∑' z : Z, ∑' x : X, if u ≤ (p.map f x).toReal ∧ x = f z then p z else 0 := tsum_comm
      _ = ∑' z : Z, if u ≤ (p.map f (f z)).toReal then p z else 0 :=
        tsum_congr fun z ↦ (tsum_eq_single (f z) fun x hx ↦ by simp [hx]).trans (by simp)
  rw [hrhs]; refine tsum_le_tsum fun z ↦ ?_
  have hpz : p z ≤ p.map f (f z) := by
    rw [PMF.map_apply]
    exact (le_tsum (fun z' ↦ if f z = f z' then p z' else 0) z).trans_eq' (by simp)
  have hreal := ENNReal.toReal_mono ((p.map f).apply_ne_top (f z)) hpz
  split_ifs with hp hq
  · exact le_rfl
  · exact absurd (hp.trans hreal) hq
  · exact zero_le
  · exact le_rfl

/-- Every functional representation `(pZ, g)` precedes `condPMF P y hy` in $\preceq_\imath$. -/
theorem isFunctionalRep_infoSpectrumLe {X Y Z : Type*} {P : PMF (X × Y)} {pZ : PMF Z}
    {g : Y → Z → X} (h : IsFunctionalRep P pZ g) {y : Y} (hy : P.map Prod.snd y ≠ 0) :
    pZ.InfoSpectrumLe (condPMF P y hy) := fun _ ht ↦ spectrumConverse_strict_at h hy ht

/-- Every coupling `π` of `P_marg` satisfies `π.InfoSpectrumLe (P_marg i)` for all `i : ι`. -/
theorem isCoupling_infoSpectrumLe {X ι : Type*} {P_marg : ι → PMF X} {π : PMF (ι → X)}
    (h : IsCoupling P_marg π) (i : ι) : π.InfoSpectrumLe (P_marg i) := by
  rw [← h i]; exact infoSpectrumLe_map π (Function.eval i)

/-- Cicalese–Vaccaro majorization lower bound on minimum entropy functional representations. -/
theorem pmfRenyiEntropyBits_condMajorizationGLB_le_minEntropyFunctionalRep {X : Type u}
    {Y : Type v} [Finite Y] (α : ℝ) (hα : 0 ≤ α) (P : PMF (X × Y)) :
    pmfRenyiEntropyBits (ENNReal.ofReal α) (condMajorizationGLB P) ≤
      minEntropyFunctionalRep α P := by
  have _ := hα; rw [le_minEntropyFunctionalRep_iff]; intro Z pZ g hrep
  exact pmfRenyiEntropyBits_le_of_majorizedBy (majorizedBy_condMajorizationGLB P fun y ↦
    (isFunctionalRep_infoSpectrumLe hrep y.2).majorizedBy) (ENNReal.ofReal α)

/-- Cicalese–Vaccaro majorization lower bound on minimum entropy couplings for $\alpha \ge 0$. -/
theorem pmfRenyiEntropyBits_majorizationGLB_le_minEntropyCoupling {X ι : Type*}
    [Fintype ι] [Nonempty ι] (α : ℝ) (hα : 0 ≤ α) (P_marg : ι → PMF X) :
    pmfRenyiEntropyBits (ENNReal.ofReal α) (PMF.majorizationGLB P_marg) ≤
      minEntropyCoupling α P_marg := by
  have _ := hα; rw [le_minEntropyCoupling_iff]; intro π hπ
  exact pmfRenyiEntropyBits_le_of_majorizedBy (PMF.majorizedBy_majorizationGLB P_marg fun i ↦
    (isCoupling_infoSpectrumLe hπ i).majorizedBy) (ENNReal.ofReal α)

/-- Conditional Rényi entropy supremum lower bound for $\alpha \in [0, \infty)$. -/
theorem iSup_condRenyiEntropyBits_le_minEntropyFunctionalRep {X : Type u} {Y : Type v}
    (α : ℝ) (hα : 0 ≤ α) (P : PMF (X × Y)) :
    (⨆ y : {y : Y // P.map Prod.snd y ≠ 0},
        pmfRenyiEntropyBits (ENNReal.ofReal α) (condPMF P y.1 y.2)) ≤
      minEntropyFunctionalRep α P :=
  iSup_le fun y ↦ (sup_pmfRenyiEntropyBits_le_spectrumLowerBound α hα P y).trans
    (spectrumLowerBound_le_minEntropyFunctionalRep α hα P)

/-- Marginal Rényi entropy supremum lower bound on minimum entropy couplings for $\alpha \ge 0$. -/
theorem iSup_pmfRenyiEntropyBits_le_minEntropyCoupling {X ι : Type*}
    (α : ℝ) (hα : 0 ≤ α) (P_marg : ι → PMF X) :
    (⨆ i : ι, pmfRenyiEntropyBits (ENNReal.ofReal α) (P_marg i)) ≤ minEntropyCoupling α P_marg := by
  have _ := hα; refine iSup_le fun i ↦ ?_; rw [le_minEntropyCoupling_iff]; intro π hπ; rw [← hπ i]
  exact pmfRenyiEntropyBits_map_le (ENNReal.ofReal α) π (Function.eval i)

/-- On `PMF ℕ`, `greedyLowerBoundDist P` minimizes $H_\alpha^{\mathrm{bits}}$ over $\mathcal{F}$. -/
theorem iInf_infoSpectrumFeasible_nat_eq_greedyLowerBoundDist {X Y : Type*} [Finite X] [Finite Y]
    (α : ℝ) (hα : 0 ≤ α) (P : PMF (X × Y)) :
    (⨅ (Q : PMF ℕ) (_ : ∀ y : {y : Y // P.map Prod.snd y ≠ 0},
        Q.InfoSpectrumLe (condPMF P y.1 y.2)), pmfRenyiEntropyBits (ENNReal.ofReal α) Q) =
      pmfRenyiEntropyBits (ENNReal.ofReal α) (greedyLowerBoundDist P) := by
  have _ := hα
  exact le_antisymm (iInf₂_le (greedyLowerBoundDist P) (greedyLowerBoundDist_infoSpectrumLe P))
    (le_iInf₂ fun Q hQ ↦ pmfRenyiEntropyBits_le_of_majorizedBy
      (majorizedBy_greedyLowerBoundDist P Q hQ) (ENNReal.ofReal α))

/-- Universe-polymorphic infimum of $H_\alpha^{\mathrm{bits}}(Q)$ over $\mathcal{F}$ equals
$H_\alpha^{\mathrm{bits}}(Q^\ast)$. -/
theorem sInf_infoSpectrumFeasible_eq_greedyLowerBoundDist {X : Type u} {Y : Type v}
    [Finite X] [Finite Y] (α : ℝ) (hα : 0 ≤ α) (P : PMF (X × Y)) :
    sInf { e : ℝ≥0∞ | ∃ (Z : Type w) (Q : PMF Z),
        (∀ y : {y : Y // P.map Prod.snd y ≠ 0}, Q.InfoSpectrumLe (condPMF P y.1 y.2)) ∧
        e = pmfRenyiEntropyBits (ENNReal.ofReal α) Q } =
      pmfRenyiEntropyBits (ENNReal.ofReal α) (greedyLowerBoundDist P) := by
  have _ := hα
  refine le_antisymm ?_ (le_sInf fun e ⟨Z, Q, hQ, he⟩ ↦ he ▸ pmfRenyiEntropyBits_le_of_majorizedBy
    (majorizedBy_greedyLowerBoundDist P Q hQ) (ENNReal.ofReal α))
  let Q₀ : PMF (ULift.{w} ℕ) := (greedyLowerBoundDist P).map Equiv.ulift.symm
  refine sInf_le ⟨ULift.{w} ℕ, Q₀, fun y t ht ↦ ?_,
    (pmfRenyiEntropyBits_map_equiv Equiv.ulift.symm (ENNReal.ofReal α) _).symm⟩
  dsimp only [Q₀]; rw [pmfSpectrumStrict_map_equiv Equiv.ulift.symm]
  exact greedyLowerBoundDist_infoSpectrumLe P y t ht

/-- Greedy information-spectrum lower bound on minimum entropy functional representations. -/
theorem greedyLowerBoundDist_le_minEntropyFunctionalRep {X : Type u} {Y : Type v}
    [Finite X] [Finite Y] (α : ℝ) (hα : 0 ≤ α) (P : PMF (X × Y)) :
    pmfRenyiEntropyBits (ENNReal.ofReal α) (greedyLowerBoundDist P) ≤
      minEntropyFunctionalRep α P := by
  have _ := hα; rw [le_minEntropyFunctionalRep_iff]; intro Z pZ g hrep
  exact pmfRenyiEntropyBits_le_of_majorizedBy
    (majorizedBy_greedyLowerBoundDist P pZ fun y ↦ isFunctionalRep_infoSpectrumLe hrep y.2)
    (ENNReal.ofReal α)

/-- Complete greedy information-spectrum Rényi entropy lower bound on finite alphabets. -/
theorem corollary_two_greedy_lower_bound {X : Type u} {Y : Type v} [Finite X] [Finite Y]
    (α : ℝ) (hα : 0 ≤ α) (P : PMF (X × Y)) :
    sInf { e : ℝ≥0∞ | ∃ (Z : Type (max u v)) (Q : PMF Z),
        (∀ y : {y : Y // P.map Prod.snd y ≠ 0}, Q.InfoSpectrumLe (condPMF P y.1 y.2)) ∧
        e = pmfRenyiEntropyBits (ENNReal.ofReal α) Q } =
      pmfRenyiEntropyBits (ENNReal.ofReal α) (greedyLowerBoundDist P) ∧
    pmfRenyiEntropyBits (ENNReal.ofReal α) (greedyLowerBoundDist P) ≤
      minEntropyFunctionalRep α P :=
  ⟨sInf_infoSpectrumFeasible_eq_greedyLowerBoundDist α hα P,
    greedyLowerBoundDist_le_minEntropyFunctionalRep α hα P⟩

/-- Coupling form of the greedy feasible infimum identity for a finite collection `P_marg`. -/
theorem iInf_infoSpectrumFeasible_eq_greedyInfoMaximal {X ι : Type*} [Fintype ι] [Nonempty ι]
    [Finite X] (α : ℝ) (hα : 0 ≤ α) (P_marg : ι → PMF X) :
    (⨅ (Q : PMF ℕ) (_ : ∀ i : ι, Q.InfoSpectrumLe (P_marg i)),
        pmfRenyiEntropyBits (ENNReal.ofReal α) Q) =
      pmfRenyiEntropyBits (ENNReal.ofReal α)
        (PMF.greedyInfoMaximal P_marg fun i ↦ Set.toFinite (P_marg i).support) := by
  have _ := hα; let hfin : ∀ i, (P_marg i).support.Finite := fun i ↦ Set.toFinite (P_marg i).support
  exact le_antisymm
    (iInf₂_le (PMF.greedyInfoMaximal P_marg hfin)
      (PMF.greedyInfoMaximal_infoSpectrumLe P_marg hfin))
    (le_iInf₂ fun Q hQ ↦ pmfRenyiEntropyBits_le_of_majorizedBy
      (PMF.majorizedBy_greedyInfoMaximal P_marg hfin Q hQ) (ENNReal.ofReal α))

/-- Greedy information-spectrum lower bound on minimum entropy couplings on a finite alphabet. -/
theorem greedyInfoMaximal_le_minEntropyCoupling {X ι : Type*} [Fintype ι] [Nonempty ι] [Finite X]
    (α : ℝ) (hα : 0 ≤ α) (P_marg : ι → PMF X) :
    pmfRenyiEntropyBits (ENNReal.ofReal α)
        (PMF.greedyInfoMaximal P_marg fun i ↦ Set.toFinite (P_marg i).support) ≤
      minEntropyCoupling α P_marg := by
  have _ := hα; rw [le_minEntropyCoupling_iff]; intro π hπ
  exact pmfRenyiEntropyBits_le_of_majorizedBy (PMF.majorizedBy_greedyInfoMaximal P_marg
    (fun _ ↦ Set.toFinite _) π (isCoupling_infoSpectrumLe hπ)) (ENNReal.ofReal α)

/-- Separable functional $F_f(q) = \sum_{z \in Z} f(q(z)) \in [0, \infty]$ on `q : PMF Z`. -/
def separableFunctional {Z : Type*} (f : ℝ → ℝ) (q : PMF Z) : ℝ≥0∞ :=
  ∑' z : Z, ENNReal.ofReal (f (q z).toReal)

/-- Definitional unfolding of `separableFunctional`. -/
lemma separableFunctional_def {Z : Type*} (f : ℝ → ℝ) (q : PMF Z) :
    separableFunctional f q = ∑' z : Z, ENNReal.ofReal (f (q z).toReal) := by rfl

/-- Finite-alphabet sum representation of `separableFunctional` when $f \ge 0$ on $[0, 1]$. -/
theorem separableFunctional_fintype {Z : Type*} [Fintype Z] {f : ℝ → ℝ}
    (hf_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t) (q : PMF Z) :
    separableFunctional f q = ENNReal.ofReal (∑ z : Z, f (q z).toReal) := by
  rw [separableFunctional_def, tsum_fintype, ENNReal.ofReal_sum_of_nonneg]
  exact fun z _ ↦
    hf_nn _ ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one z)⟩

/-- Rearrangement invariance of `separableFunctional` when $f(0) = 0$. -/
theorem separableFunctional_eq_tsum_sortedMass {Z : Type*} {f : ℝ → ℝ} (hf0 : f 0 = 0) (q : PMF Z) :
    separableFunctional f q = ∑' k : ℕ, ENNReal.ofReal (f (q.sortedMass k)) :=
  (q.tsum_comp_sortedMass_eq (fun t ↦ ENNReal.ofReal (f t)) (by simp [hf0])).symm

private lemma concaveOn_Icc_secant_le {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Icc 0 1) f)
    (hf0 : f 0 = 0) {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1) : a * f b ≤ b * f a := by
  have hb0 : 0 < b := ha0.trans_le hab
  have hcombo : a = (a / b) • b + (1 - a / b) • (0 : ℝ) := by
    simp only [smul_eq_mul]; rw [div_mul_cancel₀ _ hb0.ne', mul_zero, add_zero]
  have hconc := hf.2 ⟨hb0.le, hb1⟩ ⟨le_rfl, zero_le_one⟩
    (div_nonneg ha0.le hb0.le) (sub_nonneg.mpr ((div_le_one hb0).mpr hab)) (add_sub_cancel _ _)
  rw [← hcombo, hf0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc hb0.le
  rwa [← mul_assoc, mul_div_cancel₀ _ hb0.ne'] at hmul

/-- Deterministic pushforward contraction of `separableFunctional`: $F_f(g_* p) \le F_f(p)$. -/
theorem separableFunctional_map_le {Z X : Type*} {f : ℝ → ℝ}
    (hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f) (hf_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t)
    (hf0 : f 0 = 0) (p : PMF Z) (g : Z → X) :
    separableFunctional f (p.map g) ≤ separableFunctional f p := by
  classical
  have _ := hf_nn
  rw [separableFunctional_def, separableFunctional_def,
    ← tsum_fiberwise (fun z ↦ ENNReal.ofReal (f (p z).toReal)) g]
  refine tsum_le_tsum fun x ↦ ?_
  have hfib : p.map g x = ∑' z : g ⁻¹' {x}, p z.1 := by
    rw [PMF.map_apply, tsum_subtype (g ⁻¹' {x}) p]
    exact tsum_congr fun z ↦ by by_cases hz : g z = x <;> simp [hz, Ne.symm]
  by_cases hM0 : p.map g x = 0; · simp [hM0, hf0]
  let M : ℝ := (p.map g x).toReal; have hM_ne : p.map g x ≠ ∞ := (p.map g).apply_ne_top x
  have hM_pos : 0 < M := ENNReal.toReal_pos hM0 hM_ne
  have hM_le : M ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top ((p.map g).coe_le_one x)
  have hmul_le : ENNReal.ofReal M * ENNReal.ofReal (f M) ≤
      ENNReal.ofReal M * ∑' z : g ⁻¹' {x}, ENNReal.ofReal (f (p z.1).toReal) := by
    calc
      ENNReal.ofReal M * ENNReal.ofReal (f M)
        = ∑' z : g ⁻¹' {x}, p z.1 * ENNReal.ofReal (f M) := by
          rw [ENNReal.ofReal_toReal hM_ne, hfib, ENNReal.tsum_mul_right]
      _ ≤ ∑' z : g ⁻¹' {x}, ENNReal.ofReal M * ENNReal.ofReal (f (p z.1).toReal) :=
        tsum_le_tsum fun z ↦ by
          have hpz_le : (p z.1).toReal ≤ M :=
            ENNReal.toReal_mono hM_ne (hfib ▸ le_tsum (fun w : g ⁻¹' {x} ↦ p w.1) z)
          conv_lhs => rw [← ENNReal.ofReal_toReal (p.apply_ne_top z.1)]
          rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul hM_pos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          rcases ENNReal.toReal_nonneg.eq_or_lt with hz0 | hz_pos
          · rw [← hz0, zero_mul, hf0, mul_zero]
          · exact concaveOn_Icc_secant_le hf_conc hf0 hz_pos hpz_le hM_le
      _ = ENNReal.ofReal M * ∑' z : g ⁻¹' {x}, ENNReal.ofReal (f (p z.1).toReal) :=
        ENNReal.tsum_mul_left
  have hinv_le := mul_le_mul_of_nonneg_left hmul_le (zero_le (a := (ENNReal.ofReal M)⁻¹))
  rwa [← mul_assoc, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hM_pos).ne' ENNReal.ofReal_ne_top,
    one_mul, one_mul] at hinv_le

private lemma sum_fin_lt_sortedMass_local {Z : Type*} (r : PMF Z) (N m : ℕ) (hm : m ≤ N) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < m), r.sortedMass i) =
      ∑ j ∈ Finset.range m, r.sortedMass j :=
  Finset.sum_bij (fun i _ ↦ i.val) (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ hij ↦ Fin.ext hij) (fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans_le hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩) (fun _ _ ↦ rfl)

private lemma weaklySubmajorizedBy_sortedMass {Y X : Type*} {q : PMF Y} {p : PMF X}
    (h : q.MajorizedBy p) (N : ℕ) :
    TauCeti.WeaklySubmajorizedBy (fun i : Fin N ↦ q.sortedMass i)
      (fun i : Fin N ↦ p.sortedMass i) := by
  let yN : Fin N → ℝ := fun i ↦ p.sortedMass i; rw [TauCeti.weaklySubmajorizedBy_def]; intro k
  rw [TauCeti.decSort_eq_self_of_antitone (fun _ _ hij ↦ q.sortedMass_antitone hij),
    TauCeti.decSort_eq_self_of_antitone (fun _ _ hij ↦ p.sortedMass_antitone hij),
    ← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k yN,
    TauCeti.prefixSum_def, TauCeti.prefixSum_def]; dsimp only [yN]
  rw [sum_fin_lt_sortedMass_local q N (min k N) (min_le_right _ _),
    sum_fin_lt_sortedMass_local p N (min k N) (min_le_right _ _)]
  exact h (min k N)

private lemma tsum_ofReal_linear_tail {Z : Type*} (r : PMF Z) (g : ℝ → ℝ)
    (hg_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t) (s : ℝ) (N : ℕ)
    (htail : ∀ k, N ≤ k → g (r.sortedMass k) = s * r.sortedMass k) :
    ∑' k, ENNReal.ofReal (g (r.sortedMass k)) =
      ENNReal.ofReal ((∑ k ∈ Finset.range N, g (r.sortedMass k)) +
        s * (1 - ∑ k ∈ Finset.range N, r.sortedMass k)) := by
  have hg_nonneg : ∀ k, 0 ≤ g (r.sortedMass k) :=
    fun k ↦ hg_nn _ ⟨r.sortedMass_nonneg k, r.sortedMass_le_one k⟩
  have hsum_r : Summable r.sortedMass :=
    summable_of_sum_le (fun k ↦ r.sortedMass_nonneg k) fun S ↦ ENNReal.ofReal_le_one.mp <| by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ r.sortedMass_nonneg k]
      exact (sum_le_tsum S).trans_eq ((r.tsum_comp_sortedMass_eq ENNReal.ofReal
        ENNReal.ofReal_zero).trans (by simp [ENNReal.ofReal_toReal (r.apply_ne_top _), r.tsum_coe]))
  have hsum_g : Summable (fun k ↦ g (r.sortedMass k)) := (summable_nat_add_iff N).mp <|
    (hsum_r.comp_injective (add_left_injective N) |>.const_smul s).congr fun k ↦
      (htail (k + N) (Nat.le_add_left N k)).symm
  rw [← ENNReal.ofReal_tsum_of_nonneg hg_nonneg hsum_g, ← hsum_g.sum_add_tsum_nat_add N]; congr 2
  have hcongr : (∑' k, g (r.sortedMass (k + N))) = s * ∑' k, r.sortedMass (k + N) := by
    rw [← tsum_mul_left]; exact tsum_congr fun k ↦ htail (k + N) (Nat.le_add_left N k)
  rw [hcongr, show (∑' k, r.sortedMass (k + N)) = 1 - ∑ k ∈ Finset.range N, r.sortedMass k by
    linarith [hsum_r.sum_add_tsum_nat_add N, r.tsum_sortedMass_eq_one]]

private lemma tsum_ofReal_concave_trunc_le {Y X : Type*} {q : PMF Y} {p : PMF X}
    (h : q.MajorizedBy p) {f : ℝ → ℝ} (hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f) (hf0 : f 0 = 0)
    (hf_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∑' k, ENNReal.ofReal (min ((f δ / δ) * p.sortedMass k) (f (p.sortedMass k))) ≤
      ∑' k, ENNReal.ofReal (f (q.sortedMass k)) := by
  let s : ℝ := f δ / δ; let g : ℝ → ℝ := fun t ↦ min (s * t) (f t)
  let h_fn : ℝ → ℝ := fun t ↦ max 0 (s * t - f t)
  have hs0 : 0 ≤ s := div_nonneg (hf_nn δ ⟨hδ0.le, hδ1⟩) hδ0.le
  have hg_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t :=
    fun t ht ↦ le_min (mul_nonneg hs0 ht.1) (hf_nn t ht)
  have hg_le : ∀ t ∈ Set.Icc 0 δ, g t = s * t := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht0; · simp [g, hf0]
    exact min_eq_left (by
      have hsec := concaveOn_Icc_secant_le hf_conc hf0 ht0 ht.2 hδ1
      dsimp only [s]; rw [div_mul_eq_mul_div, div_le_iff₀ hδ0]; linarith)
  have hh_zero : ∀ t ∈ Set.Icc 0 δ, h_fn t = 0 := fun t ht ↦ max_eq_left <| by
    have hgt := hg_le t ht; dsimp only [g] at hgt; linarith [min_le_right (s * t) (f t)]
  have hg_eq_sub : ∀ t, g t = s * t - h_fn t := fun t ↦ by
    dsimp only [g, h_fn]; by_cases hle : s * t ≤ f t
    · rw [min_eq_left hle, max_eq_left (by linarith)]; ring
    · rw [min_eq_right (le_of_not_ge hle), max_eq_right (by linarith)]; ring
  have hh_conv : ConvexOn ℝ (Set.Icc 0 1) h_fn := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ max_le ?_ ?_⟩
    · exact add_nonneg (smul_nonneg ha (le_max_left _ _)) (smul_nonneg hb (le_max_left _ _))
    · have hc := hf_conc.2 hx hy ha hb hab
      have h1 := mul_le_mul_of_nonneg_left (le_max_right 0 (s * x - f x)) ha
      have h2 := mul_le_mul_of_nonneg_left (le_max_right 0 (s * y - f y)) hb
      simp only [smul_eq_mul] at hc ⊢; linarith
  have hh_mono : MonotoneOn h_fn (Set.Icc 0 1) := by
    intro x hx y hy hxy; rcases le_or_gt x δ with hxδ | hδx
    · rw [hh_zero x ⟨hx.1, hxδ⟩]; exact le_max_left _ _
    · rcases hxy.eq_or_lt with rfl | hlt; · exact le_rfl
      have hyd : 0 < y - δ := sub_pos.mpr (hδx.trans hlt)
      have hcomb : ((y - x) / (y - δ)) • δ + ((x - δ) / (y - δ)) • y = x := by
        simp only [smul_eq_mul]; have := hyd.ne'; field_simp; ring
      have hc := hh_conv.2 ⟨hδ0.le, hδ1⟩ hy (div_nonneg (sub_nonneg.mpr hlt.le) hyd.le)
        (div_nonneg (sub_nonneg.mpr hδx.le) hyd.le) (by have := hyd.ne'; field_simp; ring)
      rw [hcomb, hh_zero δ ⟨hδ0.le, le_rfl⟩, smul_zero, zero_add, smul_eq_mul] at hc
      exact hc.trans (mul_le_of_le_one_left (le_max_left 0 _) ((div_le_one hyd).mpr (by linarith)))
  let N : ℕ := Nat.ceil δ⁻¹
  have hN : (N + 1 : ℝ)⁻¹ ≤ δ := inv_le_of_inv_le₀ hδ0 ((Nat.le_ceil δ⁻¹).trans (by linarith))
  have htail_p : ∀ k, N ≤ k → g (p.sortedMass k) = s * p.sortedMass k := fun k hk ↦
    hg_le _ ⟨p.sortedMass_nonneg k, (p.sortedMass_le_inv_succ k).trans
      ((inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hN)⟩
  have htail_q : ∀ k, N ≤ k → g (q.sortedMass k) = s * q.sortedMass k := fun k hk ↦
    hg_le _ ⟨q.sortedMass_nonneg k, (q.sortedMass_le_inv_succ k).trans
      ((inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hN)⟩
  refine (tsum_ofReal_linear_tail p g hg_nn s N htail_p).trans_le
    (le_trans (ENNReal.ofReal_le_ofReal ?_) ((tsum_ofReal_linear_tail q g hg_nn s N
      htail_q).symm.trans_le (tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _))))
  have hcomp : ∑ i : Fin N, h_fn (q.sortedMass i) ≤ ∑ i : Fin N, h_fn (p.sortedMass i) :=
    ((weaklySubmajorizedBy_sortedMass h N).comp_convexOn_mono hh_conv hh_mono
      (fun i ↦ ⟨q.sortedMass_nonneg i, q.sortedMass_le_one i⟩)
      (fun i ↦ ⟨p.sortedMass_nonneg i, p.sortedMass_le_one i⟩)).sum_le
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ h_fn (q.sortedMass k)),
    Fin.sum_univ_eq_sum_range (fun k ↦ h_fn (p.sortedMass k))] at hcomp
  simp_rw [hg_eq_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith

private lemma ennreal_tsum_iSup_of_monotone {u : ℕ → ℕ → ℝ≥0∞}
    (hu : ∀ ⦃n₁ n₂ : ℕ⦄, n₁ ≤ n₂ → ∀ k : ℕ, u n₁ k ≤ u n₂ k) :
    ∑' k, ⨆ n, u n k = ⨆ n, ∑' k, u n k := by
  have hfin : ∀ s : Finset ℕ, ∑ k ∈ s, ⨆ n, u n k = ⨆ n, ∑ k ∈ s, u n k := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]; rw [ih]
      refine le_antisymm ?_ (iSup_le fun n ↦
        add_le_add (le_iSup (fun m ↦ u m a) n) (le_iSup (fun m ↦ ∑ k ∈ s, u m k) n))
      rw [ENNReal.iSup_add]; refine iSup_le fun n₁ ↦ ?_; rw [ENNReal.add_iSup]
      exact iSup_le fun n₂ ↦ le_iSup_of_le (max n₁ n₂) (add_le_add (hu (le_max_left n₁ n₂) a)
        (Finset.sum_le_sum fun k _ ↦ hu (le_max_right n₁ n₂) k))
  rw [tsum_eq_iSup_sum]; simp_rw [hfin]; rw [iSup_comm]; simp_rw [← tsum_eq_iSup_sum]

/-- Schur-concavity of `separableFunctional` under `PMF.MajorizedBy`. -/
theorem separableFunctional_le_of_majorizedBy {Y X : Type*} {q : PMF Y} {p : PMF X}
    (h : q.MajorizedBy p) {f : ℝ → ℝ} (hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f)
    (hf_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t) (hf0 : f 0 = 0) :
    separableFunctional f p ≤ separableFunctional f q := by
  rw [separableFunctional_eq_tsum_sortedMass hf0 p, separableFunctional_eq_tsum_sortedMass hf0 q]
  let g_n : ℕ → ℝ → ℝ := fun n t ↦ min ((f ((n + 1 : ℝ)⁻¹) / (n + 1 : ℝ)⁻¹) * t) (f t)
  have hmono : ∀ ⦃n₁ n₂ : ℕ⦄, n₁ ≤ n₂ → ∀ k : ℕ,
      ENNReal.ofReal (g_n n₁ (p.sortedMass k)) ≤ ENNReal.ofReal (g_n n₂ (p.sortedMass k)) := by
    intro n₁ n₂ hn k
    refine ENNReal.ofReal_le_ofReal (min_le_min (mul_le_mul_of_nonneg_right ?_
      (p.sortedMass_nonneg k)) le_rfl)
    have hδ₂₁ : ((n₂ + 1 : ℝ)⁻¹) ≤ (n₁ + 1 : ℝ)⁻¹ :=
      inv_anti₀ (by positivity : (0 : ℝ) < n₁ + 1) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hsec := concaveOn_Icc_secant_le hf_conc hf0 (by positivity) hδ₂₁
      (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n₁))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hiSup : ∀ k, (⨆ n : ℕ, ENNReal.ofReal (g_n n (p.sortedMass k))) =
      ENNReal.ofReal (f (p.sortedMass k)) := fun k ↦ by
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _)) ?_
    rcases (p.sortedMass_nonneg k).eq_or_lt with hk0 | hk_pos
    · exact le_iSup_of_le 0 (by simp [g_n, ← hk0, hf0])
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hk_pos; have hδ : 0 < (n + 1 : ℝ)⁻¹ := by positivity
      refine le_iSup_of_le n (ENNReal.ofReal_le_ofReal (le_min ?_ le_rfl))
      have hsec := concaveOn_Icc_secant_le hf_conc hf0 hδ (by simpa [one_div] using hn.le)
        (p.sortedMass_le_one k)
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
  exact (tsum_congr fun k ↦ (hiSup k).symm).trans_le ((ennreal_tsum_iSup_of_monotone hmono).trans_le
    (iSup_le fun n ↦ tsum_ofReal_concave_trunc_le h hf_conc hf0 hf_nn (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n))))

/-- `greedyLowerBoundDist P` achieves the infimum of `separableFunctional f` over $\mathcal{F}$. -/
theorem iInf_separableFunctional_eq_greedyLowerBoundDist {X Y : Type*} [Finite X] [Finite Y]
    {f : ℝ → ℝ} (hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f)
    (hf_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t) (hf0 : f 0 = 0) (P : PMF (X × Y)) :
    (⨅ (Q : PMF ℕ) (_ : ∀ y : {y : Y // P.map Prod.snd y ≠ 0},
        Q.InfoSpectrumLe (condPMF P y.1 y.2)), separableFunctional f Q) =
      separableFunctional f (greedyLowerBoundDist P) :=
  le_antisymm (iInf₂_le (greedyLowerBoundDist P) (greedyLowerBoundDist_infoSpectrumLe P))
    (le_iInf₂ fun Q hQ ↦ separableFunctional_le_of_majorizedBy
      (majorizedBy_greedyLowerBoundDist P Q hQ) hf_conc hf_nn hf0)

/-- Separable concave lower bound on functional representations: $F_f(Q^\ast) \le F_f(p_Z)$. -/
theorem separableFunctional_greedyLowerBoundDist_le_of_isFunctionalRep {X Y Z : Type*}
    [Finite X] [Finite Y] {f : ℝ → ℝ} (hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f)
    (hf_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t) (hf0 : f 0 = 0)
    {P : PMF (X × Y)} {pZ : PMF Z} {g : Y → Z → X} (h : IsFunctionalRep P pZ g) :
    separableFunctional f (greedyLowerBoundDist P) ≤ separableFunctional f pZ :=
  separableFunctional_le_of_majorizedBy
    (majorizedBy_greedyLowerBoundDist P pZ fun y ↦ isFunctionalRep_infoSpectrumLe h y.2)
    hf_conc hf_nn hf0

/-- Direct spectrum bound $K_\alpha(P_{XY})$ is at most $H_\alpha^{\mathrm{bits}}(Q^\ast)$. -/
theorem spectrumLowerBound_le_greedyLowerBoundDist {X Y : Type*} [Finite X] [Finite Y]
    (α : ℝ) (hα : 0 ≤ α) (P : PMF (X × Y)) :
    spectrumLowerBound α P ≤ pmfRenyiEntropyBits (ENNReal.ofReal α) (greedyLowerBoundDist P) := by
  rw [spectrumLowerBound_eq_spectrumEntropy α hα P,
    ← spectrumEntropy_pmfSpectrumStrict ENNReal.ofReal_ne_top (greedyLowerBoundDist P)]
  refine spectrumEntropy_mono fun t ht ↦ ?_
  rw [supSpectrumStrict_def]; exact iSup_le fun y ↦ greedyLowerBoundDist_infoSpectrumLe P y t ht.le

/-- Majorization ordering $Q^\ast \preceq_m \bigwedge_{y} P_{X \mid Y = y}$. -/
theorem greedyLowerBoundDist_majorizedBy_condMajorizationGLB {X Y : Type*} [Finite X] [Finite Y]
    (P : PMF (X × Y)) : (greedyLowerBoundDist P).MajorizedBy (condMajorizationGLB P) :=
  majorizedBy_condMajorizationGLB P fun y ↦ (greedyLowerBoundDist_infoSpectrumLe P y).majorizedBy

/-- General analytical comparison of all four lower bounds across $\alpha \in [0, \infty)$. -/
theorem lowerBound_comparison_general {X Y : Type*} [Finite X] [Finite Y] (α : ℝ) (hα : 0 ≤ α)
    (P : PMF (X × Y)) :
    (⨆ y : {y : Y // P.map Prod.snd y ≠ 0},
        pmfRenyiEntropyBits (ENNReal.ofReal α) (condPMF P y.1 y.2)) ≤ spectrumLowerBound α P ∧
    spectrumLowerBound α P ≤ pmfRenyiEntropyBits (ENNReal.ofReal α) (greedyLowerBoundDist P) ∧
    (⨆ y : {y : Y // P.map Prod.snd y ≠ 0},
        pmfRenyiEntropyBits (ENNReal.ofReal α) (condPMF P y.1 y.2)) ≤
      pmfRenyiEntropyBits (ENNReal.ofReal α) (condMajorizationGLB P) ∧
    pmfRenyiEntropyBits (ENNReal.ofReal α) (condMajorizationGLB P) ≤
      pmfRenyiEntropyBits (ENNReal.ofReal α) (greedyLowerBoundDist P) :=
  ⟨iSup_le fun y ↦ sup_pmfRenyiEntropyBits_le_spectrumLowerBound α hα P y,
    spectrumLowerBound_le_greedyLowerBoundDist α hα P,
    iSup_le fun y ↦ pmfRenyiEntropyBits_le_of_majorizedBy (condMajorizationGLB_majorizedBy P y)
      (ENNReal.ofReal α),
    pmfRenyiEntropyBits_le_of_majorizedBy (greedyLowerBoundDist_majorizedBy_condMajorizationGLB P)
      (ENNReal.ofReal α)⟩

/-- Collapse of all four lower bounds when a $\preceq_\imath$-minimum conditional exists. -/
theorem lowerBound_comparison_of_exists_infoSpectrumLe_min {X Y : Type*} [Finite X] [Finite Y]
    (α : ℝ) (hα : 0 ≤ α) (P : PMF (X × Y))
    (hmin : ∃ y₀ : {y : Y // P.map Prod.snd y ≠ 0}, ∀ y : {y : Y // P.map Prod.snd y ≠ 0},
      (condPMF P y₀.1 y₀.2).InfoSpectrumLe (condPMF P y.1 y.2)) :
    pmfRenyiEntropyBits (ENNReal.ofReal α) (greedyLowerBoundDist P) = spectrumLowerBound α P ∧
    spectrumLowerBound α P = pmfRenyiEntropyBits (ENNReal.ofReal α) (condMajorizationGLB P) ∧
    pmfRenyiEntropyBits (ENNReal.ofReal α) (condMajorizationGLB P) =
      ⨆ y : {y : Y // P.map Prod.snd y ≠ 0},
        pmfRenyiEntropyBits (ENNReal.ofReal α) (condPMF P y.1 y.2) := by
  obtain ⟨y₀, hy₀⟩ := hmin
  obtain ⟨hsup_K, hK_Q, hsup_M, hM_Q⟩ := lowerBound_comparison_general α hα P
  have hQ_le_sup : pmfRenyiEntropyBits (ENNReal.ofReal α) (greedyLowerBoundDist P) ≤
      ⨆ y : {y : Y // P.map Prod.snd y ≠ 0},
        pmfRenyiEntropyBits (ENNReal.ofReal α) (condPMF P y.1 y.2) :=
    (pmfRenyiEntropyBits_le_of_majorizedBy (majorizedBy_greedyLowerBoundDist P _ hy₀)
      (ENNReal.ofReal α)).trans (le_iSup (fun y : {y : Y // P.map Prod.snd y ≠ 0} ↦
        pmfRenyiEntropyBits (ENNReal.ofReal α) (condPMF P y.1 y.2)) y₀)
  have hQ_eq := le_antisymm hQ_le_sup (hsup_K.trans hK_Q)
  have hK_eq := le_antisymm (hK_Q.trans hQ_le_sup) hsup_K
  have hM_eq := le_antisymm (hM_Q.trans hQ_le_sup) hsup_M
  exact ⟨hQ_eq.trans hK_eq.symm, hK_eq.trans hM_eq.symm, hM_eq⟩

private lemma iSup_condRenyi_subtype_eq {X Y : Type*} (α' : ℝ≥0∞) (P : PMF (X × Y))
    (hY : ∀ y : Y, P.map Prod.snd y ≠ 0) :
    (⨆ y : {y : Y // P.map Prod.snd y ≠ 0}, pmfRenyiEntropyBits α' (condPMF P y.1 y.2)) =
      ⨆ y : Y, pmfRenyiEntropyBits α' (condPMF P y (hY y)) :=
  le_antisymm
    (iSup_le fun y ↦ le_iSup (fun y' : Y ↦ pmfRenyiEntropyBits α' (condPMF P y' (hY y'))) y.1)
    (iSup_le fun y ↦ le_iSup (fun y' : {y : Y // P.map Prod.snd y ≠ 0} ↦
      pmfRenyiEntropyBits α' (condPMF P y'.1 y'.2)) ⟨y, hY y⟩)

/-- Full-support variant of `lowerBound_comparison_of_exists_infoSpectrumLe_min`. -/
theorem lowerBound_comparison_of_exists_infoSpectrumLe_min_of_support {X Y : Type*}
    [Finite X] [Finite Y] (α : ℝ) (hα : 0 ≤ α) (P : PMF (X × Y))
    (hY : ∀ y : Y, P.map Prod.snd y ≠ 0)
    (hmin : ∃ y₀ : Y, ∀ y : Y, (condPMF P y₀ (hY y₀)).InfoSpectrumLe (condPMF P y (hY y))) :
    pmfRenyiEntropyBits (ENNReal.ofReal α) (greedyLowerBoundDist P) = spectrumLowerBound α P ∧
    spectrumLowerBound α P = pmfRenyiEntropyBits (ENNReal.ofReal α) (condMajorizationGLB P) ∧
    pmfRenyiEntropyBits (ENNReal.ofReal α) (condMajorizationGLB P) =
      ⨆ y : Y, pmfRenyiEntropyBits (ENNReal.ofReal α) (condPMF P y (hY y)) := by
  obtain ⟨y₀, hy₀⟩ := hmin
  obtain ⟨h1, h2, h3⟩ := lowerBound_comparison_of_exists_infoSpectrumLe_min α hα P
    ⟨⟨y₀, hY y₀⟩, fun y ↦ hy₀ y.1⟩
  exact ⟨h1, h2, h3.trans (iSup_condRenyi_subtype_eq (ENNReal.ofReal α) P hY)⟩

/-- Comparison when the conditional family admits a $\preceq_m$-minimum element. -/
theorem lowerBound_comparison_of_exists_majorizedBy_min {X Y : Type*} [Finite X] [Finite Y]
    (α : ℝ) (hα : 0 ≤ α) (P : PMF (X × Y))
    (hmin : ∃ y₀ : {y : Y // P.map Prod.snd y ≠ 0}, ∀ y : {y : Y // P.map Prod.snd y ≠ 0},
      (condPMF P y₀.1 y₀.2).MajorizedBy (condPMF P y.1 y.2)) :
    pmfRenyiEntropyBits (ENNReal.ofReal α) (condMajorizationGLB P) =
      (⨆ y : {y : Y // P.map Prod.snd y ≠ 0},
        pmfRenyiEntropyBits (ENNReal.ofReal α) (condPMF P y.1 y.2)) ∧
    pmfRenyiEntropyBits (ENNReal.ofReal α) (condMajorizationGLB P) ≤ spectrumLowerBound α P ∧
    spectrumLowerBound α P ≤ pmfRenyiEntropyBits (ENNReal.ofReal α) (greedyLowerBoundDist P) := by
  obtain ⟨y₀, hy₀⟩ := hmin
  obtain ⟨hsup_K, hK_Q, hsup_M, _⟩ := lowerBound_comparison_general α hα P
  have hM_eq := le_antisymm
    ((pmfRenyiEntropyBits_le_of_majorizedBy (majorizedBy_condMajorizationGLB P hy₀)
      (ENNReal.ofReal α)).trans (le_iSup (fun y : {y : Y // P.map Prod.snd y ≠ 0} ↦
        pmfRenyiEntropyBits (ENNReal.ofReal α) (condPMF P y.1 y.2)) y₀)) hsup_M
  exact ⟨hM_eq, hM_eq.le.trans hsup_K, hK_Q⟩

/-- Full-support variant of `lowerBound_comparison_of_exists_majorizedBy_min`. -/
theorem lowerBound_comparison_of_exists_majorizedBy_min_of_support {X Y : Type*}
    [Finite X] [Finite Y] (α : ℝ) (hα : 0 ≤ α) (P : PMF (X × Y))
    (hY : ∀ y : Y, P.map Prod.snd y ≠ 0)
    (hmin : ∃ y₀ : Y, ∀ y : Y, (condPMF P y₀ (hY y₀)).MajorizedBy (condPMF P y (hY y))) :
    pmfRenyiEntropyBits (ENNReal.ofReal α) (condMajorizationGLB P) =
      (⨆ y : Y, pmfRenyiEntropyBits (ENNReal.ofReal α) (condPMF P y (hY y))) ∧
    pmfRenyiEntropyBits (ENNReal.ofReal α) (condMajorizationGLB P) ≤ spectrumLowerBound α P ∧
    spectrumLowerBound α P ≤ pmfRenyiEntropyBits (ENNReal.ofReal α) (greedyLowerBoundDist P) := by
  obtain ⟨y₀, hy₀⟩ := hmin
  obtain ⟨h1, h2, h3⟩ := lowerBound_comparison_of_exists_majorizedBy_min α hα P
    ⟨⟨y₀, hY y₀⟩, fun y ↦ hy₀ y.1⟩
  exact ⟨h1.trans (iSup_condRenyi_subtype_eq (ENNReal.ofReal α) P hY), h2, h3⟩

private lemma sortedMass_fin3_antitone_eq (p : PMF (Fin 3)) (v : Fin 3 → ℝ)
    (hp : ∀ i : Fin 3, (p i).toReal = v i) (hv01 : v 1 ≤ v 0) (hv12 : v 2 ≤ v 1)
    (i : Fin 3) : p.sortedMass i.val = v i := by
  let e : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
  have h1 := p.sortedMass_eq_decSort_of_fintype e (e.symm i)
  have hanti : Antitone (fun j : Fin (Fintype.card (Fin 3)) ↦ (p (e j)).toReal) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab; rw [Fintype.card_fin] at ha hb; simp_rw [hp]
    interval_cases a <;> interval_cases b <;> simp_all [e]; linarith
  rw [TauCeti.decSort_eq_self_of_antitone hanti] at h1
  dsimp only at h1; rwa [e.apply_symm_apply, hp] at h1

/-- Intended-domain strict-separation witness on `Fin 3 × Bool`: $P_{X|Y=\mathrm{false}} =
(1/2, 1/4, 1/4)$ is a $\preceq_m$-minimum across $Y$, fails to be a $\preceq_\imath$-minimum
against $P_{X|Y=\mathrm{true}} = (3/4, 1/8, 1/8)$, and satisfies $0 <
H_1^{\mathrm{bits}}(\bigwedge_y P_{X|Y=y}) < K_1(P_{XY}) \le H_1^{\mathrm{bits}}(Q^\ast) \le
H_1^\star(P_{XY}) < \infty$. -/
theorem exists_strict_separation_majorizedBy_min :
    ∃ (P : PMF (Fin 3 × Bool)) (hY : ∀ y : Bool, P.map Prod.snd y ≠ 0),
      (∀ y : Bool, (condPMF P false (hY false)).MajorizedBy (condPMF P y (hY y))) ∧
      ¬ (condPMF P false (hY false)).InfoSpectrumLe (condPMF P true (hY true)) ∧
      0 < pmfRenyiEntropyBits 1 (condMajorizationGLB P) ∧
      pmfRenyiEntropyBits 1 (condMajorizationGLB P) =
        (⨆ y : Bool, pmfRenyiEntropyBits 1 (condPMF P y (hY y))) ∧
      pmfRenyiEntropyBits 1 (condMajorizationGLB P) < spectrumLowerBound 1 P ∧
      spectrumLowerBound 1 P ≤ pmfRenyiEntropyBits 1 (greedyLowerBoundDist P) ∧
      pmfRenyiEntropyBits 1 (greedyLowerBoundDist P) ≤ minEntropyFunctionalRep 1 P ∧
      minEntropyFunctionalRep 1 P < ∞ := by
  let vQ : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]; let vP : Fin 3 → ℝ := ![3 / 4, 1 / 8, 1 / 8]
  have hvQ : ∀ i : Fin 3, 0 ≤ vQ i := fun i ↦ by fin_cases i <;> norm_num [vQ]
  have hvP : ∀ i : Fin 3, 0 ≤ vP i := fun i ↦ by fin_cases i <;> norm_num [vP]
  let Q : PMF (Fin 3) := PMF.ofFintype (fun i ↦ ENNReal.ofReal (vQ i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hvQ i]; norm_num [vQ, Fin.sum_univ_three])
  let P₁ : PMF (Fin 3) := PMF.ofFintype (fun i ↦ ENNReal.ofReal (vP i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hvP i]; norm_num [vP, Fin.sum_univ_three])
  have hsum1 : ∑ x : Fin 3, P₁ x = 1 := by simpa [tsum_fintype] using P₁.tsum_coe
  have hsum0 : ∑ x : Fin 3, Q x = 1 := by simpa [tsum_fintype] using Q.tsum_coe
  let wXY : Fin 3 × Bool → ℝ≥0∞ := fun xy ↦
    ENNReal.ofReal (1 / 2) * if xy.2 then P₁ xy.1 else Q xy.1
  let P : PMF (Fin 3 × Bool) := PMF.ofFintype wXY (by
    rw [Fintype.sum_prod_type_right, Fintype.sum_bool]; dsimp only [wXY]
    simp only [↓reduceIte, Bool.false_eq_true, ← Finset.mul_sum, hsum1, hsum0, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  have hP_snd : ∀ y : Bool, P.map Prod.snd y = ENNReal.ofReal (1 / 2) := fun y ↦ by
    rw [PMF.map_snd_apply, tsum_fintype]; dsimp only [P, wXY]
    simp only [PMF.ofFintype_apply, ← Finset.mul_sum]; cases y <;> simp [hsum0, hsum1]
  have hhalf_ne : ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hY : ∀ y : Bool, P.map Prod.snd y ≠ 0 := fun y ↦ by rw [hP_snd y]; exact hhalf_ne
  have hcond_false : condPMF P false (hY false) = Q := by
    ext x; rw [condPMF_apply, hP_snd false]; dsimp only [P, wXY]
    simp only [PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
    rw [mul_comm (ENNReal.ofReal (1 / 2)) (Q x), mul_assoc,
      ENNReal.mul_inv_cancel hhalf_ne ENNReal.ofReal_ne_top, mul_one]
  have hcond_true : condPMF P true (hY true) = P₁ := by
    ext x; rw [condPMF_apply, hP_snd true]; dsimp only [P, wXY]
    simp only [PMF.ofFintype_apply, ↓reduceIte]
    rw [mul_comm (ENNReal.ofReal (1 / 2)) (P₁ x), mul_assoc,
      ENNReal.mul_inv_cancel hhalf_ne ENNReal.ofReal_ne_top, mul_one]
  have hQ_eval : ∀ i : Fin 3, (Q i).toReal = vQ i := fun i ↦ ENNReal.toReal_ofReal (hvQ i)
  have hP₁_eval : ∀ i : Fin 3, (P₁ i).toReal = vP i := fun i ↦ ENNReal.toReal_ofReal (hvP i)
  have hQ_sort := sortedMass_fin3_antitone_eq Q vQ hQ_eval (by norm_num [vQ]) (by norm_num [vQ])
  have hP₁_sort := sortedMass_fin3_antitone_eq P₁ vP hP₁_eval (by norm_num [vP]) (by norm_num [vP])
  have hmaj_all : ∀ y : Bool, (condPMF P false (hY false)).MajorizedBy (condPMF P y (hY y)) := by
    intro y; rw [hcond_false]; cases y; · rw [hcond_false]; exact PMF.majorizedBy_refl Q
    rw [hcond_true, PMF.majorizedBy_def]; rintro (_ | _ | _ | k)
    · simp
    · have hq0 := hQ_sort 0; have hp0 := hP₁_sort 0; dsimp only [Fin.val_zero] at hq0 hp0
      simp only [zero_add, Finset.sum_range_one, hq0, hp0]; norm_num [vQ, vP]
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have hq0 := hQ_sort 0; have hq1 := hQ_sort 1; have hp0 := hP₁_sort 0; have hp1 := hP₁_sort 1
      dsimp only [Fin.val_zero, Fin.val_one] at hq0 hq1 hp0 hp1
      rw [hq0, hq1, hp0, hp1]; norm_num [vQ, vP]
    · have htail : ∀ r : PMF (Fin 3), ∑ i ∈ Finset.range (k + 3), r.sortedMass i = 1 := fun r ↦ by
        rw [← r.tsum_sortedMass_eq_one]
        refine (tsum_eq_sum fun j hj ↦ r.sortedMass_eq_zero_of_card_le ?_).symm
        rw [Finset.mem_range, not_lt] at hj; simpa using (by omega : 3 ≤ j)
      rw [htail Q, htail P₁]
  have hspec_Q : ∀ {t : ℝ}, 2 ≤ t → pmfSpectrumStrict Q t = 0 := fun {t} ht ↦ by
    rw [pmfSpectrumStrict_eq_tsum_lt (by linarith), tsum_fintype]
    have hrpow : (2 : ℝ) ^ (-t) ≤ 1 / 4 := (show (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℝ)) by norm_num) ▸
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [hQ_eval i]
    exact ite_eq_right_iff.mpr fun hlt ↦
      absurd (hrpow.trans (by fin_cases i <;> norm_num [vQ])) (not_le.mpr hlt)
  have hspec_P₁ : ∀ {t : ℝ}, t ∈ Set.Ico (2 : ℝ) 3 →
      ENNReal.ofReal (1 / 4) ≤ pmfSpectrumStrict P₁ t := fun {t} ⟨ht2, ht3⟩ ↦ by
    rw [pmfSpectrumStrict_eq_tsum_lt (by linarith), tsum_fintype, Fin.sum_univ_three]
    have hrpow : (1 / 8 : ℝ) < (2 : ℝ) ^ (-t) :=
      (show (1 / 8 : ℝ) = (2 : ℝ) ^ (-(3 : ℝ)) by norm_num) ▸
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    have h1 : (P₁ 1).toReal < (2 : ℝ) ^ (-t) := by rw [hP₁_eval 1]; simpa [vP] using hrpow
    have h2 : (P₁ 2).toReal < (2 : ℝ) ^ (-t) := by rw [hP₁_eval 2]; simpa [vP] using hrpow
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
    have hadd : P₁ 1 + P₁ 2 = ENNReal.ofReal (1 / 4) := by
      dsimp only [P₁, vP]
      simp only [PMF.ofFintype_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    exact (by rw [zero_add, hadd] : ENNReal.ofReal (1 / 4) = 0 + P₁ 1 + P₁ 2).trans_le
      (add_le_add (add_le_add zero_le le_rfl) le_rfl)
  have hnot_info : ¬ (condPMF P false (hY false)).InfoSpectrumLe (condPMF P true (hY true)) := by
    rw [hcond_false, hcond_true, PMF.infoSpectrumLe_iff]; push Not; refine ⟨2, by norm_num, ?_⟩
    rw [hspec_Q le_rfl]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).trans_le (hspec_P₁ ⟨le_rfl, by norm_num⟩)
  obtain ⟨hM_eq_sup, _, hK_le_Q⟩ :=
    lowerBound_comparison_of_exists_majorizedBy_min_of_support 1 zero_le_one P hY ⟨false, hmaj_all⟩
  rw [ENNReal.ofReal_one] at hM_eq_sup hK_le_Q
  have hM_eq_Q : pmfRenyiEntropyBits 1 (condMajorizationGLB P) = pmfRenyiEntropyBits 1 Q := by
    refine hM_eq_sup.trans (le_antisymm (iSup_le fun y ↦ ?_) ?_)
    · have hmaj := hmaj_all y; rw [hcond_false] at hmaj
      exact pmfRenyiEntropyBits_le_of_majorizedBy hmaj 1
    · rw [← hcond_false]
      exact le_iSup (fun y : Bool ↦ pmfRenyiEntropyBits 1 (condPMF P y (hY y))) false
  have hM_pos : 0 < pmfRenyiEntropyBits 1 (condMajorizationGLB P) := by
    rw [hM_eq_Q, pos_iff_ne_zero]; intro h0
    obtain ⟨a, ha⟩ := (pmfRenyiEntropyBits_eq_zero_iff 1 Q).mp h0
    have ha_le : (Q a).toReal ≤ 1 / 2 := by rw [hQ_eval a]; fin_cases a <;> norm_num [vQ]
    rw [ha, PMF.pure_apply_self, ENNReal.toReal_one] at ha_le; linarith
  have hQ_int : pmfRenyiEntropyBits 1 Q = ∫⁻ t in Set.Ioo (0 : ℝ) 2, pmfSpectrumStrict Q t := by
    rw [← spectrumEntropy_pmfSpectrumStrict ENNReal.one_ne_top Q, spectrumEntropy_one]
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 2 ∪ Set.Ici (2 : ℝ) := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      exact ⟨fun ht ↦ lt_or_ge t 2 |>.imp_left (fun h ↦ ⟨ht, h⟩),
        fun h ↦ h.elim And.left (fun h2 ↦ by linarith)⟩
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) 2) (Set.Ici (2 : ℝ)) :=
      Set.disjoint_left.mpr fun _ ht1 ht2 ↦ not_lt.mpr ht2 ht1.2
    rw [hunion, lintegral_union measurableSet_Ici hdisj,
      setLIntegral_congr_fun measurableSet_Ici
        (fun _ (ht : _ ∈ Set.Ici (2 : ℝ)) ↦ hspec_Q ht)]; simp
  have hK_ge : pmfRenyiEntropyBits 1 Q + ENNReal.ofReal (1 / 4) ≤ spectrumLowerBound 1 P := by
    rw [spectrumLowerBound_one, hQ_int]
    have hsub : Set.Ioo (0 : ℝ) 2 ∪ Set.Ico (2 : ℝ) 3 ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦
      ht.elim And.left (fun h ↦ Set.mem_Ioi.mpr (by linarith [h.1]))
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) 2) (Set.Ico (2 : ℝ) 3) :=
      Set.disjoint_left.mpr fun _ ht1 ht2 ↦ not_lt.mpr ht2.1 ht1.2
    refine le_trans (add_le_add ?_ ?_)
      ((lintegral_union measurableSet_Ico hdisj).symm.trans_le (lintegral_mono_set hsub))
    · refine lintegral_mono fun t ↦ ?_; rw [supSpectrumStrict_def, ← hcond_false]
      exact le_iSup (fun y : {y : Bool // P.map Prod.snd y ≠ 0} ↦
        pmfSpectrumStrict (condPMF P y.1 y.2) t) ⟨false, hY false⟩
    · refine (by rw [setLIntegral_const, Real.volume_Ico]; norm_num :
        ENNReal.ofReal (1 / 4) = ∫⁻ _ in Set.Ico (2 : ℝ) 3, ENNReal.ofReal (1 / 4)).trans_le ?_
      refine setLIntegral_mono' measurableSet_Ico fun t ht ↦ (hspec_P₁ ht).trans ?_
      rw [supSpectrumStrict_def, ← hcond_true]
      exact le_iSup (fun y : {y : Bool // P.map Prod.snd y ≠ 0} ↦
        pmfSpectrumStrict (condPMF P y.1 y.2) t) ⟨true, hY true⟩
  have hM_lt_K : pmfRenyiEntropyBits 1 (condMajorizationGLB P) < spectrumLowerBound 1 P := by
    rw [hM_eq_Q]
    have hlt := ENNReal.add_lt_add_left
      ((pmfRenyiEntropyBits_le_log2_card 1 Q).trans_lt ENNReal.ofReal_lt_top).ne
      (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 4))
    rw [add_zero] at hlt; exact hlt.trans_le hK_ge
  have hQ_le_star :
      pmfRenyiEntropyBits 1 (greedyLowerBoundDist P) ≤ minEntropyFunctionalRep 1 P := by
    simpa only [ENNReal.ofReal_one] using
      greedyLowerBoundDist_le_minEntropyFunctionalRep 1 zero_le_one P
  have hstar_lt_top : minEntropyFunctionalRep 1 P < ∞ := by
    rw [minEntropyFunctionalRep_eq_minEntropyCoupling_of_support 1 zero_le_one P hY]
    let π_ind : PMF (Bool → Fin 3) := (Q.prod P₁).map (fun qp y ↦ if y then qp.2 else qp.1)
    have hπ : IsCoupling (fun y : Bool ↦ condPMF P y (hY y)) π_ind := fun y ↦ by
      dsimp only [π_ind]; rw [PMF.map_comp]; cases y
      · rw [hcond_false]; ext x
        rw [show (Function.eval false ∘ fun (qp : Fin 3 × Fin 3) b ↦ if b then qp.2 else qp.1) =
            Prod.fst from rfl, PMF.map_fst_apply]
        simp_rw [PMF.prod_apply]; rw [ENNReal.tsum_mul_left, P₁.tsum_coe, mul_one]
      · rw [hcond_true]; ext x
        rw [show (Function.eval true ∘ fun (qp : Fin 3 × Fin 3) b ↦ if b then qp.2 else qp.1) =
            Prod.snd from rfl, PMF.map_snd_apply]
        simp_rw [PMF.prod_apply]; rw [ENNReal.tsum_mul_right, Q.tsum_coe, one_mul]
    have hle := minEntropyCoupling_le_of_isCoupling 1 hπ; rw [ENNReal.ofReal_one] at hle
    exact hle.trans_lt ((pmfRenyiEntropyBits_le_log2_card 1 π_ind).trans_lt ENNReal.ofReal_lt_top)
  exact ⟨P, hY, hmaj_all, hnot_info, hM_pos, hM_eq_sup, hM_lt_K, hK_le_Q, hQ_le_star, hstar_lt_top⟩

end Papers.arxiv_2305_05745

end
