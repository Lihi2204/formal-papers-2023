module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qunqiang Feng, Shuai Guo, Zhishui Hu,
   "Average Jaccard index of random graphs", arXiv:2311.09804, https://arxiv.org/abs/2311.09804,
   DOI: https://doi.org/10.1017/jpr.2023.112. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2311_09804.Basic
public import Papers.arxiv_2311_09804.RemainderDefinitions

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2311_09804.InverseMoments
import Papers.arxiv_2311_09804.PairJaccardMoments
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Edge-Block Independence and Moment Estimates for Remainder Covariances

This module collects the internal edge-block independence decompositions, three-edge moment
identities, negative-moment binomial bounds, and one-shared-vertex covariance term bounds needed to
estimate `cov[pairRemainder · 0 1, pairRemainder · 0 2]` and
`cov[pairRemainder · 0 1, pairRemainder · 2 3]`, proved under standard Lean axioms.

## Main declarations

- **Restricted union counts and edge supports**: `restUnionCount`, `pairRestEdges`,
  `restUnionCount_eq_of_inter_eq`, `restUnionCount_singleton_eq_add_pair`,
  `restUnionCount_eq_of_subset_inter_eq`, `disjoint_edgeSupport_pairRestEdges`.
- **Scaled inverse-union errors and moment bounds**: `scaledUnionErr`, `scaledUnionErrShift`,
  `eventually_integral_scaledUnionErr_sq_le`, `eventually_integral_scaledUnionErrShift_sq_le`,
  `eventually_integral_inv_one_add_pow_four_le`, `den_ge_sq`,
  `integral_scaledUnionErrShift_mul_le`, `sum_bool_mul_scaledUnionErr`.
- **Centered pair values and disjoint-block splitting**: `centeredPairVal`, `boolInd`,
  `integral_abs_centeredPairVal_mul_le`, `centeredPairContrib_eq_of_edgeSet`,
  `orInd_eq_of_edgeSet`, `integral_mul_eq_of_disjoint_edgeSet`.
- **Covariance sum and one-shared-vertex bounds**: `covariance_pairRemainder_eq_sum`,
  `abs_integral_oneShared_diag_le`, `abs_integral_oneShared_int_le`, `sum_bdy_bound`.

## Source correspondence

`main.tex` (Section 3, auxiliary estimates for Eqs. `(28)`–`(35)`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_09804

open Asymptotics Filter MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory SimpleGraph Topology

/-! ### 4. Disjoint edge-block and three-edge moment helpers -/

section EdgeBlockHelpers

/-- Number of common-or-adjacent neighbors of `i` or `j` outside `{i, j} ∪ S`. -/
noncomputable def restUnionCount {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n)
    (S : Finset (Fin n)) : ℕ :=
  ∑ r ∈ Finset.univ.filter (fun r ↦ r ≠ i ∧ r ≠ j ∧ r ∉ S),
    let _ := Classical.propDecidable
    if G.Adj i r ∨ G.Adj j r then 1 else 0

/-- Edge support of `restUnionCount G i j S`: pairs `{i, r}` and `{j, r}` with `r ∉ {i, j} ∪ S`. -/
def pairRestEdges {n : ℕ} (i j : Fin n) (S : Finset (Fin n)) : Set (Sym2 (Fin n)) :=
  {e | ∃ r, r ≠ i ∧ r ≠ j ∧ r ∉ S ∧ (e = s(i, r) ∨ e = s(j, r))}

lemma mem_pairRestEdges {n : ℕ} {i j : Fin n} {S : Finset (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ pairRestEdges i j S ↔ ∃ r, r ≠ i ∧ r ≠ j ∧ r ∉ S ∧ (e = s(i, r) ∨ e = s(j, r)) :=
  Iff.rfl

/-- Restricted union count depends only on the graph's edges within `pairRestEdges i j S`. -/
lemma restUnionCount_eq_of_inter_eq {n : ℕ} {i j : Fin n} {S : Finset (Fin n)}
    {G₁ G₂ : SimpleGraph (Fin n)}
    (h : G₁.edgeSet ∩ pairRestEdges i j S = G₂.edgeSet ∩ pairRestEdges i j S) :
    restUnionCount G₁ i j S = restUnionCount G₂ i j S := by
  simp only [restUnionCount]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_filter] at hr
  have hi : G₁.Adj i r ↔ G₂.Adj i r := by
    have hm : s(i, r) ∈ G₁.edgeSet ∩ pairRestEdges i j S ↔
        s(i, r) ∈ G₂.edgeSet ∩ pairRestEdges i j S := by rw [h]
    have hmem : s(i, r) ∈ pairRestEdges i j S := ⟨r, hr.2.1, hr.2.2.1, hr.2.2.2, Or.inl rfl⟩
    simpa [SimpleGraph.mem_edgeSet, hmem] using hm
  have hj : G₁.Adj j r ↔ G₂.Adj j r := by
    have hm : s(j, r) ∈ G₁.edgeSet ∩ pairRestEdges i j S ↔
        s(j, r) ∈ G₂.edgeSet ∩ pairRestEdges i j S := by rw [h]
    have hmem : s(j, r) ∈ pairRestEdges i j S := ⟨r, hr.2.1, hr.2.2.1, hr.2.2.2, Or.inr rfl⟩
    simpa [SimpleGraph.mem_edgeSet, hmem] using hm
  classical
  simp only [hi, hj]
  congr 1

private lemma card_filter_ne_ne_not_mem {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {S : Finset (Fin n)} (hiS : i ∉ S) (hjS : j ∉ S) :
    #(Finset.univ.filter fun r : Fin n ↦ r ≠ i ∧ r ≠ j ∧ r ∉ S) = n - 2 - S.card := by
  have heq : (Finset.univ.filter fun r : Fin n ↦ r ≠ i ∧ r ≠ j ∧ r ∉ S) =
      ((Finset.univ.erase i).erase j) \ S := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_erase]
    tauto
  have hsub : S ⊆ (Finset.univ.erase i).erase j := by
    intro r hr; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ hjS (h ▸ hr), fun h ↦ hiS (h ▸ hr)⟩
  have hcard1 : ((Finset.univ.erase i).erase j).card = n - 2 := by
    have hjU : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hjU, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, Nat.sub_sub]
  rw [heq, Finset.card_sdiff_of_subset hsub, hcard1]

private lemma hasLaw_restUnionCount_binomial {n : ℕ} (p : unitInterval) {i j : Fin n}
    (hij : i ≠ j) {S : Finset (Fin n)} (hiS : i ∉ S) (hjS : j ∉ S) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦ restUnionCount G i j S)
      Bin(n - 2 - S.card, pUnion p) G(Fin n, p) := by
  let S₀ : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ r ≠ i ∧ r ≠ j ∧ r ∉ S
  let W := {r : Fin n // r ≠ i ∧ r ≠ j ∧ r ∉ S}
  let e : W ≃ S₀ :=
    { toFun := fun r ↦ ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩⟩
      invFun := fun r ↦ ⟨r.1, (Finset.mem_filter.mp r.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  classical
  let X : W → SimpleGraph (Fin n) → ℕ :=
    fun r G ↦ if G.Adj i r.1 ∨ G.Adj j r.1 then 1 else 0
  have hind : iIndepFun X G(Fin n, p) := by
    refine iIndepFun_of_disjoint_edgeSet_blocks
      (E := fun r : W ↦ {s(i, r.1), s(j, r.1)}) (fun r₁ r₂ hne ↦ ?_) _ (fun r G₁ G₂ h ↦ ?_) p
    · dsimp only
      rw [Set.disjoint_left]
      intro e he₁ he₂
      have hr : r₁.1 ≠ r₂.1 := fun h ↦ hne (Subtype.ext h)
      rcases he₁ with rfl | rfl <;> rcases he₂ with h | h <;>
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hr h2
      · exact r₂.2.1 h1.symm
      · exact hr h2
      · exact r₁.2.2.1 h2
      · exact hr h2
      · exact r₁.2.1 h2
      · exact hr h2
      · exact r₂.2.2.1 h1.symm
    · have ha1 : G₁.Adj i r.1 ↔ G₂.Adj i r.1 := by
        have hm : s(i, r.1) ∈ G₁.edgeSet ∩ {s(i, r.1), s(j, r.1)} ↔
            s(i, r.1) ∈ G₂.edgeSet ∩ {s(i, r.1), s(j, r.1)} := by rw [h]
        simpa [SimpleGraph.mem_edgeSet] using hm
      have ha2 : G₁.Adj j r.1 ↔ G₂.Adj j r.1 := by
        have hm : s(j, r.1) ∈ G₁.edgeSet ∩ {s(i, r.1), s(j, r.1)} ↔
            s(j, r.1) ∈ G₂.edgeSet ∩ {s(i, r.1), s(j, r.1)} := by rw [h]
        simpa [SimpleGraph.mem_edgeSet] using hm
      simp [X, ha1, ha2]
  have hlaw : ∀ r : W, HasLaw (X r) Ber((1 : ℕ), 0, pUnion p) G(Fin n, p) := by
    intro r
    let A : Set (SimpleGraph (Fin n)) := {G | G.Adj i r.1 ∨ G.Adj j r.1}
    have hmA : MeasurableSet A := (Set.toFinite _).measurableSet
    have hXind : X r = A.indicator (1 : SimpleGraph (Fin n) → ℕ) := by
      ext G; by_cases hG : G.Adj i r.1 ∨ G.Adj j r.1 <;> simp [X, A, hG]
    have hprob : (G(Fin n, p)).real A = (pUnion p : ℝ) := by
      let H : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet {s(i, r.1), s(j, r.1)}
      have hne_edge : s(i, r.1) ≠ s(j, r.1) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hij h1
        · exact r.2.1 h1.symm
      have hdisj : Disjoint ({s(i, r.1), s(j, r.1)} : Set (Sym2 (Fin n))) Sym2.diagSet := by
        rw [Set.disjoint_left]
        rintro e (rfl | rfl)
        · exact Sym2.mk_isDiag_iff.not.mpr r.2.1.symm
        · exact Sym2.mk_isDiag_iff.not.mpr r.2.2.1.symm
      have hedge : H.edgeSet = {s(i, r.1), s(j, r.1)} := by
        rw [SimpleGraph.edgeSet_fromEdgeSet, hdisj.sdiff_eq_left]
      have hncard : H.edgeSet.ncard = 2 := by rw [hedge, Set.ncard_pair hne_edge]
      have hc : Aᶜ = {G : SimpleGraph (Fin n) | Disjoint H G} := by
        ext G
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, ← SimpleGraph.disjoint_edgeSet,
          hedge, Set.disjoint_left, Set.mem_insert_iff, Set.mem_singleton_iff, A]
        refine ⟨fun ⟨h1, h2⟩ e he heG ↦ ?_, fun h ↦ ⟨h (Or.inl rfl), h (Or.inr rfl)⟩⟩
        rcases he with rfl | rfl <;> [exact h1 heG; exact h2 heG]
      have hcompl := probReal_compl_eq_one_sub (μ := G(Fin n, p)) hmA
      rw [hc, SimpleGraph.binomialRandom_real_disjoint p (Set.toFinite _), hncard] at hcompl
      rw [coe_pUnion_eq_one_sub]
      linarith
    have hber := ProbabilityTheory.hasLaw_indicator_one_bernoulliMeasure (M := ℕ)
      (P := G(Fin n, p)) hmA.nullMeasurableSet
    have hparam : (⟨(G(Fin n, p)).real A,
        ⟨measureReal_nonneg, hprob.le.trans (pUnion p).2.2⟩⟩ : unitInterval) = pUnion p :=
      Subtype.ext hprob
    rw [hparam] at hber
    rwa [hXind]
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind hlaw
  have hcardW : Fintype.card W = n - 2 - S.card := by
    rw [Fintype.card_congr e, Fintype.card_coe, card_filter_ne_ne_not_mem hij hiS hjS]
  rw [hcardW] at hsum
  have hfun : (fun G : SimpleGraph (Fin n) ↦ ∑ r : W, X r G) =
      fun G ↦ restUnionCount G i j S := by
    ext G
    dsimp only [restUnionCount]
    rw [← Finset.sum_coe_sort S₀ (fun r ↦ let _ := Classical.propDecidable;
      if G.Adj i r ∨ G.Adj j r then 1 else 0)]
    exact Fintype.sum_equiv e (fun r : W ↦ X r G)
      (fun r : S₀ ↦ let _ := Classical.propDecidable; if G.Adj i r.1 ∨ G.Adj j r.1 then 1 else 0)
      (fun _ ↦ by dsimp [X]; congr 1)
  rwa [hfun] at hsum

private lemma pairUnionCount_eq_add_restUnionCount_singleton {n : ℕ} (G : SimpleGraph (Fin n))
    {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) :
    pairUnionCount G i j =
      (let _ := Classical.propDecidable; if G.Adj i k ∨ G.Adj j k then 1 else 0) +
        restUnionCount G i j {k} := by
  let S₁ : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ r ≠ i ∧ r ≠ j
  have hcard_eq : (unionNeighborFinset G i j).card =
      ∑ r ∈ S₁, let _ := Classical.propDecidable; if G.Adj i r ∨ G.Adj j r then 1 else 0 := by
    classical
    have heq : unionNeighborFinset G i j = S₁.filter (fun r ↦ G.Adj i r ∨ G.Adj j r) := by
      ext r; simp only [mem_unionNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, S₁]
      tauto
    rw [heq, Finset.card_filter]
    refine Finset.sum_congr rfl fun r _ ↦ by congr 1
  rw [pairUnionCount_def, hcard_eq, restUnionCount]
  have hk_mem : k ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki, hkj⟩
  rw [← Finset.add_sum_erase S₁ _ hk_mem]
  have hs : S₁.erase k =
      Finset.univ.filter (fun r : Fin n ↦ r ≠ i ∧ r ≠ j ∧ r ∉ ({k} : Finset (Fin n))) := by
    ext r
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      S₁]
    tauto
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr hs fun _ _ ↦ rfl)

/-- Splits out a single vertex `l ∉ {i, j, k}` from `restUnionCount G i j {k}`. -/
lemma restUnionCount_singleton_eq_add_pair {n : ℕ} (G : SimpleGraph (Fin n))
    {i j k l : Fin n} (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k) :
    restUnionCount G i j {k} =
      (let _ := Classical.propDecidable; if G.Adj i l ∨ G.Adj j l then 1 else 0) +
        restUnionCount G i j {k, l} := by
  simp only [restUnionCount]
  have hl_mem : l ∈ Finset.univ.filter (fun r : Fin n ↦ r ≠ i ∧ r ≠ j ∧ r ∉ ({k} : Finset _)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli, hlj, by simp [hlk]⟩
  rw [← Finset.add_sum_erase _ _ hl_mem]
  have hs : (Finset.univ.filter (fun r : Fin n ↦ r ≠ i ∧ r ≠ j ∧ r ∉ ({k} : Finset _))).erase l =
      Finset.univ.filter (fun r : Fin n ↦ r ≠ i ∧ r ≠ j ∧ r ∉ ({k, l} : Finset (Fin n))) := by
    ext r
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.mem_insert]
    tauto
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr hs fun _ _ ↦ rfl)

/-- Scaled inverse-union error term `((n - 2) * p * (2 - p)) / (1 + m) - 1`. -/
noncomputable def scaledUnionErr (n : ℕ) (p : unitInterval) (m : ℕ) : ℝ :=
  ((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) / (1 + (m : ℝ)) - 1

/-- Shifted scaled inverse-union error term `((n - 2) * p * (2 - p)) / (1 + a + m) - 1`. -/
noncomputable def scaledUnionErrShift (n : ℕ) (p : unitInterval) (a m : ℕ) : ℝ :=
  ((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) / (1 + (a : ℝ) + (m : ℝ)) - 1

private lemma pairRemainder_eq_sum_scaledUnionErr {n : ℕ} (p : unitInterval)
    (G : SimpleGraph (Fin n)) (i j : Fin n) :
    pairRemainder n p G i j =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ i ∧ k ≠ j),
        centeredPairContrib p G i j k * scaledUnionErr n p (restUnionCount G i j {k})) /
        (((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) ^ 2) := by
  by_cases hT : pairUnionCount G i j = 0
  · rw [pairRemainder_of_pairUnionCount_eq_zero n p hT]
    have hzero : ∀ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ i ∧ k ≠ j),
        centeredPairContrib p G i j k * scaledUnionErr n p (restUnionCount G i j {k}) = 0 := by
      intro k hk
      rw [Finset.mem_filter] at hk
      have hnot : ¬ (G.Adj i k ∨ G.Adj j k) := fun h ↦ by
        have hmem : k ∈ unionNeighborFinset G i j := mem_unionNeighborFinset.mpr ⟨hk.2.1, hk.2.2, h⟩
        rw [pairUnionCount_def, Finset.card_eq_zero] at hT
        simp [hT] at hmem
      have hV0 : centeredPairContrib p G i j k = 0 := by
        by_contra hne; exact hnot (adj_or_adj_of_centeredPairContrib_ne_zero hne)
      simp [hV0]
    rw [Finset.sum_eq_zero hzero, zero_div]
  · rw [pairRemainder_of_pairUnionCount_ne_zero n p hT]
    have hsum_V : (2 - (p : ℝ)) * (pairCommonCount G i j : ℝ) -
          (p : ℝ) * (pairUnionCount G i j : ℝ) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ i ∧ k ≠ j),
          centeredPairContrib p G i j k :=
      (sum_centeredPairContrib p G i j).symm
    have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ i ∧ k ≠ j),
        centeredPairContrib p G i j k * scaledUnionErr n p (restUnionCount G i j {k}) =
          centeredPairContrib p G i j k *
            (((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) / (pairUnionCount G i j : ℝ) - 1) := by
      intro k hk
      rw [Finset.mem_filter] at hk
      by_cases hadj : G.Adj i k ∨ G.Adj j k
      · have hsplit := pairUnionCount_eq_add_restUnionCount_singleton G hk.2.1 hk.2.2
        have hcast : (pairUnionCount G i j : ℝ) = 1 + (restUnionCount G i j {k} : ℝ) := by
          rw [hsplit]; simp [hadj]
        simp only [scaledUnionErr, hcast]
      · have hV0 : centeredPairContrib p G i j k = 0 := by
          by_contra hne; exact hadj (adj_or_adj_of_centeredPairContrib_ne_zero hne)
        simp [hV0]
    rw [hsum_V, Finset.sum_div, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hterm k hk]
    ring

private def edgeAtom (b : Bool) (x : ℝ) : ℝ := if b then x else 1 - x

private def edgeProbWeight (p : unitInterval) (b : Bool) : ℝ :=
  if b then (p : ℝ) else 1 - (p : ℝ)

private lemma integral_edgeAtom_binomialRandom {n : ℕ} (p : unitInterval)
    {u v : Fin n} (huv : u ≠ v) (b : Bool) :
    ∫ G : SimpleGraph (Fin n), edgeAtom b (edgeInd G u v) ∂G(Fin n, p) =
      edgeProbWeight p b := by
  cases b <;> simp only [edgeAtom, edgeProbWeight, Bool.false_eq_true, ↓reduceIte]
  · rw [integral_sub (integrable_const 1) (integrable_binomialRandom_fun p _),
      integral_const, probReal_univ, one_smul, integral_edgeInd p huv]
  · exact integral_edgeInd p huv

private lemma integral_comp_three_edgeInd {n : ℕ} (p : unitInterval)
    {a₁ b₁ a₂ b₂ a₃ b₃ : Fin n}
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂) (h3 : a₃ ≠ b₃)
    (h12 : s(a₁, b₁) ≠ s(a₂, b₂)) (h13 : s(a₁, b₁) ≠ s(a₃, b₃)) (h23 : s(a₂, b₂) ≠ s(a₃, b₃))
    (F : ℝ → ℝ → ℝ → ℝ) :
    ∫ G : SimpleGraph (Fin n), F (edgeInd G a₁ b₁) (edgeInd G a₂ b₂) (edgeInd G a₃ b₃)
        ∂G(Fin n, p) =
      ∑ x₁ : Bool, ∑ x₂ : Bool, ∑ x₃ : Bool,
        edgeProbWeight p x₁ * edgeProbWeight p x₂ * edgeProbWeight p x₃ *
          F (if x₁ then 1 else 0) (if x₂ then 1 else 0) (if x₃ then 1 else 0) := by
  let pairs : Fin 3 → Fin n × Fin n := fun m ↦ match m with
    | 0 => (a₁, b₁) | 1 => (a₂, b₂) | 2 => (a₃, b₃)
  have hind : iIndepFun
      (fun (m : Fin 3) (G : SimpleGraph (Fin n)) ↦ edgeInd G (pairs m).1 (pairs m).2)
      G(Fin n, p) := by
    refine iIndepFun_of_disjoint_edgeSet_blocks
      (E := fun m : Fin 3 ↦ {s((pairs m).1, (pairs m).2)})
      (fun m₁ m₂ hm ↦ ?_) _ (fun m G₁ G₂ h ↦ ?_) p
    · dsimp only
      rw [Set.disjoint_singleton]
      fin_cases m₁ <;> fin_cases m₂ <;> dsimp only [pairs] <;>
        first | exact absurd rfl hm | exact h12 | exact h13 | exact h23 |
          exact h12.symm | exact h13.symm | exact h23.symm
    · have hadj : G₁.Adj (pairs m).1 (pairs m).2 ↔ G₂.Adj (pairs m).1 (pairs m).2 := by
        have hm' : s((pairs m).1, (pairs m).2) ∈
              G₁.edgeSet ∩ {s((pairs m).1, (pairs m).2)} ↔
            s((pairs m).1, (pairs m).2) ∈
              G₂.edgeSet ∩ {s((pairs m).1, (pairs m).2)} := by rw [h]
        simpa [SimpleGraph.mem_edgeSet] using hm'
      by_cases h1' : G₁.Adj (pairs m).1 (pairs m).2
      · simp [h1', hadj.mp h1']
      · simp [h1', mt hadj.mpr h1']
  have hdecom :
      (fun G : SimpleGraph (Fin n) ↦
        F (edgeInd G a₁ b₁) (edgeInd G a₂ b₂) (edgeInd G a₃ b₃)) =
      fun G ↦ ∑ x₁ : Bool, ∑ x₂ : Bool, ∑ x₃ : Bool,
        F (if x₁ then 1 else 0) (if x₂ then 1 else 0) (if x₃ then 1 else 0) *
          (edgeAtom x₁ (edgeInd G a₁ b₁) * edgeAtom x₂ (edgeInd G a₂ b₂) *
            edgeAtom x₃ (edgeInd G a₃ b₃)) := by
    ext G
    rcases edgeInd_mem_zero_one G a₁ b₁ with h1G | h1G <;>
      rcases edgeInd_mem_zero_one G a₂ b₂ with h2G | h2G <;>
      rcases edgeInd_mem_zero_one G a₃ b₃ with h3G | h3G <;>
      simp [h1G, h2G, h3G, edgeAtom]
  rw [hdecom]
  simp_rw [integral_finsetSum Finset.univ fun _ _ ↦ integrable_binomialRandom_fun p _]
  refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦
    Finset.sum_congr rfl fun x₃ _ ↦ ?_
  rw [integral_const_mul]
  let f : Fin 3 → ℝ → ℝ := fun m ↦ match m with
    | 0 => edgeAtom x₁ | 1 => edgeAtom x₂ | 2 => edgeAtom x₃
  have hprod :
      (fun G : SimpleGraph (Fin n) ↦
        edgeAtom x₁ (edgeInd G a₁ b₁) * edgeAtom x₂ (edgeInd G a₂ b₂) *
          edgeAtom x₃ (edgeInd G a₃ b₃)) =
      fun G ↦ ∏ m : Fin 3, f m (edgeInd G (pairs m).1 (pairs m).2) := by
    ext G; simp [Fin.prod_univ_three, pairs, f, mul_assoc]
  have hcont_atom : ∀ b : Bool, Continuous (edgeAtom b) := fun b ↦ by
    cases b
    · exact (continuous_const.sub continuous_id).congr (fun _ ↦ rfl)
    · exact continuous_id.congr (fun _ ↦ rfl)
  have hf_meas : ∀ m : Fin 3, AEStronglyMeasurable (f m)
      (Measure.map (fun G ↦ edgeInd G (pairs m).1 (pairs m).2) G(Fin n, p)) := by
    intro m
    fin_cases m <;> exact (hcont_atom _).aestronglyMeasurable
  rw [hprod, hind.integral_fun_prod_comp (fun m ↦ (measurable_edgeInd _ _).aemeasurable) hf_meas,
    Fin.prod_univ_three]
  dsimp only [f, pairs]
  rw [integral_edgeAtom_binomialRandom p h1 x₁, integral_edgeAtom_binomialRandom p h2 x₂,
    integral_edgeAtom_binomialRandom p h3 x₃]
  ring

/-- Bivariate polynomial `(2 - p) * (a * b) - p * max a b` evaluating `centeredPairContrib`. -/
noncomputable def centeredPairVal (p : unitInterval) (a b : ℝ) : ℝ :=
  (2 - (p : ℝ)) * (a * b) - (p : ℝ) * max a b

lemma centeredPairContrib_eq_val {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n))
    (i j k : Fin n) :
    centeredPairContrib p G i j k = centeredPairVal p (edgeInd G i k) (edgeInd G j k) := rfl

lemma centeredPairVal_comm (p : unitInterval) (a b : ℝ) :
    centeredPairVal p a b = centeredPairVal p b a := by
  simp only [centeredPairVal, mul_comm, max_comm]

private lemma integral_centeredPairVal_mul {n : ℕ} (p : unitInterval)
    {a₁ b₁ a₂ b₂ a₃ b₃ : Fin n}
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂) (h3 : a₃ ≠ b₃)
    (h12 : s(a₁, b₁) ≠ s(a₂, b₂)) (h13 : s(a₁, b₁) ≠ s(a₃, b₃)) (h23 : s(a₂, b₂) ≠ s(a₃, b₃)) :
    ∫ G : SimpleGraph (Fin n),
        centeredPairVal p (edgeInd G a₁ b₁) (edgeInd G a₂ b₂) *
          centeredPairVal p (edgeInd G a₁ b₁) (edgeInd G a₃ b₃) ∂G(Fin n, p) =
      (p : ℝ) ^ 3 * (1 - (p : ℝ)) := by
  rw [integral_comp_three_edgeInd p h1 h2 h3 h12 h13 h23
    (fun x y z ↦ centeredPairVal p x y * centeredPairVal p x z)]
  simp [centeredPairVal, edgeProbWeight]
  ring

/-- Real `{0, 1}` indicator comparing the classical truth value of `P` to `a : Bool`. -/
noncomputable def boolInd (P : Prop) (a : Bool) : ℝ :=
  if @decide P (Classical.propDecidable P) = a then 1 else 0

lemma boolInd_nonneg (P : Prop) (a : Bool) : 0 ≤ boolInd P a := by
  dsimp only [boolInd]; split_ifs <;> norm_num

lemma boolInd_congr {P Q : Prop} (h : P ↔ Q) (a : Bool) :
    boolInd P a = boolInd Q a := by
  by_cases hP : P
  · simp [boolInd, hP, h.mp hP]
  · simp [boolInd, hP, mt h.mpr hP]

lemma boolInd_sum_bool (P : Prop) : (∑ a : Bool, boolInd P a) = 1 := by
  by_cases hP : P <;> simp [boolInd, hP]

private lemma boolInd_true_of_pos {P : Prop} (h : P) : boolInd P true = 1 := by
  simp [boolInd, h]

private lemma boolInd_false_of_pos {P : Prop} (h : P) : boolInd P false = 0 := by
  simp [boolInd, h]

private lemma boolInd_true_of_neg {P : Prop} (h : ¬P) : boolInd P true = 0 := by
  simp [boolInd, h]

private lemma boolInd_false_of_neg {P : Prop} (h : ¬P) : boolInd P false = 1 := by
  simp [boolInd, h]

private lemma integral_centeredPairVal_mul_or_ind {n : ℕ} (p : unitInterval)
    {a₁ b₁ a₂ b₂ a₃ b₃ : Fin n}
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂) (h3 : a₃ ≠ b₃)
    (h12 : s(a₁, b₁) ≠ s(a₂, b₂)) (h13 : s(a₁, b₁) ≠ s(a₃, b₃)) (h23 : s(a₂, b₂) ≠ s(a₃, b₃))
    (flag : Bool) :
    ∫ G : SimpleGraph (Fin n),
        centeredPairVal p (edgeInd G a₁ b₁) (edgeInd G a₂ b₂) *
          boolInd (G.Adj a₁ b₁ ∨ G.Adj a₃ b₃) flag ∂G(Fin n, p) =
      (if flag then (1 : ℝ) else -1) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 := by
  have hfn : (fun G : SimpleGraph (Fin n) ↦
      centeredPairVal p (edgeInd G a₁ b₁) (edgeInd G a₂ b₂) *
        boolInd (G.Adj a₁ b₁ ∨ G.Adj a₃ b₃) flag) =
      fun G ↦ centeredPairVal p (edgeInd G a₁ b₁) (edgeInd G a₂ b₂) *
        (if ((edgeInd G a₁ b₁ = 1 ∨ edgeInd G a₃ b₃ = 1) ↔ flag = true) then (1 : ℝ) else 0) := by
    ext G
    by_cases h1G : G.Adj a₁ b₁ <;> by_cases h3G : G.Adj a₃ b₃ <;>
      cases flag <;> simp [boolInd, h1G, h3G]
  rw [hfn, integral_comp_three_edgeInd p h1 h2 h3 h12 h13 h23
    (fun x y z ↦ centeredPairVal p x y * (if ((x = 1 ∨ z = 1) ↔ flag = true) then 1 else 0))]
  cases flag <;> simp [centeredPairVal, edgeProbWeight] <;> ring

/-- Three-edge $L^1$ bound on products of two `centeredPairVal` factors sharing edge
`(a₁, b₁)` under `G(Fin n, p)`. -/
lemma integral_abs_centeredPairVal_mul_le {n : ℕ} (p : unitInterval)
    {a₁ b₁ a₂ b₂ a₃ b₃ : Fin n}
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂) (h3 : a₃ ≠ b₃)
    (h12 : s(a₁, b₁) ≠ s(a₂, b₂)) (h13 : s(a₁, b₁) ≠ s(a₃, b₃)) (h23 : s(a₂, b₂) ≠ s(a₃, b₃)) :
    ∫ G : SimpleGraph (Fin n),
        |centeredPairVal p (edgeInd G a₁ b₁) (edgeInd G a₂ b₂) *
          centeredPairVal p (edgeInd G a₁ b₁) (edgeInd G a₃ b₃)| ∂G(Fin n, p) ≤
      10 * (p : ℝ) ^ 3 * (1 - (p : ℝ)) := by
  rw [integral_comp_three_edgeInd p h1 h2 h3 h12 h13 h23
    (fun x y z ↦ |centeredPairVal p x y * centeredPairVal p x z|)]
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hp1 : (p : ℝ) ≤ 1 := unitInterval.le_one p
  simp only [Fintype.sum_bool, centeredPairVal, edgeProbWeight]
  norm_num [abs_mul, abs_of_nonneg hp0]
  have ha1 : |2 - (p : ℝ) - (p : ℝ)| = 2 * (1 - (p : ℝ)) := by
    rw [show 2 - (p : ℝ) - (p : ℝ) = 2 * (1 - (p : ℝ)) by ring, abs_of_nonneg (by linarith)]
  rw [ha1]
  have hid :
      (p : ℝ) * (p : ℝ) * (p : ℝ) * ((2 - (p : ℝ) - (p : ℝ)) * (2 - (p : ℝ) - (p : ℝ))) +
          (p : ℝ) * (p : ℝ) * (1 - (p : ℝ)) * (2 * (1 - (p : ℝ)) * (p : ℝ)) +
        ((p : ℝ) * (1 - (p : ℝ)) * (p : ℝ) * ((p : ℝ) * (2 * (1 - (p : ℝ)))) +
          (p : ℝ) * (1 - (p : ℝ)) * (1 - (p : ℝ)) * ((p : ℝ) * (p : ℝ))) +
        (1 - (p : ℝ)) * (p : ℝ) * (p : ℝ) * ((p : ℝ) * (p : ℝ)) =
      (p : ℝ) ^ 3 * (1 - (p : ℝ)) * (9 * (1 - (p : ℝ)) + (p : ℝ)) := by ring
  rw [hid]
  have hle : 9 * (1 - (p : ℝ)) + (p : ℝ) ≤ 10 := by linarith
  have hnn : 0 ≤ (p : ℝ) ^ 3 * (1 - (p : ℝ)) := by
    have : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr hp1
    positivity
  calc (p : ℝ) ^ 3 * (1 - (p : ℝ)) * (9 * (1 - (p : ℝ)) + (p : ℝ))
      ≤ (p : ℝ) ^ 3 * (1 - (p : ℝ)) * 10 := mul_le_mul_of_nonneg_left hle hnn
    _ = 10 * (p : ℝ) ^ 3 * (1 - (p : ℝ)) := by ring

end EdgeBlockHelpers

/-! ### 5. Asymptotic covariances of `pairRemainder` -/

section AsymptoticCovariances

private lemma abs_mul_le_sq_add_sq_div_two (x y : ℝ) : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
  nlinarith [sq_nonneg (|x| - |y|), abs_mul x y, sq_abs x, sq_abs y]

private lemma integral_mul_le_half_sum_sq {n : ℕ} (p : unitInterval)
    (f g : SimpleGraph (Fin n) → ℝ) :
    |∫ G : SimpleGraph (Fin n), f G * g G ∂G(Fin n, p)| ≤
      ((∫ G : SimpleGraph (Fin n), f G ^ 2 ∂G(Fin n, p)) +
        ∫ G : SimpleGraph (Fin n), g G ^ 2 ∂G(Fin n, p)) / 2 := by
  refine (abs_integral_le_integral_abs).trans ((integral_mono (integrable_binomialRandom_fun p _)
    (integrable_binomialRandom_fun p _) (fun G ↦ abs_mul_le_sq_add_sq_div_two _ _)).trans_eq ?_)
  rw [integral_div, integral_add (integrable_binomialRandom_fun p _)
    (integrable_binomialRandom_fun p _)]

private lemma edgeInd_eq_of_edgeSet_inter_eq {n : ℕ} {E : Set (Sym2 (Fin n))}
    {G₁ G₂ : SimpleGraph (Fin n)} (h : G₁.edgeSet ∩ E = G₂.edgeSet ∩ E)
    {u v : Fin n} (huv : s(u, v) ∈ E) : edgeInd G₁ u v = edgeInd G₂ u v := by
  have hadj : G₁.Adj u v ↔ G₂.Adj u v := by
    have hm : s(u, v) ∈ G₁.edgeSet ∩ E ↔ s(u, v) ∈ G₂.edgeSet ∩ E := by rw [h]
    simpa [SimpleGraph.mem_edgeSet, huv] using hm
  by_cases h1 : G₁.Adj u v
  · rw [edgeInd_of_adj h1, edgeInd_of_adj (hadj.mp h1)]
  · rw [edgeInd_of_not_adj h1, edgeInd_of_not_adj (mt hadj.mpr h1)]

/-- `centeredPairContrib p G i j k` depends only on the restriction of `G.edgeSet` to any set `E`
containing `s(i, k)` and `s(j, k)`. -/
lemma centeredPairContrib_eq_of_edgeSet {n : ℕ} (p : unitInterval)
    {E : Set (Sym2 (Fin n))} {G₁ G₂ : SimpleGraph (Fin n)}
    (h : G₁.edgeSet ∩ E = G₂.edgeSet ∩ E) {i j k : Fin n}
    (hi : s(i, k) ∈ E) (hj : s(j, k) ∈ E) :
    centeredPairContrib p G₁ i j k = centeredPairContrib p G₂ i j k := by
  simp only [centeredPairContrib_eq_val, edgeInd_eq_of_edgeSet_inter_eq h hi,
    edgeInd_eq_of_edgeSet_inter_eq h hj]

/-- Disjunction of two adjacency predicates is determined by `G.edgeSet ∩ E` when both edge pairs
belong to `E`. -/
lemma orInd_eq_of_edgeSet {n : ℕ} {E : Set (Sym2 (Fin n))} {G₁ G₂ : SimpleGraph (Fin n)}
    (h : G₁.edgeSet ∩ E = G₂.edgeSet ∩ E) {u₁ v₁ u₂ v₂ : Fin n}
    (h1 : s(u₁, v₁) ∈ E) (h2 : s(u₂, v₂) ∈ E) :
    (G₁.Adj u₁ v₁ ∨ G₁.Adj u₂ v₂) ↔ (G₂.Adj u₁ v₁ ∨ G₂.Adj u₂ v₂) := by
  have ha1 : G₁.Adj u₁ v₁ ↔ G₂.Adj u₁ v₁ := by
    have hm : s(u₁, v₁) ∈ G₁.edgeSet ∩ E ↔ s(u₁, v₁) ∈ G₂.edgeSet ∩ E := by rw [h]
    simpa [SimpleGraph.mem_edgeSet, h1] using hm
  have ha2 : G₁.Adj u₂ v₂ ↔ G₂.Adj u₂ v₂ := by
    have hm : s(u₂, v₂) ∈ G₁.edgeSet ∩ E ↔ s(u₂, v₂) ∈ G₂.edgeSet ∩ E := by rw [h]
    simpa [SimpleGraph.mem_edgeSet, h2] using hm
  exact or_congr ha1 ha2

/-- `restUnionCount G i j S` is determined by `G.edgeSet ∩ E` whenever `pairRestEdges i j S ⊆ E`.
-/
lemma restUnionCount_eq_of_subset_inter_eq {n : ℕ} {i j : Fin n} {S : Finset (Fin n)}
    {E : Set (Sym2 (Fin n))} (hsub : pairRestEdges i j S ⊆ E) {G₁ G₂ : SimpleGraph (Fin n)}
    (h : G₁.edgeSet ∩ E = G₂.edgeSet ∩ E) :
    restUnionCount G₁ i j S = restUnionCount G₂ i j S := by
  refine restUnionCount_eq_of_inter_eq ?_
  ext e; simp only [Set.mem_inter_iff]
  exact ⟨fun ⟨hG, hP⟩ ↦ ⟨((Set.ext_iff.mp h e).mp ⟨hG, hsub hP⟩).1, hP⟩,
    fun ⟨hG, hP⟩ ↦ ⟨((Set.ext_iff.mp h e).mpr ⟨hG, hsub hP⟩).1, hP⟩⟩

/-- Edges supported inside a vertex subset `T ⊆ {u, v} ∪ S` are disjoint from
`pairRestEdges u v S`. -/
lemma disjoint_edgeSupport_pairRestEdges {n : ℕ} {T : Set (Fin n)} {u v : Fin n}
    {S : Finset (Fin n)} (hT : ∀ x, x ∈ T → x = u ∨ x = v ∨ x ∈ S) :
    Disjoint {e : Sym2 (Fin n) | ∀ x ∈ e, x ∈ T} (pairRestEdges u v S) := by
  rw [Set.disjoint_left]
  rintro e heT ⟨r, hru, hrv, hrS, rfl | rfl⟩ <;>
    exact absurd (hT r (heT r (by simp))) (by tauto)

/-- Expectation of a product of two graph functionals supported on disjoint edge sets `E₁` and
`E₂` factors under `G(Fin n, p)`. -/
lemma integral_mul_eq_of_disjoint_edgeSet {n : ℕ} (p : unitInterval)
    {E₁ E₂ : Set (Sym2 (Fin n))} (hdisj : Disjoint E₁ E₂)
    {f g : SimpleGraph (Fin n) → ℝ}
    (hf : ∀ G₁ G₂, G₁.edgeSet ∩ E₁ = G₂.edgeSet ∩ E₁ → f G₁ = f G₂)
    (hg : ∀ G₁ G₂, G₁.edgeSet ∩ E₂ = G₂.edgeSet ∩ E₂ → g G₁ = g G₂) :
    ∫ G : SimpleGraph (Fin n), f G * g G ∂G(Fin n, p) =
      (∫ G : SimpleGraph (Fin n), f G ∂G(Fin n, p)) *
        (∫ G : SimpleGraph (Fin n), g G ∂G(Fin n, p)) := by
  let E : Bool → Set (Sym2 (Fin n)) := fun b ↦ if b then E₁ else E₂
  let X : Bool → SimpleGraph (Fin n) → ℝ := fun b ↦ if b then f else g
  have hind : IndepFun f g G(Fin n, p) := (iIndepFun_of_disjoint_edgeSet_blocks (E := E)
    (fun b₁ b₂ hb ↦ by cases b₁ <;> cases b₂ <;> first | exact absurd rfl hb | exact hdisj.symm |
      exact hdisj)
    X (fun b G₁ G₂ hG ↦ by cases b <;> [exact hg G₁ G₂ hG; exact hf G₁ G₂ hG]) p).indepFun
    (by decide : (true : Bool) ≠ false)
  exact hind.integral_fun_mul_eq_mul_integral
    (SimpleGraph.measurable_of_fintype_simpleGraph _).stronglyMeasurable.aestronglyMeasurable
    (SimpleGraph.measurable_of_fintype_simpleGraph _).stronglyMeasurable.aestronglyMeasurable

private lemma integral_three_block_mul {n : ℕ} (p : unitInterval)
    {E₁ E₂ E₃ : Set (Sym2 (Fin n))}
    (h12 : Disjoint E₁ E₂) (h13 : Disjoint E₁ E₃) (h23 : Disjoint E₂ E₃)
    {f₁ f₂ f₃ : SimpleGraph (Fin n) → ℝ}
    (hf₁ : ∀ G₁ G₂, G₁.edgeSet ∩ E₁ = G₂.edgeSet ∩ E₁ → f₁ G₁ = f₁ G₂)
    (hf₂ : ∀ G₁ G₂, G₁.edgeSet ∩ E₂ = G₂.edgeSet ∩ E₂ → f₂ G₁ = f₂ G₂)
    (hf₃ : ∀ G₁ G₂, G₁.edgeSet ∩ E₃ = G₂.edgeSet ∩ E₃ → f₃ G₁ = f₃ G₂) :
    ∫ G : SimpleGraph (Fin n), (f₁ G * f₂ G) * f₃ G ∂G(Fin n, p) =
      (∫ G, f₁ G ∂G(Fin n, p)) * (∫ G, f₂ G ∂G(Fin n, p)) * (∫ G, f₃ G ∂G(Fin n, p)) := by
  have hf₁₂ : ∀ G₁ G₂, G₁.edgeSet ∩ (E₁ ∪ E₂) = G₂.edgeSet ∩ (E₁ ∪ E₂) →
      f₁ G₁ * f₂ G₁ = f₁ G₂ * f₂ G₂ := fun G₁ G₂ h ↦ by
    have h1 : G₁.edgeSet ∩ E₁ = G₂.edgeSet ∩ E₁ := by
      ext e; simp only [Set.mem_inter_iff]
      exact ⟨fun ⟨hG, he⟩ ↦ ⟨((Set.ext_iff.mp h e).mp ⟨hG, Or.inl he⟩).1, he⟩,
        fun ⟨hG, he⟩ ↦ ⟨((Set.ext_iff.mp h e).mpr ⟨hG, Or.inl he⟩).1, he⟩⟩
    have h2 : G₁.edgeSet ∩ E₂ = G₂.edgeSet ∩ E₂ := by
      ext e; simp only [Set.mem_inter_iff]
      exact ⟨fun ⟨hG, he⟩ ↦ ⟨((Set.ext_iff.mp h e).mp ⟨hG, Or.inr he⟩).1, he⟩,
        fun ⟨hG, he⟩ ↦ ⟨((Set.ext_iff.mp h e).mpr ⟨hG, Or.inr he⟩).1, he⟩⟩
    rw [hf₁ G₁ G₂ h1, hf₂ G₁ G₂ h2]
  rw [integral_mul_eq_of_disjoint_edgeSet p (Disjoint.union_left h13 h23) hf₁₂ hf₃,
    integral_mul_eq_of_disjoint_edgeSet p h12 hf₁ hf₂]

private lemma sub_nat_mul_pUnion_ge {n c : ℕ} (hc : 2 * c ≤ n) (p : unitInterval) :
    (n : ℝ) * (p : ℝ) / 2 ≤ ((n - c : ℕ) : ℝ) * (pUnion p : ℝ) := by
  have hcast : ((n - c : ℕ) : ℝ) = (n : ℝ) - (c : ℝ) := Nat.cast_sub (by omega)
  have h2c : (2 : ℝ) * (c : ℝ) ≤ (n : ℝ) := by exact_mod_cast hc
  have hn2 : (n : ℝ) / 2 ≤ ((n - c : ℕ) : ℝ) := by rw [hcast]; linarith
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have h2p : 1 ≤ 2 - (p : ℝ) := by linarith [unitInterval.le_one p]
  have hnc0 : 0 ≤ ((n - c : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [coe_pUnion]
  have hmul : (n : ℝ) / 2 * (p : ℝ) * 1 ≤ ((n - c : ℕ) : ℝ) * (p : ℝ) * (2 - (p : ℝ)) := by
    gcongr
  linarith

/-- Eventual `O(1 / (n * p n))` bound on the second moment of `scaledUnionErr n (p n)` under
`Bin(n - 3, pUnion (p n))` when `n * p n → ∞`. -/
lemma eventually_integral_scaledUnionErr_sq_le {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∫ m : ℕ, scaledUnionErr n (p n) m ^ 2 ∂Bin(n - 3, pUnion (p n)) ≤
        C / ((n : ℝ) * (p n : ℝ)) := by
  have hn_top := tendsto_natCast_of_tendsto_mul_unitInterval hp
  have hsub := tendsto_sub_nat_mul_pUnion 3 hp
  obtain ⟨C, hC⟩ := (lemma1_binomial_inverse_sq_seq_binomial (m := fun n ↦ n - 3)
    (p := fun n ↦ pUnion (p n)) (a := 1) (b := 1) zero_le_one one_pos hsub).bound
  let K : ℝ := max C 0
  refine ⟨2 * K, mul_nonneg zero_le_two (le_max_right _ _), ?_⟩
  filter_upwards [hC, hn_top.eventually_ge_atTop 6, hp.eventually_gt_atTop 0,
    hsub.eventually_gt_atTop 0] with n hCn hn6 hnp0 hMpos
  have hn6' : 6 ≤ n := by exact_mod_cast hn6
  have hcast : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := Nat.cast_sub (by omega)
  have heq : (fun m : ℕ ↦ scaledUnionErr n (p n) m ^ 2) =
      fun m : ℕ ↦ ((((n - 3 : ℕ) : ℝ) + 1) * (pUnion (p n) : ℝ) / (1 + (m : ℝ)) - 1) ^ 2 := by
    ext m; simp only [scaledUnionErr, hcast, coe_pUnion]; ring_nf
  rw [heq]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.norm_of_nonneg (div_nonneg zero_le_one hMpos.le)] at hCn
  have hinv : 1 / (((n - 3 : ℕ) : ℝ) * (pUnion (p n) : ℝ)) ≤ 2 / ((n : ℝ) * (p n : ℝ)) := by
    rw [div_le_div_iff₀ hMpos hnp0]; linarith [sub_nat_mul_pUnion_ge (by omega : 2 * 3 ≤ n) (p n)]
  calc ∫ m : ℕ, ((((n - 3 : ℕ) : ℝ) + 1) * (pUnion (p n) : ℝ) / (1 + (m : ℝ)) - 1) ^ 2
        ∂Bin(n - 3, pUnion (p n))
      ≤ K * (1 / (((n - 3 : ℕ) : ℝ) * (pUnion (p n) : ℝ))) :=
        hCn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg zero_le_one hMpos.le))
    _ ≤ K * (2 / ((n : ℝ) * (p n : ℝ))) := mul_le_mul_of_nonneg_left hinv (le_max_right _ _)
    _ = 2 * K / ((n : ℝ) * (p n : ℝ)) := by ring

/-- Eventual `O(1 / (n * p n))` bound on the second moment of `scaledUnionErrShift n (p n) a`
under `Bin(n - 4, pUnion (p n))` when `n * p n → ∞`. -/
lemma eventually_integral_scaledUnionErrShift_sq_le {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) (a : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∫ m : ℕ, scaledUnionErrShift n (p n) a m ^ 2 ∂Bin(n - 4, pUnion (p n)) ≤
        C / ((n : ℝ) * (p n : ℝ)) := by
  have hn_top := tendsto_natCast_of_tendsto_mul_unitInterval hp
  have hsub := tendsto_sub_nat_mul_pUnion 4 hp
  obtain ⟨C, hC⟩ := (lemma1_binomial_inverse_sq_seq_binomial (m := fun n ↦ n - 4)
    (p := fun n ↦ pUnion (p n)) (a := 2) (b := 1 + (a : ℝ)) (by norm_num)
    (by positivity) hsub).bound
  let K : ℝ := max C 0
  refine ⟨2 * K, mul_nonneg zero_le_two (le_max_right _ _), ?_⟩
  filter_upwards [hC, hn_top.eventually_ge_atTop 8, hp.eventually_gt_atTop 0,
    hsub.eventually_gt_atTop 0] with n hCn hn8 hnp0 hMpos
  have hn8' : 8 ≤ n := by exact_mod_cast hn8
  have hcast : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := Nat.cast_sub (by omega)
  have heq : (fun m : ℕ ↦ scaledUnionErrShift n (p n) a m ^ 2) =
      fun m : ℕ ↦ ((((n - 4 : ℕ) : ℝ) + 2) * (pUnion (p n) : ℝ) /
        (1 + (a : ℝ) + (m : ℝ)) - 1) ^ 2 := by
    ext m; simp only [scaledUnionErrShift, hcast, coe_pUnion]; ring_nf
  rw [heq]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.norm_of_nonneg (div_nonneg zero_le_one hMpos.le)] at hCn
  have hinv : 1 / (((n - 4 : ℕ) : ℝ) * (pUnion (p n) : ℝ)) ≤ 2 / ((n : ℝ) * (p n : ℝ)) := by
    rw [div_le_div_iff₀ hMpos hnp0]; linarith [sub_nat_mul_pUnion_ge (by omega : 2 * 4 ≤ n) (p n)]
  calc ∫ m : ℕ, ((((n - 4 : ℕ) : ℝ) + 2) * (pUnion (p n) : ℝ) / (1 + (a : ℝ) + (m : ℝ)) - 1) ^ 2
        ∂Bin(n - 4, pUnion (p n))
      ≤ K * (1 / (((n - 4 : ℕ) : ℝ) * (pUnion (p n) : ℝ))) :=
        hCn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg zero_le_one hMpos.le))
    _ ≤ K * (2 / ((n : ℝ) * (p n : ℝ))) := mul_le_mul_of_nonneg_left hinv (le_max_right _ _)
    _ = 2 * K / ((n : ℝ) * (p n : ℝ)) := by ring

/-- Eventual `O(1 / (n * p n) ^ 4)` bound on the fourth negative moment `E[(1 + X) ^ (-4)]` under
`Bin(n - 4, pUnion (p n))` when `n * p n → ∞`. -/
lemma eventually_integral_inv_one_add_pow_four_le {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∫ m : ℕ, (1 + (m : ℝ)) ^ (-4 : ℝ) ∂Bin(n - 4, pUnion (p n)) ≤
        C / ((n : ℝ) * (p n : ℝ)) ^ 4 := by
  have hn_top := tendsto_natCast_of_tendsto_mul_unitInterval hp
  have hsub := tendsto_sub_nat_mul_pUnion 4 hp
  obtain ⟨C, hC⟩ := (lemma2_binomial_inverse_rpow_isBigO (m := fun n ↦ n - 4)
    (p := fun n ↦ pUnion (p n)) (X := fun _ (k : ℕ) ↦ k) (fun _ ↦ HasLaw.id)
    one_pos (by norm_num : (0 : ℝ) < 4) hsub).bound
  let K : ℝ := max C 0
  refine ⟨16 * K, mul_nonneg (by norm_num) (le_max_right _ _), ?_⟩
  filter_upwards [hC, hn_top.eventually_ge_atTop 8, hp.eventually_gt_atTop 0,
    hsub.eventually_gt_atTop 0] with n hCn hn8 hnp0 hMpos
  have hn8' : 8 ≤ n := by exact_mod_cast hn8
  have hM_ge := sub_nat_mul_pUnion_ge (by omega : 2 * 4 ≤ n) (p n)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hMpos.le _)] at hCn
  have hrpow_le : (((n - 4 : ℕ) : ℝ) * (pUnion (p n) : ℝ)) ^ (-4 : ℝ) ≤
      16 / ((n : ℝ) * (p n : ℝ)) ^ 4 := by
    have hdiv := Real.rpow_le_rpow_of_nonpos (by positivity) hM_ge (by norm_num : (-4 : ℝ) ≤ 0)
    refine hdiv.trans_eq ?_
    rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  calc ∫ m : ℕ, (1 + (m : ℝ)) ^ (-4 : ℝ) ∂Bin(n - 4, pUnion (p n))
      ≤ K * (((n - 4 : ℕ) : ℝ) * (pUnion (p n) : ℝ)) ^ (-4 : ℝ) :=
        hCn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hMpos.le _))
    _ ≤ K * (16 / ((n : ℝ) * (p n : ℝ)) ^ 4) :=
        mul_le_mul_of_nonneg_left hrpow_le (le_max_right _ _)
    _ = 16 * K / ((n : ℝ) * (p n : ℝ)) ^ 4 := by ring

/-- Lower bound `((n * p) ^ 2) / 4 ≤ (((n - 2) * p * (2 - p) ^ 2) ^ 2)` for `4 ≤ n`. -/
lemma den_ge_sq {n : ℕ} (hn : 4 ≤ n) (p : unitInterval) :
    ((n : ℝ) * (p : ℝ)) ^ 2 / 4 ≤ (((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) ^ 2) ^ 2 := by
  have hn2 : (n : ℝ) / 2 ≤ (n : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn20 : 0 ≤ (n : ℝ) - 2 := by linarith
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have h2p : 1 ≤ (2 - (p : ℝ)) ^ 2 := one_le_pow₀ (by linarith [unitInterval.le_one p])
  have hge : (n : ℝ) * (p : ℝ) / 2 ≤ ((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) ^ 2 := by
    have hmul : (n : ℝ) / 2 * (p : ℝ) * 1 ≤ ((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) ^ 2 := by
      gcongr
    linarith
  linarith [pow_le_pow_left₀ (by positivity) hge 2,
    show ((n : ℝ) * (p : ℝ) / 2) ^ 2 = ((n : ℝ) * (p : ℝ)) ^ 2 / 4 by ring]

/-- Expands `cov[pairRemainder · i₁ j₁, pairRemainder · i₂ j₂; G(Fin n, p)]` as a double sum
over pairs of non-endpoint vertices `k ∉ {i₁, j₁}` and `l ∉ {i₂, j₂}` for `3 ≤ n`, `0 < p`,
`i₁ ≠ j₁`, and `i₂ ≠ j₂`. -/
lemma covariance_pairRemainder_eq_sum {n : ℕ} (hn : 3 ≤ n) {p : unitInterval}
    (hp : 0 < (p : ℝ)) {i₁ j₁ i₂ j₂ : Fin n} (h1 : i₁ ≠ j₁) (h2 : i₂ ≠ j₂) :
    cov[fun G ↦ pairRemainder n p G i₁ j₁, fun G ↦ pairRemainder n p G i₂ j₂; G(Fin n, p)] =
      (∑ x ∈ (Finset.univ.filter fun k : Fin n ↦ k ≠ i₁ ∧ k ≠ j₁) ×ˢ
            (Finset.univ.filter fun l : Fin n ↦ l ≠ i₂ ∧ l ≠ j₂),
        ∫ G : SimpleGraph (Fin n),
          centeredPairContrib p G i₁ j₁ x.1 * centeredPairContrib p G i₂ j₂ x.2 *
            scaledUnionErr n p (restUnionCount G i₁ j₁ {x.1}) *
            scaledUnionErr n p (restUnionCount G i₂ j₂ {x.2}) ∂G(Fin n, p)) /
        (((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) ^ 2) ^ 2 := by
  rw [covariance_eq_sub (memLp_two_binomialRandom_fun p _) (memLp_two_binomialRandom_fun p _),
    integral_pairRemainder hn hp h1, integral_pairRemainder hn hp h2, mul_zero, sub_zero]
  let F₁ : Finset (Fin n) := Finset.univ.filter fun k ↦ k ≠ i₁ ∧ k ≠ j₁
  let F₂ : Finset (Fin n) := Finset.univ.filter fun l ↦ l ≠ i₂ ∧ l ≠ j₂
  have hfun : (fun G : SimpleGraph (Fin n) ↦
        pairRemainder n p G i₁ j₁ * pairRemainder n p G i₂ j₂) =
      fun G ↦ (∑ x ∈ F₁ ×ˢ F₂,
          centeredPairContrib p G i₁ j₁ x.1 * centeredPairContrib p G i₂ j₂ x.2 *
            scaledUnionErr n p (restUnionCount G i₁ j₁ {x.1}) *
            scaledUnionErr n p (restUnionCount G i₂ j₂ {x.2})) /
        (((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) ^ 2) ^ 2 := by
    ext G
    rw [pairRemainder_eq_sum_scaledUnionErr p G i₁ j₁,
      pairRemainder_eq_sum_scaledUnionErr p G i₂ j₂, div_mul_div_comm, ← sq, Finset.sum_mul_sum,
      ← Finset.sum_product']
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ by ring
  change ∫ G, pairRemainder n p G i₁ j₁ * pairRemainder n p G i₂ j₂ ∂G(Fin n, p) = _
  rw [hfun, integral_div, integral_finsetSum (F₁ ×ˢ F₂) fun _ _ ↦ integrable_binomialRandom_fun p _]

/-- AM–GM / Cauchy–Schwarz upper bound on the cross-expectation of two shifted scaled-union
error factors with cardinality-`2` excluded vertex sets `S₁` and `S₂`. -/
lemma integral_scaledUnionErrShift_mul_le {n : ℕ} (p : unitInterval)
    {u₁ v₁ u₂ v₂ : Fin n} {S₁ S₂ : Finset (Fin n)}
    (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂) (hc1 : S₁.card = 2) (hc2 : S₂.card = 2)
    (hu1 : u₁ ∉ S₁) (hv1 : v₁ ∉ S₁) (hu2 : u₂ ∉ S₂) (hv2 : v₂ ∉ S₂) (a b : Bool) :
    |∫ G : SimpleGraph (Fin n),
        scaledUnionErrShift n p (if a then 1 else 0) (restUnionCount G u₁ v₁ S₁) *
          scaledUnionErrShift n p (if b then 1 else 0) (restUnionCount G u₂ v₂ S₂) ∂G(Fin n, p)| ≤
      ((∫ m : ℕ, scaledUnionErrShift n p (if a then 1 else 0) m ^ 2 ∂Bin(n - 4, pUnion p)) +
        ∫ m : ℕ, scaledUnionErrShift n p (if b then 1 else 0) m ^ 2 ∂Bin(n - 4, pUnion p)) /
        2 := by
  have hlaw1 : HasLaw (fun G : SimpleGraph (Fin n) ↦ restUnionCount G u₁ v₁ S₁)
      Bin(n - 4, pUnion p) G(Fin n, p) := by
    have hsub : n - 2 - S₁.card = n - 4 := by rw [hc1]; omega
    simpa [hsub] using hasLaw_restUnionCount_binomial p h1 hu1 hv1
  have hlaw2 : HasLaw (fun G : SimpleGraph (Fin n) ↦ restUnionCount G u₂ v₂ S₂)
      Bin(n - 4, pUnion p) G(Fin n, p) := by
    have hsub : n - 2 - S₂.card = n - 4 := by rw [hc2]; omega
    simpa [hsub] using hasLaw_restUnionCount_binomial p h2 hu2 hv2
  have hhalf := integral_mul_le_half_sum_sq p
    (fun G ↦ scaledUnionErrShift n p (if a then 1 else 0) (restUnionCount G u₁ v₁ S₁))
    (fun G ↦ scaledUnionErrShift n p (if b then 1 else 0) (restUnionCount G u₂ v₂ S₂))
  have hc1 : ∫ G : SimpleGraph (Fin n),
        scaledUnionErrShift n p (if a then 1 else 0) (restUnionCount G u₁ v₁ S₁) ^ 2 ∂G(Fin n, p) =
      ∫ m : ℕ, scaledUnionErrShift n p (if a then 1 else 0) m ^ 2 ∂Bin(n - 4, pUnion p) :=
    hlaw1.integral_comp (f := fun m : ℕ ↦ scaledUnionErrShift n p (if a then 1 else 0) m ^ 2)
      Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable
  have hc2 : ∫ G : SimpleGraph (Fin n),
        scaledUnionErrShift n p (if b then 1 else 0) (restUnionCount G u₂ v₂ S₂) ^ 2 ∂G(Fin n, p) =
      ∫ m : ℕ, scaledUnionErrShift n p (if b then 1 else 0) m ^ 2 ∂Bin(n - 4, pUnion p) :=
    hlaw2.integral_comp (f := fun m : ℕ ↦ scaledUnionErrShift n p (if b then 1 else 0) m ^ 2)
      Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable
  rw [hc1, hc2] at hhalf
  exact hhalf

private lemma classical_ite_one_zero_pos {Q : Prop} (h : Q) :
    (let _ := Classical.propDecidable; if Q then (1 : ℕ) else 0) = 1 := by
  dsimp only; split_ifs; rfl

private lemma classical_ite_one_zero_neg {Q : Prop} (h : ¬Q) :
    (let _ := Classical.propDecidable; if Q then (1 : ℕ) else 0) = 0 := by
  dsimp only; split_ifs; rfl

/-- Boolean case decomposition of the product of two `scaledUnionErr` factors shifted by the
truth values of propositions `Q` and `P`. -/
lemma sum_bool_mul_scaledUnionErr (n : ℕ) (p : unitInterval) (P Q : Prop)
    (m₁ m₂ : ℕ) :
    scaledUnionErr n p ((let _ := Classical.propDecidable; if Q then 1 else 0) + m₁) *
      scaledUnionErr n p ((let _ := Classical.propDecidable; if P then 1 else 0) + m₂) =
    ∑ a : Bool, ∑ b : Bool,
      boolInd P a * boolInd Q b *
        (scaledUnionErrShift n p (if b then 1 else 0) m₁ *
          scaledUnionErrShift n p (if a then 1 else 0) m₂) := by
  by_cases hP : P <;> by_cases hQ : Q
  · rw [classical_ite_one_zero_pos hQ, classical_ite_one_zero_pos hP]
    simp only [Fintype.sum_bool, ↓reduceIte, boolInd_true_of_pos hP, boolInd_false_of_pos hP,
      boolInd_true_of_pos hQ, boolInd_false_of_pos hQ, Bool.false_eq_true, scaledUnionErr,
      scaledUnionErrShift, Nat.cast_add, Nat.cast_one]
    ring
  · rw [classical_ite_one_zero_neg hQ, classical_ite_one_zero_pos hP]
    simp only [Fintype.sum_bool, ↓reduceIte, boolInd_true_of_pos hP, boolInd_false_of_pos hP,
      boolInd_true_of_neg hQ, boolInd_false_of_neg hQ, Bool.false_eq_true, scaledUnionErr,
      scaledUnionErrShift, Nat.cast_add, Nat.cast_one, zero_add]
    ring
  · rw [classical_ite_one_zero_pos hQ, classical_ite_one_zero_neg hP]
    simp only [Fintype.sum_bool, ↓reduceIte, boolInd_true_of_neg hP, boolInd_false_of_neg hP,
      boolInd_true_of_pos hQ, boolInd_false_of_pos hQ, Bool.false_eq_true, scaledUnionErr,
      scaledUnionErrShift, Nat.cast_add, Nat.cast_one, zero_add]
    ring
  · rw [classical_ite_one_zero_neg hQ, classical_ite_one_zero_neg hP]
    simp only [Fintype.sum_bool, ↓reduceIte, boolInd_true_of_neg hP, boolInd_false_of_neg hP,
      boolInd_true_of_neg hQ, boolInd_false_of_neg hQ, Bool.false_eq_true, scaledUnionErr,
      scaledUnionErrShift, zero_add]
    ring

private lemma integral_oneShared_split {n : ℕ} (p : unitInterval)
    {E₁ E₂ E₃ : Set (Sym2 (Fin n))}
    (h12 : Disjoint E₁ E₂) (h13 : Disjoint E₁ E₃) (h23 : Disjoint E₂ E₃)
    {f₁ f₂ : SimpleGraph (Fin n) → ℝ} {adj₁ adj₂ : SimpleGraph (Fin n) → Prop}
    {M₁ M₂ : SimpleGraph (Fin n) → ℕ}
    (hf₁ : ∀ G₁ G₂, G₁.edgeSet ∩ E₁ = G₂.edgeSet ∩ E₁ → f₁ G₁ = f₁ G₂)
    (hadj₂ : ∀ G₁ G₂, G₁.edgeSet ∩ E₁ = G₂.edgeSet ∩ E₁ → (adj₂ G₁ ↔ adj₂ G₂))
    (hf₂ : ∀ G₁ G₂, G₁.edgeSet ∩ E₂ = G₂.edgeSet ∩ E₂ → f₂ G₁ = f₂ G₂)
    (hadj₁ : ∀ G₁ G₂, G₁.edgeSet ∩ E₂ = G₂.edgeSet ∩ E₂ → (adj₁ G₁ ↔ adj₁ G₂))
    (hM₁ : ∀ G₁ G₂, G₁.edgeSet ∩ E₃ = G₂.edgeSet ∩ E₃ → M₁ G₁ = M₁ G₂)
    (hM₂ : ∀ G₁ G₂, G₁.edgeSet ∩ E₃ = G₂.edgeSet ∩ E₃ → M₂ G₁ = M₂ G₂) :
    ∫ G : SimpleGraph (Fin n),
        f₁ G * f₂ G *
          scaledUnionErr n p ((let _ := Classical.propDecidable; if adj₁ G then 1 else 0) + M₁ G) *
          scaledUnionErr n p ((let _ := Classical.propDecidable; if adj₂ G then 1 else 0) + M₂ G)
        ∂G(Fin n, p) =
      ∑ a : Bool, ∑ b : Bool,
        (∫ G : SimpleGraph (Fin n), f₁ G * boolInd (adj₂ G) a ∂G(Fin n, p)) *
        (∫ G : SimpleGraph (Fin n), f₂ G * boolInd (adj₁ G) b ∂G(Fin n, p)) *
        (∫ G : SimpleGraph (Fin n),
          scaledUnionErrShift n p (if b then 1 else 0) (M₁ G) *
          scaledUnionErrShift n p (if a then 1 else 0) (M₂ G) ∂G(Fin n, p)) := by
  let F : Bool → Bool → SimpleGraph (Fin n) → ℝ := fun a b G ↦
    (f₁ G * boolInd (adj₂ G) a * (f₂ G * boolInd (adj₁ G) b)) *
    (scaledUnionErrShift n p (if b then 1 else 0) (M₁ G) *
      scaledUnionErrShift n p (if a then 1 else 0) (M₂ G))
  have hdecom : (fun G : SimpleGraph (Fin n) ↦
      f₁ G * f₂ G *
        scaledUnionErr n p ((let _ := Classical.propDecidable; if adj₁ G then 1 else 0) + M₁ G) *
        scaledUnionErr n p ((let _ := Classical.propDecidable; if adj₂ G then 1 else 0) + M₂ G)) =
      fun G ↦ ∑ a : Bool, ∑ b : Bool, F a b G := by
    ext G
    rw [mul_assoc, sum_bool_mul_scaledUnionErr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [F]; ring
  rw [hdecom, integral_finsetSum Finset.univ fun _ _ ↦ integrable_binomialRandom_fun p _]
  simp_rw [integral_finsetSum Finset.univ fun _ _ ↦ integrable_binomialRandom_fun p _]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  refine integral_three_block_mul p h12 h13 h23 ?_ ?_ ?_
  · intro G₁ G₂ h; rw [hf₁ G₁ G₂ h, boolInd_congr (hadj₂ G₁ G₂ h)]
  · intro G₁ G₂ h; rw [hf₂ G₁ G₂ h, boolInd_congr (hadj₁ G₁ G₂ h)]
  · intro G₁ G₂ h; rw [hM₁ G₁ G₂ h, hM₂ G₁ G₂ h]

/-- Diagonal one-shared-vertex term bound for `cov[pairRemainder · v₀ v₁, pairRemainder · v₀ v₂]`
under disjoint three-edge representation of `centeredPairContrib` products. -/
lemma abs_integral_oneShared_diag_le {n : ℕ} (p : unitInterval) {v₀ v₁ v₂ k l : Fin n}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂)
    (hk0 : k ≠ v₀) (hk1 : k ≠ v₁) (hl0 : l ≠ v₀) (hl2 : l ≠ v₂)
    {a₁ b₁ a₂ b₂ a₃ b₃ : Fin n}
    (ha1 : a₁ ≠ b₁) (ha2 : a₂ ≠ b₂) (ha3 : a₃ ≠ b₃)
    (h12 : s(a₁, b₁) ≠ s(a₂, b₂)) (h13 : s(a₁, b₁) ≠ s(a₃, b₃)) (h23 : s(a₂, b₂) ≠ s(a₃, b₃))
    (hdisj : Disjoint {s(a₁, b₁), s(a₂, b₂), s(a₃, b₃)}
      (pairRestEdges v₀ v₁ {k} ∪ pairRestEdges v₀ v₂ {l}))
    (hV : ∀ G : SimpleGraph (Fin n),
      centeredPairContrib p G v₀ v₁ k * centeredPairContrib p G v₀ v₂ l =
        centeredPairVal p (edgeInd G a₁ b₁) (edgeInd G a₂ b₂) *
          centeredPairVal p (edgeInd G a₁ b₁) (edgeInd G a₃ b₃)) :
    |∫ G : SimpleGraph (Fin n),
        centeredPairContrib p G v₀ v₁ k * centeredPairContrib p G v₀ v₂ l *
          scaledUnionErr n p (restUnionCount G v₀ v₁ {k}) *
          scaledUnionErr n p (restUnionCount G v₀ v₂ {l}) ∂G(Fin n, p)| ≤
      (p : ℝ) ^ 3 * (1 - (p : ℝ)) *
        ∫ m : ℕ, scaledUnionErr n p m ^ 2 ∂Bin(n - 3, pUnion p) := by
  have hfn : (fun G : SimpleGraph (Fin n) ↦
      centeredPairContrib p G v₀ v₁ k * centeredPairContrib p G v₀ v₂ l *
        scaledUnionErr n p (restUnionCount G v₀ v₁ {k}) *
        scaledUnionErr n p (restUnionCount G v₀ v₂ {l})) =
      fun G ↦ (centeredPairContrib p G v₀ v₁ k * centeredPairContrib p G v₀ v₂ l) *
        (scaledUnionErr n p (restUnionCount G v₀ v₁ {k}) *
          scaledUnionErr n p (restUnionCount G v₀ v₂ {l})) := by ext G; ring
  rw [hfn, integral_mul_eq_of_disjoint_edgeSet p hdisj
    (fun G₁ G₂ h ↦ by
      rw [hV G₁, hV G₂]
      simp only [edgeInd_eq_of_edgeSet_inter_eq h (by simp : s(a₁, b₁) ∈ _),
        edgeInd_eq_of_edgeSet_inter_eq h (by simp : s(a₂, b₂) ∈ _),
        edgeInd_eq_of_edgeSet_inter_eq h (by simp : s(a₃, b₃) ∈ _)])
    (fun G₁ G₂ h ↦ by
      rw [restUnionCount_eq_of_subset_inter_eq Set.subset_union_left h,
        restUnionCount_eq_of_subset_inter_eq Set.subset_union_right h])]
  have hV_int : ∫ G : SimpleGraph (Fin n),
        centeredPairContrib p G v₀ v₁ k * centeredPairContrib p G v₀ v₂ l ∂G(Fin n, p) =
      (p : ℝ) ^ 3 * (1 - (p : ℝ)) := by
    simp_rw [hV]; exact integral_centeredPairVal_mul p ha1 ha2 ha3 h12 h13 h23
  have hlaw1 : HasLaw (fun G : SimpleGraph (Fin n) ↦ restUnionCount G v₀ v₁ {k})
      Bin(n - 3, pUnion p) G(Fin n, p) := by
    have hsub : n - 2 - ({k} : Finset (Fin n)).card = n - 3 := by simp; omega
    rw [← hsub]
    exact hasLaw_restUnionCount_binomial p h01 (S := {k})
      (by simp [hk0.symm]) (by simp [hk1.symm])
  have hlaw2 : HasLaw (fun G : SimpleGraph (Fin n) ↦ restUnionCount G v₀ v₂ {l})
      Bin(n - 3, pUnion p) G(Fin n, p) := by
    have hsub : n - 2 - ({l} : Finset (Fin n)).card = n - 3 := by simp; omega
    rw [← hsub]
    exact hasLaw_restUnionCount_binomial p h02 (S := {l})
      (by simp [hl0.symm]) (by simp [hl2.symm])
  have herr_le : |∫ G : SimpleGraph (Fin n),
      scaledUnionErr n p (restUnionCount G v₀ v₁ {k}) *
        scaledUnionErr n p (restUnionCount G v₀ v₂ {l}) ∂G(Fin n, p)| ≤
      ∫ m : ℕ, scaledUnionErr n p m ^ 2 ∂Bin(n - 3, pUnion p) := by
    have hhalf := integral_mul_le_half_sum_sq p
      (fun G ↦ scaledUnionErr n p (restUnionCount G v₀ v₁ {k}))
      (fun G ↦ scaledUnionErr n p (restUnionCount G v₀ v₂ {l}))
    have hc1 : ∫ G : SimpleGraph (Fin n),
          scaledUnionErr n p (restUnionCount G v₀ v₁ {k}) ^ 2 ∂G(Fin n, p) =
        ∫ m : ℕ, scaledUnionErr n p m ^ 2 ∂Bin(n - 3, pUnion p) :=
      hlaw1.integral_comp (f := fun m : ℕ ↦ scaledUnionErr n p m ^ 2)
        Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable
    have hc2 : ∫ G : SimpleGraph (Fin n),
          scaledUnionErr n p (restUnionCount G v₀ v₂ {l}) ^ 2 ∂G(Fin n, p) =
        ∫ m : ℕ, scaledUnionErr n p m ^ 2 ∂Bin(n - 3, pUnion p) :=
      hlaw2.integral_comp (f := fun m : ℕ ↦ scaledUnionErr n p m ^ 2)
        Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable
    rw [hc1, hc2] at hhalf
    linarith
  have hp_nn : 0 ≤ (p : ℝ) ^ 3 * (1 - (p : ℝ)) :=
    mul_nonneg (pow_nonneg (unitInterval.nonneg p) 3) (sub_nonneg.mpr (unitInterval.le_one p))
  rw [abs_mul, hV_int, abs_of_nonneg hp_nn]
  exact mul_le_mul_of_nonneg_left herr_le hp_nn

lemma sym2_ne_left {α : Type*} {x y z : α} (h : y ≠ z) : s(x, y) ≠ s(x, z) := by
  rw [ne_eq, Sym2.eq_iff]; rintro (⟨_, hyz⟩ | ⟨hxy, hxz⟩)
  · exact h hyz
  · exact h (hxz.trans hxy)

private lemma sym2_ne_right {α : Type*} {x y z : α} (h : y ≠ z) : s(y, x) ≠ s(z, x) := by
  simpa only [Sym2.eq_swap] using sym2_ne_left (x := x) h

private lemma abs_integral_oneShared_bdy_le {n : ℕ} (p : unitInterval) {u₀ u₁ u₂ l : Fin n}
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (hl0 : l ≠ u₀) (hl1 : l ≠ u₁) (hl2 : l ≠ u₂) :
    |∫ G : SimpleGraph (Fin n),
        centeredPairContrib p G u₀ u₁ u₂ * centeredPairContrib p G u₀ u₂ l *
          scaledUnionErr n p (restUnionCount G u₀ u₁ {u₂}) *
          scaledUnionErr n p (restUnionCount G u₀ u₂ {l}) ∂G(Fin n, p)| ≤
      2 * (p : ℝ) ^ 4 * (1 - (p : ℝ)) ^ 4 *
        ((∫ m : ℕ, scaledUnionErrShift n p 0 m ^ 2 ∂Bin(n - 4, pUnion p)) +
          ∫ m : ℕ, scaledUnionErrShift n p 1 m ^ 2 ∂Bin(n - 4, pUnion p)) := by
  let E₁ : Set (Sym2 (Fin n)) := {e | ∀ x ∈ e, x ∈ ({u₀, u₁, u₂} : Set (Fin n))}
  let E₂ : Set (Sym2 (Fin n)) := {e | (∀ x ∈ e, x ∈ ({u₀, u₁, u₂, l} : Set (Fin n))) ∧ l ∈ e}
  let E₃ : Set (Sym2 (Fin n)) := pairRestEdges u₀ u₁ {u₂, l} ∪ pairRestEdges u₀ u₂ {l, u₁}
  have h12' : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]; intro e h1 h2
    rcases h1 l h2.2 with rfl | rfl | rfl <;> contradiction
  have h13' : Disjoint E₁ E₃ :=
    (disjoint_edgeSupport_pairRestEdges (T := {u₀, u₁, u₂}) (u := u₀) (v := u₁) (S := {u₂, l})
      fun x hx ↦ by simp at hx ⊢; tauto).union_right
      (disjoint_edgeSupport_pairRestEdges (T := {u₀, u₁, u₂}) (u := u₀) (v := u₂) (S := {l, u₁})
        fun x hx ↦ by simp at hx ⊢; tauto)
  have h23' : Disjoint E₂ E₃ := Disjoint.mono_left (fun _ h ↦ h.1)
    ((disjoint_edgeSupport_pairRestEdges (T := {u₀, u₁, u₂, l}) (u := u₀) (v := u₁) (S := {u₂, l})
      fun x hx ↦ by simp at hx ⊢; tauto).union_right
      (disjoint_edgeSupport_pairRestEdges (T := {u₀, u₁, u₂, l}) (u := u₀) (v := u₂) (S := {l, u₁})
        fun x hx ↦ by simp at hx ⊢; tauto))
  have hfn : (fun G : SimpleGraph (Fin n) ↦
      centeredPairContrib p G u₀ u₁ u₂ * centeredPairContrib p G u₀ u₂ l *
        scaledUnionErr n p (restUnionCount G u₀ u₁ {u₂}) *
        scaledUnionErr n p (restUnionCount G u₀ u₂ {l})) =
      fun G ↦ centeredPairContrib p G u₀ u₁ u₂ * centeredPairContrib p G u₀ u₂ l *
        scaledUnionErr n p ((let _ := Classical.propDecidable;
          if G.Adj u₀ l ∨ G.Adj u₁ l then 1 else 0) + restUnionCount G u₀ u₁ {u₂, l}) *
        scaledUnionErr n p ((let _ := Classical.propDecidable;
          if G.Adj u₀ u₁ ∨ G.Adj u₂ u₁ then 1 else 0) + restUnionCount G u₀ u₂ {l, u₁}) := by
    ext G
    rw [← restUnionCount_singleton_eq_add_pair G hl0 hl1 hl2,
      ← restUnionCount_singleton_eq_add_pair G h01.symm h12 hl1.symm]
  have hE₁ : ∀ {x y : Fin n}, x ∈ ({u₀, u₁, u₂} : Set (Fin n)) →
      y ∈ ({u₀, u₁, u₂} : Set (Fin n)) → s(x, y) ∈ E₁ := fun hx hy z hz ↦ by
    simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
  have hE₂ : ∀ {x : Fin n}, x ∈ ({u₀, u₁, u₂, l} : Set (Fin n)) → s(x, l) ∈ E₂ := fun hx ↦
    ⟨fun z hz ↦ by simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> [exact hx; simp],
      by simp⟩
  rw [hfn, integral_oneShared_split p h12' h13' h23'
    (fun _ _ h ↦ centeredPairContrib_eq_of_edgeSet p h (hE₁ (by simp) (by simp))
      (hE₁ (by simp) (by simp)))
    (fun _ _ h ↦ orInd_eq_of_edgeSet h (hE₁ (by simp) (by simp)) (hE₁ (by simp) (by simp)))
    (fun _ _ h ↦ centeredPairContrib_eq_of_edgeSet p h (hE₂ (by simp)) (hE₂ (by simp)))
    (fun _ _ h ↦ orInd_eq_of_edgeSet h (hE₂ (by simp)) (hE₂ (by simp)))
    (fun _ _ h ↦ restUnionCount_eq_of_subset_inter_eq Set.subset_union_left h)
    (fun _ _ h ↦ restUnionCount_eq_of_subset_inter_eq Set.subset_union_right h)]
  have hterm : ∀ a b : Bool,
      |(∫ G, centeredPairContrib p G u₀ u₁ u₂ *
            boolInd (G.Adj u₀ u₁ ∨ G.Adj u₂ u₁) a ∂G(Fin n, p)) *
        (∫ G, centeredPairContrib p G u₀ u₂ l * boolInd (G.Adj u₀ l ∨ G.Adj u₁ l) b ∂G(Fin n, p)) *
        (∫ G, scaledUnionErrShift n p (if b then 1 else 0) (restUnionCount G u₀ u₁ {u₂, l}) *
          scaledUnionErrShift n p (if a then 1 else 0) (restUnionCount G u₀ u₂ {l, u₁})
          ∂G(Fin n, p))| ≤
      (p : ℝ) ^ 4 * (1 - (p : ℝ)) ^ 4 *
        ((∫ m : ℕ, scaledUnionErrShift n p (if b then 1 else 0) m ^ 2 ∂Bin(n - 4, pUnion p)) +
          ∫ m : ℕ, scaledUnionErrShift n p (if a then 1 else 0) m ^ 2 ∂Bin(n - 4, pUnion p)) /
        2 := by
    intro a b
    have hI₁ : ∫ G : SimpleGraph (Fin n), centeredPairContrib p G u₀ u₁ u₂ *
          boolInd (G.Adj u₀ u₁ ∨ G.Adj u₂ u₁) a ∂G(Fin n, p) =
        (if a then (1 : ℝ) else -1) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 := by
      have hcomm : (fun G : SimpleGraph (Fin n) ↦ centeredPairContrib p G u₀ u₁ u₂ *
            boolInd (G.Adj u₀ u₁ ∨ G.Adj u₂ u₁) a) =
          fun G ↦ centeredPairVal p (edgeInd G u₁ u₂) (edgeInd G u₀ u₂) *
            boolInd (G.Adj u₁ u₂ ∨ G.Adj u₀ u₁) a := by
        ext G; simp only [centeredPairContrib_eq_val, centeredPairVal_comm p (edgeInd G u₀ u₂)]
        rw [boolInd_congr (by rw [or_comm, G.adj_comm u₂ u₁])]
      rw [hcomm]
      exact integral_centeredPairVal_mul_or_ind p h12 h02 h01
        (sym2_ne_right h01.symm)
        (by rw [Sym2.eq_swap (a := u₀)]; exact sym2_ne_left h02.symm)
        (sym2_ne_left h12.symm) a
    have hI₂ : ∫ G : SimpleGraph (Fin n), centeredPairContrib p G u₀ u₂ l *
          boolInd (G.Adj u₀ l ∨ G.Adj u₁ l) b ∂G(Fin n, p) =
        (if b then (1 : ℝ) else -1) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 :=
      integral_centeredPairVal_mul_or_ind p hl0.symm hl2.symm hl1.symm
        (sym2_ne_right h02) (sym2_ne_right h01) (sym2_ne_right h12.symm) b
    have hI₃ := integral_scaledUnionErrShift_mul_le p h01 h02 (Finset.card_pair hl2.symm)
      (Finset.card_pair hl1) (by simp [h02, hl0.symm]) (by simp [h12, hl1.symm])
      (by simp [hl0.symm, h01]) (by simp [hl2.symm, h12.symm]) b a
    have hab : ∀ c : Bool, |(if c then (1 : ℝ) else -1) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2| =
        (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 := fun c ↦ by
      cases c <;> simp [abs_mul, abs_of_nonneg, unitInterval.nonneg, sq_nonneg]
    rw [abs_mul, abs_mul, hI₁, hI₂, hab a, hab b]
    calc (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 * ((p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2) *
          |∫ G, scaledUnionErrShift n p (if b then 1 else 0) (restUnionCount G u₀ u₁ {u₂, l}) *
            scaledUnionErrShift n p (if a then 1 else 0) (restUnionCount G u₀ u₂ {l, u₁})
            ∂G(Fin n, p)|
        ≤ (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 * ((p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2) *
            (((∫ m : ℕ, scaledUnionErrShift n p (if b then 1 else 0) m ^ 2
                ∂Bin(n - 4, pUnion p)) +
              ∫ m : ℕ, scaledUnionErrShift n p (if a then 1 else 0) m ^ 2
                ∂Bin(n - 4, pUnion p)) / 2) :=
          mul_le_mul_of_nonneg_left hI₃ (by positivity)
      _ = _ := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ hterm a b)).trans_eq ?_)
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; ring

/-- Interior off-diagonal one-shared-vertex term bound for
`cov[pairRemainder · v₀ v₁, pairRemainder · v₀ v₂]` when `k ≠ l` are outside `{v₀, v₁, v₂}`. -/
lemma abs_integral_oneShared_int_le {n : ℕ} (hn : 4 ≤ n) (p : unitInterval)
    {v₀ v₁ v₂ k l : Fin n}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
    (hk0 : k ≠ v₀) (hk1 : k ≠ v₁) (hk2 : k ≠ v₂)
    (hl0 : l ≠ v₀) (hl1 : l ≠ v₁) (hl2 : l ≠ v₂) (hkl : k ≠ l) :
    |∫ G : SimpleGraph (Fin n),
        centeredPairContrib p G v₀ v₁ k * centeredPairContrib p G v₀ v₂ l *
          scaledUnionErr n p (restUnionCount G v₀ v₁ {k}) *
          scaledUnionErr n p (restUnionCount G v₀ v₂ {l}) ∂G(Fin n, p)| ≤
      4 * (n : ℝ) ^ 2 * (p : ℝ) ^ 6 * (1 - (p : ℝ)) ^ 4 *
        ∫ m : ℕ, (1 + (m : ℝ)) ^ (-4 : ℝ) ∂Bin(n - 4, pUnion p) := by
  let E₁ : Set (Sym2 (Fin n)) := {e | (∀ x ∈ e, x ∈ ({v₀, v₁, v₂, k} : Set (Fin n))) ∧ k ∈ e}
  let E₂ : Set (Sym2 (Fin n)) := {e | (∀ x ∈ e, x ∈ ({v₀, v₁, v₂, l} : Set (Fin n))) ∧ l ∈ e}
  let E₃ : Set (Sym2 (Fin n)) := pairRestEdges v₀ v₁ {k, l} ∪ pairRestEdges v₀ v₂ {l, k}
  have h12' : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]; intro e h1 h2
    rcases h1.1 l h2.2 with rfl | rfl | rfl | rfl <;> contradiction
  have h13' : Disjoint E₁ E₃ := by
    rw [Set.disjoint_left]
    rintro e ⟨_, hk⟩ (⟨r, _, _, hnr, rfl | rfl⟩ | ⟨r, _, _, hnr, rfl | rfl⟩) <;>
      simp only [Sym2.mem_iff] at hk <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnr <;>
      rcases hk with rfl | rfl <;> tauto
  have h23' : Disjoint E₂ E₃ := by
    rw [Set.disjoint_left]
    rintro e ⟨_, hl⟩ (⟨r, _, _, hnr, rfl | rfl⟩ | ⟨r, _, _, hnr, rfl | rfl⟩) <;>
      simp only [Sym2.mem_iff] at hl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnr <;>
      rcases hl with rfl | rfl <;> tauto
  have hfn : (fun G : SimpleGraph (Fin n) ↦
      centeredPairContrib p G v₀ v₁ k * centeredPairContrib p G v₀ v₂ l *
        scaledUnionErr n p (restUnionCount G v₀ v₁ {k}) *
        scaledUnionErr n p (restUnionCount G v₀ v₂ {l})) =
      fun G ↦ centeredPairContrib p G v₀ v₁ k * centeredPairContrib p G v₀ v₂ l *
        scaledUnionErr n p ((let _ := Classical.propDecidable;
          if G.Adj v₀ l ∨ G.Adj v₁ l then 1 else 0) + restUnionCount G v₀ v₁ {k, l}) *
        scaledUnionErr n p ((let _ := Classical.propDecidable;
          if G.Adj v₀ k ∨ G.Adj v₂ k then 1 else 0) + restUnionCount G v₀ v₂ {l, k}) := by
    ext G
    rw [← restUnionCount_singleton_eq_add_pair G hl0 hl1 hkl.symm,
      ← restUnionCount_singleton_eq_add_pair G hk0 hk2 hkl]
  have hE₁ : ∀ {x : Fin n}, x ∈ ({v₀, v₁, v₂, k} : Set (Fin n)) → s(x, k) ∈ E₁ := fun hx ↦
    ⟨fun z hz ↦ by simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> [exact hx; simp],
      by simp⟩
  have hE₂ : ∀ {x : Fin n}, x ∈ ({v₀, v₁, v₂, l} : Set (Fin n)) → s(x, l) ∈ E₂ := fun hx ↦
    ⟨fun z hz ↦ by simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> [exact hx; simp],
      by simp⟩
  let W₁ : SimpleGraph (Fin n) → ℝ := fun G ↦
    scaledUnionErrShift n p 1 (restUnionCount G v₀ v₁ {k, l}) -
      scaledUnionErrShift n p 0 (restUnionCount G v₀ v₁ {k, l})
  let W₂ : SimpleGraph (Fin n) → ℝ := fun G ↦
    scaledUnionErrShift n p 1 (restUnionCount G v₀ v₂ {l, k}) -
      scaledUnionErrShift n p 0 (restUnionCount G v₀ v₂ {l, k})
  rw [hfn, integral_oneShared_split p h12' h13' h23'
    (fun _ _ h ↦ centeredPairContrib_eq_of_edgeSet p h (hE₁ (by simp)) (hE₁ (by simp)))
    (fun _ _ h ↦ orInd_eq_of_edgeSet h (hE₁ (by simp)) (hE₁ (by simp)))
    (fun _ _ h ↦ centeredPairContrib_eq_of_edgeSet p h (hE₂ (by simp)) (hE₂ (by simp)))
    (fun _ _ h ↦ orInd_eq_of_edgeSet h (hE₂ (by simp)) (hE₂ (by simp)))
    (fun _ _ h ↦ restUnionCount_eq_of_subset_inter_eq Set.subset_union_left h)
    (fun _ _ h ↦ restUnionCount_eq_of_subset_inter_eq Set.subset_union_right h)]
  have hI₁ : ∀ a : Bool, ∫ G, centeredPairContrib p G v₀ v₁ k *
        boolInd (G.Adj v₀ k ∨ G.Adj v₂ k) a ∂G(Fin n, p) =
      (if a then (1 : ℝ) else -1) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 := fun a ↦
    integral_centeredPairVal_mul_or_ind p hk0.symm hk1.symm hk2.symm
      (sym2_ne_right h01) (sym2_ne_right h02) (sym2_ne_right h12) a
  have hI₂ : ∀ b : Bool, ∫ G, centeredPairContrib p G v₀ v₂ l *
        boolInd (G.Adj v₀ l ∨ G.Adj v₁ l) b ∂G(Fin n, p) =
      (if b then (1 : ℝ) else -1) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 := fun b ↦
    integral_centeredPairVal_mul_or_ind p hl0.symm hl2.symm hl1.symm
      (sym2_ne_right h02) (sym2_ne_right h01) (sym2_ne_right h12.symm) b
  have hsum_eq : (∑ a : Bool, ∑ b : Bool,
        (∫ G, centeredPairContrib p G v₀ v₁ k * boolInd (G.Adj v₀ k ∨ G.Adj v₂ k) a ∂G(Fin n, p)) *
        (∫ G, centeredPairContrib p G v₀ v₂ l * boolInd (G.Adj v₀ l ∨ G.Adj v₁ l) b ∂G(Fin n, p)) *
        (∫ G, scaledUnionErrShift n p (if b then 1 else 0) (restUnionCount G v₀ v₁ {k, l}) *
          scaledUnionErrShift n p (if a then 1 else 0) (restUnionCount G v₀ v₂ {l, k})
          ∂G(Fin n, p))) =
      (p : ℝ) ^ 4 * (1 - (p : ℝ)) ^ 4 * ∫ G, W₁ G * W₂ G ∂G(Fin n, p) := by
    simp_rw [hI₁, hI₂]
    have hterm : ∀ a b : Bool,
        (if a then (1 : ℝ) else -1) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 *
            ((if b then (1 : ℝ) else -1) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2) *
            ∫ G, scaledUnionErrShift n p (if b then 1 else 0) (restUnionCount G v₀ v₁ {k, l}) *
              scaledUnionErrShift n p (if a then 1 else 0) (restUnionCount G v₀ v₂ {l, k})
              ∂G(Fin n, p) =
          (p : ℝ) ^ 4 * (1 - (p : ℝ)) ^ 4 *
            ∫ G, ((if a then (1 : ℝ) else -1) * (if b then (1 : ℝ) else -1)) *
              (scaledUnionErrShift n p (if b then 1 else 0) (restUnionCount G v₀ v₁ {k, l}) *
                scaledUnionErrShift n p (if a then 1 else 0) (restUnionCount G v₀ v₂ {l, k}))
              ∂G(Fin n, p) := fun a b ↦ by
      rw [integral_const_mul]; ring
    simp_rw [hterm, ← Finset.mul_sum,
      ← integral_finsetSum Finset.univ fun _ _ ↦ integrable_binomialRandom_fun p _]
    congr 2; ext G
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, W₁, W₂]; ring
  rw [hsum_eq, abs_mul, abs_of_nonneg (by positivity)]
  have hdiff : ∀ m : ℕ, |scaledUnionErrShift n p 1 m - scaledUnionErrShift n p 0 m| ≤
      2 * (n : ℝ) * (p : ℝ) * (1 + (m : ℝ)) ^ (-2 : ℝ) := fun m ↦ by
    have hm1 : (0 : ℝ) < 1 + (m : ℝ) := by positivity
    have hm2 : (0 : ℝ) < 2 + (m : ℝ) := by positivity
    have hid : scaledUnionErrShift n p 1 m - scaledUnionErrShift n p 0 m =
        -((((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ))) / ((1 + (m : ℝ)) * (2 + (m : ℝ)))) := by
      simp only [scaledUnionErrShift, Nat.cast_one, Nat.cast_zero, add_zero]
      field_simp [hm1.ne', hm2.ne']; ring
    have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2p_nn : 0 ≤ 2 - (p : ℝ) := by linarith [unitInterval.le_one p]
    have hp_nn : 0 ≤ (p : ℝ) := unitInterval.nonneg p
    have hn2_nn : 0 ≤ (n : ℝ) - 2 := by linarith
    rw [hid, abs_neg, abs_of_nonneg (by positivity)]
    have hnum : ((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) ≤ 2 * (n : ℝ) * (p : ℝ) := by
      have h1 : (n : ℝ) - 2 ≤ (n : ℝ) := by linarith
      have h2 : 2 - (p : ℝ) ≤ 2 := by linarith [unitInterval.nonneg p]
      calc ((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) ≤ (n : ℝ) * (p : ℝ) * 2 := by gcongr
        _ = 2 * (n : ℝ) * (p : ℝ) := by ring
    calc (((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ))) / ((1 + (m : ℝ)) * (2 + (m : ℝ)))
        ≤ (2 * (n : ℝ) * (p : ℝ)) / (1 + (m : ℝ)) ^ 2 :=
          div_le_div₀ (by positivity) hnum (sq_pos_of_pos hm1) (by nlinarith)
      _ = 2 * (n : ℝ) * (p : ℝ) * (1 + (m : ℝ)) ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hm1.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
          ring
  have hW_sq : ∀ (u v : Fin n) (S : Finset (Fin n)) (huv : u ≠ v) (hc : S.card = 2)
      (hu : u ∉ S) (hv : v ∉ S),
      ∫ G : SimpleGraph (Fin n),
          (scaledUnionErrShift n p 1 (restUnionCount G u v S) -
            scaledUnionErrShift n p 0 (restUnionCount G u v S)) ^ 2 ∂G(Fin n, p) ≤
        4 * (n : ℝ) ^ 2 * (p : ℝ) ^ 2 *
          ∫ m : ℕ, (1 + (m : ℝ)) ^ (-4 : ℝ) ∂Bin(n - 4, pUnion p) := by
    intro u v S huv hc hu hv
    have hpt : ∀ G : SimpleGraph (Fin n),
        (scaledUnionErrShift n p 1 (restUnionCount G u v S) -
          scaledUnionErrShift n p 0 (restUnionCount G u v S)) ^ 2 ≤
          4 * (n : ℝ) ^ 2 * (p : ℝ) ^ 2 *
            (1 + (restUnionCount G u v S : ℝ)) ^ (-4 : ℝ) := fun G ↦ by
      have h2 : (scaledUnionErrShift n p 1 (restUnionCount G u v S) -
            scaledUnionErrShift n p 0 (restUnionCount G u v S)) ^ 2 ≤
          (2 * (n : ℝ) * (p : ℝ) * (1 + (restUnionCount G u v S : ℝ)) ^ (-2 : ℝ)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hdiff _) 2
      refine h2.trans_eq ?_
      have hpos : 0 < 1 + (restUnionCount G u v S : ℝ) := by positivity
      rw [mul_pow, Real.rpow_neg hpos.le, Real.rpow_neg hpos.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow, ← pow_mul]
      ring
    have hmono := integral_mono (integrable_binomialRandom_fun p _)
      (integrable_binomialRandom_fun p _) hpt
    rw [integral_const_mul] at hmono
    have hlaw : HasLaw (fun G : SimpleGraph (Fin n) ↦ restUnionCount G u v S)
        Bin(n - 4, pUnion p) G(Fin n, p) := by
      have hsub : n - 2 - S.card = n - 4 := by rw [hc]; omega
      simpa [hsub] using hasLaw_restUnionCount_binomial p huv hu hv
    have hcomp : ∫ G : SimpleGraph (Fin n), (1 + (restUnionCount G u v S : ℝ)) ^ (-4 : ℝ)
          ∂G(Fin n, p) =
        ∫ m : ℕ, (1 + (m : ℝ)) ^ (-4 : ℝ) ∂Bin(n - 4, pUnion p) :=
      hlaw.integral_comp (f := fun m : ℕ ↦ (1 + (m : ℝ)) ^ (-4 : ℝ))
        Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable
    rwa [hcomp] at hmono
  have hW₁_sq := hW_sq v₀ v₁ {k, l} h01 (Finset.card_pair hkl) (by simp [hk0.symm, hl0.symm])
    (by simp [hk1.symm, hl1.symm])
  have hW₂_sq := hW_sq v₀ v₂ {l, k} h02 (Finset.card_pair hkl.symm) (by simp [hl0.symm, hk0.symm])
    (by simp [hl2.symm, hk2.symm])
  have hW_int : |∫ G : SimpleGraph (Fin n), W₁ G * W₂ G ∂G(Fin n, p)| ≤
      4 * (n : ℝ) ^ 2 * (p : ℝ) ^ 2 * ∫ m : ℕ, (1 + (m : ℝ)) ^ (-4 : ℝ) ∂Bin(n - 4, pUnion p) := by
    have hhalf := integral_mul_le_half_sum_sq p W₁ W₂
    linarith
  calc (p : ℝ) ^ 4 * (1 - (p : ℝ)) ^ 4 * |∫ G : SimpleGraph (Fin n), W₁ G * W₂ G ∂G(Fin n, p)|
      ≤ (p : ℝ) ^ 4 * (1 - (p : ℝ)) ^ 4 *
          (4 * (n : ℝ) ^ 2 * (p : ℝ) ^ 2 *
            ∫ m : ℕ, (1 + (m : ℝ)) ^ (-4 : ℝ) ∂Bin(n - 4, pUnion p)) :=
        mul_le_mul_of_nonneg_left hW_int (by positivity)
    _ = 4 * (n : ℝ) ^ 2 * (p : ℝ) ^ 6 * (1 - (p : ℝ)) ^ 4 *
          ∫ m : ℕ, (1 + (m : ℝ)) ^ (-4 : ℝ) ∂Bin(n - 4, pUnion p) := by ring

/-- Sums the boundary one-shared-vertex covariance estimates over vertices `l ∉ {u₀, u₁, u₂}` for
`4 ≤ n` and `0 < p`. -/
lemma sum_bdy_bound {n : ℕ} (hn : 4 ≤ n) (p : unitInterval) (hp : 0 < (p : ℝ))
    {u₀ u₁ u₂ : Fin n} (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    {C₂₀ C₂₁ : ℝ} (h20n : ∫ m : ℕ, scaledUnionErrShift n p 0 m ^ 2 ∂Bin(n - 4, pUnion p) ≤
      C₂₀ / ((n : ℝ) * (p : ℝ)))
    (h21n : ∫ m : ℕ, scaledUnionErrShift n p 1 m ^ 2 ∂Bin(n - 4, pUnion p) ≤
      C₂₁ / ((n : ℝ) * (p : ℝ)))
    {S : Finset (Fin n)} (hS : ∀ l ∈ S, l ≠ u₀ ∧ l ≠ u₁ ∧ l ≠ u₂) :
    ∑ l ∈ S, |∫ G : SimpleGraph (Fin n),
        centeredPairContrib p G u₀ u₁ u₂ * centeredPairContrib p G u₀ u₂ l *
          scaledUnionErr n p (restUnionCount G u₀ u₁ {u₂}) *
          scaledUnionErr n p (restUnionCount G u₀ u₂ {l}) ∂G(Fin n, p)| ≤
      2 * (C₂₀ + C₂₁) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1p_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (unitInterval.le_one p)
  have h1p_le : 1 - (p : ℝ) ≤ 1 := sub_le_self 1 (unitInterval.nonneg p)
  have hC_nn : 0 ≤ C₂₀ + C₂₁ := by
    have h0 : 0 ≤ C₂₀ / ((n : ℝ) * (p : ℝ)) :=
      (integral_nonneg fun _ ↦ sq_nonneg _).trans h20n
    have h1 : 0 ≤ C₂₁ / ((n : ℝ) * (p : ℝ)) :=
      (integral_nonneg fun _ ↦ sq_nonneg _).trans h21n
    have h0' : 0 ≤ C₂₀ :=
      nonneg_of_mul_nonneg_left (h0.trans_eq (div_eq_mul_inv _ _)) (by positivity)
    have h1' : 0 ≤ C₂₁ :=
      nonneg_of_mul_nonneg_left (h1.trans_eq (div_eq_mul_inv _ _)) (by positivity)
    linarith
  have hpt : ∀ l ∈ S, |∫ G : SimpleGraph (Fin n),
      centeredPairContrib p G u₀ u₁ u₂ * centeredPairContrib p G u₀ u₂ l *
        scaledUnionErr n p (restUnionCount G u₀ u₁ {u₂}) *
        scaledUnionErr n p (restUnionCount G u₀ u₂ {l}) ∂G(Fin n, p)| ≤
      2 * (C₂₀ + C₂₁) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) / (n : ℝ) := fun l hl ↦ by
    rcases hS l hl with ⟨hl0, hl1, hl2⟩
    have hbd := abs_integral_oneShared_bdy_le p h01 h02 h12 hl0 hl1 hl2
    have h2 : |∫ G, centeredPairContrib p G u₀ u₁ u₂ * centeredPairContrib p G u₀ u₂ l *
          scaledUnionErr n p (restUnionCount G u₀ u₁ {u₂}) *
          scaledUnionErr n p (restUnionCount G u₀ u₂ {l}) ∂G(Fin n, p)| ≤
        2 * (C₂₀ + C₂₁) * (p : ℝ) ^ 3 * (1 - (p : ℝ)) ^ 4 / (n : ℝ) := by
      calc _ ≤ 2 * (p : ℝ) ^ 4 * (1 - (p : ℝ)) ^ 4 *
              (C₂₀ / ((n : ℝ) * (p : ℝ)) + C₂₁ / ((n : ℝ) * (p : ℝ))) :=
            hbd.trans (mul_le_mul_of_nonneg_left (add_le_add h20n h21n) (by positivity))
      _ = 2 * (C₂₀ + C₂₁) * (p : ℝ) ^ 3 * (1 - (p : ℝ)) ^ 4 / (n : ℝ) := by
          field_simp [hn_pos.ne', hp.ne']
    refine h2.trans ?_
    have hp3 : (p : ℝ) ^ 3 ≤ (p : ℝ) ^ 2 := by
      nlinarith [unitInterval.nonneg p, unitInterval.le_one p]
    have h1p4 : (1 - (p : ℝ)) ^ 4 ≤ 1 - (p : ℝ) := by
      have : (1 - (p : ℝ)) ^ 3 ≤ 1 := pow_le_one₀ h1p_nn h1p_le
      nlinarith
    gcongr
  calc ∑ l ∈ S, |_| ≤ S.card • (2 * (C₂₀ + C₂₁) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) / (n : ℝ)) :=
        Finset.sum_le_card_nsmul _ _ _ hpt
    _ ≤ (n : ℝ) * (2 * (C₂₀ + C₂₁) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) / (n : ℝ)) := by
        rw [nsmul_eq_mul]
        have hcn : (S.card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
        exact mul_le_mul_of_nonneg_right hcn (by positivity)
    _ = 2 * (C₂₀ + C₂₁) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) := by field_simp [hn_pos.ne']

end AsymptoticCovariances

end Papers.arxiv_2311_09804
