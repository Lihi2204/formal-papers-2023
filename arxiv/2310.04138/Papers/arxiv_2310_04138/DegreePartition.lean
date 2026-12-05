module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Candida Bowtell, Patrick Morris, Yanitsa
   Pehova, Katherine Staden, "Universality for transversal Hamilton cycles", arXiv:2310.04138,
   https://arxiv.org/abs/2310.04138, DOI: https://doi.org/10.1112/blms.13223. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PatternCollection
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Equitable

import PaperLib.Probability.Concentration.Hypergeometric.Chernoff
import Papers.arxiv_2310_04138.ChernoffHall
import TauCeti.Probability.Distributions.Hypergeometric.Sampling

/-!
# Degree-Balanced Subsets, Balanced Partitions, and Cherry Connectors

This module formalizes the vertex-partitioning predicates, probabilistic degree-inheritance tools,
and cherry-connection lemmas from *Universality for transversal Hamilton cycles* under standard
Lean axioms:

1. **Balanced vertex partitions (`IsBalancedPartition`) and `Set.EquitableOn` bridge**:
   `IsBalancedPartition`, cardinality bounds `IsBalancedPartition.card_ge_div` and
   `IsBalancedPartition.card_le_div_add_one`, `Set.EquitableOn` bridges
   `IsBalancedPartition.equitableOn_card` and `isBalancedPartition_iff_equitableOn`, equal-size
   constructor `isBalancedPartition_biUnion_of_card_eq`, and non-equal-part witness
   `isBalancedPartition_fin_five_two` on `Fin 5`.
2. **Degree-balanced vertex subsets**:
   `exists_degree_balanced_subset_of_card_bounds`, `exists_degree_balanced_subset`, and
   `exists_degree_balanced_subset_fin` for all `α > 0` and `0 < β ≤ 1` (`|Z| = ⌊β n⌋₊`), together
   with `not_exists_degree_balanced_subset_of_one_lt` (`α = 1 / 4`, `β = 2 > 1`).
3. **Random balanced `K`-partitions maintaining cross-degrees**:
   `exists_balanced_partition_crossDegree_ge` producing `K` pairwise disjoint parts of size
   `Fintype.card V' / K` preserving cross-degrees at least `(1 / 2 + α' / 2) * (n' / K)`.
4. **Cherry connectors and length-`2` pattern paths**:
   `exists_cherry_connector` and `exists_cherry_patternPath` through a high-degree reservoir `Z`
   avoiding a forbidden set `U` with `|(U ∩ Z)| < α |Z|`.

## Main declarations

- `Papers.arxiv_2310_04138.IsBalancedPartition`,
  `Papers.arxiv_2310_04138.IsBalancedPartition.equitableOn_card`,
  `Papers.arxiv_2310_04138.isBalancedPartition_iff_equitableOn`
- `Papers.arxiv_2310_04138.exists_degree_balanced_subset_of_card_bounds`,
  `Papers.arxiv_2310_04138.exists_degree_balanced_subset`,
  `Papers.arxiv_2310_04138.exists_degree_balanced_subset_fin`,
  `Papers.arxiv_2310_04138.not_exists_degree_balanced_subset_of_one_lt`
- `Papers.arxiv_2310_04138.exists_balanced_partition_crossDegree_ge`
- `Papers.arxiv_2310_04138.exists_cherry_connector`,
  `Papers.arxiv_2310_04138.exists_cherry_patternPath`

## Source correspondence

Corresponds to `colour_patterns_arxiv.tex`:
- `\label{lemma:pathcoll}` & `\label{sec:mainproof}` (lines 380, 392–394): `IsBalancedPartition`,
  `isBalancedPartition_def`, `isBalancedPartition_iff`, `IsBalancedPartition.card_ge_div`,
  `IsBalancedPartition.card_le_div_add_one`, `IsBalancedPartition.equitableOn_card`,
  `isBalancedPartition_iff_equitableOn`, `isBalancedPartition_biUnion_of_card_eq`,
  `isBalancedPartition_fin_five_two`, `exists_balanced_partition_crossDegree_ge`.
- `\label{prop:Z}` (lines 333–343): `exists_degree_balanced_subset_of_card_bounds`,
  `exists_degree_balanced_subset`, `exists_degree_balanced_subset_fin`,
  `not_exists_degree_balanced_subset_of_one_lt`.
- `\label{prop:cherries}` (lines 346–351): `exists_cherry_connector`, `exists_cherry_patternPath`.

## Formalization Notes

- `colour_patterns_arxiv.tex`, `\label{prop:Z}` (lines 333–339):
  assumes `α, β > 0` without bounding `β` above by `1`. For `β > 1` (e.g. `α = 1 / 4`, `β = 2` on
  complete graph collections of order `n ≥ 4` in `not_exists_degree_balanced_subset_of_one_lt`),
  no subset `Z ⊆ V` can satisfy `|Z| = ⌊β n⌋₊` since `|Z| ≤ n < 2 n`; adding `β ≤ 1` restores the
  result (`exists_degree_balanced_subset`, `exists_degree_balanced_subset_fin`).
-/

public section

namespace Papers.arxiv_2310_04138

open MeasureTheory ProbabilityTheory Real Set SimpleGraph TauCeti.Probability
open scoped ProbabilityTheory ENNReal

/-! ### 1. Balanced vertex partitions and `Set.EquitableOn` bridge -/

/-- A family `P : Fin K → Finset V` is a balanced partition of `S : Finset V` if its parts are
pairwise disjoint subsets of `S` whose union is `S` and whose cardinalities differ by at most
`1`. -/
def IsBalancedPartition {V : Type*} [DecidableEq V] (S : Finset V) (K : ℕ)
    (P : Fin K → Finset V) : Prop :=
  (∀ j, P j ⊆ S) ∧
    (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) ∧
    (Finset.univ.biUnion P = S) ∧
    (∀ j₁ j₂, (P j₁).card ≤ (P j₂).card + 1)

/-- Definitional unfolding of `IsBalancedPartition`. -/
lemma isBalancedPartition_def {V : Type*} [DecidableEq V] (S : Finset V) (K : ℕ)
    (P : Fin K → Finset V) :
    IsBalancedPartition S K P ↔
      (∀ j, P j ⊆ S) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) ∧
        (Finset.univ.biUnion P = S) ∧
        (∀ j₁ j₂, (P j₁).card ≤ (P j₂).card + 1) := Iff.rfl

/-- Characterization of `IsBalancedPartition`. -/
@[simp, grind =]
lemma isBalancedPartition_iff {V : Type*} [DecidableEq V] (S : Finset V) (K : ℕ)
    (P : Fin K → Finset V) :
    IsBalancedPartition S K P ↔
      (∀ j, P j ⊆ S) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) ∧
        (Finset.univ.biUnion P = S) ∧
        (∀ j₁ j₂, (P j₁).card ≤ (P j₂).card + 1) := Iff.rfl

/-- Every part of a balanced `K`-partition of `S` has cardinality at least `S.card / K`
(for `1 ≤ K`). -/
lemma IsBalancedPartition.card_ge_div {V : Type*} [DecidableEq V] {S : Finset V} {K : ℕ}
    {P : Fin K → Finset V} (hP : IsBalancedPartition S K P) (hK : 1 ≤ K) (j : Fin K) :
    S.card / K ≤ (P j).card := by
  have hsum : ∑ i : Fin K, (P i).card = S.card := by
    rw [← hP.2.2.1, Finset.card_biUnion]; exact fun a _ b _ hab ↦ hP.2.1 a b hab
  have hstrict : S.card < K * ((P j).card + 1) := by
    have hlt := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin K)))
      (fun i _ ↦ hP.2.2.2 i j) ⟨j, Finset.mem_univ j, Nat.lt_succ_self _⟩
    simpa only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hlt
  exact Nat.lt_succ_iff.mp
    ((Nat.div_lt_iff_lt_mul (by omega : 0 < K)).mpr (by simpa [Nat.mul_comm] using hstrict))

/-- Every part of a balanced `K`-partition of `S` has cardinality at most `S.card / K + 1`
(for `1 ≤ K`). -/
lemma IsBalancedPartition.card_le_div_add_one {V : Type*} [DecidableEq V] {S : Finset V} {K : ℕ}
    {P : Fin K → Finset V} (hP : IsBalancedPartition S K P) (hK : 1 ≤ K) (j : Fin K) :
    (P j).card ≤ S.card / K + 1 := by
  by_cases h0 : (P j).card = 0
  · simp [h0]
  · have hsum : ∑ i : Fin K, (P i).card = S.card := by
      rw [← hP.2.2.1, Finset.card_biUnion]; exact fun a _ b _ hab ↦ hP.2.1 a b hab
    have hge : ∑ _i : Fin K, ((P j).card - 1) ≤ ∑ i : Fin K, (P i).card :=
      Finset.sum_le_sum fun i _ ↦ by have := hP.2.2.2 j i; omega
    have hbound : K * ((P j).card - 1) ≤ S.card := by
      simpa only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        using hge
    have := (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr (by simpa [Nat.mul_comm] using hbound)
    omega

/-- The part-cardinality map `j ↦ (P j).card` of a balanced partition is equitable on
`Set.univ : Set (Fin K)` in the sense of `Set.EquitableOn`. -/
lemma IsBalancedPartition.equitableOn_card {V : Type*} [DecidableEq V] {S : Finset V} {K : ℕ}
    {P : Fin K → Finset V} (hP : IsBalancedPartition S K P) :
    (Set.univ : Set (Fin K)).EquitableOn (fun j ↦ (P j).card) :=
  fun j₁ j₂ _ _ ↦ hP.2.2.2 j₁ j₂

/-- Characterization of `IsBalancedPartition` in terms of Mathlib's `Set.EquitableOn`. -/
lemma isBalancedPartition_iff_equitableOn {V : Type*} [DecidableEq V] (S : Finset V) (K : ℕ)
    (P : Fin K → Finset V) :
    IsBalancedPartition S K P ↔
      (∀ j, P j ⊆ S) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) ∧
        (Finset.univ.biUnion P = S) ∧
        (Set.univ : Set (Fin K)).EquitableOn (fun j ↦ (P j).card) := by
  rw [isBalancedPartition_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h j₁ j₂ _ _ ↦ h j₁ j₂, fun h j₁ j₂ ↦ h (Set.mem_univ j₁) (Set.mem_univ j₂)⟩

/-- Any pairwise disjoint `K`-part family `P` whose parts all have the same cardinality `m` forms
a balanced partition of its union `Finset.univ.biUnion P`. -/
lemma isBalancedPartition_biUnion_of_card_eq {V : Type*} [DecidableEq V] {K m : ℕ}
    {P : Fin K → Finset V} (hcard : ∀ j, (P j).card = m)
    (hdisj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) :
    IsBalancedPartition (Finset.univ.biUnion P) K P := by
  refine ⟨fun j ↦ Finset.subset_biUnion_of_mem P (Finset.mem_univ j), hdisj, rfl, fun j₁ j₂ ↦ ?_⟩
  rw [hcard j₁, hcard j₂]; exact Nat.le_succ m

/-- Non-equal-part concrete witness of `IsBalancedPartition` on `Fin 5` into `2` parts of sizes
`3` and `2`, exercising the `+ 1` slack in `IsBalancedPartition`. -/
lemma isBalancedPartition_fin_five_two :
    IsBalancedPartition (Finset.univ : Finset (Fin 5)) 2 ![{0, 1, 2}, {3, 4}] ∧
      ((![({0, 1, 2} : Finset (Fin 5)), {3, 4}] : Fin 2 → Finset (Fin 5)) 0).card = 3 ∧
      ((![({0, 1, 2} : Finset (Fin 5)), {3, 4}] : Fin 2 → Finset (Fin 5)) 1).card = 2 := by
  rw [isBalancedPartition_iff]; decide

/-! ### 2. Degree-balanced vertex subsets -/

private lemma crossDegree_eq_card_inter_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (v : V) :
    G.crossDegree W v = (W ∩ G.neighborFinset v).card := by
  rw [SimpleGraph.crossDegree_def]; congr 1; ext u
  simp only [SimpleGraph.mem_crossNeighbors_iff, Finset.mem_inter, SimpleGraph.mem_neighborFinset]

private lemma degree_lt_card_of_pos {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (hV : 0 < Fintype.card V) :
    G.degree v < Fintype.card V := by
  classical
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun u hu ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v u).mp hu).ne', Finset.mem_univ u⟩
  have hle : G.degree v ≤ (Finset.univ.erase v).card :=
    SimpleGraph.card_neighborFinset_eq_degree G v ▸ Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hle
  omega

private lemma alpha_lt_half_of_le_collectionMinDegree {V ι : Type*} [Fintype V]
    [Fintype ι] [Nonempty ι] {α : ℝ} (hV : 0 < Fintype.card V)
    (G : ι → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (hdeg : (1 / 2 + α) * Fintype.card V ≤ collectionMinDegree G) :
    α < 1 / 2 := by
  have _ : Nonempty V := Fintype.card_pos_iff.mp hV
  let i₀ : ι := Classical.arbitrary ι
  let v₀ : V := Classical.arbitrary V
  have h1 : (collectionMinDegree G : ℝ) ≤ (G i₀).degree v₀ :=
    Nat.cast_le.mpr (collectionMinDegree_le_degree G i₀ v₀)
  have h2 : ((G i₀).degree v₀ : ℝ) < Fintype.card V :=
    Nat.cast_lt.mpr (degree_lt_card_of_pos (G i₀) v₀ hV)
  nlinarith [Nat.cast_pos (α := ℝ) |>.mpr hV]

private lemma measureReal_biUnion_finset_le {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (s : Finset α) (f : α → Set Ω)
    {c : ℝ} (hf : ∀ a ∈ s, P.real (f a) ≤ c) :
    P.real (⋃ a ∈ s, f a) ≤ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_mul,
      one_mul]
    have h1 := measureReal_union_le (μ := P) (f a) (⋃ b ∈ s, f b)
    have h2 := hf a (Finset.mem_insert_self a s)
    have h3 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    linarith

private lemma mul_sq_mul_exp_neg_lt_one {C c : ℝ} (hc : 0 < c)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : 6 * C < c ^ 3 * n) :
    C * (n : ℝ) ^ 2 * Real.exp (-c * n) < 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsum_le := Real.sum_le_exp_of_nonneg (mul_nonneg hc.le hn_pos.le) 4
  have hterm_le : (c * n) ^ 3 / 6 ≤
      ∑ k ∈ Finset.range 4, (c * n) ^ k / (k.factorial : ℝ) := by
    have hle := Finset.single_le_sum (f := fun k : ℕ ↦ (c * n) ^ k / (k.factorial : ℝ))
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr (by omega : 3 < 4))
    norm_num [Nat.factorial] at hle; exact hle
  have hlt_pow : C * (n : ℝ) ^ 2 < (c * n) ^ 3 / 6 := by
    have hmul := mul_lt_mul_of_pos_right hn (sq_pos_of_pos hn_pos)
    linarith [show (c * n) ^ 3 / 6 = (c ^ 3 * n) * (n : ℝ) ^ 2 / 6 by ring]
  rw [show -c * (n : ℝ) = -(c * (n : ℝ)) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_lt_one (Real.exp_pos (c * n))]
  exact hlt_pow.trans_le (hterm_le.trans hsum_le)

private lemma hasLaw_crossDegree_hypergeometric_compl {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (k : ℕ) (hk : k ≤ Fintype.card V) :
    HasLaw (fun Z : Finset V ↦ G.crossDegree Zᶜ v)
      (hypergeometricMeasure (Fintype.card V) (G.degree v) (Fintype.card V - k))
      (uniformOn ((Finset.univ : Finset V).powersetCard k : Set (Finset V))) := by
  have hbij : Set.BijOn (compl : Finset V → Finset V)
      ((Finset.univ : Finset V).powersetCard k : Set (Finset V))
      ((Finset.univ : Finset V).powersetCard (Fintype.card V - k) : Set (Finset V)) := by
    refine ⟨fun Z hZ ↦ ?_, fun Z₁ _ Z₂ _ h ↦ by simpa using congrArg compl h, fun W hW ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_powersetCard] at hZ ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, hZ.2]⟩
    · rw [Finset.mem_coe, Finset.mem_powersetCard] at hW
      refine ⟨Wᶜ, ?_, compl_compl W⟩
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, hW.2]; omega⟩
  have hinter := ProbabilityTheory.HasLaw.card_inter_hypergeometricMeasure
    (t := G.neighborFinset v)
    (⟨Finset.aemeasurable_uniformOn_finset _ _, hbij.map_uniformOn⟩ : HasLaw compl _ _)
  rw [Finset.card_univ, Finset.univ_inter, G.card_neighborFinset_eq_degree] at hinter
  simpa only [crossDegree_eq_card_inter_neighborFinset] using hinter

private lemma measureReal_crossDegree_lt_le_exp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {N d m : ℕ} {α : ℝ}
    (hX : HasLaw X (hypergeometricMeasure N d m) P)
    (hd : d ≤ N) (hm : m ≤ N) (hN : 0 < N) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hdeg : (1 / 2 + α) * N ≤ d) :
    P.real {ω | (X ω : ℝ) < (1 / 2 + α / 2) * m} ≤
      2 * Real.exp (-((1 / 2 + α) * m) * (α / 2) ^ 2 / 3) := by
  let μ : ℝ := (d : ℝ) * m / N
  have hμ_ge : (1 / 2 + α) * m ≤ μ := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hN)]
    linarith [mul_le_mul_of_nonneg_right hdeg (Nat.cast_nonneg m)]
  have hthresh : (1 / 2 + α / 2) * m ≤ (1 - α / 2) * μ := by
    have h1 : (1 / 2 + α / 2 : ℝ) ≤ (1 - α / 2) * (1 / 2 + α) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg m)
    have h3 := mul_le_mul_of_nonneg_left hμ_ge (by linarith : 0 ≤ 1 - α / 2)
    linarith
  have hsub : {ω | (X ω : ℝ) < (1 / 2 + α / 2) * m} ⊆
      {ω | (α / 2) * μ ≤ |(X ω : ℝ) - μ|} := fun ω hω ↦ by
    have hle : (X ω : ℝ) ≤ (1 - α / 2) * μ := (le_of_lt hω).trans hthresh
    have habs : μ - (X ω : ℝ) ≤ |(X ω : ℝ) - μ| := by
      rw [← abs_neg, neg_sub]; exact le_abs_self _
    exact (by linarith : (α / 2) * μ ≤ μ - (X ω : ℝ)).trans habs
  have : IsProbabilityMeasure P :=
    hX.isProbabilityMeasure_iff.mpr (isProbabilityMeasure_hypergeometricMeasure hd hm)
  refine (measureReal_mono hsub (measure_ne_top P _)).trans ?_
  refine (measureReal_abs_sub_ge_mul_le_exp_of_hasLaw_hypergeometric hX hd hm
    (by linarith : 0 ≤ α / 2) (by linarith : α / 2 ≤ 3 / 2)).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have := mul_le_mul_of_nonneg_left hμ_ge (sq_nonneg (α / 2))
  linarith [show -(α / 2) ^ 2 * μ / 3 = -((α / 2) ^ 2 * μ / 3) by ring,
    show -((1 / 2 + α) * m) * (α / 2) ^ 2 / 3 = -(((1 / 2 + α) * m) * (α / 2) ^ 2 / 3) by ring]

/-- **Degree-balanced vertex subset of prescribed cardinality bounds**: for any `α > 0` and
`δ₀ > 0`, there exists `n₀ : ℕ` such that for any finite vertex set `V` of size `n ≥ n₀`, any
nonempty finite colour index `ι` with `|ι| ≤ 2 n`, any graph collection `G : ι → SimpleGraph V`
with `collectionMinDegree G ≥ (1 / 2 + α) n`, and any integer `k` with `δ₀ n ≤ k ≤ (1 - δ₀) n`
(non-vacuous whenever `δ₀ ≤ 1 / 2`), there exists `Z : Finset V` of cardinality `k` such that
every vertex has cross-degree at least `(1 / 2 + α / 2) |Z|` into `Z` and at least
`(1 / 2 + α / 2) |Zᶜ|` into `Zᶜ` in every colour. -/
theorem exists_degree_balanced_subset_of_card_bounds
    {α δ₀ : ℝ} (hα : 0 < α) (hδ₀_pos : 0 < δ₀) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι], Fintype.card ι ≤ 2 * Fintype.card V →
        ∀ (G : ι → SimpleGraph V) [∀ i, DecidableRel (G i).Adj],
          (1 / 2 + α) * Fintype.card V ≤ collectionMinDegree G →
            ∀ k : ℕ, δ₀ * Fintype.card V ≤ k → (k : ℝ) ≤ (1 - δ₀) * Fintype.card V →
              ∃ Z : Finset V, Z.card = k ∧
                ∀ (i : ι) (v : V),
                  (1 / 2 + α / 2) * Z.card ≤ (G i).crossDegree Z v ∧
                  (1 / 2 + α / 2) * Zᶜ.card ≤ (G i).crossDegree Zᶜ v := by
  let c : ℝ := δ₀ * (α / 2) ^ 2 / 6
  have hc : 0 < c := by positivity
  obtain ⟨n₀, hn₀_gt⟩ := exists_nat_gt (max 1 (48 / c ^ 3))
  refine ⟨n₀, fun {V} _ _ hnV {ι} _ _ hι G _ hdeg k hk_lo hk_hi ↦ ?_⟩
  let n : ℕ := Fintype.card V
  have hn_ge1 : 1 ≤ n := by
    have h1n : 1 < n₀ := by exact_mod_cast (le_max_left _ _).trans_lt hn₀_gt
    exact Nat.le_of_lt (h1n.trans_le hnV)
  have hn_pos : 0 < n := hn_ge1
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hα_half : α < 1 / 2 := alpha_lt_half_of_le_collectionMinDegree hn_pos G hdeg
  have hk_le : k ≤ n := Nat.le_of_lt (Nat.cast_lt.mp (hk_hi.trans_lt (by nlinarith)))
  let _ : MeasurableSpace (Finset V) := ⊤
  have _ : MeasurableSingletonClass (Finset V) := ⟨fun _ ↦ trivial⟩
  let P : Measure (Finset V) :=
    uniformOn ((Finset.univ : Finset V).powersetCard k : Set (Finset V))
  have hS_ne : ((Finset.univ : Finset V).powersetCard k : Set (Finset V)).Nonempty := by
    rw [Finset.coe_nonempty, ← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ]
    exact Nat.choose_pos hk_le
  have : IsProbabilityMeasure P := isProbabilityMeasure_uniformOn (Finset.finite_toSet _) hS_ne
  let B : ι × V → Set (Finset V) := fun p ↦
    {Z : Finset V | ((G p.1).crossDegree Z p.2 : ℝ) < (1 / 2 + α / 2) * k} ∪
      {Z : Finset V | ((G p.1).crossDegree Zᶜ p.2 : ℝ) < (1 / 2 + α / 2) * (n - k : ℕ)}
  have hB_bound : ∀ p ∈ (Finset.univ : Finset (ι × V)),
      P.real (B p) ≤ 4 * Real.exp (-c * n) := fun ⟨i, v⟩ _ ↦ by
    let d : ℕ := (G i).degree v
    have hd_le : d ≤ n := (degree_lt_card_of_pos (G i) v hn_pos).le
    have hd_min : (1 / 2 + α) * n ≤ d :=
      hdeg.trans (Nat.cast_le.mpr (collectionMinDegree_le_degree G i v))
    have hinter := Finset.map_card_inter_uniformOn_powersetCard
      (Finset.univ : Finset V) ((G i).neighborFinset v) k
    rw [Finset.card_univ, Finset.univ_inter, (G i).card_neighborFinset_eq_degree] at hinter
    have hlaw₁ : HasLaw (fun Z : Finset V ↦ (G i).crossDegree Z v)
        (hypergeometricMeasure n d k) P := by
      simpa only [crossDegree_eq_card_inter_neighborFinset] using
        (⟨Finset.aemeasurable_uniformOn_finset _ _, hinter⟩ :
          HasLaw (fun Z : Finset V ↦ (Z ∩ (G i).neighborFinset v).card) _ P)
    have hlaw₂ := hasLaw_crossDegree_hypergeometric_compl (G i) v k hk_le
    have htail₁ := measureReal_crossDegree_lt_le_exp hlaw₁ hd_le hk_le hn_pos hα hα_half hd_min
    have htail₂ := measureReal_crossDegree_lt_le_exp hlaw₂ hd_le (Nat.sub_le n k) hn_pos hα
      hα_half hd_min
    have hexp₁ : -((1 / 2 + α) * k) * (α / 2) ^ 2 / 3 ≤ -c * n := by
      have hk_ge : (1 / 2 : ℝ) * (δ₀ * n) ≤ (1 / 2 + α) * k := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      rw [show -c * (n : ℝ) = -((1 / 2 * (δ₀ * n)) * (α / 2) ^ 2 / 3) by dsimp [c]; ring]
      nlinarith [sq_nonneg (α / 2)]
    have hexp₂ : -((1 / 2 + α) * (n - k : ℕ)) * (α / 2) ^ 2 / 3 ≤ -c * n := by
      have hnk_ge : δ₀ * n ≤ ((n - k : ℕ) : ℝ) := by rw [Nat.cast_sub hk_le]; linarith
      have h1 : (1 / 2 : ℝ) * (δ₀ * n) ≤ (1 / 2 + α) * ((n - k : ℕ) : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (n - k)]
      rw [show -c * (n : ℝ) = -((1 / 2 * (δ₀ * n)) * (α / 2) ^ 2 / 3) by dsimp [c]; ring]
      nlinarith [sq_nonneg (α / 2)]
    have hU := measureReal_union_le (μ := P)
      {Z : Finset V | ((G i).crossDegree Z v : ℝ) < (1 / 2 + α / 2) * k}
      {Z : Finset V | ((G i).crossDegree Zᶜ v : ℝ) < (1 / 2 + α / 2) * (n - k : ℕ)}
    have hle₁ := htail₁.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp₁) (by norm_num))
    have hle₂ := htail₂.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp₂) (by norm_num))
    dsimp only [B]; linarith
  have hunion : P.real (⋃ p ∈ (Finset.univ : Finset (ι × V)), B p) < 1 := by
    have hle1 := measureReal_biUnion_finset_le P (Finset.univ : Finset (ι × V)) B hB_bound
    have hcard_prod : (Finset.univ : Finset (ι × V)).card ≤ 2 * n * n := by
      rw [Finset.card_univ, Fintype.card_prod]; exact Nat.mul_le_mul_right n hι
    have hcard_real : ((Finset.univ : Finset (ι × V)).card : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
      have h := (Nat.cast_le (α := ℝ)).mpr hcard_prod; push_cast at h; nlinarith
    have hcard_le : ((Finset.univ : Finset (ι × V)).card : ℝ) * (4 * Real.exp (-c * n)) ≤
        8 * (n : ℝ) ^ 2 * Real.exp (-c * n) := by
      have := mul_le_mul_of_nonneg_right hcard_real (by positivity : 0 ≤ 4 * Real.exp (-c * n))
      linarith
    have hlt : 8 * (n : ℝ) ^ 2 * Real.exp (-c * n) < 1 := by
      refine mul_sq_mul_exp_neg_lt_one hc hn_ge1 ?_
      have h48 : 48 / c ^ 3 < (n : ℝ) :=
        ((le_max_right _ _).trans_lt hn₀_gt).trans_le (Nat.cast_le.mpr hnV)
      have := (div_lt_iff₀ (pow_pos hc 3)).mp h48; linarith
    exact (hle1.trans hcard_le).trans_lt hlt
  by_contra hnone; push Not at hnone
  have hsub : ((Finset.univ : Finset V).powersetCard k : Set (Finset V)) ⊆
      ⋃ p ∈ (Finset.univ : Finset (ι × V)), B p := fun Z hZ ↦ by
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hZ
    obtain ⟨i, v, hiv⟩ := hnone Z hZ.2
    refine Set.mem_iUnion₂.mpr ⟨(i, v), Finset.mem_univ _, ?_⟩
    have hZc : Zᶜ.card = n - k := by rw [Finset.card_compl, hZ.2]
    dsimp only [B]
    by_cases h1 : (1 / 2 + α / 2) * Z.card ≤ (G i).crossDegree Z v
    · exact Or.inr (hZc ▸ hiv h1)
    · exact Or.inl (hZ.2 ▸ lt_of_not_ge h1)
  have hP_one : P.real ((Finset.univ : Finset V).powersetCard k : Set (Finset V)) = 1 := by
    rw [measureReal_def, uniformOn_self (Finset.finite_toSet _) hS_ne]; simp
  have hle_one : (1 : ℝ) ≤ P.real (⋃ p ∈ (Finset.univ : Finset (ι × V)), B p) :=
    hP_one ▸ measureReal_mono hsub (measure_ne_top P _)
  linarith

/-- **Degree-balanced vertex subset of size `⌊β n⌋₊` (`0 < β ≤ 1`)**: for any `α > 0` and
`0 < β ≤ 1`, there exists `n₀ : ℕ` such that for every finite vertex set `V` of size `n ≥ n₀`,
every nonempty finite colour index `ι` with `|ι| ≤ 2 n`, and every graph collection
`G : ι → SimpleGraph V` with `collectionMinDegree G ≥ (1 / 2 + α) n`, there exists `Z : Finset V`
of cardinality `⌊β n⌋₊` such that every vertex has cross-degree at least `(1 / 2 + α / 2) |Z|`
into `Z` and at least `(1 / 2 + α / 2) |Zᶜ|` into `Zᶜ` in every colour. -/
theorem exists_degree_balanced_subset
    {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι], Fintype.card ι ≤ 2 * Fintype.card V →
        ∀ (G : ι → SimpleGraph V) [∀ i, DecidableRel (G i).Adj],
          (1 / 2 + α) * Fintype.card V ≤ collectionMinDegree G →
            ∃ Z : Finset V, Z.card = ⌊β * Fintype.card V⌋₊ ∧
              ∀ (i : ι) (v : V),
                (1 / 2 + α / 2) * Z.card ≤ (G i).crossDegree Z v ∧
                (1 / 2 + α / 2) * Zᶜ.card ≤ (G i).crossDegree Zᶜ v := by
  rcases lt_or_eq_of_le hβ1 with hβ_lt | rfl
  · let δ₀ : ℝ := min (β / 2) ((1 - β) / 2)
    have hδ₀_pos : 0 < δ₀ := lt_min (by linarith) (by linarith)
    obtain ⟨n₁, hn₁⟩ := exists_degree_balanced_subset_of_card_bounds hα hδ₀_pos
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt (2 / β)
    refine ⟨max n₁ n₂, fun {V} _ _ hnV {ι} _ _ hι G _ hdeg ↦ ?_⟩
    have hn1 : n₁ ≤ Fintype.card V := (le_max_left _ _).trans hnV
    have hn2 : (2 / β) < (Fintype.card V : ℝ) :=
      hn₂.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hnV))
    have hk_lo : δ₀ * Fintype.card V ≤ (⌊β * Fintype.card V⌋₊ : ℝ) := by
      have h1 : 1 < (β / 2) * Fintype.card V := by
        have := (div_lt_iff₀ hβ0).mp hn2; linarith
      have h2 := Nat.sub_one_lt_floor (β * Fintype.card V)
      have h4 := mul_le_mul_of_nonneg_right (min_le_left (β / 2) ((1 - β) / 2))
        (Nat.cast_nonneg (Fintype.card V))
      linarith
    have hk_hi : (⌊β * Fintype.card V⌋₊ : ℝ) ≤ (1 - δ₀) * Fintype.card V := by
      have h1 := Nat.floor_le (mul_nonneg hβ0.le (Nat.cast_nonneg (Fintype.card V)))
      have h2 : δ₀ ≤ (1 - β) / 2 := min_le_right _ _
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg (Fintype.card V)))
    exact hn₁ hn1 hι G hdeg ⌊β * Fintype.card V⌋₊ hk_lo hk_hi
  · refine ⟨1, fun {V} _ _ _ {ι} _ _ _ G _ hdeg ↦ ⟨Finset.univ, ?_, fun i v ↦ ⟨?_, by simp⟩⟩⟩
    · rw [Finset.card_univ, one_mul, Nat.floor_natCast]
    · have hcross_univ : (G i).crossDegree (Finset.univ : Finset V) v = (G i).degree v := by
        rw [crossDegree_eq_card_inter_neighborFinset, Finset.univ_inter,
          (G i).card_neighborFinset_eq_degree]
      have hdeg_v : (collectionMinDegree G : ℝ) ≤ (G i).degree v :=
        Nat.cast_le.mpr (collectionMinDegree_le_degree G i v)
      rw [Finset.card_univ, hcross_univ]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]

/-- **`Fin (Fintype.card V)`-indexed degree-balanced vertex subset (`0 < β ≤ 1`)**: for any
`α > 0` and `0 < β ≤ 1`, there exists `n₀ : ℕ` such that for every finite vertex set `V` of size
`n ≥ n₀` and every `n`-graph collection `G : Fin (Fintype.card V) → SimpleGraph V` with
`collectionMinDegree G ≥ (1 / 2 + α) n`, there exists `Z : Finset V` of cardinality `⌊β n⌋₊`
such that every vertex has cross-degree at least `(1 / 2 + α / 2) |Z|` into `Z` and at least
`(1 / 2 + α / 2) |Zᶜ|` into `Zᶜ` in every colour `i : Fin n`. -/
theorem exists_degree_balanced_subset_fin
    {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ (G : Fin (Fintype.card V) → SimpleGraph V) [∀ i, DecidableRel (G i).Adj],
        (1 / 2 + α) * Fintype.card V ≤ collectionMinDegree G →
          ∃ Z : Finset V, Z.card = ⌊β * Fintype.card V⌋₊ ∧
            ∀ (i : Fin (Fintype.card V)) (v : V),
              (1 / 2 + α / 2) * Z.card ≤ (G i).crossDegree Z v ∧
              (1 / 2 + α / 2) * Zᶜ.card ≤ (G i).crossDegree Zᶜ v := by
  obtain ⟨n₁, hn₁⟩ := exists_degree_balanced_subset hα hβ0 hβ1
  refine ⟨max n₁ 1, fun {V} _ _ hnV G _ hdeg ↦ ?_⟩
  have : Nonempty (Fin (Fintype.card V)) := Fin.pos_iff_nonempty.mp ((le_max_right _ _).trans hnV)
  have hcard_fin : Fintype.card (Fin (Fintype.card V)) ≤ 2 * Fintype.card V := by
    rw [Fintype.card_fin]; omega
  exact hn₁ ((le_max_left _ _).trans hnV) hcard_fin G hdeg

/-- Counterexample showing that an upper bound `β ≤ 1` is required in the degree-balanced subset
theorem: at `α = 1 / 4` and `β = 2 > 1`, for every threshold `n₀ : ℕ`, taking `n = max n₀ 4` and
the complete graph collection `fun _ : Fin n ↦ (⊤ : SimpleGraph (Fin n))` satisfies
`n₀ ≤ Fintype.card (Fin n)` and `(1 / 2 + 1 / 4) * Fintype.card (Fin n) ≤ collectionMinDegree G`,
yet no subset `Z : Finset (Fin n)` has `Z.card = ⌊2 * Fintype.card (Fin n)⌋₊`. -/
theorem not_exists_degree_balanced_subset_of_one_lt :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ 1 < β ∧
      ∀ n₀ : ℕ, ∃ n : ℕ,
        n₀ ≤ Fintype.card (Fin n) ∧
        (1 / 2 + α) * Fintype.card (Fin n) ≤
          collectionMinDegree (fun _ : Fin n ↦ (⊤ : SimpleGraph (Fin n))) ∧
        ¬ ∃ Z : Finset (Fin n), Z.card = ⌊β * Fintype.card (Fin n)⌋₊ := by
  refine ⟨1 / 4, 2, by norm_num, by norm_num, by norm_num, fun n₀ ↦ ?_⟩
  let n : ℕ := max n₀ 4
  have hn4 : 4 ≤ n := le_max_right n₀ 4
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  refine ⟨n, by rw [Fintype.card_fin]; exact le_max_left n₀ 4, ?_, ?_⟩
  · rw [le_collectionMinDegree_real_iff]; intro _
    rw [SimpleGraph.minDegree_top, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one]
    have hn4_r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    linarith
  · rintro ⟨Z, hZ⟩
    have hle : Z.card ≤ n := by simpa only [Fintype.card_fin] using Z.card_le_univ
    have hfloor : ⌊(2 : ℝ) * Fintype.card (Fin n)⌋₊ = 2 * n := by
      rw [Fintype.card_fin, show (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring,
        Nat.floor_natCast]
    omega

/-! ### 3. Random balanced `K`-partitions maintaining cross-degrees -/

private lemma partition_idx_lt {n' K q : ℕ} (hq : q = n' / K) (j : Fin K) (t : Fin q) :
    j.val * q + t.val < n' := by
  have h1 : j.val * q + t.val < (j.val + 1) * q := by
    have := t.isLt; linarith [show (j.val + 1) * q = j.val * q + q by ring]
  have h2 : (j.val + 1) * q ≤ K * q := Nat.mul_le_mul_right q j.isLt
  have h3 : K * q ≤ n' := hq ▸ Nat.mul_div_le n' K
  omega

private lemma partition_idx_inj {K q : ℕ} {j₁ j₂ : Fin K} {t₁ t₂ : Fin q}
    (heq : j₁.val * q + t₁.val = j₂.val * q + t₂.val) : j₁ = j₂ ∧ t₁ = t₂ := by
  have ht₁ := t₁.isLt; have ht₂ := t₂.isLt
  have hj : j₁.val = j₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · nlinarith [Nat.mul_le_mul_right q (hlt : j₁.val + 1 ≤ j₂.val)]
    · nlinarith [Nat.mul_le_mul_right q (hgt : j₂.val + 1 ≤ j₁.val)]
  exact ⟨Fin.ext hj, Fin.ext (by rw [hj] at heq; omega)⟩

private def permPart {V' : Type*} {K : ℕ} [Fintype V'] [DecidableEq V'] (j : Fin K)
    (e : Fin (Fintype.card V') ≃ V') : Finset V' :=
  (Finset.univ : Finset (Fin (Fintype.card V' / K))).image
    (fun t ↦ e ⟨j.val * (Fintype.card V' / K) + t.val, partition_idx_lt rfl j t⟩)

private lemma permPart_card {V' : Type*} {K : ℕ} [Fintype V'] [DecidableEq V'] (j : Fin K)
    (e : Fin (Fintype.card V') ≃ V') :
    (permPart j e).card = Fintype.card V' / K := by
  rw [permPart, Finset.card_image_of_injective _ fun t₁ t₂ h ↦ ?_, Finset.card_univ,
    Fintype.card_fin]
  have hval := congrArg Fin.val (e.injective h)
  dsimp only at hval
  exact (partition_idx_inj hval).2

private lemma hasLaw_perm_part_uniformOn {V' : Type*} [Fintype V'] [DecidableEq V']
    [MeasurableSpace (Finset V')] [MeasurableSingletonClass (Finset V')]
    [MeasurableSpace (Fin (Fintype.card V') ≃ V')]
    [MeasurableSingletonClass (Fin (Fintype.card V') ≃ V')]
    {K : ℕ} (j : Fin K) :
    HasLaw (permPart j)
      (uniformOn ((Finset.univ : Finset V').powersetCard (Fintype.card V' / K) : Set (Finset V')))
      (uniformOn (Set.univ : Set (Fin (Fintype.card V') ≃ V'))) := by
  let q : ℕ := Fintype.card V' / K
  let e₀ : Fin (Fintype.card V') ≃ V' := (Fintype.equivFin V').symm
  have hpart_mem : ∀ e : Fin (Fintype.card V') ≃ V',
      permPart j e ∈ (Finset.univ : Finset V').powersetCard q := fun e ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, permPart_card j e⟩
  let fiber : Finset V' → Finset (Fin (Fintype.card V') ≃ V') := fun u ↦
    Finset.univ.filter fun e : Fin (Fintype.card V') ≃ V' ↦ permPart j e = u
  have hfiber_card : ∀ u ∈ (Finset.univ : Finset V').powersetCard q,
      (fiber u).card = (fiber (permPart j e₀)).card := fun u hu ↦ by
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_map_finset_eq (permPart j e₀) u
      ((permPart_card j e₀).trans (Finset.mem_powersetCard.mp hu).2.symm)
    have hmap_part : ∀ (g : Equiv.Perm V') (e : Fin (Fintype.card V') ≃ V'),
        permPart j (e.trans g) = (permPart j e).map g.toEmbedding := fun g e ↦ by
      ext v
      simp only [permPart, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding, Equiv.trans_apply]
      exact ⟨fun ⟨t, h⟩ ↦ ⟨e ⟨j.val * q + t.val, _⟩, ⟨t, rfl⟩, h⟩,
        fun ⟨_, ⟨t, rfl⟩, h⟩ ↦ ⟨t, h⟩⟩
    refine (Finset.card_nbij' (fun e ↦ e.trans τ) (fun e ↦ e.trans τ⁻¹) ?_ ?_
      (fun e _ ↦ by ext x; simp) (fun e _ ↦ by ext x; simp)).symm
    · intro e he
      rw [Finset.mem_coe, Finset.mem_filter] at he ⊢
      exact ⟨Finset.mem_univ _, by dsimp only; rw [hmap_part, he.2, hτ]⟩
    · intro e he
      rw [Finset.mem_coe, Finset.mem_filter] at he ⊢
      have hτ_inv : u.map τ⁻¹.toEmbedding = permPart j e₀ := by
        rw [← hτ, Finset.map_map]; ext x; simp
      exact ⟨Finset.mem_univ _, by dsimp only; rw [hmap_part, he.2, hτ_inv]⟩
  have hC_pos : 0 < (fiber (permPart j e₀)).card :=
    Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hE_card : Fintype.card (Fin (Fintype.card V') ≃ V') =
      (Fintype.card V').choose q * (fiber (permPart j e₀)).card := by
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := permPart j) (s := (Finset.univ : Finset (Fin (Fintype.card V') ≃ V')))
      (t := (Finset.univ : Finset V').powersetCard q) fun e _ ↦ hpart_mem e
    rw [Finset.card_univ, Finset.sum_congr rfl hfiber_card, Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, smul_eq_mul] at hsum
    exact hsum
  have hae :
      AEMeasurable (permPart j) (uniformOn (Set.univ : Set (Fin (Fintype.card V') ≃ V'))) := by
    rw [← Finset.coe_univ]; exact Finset.aemeasurable_uniformOn_finset _ _
  refine ⟨hae, Measure.ext_of_singleton fun u ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hae (measurableSet_singleton u)]
  by_cases hu : u ∈ (Finset.univ : Finset V').powersetCard q
  · have hu' : u ∈ (Finset.univ : Finset V').powersetCard (Fintype.card V' / K) := hu
    have hpre : permPart j ⁻¹' {u} = (fiber u : Set (Fin (Fintype.card V') ≃ V')) := by
      ext e; simp [fiber]
    rw [hpre, uniformOn_univ, Measure.count_apply_finset, hfiber_card u hu, hE_card,
      Finset.uniformOn_coe_finset_apply_singleton]
    simp only [hu', ↓reduceIte, Finset.card_powersetCard, Finset.card_univ, Nat.cast_mul]
    rw [← one_div, ← ENNReal.mul_div_mul_right (1 : ℝ≥0∞) (((Fintype.card V').choose q : ℝ≥0∞))
      ((Nat.cast_pos.mpr hC_pos).ne') (ENNReal.natCast_ne_top _), one_mul]
  · have hu' : u ∉ (Finset.univ : Finset V').powersetCard (Fintype.card V' / K) := hu
    have hpre : permPart j ⁻¹' {u} = ∅ := by
      ext e
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun heq ↦ hu (heq ▸ hpart_mem e)
    rw [hpre, measure_empty, Finset.uniformOn_coe_finset_apply_singleton]
    simp only [hu', ↓reduceIte]

/-- **Random balanced `K`-partition maintaining cross-degrees**: for any `α' > 0` and `K ≥ 2`,
there exists `n₀ : ℕ` such that for any finite vertex set `V'` of size `n' ≥ n₀`, any nonempty
finite colour index `ι` with `|ι| ≤ 2 n'`, and any graph collection `G' : ι → SimpleGraph V'`
with `collectionMinDegree G' ≥ (1 / 2 + α') n'`, there exist `K` pairwise disjoint subsets
`P : Fin K → Finset V'` each of cardinality `n' / K` such that every vertex `v ∈ V'` has
cross-degree at least `(1 / 2 + α' / 2) * (n' / K)` into each part `P j` in every colour `i`. -/
theorem exists_balanced_partition_crossDegree_ge
    {α' : ℝ} {K : ℕ} (hα' : 0 < α') (hK : 2 ≤ K) :
    ∃ n₀ : ℕ, ∀ {V' : Type*} [Fintype V'] [DecidableEq V'], n₀ ≤ Fintype.card V' →
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι], Fintype.card ι ≤ 2 * Fintype.card V' →
        ∀ (G' : ι → SimpleGraph V') [∀ i, DecidableRel (G' i).Adj],
          (1 / 2 + α') * Fintype.card V' ≤ collectionMinDegree G' →
            ∃ P : Fin K → Finset V',
              (∀ j, (P j).card = Fintype.card V' / K) ∧
              (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) ∧
              ∀ (j : Fin K) (i : ι) (v : V'),
                (1 / 2 + α' / 2) * ((Fintype.card V' / K : ℕ) : ℝ) ≤
                  (G' i).crossDegree (P j) v := by
  let c : ℝ := α' ^ 2 / (48 * K)
  have hc : 0 < c := by positivity
  obtain ⟨n₀, hn₀_gt⟩ := exists_nat_gt (max (2 * K : ℝ) (24 * K / c ^ 3))
  refine ⟨n₀, fun {V'} _ _ hnV {ι} _ _ hι G' _ hdeg ↦ ?_⟩
  let n' : ℕ := Fintype.card V'
  let q : ℕ := n' / K
  have hK_pos : 0 < K := by omega
  have hn_2K : 2 * K ≤ n' := by
    have h2 : 2 * K < n₀ := by exact_mod_cast (le_max_left _ _).trans_lt hn₀_gt
    exact Nat.le_of_lt (h2.trans_le hnV)
  have hn_pos : 0 < n' := by omega
  have hα'_half : α' < 1 / 2 := alpha_lt_half_of_le_collectionMinDegree hn_pos G' hdeg
  have hq_le : q ≤ n' := Nat.div_le_self n' K
  have hq_ge : (n' : ℝ) / (2 * K) ≤ q := by
    have hdiv : K * q + n' % K = n' := Nat.div_add_mod n' K
    have hmod : n' % K < K := Nat.mod_lt n' hK_pos
    have hK_le : K ≤ K * q := Nat.le_mul_of_pos_right K (Nat.div_pos (by omega) hK_pos)
    have hKq_r : (n' : ℝ) ≤ 2 * K * q := by exact_mod_cast (by linarith : n' ≤ 2 * K * q)
    rw [div_le_iff₀ (by positivity)]; linarith
  let _ : MeasurableSpace (Finset V') := ⊤
  have _ : MeasurableSingletonClass (Finset V') := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Fin n' ≃ V') := ⊤
  have _ : MeasurableSingletonClass (Fin n' ≃ V') := ⟨fun _ ↦ trivial⟩
  have _ : Nonempty (Fin n' ≃ V') := ⟨(Fintype.equivFin V').symm⟩
  let μ : Measure (Fin (Fintype.card V') ≃ V') :=
    uniformOn (Set.univ : Set (Fin (Fintype.card V') ≃ V'))
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let B : Fin K × ι × V' → Set (Fin (Fintype.card V') ≃ V') := fun p ↦
    {e : Fin (Fintype.card V') ≃ V' |
      ((G' p.2.1).crossDegree (permPart p.1 e) p.2.2 : ℝ) < (1 / 2 + α' / 2) * q}
  have hB_bound : ∀ p ∈ (Finset.univ : Finset (Fin K × ι × V')),
      μ.real (B p) ≤ 2 * Real.exp (-c * n') := fun ⟨j, i, v⟩ _ ↦ by
    let d : ℕ := (G' i).degree v
    have hd_le : d ≤ n' := (degree_lt_card_of_pos (G' i) v hn_pos).le
    have hd_min : (1 / 2 + α') * n' ≤ d :=
      hdeg.trans (Nat.cast_le.mpr (collectionMinDegree_le_degree G' i v))
    have hinter := ProbabilityTheory.HasLaw.card_inter_hypergeometricMeasure
      (t := (G' i).neighborFinset v) (hasLaw_perm_part_uniformOn (V' := V') j)
    rw [Finset.card_univ, Finset.univ_inter, (G' i).card_neighborFinset_eq_degree] at hinter
    have hlaw : HasLaw (fun e : Fin (Fintype.card V') ≃ V' ↦
        (G' i).crossDegree (permPart j e) v) (hypergeometricMeasure n' d q) μ := by
      simpa only [crossDegree_eq_card_inter_neighborFinset] using hinter
    have htail := measureReal_crossDegree_lt_le_exp hlaw hd_le hq_le hn_pos hα' hα'_half hd_min
    have hexp : -((1 / 2 + α') * q) * (α' / 2) ^ 2 / 3 ≤ -c * n' := by
      have h1 : (n' : ℝ) / (4 * K) ≤ (1 / 2 + α') * q := by
        have h1a : (n' : ℝ) / (4 * K) = (1 / 2) * ((n' : ℝ) / (2 * K)) := by ring
        have h1b := mul_le_mul_of_nonneg_left hq_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)
        nlinarith [Nat.cast_nonneg (α := ℝ) q]
      have hc_eq : -c * (n' : ℝ) = -((n' / (4 * K)) * (α' / 2) ^ 2 / 3) := by
        dsimp only [c]; have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK_pos).ne'
        field_simp [hK_ne]; ring
      rw [hc_eq]; nlinarith [sq_nonneg (α' / 2)]
    exact htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num))
  have hunion : μ.real (⋃ p ∈ (Finset.univ : Finset (Fin K × ι × V')), B p) < 1 := by
    have hle1 := measureReal_biUnion_finset_le μ (Finset.univ : Finset (Fin K × ι × V')) B
      hB_bound
    have hcard_prod : (Finset.univ : Finset (Fin K × ι × V')).card ≤ K * (2 * n' * n') := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul_left K (Nat.mul_le_mul_right n' hι)
    have hcard_real : ((Finset.univ : Finset (Fin K × ι × V')).card : ℝ) ≤
        2 * K * (n' : ℝ) ^ 2 := by
      have h := (Nat.cast_le (α := ℝ)).mpr hcard_prod; push_cast at h; nlinarith
    have hcard_le : ((Finset.univ : Finset (Fin K × ι × V')).card : ℝ) *
        (2 * Real.exp (-c * n')) ≤ 4 * K * (n' : ℝ) ^ 2 * Real.exp (-c * n') := by
      have := mul_le_mul_of_nonneg_right hcard_real (by positivity : 0 ≤ 2 * Real.exp (-c * n'))
      linarith
    have hlt : 4 * K * (n' : ℝ) ^ 2 * Real.exp (-c * n') < 1 := by
      refine mul_sq_mul_exp_neg_lt_one hc hn_pos ?_
      have h24 : 24 * K / c ^ 3 < (n' : ℝ) :=
        ((le_max_right _ _).trans_lt hn₀_gt).trans_le (Nat.cast_le.mpr hnV)
      have := (div_lt_iff₀ (pow_pos hc 3)).mp h24; linarith
    exact (hle1.trans hcard_le).trans_lt hlt
  have hex : ∃ e : Fin (Fintype.card V') ≃ V',
      e ∉ ⋃ p ∈ (Finset.univ : Finset (Fin K × ι × V')), B p := by
    by_contra hnone; push Not at hnone
    have huniv : (Set.univ : Set (Fin (Fintype.card V') ≃ V')) ⊆
        ⋃ p ∈ (Finset.univ : Finset (Fin K × ι × V')), B p := fun e _ ↦ hnone e
    have h1 : (1 : ℝ) ≤ μ.real (⋃ p ∈ (Finset.univ : Finset (Fin K × ι × V')), B p) := by
      simpa using measureReal_mono huniv (measure_ne_top μ _)
    linarith
  obtain ⟨e, he⟩ := hex
  refine ⟨fun j ↦ permPart j e, fun j ↦ permPart_card j e, fun j₁ j₂ hj ↦ ?_, fun j i v ↦ ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [permPart, Finset.mem_image, Finset.mem_univ, true_and] at hv₁ hv₂
    rcases hv₁ with ⟨t₁, rfl⟩; rcases hv₂ with ⟨t₂, heq⟩
    have hval := congrArg Fin.val (e.injective heq)
    dsimp only at hval
    exact hj (partition_idx_inj hval).1.symm
  · exact le_of_not_gt fun hmem ↦
      he (Set.mem_iUnion₂.mpr ⟨(j, i, v), Finset.mem_univ _, hmem⟩)

/-! ### 4. Cherry connectors and length-`2` pattern paths -/

private lemma exists_cherry_connector_at {V : Type*} [DecidableEq V] {α : ℝ}
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (Z U : Finset V) {x y : V}
    (hx : (1 / 2 + α / 2) * Z.card ≤ G₁.crossDegree Z x)
    (hy : (1 / 2 + α / 2) * Z.card ≤ G₂.crossDegree Z y)
    (hU : ((U ∩ Z).card : ℝ) < α * Z.card) :
    ∃ z ∈ Z \ (U ∪ {x, y}), G₁.Adj x z ∧ G₂.Adj y z := by
  let A : Finset V := G₁.crossNeighbors Z x
  let B : Finset V := G₂.crossNeighbors Z y
  have hA_sub : A ⊆ Z := Finset.filter_subset _ _
  have hB_sub : B ⊆ Z := Finset.filter_subset _ _
  have hcard_union : (A ∪ B).card ≤ Z.card :=
    Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
  have hA_card : (1 / 2 + α / 2) * Z.card ≤ A.card := by
    simpa only [SimpleGraph.crossDegree_def] using hx
  have hB_card : (1 / 2 + α / 2) * Z.card ≤ B.card := by
    simpa only [SimpleGraph.crossDegree_def] using hy
  have hAB_ge : α * Z.card ≤ ((A ∩ B).card : ℝ) := by
    have hnat_r : ((A ∪ B).card : ℝ) + (A ∩ B).card = A.card + B.card := by
      exact_mod_cast Finset.card_union_add_card_inter A B
    have hZ_ge : ((A ∪ B).card : ℝ) ≤ Z.card := by exact_mod_cast hcard_union
    linarith
  have hUZ_lt : ((A ∩ B) ∩ U).card < (A ∩ B).card := by
    have hsub : (A ∩ B) ∩ U ⊆ U ∩ Z := fun w hw ↦
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).2,
        hA_sub (Finset.mem_inter.mp (Finset.mem_inter.mp hw).1).1⟩
    have hle : (((A ∩ B) ∩ U).card : ℝ) ≤ (U ∩ Z).card :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    exact_mod_cast hle.trans_lt (hU.trans_le hAB_ge)
  have hsdiff_pos : 0 < ((A ∩ B) \ U).card := by
    have := Finset.card_sdiff_add_card_inter (A ∩ B) U; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hsdiff_pos
  rw [Finset.mem_sdiff, Finset.mem_inter] at hz
  rcases hz with ⟨⟨hzA, hzB⟩, hzU⟩
  rw [SimpleGraph.mem_crossNeighbors_iff] at hzA hzB
  refine ⟨z, Finset.mem_sdiff.mpr ⟨hzA.1, ?_⟩, hzA.2, hzB.2⟩
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  rintro (h | rfl | rfl)
  · exact hzU h
  · exact hzA.2.ne' rfl
  · exact hzB.2.ne' rfl

/-- **Cherry connector through a high-degree reservoir**: if every vertex has cross-degree at
least `(1 / 2 + α / 2) * |Z|` into `Z` in both `G₁` and `G₂`, and `|(U ∩ Z)| < α * |Z|`, then for
every pair of vertices `x, y : V`, there exists a common neighbor `z ∈ Z \ (U ∪ {x, y})` with
`G₁.Adj x z` and `G₂.Adj y z`. -/
theorem exists_cherry_connector {V : Type*} [DecidableEq V] {α : ℝ}
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (Z U : Finset V)
    (h₁ : ∀ v : V, (1 / 2 + α / 2) * Z.card ≤ G₁.crossDegree Z v)
    (h₂ : ∀ v : V, (1 / 2 + α / 2) * Z.card ≤ G₂.crossDegree Z v)
    (hU : ((U ∩ Z).card : ℝ) < α * Z.card) :
    ∀ x y : V, ∃ z ∈ Z \ (U ∪ {x, y}), G₁.Adj x z ∧ G₂.Adj y z :=
  fun x y ↦ exists_cherry_connector_at Z U (h₁ x) (h₂ y) hU

/-- **Coloured cherry pattern path through a high-degree reservoir**: given a graph collection
`G : ι → SimpleGraph V`, colours `c₁, c₂ : ι`, distinct endpoints `x ≠ y`, cross-degree lower
bounds `(1 / 2 + α / 2) * |Z| ≤ (G c₁).crossDegree Z x` and
`(1 / 2 + α / 2) * |Z| ≤ (G c₂).crossDegree Z y`, and forbidden-set bound
`|(U ∩ Z)| < α * |Z|`, there exists a middle vertex `z ∈ Z \ (U ∪ {x, y})` such that `![x, z, y]`
is a length-`2` pattern path in `G` with edge colours `![c₁, c₂]`. -/
theorem exists_cherry_patternPath {V ι : Type*} [DecidableEq V] {α : ℝ}
    (G : ι → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (Z U : Finset V) (c₁ c₂ : ι) {x y : V} (hxy : x ≠ y)
    (hx : (1 / 2 + α / 2) * Z.card ≤ (G c₁).crossDegree Z x)
    (hy : (1 / 2 + α / 2) * Z.card ≤ (G c₂).crossDegree Z y)
    (hU : ((U ∩ Z).card : ℝ) < α * Z.card) :
    ∃ z ∈ Z \ (U ∪ {x, y}), IsPatternPath G ![c₁, c₂] ![x, z, y] := by
  obtain ⟨z, hz, hxz, hyz⟩ := exists_cherry_connector_at Z U hx hy hU
  exact ⟨z, hz, IsPatternPath.cherry hxy hxz hyz.symm⟩

end Papers.arxiv_2310_04138
