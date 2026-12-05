module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorota Kepa-Maksymowicz, Yuri Kozitsky,
   "Uniqueness of Markov random fields with higher-order dependencies", arXiv:2304.11369,
   https://arxiv.org/abs/2304.11369, DOI: https://doi.org/10.1214/23-aihp1423. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11369.Setup
public import Papers.arxiv_2304_11369.TemperedLineGraph

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Disproofs and Counterexample Witnesses for Sections 1–2 Discrepancies in `arXiv:2304.11369`

This module formalizes four counterexamples disproving literal claims in Sections 1 and 2 of
Kępa-Maksymowicz–Kozitsky (`arXiv:2304.11369`), satisfying every hypothesis of each original claim
while refuting its conclusion (see `Papers.arxiv-2304.11369.ErratumSingleSite` for the
binary-tree disproof of single-site marginal uniqueness `1pn` and
`Papers.arxiv-2304.11369.HusimiCliques` for Section 3.1 discrepancies):

1. **Discrepancy 1 — Un-repaired sparse-hubs bound `Ga2pn`**:
   `not_isTempered_two_mul_tsum_of_hasSparseHubs_counterexample`.
2. **Discrepancy 2 — Lower bound in `(Gb4)` under `(Gb3)`**:
   `exists_separable_hypergraph_lineGraph_degree_lt_card_sub_one`.
3. **Discrepancy 4 — Quantifier order in `Gb1pn` refuting `(Gb2b)`**:
   `exists_kappa_in_Ioo_failing_Gb1pn`.
4. **Discrepancy 6 — Unrestricted event quantification `A ∈ ℱ` in `(Ga9)`**:
   `exists_dlr_failing_unrestricted_markov_Ga9`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2304_11369`:
- `not_isTempered_two_mul_tsum_of_hasSparseHubs_counterexample`: disproof of the un-repaired bound
  `2 * ∑' k, g (t (k + 1)) / phi (t k)` in `Ga2pn`.
- `exists_separable_hypergraph_lineGraph_degree_lt_card_sub_one`: disproof of the lower bound
  `|e| - 1 ≤ n_L(e)` in `(Gb4)` under `(Gb3)`.
- `exists_kappa_in_Ioo_failing_Gb1pn`: disproof of the literal existential quantifier order in
  `Gb1pn`, explicitly refuting `SatisfiesPathLogOscBound` (`(Gb2b)`).
- `exists_dlr_failing_unrestricted_markov_Ga9`: disproof of literal `(Ga9)` with arbitrary `A ∈ ℱ`
  (as opposed to cylinder events `A ∈ ℱ_Λ` / `A ∈ ℱ_Δ`) for the unique globally cylinder-Markov
  DLR measure on the `2`-uniform integer-chain hypergraph with trivial unit weights.

## Source correspondence

Corresponds to `main.tex`:
- `\label{Ga2pn}`: refuted by
  `Papers.arxiv_2304_11369.not_isTempered_two_mul_tsum_of_hasSparseHubs_counterexample`.
- `\label{Gb3}`, `\label{Gb4}`: lower bound `|e| - 1 ≤ n_L(e)` refuted by
  `Papers.arxiv_2304_11369.exists_separable_hypergraph_lineGraph_degree_lt_card_sub_one`.
- `\label{Gb1pn}`, `\label{Gb2b}`: literal existential quantifier order refuted by
  `Papers.arxiv_2304_11369.exists_kappa_in_Ioo_failing_Gb1pn`.
- `\label{Ga9}`, `\label{2tm}`: unrestricted `A ∈ ℱ` Markov equality
  refuted by `Papers.arxiv_2304_11369.exists_dlr_failing_unrestricted_markov_Ga9` (repaired by
  `IsCylinderLocalMarkov` and `IsCylinderGlobalMarkov`, matching `\label{A4}`).

## Formalization Notes

All four statements above document verified source statement discrepancies in `arXiv:2304.11369`
under standard Lean axioms; see `README.md#formalization-notes`.
-/

@[expose] public section

open SimpleGraph Hypergraph MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal NNReal MeasureTheory Hypergraph

namespace Papers.arxiv_2304_11369

/-! ### Erratum 1: Disproof of un-repaired Proposition `Ga2pn` -/

section ErratumGa2pn

private lemma tsum_log_div_two_pow_lt_log_two :
    2 * (∑' k : ℕ, Real.log ((k + 2 : ℕ) : ℝ) / (100 * (2 : ℝ) ^ (k + 1))) < Real.log 2 := by
  have hterm_le : ∀ k : ℕ,
      Real.log ((k + 2 : ℕ) : ℝ) / (100 * (2 : ℝ) ^ (k + 1)) ≤
        ((k + 2 : ℕ) : ℝ) / (100 * (2 : ℝ) ^ (k + 1)) := fun k ↦ by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ))
    linarith
  have hgeom1 : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeom2 : Summable (fun k : ℕ ↦ (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num)
    simpa using h
  have hupper_eq : (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) / (100 * (2 : ℝ) ^ (k + 1))) =
      fun k : ℕ ↦ (1 / 200 : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ k) +
        (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ k := by
    ext k; push_cast; rw [pow_succ, one_div_pow]; ring
  have hsumm_upper : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) / (100 * (2 : ℝ) ^ (k + 1))) := by
    rw [hupper_eq]; exact (hgeom2.mul_left _).add (hgeom1.mul_left _)
  have hsumm_log : Summable (fun k : ℕ ↦
      Real.log ((k + 2 : ℕ) : ℝ) / (100 * (2 : ℝ) ^ (k + 1))) :=
    Summable.of_nonneg_of_le (fun k ↦ div_nonneg (Real.log_nonneg (by norm_cast; omega))
      (by positivity)) hterm_le hsumm_upper
  have htsum_geom1 : ∑' k : ℕ, (1 / 2 : ℝ) ^ k = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have htsum_geom2 : ∑' k : ℕ, (k : ℝ) * (1 / 2 : ℝ) ^ k = 2 := by
    have hshift := hgeom2.tsum_eq_zero_add
    simp only [Nat.cast_zero, zero_mul, zero_add] at hshift
    have hrew : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) =
        fun k : ℕ ↦ (1 / 2 : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ k) +
          (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      ext k; push_cast; rw [pow_succ]; ring
    have hstep : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) =
        (1 / 2 : ℝ) * (∑' k : ℕ, (k : ℝ) * (1 / 2 : ℝ) ^ k) +
          (1 / 2 : ℝ) * (∑' k : ℕ, (1 / 2 : ℝ) ^ k) := by
      rw [hrew, Summable.tsum_add (hgeom2.mul_left _) (hgeom1.mul_left _),
        tsum_mul_left, tsum_mul_left]
    linarith [hshift, hstep, htsum_geom1]
  have htsum_le : ∑' k : ℕ, Real.log ((k + 2 : ℕ) : ℝ) / (100 * (2 : ℝ) ^ (k + 1)) ≤ 3 / 100 := by
    calc ∑' k : ℕ, Real.log ((k + 2 : ℕ) : ℝ) / (100 * (2 : ℝ) ^ (k + 1))
        ≤ ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) / (100 * (2 : ℝ) ^ (k + 1)) :=
          hsumm_log.tsum_le_tsum hterm_le hsumm_upper
      _ = (1 / 200 : ℝ) * (∑' k : ℕ, (k : ℝ) * (1 / 2 : ℝ) ^ k) +
            (1 / 100 : ℝ) * (∑' k : ℕ, (1 / 2 : ℝ) ^ k) := by
          rw [hupper_eq, Summable.tsum_add (hgeom2.mul_left _) (hgeom1.mul_left _),
            tsum_mul_left, tsum_mul_left]
      _ = 3 / 100 := by rw [htsum_geom1, htsum_geom2]; norm_num
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hinv : Real.log (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    rw [one_div, Real.log_inv] at hinv
    linarith
  linarith

private lemma mem_animalFamily_intLineGraph_Icc (r : ℕ) :
    ((Finset.Icc (0 : ℤ) (r : ℤ) : Finset ℤ) : Set ℤ) ∈ intLineGraph.animalFamily 0 r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_Icc] at hz
    rw [mem_metricBall_iff, edist_intLineGraph]
    exact Nat.cast_le.mpr (by omega : (0 - z).natAbs ≤ r)
  · rw [Finset.mem_coe, Finset.mem_Icc]; omega
  · rw [Set.ncard_coe_finset, Int.card_Icc]; omega
  · refine ⟨(Finset.Icc (0 : ℤ) (r : ℤ)).finite_toSet, ?_⟩
    have hreach : ∀ k : ℕ, ∀ hk : k ≤ r,
        (intLineGraph.induce ((Finset.Icc (0 : ℤ) (r : ℤ) : Finset ℤ) : Set ℤ)).Reachable
          ⟨0, by simp⟩ ⟨(k : ℤ), by simp [hk]⟩ := by
      intro k
      induction k with
      | zero => intro _; exact Reachable.refl _
      | succ m ih =>
        intro hm
        have hadj : (intLineGraph.induce
            ((Finset.Icc (0 : ℤ) (r : ℤ) : Finset ℤ) : Set ℤ)).Adj
            ⟨(m : ℤ), by simp; omega⟩ ⟨((m + 1 : ℕ) : ℤ), by simp; omega⟩ := by
          simp only [induce_adj, intLineGraph_adj]; push_cast; norm_num
        exact (ih (by omega)).trans hadj.reachable
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨⟨0, by simp⟩⟩ }
    have hu : (u.1.toNat : ℤ) = u.1 ∧ u.1.toNat ≤ r := by
      have hmem := Finset.mem_Icc.mp (Finset.mem_coe.mp u.2); omega
    have hv : (v.1.toNat : ℤ) = v.1 ∧ v.1.toNat ≤ r := by
      have hmem := Finset.mem_Icc.mp (Finset.mem_coe.mp v.2); omega
    have hu_eq : u = ⟨(u.1.toNat : ℤ), by simp; omega⟩ := Subtype.ext hu.1.symm
    have hv_eq : v = ⟨(v.1.toNat : ℤ), by simp; omega⟩ := Subtype.ext hv.1.symm
    rw [hu_eq, hv_eq]
    exact (hreach u.1.toNat hu.2).symm.trans (hreach v.1.toNat hv.2)

/-- **Disproof of un-repaired Proposition `Ga2pn`**: on the `2`-regular integer line graph
`SimpleGraph.intLineGraph` with `g n = Real.log n`, `phi n = 100 * 2 ^ n`, `n₀ = 3`, and
`t k = k + 1`, all hypotheses of the un-repaired sparse-hubs proposition hold (`HasSparseHubs`,
monotonicity, positivity, and summability of `g (t (k + 1)) / phi (t k)`), yet `intLineGraph` is
not `(g, 2 * ∑' k, g (t (k + 1)) / phi (t k))`-tempered. -/
theorem not_isTempered_two_mul_tsum_of_hasSparseHubs_counterexample :
    let g : ℕ → ℝ := fun n ↦ Real.log n
    let phi : ℕ → ℝ := fun n ↦ 100 * (2 : ℝ) ^ n
    let n₀ : ℕ := 3
    let t : ℕ → ℕ := fun k ↦ k + 1
    intLineGraph.HasSparseHubs phi n₀ ∧
      StrictMono t ∧ Monotone phi ∧ (∀ n, 0 < phi n) ∧
      Summable (fun k ↦ g (t (k + 1)) / phi (t k)) ∧
      ¬ intLineGraph.IsTempered g (2 * ∑' k : ℕ, g (t (k + 1)) / phi (t k)) := by
  intro g phi n₀ t
  have hsparse : intLineGraph.HasSparseHubs phi n₀ := by
    intro x y _ hmin
    rw [degree_intLineGraph, degree_intLineGraph, min_self] at hmin
    omega
  have ht : StrictMono t := fun _ _ h ↦ Nat.add_lt_add_right h 1
  have hphi_mono : Monotone phi := fun _ _ h ↦ by dsimp only [phi]; gcongr; norm_num
  have hphi_pos : ∀ n, 0 < phi n := fun _ ↦ by dsimp only [phi]; positivity
  have hsumm : Summable (fun k ↦ g (t (k + 1)) / phi (t k)) := by
    have hgeom1 : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hgeom2 : Summable (fun k : ℕ ↦ (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num)
    have hupper : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) / (100 * (2 : ℝ) ^ (k + 1))) := by
      have hrew : (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) / (100 * (2 : ℝ) ^ (k + 1))) =
          fun k : ℕ ↦ (1 / 200 : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ k) +
            (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ k := by
        ext k; push_cast; rw [pow_succ, one_div_pow]; ring
      rw [hrew]; exact (hgeom2.mul_left _).add (hgeom1.mul_left _)
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hupper
    · exact div_nonneg (Real.log_nonneg (by dsimp only [t]; norm_cast; omega)) (by positivity)
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ))
      dsimp only [g, t]; linarith
  refine ⟨hsparse, ht, hphi_mono, hphi_pos, hsumm, ?_⟩
  intro htemp
  obtain ⟨N, hN⟩ := htemp 0
  let A : Set ℤ := ((Finset.Icc (0 : ℤ) (N 0 : ℤ) : Finset ℤ) : Set ℤ)
  have hA : A ∈ intLineGraph.animalFamily 0 (N 0) := mem_animalFamily_intLineGraph_Icc (N 0)
  have hbd := hN.2.2 0 A hA
  have havg : intLineGraph.animalAvg g A = Real.log 2 := by
    have hfin : A.Finite := (Finset.Icc (0 : ℤ) (N 0 : ℤ)).finite_toSet
    rw [intLineGraph.animalAvg_eq_div_sum g hfin]
    have hsum : ∑ v ∈ hfin.toFinset, g (intLineGraph.degree v) =
        (hfin.toFinset.card : ℝ) * Real.log 2 := by simp [g, degree_intLineGraph]
    rw [hsum, show (A.ncard : ℝ) = (hfin.toFinset.card : ℝ) by
      rw [← Set.ncard_coe_finset, hfin.coe_toFinset]]
    have hpos : (hfin.toFinset.card : ℝ) ≠ 0 := by
      have hcard : 0 < A.ncard := hA.2.2.2.pos_ncard
      rw [← Set.ncard_coe_finset, hfin.coe_toFinset]
      exact Nat.cast_ne_zero.mpr hcard.ne'
    exact mul_div_cancel_left₀ _ hpos
  rw [havg] at hbd
  linarith [tsum_log_div_two_pow_lt_log_two]

end ErratumGa2pn

/-! ### Erratum 2: Disproof of `(Gb4)` lower bound `|e| - 1 ≤ n_L(e)` under `(Gb3)` -/

section ErratumGb4

private def gb4Edge0 : Set ℕ := {0, 1, 2, 3, 4, 5}
private def gb4Edge1 : Set ℕ := {0, 1, 2}
private def gb4Edge2 : Set ℕ := {0, 3, 4}
private def gb4Edge3 : Set ℕ := {1, 3, 5}
private def gb4Edge4 : Set ℕ := {2, 4, 5}
private def gb4EdgeExtra : Set ℕ := {6, 8}
private def gb4TailEdge (k : ℕ) : Set ℕ := {k + 6, k + 7}

private def gb4EdgeSet : Set (Set ℕ) :=
  {gb4Edge0, gb4Edge1, gb4Edge2, gb4Edge3, gb4Edge4, gb4EdgeExtra} ∪ Set.range gb4TailEdge

private def gb4Hypergraph : Hypergraph ℕ where
  vertexSet := Set.univ
  edgeSet := gb4EdgeSet
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma gb4TailEdge_disjoint_lt6 (k : ℕ) {x : ℕ} (hx : x < 6) : x ∉ gb4TailEdge k := by
  simp only [gb4TailEdge, Set.mem_insert_iff, Set.mem_singleton_iff]; omega

private lemma gb4EdgeExtra_disjoint_lt6 {x : ℕ} (hx : x < 6) : x ∉ gb4EdgeExtra := by
  simp only [gb4EdgeExtra, Set.mem_insert_iff, Set.mem_singleton_iff]; omega

private lemma gb4FiniteEdges_subset_lt6 {e : Set ℕ}
    (he : e ∈ ({gb4Edge0, gb4Edge1, gb4Edge2, gb4Edge3, gb4Edge4} : Set (Set ℕ))) {x : ℕ}
    (hx : x ∈ e) : x < 6 := by
  rcases he with rfl | rfl | rfl | rfl | rfl <;>
    simp only [gb4Edge0, gb4Edge1, gb4Edge2, gb4Edge3, gb4Edge4,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hx <;> omega

private lemma gb4Hypergraph_hasFiniteEdges : ∀ e ∈ E(gb4Hypergraph), e.Finite := by
  rintro e ((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨k, rfl⟩)
  · exact Set.toFinite ({0, 1, 2, 3, 4, 5} : Set ℕ)
  · exact Set.toFinite ({0, 1, 2} : Set ℕ)
  · exact Set.toFinite ({0, 3, 4} : Set ℕ)
  · exact Set.toFinite ({1, 3, 5} : Set ℕ)
  · exact Set.toFinite ({2, 4, 5} : Set ℕ)
  · exact Set.toFinite ({6, 8} : Set ℕ)
  · exact Set.toFinite ({k + 6, k + 7} : Set ℕ)

private lemma gb4Hypergraph_isLocallyFinite : gb4Hypergraph.IsLocallyFinite := by
  intro v
  have hbase : ({gb4Edge0, gb4Edge1, gb4Edge2, gb4Edge3, gb4Edge4, gb4EdgeExtra} :
      Set (Set ℕ)).Finite := Set.toFinite _
  have htail : ({gb4TailEdge (v - 6), gb4TailEdge (v - 7)} : Set (Set ℕ)).Finite := Set.toFinite _
  refine (hbase.union htail).subset ?_
  rintro e ⟨he, hve⟩
  rcases he with h | ⟨k, rfl⟩
  · exact Or.inl h
  · right
    simp only [gb4TailEdge, Set.mem_insert_iff, Set.mem_singleton_iff] at hve ⊢
    rcases hve with rfl | rfl
    · left; congr 1
    · right; congr 1

private lemma gb4Hypergraph_infinite_edgeSet : E(gb4Hypergraph).Infinite := by
  have hinj : Function.Injective gb4TailEdge := by
    intro a b hab
    have ha : a + 6 ∈ gb4TailEdge b := hab ▸ (Or.inl rfl)
    have hb : b + 6 ∈ gb4TailEdge a := hab.symm ▸ (Or.inl rfl)
    simp only [gb4TailEdge, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    omega
  exact (Set.infinite_range_of_injective hinj).mono Set.subset_union_right

private lemma gb4Hypergraph_two_le_ncard : ∀ e ∈ E(gb4Hypergraph), 2 ≤ e.ncard := by
  rintro e ((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨k, rfl⟩)
  · have h : gb4Edge0 = (({0, 1, 2, 3, 4, 5} : Finset ℕ) : Set ℕ) := by ext x; simp [gb4Edge0]
    rw [h, Set.ncard_coe_finset]; decide
  · have h : gb4Edge1 = (({0, 1, 2} : Finset ℕ) : Set ℕ) := by ext x; simp [gb4Edge1]
    rw [h, Set.ncard_coe_finset]; decide
  · have h : gb4Edge2 = (({0, 3, 4} : Finset ℕ) : Set ℕ) := by ext x; simp [gb4Edge2]
    rw [h, Set.ncard_coe_finset]; decide
  · have h : gb4Edge3 = (({1, 3, 5} : Finset ℕ) : Set ℕ) := by ext x; simp [gb4Edge3]
    rw [h, Set.ncard_coe_finset]; decide
  · have h : gb4Edge4 = (({2, 4, 5} : Finset ℕ) : Set ℕ) := by ext x; simp [gb4Edge4]
    rw [h, Set.ncard_coe_finset]; decide
  · rw [gb4EdgeExtra, Set.ncard_pair (by omega)]
  · rw [gb4TailEdge, Set.ncard_pair (by omega)]

private lemma gb4Hypergraph_separable : ∀ x : ℕ, ⋂ e ∈ gb4Hypergraph.incEdges x, e = {x} := by
  intro x
  ext y
  simp only [Set.mem_iInter, mem_incEdges_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun hy e he ↦ hy ▸ he.2⟩
  by_cases hx6 : x < 6
  · interval_cases x
    · have h1 := h gb4Edge1 ⟨Or.inl (Or.inr (Or.inl rfl)), by simp [gb4Edge1]⟩
      have h2 := h gb4Edge2 ⟨Or.inl (Or.inr (Or.inr (Or.inl rfl))), by simp [gb4Edge2]⟩
      simp only [gb4Edge1, gb4Edge2, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2; omega
    · have h1 := h gb4Edge1 ⟨Or.inl (Or.inr (Or.inl rfl)), by simp [gb4Edge1]⟩
      have h3 := h gb4Edge3 ⟨Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp [gb4Edge3]⟩
      simp only [gb4Edge1, gb4Edge3, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h3; omega
    · have h1 := h gb4Edge1 ⟨Or.inl (Or.inr (Or.inl rfl)), by simp [gb4Edge1]⟩
      have h4 := h gb4Edge4 ⟨Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
        by simp [gb4Edge4]⟩
      simp only [gb4Edge1, gb4Edge4, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h4; omega
    · have h2 := h gb4Edge2 ⟨Or.inl (Or.inr (Or.inr (Or.inl rfl))), by simp [gb4Edge2]⟩
      have h3 := h gb4Edge3 ⟨Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp [gb4Edge3]⟩
      simp only [gb4Edge2, gb4Edge3, Set.mem_insert_iff, Set.mem_singleton_iff] at h2 h3; omega
    · have h2 := h gb4Edge2 ⟨Or.inl (Or.inr (Or.inr (Or.inl rfl))), by simp [gb4Edge2]⟩
      have h4 := h gb4Edge4 ⟨Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
        by simp [gb4Edge4]⟩
      simp only [gb4Edge2, gb4Edge4, Set.mem_insert_iff, Set.mem_singleton_iff] at h2 h4; omega
    · have h3 := h gb4Edge3 ⟨Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp [gb4Edge3]⟩
      have h4 := h gb4Edge4 ⟨Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
        by simp [gb4Edge4]⟩
      simp only [gb4Edge3, gb4Edge4, Set.mem_insert_iff, Set.mem_singleton_iff] at h3 h4; omega
  · by_cases hx_eq : x = 6
    · subst hx_eq
      have h1 := h (gb4TailEdge 0) ⟨Or.inr ⟨0, rfl⟩, by simp [gb4TailEdge]⟩
      have h2 := h gb4EdgeExtra
        ⟨Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), by simp [gb4EdgeExtra]⟩
      simp only [gb4TailEdge, gb4EdgeExtra, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
      omega
    · have h1 : y ∈ gb4TailEdge (x - 7) := by
        refine h (gb4TailEdge (x - 7)) ⟨Or.inr ⟨x - 7, rfl⟩, ?_⟩
        simp only [gb4TailEdge, Set.mem_insert_iff, Set.mem_singleton_iff]; right; omega
      have h2 : y ∈ gb4TailEdge (x - 6) := by
        refine h (gb4TailEdge (x - 6)) ⟨Or.inr ⟨x - 6, rfl⟩, ?_⟩
        simp only [gb4TailEdge, Set.mem_insert_iff, Set.mem_singleton_iff]; left; omega
      simp only [gb4TailEdge, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2; omega

/-- **Disproof of `(Gb4)` lower bound `|e| - 1 ≤ n_L(e)` under separability `(Gb3)`**: there exists
an infinite locally finite hypergraph `H : Hypergraph ℕ` with `V(H) = Set.univ`, finite edges of
cardinality `≥ 2`, satisfying `∀ x, ⋂ e ∈ H.incEdges x, e = {x}` (`(Gb3)`), and a hyperedge
`e₀ = {0, 1, 2, 3, 4, 5} ∈ E(H)` with `e₀.ncard = 6`, yet its line-graph neighborhood has
cardinality `4 < 5 = e₀.ncard - 1`. -/
theorem exists_separable_hypergraph_lineGraph_degree_lt_card_sub_one :
    ∃ (H : Hypergraph ℕ) (e₀ : Set ℕ) (he₀ : e₀ ∈ E(H)),
      V(H) = Set.univ ∧ E(H).Infinite ∧ H.IsLocallyFinite ∧ (∀ e ∈ E(H), e.Finite) ∧
      (∀ e ∈ E(H), 2 ≤ e.ncard) ∧
      (∀ x : ℕ, ⋂ e ∈ H.incEdges x, e = {x}) ∧
      e₀ = {0, 1, 2, 3, 4, 5} ∧ e₀.ncard = 6 ∧
      (H.lineGraph.neighborSet ⟨e₀, he₀⟩).ncard = 4 ∧
      (H.lineGraph.neighborSet ⟨e₀, he₀⟩).ncard < e₀.ncard - 1 := by
  have he0 : gb4Edge0 ∈ E(gb4Hypergraph) := Or.inl (Or.inl rfl)
  have he1 : gb4Edge1 ∈ E(gb4Hypergraph) := Or.inl (Or.inr (Or.inl rfl))
  have he2 : gb4Edge2 ∈ E(gb4Hypergraph) := Or.inl (Or.inr (Or.inr (Or.inl rfl)))
  have he3 : gb4Edge3 ∈ E(gb4Hypergraph) := Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have he4 : gb4Edge4 ∈ E(gb4Hypergraph) := Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have he0_card : gb4Edge0.ncard = 6 := by
    have h : gb4Edge0 = (({0, 1, 2, 3, 4, 5} : Finset ℕ) : Set ℕ) := by ext x; simp [gb4Edge0]
    rw [h, Set.ncard_coe_finset]; decide
  have hnbr : gb4Hypergraph.lineGraph.neighborSet ⟨gb4Edge0, he0⟩ =
      {⟨gb4Edge1, he1⟩, ⟨gb4Edge2, he2⟩, ⟨gb4Edge3, he3⟩, ⟨gb4Edge4, he4⟩} := by
    ext ⟨e, he⟩
    simp only [SimpleGraph.mem_neighborSet, lineGraph_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff, Subtype.mk.injEq]
    constructor
    · rintro ⟨hne, ⟨x, hx0, hxe⟩⟩
      have hxlt : x < 6 := gb4FiniteEdges_subset_lt6 (Or.inl rfl) hx0
      rcases he with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨k, rfl⟩
      · exact (hne rfl).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact (gb4EdgeExtra_disjoint_lt6 hxlt hxe).elim
      · exact (gb4TailEdge_disjoint_lt6 k hxlt hxe).elim
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨fun h ↦ ?_, ⟨0, by simp [gb4Edge0], by simp [gb4Edge1]⟩⟩
        have hval : gb4Edge0 = gb4Edge1 := congrArg Subtype.val h
        have h3 : 3 ∈ gb4Edge1 := hval ▸ (by simp [gb4Edge0])
        simp [gb4Edge1] at h3
      · refine ⟨fun h ↦ ?_, ⟨0, by simp [gb4Edge0], by simp [gb4Edge2]⟩⟩
        have hval : gb4Edge0 = gb4Edge2 := congrArg Subtype.val h
        have h1 : 1 ∈ gb4Edge2 := hval ▸ (by simp [gb4Edge0])
        simp [gb4Edge2] at h1
      · refine ⟨fun h ↦ ?_, ⟨1, by simp [gb4Edge0], by simp [gb4Edge3]⟩⟩
        have hval : gb4Edge0 = gb4Edge3 := congrArg Subtype.val h
        have h0 : 0 ∈ gb4Edge3 := hval ▸ (by simp [gb4Edge0])
        simp [gb4Edge3] at h0
      · refine ⟨fun h ↦ ?_, ⟨2, by simp [gb4Edge0], by simp [gb4Edge4]⟩⟩
        have hval : gb4Edge0 = gb4Edge4 := congrArg Subtype.val h
        have h0 : 0 ∈ gb4Edge4 := hval ▸ (by simp [gb4Edge0])
        simp [gb4Edge4] at h0
  have h12 : (⟨gb4Edge1, he1⟩ : ↥E(gb4Hypergraph)) ≠ ⟨gb4Edge2, he2⟩ := fun h ↦ by
    have hval : gb4Edge1 = gb4Edge2 := congrArg Subtype.val h
    have h1 : 1 ∈ gb4Edge2 := hval ▸ (by simp [gb4Edge1])
    simp [gb4Edge2] at h1
  have h13 : (⟨gb4Edge1, he1⟩ : ↥E(gb4Hypergraph)) ≠ ⟨gb4Edge3, he3⟩ := fun h ↦ by
    have hval : gb4Edge1 = gb4Edge3 := congrArg Subtype.val h
    have h0 : 0 ∈ gb4Edge3 := hval ▸ (by simp [gb4Edge1])
    simp [gb4Edge3] at h0
  have h14 : (⟨gb4Edge1, he1⟩ : ↥E(gb4Hypergraph)) ≠ ⟨gb4Edge4, he4⟩ := fun h ↦ by
    have hval : gb4Edge1 = gb4Edge4 := congrArg Subtype.val h
    have h0 : 0 ∈ gb4Edge4 := hval ▸ (by simp [gb4Edge1])
    simp [gb4Edge4] at h0
  have h23 : (⟨gb4Edge2, he2⟩ : ↥E(gb4Hypergraph)) ≠ ⟨gb4Edge3, he3⟩ := fun h ↦ by
    have hval : gb4Edge2 = gb4Edge3 := congrArg Subtype.val h
    have h0 : 0 ∈ gb4Edge3 := hval ▸ (by simp [gb4Edge2])
    simp [gb4Edge3] at h0
  have h24 : (⟨gb4Edge2, he2⟩ : ↥E(gb4Hypergraph)) ≠ ⟨gb4Edge4, he4⟩ := fun h ↦ by
    have hval : gb4Edge2 = gb4Edge4 := congrArg Subtype.val h
    have h0 : 0 ∈ gb4Edge4 := hval ▸ (by simp [gb4Edge2])
    simp [gb4Edge4] at h0
  have h34 : (⟨gb4Edge3, he3⟩ : ↥E(gb4Hypergraph)) ≠ ⟨gb4Edge4, he4⟩ := fun h ↦ by
    have hval : gb4Edge3 = gb4Edge4 := congrArg Subtype.val h
    have h1 : 1 ∈ gb4Edge4 := hval ▸ (by simp [gb4Edge3])
    simp [gb4Edge4] at h1
  have hnbr_card : (gb4Hypergraph.lineGraph.neighborSet ⟨gb4Edge0, he0⟩).ncard = 4 := by
    rw [hnbr, Set.ncard_insert_of_notMem (by simp [h12, h13, h14]),
      Set.ncard_insert_of_notMem (by simp [h23, h24]),
      Set.ncard_insert_of_notMem (by simp [h34]), Set.ncard_singleton]
  exact ⟨gb4Hypergraph, gb4Edge0, he0, rfl, gb4Hypergraph_infinite_edgeSet,
    gb4Hypergraph_isLocallyFinite, gb4Hypergraph_hasFiniteEdges, gb4Hypergraph_two_le_ncard,
    gb4Hypergraph_separable, rfl, he0_card, hnbr_card, by omega⟩

end ErratumGb4

/-! ### Erratum 4: Disproof of literal quantifier order in Proposition `Gb1pn` -/

section ErratumGb1pn

private def intPairEdge (z : ℤ) : Set ℤ := {z, z + 1}

private def intPairHypergraph : Hypergraph ℤ where
  vertexSet := Set.univ
  edgeSet := Set.range intPairEdge
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma intPairEdge_injective : Function.Injective intPairEdge := by
  intro a b hab
  have ha : a ∈ intPairEdge b := hab ▸ (Or.inl rfl)
  have hb : b ∈ intPairEdge a := hab.symm ▸ (Or.inl rfl)
  simp only [intPairEdge, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  omega

private noncomputable def intPairLineGraphIso :
    intPairHypergraph.lineGraph ≃g SimpleGraph.intLineGraph where
  toFun e := Classical.choose e.2
  invFun z := ⟨intPairEdge z, ⟨z, rfl⟩⟩
  left_inv e := Subtype.ext (Classical.choose_spec e.2)
  right_inv z := intPairEdge_injective
    (Classical.choose_spec (⟨z, rfl⟩ : intPairEdge z ∈ E(intPairHypergraph)))
  map_rel_iff' := by
    intro e₁ e₂
    simp only [Equiv.coe_fn_mk, SimpleGraph.intLineGraph_adj, Hypergraph.lineGraph_adj]
    set z₁ := Classical.choose e₁.2
    set z₂ := Classical.choose e₂.2
    have h1 : intPairEdge z₁ = e₁.1 := Classical.choose_spec e₁.2
    have h2 : intPairEdge z₂ = e₂.1 := Classical.choose_spec e₂.2
    constructor
    · intro habs
      have hne : e₁ ≠ e₂ := fun heq ↦ by
        have hz : z₁ = z₂ :=
          intPairEdge_injective (h1.trans ((congrArg Subtype.val heq).trans h2.symm))
        rw [hz] at habs; norm_num at habs
      refine ⟨hne, ?_⟩
      rw [← h1, ← h2]
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at habs
      rcases habs with h | h
      · refine ⟨z₁, Or.inl rfl, ?_⟩
        simp only [intPairEdge, Set.mem_insert_iff, Set.mem_singleton_iff]; right; omega
      · refine ⟨z₂, ?_, Or.inl rfl⟩
        simp only [intPairEdge, Set.mem_insert_iff, Set.mem_singleton_iff]; right; omega
    · rintro ⟨hne, x, hx1, hx2⟩
      rw [← h1] at hx1; rw [← h2] at hx2
      have hne_z : z₁ ≠ z₂ := fun hz ↦ hne (Subtype.ext (h1.symm.trans (hz ▸ h2)))
      simp only [intPairEdge, Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega

private lemma intPairHypergraph_isLocallyFinite : intPairHypergraph.IsLocallyFinite := fun z ↦
  ({intPairEdge z, intPairEdge (z - 1)} : Set (Set ℤ)).toFinite.subset fun e ⟨⟨k, hk⟩, hze⟩ ↦ by
    rw [← hk] at hze ⊢
    simp only [intPairEdge, Set.mem_insert_iff, Set.mem_singleton_iff] at hze ⊢
    rcases hze with rfl | rfl
    · exact Or.inl rfl
    · right
      have hk_eq : k = k + 1 - 1 := by omega
      exact congrArg intPairEdge hk_eq

private lemma intPairHypergraph_hasFiniteEdges : ∀ e ∈ E(intPairHypergraph), e.Finite :=
  fun _ ⟨z, hz⟩ ↦ hz ▸ ((Set.finite_singleton (z + 1)).insert z)

private lemma intPairHypergraph_infinite_edgeSet : E(intPairHypergraph).Infinite :=
  Set.infinite_range_of_injective intPairEdge_injective

private noncomputable instance instLocallyFiniteIntPairLineGraph :
    intPairHypergraph.lineGraph.LocallyFinite :=
  lineGraphLocallyFinite intPairHypergraph intPairHypergraph_isLocallyFinite
    intPairHypergraph_hasFiniteEdges

private lemma ncard_neighborSet_intPairLineGraph (e : ↥E(intPairHypergraph)) :
    (intPairHypergraph.lineGraph.neighborSet e).ncard = 2 := by
  have himg : intPairLineGraphIso '' (intPairHypergraph.lineGraph.neighborSet e) =
      SimpleGraph.intLineGraph.neighborSet (intPairLineGraphIso e) := by
    ext z
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
    exact ⟨fun ⟨f, hf, hfz⟩ ↦ hfz ▸ intPairLineGraphIso.map_rel_iff.mpr hf,
      fun hz ↦ ⟨intPairLineGraphIso.symm z,
        by rwa [← intPairLineGraphIso.map_rel_iff, intPairLineGraphIso.apply_symm_apply],
        intPairLineGraphIso.apply_symm_apply z⟩⟩
  rw [← Set.ncard_image_of_injective _ intPairLineGraphIso.injective, himg,
    SimpleGraph.ncard_neighborSet_intLineGraph]

private lemma degree_intPairLineGraph (e : ↥E(intPairHypergraph)) :
    intPairHypergraph.lineGraph.degree e = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
    SimpleGraph.coe_neighborFinset, ncard_neighborSet_intPairLineGraph]

private lemma isTemperedSequence_intPairLineGraph (e : ↥E(intPairHypergraph)) :
    intPairHypergraph.lineGraph.IsTemperedSequence (fun n : ℕ ↦ Real.log n) (Real.log 2) e
      (fun k ↦ k + 1) :=
  ⟨fun _ _ hlt ↦ Nat.add_lt_add_right hlt 1, fun _ ↦ Nat.succ_pos _, fun _ _ hA ↦
    intPairHypergraph.lineGraph.animalAvg_le_of_forall hA.2.2.2.finite hA.2.2.2.nonempty
      fun f _ ↦ by rw [degree_intPairLineGraph]; norm_num⟩

private lemma isTempered_intPairLineGraph :
    intPairHypergraph.lineGraph.IsTempered (fun n : ℕ ↦ Real.log n) (Real.log 2) :=
  fun e ↦ ⟨fun k ↦ k + 1, isTemperedSequence_intPairLineGraph e⟩

private def intDownWalk : ∀ r : ℕ, SimpleGraph.intLineGraph.Walk (r : ℤ) 0
  | 0 => SimpleGraph.Walk.nil
  | m + 1 =>
    SimpleGraph.Walk.cons
      (by simp only [SimpleGraph.intLineGraph_adj]; push_cast; norm_num)
      (intDownWalk m)

private lemma length_intDownWalk : ∀ r : ℕ, (intDownWalk r).length = r
  | 0 => rfl
  | m + 1 => by simp [intDownWalk, length_intDownWalk m]

private lemma mem_support_intDownWalk :
    ∀ (r : ℕ) {x : ℤ}, x ∈ (intDownWalk r).support → 0 ≤ x ∧ x ≤ (r : ℤ)
  | 0, x, hx => by
    simp only [intDownWalk, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    omega
  | m + 1, x, hx => by
    simp only [intDownWalk, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxm
    · omega
    · have := mem_support_intDownWalk m hxm
      omega

private lemma isPath_intDownWalk : ∀ r : ℕ, (intDownWalk r).IsPath
  | 0 => SimpleGraph.Walk.IsPath.nil
  | m + 1 => by
    simp only [intDownWalk]
    refine SimpleGraph.Walk.IsPath.cons (isPath_intDownWalk m) fun hmem ↦ ?_
    have := (mem_support_intDownWalk m hmem).2
    omega

private noncomputable def intPairRayPath (r : ℕ) :
    Σ f : ↥E(intPairHypergraph),
      intPairHypergraph.lineGraph.Walk (intPairLineGraphIso.symm 0) f :=
  ⟨intPairLineGraphIso.symm (r : ℤ),
    ((intDownWalk r).reverse).map intPairLineGraphIso.symm.toHom⟩

private lemma intPairRayPath_mem_ballSimplePaths (r : ℕ) :
    intPairRayPath r ∈
      intPairHypergraph.lineGraph.ballSimplePaths (intPairLineGraphIso.symm 0) r := by
  rw [SimpleGraph.mem_ballSimplePaths_iff]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [intPairRayPath]
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact ((isPath_intDownWalk r).reverse.support_nodup).map intPairLineGraphIso.symm.injective
  · dsimp only [intPairRayPath]
    rw [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_reverse, length_intDownWalk]
  · intro v hv
    dsimp only [intPairRayPath] at hv
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    have hbounds := mem_support_intDownWalk r hz
    rw [SimpleGraph.mem_metricBall_iff]
    change intPairHypergraph.lineGraph.edist (intPairLineGraphIso.symm 0)
      (intPairLineGraphIso.symm z) ≤ (r : ℕ∞)
    rw [intPairLineGraphIso.symm.edist_eq, SimpleGraph.edist_intLineGraph]
    exact Nat.cast_le.mpr (by omega : (0 - z).natAbs ≤ r)

/-- **Disproof of literal quantifier order in `Gb1pn`**: on the `2`-uniform hypergraph `H` on `ℤ`
with infinitely many edges `{z, z + 1}`, `V(H) = Set.univ`, and locally finite line graph
`H.lineGraph ≃g SimpleGraph.intLineGraph` (`2`-regular and `(Real.log, Real.log 2)`-tempered with
`a = Real.log 2 > 0`), taking `ε = 1 / 2 ∈ (0, 1)`, `κ = 1 / 2 ∈ (0, 1)`, and constant positive
oscillation `δ e = Real.log 2` satisfies `δ e ≤ κ * (a + Real.log (H.lineGraph.degree e))` for
all `e`, yet `Real.log (Real.exp (2 * δ e) - 1) > -(a + ε)` and `SatisfiesPathLogOscBound H δ N a ε`
fails for every `(Real.log, a)`-tempered sequence family `N`. -/
theorem exists_kappa_in_Ioo_failing_Gb1pn :
    ∃ (H : Hypergraph ℤ) (_ : H.lineGraph.LocallyFinite) (a ε κ : ℝ) (δ : ↥E(H) → ℝ),
      V(H) = Set.univ ∧ E(H).Infinite ∧
      Nonempty (H.lineGraph ≃g SimpleGraph.intLineGraph) ∧
      H.IsLocallyFinite ∧ (∀ e ∈ E(H), e.Finite) ∧
      (∀ e ∈ E(H), e.ncard = 2) ∧
      0 < a ∧ H.lineGraph.IsTempered (fun n : ℕ ↦ Real.log n) a ∧
      ε ∈ Set.Ioo (0 : ℝ) 1 ∧ κ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ e : ↥E(H), 0 < δ e) ∧
      (∀ e : ↥E(H), δ e ≤ κ * (a + Real.log (H.lineGraph.degree e))) ∧
      (∀ e : ↥E(H), -(a + ε) < Real.log (Real.exp (2 * δ e) - 1)) ∧
      ∀ N : ↥E(H) → ℕ → ℕ,
        (∀ e : ↥E(H), H.lineGraph.IsTemperedSequence (fun n : ℕ ↦ Real.log n) a e (N e)) →
          ¬ SatisfiesPathLogOscBound H δ N a ε := by
  have hexp : Real.exp (2 * Real.log 2) = 4 := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨intPairHypergraph, instLocallyFiniteIntPairLineGraph, Real.log 2, 1 / 2, 1 / 2,
    fun _ ↦ Real.log 2, rfl, intPairHypergraph_infinite_edgeSet, ⟨intPairLineGraphIso⟩,
    intPairHypergraph_isLocallyFinite, intPairHypergraph_hasFiniteEdges,
    fun _ ⟨z, hz⟩ ↦ hz ▸ Set.ncard_pair (by omega),
    hlog2, isTempered_intPairLineGraph,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    fun _ ↦ hlog2, fun e ↦ ?_, fun _ ↦ ?_, fun N _ hbound ↦ ?_⟩
  · rw [degree_intPairLineGraph]; push_cast; linarith
  · rw [hexp]; norm_num; linarith
  · classical
    let e₀ : ↥E(intPairHypergraph) := intPairLineGraphIso.symm 0
    let ϑ := intPairRayPath (N e₀ 0)
    have hϑ : ϑ ∈ intPairHypergraph.lineGraph.ballSimplePaths e₀ (N e₀ 0) :=
      intPairRayPath_mem_ballSimplePaths (N e₀ 0)
    have hle := (satisfiesPathLogOscBound_iff.mp hbound) e₀ 0 ϑ hϑ
    rw [pathLogOscAvg_eq_coe_of_forall_pos (fun _ _ ↦ hlog2)] at hle
    have hcard_ne : (ϑ.2.support.toFinset.card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr ⟨e₀, List.mem_toFinset.mpr ϑ.2.start_mem_support⟩).ne'
    have havg : (∑ _e ∈ ϑ.2.support.toFinset, Real.log (Real.exp (2 * Real.log 2) - 1)) /
        (ϑ.2.support.toFinset.card : ℝ) = Real.log 3 := by
      rw [hexp, show (4 : ℝ) - 1 = 3 by norm_num, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hcard_ne]
    rw [havg, EReal.coe_le_coe_iff] at hle
    linarith

end ErratumGb1pn

/-! ### Erratum 6: Disproof of literal `(Ga9)` with unrestricted events `A ∈ ℱ` -/

section ErratumGa9

private noncomputable def ga9FairBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_ga9FairBool : IsProbabilityMeasure ga9FairBool := ⟨by
  simp only [ga9FairBool, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two⟩

private lemma ga9FairBool_singleton_true : ga9FairBool {true} = 1 / 2 := by
  simp [ga9FairBool, Measure.dirac_apply' _ (measurableSet_singleton true)]

private lemma vertexBoundary_singleton_zero_intPairHypergraph :
    intPairHypergraph.vertexBoundary (({0} : Finset ℤ) : Set ℤ) = {-1, 1} := by
  ext y
  simp only [Hypergraph.mem_vertexBoundary_iff, Finset.coe_singleton, Set.mem_compl_iff,
    Set.mem_singleton_iff, intPairHypergraph, Set.mem_range, exists_eq_left,
    Set.mem_insert_iff]
  constructor
  · rintro ⟨hy0, _, ⟨z, rfl⟩, hx, hy⟩
    simp only [intPairEdge, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    omega
  · rintro (rfl | rfl)
    · exact ⟨by omega, intPairEdge (-1), ⟨-1, rfl⟩,
        by simp [intPairEdge], by simp [intPairEdge]⟩
    · exact ⟨by omega, intPairEdge 0, ⟨0, rfl⟩,
        by simp [intPairEdge], by simp [intPairEdge]⟩

private lemma indicator_one_eq_of_eqOn_cyl {V S : Type*} [MeasurableSpace S]
    {Δ : Set V} {E : Set (V → S)}
    (hE : MeasurableSet[cylinderEvents (X := fun _ : V ↦ S) Δ] E) {η ζ : V → S}
    (heq : ∀ k ∈ Δ, η k = ζ k) :
    E.indicator (1 : (V → S) → ℝ) η = E.indicator (1 : (V → S) → ℝ) ζ := by
  have hE' : MeasurableSet[MeasurableSpace.comap
      (fun (ξ : V → S) (k : Δ) ↦ ξ k.1) inferInstance] E :=
    cylinderEvents_eq_comap_restrict (Ξ := fun _ : V ↦ S) Δ ▸ hE
  obtain ⟨B, _, rfl⟩ := hE'
  have hr : (fun k : Δ ↦ η k.1) = fun k : Δ ↦ ζ k.1 := funext fun k ↦ heq k.1 k.2
  exact indicator_const_eq_indicator_const (by simp [Set.mem_preimage, hr])

private lemma preModKernel_unit_singleton_two_true (ξ : ℤ → Bool) :
    let hH := intPairHypergraph_isLocallyFinite
    let h : ↥E(intPairHypergraph) → (ℤ → Bool) → ℝ≥0 := fun _ _ ↦ 1
    have _ : IsProbabilityMeasure ga9FairBool := isProbabilityMeasure_ga9FairBool
    (preModKernel intPairHypergraph hH h ga9FairBool ({2} : Finset ℤ) ξ).real
        {σ : ℤ → Bool | σ 2 = true} = 1 / 2 := by
  intro hH h _
  let m : ↥E(intPairHypergraph) → ℝ≥0 := fun _ ↦ 1
  let M : ↥E(intPairHypergraph) → ℝ≥0 := fun _ ↦ 1
  have hw : IsPreModWeights intPairHypergraph h m M :=
    isPreModWeights_iff.mpr ⟨fun _ ↦ measurable_const, fun _ ↦ zero_lt_one,
      fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  let A : Set (ℤ → Bool) := {σ : ℤ → Bool | σ 2 = true}
  have hA_pi : MeasurableSet A :=
    measurable_pi_apply (X := fun _ : ℤ ↦ Bool) (2 : ℤ) (measurableSet_singleton true)
  have hprod : ∀ σ : ℤ → Bool, preModProdWeight intPairHypergraph hH h ({2} : Finset ℤ) σ = 1 :=
    fun σ ↦ by rw [preModProdWeight_apply]; exact Finset.prod_eq_one fun _ _ ↦ rfl
  have hpart : preModPartition intPairHypergraph hH h ga9FairBool ({2} : Finset ℤ) ξ = 1 := by
    rw [preModPartition_eq_lintegral_preModRefKernel hH hw]
    simp_rw [hprod, ENNReal.coe_one, lintegral_one, measure_univ]
  have hker_eq : preModKernel intPairHypergraph hH h ga9FairBool ({2} : Finset ℤ) ξ A =
      preModRefKernel ga9FairBool ({2} : Finset ℤ) ξ A := by
    rw [← lintegral_indicator_one hA_pi,
      lintegral_preModKernel hH hw ga9FairBool ({2} : Finset ℤ) ξ (measurable_one.indicator hA_pi)]
    simp_rw [hprod, ENNReal.coe_one, one_mul, hpart, div_one, lintegral_indicator_one hA_pi]
  have href : preModRefKernel ga9FairBool ({2} : Finset ℤ) ξ A = 1 / 2 := by
    rw [preModRefKernel_apply, Measure.map_apply (measurable_patchFinset_left ({2} : Finset ℤ) ξ)
      hA_pi]
    have hpre : (fun ζ : ↥({2} : Finset ℤ) → Bool ↦ patchFinset ({2} : Finset ℤ) ζ ξ) ⁻¹' A =
        Set.univ.pi (fun _ : ↥({2} : Finset ℤ) ↦ ({true} : Set Bool)) := by
      ext ζ
      dsimp only [A]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq,
        patchFinset_of_mem ζ ξ (Finset.mem_singleton_self (2 : ℤ)),
        Set.mem_univ_pi, Set.mem_singleton_iff]
      exact ⟨fun h ⟨k, hk⟩ ↦ by obtain rfl := Finset.mem_singleton.mp hk; exact h,
        fun h ↦ h ⟨2, Finset.mem_singleton_self 2⟩⟩
    have huniv : (Finset.univ : Finset ↥({2} : Finset ℤ)) =
        {⟨2, Finset.mem_singleton_self 2⟩} := by
      ext ⟨k, hk⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact Finset.mem_singleton.mp hk
    rw [hpre, Measure.pi_pi, huniv, Finset.prod_singleton, ga9FairBool_singleton_true]
  rw [measureReal_def, hker_eq, href]
  norm_num

/-- **Disproof of unrestricted event quantification `A ∈ ℱ` in `(Ga9)`**: on the countable vertex
set `ℤ` and standard Borel spin space `Bool`, there exist the `2`-uniform integer-chain hypergraph
`H` (`V(H) = Set.univ`, `E(H).Infinite`, locally finite with finite edges and locally finite
`(Real.log, Real.log 2)`-tempered line graph), fair Bernoulli reference probability measure `χ`,
unit pre-modification weights `h e σ = 1` (`m e = M e = 1`, simultaneously of exponential potential
form `expPotentialWeight K 0` with zero oscillation `preModLogOsc = 0` satisfying both Dobrushin's
`< 2` bound and `SatisfiesPathLogOscBound`), and the unique DLR-compatible probability measure `μ`
(which satisfies `IsCylinderLocalMarkov H μ` and `IsCylinderGlobalMarkov H μ`), yet for the
nonempty finite set `Λ = {0}` and measurable event `A = {σ | σ 2 = true}`,
`μ[1_A | ℱ_{Λᶜ}]` and `μ[1_A | ℱ_{∂Λ}]` are not `μ`-almost everywhere equal. -/
theorem exists_dlr_failing_unrestricted_markov_Ga9 :
    ∃ (H : Hypergraph ℤ) (hH : H.IsLocallyFinite) (hfin : ∀ e ∈ E(H), e.Finite)
      (_ : H.lineGraph.LocallyFinite)
      (h : ↥E(H) → (ℤ → Bool) → ℝ≥0) (m M : ↥E(H) → ℝ≥0)
      (χ : Measure Bool) (_ : IsProbabilityMeasure χ)
      (N : ↥E(H) → ℕ → ℕ)
      (μ : Measure (ℤ → Bool)) (_ : IsProbabilityMeasure μ)
      (Λ : Finset ℤ) (A : Set (ℤ → Bool)),
      V(H) = Set.univ ∧ E(H).Infinite ∧ (∀ e ∈ E(H), e.ncard = 2) ∧
      H.lineGraph.IsTempered (fun n : ℕ ↦ Real.log n) (Real.log 2) ∧
      (∀ e : ↥E(H), H.lineGraph.IsTemperedSequence (fun n : ℕ ↦ Real.log n) (Real.log 2) e (N e)) ∧
      IsPreModWeights H h m M ∧
      (∀ K : ℝ, h = expPotentialWeight K (fun _ _ ↦ 0) ∧
        m = expPotentialBound K (fun _ ↦ 0) ∧ M = expPotentialBound K (fun _ ↦ 0)) ∧
      (∀ e : ↥E(H), preModLogOsc (m e) (M e) = 0) ∧
      (∀ x : ℤ, ∑ e ∈ H.incEdgesSubFinset hH x,
        ((H.edgeVertexFinset hfin e).card - 1 : ℝ) * preModLogOsc (m e) (M e) < 2) ∧
      SatisfiesPathLogOscBound H (fun e ↦ preModLogOsc (m e) (M e)) N (Real.log 2) 1 ∧
      IsVolDLRCompatible (preModKernel H hH h χ) μ ∧
      IsCylinderLocalMarkov H μ ∧
      IsCylinderGlobalMarkov H μ ∧
      (∀ μ' : Measure (ℤ → Bool), IsProbabilityMeasure μ' →
        IsVolDLRCompatible (preModKernel H hH h χ) μ' → μ' = μ) ∧
      Λ.Nonempty ∧ MeasurableSet A ∧
      ¬ (μ[A.indicator (1 : (ℤ → Bool) → ℝ) |
            cylinderEvents (X := fun _ : ℤ ↦ Bool) (Λ : Set ℤ)ᶜ] =ᵐ[μ]
          μ[A.indicator (1 : (ℤ → Bool) → ℝ) |
            cylinderEvents (X := fun _ : ℤ ↦ Bool) (H.vertexBoundary (Λ : Set ℤ))]) := by
  let H := intPairHypergraph
  let hH := intPairHypergraph_isLocallyFinite
  let hfin := intPairHypergraph_hasFiniteEdges
  let h : ↥E(H) → (ℤ → Bool) → ℝ≥0 := fun _ _ ↦ 1
  let m : ↥E(H) → ℝ≥0 := fun _ ↦ 1
  let M : ↥E(H) → ℝ≥0 := fun _ ↦ 1
  have hχ : IsProbabilityMeasure ga9FairBool := isProbabilityMeasure_ga9FairBool
  have hw : IsPreModWeights H h m M :=
    isPreModWeights_iff.mpr ⟨fun _ ↦ measurable_const, fun _ ↦ zero_lt_one,
      fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have hosc : ∀ e : ↥E(H), preModLogOsc (m e) (M e) = 0 := fun _ ↦ by
    simp [preModLogOsc_def, m, M]
  have hdob_sum : ∀ x : ℤ, ∑ e ∈ H.incEdgesSubFinset hH x,
      ((H.edgeVertexFinset hfin e).card - 1 : ℝ) * preModLogOsc (m e) (M e) ≤ 0 := fun x ↦ by
    simp [hosc]
  obtain ⟨μ, hμ_prob, hμ_dlr, hμ_gm, hμ_uniq⟩ :=
    exists_unique_dlr_and_globalMarkov_of_dobrushin_lt_two hH hfin hw ga9FairBool
      ⟨0, by norm_num, hdob_sum⟩
  let N : ↥E(H) → ℕ → ℕ := fun _ k ↦ k + 1
  have hpath_bd : SatisfiesPathLogOscBound H (fun e ↦ preModLogOsc (m e) (M e))
      N (Real.log 2) 1 := by
    rw [satisfiesPathLogOscBound_iff]
    intro e _ ϑ _
    rw [pathLogOscAvg_eq_bot_of_exists_le_zero ⟨e, ϑ.2.start_mem_support, (hosc e).le⟩]
    exact bot_le
  let Λ : Finset ℤ := {0}
  let A : Set (ℤ → Bool) := {σ : ℤ → Bool | σ 2 = true}
  have hA_pi : MeasurableSet A :=
    measurable_pi_apply (X := fun _ : ℤ ↦ Bool) (2 : ℤ) (measurableSet_singleton true)
  refine ⟨H, hH, hfin, instLocallyFiniteIntPairLineGraph, h, m, M, ga9FairBool, hχ, N,
    μ, hμ_prob, Λ, A, rfl, intPairHypergraph_infinite_edgeSet,
    fun _ ⟨z, hz⟩ ↦ hz ▸ Set.ncard_pair (by omega),
    isTempered_intPairLineGraph, isTemperedSequence_intPairLineGraph, hw,
    fun K ↦ ⟨by ext; simp [coe_expPotentialWeight, h],
      by ext; simp [coe_expPotentialBound, m],
      by ext; simp [coe_expPotentialBound, M]⟩,
    hosc, fun x ↦ lt_of_le_of_lt (hdob_sum x) (by norm_num), hpath_bd,
    hμ_dlr, hμ_gm.isCylinderLocalMarkov, hμ_gm, hμ_uniq,
    Finset.singleton_nonempty 0, hA_pi, fun h_ae ↦ ?_⟩
  let f : (ℤ → Bool) → ℝ := A.indicator 1
  have hf_int : Integrable f μ := Integrable.of_bound
    (measurable_const.indicator hA_pi).aestronglyMeasurable 1
    (Eventually.of_forall fun σ ↦ by by_cases hσ : σ ∈ A <;> simp [f, hσ])
  have hset_dlr : ∀ C : Set (ℤ → Bool),
      MeasurableSet[cylinderEvents (X := fun _ : ℤ ↦ Bool) ({2} : Set ℤ)ᶜ] C →
      ∫ ξ in C, (1 / 2 : ℝ) ∂μ = ∫ ξ in C, f ξ ∂μ := fun C hC ↦ by
    have hC_pi : MeasurableSet C := cylinderEvents_le_pi C hC
    let φ : (ℤ → Bool) → ℝ := (C ∩ A).indicator 1
    have hdlr := (isVolDLRCompatible_iff.mp hμ_dlr) ({2} : Finset ℤ) φ
      (measurable_const.indicator (hC_pi.inter hA_pi))
      ⟨1, fun ξ ↦ by by_cases hξ : ξ ∈ C ∩ A <;> simp [φ, hξ]⟩
    have hlhs : ∫ ξ, φ ξ ∂μ = ∫ ξ in C, f ξ ∂μ := by
      rw [show φ = C.indicator f from funext fun ξ ↦ by
        by_cases h1 : ξ ∈ C <;> by_cases h2 : ξ ∈ A <;> simp [φ, f, h1, h2],
        integral_indicator hC_pi]
    have hmk := isMarkovKernel_preModKernel hH hw ga9FairBool ({2} : Finset ℤ)
    have hinner : ∀ ξ : ℤ → Bool,
        ∫ ξ', φ (spliceConfig ({2} : Finset ℤ) ξ' ξ)
          ∂(preModKernel H hH h ga9FairBool ({2} : Finset ℤ) ξ) =
        C.indicator (fun _ ↦ (1 / 2 : ℝ)) ξ := fun ξ ↦ by
      have hfun : (fun ξ' ↦ φ (spliceConfig ({2} : Finset ℤ) ξ' ξ)) =
          fun ξ' ↦ C.indicator (1 : (ℤ → Bool) → ℝ) ξ * A.indicator 1 ξ' := funext fun ξ' ↦ by
        have hCeq := indicator_one_eq_of_eqOn_cyl hC fun k hk ↦
          spliceConfig_of_notMem (Γ := ({2} : Finset ℤ))
            (Finset.notMem_singleton.mpr (Set.mem_compl_singleton_iff.mp hk))
            (ξ' := ξ') (ξ := ξ)
        have hA2 : MeasurableSet[cylinderEvents (X := fun _ : ℤ ↦ Bool) ({2} : Set ℤ)] A :=
          @measurable_cylinderEvent_apply ℤ (fun _ ↦ Bool) _ ({2} : Set ℤ) 2
            (Set.mem_singleton 2) {true} (measurableSet_singleton true)
        have hAeq := indicator_one_eq_of_eqOn_cyl hA2 fun k hk ↦
          spliceConfig_of_mem (Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp hk))
            (ξ' := ξ') (ξ := ξ)
        have hsp : φ (spliceConfig ({2} : Finset ℤ) ξ' ξ) =
            C.indicator (1 : (ℤ → Bool) → ℝ) (spliceConfig ({2} : Finset ℤ) ξ' ξ) *
              A.indicator 1 (spliceConfig ({2} : Finset ℤ) ξ' ξ) := by
          by_cases h1 : spliceConfig ({2} : Finset ℤ) ξ' ξ ∈ C <;>
            by_cases h2 : spliceConfig ({2} : Finset ℤ) ξ' ξ ∈ A <;> simp [φ, h1, h2]
        rw [hsp, hCeq, hAeq]
      rw [hfun, integral_const_mul, integral_indicator_one hA_pi,
        preModKernel_unit_singleton_two_true ξ]
      by_cases hξC : ξ ∈ C <;> simp [hξC]
    have hrhs : ∫ ξ, (∫ ξ', φ (spliceConfig ({2} : Finset ℤ) ξ' ξ)
        ∂(preModKernel H hH h ga9FairBool ({2} : Finset ℤ) ξ)) ∂μ =
        ∫ ξ in C, (1 / 2 : ℝ) ∂μ := by
      simp_rw [hinner, integral_indicator hC_pi]
    linarith
  have hμA : μ.real A = 1 / 2 := by
    have huniv := hset_dlr Set.univ MeasurableSet.univ
    simp only [Measure.restrict_univ, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul, f, integral_indicator_one hA_pi] at huniv
    exact huniv.symm
  have hm_ext : cylinderEvents (X := fun _ : ℤ ↦ Bool) (Λ : Set ℤ)ᶜ ≤ MeasurableSpace.pi :=
    cylinderEvents_le_pi
  have hm_bdry : cylinderEvents (X := fun _ : ℤ ↦ Bool) (H.vertexBoundary (Λ : Set ℤ)) ≤
      MeasurableSpace.pi := cylinderEvents_le_pi
  have hbdry_sub : H.vertexBoundary (Λ : Set ℤ) ⊆ ({2} : Set ℤ)ᶜ := by
    dsimp only [H, Λ]
    rw [vertexBoundary_singleton_zero_intPairHypergraph]
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_compl_iff] at hy ⊢
    omega
  have h_bdry_ae : (fun _ : ℤ → Bool ↦ (1 / 2 : ℝ)) =ᵐ[μ]
      μ[f | cylinderEvents (X := fun _ : ℤ ↦ Bool) (H.vertexBoundary (Λ : Set ℤ))] :=
    ae_eq_condExp_of_forall_setIntegral_eq hm_bdry hf_int
      (fun _ _ _ ↦ (integrable_const _).integrableOn)
      (fun C hC _ ↦ hset_dlr C (cylinderEvents_mono hbdry_sub C hC))
      ((measurable_const : Measurable[cylinderEvents (X := fun _ : ℤ ↦ Bool)
        (H.vertexBoundary (Λ : Set ℤ))]
        (fun _ : ℤ → Bool ↦ (1 / 2 : ℝ))).stronglyMeasurable.aestronglyMeasurable)
  have hA_ext : MeasurableSet[cylinderEvents (X := fun _ : ℤ ↦ Bool) (Λ : Set ℤ)ᶜ] A :=
    @measurable_cylinderEvent_apply ℤ (fun _ ↦ Bool) _ (Λ : Set ℤ)ᶜ 2
      (by simp [Λ]) {true} (measurableSet_singleton true)
  have h_lhs : ∫ σ in A,
      (μ[f | cylinderEvents (X := fun _ : ℤ ↦ Bool) (Λ : Set ℤ)ᶜ]) σ ∂μ = 1 / 2 := by
    rw [setIntegral_condExp hm_ext hf_int hA_ext, ← integral_indicator hA_pi]
    dsimp only [f]
    rw [Set.indicator_indicator, Set.inter_self, integral_indicator_one hA_pi, hμA]
  have h_rhs : ∫ σ in A,
      (μ[f | cylinderEvents (X := fun _ : ℤ ↦ Bool) (Λ : Set ℤ)ᶜ]) σ ∂μ = 1 / 4 := by
    calc ∫ σ in A, (μ[f | cylinderEvents (X := fun _ : ℤ ↦ Bool) (Λ : Set ℤ)ᶜ]) σ ∂μ
        = ∫ _σ in A, (1 / 2 : ℝ) ∂μ :=
            setIntegral_congr_ae hA_pi ((h_ae.trans h_bdry_ae.symm).mono fun _ hx _ ↦ hx)
      _ = 1 / 4 := by
            rw [setIntegral_const, smul_eq_mul, hμA]
            norm_num
  linarith

end ErratumGa9

end Papers.arxiv_2304_11369
