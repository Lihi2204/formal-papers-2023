module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Sellier, "Parameterized
   Matroid-Constrained Maximum Coverage", arXiv:2308.06520, https://arxiv.org/abs/2308.06520.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Algorithms.Lean.Query.Matroid.Greedy
public import CslibFrontier.Algorithms.Lean.Query.Matroid.IndepQuery
public import CslibFrontier.Algorithms.Lean.Query.Matroid.Intersection
public import CslibFrontier.Algorithms.Lean.Query.Submodular.MatroidGreedy
public import CslibFrontier.Algorithms.Lean.Query.Submodular.ValueQuery
public import CslibFrontier.Algorithms.Lean.Query.SumQuery
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2308_06520.Defs
public import Papers.arxiv_2308_06520.KernelRatio

import CslibFrontier.Algorithms.Lean.Matroid.Intersection.Konig
import CslibFrontier.Algorithms.Lean.Query.FreeM.LiftM
import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Matroid.Sum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Corollaries and Deterministic FPT-AS Oracle Algorithm

This module formalizes the two corollaries of Theorem 1 (`thm:ratio-union`) from Section 1 of
François Sellier's paper *Parameterized Matroid-Constrained Maximum Coverage* (`arXiv:2308.06520`):

1. **Matroid-Constrained Maximum Vertex Cover** (`maxWeightIndep_union_vertexCover`, Corollary 2,
   `main.tex:200-202`), together with the hypergraph specialization (`main.tex:363-364`).
2. **Polynomial-Query Independence Oracle for `ρM`** (`matroidUnionIndepM`, `main.tex:173`),
   implemented from an independence oracle for `M` via `Cslib.Query.matroidIntersection` between
   `Matroid.sigma (fun _ : Fin ρ ↦ M)` and `Cslib.Algorithms.Lean.Matroid.unitPartitionMatroid`.
3. **Deterministic FPT-AS** (`fptasMaxCoverage`, Corollary 1 `cor:fpt-as`, `main.tex:188-192`,
   and `isFPTAS_maxCoverage`, Definition 4, `main.tex:162-164`) in the `Cslib.Query.ValueIndepQuery`
   oracle model, achieving a `(1 - ε)`-approximation in at most
   `7 * (μ / ε) ^ (4 * M.rank) * (|V| + 1) ^ 4` oracle queries.
-/

public section

namespace Papers.arxiv_2308_06520

open Cslib Cslib.FreeM Cslib.Query Function

section VertexCoverAndHypergraph

variable {α : Type*}

/-- The set of edges of a finite-edge simple graph `G` incident to at least one vertex in `S`. -/
def coveredEdges [DecidableEq α] (G : SimpleGraph α) [Fintype G.edgeSet] (S : Finset α) :
    Finset (Sym2 α) :=
  G.edgeFinset.filter fun e ↦ ∃ v ∈ S, v ∈ e

/-- The total weight of edges of `G` covered by a vertex subset `S` (`main.tex:200-202`). -/
def coveredEdgeWeight [DecidableEq α] (G : SimpleGraph α) [Fintype G.edgeSet]
    (w : Sym2 α → ℝ) (S : Finset α) : ℝ :=
  ∑ e ∈ coveredEdges G S, w e

/-- The weighted degree `deg_w(v)` of a vertex `v` in a weighted simple graph `G`
(`main.tex:201`). -/
def graphWeightedDegree [DecidableEq α] (G : SimpleGraph α) [Fintype G.edgeSet]
    (w : Sym2 α → ℝ) (v : α) : ℝ :=
  ∑ e ∈ G.edgeFinset.filter (v ∈ ·), w e

/-- `graphWeightedDegree G w v` coincides with `∑ e ∈ G.incidenceFinset v, w e`. -/
theorem graphWeightedDegree_eq_sum_incidenceFinset [DecidableEq α] (G : SimpleGraph α)
    [Fintype G.edgeSet] (w : Sym2 α → ℝ) (v : α) [Fintype (G.incidenceSet v)] :
    graphWeightedDegree G w v = ∑ e ∈ G.incidenceFinset v, w e := by
  rw [graphWeightedDegree, G.incidenceFinset_eq_filter]

/-- `coveredEdgeWeight G w S` coincides with the coverage function for incident edges. -/
theorem coveredEdgeWeight_eq_coverageVal [DecidableEq α] (G : SimpleGraph α) [Fintype G.edgeSet]
    (w : Sym2 α → ℝ) (S : Finset α) :
    coveredEdgeWeight G w S = coverageVal (fun v ↦ G.edgeFinset.filter (v ∈ ·)) w S := by
  rw [coveredEdgeWeight, coveredEdges, coverageVal_eq_sum]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨he, v, hvS, hve⟩
    exact ⟨v, hvS, he, hve⟩
  · rintro ⟨v, hvS, he, hve⟩
    exact ⟨he, v, hvS, hve⟩

/-- `graphWeightedDegree G w v` coincides with `weightedDegree` for incident edges. -/
theorem graphWeightedDegree_eq_weightedDegree [DecidableEq α] (G : SimpleGraph α)
    [Fintype G.edgeSet] (w : Sym2 α → ℝ) (v : α) :
    graphWeightedDegree G w v = weightedDegree (fun x ↦ G.edgeFinset.filter (x ∈ ·)) w v := by
  rw [graphWeightedDegree, weightedDegree_eq_sum]

/-- Every simple graph incidence cover has frequency bounded by `2` on any finite vertex set. -/
theorem hasBoundedFrequency_simpleGraph [DecidableEq α] (V : Finset α) (G : SimpleGraph α)
    [Fintype G.edgeSet] :
    HasBoundedFrequency V (fun v ↦ G.edgeFinset.filter (v ∈ ·)) 2 := by
  rw [hasBoundedFrequency_iff]
  intro e
  induction e using Sym2.ind with
  | _ a b =>
    have hsub : (V.filter fun v ↦ s(a, b) ∈ G.edgeFinset.filter (v ∈ ·)) ⊆ {a, b} := by
      intro v hv
      have hmem : v ∈ s(a, b) := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2).2
      simpa [Sym2.mem_iff] using hmem
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- **Corollary 2 (`main.tex:200-202`, Matroid-Constrained Maximum Vertex Cover)**: let `M` be a
finite matroid, `G` a finite-edge weighted simple graph with nonnegative edge weights `w`, and `V'`
a maximum-weight independent set in `ρM` (`ρ > 0`) with respect to the weighted degrees `deg_w(v)`.
Then `V'` contains an `M`-independent set `S ⊆ V'` that is a `(1 - 1 / ρ)`-approximate solution of
the matroid-constrained maximum vertex cover problem. -/
theorem maxWeightIndep_union_vertexCover [DecidableEq α]
    (M : Matroid α) [M.Finite] (G : SimpleGraph α) [Fintype G.edgeSet]
    {w : Sym2 α → ℝ} (hw : ∀ e, 0 ≤ w e) {ρ : ℕ} (hρ : 0 < ρ)
    {V' : Finset α}
    (hV' : IsMaxWeightIndep (matroidUnionPow M ρ) (graphWeightedDegree G w) V') :
    ∃ S ⊆ V', M.Indep (S : Set α) ∧
      ∀ O : Finset α, M.Indep (O : Set α) →
        (1 - 1 / (ρ : ℝ)) * coveredEdgeWeight G w O ≤ coveredEdgeWeight G w S := by
  let cover : α → Finset (Sym2 α) := fun v ↦ G.edgeFinset.filter (v ∈ ·)
  have hw_eq : graphWeightedDegree G w = weightedDegree cover w := by
    funext v
    exact graphWeightedDegree_eq_weightedDegree G w v
  rw [hw_eq] at hV'
  have hfreq : HasBoundedFrequency M.ground_finite.toFinset cover 2 :=
    hasBoundedFrequency_simpleGraph M.ground_finite.toFinset G
  obtain ⟨S, hSV', hSapprox⟩ :=
    maxWeightIndep_union_contains_approx M cover hw hρ hfreq hV'
  obtain ⟨hSind, hSopt⟩ := isApproxCoverageSol_iff.mp hSapprox
  refine ⟨S, hSV', hSind, fun O hO ↦ ?_⟩
  have h := hSopt O hO
  rw [← coveredEdgeWeight_eq_coverageVal, ← coveredEdgeWeight_eq_coverageVal] at h
  have hratio : (1 - (((2 : ℕ) : ℝ) - 1) / (ρ : ℝ)) = 1 - 1 / (ρ : ℝ) := by norm_num
  rwa [hratio] at h

/-- **Hypergraph specialization (`main.tex:363-364`)**: for a weighted hypergraph `E` of rank at
most `μ` with nonnegative edge weights `w`, any maximum-weight independent set `V'` in `ρM` with
respect to weighted hypergraph degrees contains a `(1 - (μ - 1) / ρ)`-approximate solution. -/
theorem maxWeightIndep_union_hypergraph [DecidableEq α]
    (M : Matroid α) [M.Finite] (E : Finset (Finset α)) {w : Finset α → ℝ} (hw : ∀ e, 0 ≤ w e)
    {μ ρ : ℕ} (hρ : 0 < ρ) (hrank : ∀ e ∈ E, e.card ≤ μ)
    {V' : Finset α}
    (hV' : IsMaxWeightIndep (matroidUnionPow M ρ)
      (fun v ↦ ∑ e ∈ E.filter (v ∈ ·), w e) V') :
    ∃ S ⊆ V', M.Indep (S : Set α) ∧
      ∀ O : Finset α, M.Indep (O : Set α) →
        (1 - ((μ : ℝ) - 1) / (ρ : ℝ)) * (∑ e ∈ E.filter (fun e ↦ (e ∩ O).Nonempty), w e) ≤
          ∑ e ∈ E.filter (fun e ↦ (e ∩ S).Nonempty), w e := by
  let cover : α → Finset (Finset α) := fun v ↦ E.filter (v ∈ ·)
  have hdeg : (fun v ↦ ∑ e ∈ E.filter (v ∈ ·), w e) = weightedDegree cover w := by
    funext v
    exact (weightedDegree_eq_sum cover w v).symm
  rw [hdeg] at hV'
  have hfreq : HasBoundedFrequency M.ground_finite.toFinset cover μ :=
    (hasBoundedFrequency_hypergraph_iff M.ground_finite.toFinset E μ).mpr fun e he ↦
      (Finset.card_le_card Finset.inter_subset_right).trans (hrank e he)
  obtain ⟨S, hSV', hSapprox⟩ :=
    maxWeightIndep_union_contains_approx M cover hw hρ hfreq hV'
  obtain ⟨hSind, hSopt⟩ := isApproxCoverageSol_iff.mp hSapprox
  refine ⟨S, hSV', hSind, fun O hO ↦ ?_⟩
  simpa [cover, coverageVal_hypergraph_eq] using hSopt O hO

end VertexCoverAndHypergraph

section BinomialAndEnumeration

/-- Tight binomial tail bound (`main.tex:188-192`): for `ρ ≥ 1` and `n ≤ ρ * k`,
`∑_{j=0}^{k} C(n, j) ≤ (3 * ρ) ^ k`. -/
theorem sum_choose_le_three_mul_pow {ρ n k : ℕ} (hρ : 0 < ρ) (hn : n ≤ ρ * k) :
    ∑ j ∈ Finset.range (k + 1), n.choose j ≤ (3 * ρ) ^ k := by
  have hmono : ∑ j ∈ Finset.range (k + 1), n.choose j ≤
      ∑ j ∈ Finset.range (k + 1), (ρ * k).choose j :=
    Finset.sum_le_sum fun j _ ↦ Nat.choose_le_choose j hn
  refine hmono.trans ?_
  have hρposR : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
  have hxpos : (0 : ℝ) < 1 / (ρ : ℝ) := by positivity
  have hxle1 : (1 / (ρ : ℝ)) ≤ 1 := by
    rw [div_le_one hρposR]
    exact_mod_cast hρ
  have hk_le : k ≤ ρ * k := Nat.le_mul_of_pos_left k hρ
  have hsub : Finset.range (k + 1) ⊆ Finset.range (ρ * k + 1) :=
    Finset.range_mono (by omega)
  have hmul :
      (1 / (ρ : ℝ)) ^ k * (∑ j ∈ Finset.range (k + 1), ((ρ * k).choose j : ℝ)) ≤ 3 ^ k := by
    calc (1 / (ρ : ℝ)) ^ k * (∑ j ∈ Finset.range (k + 1), ((ρ * k).choose j : ℝ))
        = ∑ j ∈ Finset.range (k + 1), ((ρ * k).choose j : ℝ) * (1 / (ρ : ℝ)) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ ≤ ∑ j ∈ Finset.range (k + 1), ((ρ * k).choose j : ℝ) * (1 / (ρ : ℝ)) ^ j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hpow : (1 / (ρ : ℝ)) ^ k ≤ (1 / (ρ : ℝ)) ^ j :=
            pow_le_pow_of_le_one hxpos.le hxle1 hjk
          exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (ρ * k + 1), ((ρ * k).choose j : ℝ) * (1 / (ρ : ℝ)) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (1 / (ρ : ℝ) + 1) ^ (ρ * k) := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ((1 / (ρ : ℝ) + 1) ^ ρ) ^ k := by rw [pow_mul]
      _ ≤ (Real.exp 1) ^ k := by
          gcongr
          have hexp1 : 1 / (ρ : ℝ) + 1 ≤ Real.exp (1 / (ρ : ℝ)) :=
            Real.add_one_le_exp (1 / (ρ : ℝ))
          calc (1 / (ρ : ℝ) + 1) ^ ρ
              ≤ (Real.exp (1 / (ρ : ℝ))) ^ ρ := by gcongr
            _ = Real.exp ((ρ : ℝ) * (1 / (ρ : ℝ))) := (Real.exp_nat_mul _ ρ).symm
            _ = Real.exp 1 := by
                congr 1
                field_simp [hρposR.ne']
      _ ≤ (3 : ℝ) ^ k := by
          gcongr
          linarith [Real.exp_one_lt_d9]
  have hreal : (∑ j ∈ Finset.range (k + 1), ((ρ * k).choose j : ℝ)) ≤ (3 * (ρ : ℝ)) ^ k := by
    have hcancel : (ρ : ℝ) ^ k * ((1 / (ρ : ℝ)) ^ k *
        (∑ j ∈ Finset.range (k + 1), ((ρ * k).choose j : ℝ))) =
        ∑ j ∈ Finset.range (k + 1), ((ρ * k).choose j : ℝ) := by
      rw [← mul_assoc, ← mul_pow]
      have : (ρ : ℝ) * (1 / (ρ : ℝ)) = 1 := by field_simp [hρposR.ne']
      rw [this, one_pow, one_mul]
    calc ∑ j ∈ Finset.range (k + 1), ((ρ * k).choose j : ℝ)
        = (ρ : ℝ) ^ k * ((1 / (ρ : ℝ)) ^ k *
            (∑ j ∈ Finset.range (k + 1), ((ρ * k).choose j : ℝ))) := hcancel.symm
      _ ≤ (ρ : ℝ) ^ k * 3 ^ k := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (3 * (ρ : ℝ)) ^ k := by rw [← mul_pow, mul_comm]
  exact_mod_cast hreal

/-- Computable enumeration of all subsets of a duplicate-free list `l` of cardinality at most `k`.
-/
def sublistsOfLengthLe {α : Type*} [DecidableEq α] : ℕ → List α → List (Finset α)
  | _, [] => [∅]
  | 0, _ :: _ => [∅]
  | k + 1, a :: t => sublistsOfLengthLe (k + 1) t ++ (sublistsOfLengthLe k t).map (insert a)

/-- The length of `sublistsOfLengthLe k l` equals `∑ j ∈ Finset.range (k + 1), l.length.choose j`.
-/
theorem length_sublistsOfLengthLe {α : Type*} [DecidableEq α] (k : ℕ) (l : List α) :
    (sublistsOfLengthLe k l).length = ∑ j ∈ Finset.range (k + 1), l.length.choose j := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp [sublistsOfLengthLe]
    | succ k =>
      simp only [sublistsOfLengthLe, List.length_singleton, List.length_nil]
      rw [Finset.sum_range_succ']
      simp
  | cons a t ih =>
    cases k with
    | zero => simp [sublistsOfLengthLe]
    | succ k =>
      simp only [sublistsOfLengthLe, List.length_append, List.length_map, List.length_cons,
        ih (k + 1), ih k]
      rw [Finset.sum_range_succ' (f := fun j ↦ (t.length + 1).choose j)]
      rw [Finset.sum_range_succ' (f := fun j ↦ t.length.choose j)]
      simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Nat.succ_eq_add_one,
        Finset.sum_add_distrib]
      omega

/-- Membership characterization of `sublistsOfLengthLe` on a duplicate-free list `l`. -/
theorem mem_sublistsOfLengthLe_iff {α : Type*} [DecidableEq α] {k : ℕ} {l : List α}
    (hl : l.Nodup) {S : Finset α} :
    S ∈ sublistsOfLengthLe k l ↔ S ⊆ l.toFinset ∧ S.card ≤ k := by
  induction l generalizing k S with
  | nil =>
    cases k with
    | zero => simp [sublistsOfLengthLe]
    | succ k =>
      simp only [sublistsOfLengthLe, List.mem_singleton, List.toFinset_nil, Finset.subset_empty]
      exact ⟨fun h ↦ by subst h; simp, fun h ↦ h.1⟩
  | cons a t ih =>
    obtain ⟨ha_not, ht_nodup⟩ := List.nodup_cons.mp hl
    cases k with
    | zero =>
      simp only [sublistsOfLengthLe, List.mem_singleton, Nat.le_zero, Finset.card_eq_zero]
      exact ⟨fun h ↦ by subst h; simp, fun h ↦ h.2⟩
    | succ k =>
      simp only [sublistsOfLengthLe, List.mem_append, List.mem_map, ih ht_nodup]
      constructor
      · rintro (⟨hsub, hcard⟩ | ⟨T, ⟨hTsub, hTcard⟩, rfl⟩)
        · exact ⟨hsub.trans (by intro x hx; simp [List.mem_toFinset.mp hx]), hcard⟩
        · refine ⟨?_, (Finset.card_insert_le a T).trans (by omega)⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxT
          · simp
          · simp [List.mem_toFinset.mp (hTsub hxT)]
      · rintro ⟨hsub, hcard⟩
        by_cases haS : a ∈ S
        · right
          refine ⟨S.erase a, ⟨?_, ?_⟩, Finset.insert_erase haS⟩
          · intro x hx
            obtain ⟨hxne, hxS⟩ := Finset.mem_erase.mp hx
            have hx_cons := List.mem_toFinset.mp (hsub hxS)
            rcases List.mem_cons.mp hx_cons with rfl | hxt
            · exact absurd rfl hxne
            · exact List.mem_toFinset.mpr hxt
          · have hce := Finset.card_erase_of_mem haS
            omega
        · left
          refine ⟨?_, hcard⟩
          intro x hx
          have hx_cons := List.mem_toFinset.mp (hsub hx)
          rcases List.mem_cons.mp hx_cons with rfl | hxt
          · exact absurd hx haS
          · exact List.mem_toFinset.mpr hxt

end BinomialAndEnumeration

section MatroidUnionOracle

variable {α : Type}

/-- Project a finite subset `J` of `(Σ _ : Fin ρ, α)` onto its `i`-th copy slice in `α`. -/
def sigmaSlice [DecidableEq α] {ρ : ℕ} (J : Finset (Σ _ : Fin ρ, α)) (i : Fin ρ) : Finset α :=
  (J.filter fun p ↦ p.1 = i).image Sigma.snd

private lemma coe_sigmaSlice [DecidableEq α] {ρ : ℕ} (J : Finset (Σ _ : Fin ρ, α)) (i : Fin ρ) :
    (sigmaSlice J i : Set α) = Sigma.mk i ⁻¹' (J : Set (Σ _ : Fin ρ, α)) := by
  ext v
  simp only [sigmaSlice, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Set.mem_preimage]
  constructor
  · rintro ⟨⟨j, x⟩, ⟨hp, rfl⟩, rfl⟩
    exact hp
  · intro hv
    exact ⟨⟨i, v⟩, ⟨hv, rfl⟩, rfl⟩

/-- Query-program testing independence of every slice of `J` over a list of copy indices `is`. -/
def checkAllSlices [DecidableEq α] {ρ : ℕ} (J : Finset (Σ _ : Fin ρ, α)) :
    List (Fin ρ) → FreeM (IndepQuery α) Bool
  | [] => pure true
  | i :: rest => do
    let b ← IndepQuery.ask (sigmaSlice J i)
    let br ← checkAllSlices J rest
    pure (b && br)

private lemma eval_checkAllSlices [DecidableEq α] {ρ : ℕ}
    (oracle : {ι : Type} → IndepQuery α ι → ι) (J : Finset (Σ _ : Fin ρ, α)) (is : List (Fin ρ)) :
    (checkAllSlices J is).eval oracle = true ↔
      ∀ i ∈ is, oracle (.indep (sigmaSlice J i)) = true := by
  induction is with
  | nil => simp [checkAllSlices]
  | cons i rest ih =>
    simp only [checkAllSlices, eval_bind, IndepQuery.eval_ask, eval_pure, Bool.and_eq_true, ih,
      List.mem_cons, forall_eq_or_imp]

private lemma countQueries_checkAllSlices [DecidableEq α] {ρ : ℕ}
    (oracle : {ι : Type} → IndepQuery α ι → ι) (J : Finset (Σ _ : Fin ρ, α)) (is : List (Fin ρ)) :
    (checkAllSlices J is).countQueries oracle = is.length := by
  induction is with
  | nil => simp [checkAllSlices]
  | cons i rest ih =>
    simp only [checkAllSlices, countQueries_bind, countQueries_lift, countQueries_pure,
      add_zero, ih, List.length_cons]
    omega

/-- Handler implementing `IndepPairQuery (Σ _ : Fin ρ, α)` for
`(Matroid.sigma (fun _ : Fin ρ ↦ M), unitPartitionMatroid Sigma.snd)` using `IndepQuery α` for `M`
(`ρ` queries for each left query, `0` queries for each right query). -/
def pairToIndepHandler [DecidableEq α] (ρ : ℕ) :
    {ι : Type} → IndepPairQuery (Σ _ : Fin ρ, α) ι → FreeM (IndepQuery α) ι
  | _, .inl (.indep J) => checkAllSlices J (List.finRange ρ)
  | _, .inr (.indep J) => pure (decide ((J.image Sigma.snd).card = J.card))

private lemma countQueries_pairToIndepHandler_le [DecidableEq α] (ρ : ℕ)
    (oracle : {ι : Type} → IndepQuery α ι → ι) {ι : Type}
    (q : IndepPairQuery (Σ _ : Fin ρ, α) ι) :
    (pairToIndepHandler ρ q).countQueries oracle ≤ ρ := by
  rcases q with ⟨J⟩ | ⟨J⟩
  · cases J with
    | indep S => simp [pairToIndepHandler, countQueries_checkAllSlices]
  · cases J with
    | indep S => simp [pairToIndepHandler]

private lemma freeM_cost_le_mul_countQueries {F : Type → Type} {β : Type}
    (oracle : {ι : Type} → F ι → ι) (weight : {ι : Type} → F ι → ℕ) (C : ℕ)
    (hw : ∀ {ι : Type} (op : F ι), weight op ≤ C) (p : FreeM F β) :
    p.cost oracle weight ≤ C * p.countQueries oracle := by
  induction p with
  | pure a => simp
  | lift_bind op cont ih =>
    change (FreeM.lift op >>= cont).cost oracle weight ≤
      C * (FreeM.lift op >>= cont).countQueries oracle
    rw [cost_liftBind, countQueries_liftBind, Nat.mul_add, mul_one]
    exact Nat.add_le_add (hw op) (ih (oracle op))

/-- Polynomial-query independence oracle for `ρM` built from `IndepQuery α` via
`Cslib.Query.matroidIntersection` (`main.tex:173`, Schrijver 2003). -/
def matroidUnionIndepM [DecidableEq α] (ρ : ℕ) (V0 : List α) (S : Finset α) :
    FreeM (IndepQuery α) Bool :=
  if ρ = 0 then
    pure (decide (S = ∅))
  else if S ⊆ V0.toFinset then
    let Slist : List α := V0.filter (· ∈ S)
    let es : List (Σ _ : Fin ρ, α) :=
      Slist.flatMap fun v ↦ (List.finRange ρ).map fun i ↦ ⟨i, v⟩
    do
      let res ← (matroidIntersection es).liftM (pairToIndepHandler ρ)
      pure (decide (res.1.card = S.card))
  else
    pure false

/-- Query handler translating `IndepQuery α` for `ρM` into calls to `matroidUnionIndepM` on `M`. -/
def matroidUnionIndepHandler [DecidableEq α] (ρ : ℕ) (V0 : List α) :
    {ι : Type} → IndepQuery α ι → FreeM (IndepQuery α) ι
  | _, .indep S => matroidUnionIndepM ρ V0 S

/-- Correctness of `matroidUnionIndepM`: when `oracle` implements a finite matroid `M` and `V0`
enumerates `M.E`, `matroidUnionIndepM ρ V0 S` decides `(matroidUnionPow M ρ).Indep (S : Set α)`. -/
theorem eval_matroidUnionIndepM_eq_true_iff [DecidableEq α]
    {M : Matroid α} [M.Finite] {oracle : {ι : Type} → IndepQuery α ι → ι}
    (horacle : IndepQuery.ImplementsMatroid oracle M)
    {ρ : ℕ} {V0 : List α} (hV0 : {x | x ∈ V0} = M.E) (S : Finset α) :
    (matroidUnionIndepM ρ V0 S).eval oracle = true ↔ (matroidUnionPow M ρ).Indep (S : Set α) := by
  classical
  unfold matroidUnionIndepM
  by_cases hρ0 : ρ = 0
  · subst hρ0
    simp only [↓reduceIte, eval_pure, decide_eq_true_eq, matroidUnionPow_indep_iff]
    constructor
    · intro hS
      subst hS
      exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩
    · rintro ⟨_, _, hEq⟩
      have hset : (S : Set α) = ∅ := by simpa using hEq
      exact Finset.coe_eq_empty.mp hset
  · simp only [hρ0, ↓reduceIte]
    have hV0_set : (V0.toFinset : Set α) = M.E := by
      ext x
      simp [← hV0]
    by_cases hSV0 : S ⊆ V0.toFinset
    · simp only [hSV0, ↓reduceIte, eval_bind, eval_liftM, eval_pure, decide_eq_true_eq]
      let Slist : List α := V0.filter (· ∈ S)
      let es : List (Σ _ : Fin ρ, α) :=
        Slist.flatMap fun v ↦ (List.finRange ρ).map fun i ↦ ⟨i, v⟩
      let M₁ : Matroid (Σ _ : Fin ρ, α) := Matroid.sigma fun _ : Fin ρ ↦ M
      let M₂ : Matroid (Σ _ : Fin ρ, α) :=
        Cslib.Algorithms.Lean.Matroid.unitPartitionMatroid Sigma.snd
      let pairOracle : {ι : Type} → IndepPairQuery (Σ _ : Fin ρ, α) ι → ι :=
        fun q ↦ (pairToIndepHandler ρ q).eval oracle
      have hleft : IndepQuery.ImplementsMatroid (IndepPairQuery.left pairOracle) M₁ := by
        intro J
        change (checkAllSlices J (List.finRange ρ)).eval oracle = true ↔ M₁.Indep (J : Set _)
        rw [eval_checkAllSlices, Matroid.sigma_indep_iff]
        constructor
        · intro h i
          rw [← coe_sigmaSlice]
          exact (horacle (sigmaSlice J i)).mp (h i (List.mem_finRange i))
        · intro h i _
          rw [horacle (sigmaSlice J i), coe_sigmaSlice]
          exact h i
      have hright : IndepQuery.ImplementsMatroid (IndepPairQuery.right pairOracle) M₂ := by
        intro J
        change decide ((J.image Sigma.snd).card = J.card) = true ↔ M₂.Indep (J : Set _)
        rw [decide_eq_true_eq, Cslib.Algorithms.Lean.Matroid.unitPartitionMatroid_indep_iff,
          Finset.card_image_iff]
      have hspec := eval_matroidIntersection_spec hleft hright es
      let Imax : Finset (Σ _ : Fin ρ, α) := ((matroidIntersection es).eval pairOracle).1
      have hImax_max : Cslib.Algorithms.Lean.Matroid.IsMaxCommonIndep M₁ M₂ es.toFinset Imax :=
        hspec.1
      have hes_mem : ∀ p : Σ _ : Fin ρ, α, p ∈ es.toFinset ↔ p.2 ∈ S := by
        intro ⟨i, v⟩
        simp only [es, Slist, List.mem_toFinset, List.mem_flatMap, List.mem_filter,
          List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
        constructor
        · rintro ⟨w, ⟨_, hwS⟩, j, heq⟩
          cases heq
          exact hwS
        · intro hvS
          have hvV0 : v ∈ V0 := List.mem_toFinset.mp (hSV0 hvS)
          exact ⟨v, ⟨hvV0, hvS⟩, i, rfl⟩
      have hcard_le : ∀ I : Finset (Σ _ : Fin ρ, α), I ⊆ es.toFinset →
          M₂.Indep (I : Set _) → I.card ≤ S.card := by
        intro I hIsub hI₂
        rw [Cslib.Algorithms.Lean.Matroid.unitPartitionMatroid_indep_iff] at hI₂
        have himg_sub : I.image Sigma.snd ⊆ S := by
          intro v hv
          obtain ⟨p, hpI, rfl⟩ := Finset.mem_image.mp hv
          exact (hes_mem p).mp (hIsub hpI)
        have hcard_img : (I.image Sigma.snd).card = I.card := Finset.card_image_iff.mpr hI₂
        rw [← hcard_img]
        exact Finset.card_le_card himg_sub
      constructor
      · intro hcard
        have hImax_sub : Imax ⊆ es.toFinset := hImax_max.1
        have hImax_1 : M₁.Indep (Imax : Set _) := hImax_max.2.1.1
        have hImax_2 : M₂.Indep (Imax : Set _) := hImax_max.2.1.2
        rw [Cslib.Algorithms.Lean.Matroid.unitPartitionMatroid_indep_iff] at hImax_2
        have himg_sub : Imax.image Sigma.snd ⊆ S := by
          intro v hv
          obtain ⟨p, hpI, rfl⟩ := Finset.mem_image.mp hv
          exact (hes_mem p).mp (hImax_sub hpI)
        have himg_eq : Imax.image Sigma.snd = S :=
          Finset.eq_of_subset_of_card_le himg_sub
            (by rw [Finset.card_image_iff.mpr hImax_2, hcard])
        rw [matroidUnionPow_indep_iff]
        let A : Fin ρ → Set α :=
          fun i ↦ Sigma.mk (β := fun _ : Fin ρ ↦ α) i ⁻¹' (Imax : Set (Σ _ : Fin ρ, α))
        refine ⟨A, fun i ↦ (Matroid.sigma_indep_iff.mp hImax_1) i, ?_⟩
        ext v
        simp only [A, Finset.mem_coe, Set.mem_iUnion, Set.mem_preimage]
        rw [← himg_eq, Finset.mem_image]
        constructor
        · rintro ⟨⟨i, w⟩, hmem, rfl⟩
          exact ⟨i, hmem⟩
        · rintro ⟨i, hmem⟩
          exact ⟨⟨i, v⟩, hmem, rfl⟩
      · intro hSind
        obtain ⟨Is, hIs_ind, hIs_disj, hIs_eq⟩ :=
          (matroidUnionPow_indep_iff_pairwiseDisjoint M).mp hSind
        let Icand : Finset (Σ _ : Fin ρ, α) := es.toFinset.filter fun p ↦ p.2 ∈ Is p.1
        have hIcand_sub : Icand ⊆ es.toFinset := Finset.filter_subset _ _
        have hIcand_1 : M₁.Indep (Icand : Set _) := by
          rw [Matroid.sigma_indep_iff]
          intro i
          refine (hIs_ind i).subset fun v hv ↦ ?_
          have hmem : ⟨i, v⟩ ∈ Icand := hv
          exact (Finset.mem_filter.mp hmem).2
        have hIcand_2 : M₂.Indep (Icand : Set _) := by
          rw [Cslib.Algorithms.Lean.Matroid.unitPartitionMatroid_indep_iff]
          intro p₁ hp₁ p₂ hp₂ heq
          have hp₁' : p₁.2 ∈ Is p₁.1 := (Finset.mem_filter.mp hp₁).2
          have hp₂' : p₂.2 ∈ Is p₂.1 := (Finset.mem_filter.mp hp₂).2
          have hfst : p₁.1 = p₂.1 := by
            by_contra hne
            exact Set.disjoint_left.mp (hIs_disj hne) hp₁' (heq ▸ hp₂')
          cases p₁; cases p₂
          simp only at hfst heq
          subst hfst; subst heq; rfl
        have hIcand_img : Icand.image Sigma.snd = S := by
          ext v
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨p, hp, rfl⟩
            exact (hes_mem p).mp (hIcand_sub hp)
          · intro hvS
            have hvU : v ∈ ⋃ i, Is i := hIs_eq ▸ Finset.mem_coe.mpr hvS
            obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp hvU
            exact ⟨⟨i, v⟩, Finset.mem_filter.mpr ⟨(hes_mem ⟨i, v⟩).mpr hvS, hvi⟩, rfl⟩
        have hIcand_card : Icand.card = S.card := by
          rw [← hIcand_img, Finset.card_image_iff.mpr]
          rwa [← Cslib.Algorithms.Lean.Matroid.unitPartitionMatroid_indep_iff]
        have hge : S.card ≤ Imax.card :=
          hIcand_card ▸ hImax_max.2.2 Icand hIcand_sub ⟨hIcand_1, hIcand_2⟩
        have hle : Imax.card ≤ S.card := hcard_le Imax hImax_max.1 hImax_max.2.1.2
        exact le_antisymm hle hge
    · simp only [hSV0, ↓reduceIte, eval_pure, Bool.false_eq_true, false_iff]
      intro hSind
      have hSE : (S : Set α) ⊆ M.E := by
        have h := hSind.subset_ground
        rwa [matroidUnionPow_ground] at h
      rw [← hV0_set] at hSE
      exact hSV0 (Finset.coe_subset.mp hSE)

/-- The handler `matroidUnionIndepHandler ρ V0` implements `matroidUnionPow M ρ`. -/
theorem implementsMatroid_matroidUnionIndepHandler [DecidableEq α]
    {M : Matroid α} [M.Finite] {oracle : {ι : Type} → IndepQuery α ι → ι}
    (horacle : IndepQuery.ImplementsMatroid oracle M)
    {ρ : ℕ} {V0 : List α} (hV0 : {x | x ∈ V0} = M.E) :
    IndepQuery.ImplementsMatroid
      (fun q ↦ (matroidUnionIndepHandler ρ V0 q).eval oracle) (matroidUnionPow M ρ) :=
  fun S ↦ eval_matroidUnionIndepM_eq_true_iff horacle hV0 S

/-- Polynomial query bound for `matroidUnionIndepM`: testing independence in `ρM` makes at most
`2 * ρ^2 * |V0| * (ρ * |V0| + 1)^2` independence queries to `M` (`main.tex:173`). -/
theorem countQueries_matroidUnionIndepM_le [DecidableEq α] (ρ : ℕ) (V0 : List α) (S : Finset α)
    (oracle : {ι : Type} → IndepQuery α ι → ι) :
    (matroidUnionIndepM ρ V0 S).countQueries oracle ≤
      2 * ρ ^ 2 * V0.length * (ρ * V0.length + 1) ^ 2 := by
  unfold matroidUnionIndepM
  by_cases hρ0 : ρ = 0
  · simp [hρ0]
  · simp only [hρ0, ↓reduceIte]
    split_ifs with hSV0
    · simp only [countQueries_bind, countQueries_pure, add_zero]
      let Slist : List α := V0.filter (· ∈ S)
      let es : List (Σ _ : Fin ρ, α) :=
        Slist.flatMap fun v ↦ (List.finRange ρ).map fun i ↦ ⟨i, v⟩
      have hes_len : es.length ≤ ρ * V0.length := by
        have hSlen : Slist.length ≤ V0.length := List.length_filter_le _ V0
        have hflat : es.length = Slist.length * ρ := by
          simp only [es, List.length_flatMap, List.length_map, List.length_finRange,
            List.map_const', List.sum_replicate, smul_eq_mul]
        rw [hflat, Nat.mul_comm]
        exact Nat.mul_le_mul_left ρ hSlen
      have hcost : ((matroidIntersection es).liftM (pairToIndepHandler ρ)).countQueries oracle ≤
          ρ * (matroidIntersection es).countQueries
            (fun q ↦ (pairToIndepHandler ρ q).eval oracle) := by
        change ((matroidIntersection es).liftM (pairToIndepHandler ρ)).cost oracle (fun _ ↦ 1) ≤ _
        rw [cost_liftM]
        exact freeM_cost_le_mul_countQueries _ _ ρ
          (fun q ↦ countQueries_pairToIndepHandler_le ρ oracle q) _
      have hmi : (matroidIntersection es).countQueries
          (fun q ↦ (pairToIndepHandler ρ q).eval oracle) ≤
          2 * es.length * (es.length + 1) ^ 2 :=
        matroidIntersection_upperBound
          (fun q ↦ (pairToIndepHandler ρ q).eval oracle) es.length es le_rfl
      calc ((matroidIntersection es).liftM (pairToIndepHandler ρ)).countQueries oracle
          ≤ ρ * (2 * es.length * (es.length + 1) ^ 2) :=
            hcost.trans (Nat.mul_le_mul_left ρ hmi)
        _ ≤ ρ * (2 * (ρ * V0.length) * (ρ * V0.length + 1) ^ 2) := by gcongr
        _ = 2 * ρ ^ 2 * V0.length * (ρ * V0.length + 1) ^ 2 := by ring
    · simp

end MatroidUnionOracle

section FPTASAlgorithm

variable {α : Type}

/-- Phase 1: query the singleton value `f({a})` for every element `a` of a list `l`. -/
def queryWeightsM [DecidableEq α] : List α → FreeM (ValueIndepQuery α ℝ) (List (α × ℝ))
  | [] => pure []
  | a :: t => do
    let va ← SumQuery.liftInl (.value {a})
    let rest ← queryWeightsM t
    pure ((a, va) :: rest)

/-- Look up the queried singleton weight of `a` in the table produced by `queryWeightsM`. -/
def lookupWeight [DecidableEq α] (tbl : List (α × ℝ)) (a : α) : ℝ :=
  match tbl.find? (fun p ↦ decide (p.1 = a)) with
  | some p => p.2
  | none => 0

private lemma countQueries_queryWeightsM [DecidableEq α]
    (oracle : {ι : Type} → ValueIndepQuery α ℝ ι → ι) (l : List α) :
    (queryWeightsM l).countQueries oracle = l.length := by
  induction l with
  | nil => simp [queryWeightsM]
  | cons a t ih =>
    simp only [queryWeightsM, countQueries_bind, countQueries_lift, countQueries_pure,
      add_zero, ih, List.length_cons]
    omega

private lemma lookupWeight_eval_queryWeightsM [DecidableEq α]
    (oracle : {ι : Type} → ValueIndepQuery α ℝ ι → ι) {l : List α} (hl : l.Nodup)
    {a : α} (ha : a ∈ l) :
    lookupWeight ((queryWeightsM l).eval oracle) a = oracle (.inl (.value {a})) := by
  induction l with
  | nil => cases ha
  | cons b t ih =>
    obtain ⟨hb_not, ht_nodup⟩ := List.nodup_cons.mp hl
    simp only [queryWeightsM, eval_bind, eval_lift, eval_pure, lookupWeight, List.find?_cons]
    rcases List.mem_cons.mp ha with rfl | hat
    · simp
    · have hne : b ≠ a := fun h ↦ hb_not (h ▸ hat)
      simp only [hne, decide_false]
      exact ih ht_nodup hat

/-- Lift an `IndepQuery α` program into `ValueIndepQuery α ℝ` via the right summand. -/
def liftIndepQuery {β : Type} (p : FreeM (IndepQuery α) β) : FreeM (ValueIndepQuery α ℝ) β :=
  p.liftM fun q ↦ SumQuery.liftInr q

private lemma eval_liftIndepQuery {β : Type}
    (oracle : {ι : Type} → ValueIndepQuery α ℝ ι → ι) (p : FreeM (IndepQuery α) β) :
    (liftIndepQuery p).eval oracle = p.eval (fun q ↦ oracle (.inr q)) := by
  simp [liftIndepQuery, eval_liftM]

private lemma countQueries_liftIndepQuery {β : Type}
    (oracle : {ι : Type} → ValueIndepQuery α ℝ ι → ι) (p : FreeM (IndepQuery α) β) :
    (liftIndepQuery p).countQueries oracle = p.countQueries (fun q ↦ oracle (.inr q)) := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    change (liftIndepQuery (FreeM.lift op >>= cont)).countQueries oracle =
      (FreeM.lift op >>= cont).countQueries (fun q ↦ oracle (.inr q))
    simp only [liftIndepQuery, liftM_lift_bind, countQueries_bind, countQueries_lift, eval_lift]
    exact congrArg (1 + ·) (ih (oracle (.inr op)))

/-- Phase 4: brute-force loop over candidate subsets `cands`, returning the independent subset
maximizing the queried objective value (starting from `(best, bestVal)`). -/
noncomputable def bestIndepLoopM :
    List (Finset α) → Finset α → ℝ → FreeM (ValueIndepQuery α ℝ) (Finset α × ℝ)
  | [], best, bestVal => pure (best, bestVal)
  | S :: rest, best, bestVal => do
    let ok ← SumQuery.liftInr (.indep S)
    if ok then
      let val ← SumQuery.liftInl (.value S)
      if bestVal < val then
        bestIndepLoopM rest S val
      else
        bestIndepLoopM rest best bestVal
    else
      bestIndepLoopM rest best bestVal

private lemma countQueries_bestIndepLoopM_le
    (oracle : {ι : Type} → ValueIndepQuery α ℝ ι → ι)
    (cands : List (Finset α)) (best : Finset α) (bestVal : ℝ) :
    (bestIndepLoopM cands best bestVal).countQueries oracle ≤ 2 * cands.length := by
  induction cands generalizing best bestVal with
  | nil => simp [bestIndepLoopM]
  | cons S rest ih =>
    simp only [bestIndepLoopM, countQueries_bind, countQueries_lift, eval_lift, List.length_cons]
    by_cases hS : oracle (.inr (.indep S)) = true
    · simp only [hS, ↓reduceIte, countQueries_bind, countQueries_lift, eval_lift]
      by_cases hlt : bestVal < oracle (.inl (.value S))
      · simp only [hlt, ↓reduceIte]
        have := ih S (oracle (.inl (.value S)))
        omega
      · simp only [hlt, ↓reduceIte]
        have := ih best bestVal
        omega
    · simp only [hS, Bool.false_eq_true, ↓reduceIte]
      have := ih best bestVal
      omega

private lemma eval_bestIndepLoopM_spec
    (oracle : {ι : Type} → ValueIndepQuery α ℝ ι → ι)
    (cands : List (Finset α)) (best : Finset α) (bestVal : ℝ)
    (hbest_ind : oracle (.inr (.indep best)) = true)
    (hbest_val : oracle (.inl (.value best)) = bestVal) :
    let res := (bestIndepLoopM cands best bestVal).eval oracle
    oracle (.inr (.indep res.1)) = true ∧
      oracle (.inl (.value res.1)) = res.2 ∧
      bestVal ≤ res.2 ∧
      ∀ S ∈ cands, oracle (.inr (.indep S)) = true → oracle (.inl (.value S)) ≤ res.2 := by
  induction cands generalizing best bestVal with
  | nil =>
    simp [bestIndepLoopM, hbest_ind, hbest_val]
  | cons S rest ih =>
    simp only [bestIndepLoopM, eval_bind, eval_lift]
    by_cases hS : oracle (.inr (.indep S)) = true
    · simp only [hS, ↓reduceIte, eval_bind, eval_lift]
      by_cases hlt : bestVal < oracle (.inl (.value S))
      · simp only [hlt, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4⟩ := ih S (oracle (.inl (.value S))) hS rfl
        refine ⟨h1, h2, hlt.le.trans h3, fun T hT hTind ↦ ?_⟩
        rcases List.mem_cons.mp hT with rfl | hTrest
        · exact h3
        · exact h4 T hTrest hTind
      · simp only [hlt, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4⟩ := ih best bestVal hbest_ind hbest_val
        refine ⟨h1, h2, h3, fun T hT hTind ↦ ?_⟩
        rcases List.mem_cons.mp hT with rfl | hTrest
        · exact (not_lt.mp hlt).trans h3
        · exact h4 T hTrest hTind
    · simp only [hS]
      obtain ⟨h1, h2, h3, h4⟩ := ih best bestVal hbest_ind hbest_val
      refine ⟨h1, h2, h3, fun T hT hTind ↦ ?_⟩
      rcases List.mem_cons.mp hT with rfl | hTrest
      · exact absurd hTind hS
      · exact h4 T hTrest hTind

/-- Kernel-extraction + brute-force enumeration algorithm for a given copy count `ρ`
(`main.tex:188-192`). Given ground list `xs`:
1. Queries singleton weights `w(v) = f({v})` for `v ∈ V0 = xs.eraseDups`.
2. Finds a basis `B0` of `M` via `Cslib.Query.matroidGreedySelect` to read `k = M.rank`.
3. If `k = 0`, returns `∅`; otherwise extracts a maximum-weight basis `V'` of `ρM` via
   `Cslib.Query.matroidGreedyMaxBasis` using the matroid-intersection union oracle.
4. Brute-force enumerates all subsets of `V'` of size at most `k` and returns the best independent
   subset. -/
noncomputable def kernelEnumAlg [DecidableEq α] (ρ : ℕ) (xs : List α) :
    FreeM (ValueIndepQuery α ℝ) (Finset α) := do
  let V0 := xs.eraseDups
  let tbl ← queryWeightsM V0
  let B0 ← liftIndepQuery (matroidGreedySelect V0)
  let k := B0.card
  if k = 0 then
    pure ∅
  else
    let V' ← liftIndepQuery
      ((matroidGreedyMaxBasis (lookupWeight tbl) V0).liftM (matroidUnionIndepHandler ρ V0))
    let V'list := V0.filter (· ∈ V')
    let cands := sublistsOfLengthLe k V'list
    let v0 ← SumQuery.liftInl (.value ∅)
    let res ← bestIndepLoopM cands ∅ v0
    pure res.1

/-- **Deterministic FPT-AS for Matroid-Constrained Maximum Coverage** (`cor:fpt-as`,
`main.tex:188-192`): given frequency bound `μ`, accuracy `ε : ℚ`, and ground-set list `xs`:
- if `1 ≤ ε` or `μ = 0`, returns `∅` in `0` queries;
- if `μ = 1`, queries singleton weights and runs greedy on `M` in `≤ 2 * |V|` queries;
- otherwise sets `ρ = ⌈(μ - 1) / ε⌉₊` and runs `kernelEnumAlg ρ xs`. -/
noncomputable def fptasMaxCoverage [DecidableEq α] (μ : ℕ) (ε : ℚ) (xs : List α) :
    FreeM (ValueIndepQuery α ℝ) (Finset α) :=
  if 1 ≤ ε ∨ μ = 0 then
    pure ∅
  else if μ = 1 then do
    let V0 := xs.eraseDups
    let tbl ← queryWeightsM V0
    liftIndepQuery (matroidGreedyMaxBasis (lookupWeight tbl) V0)
  else
    let ρ : ℕ := Nat.ceil (((μ - 1 : ℕ) : ℚ) / ε)
    kernelEnumAlg ρ xs

/-- Correctness of `kernelEnumAlg ρ xs`: returns a `(1 - (μ - 1) / ρ)`-approximate solution. -/
theorem eval_kernelEnumAlg_isApproxCoverageSol [DecidableEq α] {U : Type*} [DecidableEq U]
    (M : Matroid α) [M.Finite] (cover : α → Finset U) {w : U → ℝ} (hw : ∀ u, 0 ≤ w u)
    {μ ρ : ℕ} (hρ : 0 < ρ)
    (hfreq : HasBoundedFrequency M.ground_finite.toFinset cover μ)
    {xs : List α} (hxs : {x | x ∈ xs} = M.E)
    {indepOracle : {ι : Type} → IndepQuery α ι → ι}
    (hM : IndepQuery.ImplementsMatroid indepOracle M) :
    let oracle : {ι : Type} → ValueIndepQuery α ℝ ι → ι :=
      SumQuery.combine (ValueQuery.oracleOf (coverageVal cover w)) indepOracle
    IsApproxCoverageSol M cover w (1 - ((μ : ℝ) - 1) / (ρ : ℝ))
      ((kernelEnumAlg ρ xs).eval oracle) := by
  intro oracle
  let V0 : List α := xs.eraseDups
  have hV0_nodup : V0.Nodup := List.nodup_eraseDups xs
  have hV0_set : {x | x ∈ V0} = M.E := by
    ext x
    simp [V0, ← hxs]
  have horacle_r :
      (fun {ι : Type} (q : IndepQuery α ι) ↦ oracle (.inr q)) =
        (fun {ι : Type} (q : IndepQuery α ι) ↦ indepOracle q) := rfl
  let tbl := (queryWeightsM V0).eval oracle
  let B0 := (matroidGreedySelect V0).eval indepOracle
  have hB0_basis' : M.IsBasis' (B0 : Set α) M.E := by
    rw [← hV0_set]
    exact eval_matroidGreedySelect_isBasis' hM V0
  have hB0_base : M.IsBase (B0 : Set α) := by
    rwa [Matroid.isBasis'_iff_isBasis (Set.Subset.refl M.E), Matroid.isBasis_ground_iff]
      at hB0_basis'
  have hB0_card : B0.card = M.rank := by
    rw [← hB0_base.ncard_eq_rank, Set.ncard_coe_finset]
  simp only [kernelEnumAlg, eval_bind, eval_liftIndepQuery, horacle_r]
  change IsApproxCoverageSol M cover w _
    (FreeM.eval oracle (if B0.card = 0 then pure ∅ else _))
  by_cases hk0 : B0.card = 0
  · simp only [hk0, ↓reduceIte, eval_pure]
    rw [isApproxCoverageSol_iff]
    refine ⟨by simp, fun O hO ↦ ?_⟩
    have hO_card0 : O.card = 0 := by
      have h1 : (O : Set α).ncard ≤ M.rank := by
        rw [← hO.rk_eq_ncard]
        exact M.rk_le_rank _
      rw [Set.ncard_coe_finset, ← hB0_card, hk0] at h1
      omega
    have hO_empty : O = ∅ := Finset.card_eq_zero.mp hO_card0
    subst hO_empty
    simp
  · simp only [hk0, ↓reduceIte, eval_bind, eval_liftIndepQuery, eval_liftM, eval_lift, eval_pure,
      horacle_r]
    let unionOracle : {ι : Type} → IndepQuery α ι → ι :=
      fun q ↦ (matroidUnionIndepHandler ρ V0 q).eval indepOracle
    have hunion_impl : IndepQuery.ImplementsMatroid unionOracle (matroidUnionPow M ρ) :=
      implementsMatroid_matroidUnionIndepHandler hM hV0_set
    let V' : Finset α := (matroidGreedyMaxBasis (lookupWeight tbl) V0).eval unionOracle
    have hV'_basis' : (matroidUnionPow M ρ).IsBasis' (V' : Set α) {x | x ∈ V0} :=
      eval_matroidGreedyMaxBasis_isBasis' hunion_impl (lookupWeight tbl) V0
    have hV'_ind : (matroidUnionPow M ρ).Indep (V' : Set α) := hV'_basis'.indep
    have hwt_eq : ∀ v ∈ V0, lookupWeight tbl v = weightedDegree cover w v := by
      intro v hv
      have h := lookupWeight_eval_queryWeightsM oracle hV0_nodup hv
      simpa [tbl, oracle, SumQuery.combine_inl, ValueQuery.oracleOf_value,
        coverageVal_singleton] using h
    have hV'_max : IsMaxWeightIndep (matroidUnionPow M ρ) (weightedDegree cover w) V' := by
      rw [isMaxWeightIndep_iff]
      refine ⟨hV'_ind, fun I hI ↦ ?_⟩
      have hIsub : (I : Set α) ⊆ {x | x ∈ V0} := by
        rw [hV0_set, ← matroidUnionPow_ground M ρ]
        exact hI.subset_ground
      have hnonneg : ∀ x ∈ V0, 0 ≤ lookupWeight tbl x := fun x hx ↦ by
        rw [hwt_eq x hx]
        exact weightedDegree_nonneg cover hw x
      have hle := sum_le_eval_matroidGreedyMaxBasis_of_indep hunion_impl (lookupWeight tbl) V0
        hnonneg hI hIsub
      have hsum_I : ∑ x ∈ I, lookupWeight tbl x = ∑ x ∈ I, weightedDegree cover w x :=
        Finset.sum_congr rfl fun x hx ↦ hwt_eq x (hIsub hx)
      have hV'sub : (V' : Set α) ⊆ {x | x ∈ V0} := by
        rw [hV0_set, ← matroidUnionPow_ground M ρ]
        exact hV'_ind.subset_ground
      have hsum_V' : ∑ x ∈ V', lookupWeight tbl x = ∑ x ∈ V', weightedDegree cover w x :=
        Finset.sum_congr rfl fun x hx ↦ hwt_eq x (hV'sub hx)
      rwa [hsum_I, hsum_V'] at hle
    obtain ⟨Sstar, hSstar_sub, hSstar_approx⟩ :=
      maxWeightIndep_union_contains_approx M cover hw hρ hfreq hV'_max
    obtain ⟨hSstar_ind, hSstar_opt⟩ := isApproxCoverageSol_iff.mp hSstar_approx
    let V'list : List α := V0.filter (· ∈ V')
    have hV'list_nodup : V'list.Nodup := hV0_nodup.filter _
    have hV'list_toFinset : V'list.toFinset = V' := by
      ext x
      simp only [V'list, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
        and_iff_right_iff_imp]
      intro hxV'
      have hxE : x ∈ M.E := by
        have := hV'_ind.subset_ground (Finset.mem_coe.mpr hxV')
        rwa [matroidUnionPow_ground] at this
      change x ∈ {y | y ∈ V0}
      rwa [hV0_set]
    have hSstar_card : Sstar.card ≤ B0.card := by
      rw [hB0_card, ← Set.ncard_coe_finset, ← hSstar_ind.rk_eq_ncard]
      exact M.rk_le_rank _
    have hSstar_mem : Sstar ∈ sublistsOfLengthLe B0.card V'list :=
      (mem_sublistsOfLengthLe_iff hV'list_nodup).mpr ⟨hV'list_toFinset ▸ hSstar_sub, hSstar_card⟩
    have hempty_ind : oracle (.inr (.indep (∅ : Finset α))) = true :=
      (hM ∅).mpr (by simp)
    obtain ⟨hres_ind, hres_val, _, hres_max⟩ := eval_bestIndepLoopM_spec oracle
      (sublistsOfLengthLe B0.card V'list) ∅ (oracle (.inl (.value ∅))) hempty_ind rfl
    rw [isApproxCoverageSol_iff]
    refine ⟨(hM _).mp hres_ind, fun O hO ↦ ?_⟩
    have hge_star := hres_max Sstar hSstar_mem ((hM Sstar).mpr hSstar_ind)
    have hres_cov : coverageVal cover w
        ((bestIndepLoopM (sublistsOfLengthLe B0.card V'list) ∅
          (oracle (.inl (.value ∅)))).eval oracle).1 =
        ((bestIndepLoopM (sublistsOfLengthLe B0.card V'list) ∅
          (oracle (.inl (.value ∅)))).eval oracle).2 := hres_val
    rw [hres_cov]
    exact (hSstar_opt O hO).trans hge_star

/-- Query-complexity upper bound for `kernelEnumAlg ρ xs` (`main.tex:188-192`). -/
theorem countQueries_kernelEnumAlg_le [DecidableEq α]
    (M : Matroid α) [M.Finite] {ρ : ℕ} (hρ : 0 < ρ)
    {xs : List α} (hxs : {x | x ∈ xs} = M.E)
    (valOracle : {ι : Type} → ValueQuery α ℝ ι → ι)
    {indepOracle : {ι : Type} → IndepQuery α ι → ι}
    (hM : IndepQuery.ImplementsMatroid indepOracle M) :
    let oracle : {ι : Type} → ValueIndepQuery α ℝ ι → ι :=
      SumQuery.combine valOracle indepOracle
    (kernelEnumAlg ρ xs).countQueries oracle ≤
      if M.rank = 0 then
        2 * xs.length
      else
        2 * xs.length + 2 * ρ ^ 2 * xs.length ^ 2 * (ρ * xs.length + 1) ^ 2 +
          1 + 2 * (3 * ρ) ^ M.rank := by
  intro oracle
  let V0 : List α := xs.eraseDups
  have hV0_len : V0.length ≤ xs.length := (List.eraseDups_sublist xs).length_le
  have hV0_nodup : V0.Nodup := List.nodup_eraseDups xs
  have hV0_set : {x | x ∈ V0} = M.E := by
    ext x
    simp [V0, ← hxs]
  have horacle_r :
      (fun {ι : Type} (q : IndepQuery α ι) ↦ oracle (.inr q)) =
        (fun {ι : Type} (q : IndepQuery α ι) ↦ indepOracle q) := rfl
  let tbl := (queryWeightsM V0).eval oracle
  let B0 := (matroidGreedySelect V0).eval indepOracle
  have hB0_basis' : M.IsBasis' (B0 : Set α) M.E := by
    rw [← hV0_set]
    exact eval_matroidGreedySelect_isBasis' hM V0
  have hB0_base : M.IsBase (B0 : Set α) := by
    rwa [Matroid.isBasis'_iff_isBasis (Set.Subset.refl M.E), Matroid.isBasis_ground_iff]
      at hB0_basis'
  have hB0_card : B0.card = M.rank := by
    rw [← hB0_base.ncard_eq_rank, Set.ncard_coe_finset]
  simp only [kernelEnumAlg, countQueries_bind, eval_liftIndepQuery,
    countQueries_liftIndepQuery, countQueries_queryWeightsM, countQueries_matroidGreedySelect,
    horacle_r]
  change V0.length + (V0.length + FreeM.countQueries oracle (if B0.card = 0 then pure ∅ else _)) ≤ _
  by_cases hk0 : M.rank = 0
  · have hB0_0 : B0.card = 0 := hB0_card.trans hk0
    simp only [hk0, hB0_0, ↓reduceIte, countQueries_pure]
    omega
  · have hB0_ne : B0.card ≠ 0 := fun h ↦ hk0 (hB0_card.symm.trans h)
    simp only [hk0, hB0_ne, ↓reduceIte, countQueries_bind, eval_liftIndepQuery,
      countQueries_liftIndepQuery, eval_liftM, countQueries_lift, countQueries_pure, add_zero,
      horacle_r]
    let unionOracle : {ι : Type} → IndepQuery α ι → ι :=
      fun q ↦ (matroidUnionIndepHandler ρ V0 q).eval indepOracle
    have hunion_impl : IndepQuery.ImplementsMatroid unionOracle (matroidUnionPow M ρ) :=
      implementsMatroid_matroidUnionIndepHandler hM hV0_set
    let V' : Finset α := (matroidGreedyMaxBasis (lookupWeight tbl) V0).eval unionOracle
    have hV'_ind : (matroidUnionPow M ρ).Indep (V' : Set α) :=
      (eval_matroidGreedyMaxBasis_isBasis' hunion_impl (lookupWeight tbl) V0).indep
    have hV'_card : V'.card ≤ ρ * M.rank := by
      rw [← Set.ncard_coe_finset]
      exact matroidUnionPow_indep_ncard_le M hV'_ind
    -- Bound Phase 3 (matroid greedy on ρM via matroid intersection).
    have hphase3 :
        ((matroidGreedyMaxBasis (lookupWeight tbl) V0).liftM
          (matroidUnionIndepHandler ρ V0)).countQueries indepOracle ≤
        2 * ρ ^ 2 * xs.length ^ 2 * (ρ * xs.length + 1) ^ 2 := by
      change ((matroidGreedyMaxBasis (lookupWeight tbl) V0).liftM
        (matroidUnionIndepHandler ρ V0)).cost indepOracle (fun _ ↦ 1) ≤ _
      rw [cost_liftM]
      have hstep_le : ∀ {ι : Type} (q : IndepQuery α ι),
          (matroidUnionIndepHandler ρ V0 q).countQueries indepOracle ≤
            2 * ρ ^ 2 * V0.length * (ρ * V0.length + 1) ^ 2 := by
        intro ι q
        cases q with
        | indep S => exact countQueries_matroidUnionIndepM_le ρ V0 S indepOracle
      have h1 := freeM_cost_le_mul_countQueries unionOracle
        (fun q ↦ (matroidUnionIndepHandler ρ V0 q).cost indepOracle (fun _ ↦ 1))
        (2 * ρ ^ 2 * V0.length * (ρ * V0.length + 1) ^ 2)
        hstep_le (matroidGreedyMaxBasis (lookupWeight tbl) V0)
      rw [countQueries_matroidGreedyMaxBasis] at h1
      calc (matroidGreedyMaxBasis (lookupWeight tbl) V0).cost unionOracle
            (fun q ↦ (matroidUnionIndepHandler ρ V0 q).cost indepOracle (fun _ ↦ 1))
          ≤ 2 * ρ ^ 2 * V0.length * (ρ * V0.length + 1) ^ 2 * V0.length := h1
        _ = 2 * ρ ^ 2 * V0.length ^ 2 * (ρ * V0.length + 1) ^ 2 := by ring
        _ ≤ 2 * ρ ^ 2 * xs.length ^ 2 * (ρ * xs.length + 1) ^ 2 := by gcongr
    -- Bound Phase 4 (brute-force enumeration on V').
    let V'list : List α := V0.filter (· ∈ V')
    have hV'list_len : V'list.length ≤ ρ * M.rank := by
      have hnodup : V'list.Nodup := hV0_nodup.filter _
      have hsub : V'list.toFinset ⊆ V' := by
        intro x hx
        exact (List.mem_filter.mp (List.mem_toFinset.mp hx)).2 |> of_decide_eq_true
      calc V'list.length = V'list.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
        _ ≤ V'.card := Finset.card_le_card hsub
        _ ≤ ρ * M.rank := hV'_card
    have hphase4 :
        (bestIndepLoopM (sublistsOfLengthLe B0.card V'list) ∅
          (oracle (.inl (.value ∅)))).countQueries oracle ≤ 2 * (3 * ρ) ^ M.rank := by
      have h1 := countQueries_bestIndepLoopM_le oracle
        (sublistsOfLengthLe B0.card V'list) ∅ (oracle (.inl (.value ∅)))
      have hlen : (sublistsOfLengthLe B0.card V'list).length ≤ (3 * ρ) ^ M.rank := by
        rw [length_sublistsOfLengthLe, hB0_card]
        exact sum_choose_le_three_mul_pow hρ hV'list_len
      exact h1.trans (Nat.mul_le_mul_left 2 hlen)
    calc V0.length + (V0.length +
          (((matroidGreedyMaxBasis (lookupWeight tbl) V0).liftM
              (matroidUnionIndepHandler ρ V0)).countQueries indepOracle +
            (1 + (bestIndepLoopM (sublistsOfLengthLe B0.card V'list) ∅
              (oracle (.inl (.value ∅)))).countQueries oracle)))
        ≤ xs.length + (xs.length +
            (2 * ρ ^ 2 * xs.length ^ 2 * (ρ * xs.length + 1) ^ 2 +
              (1 + 2 * (3 * ρ) ^ M.rank))) := by gcongr
      _ = 2 * xs.length + 2 * ρ ^ 2 * xs.length ^ 2 * (ρ * xs.length + 1) ^ 2 +
            1 + 2 * (3 * ρ) ^ M.rank := by ring

/-- **Corollary 1 (`cor:fpt-as`, `main.tex:190-192`), Approximation Guarantee**: for any finite
matroid `M`, nonnegative coverage function of frequency `≤ μ`, and `ε > 0`,
`fptasMaxCoverage μ ε xs` evaluates to a `(1 - ε)`-approximate solution of the matroid-constrained
maximum coverage problem. -/
theorem eval_fptasMaxCoverage_isApproxCoverageSol [DecidableEq α] {U : Type*} [DecidableEq U]
    (M : Matroid α) [M.Finite] (cover : α → Finset U) {w : U → ℝ} (hw : ∀ u, 0 ≤ w u)
    {μ : ℕ} (hfreq : HasBoundedFrequency M.ground_finite.toFinset cover μ)
    {ε : ℚ} (hε : 0 < ε)
    {xs : List α} (hxs : {x | x ∈ xs} = M.E)
    {indepOracle : {ι : Type} → IndepQuery α ι → ι}
    (hM : IndepQuery.ImplementsMatroid indepOracle M) :
    let oracle : {ι : Type} → ValueIndepQuery α ℝ ι → ι :=
      SumQuery.combine (ValueQuery.oracleOf (coverageVal cover w)) indepOracle
    IsApproxCoverageSol M cover w (1 - (ε : ℝ)) ((fptasMaxCoverage μ ε xs).eval oracle) := by
  intro oracle
  unfold fptasMaxCoverage
  by_cases htriv : 1 ≤ ε ∨ μ = 0
  · simp only [htriv, ↓reduceIte, eval_pure, isApproxCoverageSol_iff]
    refine ⟨by simp, fun O hO ↦ ?_⟩
    rcases htriv with hε1 | hμ0
    · have h1 : (1 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε1
      have h0 : 0 ≤ coverageVal cover w O := coverageVal_nonneg cover hw O
      have hle : (1 - (ε : ℝ)) * coverageVal cover w O ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) h0
      exact hle.trans (coverageVal_nonneg cover hw ∅)
    · have hOcov0 : coverageVal cover w O = 0 := by
        rw [coverageVal_eq_sum]
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        obtain ⟨v, hvO, huv⟩ := Finset.mem_biUnion.mp hu
        have hvE : v ∈ M.ground_finite.toFinset :=
          M.ground_finite.mem_toFinset.mpr (hO.subset_ground (Finset.mem_coe.mpr hvO))
        have hcard := (hasBoundedFrequency_iff _ _ _).mp hfreq u
        rw [hμ0] at hcard
        have hpos : 0 < (M.ground_finite.toFinset.filter fun v ↦ u ∈ cover v).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvE, huv⟩⟩
        omega
      rw [hOcov0, mul_zero]
      exact coverageVal_nonneg cover hw ∅
  · push Not at htriv
    obtain ⟨hεlt1, hμne0⟩ := htriv
    simp only [not_or.mpr ⟨not_le.mpr hεlt1, hμne0⟩, ↓reduceIte]
    by_cases hμ1 : μ = 1
    · have horacle_r :
          (fun {ι : Type} (q : IndepQuery α ι) ↦ oracle (.inr q)) =
            (fun {ι : Type} (q : IndepQuery α ι) ↦ indepOracle q) := rfl
      simp only [hμ1, ↓reduceIte, eval_bind, eval_liftIndepQuery, horacle_r]
      let V0 : List α := xs.eraseDups
      have hV0_nodup : V0.Nodup := List.nodup_eraseDups xs
      have hV0_set : {x | x ∈ V0} = M.E := by
        ext x; simp [V0, ← hxs]
      let tbl := (queryWeightsM V0).eval oracle
      have hwt_eq : ∀ v ∈ V0, lookupWeight tbl v = weightedDegree cover w v := fun v hv ↦ by
        have h := lookupWeight_eval_queryWeightsM oracle hV0_nodup hv
        simpa [tbl, oracle, SumQuery.combine_inl, ValueQuery.oracleOf_value,
          coverageVal_singleton] using h
      have hcov_modular : ∀ S : Finset α, (S : Set α) ⊆ M.E →
          coverageVal cover w S = ∑ v ∈ S, weightedDegree cover w v := by
        intro S hSE
        have hdisj : Set.PairwiseDisjoint (S : Set α) cover := by
          intro v₁ hv₁ v₂ hv₂ hne
          change Disjoint (cover v₁) (cover v₂)
          rw [Finset.disjoint_left]
          intro u hu₁ hu₂
          have h1 : v₁ ∈ M.ground_finite.toFinset.filter fun v ↦ u ∈ cover v :=
            Finset.mem_filter.mpr ⟨M.ground_finite.mem_toFinset.mpr (hSE hv₁), hu₁⟩
          have h2 : v₂ ∈ M.ground_finite.toFinset.filter fun v ↦ u ∈ cover v :=
            Finset.mem_filter.mpr ⟨M.ground_finite.mem_toFinset.mpr (hSE hv₂), hu₂⟩
          have hcard2 : 2 ≤ (M.ground_finite.toFinset.filter fun v ↦ u ∈ cover v).card := by
            have hsub : ({v₁, v₂} : Finset α) ⊆
                M.ground_finite.toFinset.filter fun v ↦ u ∈ cover v :=
              Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2)
            have := Finset.card_le_card hsub
            rwa [Finset.card_pair hne] at this
          have hcard1 := (hasBoundedFrequency_iff _ _ _).mp hfreq u
          omega
        simp only [coverageVal_eq_sum, weightedDegree_eq_sum]
        exact Finset.sum_biUnion hdisj
      have hB_basis' :
          M.IsBasis' (((matroidGreedyMaxBasis (lookupWeight tbl) V0).eval indepOracle : Finset α) :
            Set α) {x | x ∈ V0} :=
        eval_matroidGreedyMaxBasis_isBasis' hM (lookupWeight tbl) V0
      have hB_ind : M.Indep (((matroidGreedyMaxBasis (lookupWeight tbl) V0).eval indepOracle :
          Finset α) : Set α) := hB_basis'.indep
      rw [isApproxCoverageSol_iff]
      refine ⟨hB_ind, fun O hO ↦ ?_⟩
      have hOsub : (O : Set α) ⊆ {x | x ∈ V0} := hV0_set.symm ▸ hO.subset_ground
      have hBsub : (((matroidGreedyMaxBasis (lookupWeight tbl) V0).eval indepOracle : Finset α) :
          Set α) ⊆ {x | x ∈ V0} := hV0_set.symm ▸ hB_ind.subset_ground
      have hnonneg : ∀ x ∈ V0, 0 ≤ lookupWeight tbl x := fun x hx ↦ by
        rw [hwt_eq x hx]
        exact weightedDegree_nonneg cover hw x
      have hopt := sum_le_eval_matroidGreedyMaxBasis_of_indep hM (lookupWeight tbl) V0 hnonneg
        hO hOsub
      have hsum_O : ∑ x ∈ O, lookupWeight tbl x = ∑ x ∈ O, weightedDegree cover w x :=
        Finset.sum_congr rfl fun x hx ↦ hwt_eq x (hOsub hx)
      have hsum_B :
          ∑ x ∈ (matroidGreedyMaxBasis (lookupWeight tbl) V0).eval indepOracle,
            lookupWeight tbl x =
          ∑ x ∈ (matroidGreedyMaxBasis (lookupWeight tbl) V0).eval indepOracle,
            weightedDegree cover w x :=
        Finset.sum_congr rfl fun x hx ↦ hwt_eq x (hBsub hx)
      rw [hsum_O, hsum_B] at hopt
      rw [hcov_modular O hO.subset_ground, hcov_modular _ hB_ind.subset_ground]
      have hεposR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      have hO0 : 0 ≤ ∑ v ∈ O, weightedDegree cover w v :=
        Finset.sum_nonneg fun v _ ↦ weightedDegree_nonneg cover hw v
      nlinarith
    · simp only [hμ1, ↓reduceIte]
      have hμ2 : 2 ≤ μ := by omega
      let ρ : ℕ := Nat.ceil (((μ - 1 : ℕ) : ℚ) / ε)
      have hρpos : 0 < ρ := by
        have hqpos : (0 : ℚ) < ((μ - 1 : ℕ) : ℚ) / ε := by
          have : (0 : ℚ) < ((μ - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < μ - 1 by omega)
          exact div_pos this hε
        exact Nat.ceil_pos.mpr hqpos
      have happrox := eval_kernelEnumAlg_isApproxCoverageSol M cover hw hρpos hfreq hxs hM
      obtain ⟨hSind, hSopt⟩ := isApproxCoverageSol_iff.mp happrox
      rw [isApproxCoverageSol_iff]
      refine ⟨hSind, fun O hO ↦ ?_⟩
      have hratio_le : (1 - (ε : ℝ)) ≤ 1 - ((μ : ℝ) - 1) / (ρ : ℝ) := by
        have hceil : ((μ - 1 : ℕ) : ℚ) / ε ≤ (ρ : ℚ) := Nat.le_ceil _
        have hceilR : ((μ : ℝ) - 1) / (ε : ℝ) ≤ (ρ : ℝ) := by
          have hcast : (((μ - 1 : ℕ) : ℚ) / ε : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hceil
          have hsub : ((μ - 1 : ℕ) : ℝ) = (μ : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          simpa [Rat.cast_div, Rat.cast_natCast, hsub] using hcast
        have hρposR : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρpos
        have hεposR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
        have hdiv : ((μ : ℝ) - 1) / (ρ : ℝ) ≤ (ε : ℝ) := by
          rw [div_le_iff₀ hρposR]
          rw [div_le_iff₀ hεposR] at hceilR
          linarith
        linarith
      exact (mul_le_mul_of_nonneg_right hratio_le (coverageVal_nonneg cover hw O)).trans
        (hSopt O hO)

/-- **Corollary 1 (`cor:fpt-as`, `main.tex:190-192`), Query Complexity**: for any `μ ≥ 1`,
`0 < ε ≤ 1`, finite matroid `M` of rank `k = M.rank`, and ground-set enumeration `xs`,
`fptasMaxCoverage μ ε xs` makes at most `7 * (μ / ε) ^ (4 * M.rank) * (xs.length + 1) ^ 4`
oracle queries — i.e., `(μ / ε) ^ O(k) * |V| ^ O(1)`. -/
theorem countQueries_fptasMaxCoverage_le [DecidableEq α]
    (M : Matroid α) [M.Finite] {μ : ℕ} (hμ : 1 ≤ μ)
    {ε : ℚ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {xs : List α} (hxs : {x | x ∈ xs} = M.E)
    (valOracle : {ι : Type} → ValueQuery α ℝ ι → ι)
    {indepOracle : {ι : Type} → IndepQuery α ι → ι}
    (hM : IndepQuery.ImplementsMatroid indepOracle M) :
    let oracle : {ι : Type} → ValueIndepQuery α ℝ ι → ι :=
      SumQuery.combine valOracle indepOracle
    ((fptasMaxCoverage μ ε xs).countQueries oracle : ℝ) ≤
      7 * ((μ : ℝ) / (ε : ℝ)) ^ (4 * M.rank) * ((xs.length : ℝ) + 1) ^ 4 := by
  intro oracle
  have hεposR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hεle1R : (ε : ℝ) ≤ 1 := by exact_mod_cast hε1
  have hμge1R : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hratio_ge1 : (1 : ℝ) ≤ (μ : ℝ) / (ε : ℝ) := by
    rw [le_div_iff₀ hεposR]
    linarith
  have hpow_ge1 : (1 : ℝ) ≤ ((μ : ℝ) / (ε : ℝ)) ^ (4 * M.rank) := one_le_pow₀ hratio_ge1
  have hn1_ge1 : (1 : ℝ) ≤ (xs.length : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (xs.length : ℝ) := Nat.cast_nonneg _
    linarith
  unfold fptasMaxCoverage
  by_cases htriv : 1 ≤ ε ∨ μ = 0
  · simp only [htriv, ↓reduceIte, countQueries_pure, Nat.cast_zero]
    positivity
  · push Not at htriv
    obtain ⟨hεlt1, hμne0⟩ := htriv
    simp only [not_or.mpr ⟨not_le.mpr hεlt1, hμne0⟩, ↓reduceIte]
    by_cases hμ1 : μ = 1
    · simp only [hμ1, ↓reduceIte, countQueries_bind, countQueries_queryWeightsM,
        countQueries_liftIndepQuery, countQueries_matroidGreedyMaxBasis]
      have hV0_len : xs.eraseDups.length ≤ xs.length := (List.eraseDups_sublist xs).length_le
      have hq : (xs.eraseDups.length + xs.eraseDups.length : ℝ) ≤ 2 * (xs.length : ℝ) := by
        have : (xs.eraseDups.length : ℝ) ≤ (xs.length : ℝ) := by exact_mod_cast hV0_len
        linarith
      have h2n : 2 * (xs.length : ℝ) ≤ 7 * ((xs.length : ℝ) + 1) ^ 4 := by
        have h1 : (xs.length : ℝ) ≤ ((xs.length : ℝ) + 1) ^ 4 := by
          calc (xs.length : ℝ) ≤ (xs.length : ℝ) + 1 := by linarith
            _ = ((xs.length : ℝ) + 1) ^ 1 := (pow_one _).symm
            _ ≤ ((xs.length : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hn1_ge1 (by omega)
        linarith
      have hpush : (7 * ((xs.length : ℝ) + 1) ^ 4) ≤
          7 * ((1 : ℕ) / (ε : ℝ)) ^ (4 * M.rank) * ((xs.length : ℝ) + 1) ^ 4 := by
        have hp : (1 : ℝ) ≤ ((1 : ℕ) / (ε : ℝ)) ^ (4 * M.rank) := by
          simpa [hμ1] using hpow_ge1
        have h7 : (0 : ℝ) ≤ 7 * ((xs.length : ℝ) + 1) ^ 4 := by positivity
        nlinarith
      have hcast : ((xs.eraseDups.length + xs.eraseDups.length : ℕ) : ℝ) =
          (xs.eraseDups.length : ℝ) + (xs.eraseDups.length : ℝ) := Nat.cast_add _ _
      rw [hcast]
      simpa [hμ1] using hq.trans (h2n.trans hpush)
    · simp only [hμ1, ↓reduceIte]
      have hμ2 : 2 ≤ μ := by omega
      let ρ : ℕ := Nat.ceil (((μ - 1 : ℕ) : ℚ) / ε)
      have hρpos : 0 < ρ := by
        have hqpos : (0 : ℚ) < ((μ - 1 : ℕ) : ℚ) / ε :=
          div_pos (by exact_mod_cast (show 0 < μ - 1 by omega)) hε
        exact Nat.ceil_pos.mpr hqpos
      have hker := countQueries_kernelEnumAlg_le M hρpos hxs valOracle hM
      by_cases hk0 : M.rank = 0
      · simp only [hk0, ↓reduceIte] at hker
        have hkerR : ((kernelEnumAlg ρ xs).countQueries oracle : ℝ) ≤ 2 * (xs.length : ℝ) := by
          exact_mod_cast hker
        have h2n : 2 * (xs.length : ℝ) ≤ 7 * ((xs.length : ℝ) + 1) ^ 4 := by
          have h1 : (xs.length : ℝ) ≤ ((xs.length : ℝ) + 1) ^ 4 := by
            calc (xs.length : ℝ) ≤ (xs.length : ℝ) + 1 := by linarith
              _ = ((xs.length : ℝ) + 1) ^ 1 := (pow_one _).symm
              _ ≤ ((xs.length : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hn1_ge1 (by omega)
          linarith
        simpa [hk0] using hkerR.trans h2n
      · simp only [hk0, ↓reduceIte] at hker
        have hk1 : 1 ≤ M.rank := Nat.pos_of_ne_zero hk0
        have hkerR : ((kernelEnumAlg ρ xs).countQueries oracle : ℝ) ≤
            2 * (xs.length : ℝ) +
              2 * (ρ : ℝ) ^ 2 * (xs.length : ℝ) ^ 2 * ((ρ : ℝ) * (xs.length : ℝ) + 1) ^ 2 +
              1 + 2 * (3 * (ρ : ℝ)) ^ M.rank := by
          exact_mod_cast hker
        -- Key ratio bounds: for μ ≥ 2 and 0 < ε < 1, R := μ / ε > 2 and ρ ≤ R.
        set R : ℝ := (μ : ℝ) / (ε : ℝ)
        have hεlt1R : (ε : ℝ) < 1 := by exact_mod_cast hεlt1
        have hμge2R : (2 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ2
        have hRgt2 : 2 < R := by
          rw [lt_div_iff₀ hεposR]
          nlinarith
        have hρ_le_R : (ρ : ℝ) ≤ R := by
          have hlt : (ρ : ℚ) < ((μ - 1 : ℕ) : ℚ) / ε + 1 :=
            Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg _) hε.le)
          have hltR : (ρ : ℝ) < ((μ : ℝ) - 1) / (ε : ℝ) + 1 := by
            have h1 : (ρ : ℝ) < (((μ - 1 : ℕ) : ℚ) / ε + 1 : ℚ) := by exact_mod_cast hlt
            have hsub : ((μ - 1 : ℕ) : ℝ) = (μ : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            simpa [Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_one, hsub] using h1
          have hle : ((μ : ℝ) - 1) / (ε : ℝ) + 1 ≤ R := by
            rw [show R = (μ : ℝ) / (ε : ℝ) from rfl, div_add_one hεposR.ne',
              div_le_div_iff_of_pos_right hεposR]
            linarith
          exact hltR.le.trans hle
        have hRpos : 0 < R := by linarith
        have hRge1 : 1 ≤ R := by linarith
        have h3R_le : 3 * (ρ : ℝ) ≤ R ^ 3 := by
          have h3_le : (3 : ℝ) ≤ R ^ 2 := by nlinarith
          calc 3 * (ρ : ℝ) ≤ 3 * R := by linarith
            _ ≤ R ^ 2 * R := mul_le_mul_of_nonneg_right h3_le hRpos.le
            _ = R ^ 3 := by ring
        have hterm4 : (3 * (ρ : ℝ)) ^ M.rank ≤ R ^ (4 * M.rank) := by
          calc (3 * (ρ : ℝ)) ^ M.rank
              ≤ (R ^ 3) ^ M.rank := by gcongr
            _ = R ^ (3 * M.rank) := by rw [← pow_mul]
            _ ≤ R ^ (4 * M.rank) := pow_le_pow_right₀ hRge1 (by omega)
        have hterm3 : (ρ : ℝ) ^ 2 * (xs.length : ℝ) ^ 2 * ((ρ : ℝ) * (xs.length : ℝ) + 1) ^ 2 ≤
            R ^ (4 * M.rank) * ((xs.length : ℝ) + 1) ^ 4 := by
          have hρn : (ρ : ℝ) * (xs.length : ℝ) + 1 ≤ R * ((xs.length : ℝ) + 1) := by
            have h1 : (ρ : ℝ) * (xs.length : ℝ) ≤ R * (xs.length : ℝ) :=
              mul_le_mul_of_nonneg_right hρ_le_R (Nat.cast_nonneg _)
            linarith
          have hR4 : R ^ 4 ≤ R ^ (4 * M.rank) := pow_le_pow_right₀ hRge1 (by omega)
          have hn2 : (xs.length : ℝ) ^ 2 ≤ ((xs.length : ℝ) + 1) ^ 2 := by gcongr; linarith
          calc (ρ : ℝ) ^ 2 * (xs.length : ℝ) ^ 2 * ((ρ : ℝ) * (xs.length : ℝ) + 1) ^ 2
              ≤ R ^ 2 * ((xs.length : ℝ) + 1) ^ 2 * (R * ((xs.length : ℝ) + 1)) ^ 2 := by
                gcongr
            _ = R ^ 4 * ((xs.length : ℝ) + 1) ^ 4 := by ring
            _ ≤ R ^ (4 * M.rank) * ((xs.length : ℝ) + 1) ^ 4 := by gcongr
        have hn_le : (xs.length : ℝ) ≤ ((xs.length : ℝ) + 1) ^ 4 := by
          calc (xs.length : ℝ) ≤ (xs.length : ℝ) + 1 := by linarith
            _ = ((xs.length : ℝ) + 1) ^ 1 := (pow_one _).symm
            _ ≤ ((xs.length : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hn1_ge1 (by omega)
        have h1_le : (1 : ℝ) ≤ ((xs.length : ℝ) + 1) ^ 4 := one_le_pow₀ hn1_ge1
        have hR4k_ge1 : (1 : ℝ) ≤ R ^ (4 * M.rank) := one_le_pow₀ hRge1
        have hterm1 : (xs.length : ℝ) ≤ R ^ (4 * M.rank) * ((xs.length : ℝ) + 1) ^ 4 := by
          nlinarith
        have hterm2 : (1 : ℝ) ≤ R ^ (4 * M.rank) * ((xs.length : ℝ) + 1) ^ 4 := by
          nlinarith
        have hterm4' : (3 * (ρ : ℝ)) ^ M.rank ≤ R ^ (4 * M.rank) * ((xs.length : ℝ) + 1) ^ 4 := by
          have : 0 ≤ R ^ (4 * M.rank) := by positivity
          nlinarith
        linarith

/-- A concrete instance of the matroid-constrained maximum coverage problem with frequency bounded
by `μ` (`main.tex:165`), used to instantiate `IsFPTAS` (Definition 4). -/
structure MaxCoverageInstance (α U : Type) [DecidableEq U] (μ : ℕ) where
  /-- The underlying matroid `M` on `α`. -/
  matroid : Matroid α
  /-- Finiteness of `M`. -/
  [finite : matroid.Finite]
  /-- Coverage family associating each element `v : α` with its covered universe elements. -/
  cover : α → Finset U
  /-- Nonnegative weights on the universe `U`. -/
  weight : U → ℝ
  /-- Nonnegativity of `weight`. -/
  weight_nonneg : ∀ u, 0 ≤ weight u
  /-- Bounded-frequency hypothesis `μ` on the ground set of `matroid`. -/
  bounded_freq : HasBoundedFrequency matroid.ground_finite.toFinset cover μ
  /-- Enumeration of the ground set of `matroid`. -/
  groundList : List α
  /-- The enumeration `groundList` covers precisely `matroid.E`. -/
  groundList_eq : {x | x ∈ groundList} = matroid.E

/-- The combined value-and-independence oracle canonically associated with a `MaxCoverageInstance`.
-/
noncomputable def MaxCoverageInstance.oracle {U : Type} [DecidableEq U] {μ : ℕ}
    (inst : MaxCoverageInstance α U μ) : {ι : Type} → ValueIndepQuery α ℝ ι → ι :=
  SumQuery.combine
    (ValueQuery.oracleOf (coverageVal inst.cover inst.weight))
    (IndepQuery.matroidOracle inst.matroid)

/-- **FPT-AS Theorem (`cor:fpt-as`, `main.tex:162-165`, `main.tex:190-192`)**: for every fixed
frequency bound `μ ≥ 1`, `fptasMaxCoverage` is a Fixed-Parameter Tractable Approximation Scheme
(`IsFPTAS`, Definition 4) parameterized by the matroid rank `κ(x) = x.matroid.rank`, with query
cost bounded by `g(ε, k) * (|V| + 1) ^ 4`. -/
theorem isFPTAS_maxCoverage [DecidableEq α] {U : Type} [DecidableEq U] {μ : ℕ} (hμ : 1 ≤ μ) :
    IsFPTAS
      (I := MaxCoverageInstance α U μ)
      (S := Finset α)
      (size := fun inst ↦ inst.groundList.length)
      (κ := fun inst ↦ inst.matroid.rank)
      (Feasible := fun inst S ↦ inst.matroid.Indep (S : Set α))
      (obj := fun inst S ↦ coverageVal inst.cover inst.weight S)
      (alg := fun ε inst ↦ (fptasMaxCoverage μ ε inst.groundList).eval inst.oracle)
      (cost := fun ε inst ↦ (fptasMaxCoverage μ ε inst.groundList).countQueries inst.oracle) where
  feasible := fun {ε} hε inst ↦ by
    have := inst.finite
    exact (isApproxCoverageSol_iff.mp (eval_fptasMaxCoverage_isApproxCoverageSol inst.matroid
      inst.cover inst.weight_nonneg inst.bounded_freq hε inst.groundList_eq
      (IndepQuery.implementsMatroid_matroidOracle inst.matroid))).1
  approx := fun {ε} hε inst S hS ↦ by
    have := inst.finite
    exact (isApproxCoverageSol_iff.mp (eval_fptasMaxCoverage_isApproxCoverageSol inst.matroid
      inst.cover inst.weight_nonneg inst.bounded_freq hε inst.groundList_eq
      (IndepQuery.implementsMatroid_matroidOracle inst.matroid))).2 S hS
  time_bound := by
    refine ⟨fun ε k ↦ if 1 ≤ ε then 0 else 7 * (Nat.ceil ((μ : ℚ) / ε)) ^ (4 * k), 4, ?_⟩
    intro ε hε inst
    have := inst.finite
    by_cases hε1 : 1 ≤ ε
    · simp only [hε1, ↓reduceIte, zero_mul, fptasMaxCoverage, true_or, countQueries_pure, le_refl]
    · simp only [hε1, ↓reduceIte]
      have hle := countQueries_fptasMaxCoverage_le inst.matroid hμ hε (le_of_not_ge hε1)
        inst.groundList_eq (ValueQuery.oracleOf (coverageVal inst.cover inst.weight))
        (IndepQuery.implementsMatroid_matroidOracle inst.matroid)
      have hceil : ((μ : ℝ) / (ε : ℝ)) ≤ (Nat.ceil ((μ : ℚ) / ε) : ℝ) := by
        have hq : ((μ : ℚ) / ε) ≤ (Nat.ceil ((μ : ℚ) / ε) : ℚ) := Nat.le_ceil _
        have hR : (((μ : ℚ) / ε : ℚ) : ℝ) ≤ ((Nat.ceil ((μ : ℚ) / ε) : ℚ) : ℝ) := by
          exact_mod_cast hq
        simpa [Rat.cast_div, Rat.cast_natCast] using hR
      have hboundR : ((fptasMaxCoverage μ ε inst.groundList).countQueries inst.oracle : ℝ) ≤
          ((7 * (Nat.ceil ((μ : ℚ) / ε)) ^ (4 * inst.matroid.rank) *
            (inst.groundList.length + 1) ^ 4 : ℕ) : ℝ) := by
        calc ((fptasMaxCoverage μ ε inst.groundList).countQueries inst.oracle : ℝ)
            ≤ 7 * ((μ : ℝ) / (ε : ℝ)) ^ (4 * inst.matroid.rank) *
                ((inst.groundList.length : ℝ) + 1) ^ 4 := hle
          _ ≤ 7 * (Nat.ceil ((μ : ℚ) / ε) : ℝ) ^ (4 * inst.matroid.rank) *
                ((inst.groundList.length : ℝ) + 1) ^ 4 := by gcongr
          _ = ((7 * (Nat.ceil ((μ : ℚ) / ε)) ^ (4 * inst.matroid.rank) *
                (inst.groundList.length + 1) ^ 4 : ℕ) : ℝ) := by push_cast; ring
      exact_mod_cast hboundR

end FPTASAlgorithm

end Papers.arxiv_2308_06520
