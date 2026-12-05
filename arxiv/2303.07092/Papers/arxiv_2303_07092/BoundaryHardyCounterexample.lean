/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Murmann, Marcel Schmidt, "Harris'
   criterion and Hardy inequalites on graphs", arXiv:2303.07092,
   https://arxiv.org/abs/2303.07092v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07092.BoundaryHardy

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Boundary Hardy Counterexample (`1 < p < 2`) and Non-Vacuity Witness (`p = 2`)

Formalizes the counterexample showing that Theorem 2.6 Part 1 and Corollary 2.7 fail for
$1 < p < 2$ without an edge-ratio bound (`exists_nat_not_boundary_hardy_lt_two`), together with
a nondegenerate joint intended-domain witness for all Harris and boundary Hardy hypotheses at
`p = 2` (`exists_nondegenerate_harris_hardy_witness`) from *Harris' criterion and Hardy inequalities
on graphs* (`arXiv:2303.07092`).

## Main declarations

* `Papers.arxiv_2303_07092.exists_nat_not_boundary_hardy_lt_two` (counterexample at `p = 3 / 2`
  showing failure of the boundary square-root Hardy inequality and inclusion without an edge-ratio
  bound).
* `Papers.arxiv_2303_07092.exists_nondegenerate_harris_hardy_witness` (joint non-vacuity witness
  on `ℕ` for `p = 2` with unbounded vertex degrees, closed nonempty Cauchy boundary, superharmonic
  boundary distance `δ`, bounded adjacent ratio, positive gradient lower bound, and nonzero
  `f ∈ H_0^{1,2}(ℕ, m)`).

## Source correspondence

* Erratum witness to Theorem 2.6 and Corollary 2.7; non-vacuity check for Theorem 2.2, Theorem
  2.6, and
  Corollaries 2.3, 2.7, and 2.8.

## Formalization Notes

* `exists_nat_not_boundary_hardy_lt_two` constructs a connected, locally finite weighted path
  graph on `ℕ` at `p = 3 / 2` satisfying all hypotheses of Theorem 2.6 Part 1 and Corollary 2.7
  where the square-root boundary Hardy inequality and Sobolev inclusion fail.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology UniformSpace
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2303_07092

section NatPathHelper

private lemma deg_div_bdd_of_finite' {X : Type*} (G : WeightedGraph X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {S : Set X} (hS : S.Finite) : ∃ C : ℝ, ∀ x ∈ S, G.deg x ≤ C * m x := by
  classical
  rcases eq_empty_or_nonempty S with rfl | hne
  · exact ⟨0, fun _ hx ↦ False.elim hx⟩
  · obtain ⟨x₀, _, hx₀⟩ := hS.toFinset.exists_max_image (fun x ↦ G.deg x / m x)
      ((Set.Finite.toFinset_nonempty hS).mpr hne)
    exact ⟨G.deg x₀ / m x₀, fun x hx ↦ (div_le_iff₀ (hm x)).mp (hx₀ x (hS.mem_toFinset.mpr hx))⟩

private def natPathWeight (B : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if k = n + 1 then B n else if n = k + 1 then B k else 0

private lemma natPathWeight_nonneg (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (x y : ℕ) :
    0 ≤ natPathWeight a x y := by unfold natPathWeight; split_ifs <;> simp [ha]

private lemma natPathWeight_symm (a : ℕ → ℝ) (x y : ℕ) :
    natPathWeight a x y = natPathWeight a y x := by
  unfold natPathWeight; split_ifs <;> first | omega | rfl

private lemma natPathWeight_eq_zero (B : ℕ → ℝ) {n k : ℕ} (h1 : k ≠ n + 1) (h2 : n ≠ k + 1) :
    natPathWeight B n k = 0 := by unfold natPathWeight; split_ifs <;> first | contradiction | rfl

private def natPathGraph (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) : WeightedGraph ℕ where
  b := natPathWeight B
  b_nonneg := natPathWeight_nonneg B hB
  b_symm := natPathWeight_symm B
  b_diag := fun n ↦ by simp [natPathWeight]
  summable_b := fun n ↦ summable_of_ne_finset_zero (s := Finset.range (n + 2)) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk; exact natPathWeight_eq_zero B (by omega) (by omega)

private lemma natPathGraph_adj_iff (B : ℕ → ℝ) (hB : ∀ n, 0 < B n) (n k : ℕ) :
    (natPathGraph B (fun j ↦ (hB j).le)).Adj n k ↔ k = n + 1 ∨ n = k + 1 := by
  rw [WeightedGraph.adj_def]; change 0 < natPathWeight B n k ↔ _
  unfold natPathWeight; split_ifs <;> simp_all

private lemma natPathWeight_pos_of_adj (B : ℕ → ℝ) (hB : ∀ n, 0 < B n) (a : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) {x y : ℕ} (hxy : (natPathGraph B (fun j ↦ (hB j).le)).Adj x y) :
    0 < natPathWeight a x y := by
  rw [natPathGraph_adj_iff B hB] at hxy; rcases hxy with rfl | rfl
  · simp [natPathWeight, ha x]
  · unfold natPathWeight; split_ifs <;> first | omega | exact ha y

private lemma natPathGraph_isConnected (B : ℕ → ℝ) (hB : ∀ n, 0 < B n) :
    (natPathGraph B (fun j ↦ (hB j).le)).IsConnected :=
  { preconnected := fun x y ↦ by
      have h0 : ∀ n : ℕ, (natPathGraph B (fun j ↦ (hB j).le)).toSimpleGraph.Reachable 0 n :=
        fun n ↦ Nat.rec (.refl 0) (fun k ih ↦ ih.trans (SimpleGraph.Adj.reachable
          ((WeightedGraph.toSimpleGraph_adj _).mpr
            ((natPathGraph_adj_iff B hB _ _).mpr (Or.inl rfl))))) n
      exact (h0 x).symm.trans (h0 y)
    nonempty := ⟨0⟩ }

private lemma natPathGraph_isLocallyFinite (B : ℕ → ℝ) (hB : ∀ n, 0 < B n) :
    (natPathGraph B (fun j ↦ (hB j).le)).IsLocallyFinite := fun n ↦
  (Finset.finite_toSet (Finset.range (n + 2))).subset fun k hk ↦ by
    rw [Set.mem_ofPred_eq, natPathGraph_adj_iff B hB] at hk
    rw [Finset.mem_coe, Finset.mem_range]; omega

private lemma tsum_natPathWeight_mul (B : ℕ → ℝ) (n : ℕ) (φ : ℕ → ℝ) :
    ∑' k, natPathWeight B n k * φ k =
      (if n = 0 then 0 else B (n - 1) * φ (n - 1)) + B n * φ (n + 1) := by
  rw [tsum_eq_sum (s := Finset.range (n + 2)) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    rw [natPathWeight_eq_zero B (by omega) (by omega), zero_mul]]
  cases n with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_one, natPathWeight_eq_zero B (by omega) (by omega)]
    simp [natPathWeight]
  | succ k =>
    have hp : natPathWeight B (k + 1) k = B k := by
      unfold natPathWeight; split_ifs <;> first | omega | rfl
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_range] at hj; rw [natPathWeight_eq_zero B (by omega) (by omega), zero_mul],
      zero_add, natPathWeight_eq_zero B (by omega) (by omega : k + 1 ≠ k + 1 + 1), zero_mul,
      add_zero, hp, (by simp [natPathWeight] : natPathWeight B (k + 1) (k + 2) = B (k + 1)),
      ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]

private lemma walkLength_copy {X : Type*} {G : WeightedGraph X} (w : X → X → ℝ) {a a' b b' : X}
    (γ : G.toSimpleGraph.Walk a b) (ha : a = a') (hb : b = b') :
    walkLength w (γ.copy ha hb) = walkLength w γ := by subst ha hb; rfl

private lemma pathDist_natPath_eq (B : ℕ → ℝ) (hB : ∀ n, 0 < B n) (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) {k m : ℕ} (hkm : k ≤ m) :
    pathDist (natPathGraph B (fun j ↦ (hB j).le)) (natPathWeight a) k m =
      ∑ r ∈ Finset.range (m - k), a (k + r) := by
  let G := natPathGraph B (fun j ↦ (hB j).le); let w := natPathWeight a
  have hw_nn := natPathWeight_nonneg a ha
  have hw_ge : ∀ {u v : ℕ} (γ : G.toSimpleGraph.Walk u v), u ≤ v →
      ∑ r ∈ Finset.range (v - u), a (u + r) ≤ walkLength w γ := fun γ ↦ by
    induction γ with
    | nil => intro _; simp
    | @cons u z v hadj γ' ih =>
      intro huv; rw [WeightedGraph.toSimpleGraph_adj, natPathGraph_adj_iff B hB] at hadj
      rw [walkLength_cons]; rcases hadj with rfl | hu
      · rcases eq_or_lt_of_le huv with rfl | _
        · simpa using add_nonneg (hw_nn u (u + 1)) (walkLength_nonneg w hw_nn γ')
        · rw [(by omega : v - u = (v - (u + 1)) + 1), Finset.sum_range_succ', add_zero, add_comm,
            (by simp [w, natPathWeight] : w u (u + 1) = a u),
            Finset.sum_congr rfl (fun r _ ↦ by ring_nf :
              ∀ r ∈ Finset.range (v - (u + 1)), a (u + (r + 1)) = a (u + 1 + r))]
          exact add_le_add_right (ih (by omega)) (a u)
      · have ih' := ih (by omega)
        rw [(by omega : v - z = (v - u) + 1), Finset.sum_range_succ',
          Finset.sum_congr rfl (fun r _ ↦ by rw [hu]; ring_nf :
            ∀ r ∈ Finset.range (v - u), a (z + (r + 1)) = a (u + r))] at ih'
        exact (le_add_of_nonneg_right (ha _)).trans (ih'.trans (le_add_of_nonneg_left (hw_nn u z)))
  have hex : ∀ d j : ℕ, ∃ γ : G.toSimpleGraph.Walk j (j + d),
      walkLength w γ = ∑ r ∈ Finset.range d, a (j + r) := fun d ↦ by
    induction d with | zero => intro j; exact ⟨.nil, by simp⟩ | succ d ih =>
      intro j; obtain ⟨γ, hγ⟩ := ih (j + 1)
      refine ⟨(SimpleGraph.Walk.cons ((WeightedGraph.toSimpleGraph_adj _).mpr
        ((natPathGraph_adj_iff B hB _ _).mpr (Or.inl rfl))) γ).copy rfl (by omega), ?_⟩
      rw [walkLength_copy, walkLength_cons, hγ, Finset.sum_range_succ', add_zero, add_comm,
        (by simp [w, natPathWeight] : w j (j + 1) = a j)]
      exact congrArg (· + a j) (Finset.sum_congr rfl fun r _ ↦ by ring_nf)
  obtain ⟨γ₀, hγ₀⟩ := hex (m - k) k; let γ₁ : G.toSimpleGraph.Walk k m := γ₀.copy rfl (by omega)
  exact le_antisymm (csInf_le ⟨0, by rintro _ ⟨γ, rfl⟩; exact walkLength_nonneg w hw_nn γ⟩
    ⟨γ₁, by rw [walkLength_copy]; exact hγ₀⟩)
    (le_csInf ⟨walkLength w γ₁, γ₁, rfl⟩ (by rintro _ ⟨γ, rfl⟩; exact hw_ge γ hkm))

private lemma delta_natPath_aux (X : Type*) [MetricSpace X] (e : ℕ ≃ X) (a : ℕ → ℝ)
    (ha_pos : ∀ n, 0 < a n) (ha_sum : Summable a) {D : ℝ} (hD : ∑' r, a r ≤ D)
    (hdist : ∀ j m : ℕ, j ≤ m → dist (e j) (e m) = ∑ r ∈ Finset.range (m - j), a (j + r))
    (k : ℕ) : delta X D (e k) = ∑' r, a (k + r) := by
  have hsum_k : ∀ j, Summable fun r ↦ a (j + r) :=
    fun j ↦ ha_sum.comp_injective fun _ _ h ↦ Nat.add_left_cancel h
  have hdist_le : ∀ m n : ℕ, m ≤ n → dist (e m : Completion X) (e n : Completion X) =
      ∑ r ∈ Finset.range n, a r - ∑ r ∈ Finset.range m, a r := fun m n hmn ↦ by
    rw [Completion.dist_eq, hdist m n hmn]
    have hsp := Finset.sum_range_add a m (n - m); rw [Nat.add_sub_of_le hmn] at hsp; linarith
  have hcauchy : CauchySeq (fun n : ℕ ↦ (e n : Completion X)) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha_sum.hasSum.tendsto_sum_nat.cauchySeq ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩; wlog hmn : m ≤ n generalizing m n
    · exact dist_comm (e m : Completion X) (e n : Completion X) ▸ this n hn m hm (le_of_not_ge hmn)
    · rw [hdist_le m n hmn]
      exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN n hn m hm)
  obtain ⟨zLim, hzLim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hdist_lim : ∀ (z : Completion X) (u : ℕ → ℕ),
      Tendsto (fun i ↦ (e (u i) : Completion X)) atTop (𝓝 z) → Tendsto u atTop atTop →
      ∀ j : ℕ, dist (e j : Completion X) z = ∑' r, a (j + r) := fun z u huz hu j ↦
    tendsto_nhds_unique (((continuous_const.dist continuous_id).tendsto z).comp huz)
      (((hsum_k j).hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat j |>.comp hu)).congr' <| by
        filter_upwards [hu.eventually (eventually_ge_atTop j)] with i hi
        dsimp only [Function.comp_def, id_eq]; rw [Completion.dist_eq]
        exact (hdist j (u i) hi).symm)
  have hzLim_mem : zLim ∈ cauchyBoundary X := by
    rw [cauchyBoundary_def]; rintro ⟨x, hx⟩
    have hpos : 0 < ∑' r, a (e.symm x + r) :=
      lt_of_lt_of_le (ha_pos _) ((hsum_k _).le_tsum 0 fun _ _ ↦ (ha_pos _).le)
    have h0 := hdist_lim zLim id hzLim tendsto_id (e.symm x)
    rw [Equiv.apply_symm_apply, ← hx, dist_self] at h0; linarith
  have hz_all : ∀ z ∈ cauchyBoundary X, dist (e k : Completion X) z = ∑' r, a (k + r) :=
    fun z hz ↦ by
      have hz_cl : z ∈ closure (Set.range ((↑) : X → Completion X)) := by
        rw [Completion.denseRange_coe.closure_eq]; trivial
      choose u hu using fun i : ℕ ↦
        show ∃ u : ℕ, dist (e u : Completion X) z < 1 / ((i : ℝ) + 1) by
          obtain ⟨_, ⟨x, rfl⟩, hw⟩ :=
            Metric.mem_closure_iff.mp hz_cl (1 / ((i : ℝ) + 1)) (by positivity)
          exact ⟨e.symm x, by simpa [dist_comm] using hw⟩
      have huz : Tendsto (fun i ↦ (e (u i) : Completion X)) atTop (𝓝 z) := by
        rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        exact ⟨N, fun i hi ↦ (hu i).trans_le (le_trans (by gcongr) hN.le)⟩
      refine hdist_lim z u huz (tendsto_atTop_atTop.mpr fun M ↦ ?_) k
      by_contra hnone; push Not at hnone
      obtain ⟨m, _, hm⟩ : ∃ m ∈ Finset.range M, ∃ᶠ i in atTop, u i = m := by
        by_contra hno; push Not at hno
        obtain ⟨N, hN⟩ :=
          eventually_atTop.mp ((Filter.eventually_all_finset (Finset.range M)).mpr hno)
        obtain ⟨i, hi, hui⟩ := hnone N; exact hN i hi (u i) (Finset.mem_range.mpr hui) rfl
      refine hz ⟨e m, dist_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
        dist_nonneg)⟩
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp huz ε hε
      obtain ⟨i, hi, hui⟩ := hm.forall_exists_of_atTop N
      rw [zero_add, ← hui]; exact (hN i hi).le
  have hinf : Metric.infDist (e k : Completion X) (cauchyBoundary X) = ∑' r, a (k + r) :=
    le_antisymm ((Metric.infDist_le_dist_of_mem hzLim_mem).trans_eq
        (hdist_lim zLim id hzLim tendsto_id k))
      ((Metric.le_infDist ⟨zLim, hzLim_mem⟩).mpr fun z hz ↦ (hz_all z hz).symm.le)
  have htsum_le : ∑' r, a (k + r) ≤ D := by
    have := ha_sum.sum_add_tsum_nat_add k
    have hpre : (0 : ℝ) ≤ ∑ r ∈ Finset.range k, a r :=
      Finset.sum_nonneg fun _ _ ↦ (ha_pos _).le
    rw [show (∑' r, a (k + r)) = ∑' r, a (r + k) from tsum_congr fun r ↦ by rw [add_comm]]; linarith
  rw [delta_eq_min_infDist X (le_trans (tsum_nonneg fun _ ↦ (ha_pos _).le) hD) ⟨zLim, hzLim_mem⟩
    (e k), hinf, min_eq_left htsum_le]

@[instance_reducible]
private def natPathMetric (B : ℕ → ℝ) (hB : ∀ n, 0 < B n) (a : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) : MetricSpace ℕ :=
  pathMetricSpace (natPathGraph B (fun j ↦ (hB j).le)) (natPathGraph_isConnected B hB)
    (natPathGraph_isLocallyFinite B hB) (natPathWeight a)
    (natPathWeight_nonneg a fun j ↦ (ha j).le) (natPathWeight_symm a)
    fun _ _ hxy ↦ natPathWeight_pos_of_adj B hB a ha hxy

private lemma delta_natPath_eq (B : ℕ → ℝ) (hB : ∀ n, 0 < B n) (a : ℕ → ℝ)
    (ha_pos : ∀ n, 0 < a n) (ha_sum : Summable a) {D : ℝ} (hD : ∑' r, a r ≤ D) (k : ℕ) :
    @delta ℕ (natPathMetric B hB a ha_pos).toPseudoMetricSpace D k = ∑' r, a (k + r) :=
  @delta_natPath_aux ℕ (natPathMetric B hB a ha_pos) (Equiv.refl ℕ) a ha_pos ha_sum D hD
    (fun _ _ hjm ↦ pathDist_natPath_eq B hB a (fun l ↦ (ha_pos l).le) hjm) k

private lemma isClosed_natPath_cauchyBoundary (B : ℕ → ℝ) (hB : ∀ n, 0 < B n) (a : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) :
    let σ := (natPathMetric B hB a ha).toPseudoMetricSpace
    @IsClosed (@UniformSpace.Completion ℕ σ.toUniformSpace)
      (@UniformSpace.toTopologicalSpace _
        (@UniformSpace.Completion.uniformSpace ℕ σ.toUniformSpace))
      (@cauchyBoundary ℕ σ) :=
  @isClosed_cauchyBoundary_of_discreteTopology ℕ (natPathMetric B hB a ha).toPseudoMetricSpace
    (discreteTopology_of_pathMetricSpace (natPathGraph B (fun j ↦ (hB j).le))
      (natPathGraph_isConnected B hB) (natPathGraph_isLocallyFinite B hB) (natPathWeight a)
      (natPathWeight_nonneg a fun j ↦ (ha j).le) (natPathWeight_symm a)
      fun _ _ hxy ↦ natPathWeight_pos_of_adj B hB a ha hxy)

private lemma natPath_deg_bdd_of_tendsto_zero (B : ℕ → ℝ) (hB : ∀ n, 0 < B n) {m : ℕ → ℝ}
    (hm : ∀ x, 0 < m x) {h : ℕ → ℝ} (hlim : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, h k < ε) :
    ∀ ε > 0, ∀ S ⊆ {x | ε ≤ h x}, ∃ C : ℝ, ∀ x ∈ S,
      (natPathGraph B fun j ↦ (hB j).le).deg x ≤ C * m x := fun ε hε S hS ↦
  let ⟨N, hN⟩ := hlim ε hε
  deg_div_bdd_of_finite' _ hm ((Finset.finite_toSet (Finset.range N)).subset fun k hk ↦
    Finset.mem_coe.mpr (Finset.mem_range.mpr (by
      by_contra hkN; exact absurd (hS hk) (not_le.mpr (hN k (not_lt.mp hkN))))))

private lemma natPath_pLaplacian_nonneg (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) {m d : ℕ → ℝ}
    (hm : ∀ x, 0 < m x) {p : ℝ} {u : ℕ → ℝ} (hd_pos : ∀ k, 0 < d k)
    (hd : ∀ k, u k - u (k + 1) = d k)
    (hmono : ∀ k, B k * d k ^ (p - 1) ≤ B (k + 1) * d (k + 1) ^ (p - 1)) (x : ℕ) :
    0 ≤ pLaplacian (natPathGraph B hB) m p u x := by
  rw [pLaplacian_def]; refine mul_nonneg (inv_nonneg.mpr (hm x).le) ?_
  simp_rw [mul_assoc]; change 0 ≤ ∑' y, natPathWeight B x y * ((u x - u y) * |u x - u y| ^ (p - 2))
  rw [tsum_natPathWeight_mul]
  have hpow : ∀ k, d k * d k ^ (p - 2) = d k ^ (p - 1) := fun k ↦ by
    conv_lhs => lhs; rw [← Real.rpow_one (d k)]
    rw [← Real.rpow_add (hd_pos k)]; ring_nf
  cases x with
  | zero =>
    rw [ite_eq_left rfl, zero_add, hd 0, abs_of_pos (hd_pos 0)]
    exact mul_nonneg (hB 0) (mul_nonneg (hd_pos 0).le (Real.rpow_nonneg (hd_pos 0).le _))
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel,
      show u (k + 1) - u k = -d k by linarith [hd k], abs_neg, abs_of_pos (hd_pos k),
      hd (k + 1), abs_of_pos (hd_pos (k + 1)), neg_mul, hpow k, hpow (k + 1), mul_neg]
    linarith [hmono k]

private lemma isPIntrinsic_natPath (B : ℕ → ℝ) (hB : ∀ n, 0 < B n) (a : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) {m : ℕ → ℝ} (hm : ∀ n, 0 < m n) {p : ℝ} (hp : 0 < p)
    (hle : ∀ n, (if n = 0 then 0 else B (n - 1) * a (n - 1) ^ p) + B n * a n ^ p ≤ m n) :
    @IsPIntrinsic ℕ (natPathGraph B (fun j ↦ (hB j).le)) m p
      (natPathMetric B hB a ha).toPseudoMetricSpace := by
  let G := natPathGraph B (fun j ↦ (hB j).le)
  refine isPIntrinsic_pathDist_of_weight G (natPathGraph_isConnected B hB) hp.le (natPathWeight a)
    (natPathWeight_nonneg a fun j ↦ (ha j).le) (natPathWeight_symm a) fun n ↦ ?_
  have hsum : Summable fun k ↦ G.b n k * (natPathWeight a n k) ^ p :=
    summable_of_ne_finset_zero (s := Finset.range (n + 2)) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk; change natPathWeight B n k * _ = 0
      rw [natPathWeight_eq_zero B (by omega) (by omega), zero_mul]
  have heq : (∑' k, G.b n k * (natPathWeight a n k) ^ p) =
      (if n = 0 then 0 else B (n - 1) * a (n - 1) ^ p) + B n * a n ^ p := by
    have hcongr : (fun k ↦ G.b n k * (natPathWeight a n k) ^ p) =
        fun k ↦ natPathWeight B n k * (if k = n + 1 then a n ^ p
          else if n = k + 1 then a (n - 1) ^ p else 0) := funext fun k ↦ by
      change natPathWeight B n k * natPathWeight a n k ^ p = _
      by_cases h1 : k = n + 1; · subst h1; simp [natPathWeight]
      · by_cases h2 : n = k + 1
        · subst h2
          have hp1 : natPathWeight a (k + 1) k = a k := by
            unfold natPathWeight; split_ifs <;> first | omega | rfl
          simp [hp1, (by omega : k ≠ k + 1 + 1)]
        · rw [natPathWeight_eq_zero B h1 h2, zero_mul, zero_mul]
    rw [hcongr, tsum_natPathWeight_mul]
    cases n with | zero => simp | succ r =>
      have hr : r ≠ r + 2 := by omega
      rw [ite_eq_right (Nat.succ_ne_zero r), Nat.add_sub_cancel]; simp [hr]
  rw [← ENNReal.ofReal_inv_of_pos (hm n),
    ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (G.b_nonneg _ _)
      (Real.rpow_nonneg (natPathWeight_nonneg a (fun j ↦ (ha j).le) _ _) _)) hsum,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (hm n).le), heq]
  exact (ENNReal.ofReal_le_ofReal ((inv_mul_le_iff₀ (hm n)).mpr
    (by simpa [mul_one] using hle n))).trans_eq ENNReal.ofReal_one

private lemma natPath_pGrad_rpow_mul (B : ℕ → ℝ) (hB : ∀ n, 0 < B n) {m : ℕ → ℝ}
    (hm : ∀ n, 0 < m n) {p : ℝ} (hp : 0 < p) (φ : ℕ → ℝ) (x : ℕ) :
    pGrad (natPathGraph B (fun j ↦ (hB j).le)) m p φ x ^ p * m x =
      ∑' y, natPathWeight B x y * |φ x - φ y| ^ p := by
  let G := natPathGraph B (fun j ↦ (hB j).le); have hrpow := pGradENN_rpow G hm hp φ x
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun y ↦ mul_nonneg (G.b_nonneg _ _) (Real.rpow_nonneg (abs_nonneg _) _))
    (summable_of_ne_finset_zero (s := Finset.range (x + 2)) fun y hy ↦ by
      rw [Finset.mem_range, not_lt] at hy; change natPathWeight B x y * _ = 0
      rw [natPathWeight_eq_zero B (by omega) (by omega), zero_mul])] at hrpow
  have hto := congrArg ENNReal.toReal hrpow
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← pGrad_def, ENNReal.toReal_ofReal (hm x).le,
    ENNReal.toReal_ofReal
      (tsum_nonneg fun y ↦ mul_nonneg (G.b_nonneg _ _) (Real.rpow_nonneg (abs_nonneg _) _))] at hto

private lemma summable_natPath_pair (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) (φ : ℕ → ℕ → ℝ)
    (hφ : ∀ x y, 0 ≤ φ x y) (hsucc : Summable fun n ↦ B n * φ n (n + 1))
    (hpred : Summable fun n ↦ B n * φ (n + 1) n) :
    Summable fun xy : ℕ × ℕ ↦ natPathWeight B xy.1 xy.2 * φ xy.1 xy.2 := by
  rw [summable_prod_of_nonneg (fun xy ↦ mul_nonneg (natPathWeight_nonneg B hB _ _) (hφ _ _))]
  refine ⟨fun x ↦ summable_of_ne_finset_zero (s := Finset.range (x + 2)) fun y hy ↦ by
    rw [Finset.mem_range, not_lt] at hy
    rw [natPathWeight_eq_zero B (by omega) (by omega), zero_mul], ?_⟩
  rw [(funext fun x ↦ tsum_natPathWeight_mul B x (fun y ↦ φ x y) :
    (fun x ↦ ∑' y, natPathWeight B x y * φ x y) =
      fun x ↦ (if x = 0 then 0 else B (x - 1) * φ x (x - 1)) + B x * φ x (x + 1))]
  exact ((summable_nat_add_iff 1).mp (by simpa using hpred)).add hsucc

private lemma tsum_ite_ge_tendsto_zero {u : ℕ → ℝ} (hu : Summable u) :
    Tendsto (fun M : ℕ ↦ ∑' n, if n < M then 0 else u n) atTop (𝓝 0) := by
  have heq : ∀ M : ℕ, (∑' n, if n < M then 0 else u n) =
      (∑' n, u n) - ∑ n ∈ Finset.range M, u n := fun M ↦ by
    have hfin : Summable fun n ↦ if n < M then u n else 0 :=
      summable_of_ne_finset_zero (s := Finset.range M) fun n hn ↦
        ite_eq_right (Finset.mem_range.not.mp hn)
    rw [show (fun n ↦ if n < M then 0 else u n) = fun n ↦ u n - if n < M then u n else 0 from
        funext fun n ↦ by by_cases h : n < M <;> simp [h], Summable.tsum_sub hu hfin,
      tsum_eq_sum (s := Finset.range M) fun n hn ↦
        ite_eq_right (Finset.mem_range.not.mp hn)]
    congr 1; exact Finset.sum_congr rfl fun n hn ↦ ite_eq_left (Finset.mem_range.mp hn)
  simp_rw [heq]; simpa using (tendsto_const_nhds (x := ∑' n, u n)).sub hu.hasSum.tendsto_sum_nat

private lemma natPath_inH01p_of_odd_zero (B : ℕ → ℝ) (hB : ∀ n, 0 < B n) {m : ℕ → ℝ}
    (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 1 < p) {f : ℕ → ℝ} (hf_odd : ∀ n, ¬ Even n → f n = 0)
    (hf_H1p : InH1p (natPathGraph B fun j ↦ (hB j).le) m p f) :
    InH01p (natPathGraph B fun j ↦ (hB j).le) m p f := by
  let G := natPathGraph B (fun j ↦ (hB j).le); have hp0 : 0 < p := lt_trans zero_lt_one hp
  let φ : ℕ → ℕ → ℝ := fun N k ↦ if k ≤ N then f k else 0
  have hφ_supp : ∀ N, Set.Finite (Function.support (φ N)) := fun N ↦
    (Finset.finite_toSet (Finset.range (N + 1))).subset fun k hk ↦
      Finset.mem_coe.mpr (Finset.mem_range.mpr
        (by by_contra hkN; exact hk (ite_eq_right (by omega))))
  have hE_sum := (hasFiniteEnergy_iff_summable G hp0 f).mp hf_H1p.1
  have hg_sum := (memEllP_iff_summable hm p f).mp hf_H1p.2
  have hE₁_sum : Summable fun n ↦ B n * |f n - f (n + 1)| ^ p :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hB n).le (Real.rpow_nonneg (abs_nonneg _) _))
      (fun n ↦ by
        rw [show (fun y ↦ G.b (n, y).1 (n, y).2 * |f (n, y).1 - f (n, y).2| ^ p) =
            fun y ↦ natPathWeight B n y * |f n - f y| ^ p from rfl, tsum_natPathWeight_mul]
        exact le_add_of_nonneg_left (by split_ifs <;>
          [exact le_rfl; exact mul_nonneg (hB _).le (Real.rpow_nonneg (abs_nonneg _) _)]))
      ((summable_prod_of_nonneg fun xy : ℕ × ℕ ↦
        mul_nonneg (G.b_nonneg _ _) (Real.rpow_nonneg (abs_nonneg _) _)).mp hE_sum).2
  have hedge_le : ∀ N n, B n * |(f - φ N) n - (f - φ N) (n + 1)| ^ p ≤
      if n < N then 0 else B n * |f n - f (n + 1)| ^ p := fun N n ↦ by
    rcases lt_trichotomy n N with hlt | rfl | hgt
    · rw [ite_eq_left hlt, (by simp [φ, hlt.le] : (f - φ N) n = 0),
        (by simp [φ, (by omega : n + 1 ≤ N)] : (f - φ N) (n + 1) = 0),
        sub_zero, abs_zero, Real.zero_rpow hp0.ne', mul_zero]
    · rw [ite_eq_right (lt_irrefl n), (by simp [φ] : (f - φ n) n = 0),
        (by simp [φ] : (f - φ n) (n + 1) = f (n + 1)), zero_sub, abs_neg]
      by_cases hne : Even n
      · rw [hf_odd (n + 1) ((Nat.even_add_one).not.mpr (not_not.mpr hne)), abs_zero,
          Real.zero_rpow hp0.ne', mul_zero]
        exact mul_nonneg (hB _).le (Real.rpow_nonneg (abs_nonneg _) _)
      · rw [hf_odd n hne, zero_sub, abs_neg]
    · rw [ite_eq_right (not_lt_of_gt hgt), Pi.sub_apply, Pi.sub_apply]
      simp only [φ, ite_eq_right (by omega : ¬ n ≤ N), ite_eq_right (by omega : ¬ n + 1 ≤ N),
        sub_zero, le_rfl]
  refine ⟨hf_H1p, φ, hφ_supp, fun N ↦ (inH01p_of_finite_support G m hp.le (hφ_supp N)).1, ?_⟩
  have hnorm_le : ∀ N, pEnergy G p (f - φ N) + ellPNorm m p (f - φ N) ^ p ≤
      p⁻¹ * (2 * ∑' n, if n < N then 0 else B n * |f n - f (n + 1)| ^ p) +
        ∑' k, if k < N + 1 then 0 else |f k| ^ p * m k := fun N ↦ by
    have htail : Summable fun n ↦ if n < N then 0 else B n * |f n - f (n + 1)| ^ p :=
      Summable.of_nonneg_of_le (fun n ↦ by by_cases h : n < N <;>
        simp [h, mul_nonneg (hB n).le (Real.rpow_nonneg (abs_nonneg _) _)])
        (fun n ↦ by by_cases h : n < N <;>
          simp [h, mul_nonneg (hB n).le (Real.rpow_nonneg (abs_nonneg _) _)]) hE₁_sum
    have hsucc : Summable fun n ↦ B n * |(f - φ N) n - (f - φ N) (n + 1)| ^ p :=
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hB n).le (Real.rpow_nonneg (abs_nonneg _) _))
        (hedge_le N) htail
    have hE_N := summable_natPath_pair B (fun j ↦ (hB j).le)
      (fun x y ↦ |(f - φ N) x - (f - φ N) y| ^ p) (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hsucc (hsucc.congr fun n ↦ by rw [abs_sub_comm])
    have hrow : Summable fun x ↦
        if x = 0 then 0 else if x - 1 < N then 0 else B (x - 1) * |f (x - 1) - f x| ^ p :=
      (summable_nat_add_iff 1).mp (by simpa using htail)
    have hPE : pEnergy G p (f - φ N) ≤
        p⁻¹ * (2 * ∑' n, if n < N then 0 else B n * |f n - f (n + 1)| ^ p) := by
      rw [pEnergy_eq_tsum G hp0 hE_N]
      change p⁻¹ * ∑' xy : ℕ × ℕ,
        natPathWeight B xy.1 xy.2 * |(f - φ N) xy.1 - (f - φ N) xy.2| ^ p ≤ _
      rw [hE_N.tsum_prod' (fun x ↦ (summable_prod_of_nonneg fun xy : ℕ × ℕ ↦
        mul_nonneg (natPathWeight_nonneg B (fun j ↦ (hB j).le) _ _)
          (Real.rpow_nonneg (abs_nonneg _) _)).mp hE_N |>.1 x)]
      refine mul_le_mul_of_nonneg_left (le_trans (((summable_prod_of_nonneg fun xy : ℕ × ℕ ↦
        mul_nonneg (natPathWeight_nonneg B (fun j ↦ (hB j).le) _ _)
          (Real.rpow_nonneg (abs_nonneg _) _)).mp hE_N).2.tsum_le_tsum (fun x ↦ by
            rw [tsum_natPathWeight_mul]; refine add_le_add ?_ (hedge_le N x)
            cases x with | zero => simp | succ r =>
              rw [ite_eq_right (Nat.succ_ne_zero r), Nat.add_sub_cancel, abs_sub_comm]
              exact hedge_le N r) (hrow.add htail)) ?_) (inv_nonneg.mpr hp0.le)
      rw [Summable.tsum_add hrow htail, hrow.tsum_eq_zero_add, ite_eq_left rfl, zero_add]
      simp [two_mul]
    have hm_N : Summable fun k ↦ |(f - φ N) k| ^ p * m k :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hm k).le)
        (fun k ↦ by by_cases hk : k ≤ N <;> simp [φ, hk, Real.zero_rpow hp0.ne',
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hm k).le]) hg_sum
    have hLP : ellPNorm m p (f - φ N) ^ p = ∑' k, if k < N + 1 then 0 else |f k| ^ p * m k := by
      rw [ellPNorm_rpow_eq_tsum (fun k ↦ (hm k).le) hp0 hm_N]; refine tsum_congr fun k ↦ ?_
      rw [Pi.sub_apply]; dsimp only [φ]
      by_cases hk : k ≤ N
      · rw [ite_eq_left hk, sub_self, abs_zero, Real.zero_rpow hp0.ne', zero_mul,
          ite_eq_left (by omega : k < N + 1)]
      · rw [ite_eq_right hk, sub_zero, ite_eq_right (by omega : ¬ k < N + 1)]
    linarith [hPE, hLP]
  refine squeeze_zero (fun N ↦ add_nonneg (pEnergy_nonneg _ _ _)
    (Real.rpow_nonneg (ellPNorm_nonneg _ _ _) _)) hnorm_le ?_
  simpa using (((tsum_ite_ge_tendsto_zero hE₁_sum).const_mul 2).const_mul p⁻¹).add
    ((tsum_ite_ge_tendsto_zero hg_sum).comp (tendsto_add_atTop_nat 1))

end NatPathHelper

section ErrataCounterexample

open scoped H1p

/-- Explicit counterexample on `ℕ` for `p = 3 / 2 < 2` showing that without an edge-ratio bound
`h(x) / h(y) ≤ K'`, both the boundary square-root Hardy inequality and the inclusion
`H_0^{1,p}(X, m) ⊆ {f ∈ H^{1,p}(X, m) | (|∇ δ^{1/2}| / δ^{1/2}) f ∈ ℓ^p(X, m)}` fail even
though `σ` is $p$-intrinsic, `cauchyBoundary ℕ` is closed, `deg / m` is bounded on superlevel sets
`{ε ≤ δ}`, and `0 ≤ Δ_p δ` everywhere. -/
theorem exists_nat_not_boundary_hardy_lt_two :
    ∃ (G : WeightedGraph ℕ) (m : ℕ → ℝ) (p : ℝ) (σ : PseudoMetricSpace ℕ) (f : ℕ → ℝ),
      (∀ x, 0 < m x) ∧ 1 < p ∧ p < 2 ∧ G.IsConnected ∧ G.IsLocallyFinite ∧
      @IsPIntrinsic ℕ G m p σ ∧
      @IsClosed (@UniformSpace.Completion ℕ σ.toUniformSpace)
        (@UniformSpace.toTopologicalSpace _
          (@UniformSpace.Completion.uniformSpace ℕ σ.toUniformSpace))
        (@cauchyBoundary ℕ σ) ∧
      (∀ ε > 0, ∀ S ⊆ {x | ε ≤ @delta ℕ σ 2 x},
        @Bornology.IsBounded ℕ σ.toBornology S →
          ∃ C : ℝ, ∀ x ∈ S, G.deg x ≤ C * m x) ∧
      (∀ x, 0 < @delta ℕ σ 2 x) ∧
      InFormalDomain G p (@delta ℕ σ 2) ∧
      InFormalDomain G (p / 2 + 1) (@delta ℕ σ 2) ∧
      (∀ x, (0 : ℝ) ≤ pLaplacian G m p (@delta ℕ σ 2) x) ∧
      InH01p G m p f ∧
      ¬ (InH1p G m p f ∧ MemEllPPGradDiv G m p (fun x ↦ Real.sqrt (@delta ℕ σ 2 x)) f) ∧
      ¬ (∃ C > 0, ∀ g, InH01p G m p g →
          Summable (fun x ↦ |g x| ^ p *
            (pGrad G m p (fun y ↦ Real.sqrt (@delta ℕ σ 2 y)) x ^ p /
              @delta ℕ σ 2 x ^ (p / 2)) * m x) ∧
            C * ∑' x, |g x| ^ p *
              (pGrad G m p (fun y ↦ Real.sqrt (@delta ℕ σ 2 y)) x ^ p /
                @delta ℕ σ 2 x ^ (p / 2)) * m x ≤
              pEnergy G p g + ellPNorm m p g ^ p) := by
  let B : ℕ → ℝ := fun k ↦ (8 : ℝ) ^ (k ^ 2); have hB_pos : ∀ k, 0 < B k := fun k ↦ by positivity
  let G := natPathGraph B (fun k ↦ (hB_pos k).le)
  let a : ℕ → ℝ := fun k ↦ ((64 : ℝ) ^ (k ^ 2))⁻¹
  have ha_pos : ∀ k, 0 < a k := fun k ↦ by positivity
  let m : ℕ → ℝ := fun k ↦ if k = 0 then 1 else a (k - 1) + a k
  have hm_pos : ∀ k, 0 < m k := fun k ↦ by
    by_cases hk : k = 0 <;> simp [m, hk, add_pos (ha_pos _) (ha_pos _)]
  let p : ℝ := 3 / 2
  have hp1 : 1 < p := by norm_num
  have hp0 : 0 < p := by norm_num
  let σM := natPathMetric B hB_pos a ha_pos; let σ := σM.toPseudoMetricSpace
  have ha_eq_B : ∀ k, a k = (B k) ^ (-2 : ℝ) := fun k ↦ by
    dsimp only [a, B]; rw [Real.rpow_neg (by positivity), Real.rpow_two, ← pow_mul,
      show (8 : ℝ) ^ (k ^ 2 * 2) = (64 : ℝ) ^ (k ^ 2) by
        rw [show (64 : ℝ) = 8 ^ 2 by norm_num, ← pow_mul, mul_comm 2]]
  have hBa_pow : ∀ (e c : ℝ) (k : ℕ), (-2 : ℝ) * e + 1 = c → B k * a k ^ e = (B k) ^ c :=
    fun e c k hc ↦ by
      rw [ha_eq_B k, ← Real.rpow_mul (hB_pos k).le]
      conv_lhs => lhs; rw [← Real.rpow_one (B k)]
      rw [← Real.rpow_add (hB_pos k), add_comm, hc]
  have ha_le_geo : ∀ k r : ℕ, a (k + r) ≤ a k * (64⁻¹ : ℝ) ^ r := fun k r ↦ by
    dsimp only [a]; rw [inv_pow, ← mul_inv]; refine inv_anti₀ (by positivity) ?_
    have hr : r ≤ r ^ 2 := Nat.le_self_pow (by decide) r
    have hsq : (k + r) ^ 2 = k ^ 2 + 2 * k * r + r ^ 2 := by ring
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ha_sum : Summable a := Summable.of_nonneg_of_le (fun k ↦ (ha_pos k).le)
    (fun k ↦ by simpa [a, inv_pow] using ha_le_geo 0 k)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (64⁻¹ : ℝ) < 1))
  have ha_tsum_le : ∑' r, a r ≤ 2 := by
    have hle := ha_sum.tsum_le_tsum (fun r ↦ by simpa [a, inv_pow] using ha_le_geo 0 r)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (64⁻¹ : ℝ) < 1))
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle; linarith
  have hδ_eq : ∀ k, @delta ℕ σ 2 k = ∑' r, a (k + r) :=
    fun k ↦ delta_natPath_eq B hB_pos a ha_pos ha_sum ha_tsum_le k
  have hδ_diff : ∀ k, @delta ℕ σ 2 k - @delta ℕ σ 2 (k + 1) = a k := fun k ↦ by
    rw [hδ_eq k, hδ_eq (k + 1)]
    have hsp := (ha_sum.comp_injective (fun _ _ h ↦ Nat.add_left_cancel h :
      Function.Injective (fun r ↦ k + r))).sum_add_tsum_nat_add 1
    simp only [Function.comp_apply, Finset.sum_range_one, add_zero] at hsp
    rw [show (∑' i, a (k + (i + 1))) = ∑' r, a (k + 1 + r) from tsum_congr fun r ↦ by ring_nf]
      at hsp
    linarith
  have hδ_pos : ∀ k, 0 < @delta ℕ σ 2 k := fun k ↦ hδ_eq k ▸ lt_of_lt_of_le (ha_pos k)
    ((ha_sum.comp_injective fun _ _ h ↦ Nat.add_left_cancel h).le_tsum 0 fun _ _ ↦ (ha_pos _).le)
  have hδ_le_geo : ∀ k, @delta ℕ σ 2 k ≤ (64 / 63 : ℝ) * a k := fun k ↦ by
    rw [hδ_eq k]
    have hle := (ha_sum.comp_injective (fun _ _ h ↦ Nat.add_left_cancel h :
      Function.Injective (fun r ↦ k + r))).tsum_le_tsum (ha_le_geo k)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (a k))
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle; linarith
  have ha1 : ∀ k, a k ≤ 1 := fun k ↦ by
    simpa [a] using inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 64))
  have hδ_bdd : ∀ k, |@delta ℕ σ 2 k| ≤ 2 := fun k ↦ by
    rw [abs_of_pos (hδ_pos k)]; linarith [hδ_le_geo k, ha1 k]
  have hσ_int : @IsPIntrinsic ℕ G m p σ :=
    isPIntrinsic_natPath B hB_pos a ha_pos hm_pos hp0 fun n ↦ by
      have hrpow : ∀ k, B k * a k ^ p = a k := fun k ↦
        (hBa_pow p (-2) k (by norm_num [p])).trans (ha_eq_B k).symm
      cases n with
      | zero => simp [m, a, B, p]
      | succ r => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hrpow]; simp [m]
  have hclosed := isClosed_natPath_cauchyBoundary B hB_pos a ha_pos
  have hdeg : ∀ ε > 0, ∀ S ⊆ {x | ε ≤ @delta ℕ σ 2 x},
      @Bornology.IsBounded ℕ σ.toBornology S → ∃ C : ℝ, ∀ x ∈ S, G.deg x ≤ C * m x :=
    fun ε hε S hS _ ↦ natPath_deg_bdd_of_tendsto_zero B hB_pos hm_pos (fun ε' hε' ↦ by
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε' / 2)
        (by norm_num : (64⁻¹ : ℝ) < 1)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 64⁻¹) (by norm_num) hk
      have hle : @delta ℕ σ 2 k ≤ (64 / 63 : ℝ) * (64⁻¹ : ℝ) ^ k :=
        (hδ_le_geo k).trans (mul_le_mul_of_nonneg_left
          (by simpa [a, inv_pow] using ha_le_geo 0 k) (by norm_num))
      nlinarith) ε hε S hS
  have hsup : ∀ x, (0 : ℝ) ≤ pLaplacian G m p (@delta ℕ σ 2) x :=
    natPath_pLaplacian_nonneg B (fun k ↦ (hB_pos k).le) hm_pos ha_pos hδ_diff fun k ↦ by
      rw [hBa_pow (p - 1) 0 k (by norm_num [p]), hBa_pow (p - 1) 0 (k + 1) (by norm_num [p]),
        Real.rpow_zero, Real.rpow_zero]
  let f : ℕ → ℝ := fun n ↦ if Even n then ((2 : ℝ) ^ (2 * n ^ 2 + n))⁻¹ else 0
  have hf_even : ∀ j, f (2 * j) = (2 : ℝ) ^ (-((8 * j ^ 2 + 2 * j : ℕ) : ℝ)) := fun j ↦ by
    have hev : Even (2 * j) := ⟨j, by ring⟩
    simp only [f, ite_eq_left hev]; rw [← Real.rpow_natCast, Real.rpow_neg zero_le_two]
    congr 2; push_cast; ring
  have hf_odd : ∀ n, ¬ Even n → f n = 0 := fun n hn ↦ ite_eq_right hn
  have hf_memEllP : MemEllP m p f := by
    rw [memEllP_iff_summable hm_pos p]
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (hm_pos n).le) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)).mul_left 2)
    have hf_le : |f n| ≤ (2⁻¹ : ℝ) ^ n := by
      by_cases hn : Even n
      · dsimp only [f]; rw [ite_eq_left hn, abs_of_pos (by positivity), inv_pow]
        exact inv_anti₀ (pow_pos zero_lt_two n) (pow_le_pow_right₀ (by norm_num) (by nlinarith))
      · rw [hf_odd n hn, abs_zero]; exact pow_nonneg (by norm_num) _
    have hm_le : m n ≤ 2 := by
      by_cases hn : n = 0
      · simp [m, hn]
      · simp only [m, ite_eq_right hn]; linarith [ha1 (n - 1), ha1 n]
    calc |f n| ^ p * m n ≤ |f n| * 2 := mul_le_mul (Real.rpow_le_self_of_le_one (abs_nonneg _)
          (hf_le.trans (pow_le_one₀ (by norm_num) (by norm_num))) hp1.le) hm_le (hm_pos n).le
          (abs_nonneg _)
      _ ≤ 2 * (2⁻¹ : ℝ) ^ n := by linarith [hf_le]
  have hBn_edge : ∀ n, B n * |f n - f (n + 1)| ^ p ≤ (2⁻¹ : ℝ) ^ n := fun n ↦ by
    have hcalc : ∀ k, Even k → B k * f k ^ p = (2 : ℝ) ^ (-((3 / 2 : ℝ) * k)) := fun k hk ↦ by
      rw [show f k = (2 : ℝ) ^ (-((2 * k ^ 2 + k : ℕ) : ℝ)) from by
            simp only [f, ite_eq_left hk]; rw [← Real.rpow_natCast, Real.rpow_neg zero_le_two],
        ← Real.rpow_mul zero_le_two, show B k = (2 : ℝ) ^ ((3 * k ^ 2 : ℕ) : ℝ) from by
            dsimp only [B]; rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul,
              Real.rpow_natCast], ← Real.rpow_add zero_lt_two]
      congr 1; push_cast; ring
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    by_cases hn : Even n
    · have hf_nn : 0 ≤ f n := by simp only [f, ite_eq_left hn]; positivity
      rw [hf_odd (n + 1) ((Nat.even_add_one).not.mpr (not_not.mpr hn)), sub_zero,
        abs_of_nonneg hf_nn, hcalc n hn, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    · have hev1 : Even (n + 1) := (Nat.even_add_one).mpr hn
      have hf1_nn : 0 ≤ f (n + 1) := by simp only [f, ite_eq_left hev1]; positivity
      rw [hf_odd n hn, zero_sub, abs_neg, abs_of_nonneg hf1_nn]
      calc B n * f (n + 1) ^ p ≤ B (n + 1) * f (n + 1) ^ p := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (Nat.le_succ n) 2))
            (Real.rpow_nonneg hf1_nn _)
        _ = (2 : ℝ) ^ (-((3 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ))) := hcalc (n + 1) hev1
        _ ≤ (2⁻¹ : ℝ) ^ n := by
            rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have hf_edge_sum : Summable fun n ↦ B n * |f n - f (n + 1)| ^ p :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hB_pos n).le (Real.rpow_nonneg (abs_nonneg _) _))
      hBn_edge (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1))
  have hf_H01p : InH01p G m p f := natPath_inH01p_of_odd_zero B hB_pos hm_pos hp1 hf_odd
    ⟨(hasFiniteEnergy_iff_summable G hp0 f).mpr (summable_natPath_pair B (fun k ↦ (hB_pos k).le)
      (fun x y ↦ |f x - f y| ^ p) (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hf_edge_sum
      (hf_edge_sum.congr fun n ↦ by rw [abs_sub_comm])), hf_memEllP⟩
  let T : (ℕ → ℝ) → ℕ → ℝ := fun g x ↦ |g x| ^ p *
    (pGrad G m p (fun y ↦ Real.sqrt (@delta ℕ σ 2 y)) x ^ p / @delta ℕ σ 2 x ^ (p / 2)) * m x
  have hT_div : ∀ j ≥ 2, 1 ≤ T f (2 * j) := fun j hj ↦ by
    have hδ_ge_a : ∀ k, a k ≤ @delta ℕ σ 2 k := fun k ↦ by linarith [hδ_diff k, hδ_pos (k + 1)]
    have ha_adj : (64 ^ 3 : ℝ) * a (2 * j) ≤ a (2 * j - 1) := by
      have hexp : (2 * j - 1) ^ 2 + 3 ≤ (2 * j) ^ 2 := by
        have h2j : 1 ≤ 2 * j := by omega
        zify [h2j]; nlinarith
      dsimp only [a]; rw [← div_eq_mul_inv, ← one_div]
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
        simpa [mul_comm, ← pow_add] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 64) hexp)
    have hsqrt_diff : (1 / 2 : ℝ) * Real.sqrt (a (2 * j - 1)) ≤
        |Real.sqrt (@delta ℕ σ 2 (2 * j)) - Real.sqrt (@delta ℕ σ 2 (2 * j - 1))| := by
      have hratio : 4 * @delta ℕ σ 2 (2 * j) ≤ @delta ℕ σ 2 (2 * j - 1) := by
        have hle := hδ_le_geo (2 * j); have ha_nn := (ha_pos (2 * j)).le
        have hga := hδ_ge_a (2 * j - 1); nlinarith
      have hsq := Real.sqrt_le_sqrt hratio
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq zero_le_two] at hsq
      have ha_sq := Real.sqrt_le_sqrt (hδ_ge_a (2 * j - 1))
      have hsq_nn := Real.sqrt_nonneg (@delta ℕ σ 2 (2 * j))
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    have hgrad_lb : B (2 * j - 1) * ((1 / 2 : ℝ) * Real.sqrt (a (2 * j - 1))) ^ p ≤
        pGrad G m p (fun y ↦ Real.sqrt (@delta ℕ σ 2 y)) (2 * j) ^ p * m (2 * j) := by
      rw [natPath_pGrad_rpow_mul B hB_pos hm_pos hp0 _ (2 * j), tsum_natPathWeight_mul,
        ite_eq_right (by omega : 2 * j ≠ 0)]
      have hsucc_nn : 0 ≤ B (2 * j) *
          |Real.sqrt (@delta ℕ σ 2 (2 * j)) - Real.sqrt (@delta ℕ σ 2 (2 * j + 1))| ^ p :=
        mul_nonneg (hB_pos _).le (Real.rpow_nonneg (abs_nonneg _) _)
      linarith [mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hsqrt_diff hp0.le) (hB_pos (2 * j - 1)).le]
    have hδ_2j : @delta ℕ σ 2 (2 * j) ^ (p / 2) ≤
        (2 : ℝ) ^ (3 / 4 : ℝ) * a (2 * j) ^ (3 / 4 : ℝ) := by
      have hle2 : @delta ℕ σ 2 (2 * j) ≤ 2 * a (2 * j) := by
        linarith [hδ_le_geo (2 * j), ha_pos (2 * j)]
      rw [show p / 2 = 3 / 4 by norm_num [p]]
      exact (Real.rpow_le_rpow (hδ_pos _).le hle2 (by norm_num)).trans_eq
        (Real.mul_rpow zero_le_two (ha_pos _).le)
    have hT_lb : (|f (2 * j)| ^ p / ((2 : ℝ) ^ (3 / 4 : ℝ) * a (2 * j) ^ (3 / 4 : ℝ))) *
        (B (2 * j - 1) * ((1 / 2 : ℝ) * Real.sqrt (a (2 * j - 1))) ^ p) ≤ T f (2 * j) := by
      rw [show T f (2 * j) = (|f (2 * j)| ^ p / @delta ℕ σ 2 (2 * j) ^ (p / 2)) *
          (pGrad G m p (fun y ↦ Real.sqrt (@delta ℕ σ 2 y)) (2 * j) ^ p * m (2 * j)) from by
            dsimp only [T]; ring]
      exact mul_le_mul (div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_pos_of_pos (hδ_pos _) _) hδ_2j) hgrad_lb
        (mul_nonneg (hB_pos _).le (Real.rpow_nonneg (by positivity) _))
        (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hδ_pos _).le _))
    have ha_pow : ∀ k, a k = (2 : ℝ) ^ (-((6 * k ^ 2 : ℕ) : ℝ)) := fun k ↦ by
      dsimp only [a]; rw [show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_mul, ← Real.rpow_natCast,
        ← Real.rpow_neg zero_le_two]
    have hpow2 : (|f (2 * j)| ^ p / ((2 : ℝ) ^ (3 / 4 : ℝ) * a (2 * j) ^ (3 / 4 : ℝ))) *
        (B (2 * j - 1) * ((1 / 2 : ℝ) * Real.sqrt (a (2 * j - 1))) ^ p) =
        (2 : ℝ) ^ (3 * (j : ℝ) - 15 / 4) := by
      rw [show |f (2 * j)| ^ p = (2 : ℝ) ^ (-((12 * j ^ 2 + 3 * j : ℕ) : ℝ)) from by
            rw [hf_even j, abs_of_pos (by positivity), ← Real.rpow_mul zero_le_two]
            congr 1; push_cast; norm_num [p]; ring,
        show B (2 * j - 1) = (2 : ℝ) ^ ((3 * (2 * j - 1) ^ 2 : ℕ) : ℝ) from by
            dsimp only [B]; rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, Real.rpow_natCast],
        Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _),
        show (Real.sqrt (a (2 * j - 1))) ^ p =
            (2 : ℝ) ^ (-(((9 / 2 : ℝ) * ((2 * j - 1 : ℕ) : ℝ) ^ 2))) from by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (ha_pos _).le, ha_pow,
              ← Real.rpow_mul zero_le_two]; congr 1; push_cast; norm_num [p]; ring,
        show a (2 * j) ^ (3 / 4 : ℝ) =
            (2 : ℝ) ^ (-(((9 / 2 : ℝ) * ((2 * j : ℕ) : ℝ) ^ 2))) from by
            rw [ha_pow, ← Real.rpow_mul zero_le_two]; congr 1; push_cast; ring,
        show (1 / 2 : ℝ) ^ p = (2 : ℝ) ^ (-(3 / 2 : ℝ)) from by
            rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
            norm_num [p],
        div_eq_mul_inv, mul_inv_rev, ← Real.rpow_neg zero_le_two, ← Real.rpow_neg zero_le_two]
      repeat rw [← Real.rpow_add zero_lt_two]
      congr 1; have hcast : ((2 * j - 1 : ℕ) : ℝ) = 2 * (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      push_cast; rw [hcast]; ring
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * (j : ℝ) - 15 / 4) := by
      have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
    linarith [hT_lb, hpow2]
  have hnot_sum : ¬ Summable (T f) := fun hsum ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hsum.tendsto_atTop_zero.comp
      (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦ by omega⟩ :
        Tendsto (fun j : ℕ ↦ 2 * j) atTop atTop)) (1 / 2) (by norm_num)
    have hlt := hN (max N 2) (le_max_left _ _); have hge := hT_div (max N 2) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, Function.comp_apply, abs_of_nonneg (zero_le_one.trans hge)] at hlt
    linarith
  refine ⟨G, m, p, σ, f, hm_pos, hp1, by norm_num, natPathGraph_isConnected B hB_pos,
    natPathGraph_isLocallyFinite B hB_pos, hσ_int, hclosed, hdeg, hδ_pos,
    inFormalDomain_of_bdd G hp1.le hδ_bdd, inFormalDomain_of_bdd G (by norm_num) hδ_bdd,
    hsup, hf_H01p, ?_, fun ⟨_, _, hC⟩ ↦ hnot_sum (hC f hf_H01p).1⟩
  rintro ⟨_, hfG⟩; apply hnot_sum
  refine ((memEllP_iff_summable hm_pos p _).mp hfG.2).congr fun x ↦ ?_
  have hsqrt_pos : 0 < Real.sqrt (@delta ℕ σ 2 x) := Real.sqrt_pos.mpr (hδ_pos x)
  have hgrad_nn : 0 ≤ pGrad G m p (fun y ↦ Real.sqrt (@delta ℕ σ 2 y)) x := pGrad_nonneg _ _ _ _ _
  have hrpow : Real.sqrt (@delta ℕ σ 2 x) ^ p = @delta ℕ σ 2 x ^ (p / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hδ_pos x).le]; ring_nf
  simp only [T]; rw [abs_mul, abs_of_nonneg (div_nonneg hgrad_nn hsqrt_pos.le),
    Real.mul_rpow (div_nonneg hgrad_nn hsqrt_pos.le) (abs_nonneg (f x)),
    Real.div_rpow hgrad_nn hsqrt_pos.le, hrpow]; ring

end ErrataCounterexample

section NonVacuity

open scoped H1p

/-- Nondegenerate joint witness on `ℕ` for `p = 2`: `G` has unbounded vertex degrees
`deg(n) = 4^{n-1} + 4^n`, constant vertex measure `m(n) = 2`, $2$-intrinsic path metric `σ`,
closed nonempty Cauchy boundary, bounded degree ratio on superlevel sets of `δ = delta ℕ 4`,
`0 ≤ pLaplacian G m 2 δ`, adjacent ratio bound `δ(x)/δ(y) ≤ 2`, lower gradient bound
`1 / 2 ≤ pGrad G m 2 δ`, and a nonzero `f ∈ H_0^{1,2}(ℕ, m)` satisfying `f / δ ∈ ℓ^2` and
`MemEllPPGradDiv G m 2 (fun x ↦ Real.sqrt (δ x)) f`. -/
theorem exists_nondegenerate_harris_hardy_witness :
    ∃ (G : WeightedGraph ℕ) (m : ℕ → ℝ) (p : ℝ) (σ : PseudoMetricSpace ℕ) (D : ℝ) (f : ℕ → ℝ),
      (∀ x, 0 < m x) ∧ 1 < p ∧ 0 < D ∧ G.IsConnected ∧ G.IsLocallyFinite ∧
      @IsPIntrinsic ℕ G m p σ ∧
      @IsClosed (@UniformSpace.Completion ℕ σ.toUniformSpace)
        (@UniformSpace.toTopologicalSpace _
          (@UniformSpace.Completion.uniformSpace ℕ σ.toUniformSpace))
        (@cauchyBoundary ℕ σ) ∧
      (@cauchyBoundary ℕ σ).Nonempty ∧
      (∀ ε > 0, ∀ S ⊆ {x | ε ≤ @delta ℕ σ D x},
        @Bornology.IsBounded ℕ σ.toBornology S →
          ∃ C : ℝ, ∀ x ∈ S, G.deg x ≤ C * m x) ∧
      (∀ x, (0 : ℝ) ≤ pLaplacian G m p (@delta ℕ σ D) x) ∧
      (∃ K' : ℝ, ∀ x y, G.Adj x y → @delta ℕ σ D x / @delta ℕ σ D y ≤ K') ∧
      (∃ c₀ > 0, ∀ x, c₀ ≤ pGrad G m p (@delta ℕ σ D) x) ∧
      f ≠ 0 ∧ InH01p G m p f ∧
      MemEllP m p (fun x ↦ f x / @delta ℕ σ D x) ∧
      MemEllPPGradDiv G m p (fun x ↦ Real.sqrt (@delta ℕ σ D x)) f := by
  let B : ℕ → ℝ := fun n ↦ (4 : ℝ) ^ n; have hB_pos : ∀ n, 0 < B n := fun n ↦ by positivity
  let G := natPathGraph B (fun n ↦ (hB_pos n).le)
  let m : ℕ → ℝ := fun _ ↦ 2; have hm_pos : ∀ x, 0 < m x := fun _ ↦ by norm_num
  let p : ℝ := 2; let a : ℕ → ℝ := fun n ↦ (2⁻¹ : ℝ) ^ n
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by positivity
  have ha_sum : Summable a := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have ha_tsum : ∑' r, a r = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  let σM := natPathMetric B hB_pos a ha_pos; let σ := σM.toPseudoMetricSpace
  have hδ_eq : ∀ k, @delta ℕ σ 4 k = 2 * (2⁻¹ : ℝ) ^ k := fun k ↦ by
    rw [delta_natPath_eq B hB_pos a ha_pos ha_sum (by linarith)]
    simp only [a, pow_add, tsum_mul_left, ha_tsum]; ring
  have hBa_sq : ∀ k, B k * a k ^ 2 = 1 := fun k ↦ by
    dsimp only [B, a]; rw [inv_pow,
      show (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      ← mul_pow, mul_inv_cancel₀ (pow_ne_zero k (by norm_num)), one_pow]
  have hσ_int : @IsPIntrinsic ℕ G m p σ :=
    isPIntrinsic_natPath B hB_pos a ha_pos hm_pos (by norm_num) fun n ↦ by
      rw [show p = 2 by rfl]; simp only [Real.rpow_two, hBa_sq, m]
      by_cases hn : n = 0
      · simp [hn]
      · simp [hn]; norm_num
  have hclosed := isClosed_natPath_cauchyBoundary B hB_pos a ha_pos
  have hne_bd : (@cauchyBoundary ℕ σ).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hempty ↦ by
    have h4 := delta_eq_of_cauchyBoundary_empty ℕ (by norm_num : (0 : ℝ) ≤ 4) hempty 0
    have h2 := hδ_eq 0; norm_num at h2 h4; linarith
  have hdeg : ∀ ε > 0, ∀ S ⊆ {x | ε ≤ @delta ℕ σ 4 x},
      @Bornology.IsBounded ℕ σ.toBornology S → ∃ C : ℝ, ∀ x ∈ S, G.deg x ≤ C * m x :=
    fun ε hε S hS _ ↦ natPath_deg_bdd_of_tendsto_zero B hB_pos hm_pos (fun ε' hε' ↦ by
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε' / 2)
        (by norm_num : (2⁻¹ : ℝ) < 1)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hk
      rw [hδ_eq k]; linarith) ε hε S hS
  have hsup : ∀ x, (0 : ℝ) ≤ pLaplacian G m p (@delta ℕ σ 4) x :=
    natPath_pLaplacian_nonneg B (fun n ↦ (hB_pos n).le) hm_pos ha_pos (fun k ↦ by
      rw [hδ_eq k, hδ_eq (k + 1), pow_succ]; dsimp only [a]; ring) fun k ↦ by
        rw [show p - 1 = 1 by norm_num [p], Real.rpow_one, Real.rpow_one]
        have hmul : ∀ j, B j * a j = (2 : ℝ) ^ j := fun j ↦ by
          dsimp only [B, a]; rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_assoc, ← mul_pow,
            mul_inv_cancel₀ (by norm_num), one_pow, mul_one]
        rw [hmul k, hmul (k + 1), pow_succ]; linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) k]
  have hratio : ∃ K' : ℝ, ∀ x y, G.Adj x y → @delta ℕ σ 4 x / @delta ℕ σ 4 y ≤ K' :=
    ⟨2, fun x y hadj ↦ by
      rw [natPathGraph_adj_iff B hB_pos] at hadj; rw [hδ_eq x, hδ_eq y]
      rcases hadj with rfl | rfl <;> rw [pow_succ] <;> field_simp <;> norm_num⟩
  have hc0 : ∃ c₀ > 0, ∀ x, c₀ ≤ pGrad G m p (@delta ℕ σ 4) x := ⟨1 / 2, by norm_num, fun x ↦ by
    have hmul := natPath_pGrad_rpow_mul B hB_pos hm_pos (by norm_num : (0 : ℝ) < p) (@delta ℕ σ 4) x
    change pGrad G m p (@delta ℕ σ 4) x ^ p * m x = _ at hmul
    simp_rw [show p = 2 by rfl, Real.rpow_two] at hmul
    rw [show m x = 2 by rfl, tsum_natPathWeight_mul] at hmul
    have hnn : 0 ≤
        if x = 0 then 0 else B (x - 1) * |@delta ℕ σ 4 x - @delta ℕ σ 4 (x - 1)| ^ 2 := by
      split_ifs <;> [exact le_rfl; exact mul_nonneg (hB_pos _).le (sq_nonneg _)]
    have hsucc_eq : B x * |@delta ℕ σ 4 x - @delta ℕ σ 4 (x + 1)| ^ 2 = 1 := by
      have hsub : 2 * (2⁻¹ : ℝ) ^ x - 2 * ((2⁻¹ : ℝ) ^ x * 2⁻¹) = (2⁻¹ : ℝ) ^ x := by ring
      rw [hδ_eq x, hδ_eq (x + 1), pow_succ (2⁻¹ : ℝ), hsub,
        abs_of_nonneg (pow_nonneg (by norm_num) _)]
      exact hBa_sq x
    have hge : 1 ≤ pGrad G m 2 (@delta ℕ σ 4) x ^ 2 * 2 := by
      change 1 ≤ pGrad G m p (@delta ℕ σ 4) x ^ 2 * 2
      rw [hmul, hsucc_eq]; exact le_add_of_nonneg_left hnn
    exact le_of_sq_le_sq (show (1 / 2 : ℝ) ^ 2 ≤ pGrad G m p (@delta ℕ σ 4) x ^ 2 by
      change (1 / 2 : ℝ) ^ 2 ≤ pGrad G m 2 (@delta ℕ σ 4) x ^ 2; linarith [hge])
      (pGrad_nonneg _ _ _ _ _)⟩
  let f : ℕ → ℝ := fun k ↦ (4⁻¹ : ℝ) ^ k
  have hf_ne0 : f ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; norm_num [f] at this
  have hf_mem : MemEllP m p f := (memEllP_iff_summable hm_pos p _).mpr <|
    Summable.congr ((summable_geometric_of_lt_one (by norm_num)
      (by norm_num : (16⁻¹ : ℝ) < 1)).mul_left 2) fun k ↦ by
      dsimp only [f, p, m]; rw [abs_of_nonneg (pow_nonneg (by norm_num) _), Real.rpow_two,
        ← pow_mul, pow_mul', show ((4⁻¹ : ℝ) ^ 2) = 16⁻¹ by norm_num]; ring
  have hf_edge : Summable fun n ↦ B n * |f n - f (n + 1)| ^ p :=
    Summable.congr ((summable_geometric_of_lt_one (by norm_num)
      (by norm_num : (4⁻¹ : ℝ) < 1)).mul_left (9 / 16)) fun n ↦ by
      dsimp only [B, f, p]
      rw [pow_succ, show (4⁻¹ : ℝ) ^ n - (4⁻¹ : ℝ) ^ n * 4⁻¹ = (3 / 4 : ℝ) * (4⁻¹ : ℝ) ^ n by ring,
        abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)), Real.rpow_two,
        mul_pow]
      have hmul : (4 : ℝ) ^ n * ((4⁻¹ : ℝ) ^ n) ^ 2 = (4⁻¹ : ℝ) ^ n := by
        rw [sq, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
      linarith [hmul]
  have hf_div : MemEllP m p (fun x ↦ f x / @delta ℕ σ 4 x) :=
    (memEllP_iff_summable hm_pos p _).mpr <|
    Summable.congr ((summable_geometric_of_lt_one (by norm_num)
      (by norm_num : (4⁻¹ : ℝ) < 1)).mul_left (1 / 2)) fun x ↦ by
      rw [hδ_eq x]; dsimp only [f, p, m]
      rw [abs_of_nonneg (div_nonneg (pow_nonneg (by norm_num) _)
          (mul_nonneg zero_le_two (pow_nonneg (by norm_num) _))), Real.rpow_two, div_pow, mul_pow,
        show (4⁻¹ : ℝ) ^ x = ((2⁻¹ : ℝ) ^ x) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      field_simp
  have hf_H01p : InH01p G m p f := inH01p_of_div_delta G hm_pos (by norm_num) (by norm_num) hσ_int
    hclosed hdeg ⟨(hasFiniteEnergy_iff_summable G (by norm_num : (0 : ℝ) < p) f).mpr
      (summable_natPath_pair B (fun k ↦ (hB_pos k).le) (fun x y ↦ |f x - f y| ^ p)
        (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hf_edge
        (hf_edge.congr fun n ↦ by rw [abs_sub_comm])), hf_mem⟩ hf_div
  exact ⟨G, m, p, σ, 4, f, hm_pos, by norm_num, by norm_num, natPathGraph_isConnected B hB_pos,
    natPathGraph_isLocallyFinite B hB_pos, hσ_int, hclosed, hne_bd, hdeg, hsup, hratio, hc0,
    hf_ne0, hf_H01p, hf_div, (inH01p_iff_memEllPPGradDiv_sqrt_of_two_le G hm_pos le_rfl
      (by norm_num) hσ_int hclosed hdeg ⟨∅, 0, Set.finite_empty, fun x _ ↦ by
        simpa using hsup x⟩ f).mp hf_H01p |>.2⟩

end NonVacuity

end Papers.arxiv_2303_07092
