module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignesh Kothapalli, Tom Tirer, Joan Bruna,
   "A Neural Collapse Perspective on Feature Evolution in Graph Neural Networks",
   arXiv:2307.01951 (v2), https://arxiv.org/abs/2307.01951. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01951.Defs
public import PaperLib.Probability.Percolation.BernoulliProduct
public import PaperLib.Combinatorics.SimpleGraph.RandomGraph
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rare-Event Analysis and Disproof of Theorem 3.2 (`thm:rare_event`) in SSBM

Formalizes the canonical simple and self-loop Symmetric Stochastic Block Model (SSBM)
distributions, the sound Appendix E (`camera_ready.tex:1614-1714`) off-diagonal bipartite block
equal-neighbor-count bounds, finite-`N` (`N = 4`) and asymptotic (`∀ N₀, ∃ N ≥ N₀`)
standard-Lean-axioms disproofs of `thm:rare_event` (`camera_ready.tex:555-564`,
`eq:tight_desired_neighbor_prob_bound` at `camera_ready.tex:561`), and a joint non-vacuity
witness for the standing SSBM hypotheses.

All declarations live strictly inside `namespace Papers.«arxiv-2307.01951»`.
-/

public section

namespace Papers.arxiv_2307_01951

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators Finset

/-! ### 1. Canonical SSBM Probability Distributions (Simple and Self-Loop) -/

/-- Edge probability profile for the self-loop SSBM on `Sym2 (Fin C × Fin n)`: `p` within
communities (`u.1 = v.1`) and `q` across distinct communities (`u.1 ≠ v.1`). -/
def ssbmLoopEdgeProb (C n : ℕ) (p q : unitInterval) :
    Sym2 (Fin C × Fin n) → unitInterval :=
  Sym2.lift ⟨fun u v ↦ if u.1 = v.1 then p else q, fun u v ↦ by simp [eq_comm]⟩

theorem ssbmLoopEdgeProb_def (C n : ℕ) (p q : unitInterval) (e : Sym2 (Fin C × Fin n)) :
    ssbmLoopEdgeProb C n p q e =
      Sym2.lift ⟨fun u v ↦ if u.1 = v.1 then p else q, fun u v ↦ by simp [eq_comm]⟩ e := by
  unfold ssbmLoopEdgeProb; rfl

@[simp]
theorem ssbmLoopEdgeProb_mk (C n : ℕ) (p q : unitInterval) (u v : Fin C × Fin n) :
    ssbmLoopEdgeProb C n p q s(u, v) = if u.1 = v.1 then p else q := by
  unfold ssbmLoopEdgeProb; rfl

/-- Edge probability profile for the simple-graph SSBM on non-diagonal pairs of
`Fin C × Fin n`: `p` within communities and `q` across distinct communities. -/
def ssbmEdgeProb (C n : ℕ) (p q : unitInterval) :
    {e : Sym2 (Fin C × Fin n) // ¬ e.IsDiag} → unitInterval :=
  fun e ↦ ssbmLoopEdgeProb C n p q e.1

theorem ssbmEdgeProb_def (C n : ℕ) (p q : unitInterval)
    (e : {e : Sym2 (Fin C × Fin n) // ¬ e.IsDiag}) :
    ssbmEdgeProb C n p q e = ssbmLoopEdgeProb C n p q e.1 := by
  unfold ssbmEdgeProb; rfl

@[simp]
theorem ssbmEdgeProb_apply (C n : ℕ) (p q : unitInterval)
    (e : {e : Sym2 (Fin C × Fin n) // ¬ e.IsDiag}) :
    ssbmEdgeProb C n p q e = ssbmLoopEdgeProb C n p q e.1 := by
  unfold ssbmEdgeProb; rfl

theorem ssbmEdgeProb_mk (C n : ℕ) (p q : unitInterval) (u v : Fin C × Fin n)
    (h : ¬ s(u, v).IsDiag) :
    ssbmEdgeProb C n p q ⟨s(u, v), h⟩ = if u.1 = v.1 then p else q := by
  simp

/-- Simple-graph SSBM probability measure `SSBM(C * n, C, p, q)` on
`SimpleGraph (Fin C × Fin n)`. -/
noncomputable def ssbmSimpleMeasure (C n : ℕ) (p q : unitInterval) :
    Measure (SimpleGraph (Fin C × Fin n)) :=
  (bernoulliProdMeasure (ssbmEdgeProb C n p q)).map
    (edgeBoolMeasurableEquiv (Fin C × Fin n))

theorem ssbmSimpleMeasure_def (C n : ℕ) (p q : unitInterval) :
    ssbmSimpleMeasure C n p q =
      (bernoulliProdMeasure (ssbmEdgeProb C n p q)).map
        (edgeBoolMeasurableEquiv (Fin C × Fin n)) := by
  unfold ssbmSimpleMeasure; rfl

scoped instance instIsProbabilityMeasureSsbmSimpleMeasure (C n : ℕ) (p q : unitInterval) :
    IsProbabilityMeasure (ssbmSimpleMeasure C n p q) := by
  rw [ssbmSimpleMeasure_def]
  exact ⟨by
    rw [Measure.map_apply (edgeBoolMeasurableEquiv (Fin C × Fin n)).measurable .univ,
      Set.preimage_univ, measure_univ]⟩

theorem ssbmSimpleMeasure_real_apply (C n : ℕ) (p q : unitInterval)
    (A : Set (SimpleGraph (Fin C × Fin n))) :
    (ssbmSimpleMeasure C n p q).real A =
      (bernoulliProdMeasure (ssbmEdgeProb C n p q)).real
        (edgeBoolEquiv (Fin C × Fin n) ⁻¹' A) := by
  have hm : MeasurableSet A := by
    rw [show (MeasurableSet A) = @MeasurableSet _ ⊤ A from
      congrArg (fun m ↦ @MeasurableSet _ m A) (measurableSpace_simpleGraph_eq_top _)]
    trivial
  rw [ssbmSimpleMeasure_def, measureReal_def,
    Measure.map_apply (edgeBoolMeasurableEquiv (Fin C × Fin n)).measurable hm,
    ← measureReal_def]
  rfl

/-- Self-loop SSBM probability measure on symmetric Boolean adjacency configurations
`Sym2 (Fin C × Fin n) → Bool`. -/
noncomputable def ssbmLoopMeasure (C n : ℕ) (p q : unitInterval) :
    Measure (Sym2 (Fin C × Fin n) → Bool) :=
  bernoulliProdMeasure (ssbmLoopEdgeProb C n p q)

theorem ssbmLoopMeasure_def (C n : ℕ) (p q : unitInterval) :
    ssbmLoopMeasure C n p q = bernoulliProdMeasure (ssbmLoopEdgeProb C n p q) := by
  unfold ssbmLoopMeasure; rfl

scoped instance instIsProbabilityMeasureSsbmLoopMeasure (C n : ℕ) (p q : unitInterval) :
    IsProbabilityMeasure (ssbmLoopMeasure C n p q) := by
  rw [ssbmLoopMeasure_def]; infer_instance

/-- Real symmetric adjacency matrix associated to a self-loop edge configuration
`ω : Sym2 (Fin C × Fin n) → Bool`. -/
noncomputable def loopAdjMatrix {C n : ℕ} (ω : Sym2 (Fin C × Fin n) → Bool) :
    Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ :=
  Matrix.of fun u v ↦ if ω s(u, v) then 1 else 0

@[simp]
theorem loopAdjMatrix_apply {C n : ℕ} (ω : Sym2 (Fin C × Fin n) → Bool)
    (u v : Fin C × Fin n) :
    loopAdjMatrix ω u v = if ω s(u, v) then 1 else 0 := by
  unfold loopAdjMatrix; rfl

/-- Condition **C** for self-loop adjacency configurations (`camera_ready.tex:1728-1736`,
self-edge footnote at `camera_ready.tex:330`). -/
def loopCondC {C n : ℕ} (ω : Sym2 (Fin C × Fin n) → Bool) : Prop :=
  MatrixSatisfiesCondC (normalizedAdj (loopAdjMatrix ω))

theorem loopCondC_def {C n : ℕ} (ω : Sym2 (Fin C × Fin n) → Bool) :
    loopCondC ω ↔ MatrixSatisfiesCondC (normalizedAdj (loopAdjMatrix ω)) := by
  unfold loopCondC; rfl

/-- Single-block binomial power sum `∑_{t=0}^n (C(n, t) r^t (1 - r)^{n - t})^n` from
`eq:tight_desired_neighbor_prob_bound` (`camera_ready.tex:561`). -/
def ssbmBlockBound (n : ℕ) (r : ℝ) : ℝ :=
  ∑ t ∈ Finset.range (n + 1), ((n.choose t : ℝ) * r ^ t * (1 - r) ^ (n - t)) ^ n

theorem ssbmBlockBound_def (n : ℕ) (r : ℝ) :
    ssbmBlockBound n r =
      ∑ t ∈ Finset.range (n + 1), ((n.choose t : ℝ) * r ^ t * (1 - r) ^ (n - t)) ^ n := by
  unfold ssbmBlockBound; rfl

/-- Claimed rare-event upper bound expression (`thm:rare_event`, `camera_ready.tex:555-564`,
`eq:tight_desired_neighbor_prob_bound` at `camera_ready.tex:561`). -/
def thmRareEventRHS (C n : ℕ) (q : ℝ) : ℝ :=
  ssbmBlockBound n q ^ (C * (C - 1) / 2)

theorem thmRareEventRHS_def (C n : ℕ) (q : ℝ) :
    thmRareEventRHS C n q =
      (∑ t ∈ Finset.range (n + 1),
        ((n.choose t : ℝ) * q ^ t * (1 - q) ^ (n - t)) ^ n) ^ (C * (C - 1) / 2) := by
  unfold thmRareEventRHS ssbmBlockBound; rfl

/-! ### 2. Appendix E Off-Diagonal Bipartite Block Bounds (`camera_ready.tex:1654-1674`) -/

private lemma bernoulliProdMeasure_real_iInter_domRestrict {α ι : Type*}
    (p : ι → unitInterval) (K : Finset α) (S : α → Set ι)
    (hdisj : (K : Set α).PairwiseDisjoint S)
    (B : ∀ k : α, Set (S k → Bool)) (hB : ∀ k ∈ K, MeasurableSet (B k)) :
    (bernoulliProdMeasure p).real
        (⋂ k ∈ K, (fun ω : ι → Bool ↦ (S k).domRestrict ω) ⁻¹' B k) =
      ∏ k ∈ K, (bernoulliProdMeasure (fun i : S k ↦ p i)).real (B k) := by
  classical
  induction K using Finset.induction with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha]
    let U : Set ι := ⋃ k ∈ s, S k
    have hdisj_aU : Disjoint (S a) U := by
      refine Set.disjoint_iUnion₂_right.mpr fun k hk ↦ ?_
      refine hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hk)) ?_
      rintro rfl
      exact ha hk
    let B_U : Set (U → Bool) :=
      ⋂ k : s,
        (fun (z : U → Bool) (i : S k.1) ↦ z ⟨i.1, Set.mem_biUnion k.2 i.2⟩) ⁻¹' B k.1
    have hpre_U : (⋂ k ∈ s, (fun ω : ι → Bool ↦ (S k).domRestrict ω) ⁻¹' B k) =
        (fun ω : ι → Bool ↦ U.domRestrict ω) ⁻¹' B_U := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, B_U, Set.domRestrict, Subtype.forall]
      rfl
    have hm_a : MeasurableSet (B a) := hB a (Finset.mem_insert_self a s)
    have hm_U : MeasurableSet B_U := by
      refine MeasurableSet.iInter fun k ↦ ?_
      refine (hB k.1 (Finset.mem_insert_of_mem k.2)).preimage ?_
      exact Measurable.of_eval fun i ↦ measurable_pi_apply _
    have hind : IndepFun (fun ω : ι → Bool ↦ (S a).domRestrict ω)
        (fun ω : ι → Bool ↦ U.domRestrict ω) (bernoulliProdMeasure p) :=
      indepFun_domRestrict_bernoulliProdMeasure p hdisj_aU
    have hinter_mul := hind.measure_inter_preimage_eq_mul (B a) B_U hm_a hm_U
    have hinter_real :
        (bernoulliProdMeasure p).real
            ((fun ω : ι → Bool ↦ (S a).domRestrict ω) ⁻¹' B a ∩
              (fun ω : ι → Bool ↦ U.domRestrict ω) ⁻¹' B_U) =
          (bernoulliProdMeasure p).real ((fun ω : ι → Bool ↦ (S a).domRestrict ω) ⁻¹' B a) *
            (bernoulliProdMeasure p).real ((fun ω : ι → Bool ↦ U.domRestrict ω) ⁻¹' B_U) := by
      rw [measureReal_def, measureReal_def, measureReal_def, hinter_mul, ENNReal.toReal_mul]
    have hm_dom_a : Measurable ((S a).domRestrict : (ι → Bool) → S a → Bool) :=
      Measurable.of_eval fun i : S a ↦ measurable_pi_apply i.1
    have hfirst : (bernoulliProdMeasure p).real ((S a).domRestrict ⁻¹' B a) =
        (bernoulliProdMeasure (fun i : S a ↦ p i)).real (B a) := by
      rw [measureReal_def, ← Measure.map_apply hm_dom_a hm_a,
        map_domRestrict_bernoulliProdMeasure, ← measureReal_def]
    rw [hpre_U, hinter_real, hfirst, ← hpre_U]
    congr 1
    exact ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))
      (fun k hk ↦ hB k (Finset.mem_insert_of_mem hk))

private lemma bernoulliHomMeasure_real_card_eq (n t : ℕ) (r : unitInterval) :
    (bernoulliHomMeasure (Fin n) r).real
        {f : Fin n → Bool | (Finset.univ.filter fun j ↦ f j = true).card = t} =
      (n.choose t : ℝ) * (r : ℝ) ^ t * (1 - (r : ℝ)) ^ (n - t) := by
  classical
  let F : Finset (Fin n → Bool) :=
    Finset.univ.filter fun f ↦ (Finset.univ.filter fun j ↦ f j = true).card = t
  have hset : {f : Fin n → Bool | (Finset.univ.filter fun j ↦ f j = true).card = t} =
      (F : Set (Fin n → Bool)) := by
    ext f; simp [F]
  rw [hset, bernoulliHomMeasure_def, bernoulliProdMeasure_real_apply_finset]
  have hterm : ∀ f ∈ F,
      (∏ j : Fin n, (r : ℝ) ^ (f j).toNat * (1 - (r : ℝ)) ^ (1 - (f j).toNat)) =
        (r : ℝ) ^ t * (1 - (r : ℝ)) ^ (n - t) := by
    intro f hf
    let T : Finset (Fin n) := Finset.univ.filter fun j ↦ f j = true
    have hT_card : T.card = t := (Finset.mem_filter.mp hf).2
    have hTc_card : (Finset.univ \ T).card = n - t := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin,
        hT_card]
    have hprod_split :
        (∏ j : Fin n, (r : ℝ) ^ (f j).toNat * (1 - (r : ℝ)) ^ (1 - (f j).toNat)) =
          (∏ j ∈ T, (r : ℝ) ^ (f j).toNat * (1 - (r : ℝ)) ^ (1 - (f j).toNat)) *
            (∏ j ∈ Finset.univ \ T,
              (r : ℝ) ^ (f j).toNat * (1 - (r : ℝ)) ^ (1 - (f j).toNat)) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ T), mul_comm]
    rw [hprod_split]
    have hT_prod :
        (∏ j ∈ T, (r : ℝ) ^ (f j).toNat * (1 - (r : ℝ)) ^ (1 - (f j).toNat)) = (r : ℝ) ^ t := by
      have h1 : ∀ j ∈ T, (r : ℝ) ^ (f j).toNat * (1 - (r : ℝ)) ^ (1 - (f j).toNat) = (r : ℝ) := by
        intro j hj
        have hfj : f j = true := (Finset.mem_filter.mp hj).2
        simp [hfj]
      rw [Finset.prod_congr rfl h1, Finset.prod_const, hT_card]
    have hTc_prod :
        (∏ j ∈ Finset.univ \ T, (r : ℝ) ^ (f j).toNat * (1 - (r : ℝ)) ^ (1 - (f j).toNat)) =
          (1 - (r : ℝ)) ^ (n - t) := by
      have h1 : ∀ j ∈ Finset.univ \ T,
          (r : ℝ) ^ (f j).toNat * (1 - (r : ℝ)) ^ (1 - (f j).toNat) = 1 - (r : ℝ) := by
        intro j hj
        have hjn : f j ≠ true := by
          intro htrue
          exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, htrue⟩)
        have hfj : f j = false := Bool.eq_false_iff.mpr hjn
        simp [hfj]
      rw [Finset.prod_congr rfl h1, Finset.prod_const, hTc_card]
    rw [hT_prod, hTc_prod]
  have hF_card : F.card = n.choose t := by
    have hpow_card :
        ((Finset.univ : Finset (Fin n)).powersetCard t).card = n.choose t := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [← hpow_card]
    refine Finset.card_bij (fun f _ ↦ Finset.univ.filter fun j ↦ f j = true) ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩
    · intro f₁ _ f₂ _ hfeq
      ext j
      have hj : j ∈ (Finset.univ.filter fun k ↦ f₁ k = true) ↔
          j ∈ (Finset.univ.filter fun k ↦ f₂ k = true) := by rw [hfeq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      cases h1 : f₁ j <;> cases h2 : f₂ j <;> simp_all
    · intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨_, hTc⟩
      refine ⟨fun j ↦ decide (j ∈ T), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp [hTc]
      · ext j; simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hF_card]
  ring

private lemma bernoulliHomMeasure_prod_real_forall_card_eq (n t : ℕ) (r : unitInterval) :
    (bernoulliHomMeasure (Fin n × Fin n) r).real
        {ω : Fin n × Fin n → Bool |
          ∀ i : Fin n, (Finset.univ.filter fun j : Fin n ↦ ω (i, j) = true).card = t} =
      ((n.choose t : ℝ) * (r : ℝ) ^ t * (1 - (r : ℝ)) ^ (n - t)) ^ n := by
  classical
  let S : Fin n → Set (Fin n × Fin n) := fun i ↦ {p | p.1 = i}
  have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint S := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro ⟨a, b⟩ ha hb
    exact hne (ha.symm.trans hb)
  let e : ∀ i : Fin n, Fin n ≃ S i := fun i ↦
    { toFun := fun j ↦ ⟨(i, j), rfl⟩
      invFun := fun p ↦ p.1.2
      left_inv := fun j ↦ rfl
      right_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by cases hab; rfl }
  let B₀ : Set (Fin n → Bool) :=
    {f | (Finset.univ.filter fun j : Fin n ↦ f j = true).card = t}
  let B' : ∀ i : Fin n, Set (S i → Bool) :=
    fun i ↦ (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (e i)).symm ⁻¹' B₀
  have hB' : ∀ i ∈ (Finset.univ : Finset (Fin n)), MeasurableSet (B' i) := fun i _ ↦ by
    rw [measurableSpace_pi_bool_eq_top]; trivial
  have hpre' :
      {ω : Fin n × Fin n → Bool |
        ∀ i : Fin n, (Finset.univ.filter fun j : Fin n ↦ ω (i, j) = true).card = t} =
        ⋂ i ∈ (Finset.univ : Finset (Fin n)),
          (fun ω : Fin n × Fin n → Bool ↦ (S i).domRestrict ω) ⁻¹' B' i := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, true_implies, Set.mem_preimage,
      B', B₀]
    refine forall_congr' fun i ↦ ?_
    have hfun :
        ((MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (e i)).symm ((S i).domRestrict ω)) =
          fun j : Fin n ↦ ω (i, j) := by
      ext j
      change (Equiv.piCongrLeft (fun _ ↦ Bool) (e i)).symm ((S i).domRestrict ω) j = ω (i, j)
      simp [Equiv.piCongrLeft_symm_apply, e, Set.domRestrict]
    rw [hfun]
  rw [hpre', bernoulliHomMeasure_def,
    bernoulliProdMeasure_real_iInter_domRestrict _ _ S hdisj B' hB']
  have hrow : ∀ i : Fin n,
      (bernoulliProdMeasure (fun _ : S i ↦ r)).real (B' i) =
        (n.choose t : ℝ) * (r : ℝ) ^ t * (1 - (r : ℝ)) ^ (n - t) := by
    intro i
    have hm_map : (bernoulliHomMeasure (Fin n) r).map
        (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (e i)) =
        bernoulliProdMeasure (fun _ : S i ↦ r) := by
      rw [bernoulliHomMeasure_def]
      exact map_piCongrLeft_bernoulliProdMeasure (fun _ : S i ↦ r) (e i)
    rw [← hm_map, measureReal_def,
      Measure.map_apply (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (e i)).measurable
        (hB' i (Finset.mem_univ i)),
      ← measureReal_def]
    have hpreB : (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (e i)) ⁻¹' B' i = B₀ := by
      ext f; simp [B']
    rw [hpreB]
    exact bernoulliHomMeasure_real_card_eq n t r
  rw [Finset.prod_congr rfl fun i _ ↦ hrow i, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private lemma bernoulliProdMeasure_real_iInter_block_equal_count_le
    {α ι : Type*} (n : ℕ) (prob : ι → unitInterval) (q : unitInterval)
    (K : Finset α) (edge : α → Fin n × Fin n → ι)
    (hinj : ∀ k, Function.Injective (edge k))
    (hdisj : (K : Set α).PairwiseDisjoint (fun k ↦ Set.range (edge k)))
    (hprob : ∀ k ∈ K, ∀ p, prob (edge k p) = q) :
    (bernoulliProdMeasure prob).real
        {ω : ι → Bool | ∀ k ∈ K, ∃ t : Fin (n + 1), ∀ i : Fin n,
          (Finset.univ.filter fun j : Fin n ↦ ω (edge k (i, j)) = true).card = t} ≤
      ssbmBlockBound n (q : ℝ) ^ K.card := by
  classical
  let S : α → Set ι := fun k ↦ Set.range (edge k)
  let ek : ∀ k : α, Fin n × Fin n ≃ S k := fun k ↦ Equiv.ofInjective (edge k) (hinj k)
  let B₀ : Set (Fin n × Fin n → Bool) :=
    ⋃ t ∈ Finset.range (n + 1),
      {η : Fin n × Fin n → Bool |
        ∀ i : Fin n, (Finset.univ.filter fun j : Fin n ↦ η (i, j) = true).card = t}
  let B : ∀ k : α, Set (S k → Bool) :=
    fun k ↦ (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (ek k)).symm ⁻¹' B₀
  have hB : ∀ k ∈ K, MeasurableSet (B k) := fun k _ ↦ by
    rw [measurableSpace_pi_bool_eq_top]; trivial
  have hpre :
      {ω : ι → Bool | ∀ k ∈ K, ∃ t : Fin (n + 1), ∀ i : Fin n,
        (Finset.univ.filter fun j : Fin n ↦ ω (edge k (i, j)) = true).card = t} =
        ⋂ k ∈ K, (fun ω : ι → Bool ↦ (S k).domRestrict ω) ⁻¹' B k := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, B, B₀, Set.mem_iUnion,
      Finset.mem_range]
    refine forall₂_congr fun k _ ↦ ?_
    have hfun :
        ((MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (ek k)).symm ((S k).domRestrict ω)) =
          fun p : Fin n × Fin n ↦ ω (edge k p) := by
      ext p
      change (Equiv.piCongrLeft (fun _ ↦ Bool) (ek k)).symm ((S k).domRestrict ω) p =
        ω (edge k p)
      rw [Equiv.piCongrLeft_symm_apply]
      dsimp only [ek, Set.domRestrict]
      rw [Equiv.ofInjective_apply]
    rw [hfun]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t.1, t.2, ht⟩
    · rintro ⟨t, hlt, ht⟩
      exact ⟨⟨t, hlt⟩, ht⟩
  have hB₀_le : (bernoulliHomMeasure (Fin n × Fin n) q).real B₀ ≤ ssbmBlockBound n (q : ℝ) := by
    calc (bernoulliHomMeasure (Fin n × Fin n) q).real B₀
        ≤ ∑ t ∈ Finset.range (n + 1),
            (bernoulliHomMeasure (Fin n × Fin n) q).real
              {η : Fin n × Fin n → Bool |
                ∀ i : Fin n, (Finset.univ.filter fun j : Fin n ↦ η (i, j) = true).card = t} :=
          measureReal_biUnion_finset_le _ _
      _ = ssbmBlockBound n (q : ℝ) := by
          rw [ssbmBlockBound_def]
          exact Finset.sum_congr rfl fun t _ ↦
            bernoulliHomMeasure_prod_real_forall_card_eq n t q
  rw [hpre, bernoulliProdMeasure_real_iInter_domRestrict prob K S hdisj B hB]
  have hfac : ∀ k ∈ K, (bernoulliProdMeasure (fun i : S k ↦ prob i)).real (B k) ≤
      ssbmBlockBound n (q : ℝ) := by
    intro k hk
    have hm_map : (bernoulliHomMeasure (Fin n × Fin n) q).map
        (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (ek k)) =
        bernoulliProdMeasure (fun i : S k ↦ prob i) := by
      rw [bernoulliHomMeasure_def]
      convert map_piCongrLeft_bernoulliProdMeasure (fun i : S k ↦ prob i) (ek k)
      exact (hprob k hk _).symm
    rw [← hm_map, measureReal_def,
      Measure.map_apply (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (ek k)).measurable (hB k hk),
      ← measureReal_def]
    have hpreB : (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (ek k)) ⁻¹' B k = B₀ := by
      ext η; simp [B]
    rw [hpreB]
    exact hB₀_le
  have hprod_le : ∀ (s : Finset α),
      (∀ k ∈ s, (bernoulliProdMeasure (fun i : S k ↦ prob i)).real (B k) ≤
        ssbmBlockBound n (q : ℝ)) →
      ∏ k ∈ s, (bernoulliProdMeasure (fun i : S k ↦ prob i)).real (B k) ≤
        ssbmBlockBound n (q : ℝ) ^ s.card := by
    intro s hs
    induction s using Finset.induction with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat, pow_succ']
      have ha_le := hs a (Finset.mem_insert_self a t)
      have hss_nonneg : 0 ≤ ssbmBlockBound n (q : ℝ) := measureReal_nonneg.trans ha_le
      exact mul_le_mul ha_le (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
        (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg) hss_nonneg
  exact hprod_le K hfac

private def bipartiteSimpleEdge {C n : ℕ} (c c' : Fin C) (hc : c ≠ c')
    (p : Fin n × Fin n) : {e : Sym2 (Fin C × Fin n) // ¬ e.IsDiag} :=
  ⟨s((c, p.1), (c', p.2)), by simp [Sym2.mk_isDiag_iff, hc]⟩

private lemma bipartiteSimpleEdge_injective {C n : ℕ} (c c' : Fin C) (hc : c ≠ c') :
    Function.Injective (bipartiteSimpleEdge (n := n) c c' hc) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have h1 : s((c, i₁), (c', j₁)) = s((c, i₂), (c', j₂)) := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Prod.ext (Prod.ext_iff.mp ha).2 (Prod.ext_iff.mp hb).2
  · exact absurd (Prod.ext_iff.mp ha).1 hc

private lemma bipartiteSimpleEdge_disjoint {C n : ℕ}
    {c₁ c₁' c₂ c₂' : Fin C} (h₁ : c₁ < c₁') (h₂ : c₂ < c₂')
    (hne : (c₁, c₁') ≠ (c₂, c₂')) :
    Disjoint (Set.range (bipartiteSimpleEdge (n := n) c₁ c₁' h₁.ne))
      (Set.range (bipartiteSimpleEdge (n := n) c₂ c₂' h₂.ne)) := by
  rw [Set.disjoint_left]
  rintro e ⟨⟨i₁, j₁⟩, rfl⟩ ⟨⟨i₂, j₂⟩, heq⟩
  have h1 : s((c₂, i₂), (c₂', j₂)) = s((c₁, i₁), (c₁', j₁)) := congrArg Subtype.val heq
  rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hne (Prod.ext (Prod.ext_iff.mp ha).1.symm (Prod.ext_iff.mp hb).1.symm)
  · have hc₁ : c₂ = c₁' := (Prod.ext_iff.mp ha).1
    have hc₂ : c₂' = c₁ := (Prod.ext_iff.mp hb).1
    exact absurd (hc₁ ▸ hc₂ ▸ h₂) (lt_asymm h₁)

private lemma bipartiteLoopEdge_injective {C n : ℕ} (c c' : Fin C) (hc : c ≠ c') :
    Function.Injective (fun p : Fin n × Fin n ↦ s((c, p.1), (c', p.2))) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Prod.ext (Prod.ext_iff.mp ha).2 (Prod.ext_iff.mp hb).2
  · exact absurd (Prod.ext_iff.mp ha).1 hc

private lemma bipartiteLoopEdge_disjoint {C n : ℕ}
    {c₁ c₁' c₂ c₂' : Fin C} (h₁ : c₁ < c₁') (h₂ : c₂ < c₂')
    (hne : (c₁, c₁') ≠ (c₂, c₂')) :
    Disjoint (Set.range (fun p : Fin n × Fin n ↦ s((c₁, p.1), (c₁', p.2))))
      (Set.range (fun p : Fin n × Fin n ↦ s((c₂, p.1), (c₂', p.2)))) := by
  rw [Set.disjoint_left]
  rintro e ⟨⟨i₁, j₁⟩, rfl⟩ ⟨⟨i₂, j₂⟩, heq⟩
  rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hne (Prod.ext (Prod.ext_iff.mp ha).1.symm (Prod.ext_iff.mp hb).1.symm)
  · have hc₁ : c₂ = c₁' := (Prod.ext_iff.mp ha).1
    have hc₂ : c₂' = c₁ := (Prod.ext_iff.mp hb).1
    exact absurd (hc₁ ▸ hc₂ ▸ h₂) (lt_asymm h₁)

private lemma card_lt_pairs (C : ℕ) :
    Fintype.card {p : Fin C × Fin C // p.1 < p.2} = C * (C - 1) / 2 := by
  have hpow : ((Finset.univ : Finset (Fin C)).powersetCard 2).card = C * (C - 1) / 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
  rw [← hpow, ← Finset.card_univ]
  refine Finset.card_bij (fun p _ ↦ ({p.1.1, p.1.2} : Finset (Fin C))) ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, hab⟩ _
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair hab.ne⟩
  · rintro ⟨⟨a₁, b₁⟩, h₁⟩ _ ⟨⟨a₂, b₂⟩, h₂⟩ _ heq
    have ha₁ : a₁ ∈ ({a₂, b₂} : Finset (Fin C)) := by rw [← heq]; simp
    have hb₁ : b₁ ∈ ({a₂, b₂} : Finset (Fin C)) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁
    rcases ha₁ with rfl | rfl <;> rcases hb₁ with hba | rfl
    · exact absurd (hba ▸ h₁) (lt_irrefl _)
    · rfl
    · exact absurd h₁ (lt_asymm (hba ▸ h₂))
    · exact absurd h₁ (lt_irrefl _)
  · intro s hs
    rcases Finset.mem_powersetCard.mp hs with ⟨_, hcard⟩
    rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, rfl⟩
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact ⟨⟨(a, b), hlt⟩, Finset.mem_univ _, rfl⟩
    · refine ⟨⟨(b, a), hlt⟩, Finset.mem_univ _, ?_⟩
      ext x; simp [or_comm]

/-- Sound Appendix E single off-diagonal block bound (`camera_ready.tex:1654-1666`) for
`ssbmSimpleMeasure C n p q`: for distinct `c ≠ c'`, the probability that all `n` nodes in
class `c` have the same neighbor count in class `c'` is at most `ssbmBlockBound n q`. -/
theorem ssbmSimple_offDiagBlock_le (C n : ℕ) (p q : unitInterval) {c c' : Fin C}
    (hc : c ≠ c') :
    (ssbmSimpleMeasure C n p q).real
        {G : SimpleGraph (Fin C × Fin n) |
          ∃ t : Fin (n + 1), ∀ i : Fin n,
            (by classical exact
              (Finset.univ.filter fun j : Fin n ↦ G.Adj (c, i) (c', j)).card) = (t : ℕ)} ≤
      ssbmBlockBound n (q : ℝ) := by
  classical
  rw [ssbmSimpleMeasure_real_apply]
  let edge : Unit → Fin n × Fin n → {e : Sym2 (Fin C × Fin n) // ¬ e.IsDiag} :=
    fun _ ↦ bipartiteSimpleEdge c c' hc
  have hpre :
      edgeBoolEquiv (Fin C × Fin n) ⁻¹'
          {G : SimpleGraph (Fin C × Fin n) |
            ∃ t : Fin (n + 1), ∀ i : Fin n,
              (by classical exact
                (Finset.univ.filter fun j : Fin n ↦ G.Adj (c, i) (c', j)).card) = (t : ℕ)} =
        {ω | ∀ k ∈ (Finset.univ : Finset Unit), ∃ t : Fin (n + 1), ∀ i : Fin n,
          (Finset.univ.filter fun j : Fin n ↦ ω (edge k (i, j)) = true).card = t} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_univ, Unique.forall_iff]
    refine exists_congr fun t ↦ forall_congr' fun i ↦ ?_
    have hcard_eq :
        (by classical exact
          (Finset.univ.filter fun j : Fin n ↦
            (edgeBoolEquiv (Fin C × Fin n) ω).Adj (c, i) (c', j)).card) =
          (Finset.univ.filter fun j : Fin n ↦ ω (edge () (i, j)) = true).card := by
      convert congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
      simp only [edgeBoolEquiv_adj, edge, bipartiteSimpleEdge]
      exact ⟨fun ⟨_, hω⟩ ↦ hω, fun hω ↦ ⟨fun h ↦ hc (congrArg Prod.fst h), hω⟩⟩
    change _ = (t : ℕ) ↔ _ = (t : ℕ)
    rw [hcard_eq]
  rw [hpre]
  have hdisj : ((Finset.univ : Finset Unit) : Set Unit).PairwiseDisjoint
      (fun k ↦ Set.range (edge k)) := by
    intro k₁ _ k₂ _ hne
    exact absurd (Subsingleton.elim k₁ k₂) hne
  have hprob : ∀ k ∈ (Finset.univ : Finset Unit), ∀ x,
      ssbmEdgeProb C n p q (edge k x) = q := fun _ _ ⟨i, j⟩ ↦ by
    simp [edge, bipartiteSimpleEdge, hc]
  have hle := bernoulliProdMeasure_real_iInter_block_equal_count_le n
    (ssbmEdgeProb C n p q) q Finset.univ edge (fun _ ↦ bipartiteSimpleEdge_injective c c' hc)
    hdisj hprob
  simpa using hle

/-- Sound Appendix E joint off-diagonal block bound (`camera_ready.tex:1668-1674`) for
`ssbmSimpleMeasure C n p q` across all `C * (C - 1) / 2` pairs `c < c'`. -/
theorem ssbmSimple_allOffDiagBlocks_le (C n : ℕ) (p q : unitInterval) :
    (ssbmSimpleMeasure C n p q).real
        {G : SimpleGraph (Fin C × Fin n) |
          ∀ c c' : Fin C, c < c' → ∃ t : Fin (n + 1), ∀ i : Fin n,
            (by classical exact
              (Finset.univ.filter fun j : Fin n ↦ G.Adj (c, i) (c', j)).card) = (t : ℕ)} ≤
      ssbmBlockBound n (q : ℝ) ^ (C * (C - 1) / 2) := by
  classical
  rw [ssbmSimpleMeasure_real_apply]
  let α := {r : Fin C × Fin C // r.1 < r.2}
  let edge : α → Fin n × Fin n → {e : Sym2 (Fin C × Fin n) // ¬ e.IsDiag} :=
    fun r ↦ bipartiteSimpleEdge r.1.1 r.1.2 r.2.ne
  have hpre :
      edgeBoolEquiv (Fin C × Fin n) ⁻¹'
          {G : SimpleGraph (Fin C × Fin n) |
            ∀ c c' : Fin C, c < c' → ∃ t : Fin (n + 1), ∀ i : Fin n,
              (by classical exact
                (Finset.univ.filter fun j : Fin n ↦ G.Adj (c, i) (c', j)).card) = (t : ℕ)} =
        {ω | ∀ r ∈ (Finset.univ : Finset α), ∃ t : Fin (n + 1), ∀ i : Fin n,
          (Finset.univ.filter fun j : Fin n ↦ ω (edge r (i, j)) = true).card = t} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_univ, forall_true_left, α]
    have hcard_eq : ∀ (c c' : Fin C) (hcc' : c < c') (i : Fin n),
        (by classical exact
          (Finset.univ.filter fun j : Fin n ↦
            (edgeBoolEquiv (Fin C × Fin n) ω).Adj (c, i) (c', j)).card) =
          (Finset.univ.filter fun j : Fin n ↦ ω (edge ⟨(c, c'), hcc'⟩ (i, j)) = true).card := by
      intro c c' hcc' i
      convert congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
      simp [edge, bipartiteSimpleEdge, hcc'.ne]
    constructor
    · intro h ⟨⟨c, c'⟩, hcc'⟩
      rcases h c c' hcc' with ⟨t, ht⟩
      refine ⟨t, fun i ↦ ?_⟩
      rw [← hcard_eq c c' hcc' i]
      exact ht i
    · intro h c c' hcc'
      rcases h ⟨(c, c'), hcc'⟩ with ⟨t, ht⟩
      refine ⟨t, fun i ↦ ?_⟩
      rw [hcard_eq c c' hcc' i]
      exact ht i
  rw [hpre]
  have hdisj : ((Finset.univ : Finset α) : Set α).PairwiseDisjoint
      (fun r ↦ Set.range (edge r)) := by
    rintro ⟨⟨c₁, c₁'⟩, h₁⟩ _ ⟨⟨c₂, c₂'⟩, h₂⟩ _ hne
    refine bipartiteSimpleEdge_disjoint h₁ h₂ ?_
    intro hpair
    exact hne (Subtype.ext hpair)
  have hprob : ∀ r ∈ (Finset.univ : Finset α), ∀ x, ssbmEdgeProb C n p q (edge r x) = q :=
    fun r _ ⟨i, j⟩ ↦ by simp [edge, bipartiteSimpleEdge, r.2.ne]
  have hle := bernoulliProdMeasure_real_iInter_block_equal_count_le n
    (ssbmEdgeProb C n p q) q Finset.univ edge
    (fun r ↦ bipartiteSimpleEdge_injective r.1.1 r.1.2 r.2.ne) hdisj hprob
  rw [Finset.card_univ, card_lt_pairs C] at hle
  exact hle

/-- Sound Appendix E single off-diagonal block bound (`camera_ready.tex:1654-1666`) for
`ssbmLoopMeasure C n p q`. -/
theorem ssbmLoop_offDiagBlock_le (C n : ℕ) (p q : unitInterval) {c c' : Fin C}
    (hc : c ≠ c') :
    (ssbmLoopMeasure C n p q).real
        {ω : Sym2 (Fin C × Fin n) → Bool |
          ∃ t : Fin (n + 1), ∀ i : Fin n,
            (Finset.univ.filter fun j : Fin n ↦ ω s((c, i), (c', j)) = true).card = t} ≤
      ssbmBlockBound n (q : ℝ) := by
  classical
  rw [ssbmLoopMeasure_def]
  let edge : Unit → Fin n × Fin n → Sym2 (Fin C × Fin n) :=
    fun _ x ↦ s((c, x.1), (c', x.2))
  have hset :
      {ω : Sym2 (Fin C × Fin n) → Bool |
        ∃ t : Fin (n + 1), ∀ i : Fin n,
          (Finset.univ.filter fun j : Fin n ↦ ω s((c, i), (c', j)) = true).card = t} =
        {ω | ∀ k ∈ (Finset.univ : Finset Unit), ∃ t : Fin (n + 1), ∀ i : Fin n,
          (Finset.univ.filter fun j : Fin n ↦ ω (edge k (i, j)) = true).card = t} := by
    ext ω; simp [edge]
  rw [hset]
  have hdisj : ((Finset.univ : Finset Unit) : Set Unit).PairwiseDisjoint
      (fun k ↦ Set.range (edge k)) := by
    intro k₁ _ k₂ _ hne
    exact absurd (Subsingleton.elim k₁ k₂) hne
  have hprob : ∀ k ∈ (Finset.univ : Finset Unit), ∀ x,
      ssbmLoopEdgeProb C n p q (edge k x) = q := fun _ _ ⟨i, j⟩ ↦ by
    simp [edge, hc]
  have hle := bernoulliProdMeasure_real_iInter_block_equal_count_le n
    (ssbmLoopEdgeProb C n p q) q Finset.univ edge (fun _ ↦ bipartiteLoopEdge_injective c c' hc)
    hdisj hprob
  simpa using hle

/-- Sound Appendix E joint off-diagonal block bound (`camera_ready.tex:1668-1674`) for
`ssbmLoopMeasure C n p q` across all `C * (C - 1) / 2` pairs `c < c'`. -/
theorem ssbmLoop_allOffDiagBlocks_le (C n : ℕ) (p q : unitInterval) :
    (ssbmLoopMeasure C n p q).real
        {ω : Sym2 (Fin C × Fin n) → Bool |
          ∀ c c' : Fin C, c < c' → ∃ t : Fin (n + 1), ∀ i : Fin n,
            (Finset.univ.filter fun j : Fin n ↦ ω s((c, i), (c', j)) = true).card = t} ≤
      ssbmBlockBound n (q : ℝ) ^ (C * (C - 1) / 2) := by
  classical
  rw [ssbmLoopMeasure_def]
  let α := {r : Fin C × Fin C // r.1 < r.2}
  let edge : α → Fin n × Fin n → Sym2 (Fin C × Fin n) :=
    fun r x ↦ s((r.1.1, x.1), (r.1.2, x.2))
  have hset :
      {ω : Sym2 (Fin C × Fin n) → Bool |
        ∀ c c' : Fin C, c < c' → ∃ t : Fin (n + 1), ∀ i : Fin n,
          (Finset.univ.filter fun j : Fin n ↦ ω s((c, i), (c', j)) = true).card = t} =
        {ω | ∀ r ∈ (Finset.univ : Finset α), ∃ t : Fin (n + 1), ∀ i : Fin n,
          (Finset.univ.filter fun j : Fin n ↦ ω (edge r (i, j)) = true).card = t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.mem_univ, forall_true_left, α, edge]
    exact ⟨fun h ⟨⟨c, c'⟩, hcc'⟩ ↦ h c c' hcc', fun h c c' hcc' ↦ h ⟨(c, c'), hcc'⟩⟩
  rw [hset]
  have hdisj : ((Finset.univ : Finset α) : Set α).PairwiseDisjoint
      (fun r ↦ Set.range (edge r)) := by
    rintro ⟨⟨c₁, c₁'⟩, h₁⟩ _ ⟨⟨c₂, c₂'⟩, h₂⟩ _ hne
    refine bipartiteLoopEdge_disjoint h₁ h₂ ?_
    intro hpair
    exact hne (Subtype.ext hpair)
  have hprob : ∀ r ∈ (Finset.univ : Finset α), ∀ x,
      ssbmLoopEdgeProb C n p q (edge r x) = q :=
    fun r _ ⟨i, j⟩ ↦ by simp [edge, r.2.ne]
  have hle := bernoulliProdMeasure_real_iInter_block_equal_count_le n
    (ssbmLoopEdgeProb C n p q) q Finset.univ edge
    (fun r ↦ bipartiteLoopEdge_injective r.1.1 r.1.2 r.2.ne) hdisj hprob
  rw [Finset.card_univ, card_lt_pairs C] at hle
  exact hle

/-! ### 3. Unified Heterophilic Condition-**C** Lower Bounds and Finite-`N` Disproof (`N = 4`) -/

private def isSameClass {n : ℕ} : Sym2 (Fin 2 × Fin n) → Bool :=
  Sym2.lift ⟨fun u v ↦ decide (u.1 = v.1), fun u v ↦ by simp [eq_comm]⟩

private lemma isSameClass_mk {n : ℕ} (u v : Fin 2 × Fin n) :
    isSameClass s(u, v) = decide (u.1 = v.1) := rfl

private lemma fin2_ne_add_one (c : Fin 2) : c ≠ c + 1 := by
  fin_cases c <;> decide

private lemma matrixSatisfiesCondC_of_no_intra_edges {n : ℕ}
    (A : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ)
    (hpos : ∀ v, 0 < colDeg A v)
    (hintra : ∀ (c : Fin 2) (i j : Fin n), A (c, i) (c, j) = 0) :
    MatrixSatisfiesCondC (normalizedAdj A) := by
  rw [matrixSatisfiesCondC_def]
  intro c c' i j
  have hcol_val : ∀ (a : Fin n),
      (∑ k : Fin n, normalizedAdj A (c', k) (c, a)) = if c = c' then 0 else 1 := fun a ↦ by
    simp only [normalizedAdj_apply, ← Finset.sum_div]
    by_cases hcc' : c = c'
    · subst hcc'
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rw [Finset.sum_eq_zero fun k _ ↦ hintra c k a, zero_div]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcc']
      have hcol : colDeg A (c, a) = ∑ k : Fin n, A (c', k) (c, a) := by
        rw [colDeg_def, Fintype.sum_prod_type]
        refine Finset.sum_eq_single c' (fun c₂ _ hc₂ ↦ Finset.sum_eq_zero fun k _ ↦ ?_)
          (fun hc ↦ absurd (Finset.mem_univ c') hc)
        have hc₂c : c₂ = c := by fin_cases c <;> fin_cases c' <;> fin_cases c₂ <;> simp_all
        subst hc₂c
        exact hintra c₂ k a
      rw [← hcol, div_self (hpos (c, a)).ne']
  rw [hcol_val i, hcol_val j]

private lemma satisfiesCondC_of_no_intra_edges {n : ℕ} (G : SimpleGraph (Fin 2 × Fin n))
    [DecidableRel G.Adj] (hdeg : ∀ v, ∃ w, G.Adj v w)
    (hintra : ∀ (c : Fin 2) (i j : Fin n), ¬ G.Adj (c, i) (c, j)) : SatisfiesCondC G := by
  rw [satisfiesCondC_def]
  have hm := matrixSatisfiesCondC_of_no_intra_edges (G.adjMatrix ℝ)
    (fun v ↦ by
      rw [colDeg_adjMatrix_eq_degree]
      exact_mod_cast (G.degree_pos_iff_exists_adj v).mpr (hdeg v))
    (fun c i j ↦ by simp [SimpleGraph.adjMatrix_apply, hintra c i j])
  rw [matrixSatisfiesCondC_def] at hm
  intro c c' i j
  rw [neighborFrac_eq_sum_col, neighborFrac_eq_sum_col]
  simpa only [graphNormAdj_apply, normalizedAdj_apply] using hm c c' i j

private lemma loopCondC_of_no_intra_edges {n : ℕ} (ω : Sym2 (Fin 2 × Fin n) → Bool)
    (hpos : ∀ v, 0 < ∑ u, loopAdjMatrix ω u v)
    (hintra : ∀ (c : Fin 2) (i j : Fin n), ω s((c, i), (c, j)) = false) : loopCondC ω := by
  rw [loopCondC_def]
  exact matrixSatisfiesCondC_of_no_intra_edges (loopAdjMatrix ω)
    (fun v ↦ by rw [colDeg_def]; exact hpos v)
    (fun c i j ↦ by simp [loopAdjMatrix_apply, hintra c i j])

private lemma bernoulliProdMeasure_real_noIntra_and_crossAdj_ge
    {ι : Type*} [Finite ι] (n : ℕ) (prob : ι → unitInterval) (p q : unitInterval)
    (E_intra : Finset ι) (S_cross : Set ι) (hdisj : Disjoint (E_intra : Set ι) S_cross)
    (crossEdge : Fin 2 × Fin n → Fin n → ι)
    (hcross_mem : ∀ v j, crossEdge v j ∈ S_cross)
    (hcross_inj : ∀ v, Function.Injective (crossEdge v))
    (hprob_intra : ∀ e ∈ E_intra, prob e = p)
    (hprob_cross : ∀ v j, prob (crossEdge v j) = q) :
    (1 - (p : ℝ)) ^ E_intra.card * (1 - 2 * (n : ℝ) * (1 - (q : ℝ)) ^ n) ≤
      (bernoulliProdMeasure prob).real
        ({ω : ι → Bool | ∀ e ∈ E_intra, ω e = false} ∩
          {ω : ι → Bool |
            ∀ v : Fin 2 × Fin n, ∃ j : Fin n, ω (crossEdge v j) = true}) := by
  classical
  let S_intra : Set ι := (E_intra : Set ι)
  let A_intra : Set (ι → Bool) := {ω | ∀ e ∈ E_intra, ω e = false}
  let A_cross : Set (ι → Bool) :=
    {ω | ∀ v : Fin 2 × Fin n, ∃ j : Fin n, ω (crossEdge v j) = true}
  let B_intra : Set (S_intra → Bool) := {fun _ ↦ false}
  let B_cross : Set (S_cross → Bool) :=
    {z | ∀ v : Fin 2 × Fin n, ∃ j : Fin n, z ⟨crossEdge v j, hcross_mem v j⟩ = true}
  have hm_Bi : MeasurableSet B_intra := by rw [measurableSpace_pi_bool_eq_top]; trivial
  have hm_Bc : MeasurableSet B_cross := by rw [measurableSpace_pi_bool_eq_top]; trivial
  have hm_Ac : MeasurableSet A_cross := by rw [measurableSpace_pi_bool_eq_top]; trivial
  have hpre_i : A_intra = S_intra.domRestrict ⁻¹' B_intra := by
    ext ω
    simp only [A_intra, B_intra, S_intra, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_singleton_iff, funext_iff, Set.domRestrict_apply, Subtype.forall, Finset.mem_coe]
  have hpre_c : A_cross = S_cross.domRestrict ⁻¹' B_cross := by
    ext ω
    simp only [A_cross, B_cross, Set.mem_ofPred_eq, Set.mem_preimage, Set.domRestrict_apply]
  have hind : IndepFun (fun ω : ι → Bool ↦ S_intra.domRestrict ω)
      (fun ω : ι → Bool ↦ S_cross.domRestrict ω) (bernoulliProdMeasure prob) :=
    indepFun_domRestrict_bernoulliProdMeasure prob hdisj
  have hinter :
      (bernoulliProdMeasure prob).real (A_intra ∩ A_cross) =
        (bernoulliProdMeasure prob).real A_intra * (bernoulliProdMeasure prob).real A_cross := by
    rw [hpre_i, hpre_c, measureReal_def, measureReal_def, measureReal_def,
      hind.measure_inter_preimage_eq_mul B_intra B_cross hm_Bi hm_Bc, ENNReal.toReal_mul]
  have h_intra : (bernoulliProdMeasure prob).real A_intra = (1 - (p : ℝ)) ^ E_intra.card := by
    have hm_dom : Measurable (S_intra.domRestrict : (ι → Bool) → S_intra → Bool) :=
      Measurable.of_eval fun e ↦ measurable_pi_apply e.1
    rw [hpre_i, measureReal_def, ← Measure.map_apply hm_dom hm_Bi,
      map_domRestrict_bernoulliProdMeasure, ← measureReal_def, bernoulliProdMeasure_real_singleton]
    have hterm : ∀ e : S_intra,
        (if (false : Bool) then (prob e.1 : ℝ) else 1 - (prob e.1 : ℝ)) = 1 - (p : ℝ) := by
      rintro ⟨e, he⟩
      simp [hprob_intra e (Finset.mem_coe.mp he)]
    rw [Finset.prod_congr rfl fun e _ ↦ hterm e, Finset.prod_const, Finset.card_univ]
    rw [show Fintype.card S_intra = E_intra.card from by convert Fintype.card_coe E_intra]
  have h_cross_compl :
      (bernoulliProdMeasure prob).real A_crossᶜ ≤ 2 * (n : ℝ) * (1 - (q : ℝ)) ^ n := by
    have hcov : A_crossᶜ ⊆ ⋃ v ∈ (Finset.univ : Finset (Fin 2 × Fin n)),
        {ω : ι → Bool | ∀ j : Fin n, ω (crossEdge v j) = false} := by
      intro ω hω
      simp only [A_cross, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists] at hω
      rcases hω with ⟨v, hv⟩
      exact Set.mem_biUnion (Finset.mem_univ v) fun j ↦ Bool.eq_false_iff.mpr (hv j)
    have hv_eq : ∀ v : Fin 2 × Fin n,
        (bernoulliProdMeasure prob).real
            {ω : ι → Bool | ∀ j : Fin n, ω (crossEdge v j) = false} =
          (1 - (q : ℝ)) ^ n := by
      intro v
      let S_v : Set ι := Set.range (crossEdge v)
      have hm_dom : Measurable (S_v.domRestrict : (ι → Bool) → S_v → Bool) :=
        Measurable.of_eval fun e ↦ measurable_pi_apply e.1
      have hm_sing : MeasurableSet ({fun _ : S_v ↦ false} : Set (S_v → Bool)) := by
        rw [measurableSpace_pi_bool_eq_top]; trivial
      have hpre_v : {ω : ι → Bool | ∀ j : Fin n, ω (crossEdge v j) = false} =
          S_v.domRestrict ⁻¹' ({fun _ : S_v ↦ false} : Set (S_v → Bool)) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
          Set.domRestrict_apply, S_v]
        constructor
        · rintro h ⟨_, j, rfl⟩; exact h j
        · intro h j; exact h ⟨crossEdge v j, j, rfl⟩
      rw [hpre_v, measureReal_def, ← Measure.map_apply hm_dom hm_sing,
        map_domRestrict_bernoulliProdMeasure, ← measureReal_def,
        bernoulliProdMeasure_real_singleton]
      have hterm : ∀ e : S_v,
          (if (false : Bool) then (prob e.1 : ℝ) else 1 - (prob e.1 : ℝ)) = 1 - (q : ℝ) := by
        rintro ⟨_, j, rfl⟩
        simp [hprob_cross v j]
      rw [Finset.prod_congr rfl fun e _ ↦ hterm e, Finset.prod_const, Finset.card_univ]
      have hcard : Fintype.card S_v = n :=
        (Fintype.card_congr (Equiv.ofInjective (crossEdge v) (hcross_inj v)).symm).trans
          (Fintype.card_fin n)
      rw [hcard]
    calc (bernoulliProdMeasure prob).real A_crossᶜ
        ≤ (bernoulliProdMeasure prob).real
            (⋃ v ∈ (Finset.univ : Finset (Fin 2 × Fin n)),
              {ω : ι → Bool | ∀ j : Fin n, ω (crossEdge v j) = false}) :=
          measureReal_mono hcov (measure_ne_top _ _)
      _ ≤ ∑ v ∈ (Finset.univ : Finset (Fin 2 × Fin n)),
            (bernoulliProdMeasure prob).real
              {ω : ι → Bool | ∀ j : Fin n, ω (crossEdge v j) = false} :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ _ ∈ (Finset.univ : Finset (Fin 2 × Fin n)), (1 - (q : ℝ)) ^ n :=
          Finset.sum_congr rfl fun v _ ↦ hv_eq v
      _ = 2 * (n : ℝ) * (1 - (q : ℝ)) ^ n := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  have h_cross : 1 - 2 * (n : ℝ) * (1 - (q : ℝ)) ^ n ≤
    (bernoulliProdMeasure prob).real A_cross := by
    have hsub := measureReal_compl (μ := bernoulliProdMeasure prob) hm_Ac
    have huniv : (bernoulliProdMeasure prob).real Set.univ = 1 := by
      rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    linarith
  have h_intra_nonneg : 0 ≤ (1 - (p : ℝ)) ^ E_intra.card := by
    rw [← h_intra]; exact measureReal_nonneg
  change _ ≤ (bernoulliProdMeasure prob).real (A_intra ∩ A_cross)
  rw [hinter, h_intra]
  exact mul_le_mul_of_nonneg_left h_cross h_intra_nonneg

private lemma ssbmSimple_deg_pos_and_condC_ge (n : ℕ) (p q : unitInterval) :
    (1 - (p : ℝ)) ^
        (Finset.univ.filter fun e : {e : Sym2 (Fin 2 × Fin n) // ¬ e.IsDiag} ↦
          isSameClass e.1 = true).card *
        (1 - 2 * (n : ℝ) * (1 - (q : ℝ)) ^ n) ≤
      (ssbmSimpleMeasure 2 n p q).real
        {G : SimpleGraph (Fin 2 × Fin n) |
          (by classical exact ∀ v, 0 < G.degree v) ∧ by classical exact SatisfiesCondC G} := by
  classical
  rw [ssbmSimpleMeasure_real_apply]
  let E_intra : Finset {e : Sym2 (Fin 2 × Fin n) // ¬ e.IsDiag} :=
    Finset.univ.filter fun e ↦ isSameClass e.1 = true
  let S_cross : Set {e : Sym2 (Fin 2 × Fin n) // ¬ e.IsDiag} := {e | isSameClass e.1 = false}
  have hdisj : Disjoint (E_intra : Set _) S_cross := by
    rw [Set.disjoint_left]
    intro e he1 he2
    have h1 : isSameClass e.1 = true := (Finset.mem_filter.mp (Finset.mem_coe.mp he1)).2
    exact absurd (h1.symm.trans he2) (by decide)
  let crossEdge : Fin 2 × Fin n → Fin n → {e : Sym2 (Fin 2 × Fin n) // ¬ e.IsDiag} :=
    fun v j ↦ ⟨s(v, (v.1 + 1, j)), by
      rw [Sym2.mk_isDiag_iff]
      intro h
      exact fin2_ne_add_one v.1 (congrArg Prod.fst h)⟩
  have hcross_mem : ∀ v j, crossEdge v j ∈ S_cross := fun v j ↦ by
    change isSameClass s(v, (v.1 + 1, j)) = false
    rw [isSameClass_mk, decide_eq_false_iff_not]
    exact fin2_ne_add_one v.1
  have hcross_inj : ∀ v, Function.Injective (crossEdge v) := fun v j₁ j₂ h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, hb⟩ | ⟨ha, _⟩
    · exact (Prod.ext_iff.mp hb).2
    · exact absurd (Prod.ext_iff.mp ha).1 (fin2_ne_add_one v.1)
  have hprob_intra : ∀ e ∈ E_intra, ssbmEdgeProb 2 n p q e = p := by
    rintro ⟨e, hnd⟩ he
    have hsame : isSameClass e = true := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ u v =>
      rw [isSameClass_mk, decide_eq_true_eq] at hsame
      simp [hsame]
  have hprob_cross : ∀ v j, ssbmEdgeProb 2 n p q (crossEdge v j) = q := fun v j ↦ by
    simp [crossEdge, fin2_ne_add_one v.1]
  have hge := bernoulliProdMeasure_real_noIntra_and_crossAdj_ge n (ssbmEdgeProb 2 n p q) p q
    E_intra S_cross hdisj crossEdge hcross_mem hcross_inj hprob_intra hprob_cross
  have hsub :
      ({ω : {e : Sym2 (Fin 2 × Fin n) // ¬ e.IsDiag} → Bool | ∀ e ∈ E_intra, ω e = false} ∩
        {ω | ∀ v : Fin 2 × Fin n, ∃ j : Fin n, ω (crossEdge v j) = true}) ⊆
        edgeBoolEquiv (Fin 2 × Fin n) ⁻¹'
          {G : SimpleGraph (Fin 2 × Fin n) |
            (by classical exact ∀ v, 0 < G.degree v) ∧ by classical exact SatisfiesCondC G} := by
    rintro ω ⟨hno, hcr⟩
    let G := edgeBoolEquiv (Fin 2 × Fin n) ω
    have hadj : ∀ v : Fin 2 × Fin n, ∃ w, G.Adj v w := fun v ↦ by
      rcases hcr v with ⟨j, hj⟩
      refine ⟨(v.1 + 1, j), ?_⟩
      change (edgeBoolEquiv (Fin 2 × Fin n) ω).Adj v (v.1 + 1, j)
      rw [edgeBoolEquiv_adj]
      exact ⟨fun h ↦ fin2_ne_add_one v.1 (congrArg Prod.fst h), hj⟩
    have hintra : ∀ (c : Fin 2) (i j : Fin n), ¬ G.Adj (c, i) (c, j) := fun c i j h ↦ by
      change (edgeBoolEquiv (Fin 2 × Fin n) ω).Adj (c, i) (c, j) at h
      rw [edgeBoolEquiv_adj] at h
      have hmem : ⟨s((c, i), (c, j)), Sym2.mk_isDiag_iff.not.mpr h.1⟩ ∈ E_intra := by
        simp [E_intra, isSameClass_mk]
      exact Bool.false_ne_true ((hno _ hmem).symm.trans h.2)
    refine ⟨fun v ↦ (G.degree_pos_iff_exists_adj v).mpr (hadj v), ?_⟩
    exact satisfiesCondC_of_no_intra_edges G hadj hintra
  exact hge.trans (measureReal_mono hsub (measure_ne_top _ _))

private lemma ssbmLoop_deg_pos_and_condC_ge (n : ℕ) (p q : unitInterval) :
    (1 - (p : ℝ)) ^
        (Finset.univ.filter fun e : Sym2 (Fin 2 × Fin n) ↦ isSameClass e = true).card *
        (1 - 2 * (n : ℝ) * (1 - (q : ℝ)) ^ n) ≤
      (ssbmLoopMeasure 2 n p q).real
        {ω : Sym2 (Fin 2 × Fin n) → Bool |
          (∀ v, 0 < ∑ u, loopAdjMatrix ω u v) ∧ loopCondC ω} := by
  classical
  rw [ssbmLoopMeasure_def]
  let E_intra : Finset (Sym2 (Fin 2 × Fin n)) :=
    Finset.univ.filter fun e ↦ isSameClass e = true
  let S_cross : Set (Sym2 (Fin 2 × Fin n)) := {e | isSameClass e = false}
  have hdisj : Disjoint (E_intra : Set _) S_cross := by
    rw [Set.disjoint_left]
    intro e he1 he2
    have h1 : isSameClass e = true := (Finset.mem_filter.mp (Finset.mem_coe.mp he1)).2
    exact absurd (h1.symm.trans he2) (by decide)
  let crossEdge : Fin 2 × Fin n → Fin n → Sym2 (Fin 2 × Fin n) :=
    fun v j ↦ s(v, (v.1 + 1, j))
  have hcross_mem : ∀ v j, crossEdge v j ∈ S_cross := fun v j ↦ by
    change isSameClass s(v, (v.1 + 1, j)) = false
    rw [isSameClass_mk, decide_eq_false_iff_not]
    exact fin2_ne_add_one v.1
  have hcross_inj : ∀ v, Function.Injective (crossEdge v) := fun v j₁ j₂ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨ha, _⟩
    · exact (Prod.ext_iff.mp hb).2
    · exact absurd (Prod.ext_iff.mp ha).1 (fin2_ne_add_one v.1)
  have hprob_intra : ∀ e ∈ E_intra, ssbmLoopEdgeProb 2 n p q e = p := by
    intro e he
    have hsame : isSameClass e = true := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ u v =>
      rw [isSameClass_mk, decide_eq_true_eq] at hsame
      simp [hsame]
  have hprob_cross : ∀ v j, ssbmLoopEdgeProb 2 n p q (crossEdge v j) = q := fun v j ↦ by
    simp [crossEdge, fin2_ne_add_one v.1]
  have hge := bernoulliProdMeasure_real_noIntra_and_crossAdj_ge n (ssbmLoopEdgeProb 2 n p q) p q
    E_intra S_cross hdisj crossEdge hcross_mem hcross_inj hprob_intra hprob_cross
  have hsub :
      ({ω : Sym2 (Fin 2 × Fin n) → Bool | ∀ e ∈ E_intra, ω e = false} ∩
        {ω | ∀ v : Fin 2 × Fin n, ∃ j : Fin n, ω (crossEdge v j) = true}) ⊆
        {ω : Sym2 (Fin 2 × Fin n) → Bool |
          (∀ v, 0 < ∑ u, loopAdjMatrix ω u v) ∧ loopCondC ω} := by
    rintro ω ⟨hno, hcr⟩
    have hpos : ∀ v : Fin 2 × Fin n, 0 < ∑ u, loopAdjMatrix ω u v := fun v ↦ by
      rcases hcr v with ⟨j, hj⟩
      have hswap : ω s((v.1 + 1, j), v) = true := by
        rw [Sym2.eq_swap]; exact hj
      have h1_le : 1 ≤ ∑ u, loopAdjMatrix ω u v := by
        calc (1 : ℝ) = loopAdjMatrix ω (v.1 + 1, j) v := by
              simp [loopAdjMatrix_apply, hswap]
          _ ≤ ∑ u, loopAdjMatrix ω u v :=
              Finset.single_le_sum (f := fun u ↦ loopAdjMatrix ω u v) (fun u _ ↦ by
                simp only [loopAdjMatrix_apply]; split_ifs <;> norm_num) (Finset.mem_univ _)
      linarith
    have hintra : ∀ (c : Fin 2) (i j : Fin n), ω s((c, i), (c, j)) = false := fun c i j ↦
      hno s((c, i), (c, j)) (by simp [E_intra, isSameClass_mk])
    exact ⟨hpos, loopCondC_of_no_intra_edges ω hpos hintra⟩
  exact hge.trans (measureReal_mono hsub (measure_ne_top _ _))

private def fin6ToNonDiag (k : Fin 6) : {e : Sym2 (Fin 2 × Fin 2) // ¬ e.IsDiag} :=
  match k with
  | 0 => ⟨s((0, 0), (0, 1)), by decide⟩
  | 1 => ⟨s((1, 0), (1, 1)), by decide⟩
  | 2 => ⟨s((0, 0), (1, 0)), by decide⟩
  | 3 => ⟨s((0, 0), (1, 1)), by decide⟩
  | 4 => ⟨s((0, 1), (1, 0)), by decide⟩
  | 5 => ⟨s((0, 1), (1, 1)), by decide⟩

private noncomputable def fin6EquivNonDiag :
    Fin 6 ≃ {e : Sym2 (Fin 2 × Fin 2) // ¬ e.IsDiag} :=
  Equiv.ofBijective fin6ToNonDiag (by decide)

private lemma ssbmSimple_singleton_val (p q : unitInterval) (G : SimpleGraph (Fin 2 × Fin 2)) :
    (ssbmSimpleMeasure 2 2 p q).real {G} =
      ∏ k : Fin 6,
        if (edgeBoolEquiv (Fin 2 × Fin 2)).symm G (fin6ToNonDiag k) then
          (ssbmEdgeProb 2 2 p q (fin6ToNonDiag k) : ℝ)
        else 1 - (ssbmEdgeProb 2 2 p q (fin6ToNonDiag k) : ℝ) := by
  rw [ssbmSimpleMeasure_real_apply]
  have hpre : edgeBoolEquiv (Fin 2 × Fin 2) ⁻¹' {G} =
      {(edgeBoolEquiv (Fin 2 × Fin 2)).symm G} := by
    ext ω; simp [Equiv.eq_symm_apply]
  rw [hpre, bernoulliProdMeasure_real_singleton]
  exact (Fintype.prod_equiv fin6EquivNonDiag _ _ fun _ ↦ rfl).symm

private lemma exactRecovery_finite_witness :
    let a : ℝ := 4 * (1 / 100 : ℝ) / Real.log 4
    let b : ℝ := 4 * (9 / 10 : ℝ) / Real.log 4
    ExactRecoveryRegime 2 a b ∧
      (1 / 100 : ℝ) = a * Real.log 4 / 4 ∧ (9 / 10 : ℝ) = b * Real.log 4 / 4 := by
  intro a b
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4_pos : 0 < Real.log 4 := by linarith
  have hlog2_lt : Real.log 2 < 694 / 1000 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog2_gt : 693 / 1000 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have ha_lt : a < (17 / 100 : ℝ) ^ 2 := by
    rw [show a = 1 / (50 * Real.log 2) by dsimp [a]; rw [hlog4]; ring, div_lt_iff₀ (by positivity)]
    nlinarith [hlog2_gt]
  have hb_gt : (161 / 100 : ℝ) ^ 2 < b := by
    rw [show b = 9 / (5 * Real.log 2) by dsimp [b]; rw [hlog4]; ring, lt_div_iff₀ (by positivity)]
    nlinarith [hlog2_lt]
  have hsq_a : Real.sqrt a < 17 / 100 := (Real.sqrt_lt' (by norm_num)).mpr ha_lt
  have hsq_b : 161 / 100 < Real.sqrt b := Real.lt_sqrt_of_sq_lt hb_gt
  have hsq_2 : Real.sqrt 2 < 144 / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [exactRecoveryRegime_def]
    refine ⟨by dsimp [a]; positivity, by dsimp [b]; positivity, ?_⟩
    have hneg : Real.sqrt b - Real.sqrt a ≤ |Real.sqrt a - Real.sqrt b| := by
      rw [abs_sub_comm]; exact le_abs_self _
    exact lt_of_lt_of_le (hsq_2.trans (by linarith)) hneg
  · dsimp [a]; field_simp [hlog4_pos.ne']
  · dsimp [b]; field_simp [hlog4_pos.ne']

/-- Finite-`N` (`N = 4`, `C = 2`) standard-Lean-axioms disproof of `thm:rare_event`
(`camera_ready.tex:555-564`, `eq:tight_desired_neighbor_prob_bound` at `camera_ready.tex:561`)
for both simple-graph and self-loop SSBM measures at heterophilic densities `p = 1/100`,
`q = 9/10` (`thmRareEventRHS 2 2 (9/10) = 3443/5000 = 0.6886`, whereas the simple-graph
probability is at least `0.940896` and the self-loop probability is at least `0.90382`). -/
theorem thm_rare_event_finite_disproof :
    ∃ (p q : unitInterval) (a b : ℝ),
      ExactRecoveryRegime 2 a b ∧
      (p : ℝ) = a * Real.log 4 / 4 ∧
      (q : ℝ) = b * Real.log 4 / 4 ∧
      thmRareEventRHS 2 2 (q : ℝ) <
        (ssbmSimpleMeasure 2 2 p q).real
          {G : SimpleGraph (Fin 2 × Fin 2) |
            (by classical exact ∀ v, 0 < G.degree v) ∧ by classical exact SatisfiesCondC G} ∧
      thmRareEventRHS 2 2 (q : ℝ) <
        (ssbmSimpleMeasure 2 2 p q).real
          {G : SimpleGraph (Fin 2 × Fin 2) | by classical exact SatisfiesCondC G} ∧
      thmRareEventRHS 2 2 (q : ℝ) <
        (ssbmLoopMeasure 2 2 p q).real
          {ω : Sym2 (Fin 2 × Fin 2) → Bool |
            (∀ v, 0 < ∑ u, loopAdjMatrix ω u v) ∧ loopCondC ω} := by
  classical
  let p₀ : unitInterval := ⟨1 / 100, by norm_num, by norm_num⟩
  let q₀ : unitInterval := ⟨9 / 10, by norm_num, by norm_num⟩
  let a : ℝ := 4 * (1 / 100 : ℝ) / Real.log 4
  let b : ℝ := 4 * (9 / 10 : ℝ) / Real.log 4
  rcases exactRecovery_finite_witness with ⟨hreg, hpa, hqb⟩
  have hrhs_eq : thmRareEventRHS 2 2 (q₀ : ℝ) = 3443 / 5000 := by
    rw [thmRareEventRHS_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [q₀]
  have hcard_simple :
      (Finset.univ.filter fun e : {e : Sym2 (Fin 2 × Fin 2) // ¬ e.IsDiag} ↦
        isSameClass e.1 = true).card = 2 := by
    decide
  have hcard_loop :
      (Finset.univ.filter fun e : Sym2 (Fin 2 × Fin 2) ↦
        isSameClass e = true).card = 6 := by
    decide
  have hsimple_deg_cond :
      thmRareEventRHS 2 2 (q₀ : ℝ) <
        (ssbmSimpleMeasure 2 2 p₀ q₀).real
          {G : SimpleGraph (Fin 2 × Fin 2) |
            (by classical exact ∀ v, 0 < G.degree v) ∧ by classical exact SatisfiesCondC G} := by
    have hge := ssbmSimple_deg_pos_and_condC_ge 2 p₀ q₀
    rw [hcard_simple] at hge
    have hlt : thmRareEventRHS 2 2 (q₀ : ℝ) <
        (1 - (p₀ : ℝ)) ^ 2 * (1 - 2 * ((2 : ℕ) : ℝ) * (1 - (q₀ : ℝ)) ^ 2) := by
      rw [hrhs_eq]; norm_num [p₀, q₀]
    exact hlt.trans_le hge
  have hsimple_cond :
      thmRareEventRHS 2 2 (q₀ : ℝ) <
        (ssbmSimpleMeasure 2 2 p₀ q₀).real
          {G : SimpleGraph (Fin 2 × Fin 2) | by classical exact SatisfiesCondC G} :=
    hsimple_deg_cond.trans_le (measureReal_mono (fun _ h ↦ h.2) (measure_ne_top _ _))
  have hloop_cond :
      thmRareEventRHS 2 2 (q₀ : ℝ) <
        (ssbmLoopMeasure 2 2 p₀ q₀).real
          {ω : Sym2 (Fin 2 × Fin 2) → Bool |
            (∀ v, 0 < ∑ u, loopAdjMatrix ω u v) ∧ loopCondC ω} := by
    have hge := ssbmLoop_deg_pos_and_condC_ge 2 p₀ q₀
    rw [hcard_loop] at hge
    have hlt : thmRareEventRHS 2 2 (q₀ : ℝ) <
        (1 - (p₀ : ℝ)) ^ 6 * (1 - 2 * ((2 : ℕ) : ℝ) * (1 - (q₀ : ℝ)) ^ 2) := by
      rw [hrhs_eq]; norm_num [p₀, q₀]
    exact hlt.trans_le hge
  exact ⟨p₀, q₀, a, b, hreg, hpa, hqb, hsimple_deg_cond, hsimple_cond, hloop_cond⟩

/-! ### 4. Asymptotic All-Large-`N` Disproof (`N = 2 n`, `a = 0`, `b = 4`) -/

private lemma two_mul_lt_exp_div_four {n : ℕ} (hn : 20 ≤ n) :
    2 * (n : ℝ) < Real.exp ((n : ℝ) / 4) := by
  have hnR : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (n : ℝ) / 4) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial] at hsum
  norm_num at hsum
  have hpoly : 2 * (n : ℝ) < ((n : ℝ) / 4) ^ 3 / 6 + ((n : ℝ) / 4) ^ 4 / 24 := by
    have hdiff : ((n : ℝ) / 4) ^ 3 / 6 + ((n : ℝ) / 4) ^ 4 / 24 - 2 * (n : ℝ) =
        (n : ℝ) * ((n : ℝ) ^ 2 * ((n : ℝ) + 16) - 12288) / 6144 := by ring
    have hpos : 0 < (n : ℝ) ^ 2 * ((n : ℝ) + 16) - 12288 := by nlinarith
    have hmul : 0 < (n : ℝ) * ((n : ℝ) ^ 2 * ((n : ℝ) + 16) - 12288) / 6144 := by positivity
    linarith
  have hrest : 0 ≤ 1 + (n : ℝ) / 4 + ((n : ℝ) / 4) ^ 2 / 2 := by positivity
  linarith

private lemma two_mul_log_div_lt_half {n : ℕ} (hn : 20 ≤ n) :
    2 * Real.log (2 * (n : ℝ)) / (n : ℝ) < 1 / 2 := by
  have hnR : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt := Real.log_lt_log (by positivity : 0 < 2 * (n : ℝ)) (two_mul_lt_exp_div_four hn)
  rw [Real.log_exp] at hlt
  rw [div_lt_iff₀ (by positivity)]
  linarith

private lemma two_mul_one_sub_pow_lt_half {n : ℕ} (hn : 20 ≤ n) (q : ℝ)
    (hq : q = 2 * Real.log (2 * (n : ℝ)) / (n : ℝ)) :
    2 * (n : ℝ) * (1 - q) ^ (n - 1) < 1 / 2 := by
  have hnR : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_nonneg : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  have hq_lt_half : q < 1 / 2 := hq ▸ two_mul_log_div_lt_half hn
  have h1q_nonneg : 0 ≤ 1 - q := by linarith
  have h1q_exp : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
  have hexp_pow : (1 - q) ^ (10 * (n - 1)) ≤ Real.exp (-(19 * Real.log (2 * (n : ℝ)))) := by
    calc (1 - q) ^ (10 * (n - 1))
        ≤ (Real.exp (-q)) ^ (10 * (n - 1)) := pow_le_pow_left₀ h1q_nonneg h1q_exp _
      _ = Real.exp (((10 * (n - 1) : ℕ) : ℝ) * (-q)) := (Real.exp_nat_mul (-q) _).symm
      _ ≤ Real.exp (-(19 * Real.log (2 * (n : ℝ)))) := by
          refine Real.exp_le_exp.mpr ?_
          have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          have h19 : 19 * Real.log (2 * (n : ℝ)) ≤ ((10 * (n - 1) : ℕ) : ℝ) * q := by
            rw [Nat.cast_mul, Nat.cast_ofNat, hn1, hq]
            have hle_coef : (19 : ℝ) ≤ 10 * ((n : ℝ) - 1) * 2 / (n : ℝ) := by
              rw [le_div_iff₀ (by positivity)]; linarith
            calc 19 * Real.log (2 * (n : ℝ))
                ≤ (10 * ((n : ℝ) - 1) * 2 / (n : ℝ)) * Real.log (2 * (n : ℝ)) :=
                  mul_le_mul_of_nonneg_right hle_coef hlog_nonneg
              _ = 10 * ((n : ℝ) - 1) * (2 * Real.log (2 * (n : ℝ)) / (n : ℝ)) := by ring
          push_cast at h19 ⊢; linarith
  have hexp_eval : Real.exp (-(19 * Real.log (2 * (n : ℝ)))) = ((2 * (n : ℝ)) ^ 19)⁻¹ := by
    rw [Real.exp_neg, show (19 : ℝ) = ((19 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
      Real.exp_log (by positivity)]
  have hpow10 : (2 * (n : ℝ) * (1 - q) ^ (n - 1)) ^ 10 < (1 / 2 : ℝ) ^ 10 := by
    calc (2 * (n : ℝ) * (1 - q) ^ (n - 1)) ^ 10
        = (2 * (n : ℝ)) ^ 10 * (1 - q) ^ (10 * (n - 1)) := by
            rw [mul_pow, ← pow_mul, mul_comm (n - 1) 10]
      _ ≤ (2 * (n : ℝ)) ^ 10 * ((2 * (n : ℝ)) ^ 19)⁻¹ := by
            gcongr; exact hexp_pow.trans_eq hexp_eval
      _ = ((2 * (n : ℝ)) ^ 9)⁻¹ := by
            have hne : 2 * (n : ℝ) ≠ 0 := by positivity
            field_simp [hne]
      _ ≤ ((40 : ℝ) ^ 9)⁻¹ := by gcongr; linarith
      _ < (1 / 2 : ℝ) ^ 10 := by norm_num
  exact lt_of_pow_lt_pow_left₀ 10 (by norm_num) hpow10

private lemma nat_le_two_pow_sub_two {n : ℕ} (hn : 4 ≤ n) : (n : ℝ) ≤ 2 ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hexp : m + 1 - 2 = (m - 2) + 1 := by omega
    rw [Nat.cast_add, Nat.cast_one, hexp, pow_succ']
    linarith

private lemma thmRareEventRHS_asymptotic_lt_half {n : ℕ} (hn : 20 ≤ n) (q : ℝ)
    (hq0 : 0 < q) (hq_half : q < 1 / 2)
    (hdeg1 : 2 * (n : ℝ) * (1 - q) ^ (n - 1) < 1 / 2) :
    thmRareEventRHS 2 n q < 1 / 2 := by
  have hq1 : 0 < 1 - q := by linarith
  let b : ℕ → ℝ := fun t ↦ (n.choose t : ℝ) * q ^ t * (1 - q) ^ (n - t)
  have hb_nonneg : ∀ t, 0 ≤ b t := fun t ↦ by dsimp [b]; positivity
  have hb_sum : ∑ t ∈ Finset.range (n + 1), b t = 1 := by
    have hadd := add_pow q (1 - q) n
    rw [add_sub_cancel, one_pow] at hadd
    rw [Finset.sum_congr rfl fun t _ ↦ show b t = q ^ t * (1 - q) ^ (n - t) * (n.choose t : ℝ) by
      dsimp [b]; ring, ← hadd]
  have hrec : ∀ k : ℕ, k + 1 ≤ n →
      ((k + 1 : ℕ) : ℝ) * (1 - q) * b (k + 1) = ((n - k : ℕ) : ℝ) * q * b k := by
    intro k hk
    have hch : (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n k
    have hpow1 : (1 - q) ^ (n - k) = (1 - q) * (1 - q) ^ (n - (k + 1)) := by
      rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ']
    dsimp [b]
    rw [pow_succ' q k, hpow1]
    calc ((k + 1 : ℕ) : ℝ) * (1 - q) *
          ((n.choose (k + 1) : ℝ) * (q * q ^ k) * (1 - q) ^ (n - (k + 1)))
        = ((n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * q * q ^ k *
            ((1 - q) * (1 - q) ^ (n - (k + 1))) := by ring
      _ = ((n.choose k : ℝ) * ((n - k : ℕ) : ℝ)) * q * q ^ k *
            ((1 - q) * (1 - q) ^ (n - (k + 1))) := by rw [hch]
      _ = ((n - k : ℕ) : ℝ) * q *
            ((n.choose k : ℝ) * q ^ k * ((1 - q) * (1 - q) ^ (n - (k + 1)))) := by ring
  have hb_le_half : ∀ t ∈ Finset.range (n + 1), b t ≤ 1 / 2 := by
    intro t ht
    have htn : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    by_cases ht0 : t = 0
    · rw [ht0]
      dsimp [b]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul]
      have hpow : (1 - q) ^ n ≤ (1 - q) ^ (n - 1) := by
        nth_rw 1 [show n = (n - 1) + 1 by omega]
        rw [pow_succ]
        nlinarith [pow_nonneg hq1.le (n - 1)]
      have hnR : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1q_lt : (1 - q) ^ (n - 1) < 1 / 2 := by nlinarith [pow_nonneg hq1.le (n - 1)]
      exact hpow.trans h1q_lt.le
    · by_cases ht1 : t = 1
      · rw [ht1]
        dsimp [b]
        simp only [Nat.choose_one_right, pow_one]
        have hn1 : (n : ℝ) * (1 - q) ^ (n - 1) < 1 / 4 := by linarith
        nlinarith [show 0 ≤ (n : ℝ) * (1 - q) ^ (n - 1) by positivity]
      · by_cases htn1 : t = n - 1
        · rw [htn1]
          dsimp [b]
          rw [show n - (n - 1) = 1 by omega, pow_one]
          rw [← Nat.choose_symm (by omega : n - 1 ≤ n), show n - (n - 1) = 1 by omega,
            Nat.choose_one_right]
          have hpow : q ^ (n - 1) ≤ (1 / 2 : ℝ) ^ (n - 1) :=
            pow_le_pow_left₀ hq0.le hq_half.le (n - 1)
          have hmul : (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) ≤ 1 / 2 := by
            have h2pow := nat_le_two_pow_sub_two (by omega : 4 ≤ n)
            have hexp : n - 1 = (n - 2) + 1 := by omega
            calc (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1)
                ≤ (2 : ℝ) ^ (n - 2) * (1 / 2 : ℝ) ^ (n - 1) := by gcongr
              _ = (2 : ℝ) ^ (n - 2) * ((1 / 2 : ℝ) ^ (n - 2) * (1 / 2)) := by rw [hexp, pow_succ]
              _ = ((2 * (1 / 2 : ℝ)) ^ (n - 2)) * (1 / 2) := by rw [mul_pow]; ring
              _ = 1 / 2 := by norm_num
          calc (n : ℝ) * q ^ (n - 1) * (1 - q)
              ≤ (n : ℝ) * q ^ (n - 1) * 1 := by gcongr; linarith
            _ ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) := by rw [mul_one]; gcongr
            _ ≤ 1 / 2 := hmul
        · by_cases htn0 : t = n
          · rw [htn0]
            dsimp [b]
            simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, mul_one]
            exact (pow_le_pow_left₀ hq0.le hq_half.le n).trans
              ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ n)).trans_eq
                (pow_one _))
          · have ht_lo : 2 ≤ t := by omega
            have ht_hi : t ≤ n - 2 := by omega
            have heq1 := hrec (t - 1) (by omega)
            rw [show t - 1 + 1 = t by omega, show n - (t - 1) = n - t + 1 by omega] at heq1
            have heq2 := hrec t (by omega)
            have hrel_pq : ((t : ℝ) * ((n - t : ℕ) : ℝ)) * (q * (1 - q)) * b t ^ 2 =
                (((t + 1 : ℕ) : ℝ) * ((n - t + 1 : ℕ) : ℝ)) * (q * (1 - q)) *
                  (b (t - 1) * b (t + 1)) := by
              calc ((t : ℝ) * ((n - t : ℕ) : ℝ)) * (q * (1 - q)) * b t ^ 2
                  = ((t : ℝ) * (1 - q) * b t) * (((n - t : ℕ) : ℝ) * q * b t) := by ring
                _ = (((n - t + 1 : ℕ) : ℝ) * q * b (t - 1)) *
                      (((t + 1 : ℕ) : ℝ) * (1 - q) * b (t + 1)) := by
                      rw [heq1]; exact congrArg _ heq2.symm
                _ = (((t + 1 : ℕ) : ℝ) * ((n - t + 1 : ℕ) : ℝ)) * (q * (1 - q)) *
                      (b (t - 1) * b (t + 1)) := by ring
            have hqq_pos : 0 < q * (1 - q) := mul_pos hq0 hq1
            have hrel : ((t : ℝ) * ((n - t : ℕ) : ℝ)) * b t ^ 2 =
                (((t + 1 : ℕ) : ℝ) * ((n - t + 1 : ℕ) : ℝ)) * (b (t - 1) * b (t + 1)) := by
              nlinarith
            have hcoef1 : 2 * ((t + 1 : ℕ) : ℝ) ≤ 3 * (t : ℝ) := by
              have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_lo
              push_cast; linarith
            have hcoef2 : 2 * ((n - t + 1 : ℕ) : ℝ) ≤ 3 * ((n - t : ℕ) : ℝ) := by
              have hntR : (2 : ℝ) ≤ ((n - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - t)
              push_cast; linarith
            have hcoef : 4 * (((t + 1 : ℕ) : ℝ) * ((n - t + 1 : ℕ) : ℝ)) ≤
                9 * ((t : ℝ) * ((n - t : ℕ) : ℝ)) := by nlinarith
            have hA_pos : 0 < (t : ℝ) * ((n - t : ℕ) : ℝ) := by
              have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
              have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by
                exact_mod_cast (by omega : 0 < n - t)
              exact mul_pos ht_pos hnt_pos
            have hquad : 4 * b t ^ 2 ≤ 9 * (b (t - 1) * b (t + 1)) := by
              have hstep : ((t : ℝ) * ((n - t : ℕ) : ℝ)) * (4 * b t ^ 2) ≤
                  ((t : ℝ) * ((n - t : ℕ) : ℝ)) * (9 * (b (t - 1) * b (t + 1))) := by
                calc ((t : ℝ) * ((n - t : ℕ) : ℝ)) * (4 * b t ^ 2)
                    = 4 * (((t + 1 : ℕ) : ℝ) * ((n - t + 1 : ℕ) : ℝ)) *
                        (b (t - 1) * b (t + 1)) := by linarith
                  _ ≤ 9 * ((t : ℝ) * ((n - t : ℕ) : ℝ)) * (b (t - 1) * b (t + 1)) :=
                      mul_le_mul_of_nonneg_right hcoef (mul_nonneg (hb_nonneg _) (hb_nonneg _))
                  _ = ((t : ℝ) * ((n - t : ℕ) : ℝ)) * (9 * (b (t - 1) * b (t + 1))) := by ring
              exact le_of_mul_le_mul_left hstep hA_pos
            have hamgm : 4 * (b (t - 1) * b (t + 1)) ≤ (b (t - 1) + b (t + 1)) ^ 2 := by
              nlinarith [sq_nonneg (b (t - 1) - b (t + 1))]
            have hsq : (4 * b t) ^ 2 ≤ (3 * (b (t - 1) + b (t + 1))) ^ 2 := by nlinarith
            have hlin : 4 * b t ≤ 3 * (b (t - 1) + b (t + 1)) :=
              le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
                (by linarith [hb_nonneg (t - 1), hb_nonneg (t + 1)]) hsq
            let T3 : Finset ℕ := {t - 1, t, t + 1}
            have hT3_sub : T3 ⊆ Finset.range (n + 1) := fun x hx ↦ by
              simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hx
              rw [Finset.mem_range]
              rcases hx with rfl | rfl | rfl <;> omega
            have hT3_sum : b (t - 1) + b t + b (t + 1) ≤ ∑ k ∈ Finset.range (n + 1), b k := by
              have h1 : t - 1 ∉ ({t, t + 1} : Finset ℕ) := by simp; omega
              have h2 : t ∉ ({t + 1} : Finset ℕ) := by simp
              have hsum3 : ∑ k ∈ T3, b k = b (t - 1) + b t + b (t + 1) := by
                rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]; ring
              rw [← hsum3]
              exact Finset.sum_le_sum_of_subset_of_nonneg hT3_sub fun k _ _ ↦ hb_nonneg k
            rw [hb_sum] at hT3_sum
            linarith
  have hSq : ssbmBlockBound n q ≤ (1 / 2 : ℝ) ^ (n - 1) := by
    rw [ssbmBlockBound_def]
    calc ∑ t ∈ Finset.range (n + 1), b t ^ n
        ≤ ∑ t ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (n - 1) * b t := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          rw [show n = (n - 1) + 1 by omega, pow_succ]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (hb_nonneg t) (hb_le_half t ht) (n - 1)) (hb_nonneg t)
      _ = (1 / 2 : ℝ) ^ (n - 1) * ∑ t ∈ Finset.range (n + 1), b t := (Finset.mul_sum _ _ _).symm
      _ = (1 / 2 : ℝ) ^ (n - 1) := by rw [hb_sum, mul_one]
  have hSq_19 : ssbmBlockBound n q ≤ (1 / 2 : ℝ) ^ 19 :=
    hSq.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 19 ≤ n - 1))
  rw [thmRareEventRHS]
  simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, pow_one]
  calc ssbmBlockBound n q
      ≤ (1 / 2 : ℝ) ^ 19 := hSq_19
    _ < 1 / 2 := by norm_num

/-- Asymptotic all-large-`N` standard-Lean-axioms disproof of `thm:rare_event`
(`camera_ready.tex:555-564`, `eq:tight_desired_neighbor_prob_bound` at `camera_ready.tex:561`):
for every threshold `N₀`, there exists a community size `n ≥ 20` (`2 * n ≥ N₀`) and heterophilic
exact-recovery SSBM parameters `(p = 0, q = 4 log (2 n) / (2 n), a = 0, b = 4)` for `C = 2` where
the probability of satisfying positive degrees and Condition **C** exceeds `thmRareEventRHS 2 n q`
under both the simple-graph and self-loop (`camera_ready.tex:330`) SSBM distributions. -/
theorem thm_rare_event_asymptotic_disproof :
    ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ 2 * n ∧ 20 ≤ n ∧ ∃ p q : unitInterval, ∃ a b : ℝ,
      ExactRecoveryRegime 2 a b ∧
      (p : ℝ) = a * Real.log (2 * n) / (2 * n) ∧
      (q : ℝ) = b * Real.log (2 * n) / (2 * n) ∧
      thmRareEventRHS 2 n (q : ℝ) <
        (ssbmSimpleMeasure 2 n p q).real
          {G : SimpleGraph (Fin 2 × Fin n) |
            (by classical exact ∀ v, 0 < G.degree v) ∧ by classical exact SatisfiesCondC G} ∧
      thmRareEventRHS 2 n (q : ℝ) <
        (ssbmLoopMeasure 2 n p q).real
          {ω : Sym2 (Fin 2 × Fin n) → Bool |
            (∀ v, 0 < ∑ u, loopAdjMatrix ω u v) ∧ loopCondC ω} := by
  intro N₀
  let n : ℕ := max N₀ 20
  have hn20 : 20 ≤ n := le_max_right N₀ 20
  have hN0 : N₀ ≤ 2 * n := (le_max_left N₀ 20).trans (Nat.le_mul_of_pos_left n (by decide))
  let qval : ℝ := 2 * Real.log (2 * (n : ℝ)) / (n : ℝ)
  have hnR : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn20
  have hq_pos : 0 < qval := by
    have hlog : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
    dsimp [qval]; positivity
  have hq_lt_half : qval < 1 / 2 := two_mul_log_div_lt_half hn20
  let q : unitInterval := ⟨qval, hq_pos.le, hq_lt_half.le.trans (by norm_num)⟩
  have hreg : ExactRecoveryRegime 2 0 4 := by
    rw [exactRecoveryRegime_def]
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_zero, zero_sub,
      abs_neg, abs_of_nonneg (by norm_num)]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hpa : ((0 : unitInterval) : ℝ) = 0 * Real.log (2 * (n : ℝ)) / (2 * (n : ℝ)) := by simp
  have hqb : (q : ℝ) = 4 * Real.log (2 * (n : ℝ)) / (2 * (n : ℝ)) := by
    change qval = _; dsimp [qval]; ring
  have hdeg1 : 2 * (n : ℝ) * (1 - (q : ℝ)) ^ (n - 1) < 1 / 2 :=
    two_mul_one_sub_pow_lt_half hn20 (q : ℝ) rfl
  have hpow_le : (1 - (q : ℝ)) ^ n ≤ (1 - (q : ℝ)) ^ (n - 1) := by
    nth_rw 1 [show n = (n - 1) + 1 by omega]
    rw [pow_succ]
    have h1q : 0 ≤ 1 - (q : ℝ) := by linarith [hq_lt_half]
    nlinarith [pow_nonneg h1q (n - 1), hq_pos]
  have hgt_half : 1 / 2 < 1 - 2 * (n : ℝ) * (1 - (q : ℝ)) ^ n := by
    have hmul : 2 * (n : ℝ) * (1 - (q : ℝ)) ^ n ≤ 2 * (n : ℝ) * (1 - (q : ℝ)) ^ (n - 1) :=
      mul_le_mul_of_nonneg_left hpow_le (by positivity)
    linarith
  have hrhs := thmRareEventRHS_asymptotic_lt_half hn20 (q : ℝ) hq_pos hq_lt_half hdeg1
  have hlhs_simple :
      1 / 2 < (ssbmSimpleMeasure 2 n 0 q).real
        {G : SimpleGraph (Fin 2 × Fin n) |
          (by classical exact ∀ v, 0 < G.degree v) ∧ by classical exact SatisfiesCondC G} := by
    have hge := ssbmSimple_deg_pos_and_condC_ge n 0 q
    simp only [Set.Icc.coe_zero, sub_zero, one_pow, one_mul] at hge
    exact hgt_half.trans_le hge
  have hlhs_loop :
      1 / 2 < (ssbmLoopMeasure 2 n 0 q).real
        {ω : Sym2 (Fin 2 × Fin n) → Bool |
          (∀ v, 0 < ∑ u, loopAdjMatrix ω u v) ∧ loopCondC ω} := by
    have hge := ssbmLoop_deg_pos_and_condC_ge n 0 q
    simp only [Set.Icc.coe_zero, sub_zero, one_pow, one_mul] at hge
    exact hgt_half.trans_le hge
  exact ⟨n, hN0, hn20, 0, q, 0, 4, hreg, hpa, hqb, hrhs.trans hlhs_simple, hrhs.trans hlhs_loop⟩

/-! ### 5. Standing-Hypotheses Non-Vacuity Witness -/

/-- Joint non-vacuity witness: there exist `C ≥ 2`, `n ≥ 1`, positive SSBM edge densities `p, q`
in the exact recovery regime, and a connected graph `G` of positive degrees satisfying
Condition **C** with positive probability under `ssbmSimpleMeasure C n p q`. -/
theorem ssbm_standing_hypotheses_nonempty :
    ∃ (C n : ℕ) (p q : unitInterval) (a b : ℝ) (G : SimpleGraph (Fin C × Fin n)),
      2 ≤ C ∧ 0 < n ∧ ExactRecoveryRegime C a b ∧
      (p : ℝ) = a * Real.log (C * n : ℕ) / (C * n : ℕ) ∧
      (q : ℝ) = b * Real.log (C * n : ℕ) / (C * n : ℕ) ∧
      0 < (ssbmSimpleMeasure C n p q).real {G} ∧
      G.Connected ∧
      (by classical exact ∀ v, 0 < G.degree v) ∧
      by classical exact SatisfiesCondC G := by
  classical
  let p₀ : unitInterval := ⟨1 / 100, by norm_num, by norm_num⟩
  let q₀ : unitInterval := ⟨9 / 10, by norm_num, by norm_num⟩
  let a : ℝ := 4 * (1 / 100 : ℝ) / Real.log 4
  let b : ℝ := 4 * (9 / 10 : ℝ) / Real.log 4
  rcases exactRecovery_finite_witness with ⟨hreg, hpa, hqb⟩
  refine ⟨2, 2, p₀, q₀, a, b, (⊤ : SimpleGraph (Fin 2 × Fin 2)), le_rfl, by decide, hreg, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · norm_num [p₀]; exact hpa
  · norm_num [q₀]; exact hqb
  · rw [ssbmSimple_singleton_val, Fin.prod_univ_six]
    simp only [edgeBoolEquiv_symm_apply_eq_true, fin6ToNonDiag, SimpleGraph.mem_edgeSet,
      ssbmEdgeProb_mk, SimpleGraph.top_adj, ne_eq, Prod.mk.injEq]
    norm_num [p₀, q₀]
  · refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; rfl
    · exact SimpleGraph.Adj.reachable (by simp [huv])
  · intro v
    rw [SimpleGraph.degree_pos_iff_exists_adj]
    refine ⟨(v.1, v.2 + 1), ?_⟩
    rcases v with ⟨c, i⟩
    change (c, i) ≠ (c, i + 1)
    intro h
    have hi : i = i + 1 := (Prod.ext_iff.mp h).2
    fin_cases i <;> exact absurd hi (by decide)
  · rw [satisfiesCondC_def]
    intro c c' i j
    have hval : ∀ (inst : DecidableRel (⊤ : SimpleGraph (Fin 2 × Fin 2)).Adj) (x : Fin 2),
        @neighborFrac 2 2 ⊤ inst c c' x = if c = c' then 1 / 3 else 2 / 3 := fun inst x ↦ by
      rw [neighborFrac_def]
      have hdeg3_top : ((⊤ : SimpleGraph (Fin 2 × Fin 2)).degree (c, x) : ℝ) = 3 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hcard : (⊤ : SimpleGraph (Fin 2 × Fin 2)).neighborFinset (c, x) =
            Finset.univ.erase (c, x) := by
          ext w; simp [ne_comm]
        rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin]
        norm_num
      have hdeg3 : ∀ [Fintype ↑((⊤ : SimpleGraph (Fin 2 × Fin 2)).neighborSet (c, x))],
          ((⊤ : SimpleGraph (Fin 2 × Fin 2)).degree (c, x) : ℝ) = 3 := by
        intro _; convert hdeg3_top
      rw [hdeg3, Fin.sum_univ_two]
      by_cases hcc' : c = c'
      · subst hcc'
        fin_cases x <;> simp [SimpleGraph.adjMatrix_apply]
      · simp [SimpleGraph.adjMatrix_apply, hcc']; norm_num
    rw [hval _ i, hval _ j]

end Papers.arxiv_2307_01951
