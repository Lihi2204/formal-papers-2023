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

public import PaperLib.Probability.StatisticalMechanics.PreModification.Kernels

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Counterexample Witness for Proposition `1pn` in `arXiv:2304.11369`

This module formalizes a counterexample under standard Lean axioms disproving Proposition `1pn` in
Kępa-Maksymowicz–Kozitsky (`arXiv:2304.11369`), constructing a locally finite `2`-uniform infinite
hypergraph on `Bool × ℕ` (two disjoint copies of the binary heap tree), the uniform reference
measure on `Bool`, strictly positive bounded pre-modification weights (`m ≡ 2`, `M ≡ 7`), and two
distinct DLR-compatible probability measures `μ₁ ≠ μ₂` with identical single-site marginals.

## Main declarations

All declarations live in `namespace Papers.arxiv_2304_11369`:
- `exists_distinct_dlr_same_single_site_marginals`: disproof of Proposition `1pn` via two distinct
  DLR measures sharing all single-site marginals.

## Source correspondence

Corresponds to `main.tex`:
- `\label{1pn}`: refuted by
  `Papers.arxiv_2304_11369.exists_distinct_dlr_same_single_site_marginals`.

## Formalization Notes

Proposition `1pn` misapplies Georgii Theorem 1.33 to arbitrary DLR measures rather than mutually
ordered or extremal measures; mixtures `(ν_{++} + ν_{--})/2` and `(ν_{+-} + ν_{-+})/2` of product
Gibbs states on two disjoint binary trees share all single-site marginals while differing on
two-site correlations (`17/50 ≠ 8/50`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal Hypergraph

namespace Papers.arxiv_2304_11369

/-! ### Erratum 3: Disproof of Proposition `1pn` -/

section Erratum1pn

private def treeEdge (k : ℕ) : Set ℕ := {k / 2, k + 1}

private lemma treeEdge_injective : Function.Injective treeEdge := by
  intro a b hab
  have ha : a + 1 ∈ treeEdge b := hab ▸ (Or.inr rfl)
  have hb : b + 1 ∈ treeEdge a := hab.symm ▸ (Or.inr rfl)
  simp only [treeEdge, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  omega

private def treeHypergraph : Hypergraph ℕ where
  vertexSet := Set.univ
  edgeSet := Set.range treeEdge
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma treeHypergraph_isLocallyFinite : treeHypergraph.IsLocallyFinite := fun v ↦ by
  refine ({treeEdge (2 * v), treeEdge (2 * v + 1), treeEdge (v - 1)} : Set (Set ℕ)).toFinite.subset
    ?_
  rintro e ⟨⟨k, rfl⟩, hvk⟩
  simp only [treeEdge, Set.mem_insert_iff, Set.mem_singleton_iff] at hvk ⊢
  rcases hvk with h1 | h2
  · have hcases : k = 2 * v ∨ k = 2 * v + 1 := by omega
    rcases hcases with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · right; right
    have hk : k = v - 1 := by omega
    rw [hk]

private def isingPairWeight (a b : Bool) : ℝ≥0 :=
  if a = b then 7 else 2

private noncomputable def treeEdgeIndex (e : ↥E(treeHypergraph)) : ℕ := Classical.choose e.2

private lemma treeEdge_treeEdgeIndex (e : ↥E(treeHypergraph)) :
    treeEdge (treeEdgeIndex e) = e.1 := Classical.choose_spec e.2

private lemma treeEdgeIndex_mk (k : ℕ) :
    treeEdgeIndex ⟨treeEdge k, ⟨k, rfl⟩⟩ = k :=
  treeEdge_injective (treeEdge_treeEdgeIndex ⟨treeEdge k, ⟨k, rfl⟩⟩)

private noncomputable def treeWeight (e : ↥E(treeHypergraph)) (σ : ℕ → Bool) : ℝ≥0 :=
  isingPairWeight (σ (treeEdgeIndex e / 2)) (σ (treeEdgeIndex e + 1))

private lemma isPreModWeights_treeWeight :
    IsPreModWeights treeHypergraph treeWeight (fun _ ↦ 2) (fun _ ↦ 7) := by
  refine ⟨fun e ↦ ?_, fun _ ↦ by norm_num, fun e σ ↦ ?_⟩
  · have hmem1 : treeEdgeIndex e / 2 ∈ e.1 := by
      rw [← treeEdge_treeEdgeIndex e]; exact Or.inl rfl
    have hmem2 : treeEdgeIndex e + 1 ∈ e.1 := by
      rw [← treeEdge_treeEdgeIndex e]; exact Or.inr rfl
    have hm1 : Measurable[cylinderEvents (X := fun _ : ℕ ↦ Bool) e.1, inferInstance]
        (fun σ : ℕ → Bool ↦ σ (treeEdgeIndex e / 2)) :=
      measurable_cylinderEvent_apply hmem1
    have hm2 : Measurable[cylinderEvents (X := fun _ : ℕ ↦ Bool) e.1, inferInstance]
        (fun σ : ℕ → Bool ↦ σ (treeEdgeIndex e + 1)) :=
      measurable_cylinderEvent_apply hmem2
    exact (Measurable.of_discrete (f := fun p : Bool × Bool ↦ isingPairWeight p.1 p.2)).comp
      (hm1.prodMk hm2)
  · dsimp only [treeWeight, isingPairWeight]
    split_ifs <;> norm_num

private noncomputable def fairBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance instIsProbabilityMeasureFairBool : IsProbabilityMeasure fairBool := ⟨by
  simp only [fairBool, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
    mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two⟩

private lemma fairBool_singleton (b : Bool) : fairBool {b} = (1 / 2 : ℝ≥0∞) := by
  cases b <;> simp [fairBool]

private noncomputable def piPlusWeight (b : Bool) : ℝ≥0∞ :=
  if b then 4 / 5 else 1 / 5

private noncomputable def piPlus : Measure Bool :=
  (4 / 5 : ℝ≥0∞) • Measure.dirac true + (1 / 5 : ℝ≥0∞) • Measure.dirac false

private instance instIsProbabilityMeasurePiPlus : IsProbabilityMeasure piPlus := ⟨by
  simp only [piPlus, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
    mul_one]
  rw [← ENNReal.add_div, show (4 : ℝ≥0∞) + 1 = 5 by norm_num]
  exact ENNReal.div_self (by norm_num) (by simp)⟩

private lemma piPlus_singleton (b : Bool) : piPlus {b} = piPlusWeight b := by
  cases b <;> simp [piPlus, piPlusWeight]

private noncomputable def transPlusWeight (parent child : Bool) : ℝ≥0∞ :=
  match parent, child with
  | true, true => 14 / 15
  | true, false => 1 / 15
  | false, true => 8 / 15
  | false, false => 7 / 15

private noncomputable def transPlusMeasure (parent : Bool) : Measure Bool :=
  transPlusWeight parent true • Measure.dirac true +
    transPlusWeight parent false • Measure.dirac false

private instance instIsProbabilityMeasureTransPlus (parent : Bool) :
    IsProbabilityMeasure (transPlusMeasure parent) := ⟨by
  cases parent <;> simp only [transPlusMeasure, transPlusWeight, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one] <;>
    rw [← ENNReal.add_div]
  · rw [show (8 : ℝ≥0∞) + 7 = 15 by norm_num]; exact ENNReal.div_self (by norm_num) (by simp)
  · rw [show (14 : ℝ≥0∞) + 1 = 15 by norm_num]; exact ENNReal.div_self (by norm_num) (by simp)⟩

private lemma transPlusMeasure_singleton (parent child : Bool) :
    transPlusMeasure parent {child} = transPlusWeight parent child := by
  cases parent <;> cases child <;> simp [transPlusMeasure, transPlusWeight]

private noncomputable def treeStepKernel (n : ℕ) :
    Kernel (∀ _ : Finset.Iic n, Bool) Bool where
  toFun x := transPlusMeasure (x ⟨n / 2, Finset.mem_Iic.mpr (Nat.div_le_self n 2)⟩)
  measurable' := Measurable.of_discrete

private instance instIsMarkovKernelTreeStepKernel (n : ℕ) :
    IsMarkovKernel (treeStepKernel n) :=
  ⟨fun _ ↦ instIsProbabilityMeasureTransPlus _⟩

private noncomputable def muPlus : Measure (ℕ → Bool) :=
  Kernel.trajMeasure (X := fun _ : ℕ ↦ Bool) piPlus treeStepKernel

private instance instIsProbabilityMeasureMuPlus : IsProbabilityMeasure muPlus := by
  dsimp only [muPlus]; infer_instance

private lemma muPlus_map_frestrictLe_zero_singleton (σ : ∀ _ : Finset.Iic 0, Bool) :
    (muPlus.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) 0)) {σ} =
      piPlusWeight (σ ⟨0, Finset.mem_Iic.mpr le_rfl⟩) := by
  have h0 : muPlus.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) 0) =
      piPlus.map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Bool)).symm := by
    simp only [muPlus, Kernel.trajMeasure]
    rw [Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp]
  rw [h0, Measure.map_apply (MeasurableEquiv.piUnique _).symm.measurable
      (measurableSet_singleton σ)]
  have hpre : ((MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Bool)).symm) ⁻¹' {σ} =
      {σ ⟨0, Finset.mem_Iic.mpr le_rfl⟩} := by
    ext b
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hb
      have := congrFun hb ⟨0, Finset.mem_Iic.mpr le_rfl⟩
      simpa using this
    · intro hb
      ext ⟨i, hi⟩
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hi)
      subst hi0
      simpa using hb
  rw [hpre, piPlus_singleton]

private noncomputable def treeBoundaryFactor (b : Bool) : ℝ≥0∞ :=
  if b then 4 else 1

private noncomputable def muPlusPrefixFormula (N : ℕ) (σ : ℕ → Bool) : ℝ≥0∞ :=
  piPlusWeight (σ 0) * ∏ k ∈ Finset.range N, transPlusWeight (σ (k / 2)) (σ (k + 1))

private lemma muPlus_cylinder_eq (N : ℕ) (σ : ℕ → Bool) :
    muPlus {τ : ℕ → Bool | ∀ i ≤ N, τ i = σ i} = muPlusPrefixFormula N σ := by
  induction N with
  | zero =>
    have hset : {τ : ℕ → Bool | ∀ i ≤ 0, τ i = σ i} =
        Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) 0 ⁻¹'
          {Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) 0 σ} := by
      ext τ
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
        Preorder.frestrictLe_apply, Subtype.forall, Finset.mem_Iic]
    rw [hset, ← Measure.map_apply (Preorder.measurable_frestrictLe 0) (measurableSet_singleton _),
      muPlus_map_frestrictLe_zero_singleton]
    simp [muPlusPrefixFormula, Preorder.frestrictLe_apply]
  | succ n ih =>
    let x₀ : ∀ _ : Finset.Iic n, Bool := Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) n σ
    have hset : {τ : ℕ → Bool | ∀ i ≤ n + 1, τ i = σ i} =
        (fun τ : ℕ → Bool ↦ (Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) n τ, τ (n + 1))) ⁻¹'
          ({x₀} ×ˢ {σ (n + 1)}) := by
      ext τ
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
        funext_iff, Preorder.frestrictLe_apply, Subtype.forall, Finset.mem_Iic, x₀]
      constructor
      · intro h; exact ⟨fun i hi ↦ h i (hi.trans (Nat.le_succ n)), h (n + 1) le_rfl⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases eq_or_lt_of_le hi with rfl | hlt
        · exact h2
        · exact h1 i (Nat.lt_succ_iff.mp hlt)
    have hm_pair : Measurable (fun τ : ℕ → Bool ↦
        (Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) n τ, τ (n + 1))) :=
      (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
    rw [hset, ← Measure.map_apply hm_pair
        ((measurableSet_singleton x₀).prod (measurableSet_singleton (σ (n + 1))))]
    have hcompProd :
        muPlus.map (fun τ : ℕ → Bool ↦
            (Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) n τ, τ (n + 1))) =
          muPlus.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) n) ⊗ₘ treeStepKernel n :=
      (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (a := n)).symm
    rw [hcompProd, Measure.compProd_apply_prod (measurableSet_singleton x₀)
        (measurableSet_singleton (σ (n + 1))), MeasureTheory.lintegral_singleton]
    have hmeas_x0 : (muPlus.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) n)) {x₀} =
        muPlusPrefixFormula n σ := by
      rw [Measure.map_apply (Preorder.measurable_frestrictLe n) (measurableSet_singleton x₀)]
      have hpre : Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) n ⁻¹' {x₀} =
          {τ : ℕ → Bool | ∀ i ≤ n, τ i = σ i} := by
        ext τ
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff,
          Preorder.frestrictLe_apply, Subtype.forall, Finset.mem_Iic, x₀]
      rw [hpre, ih]
    rw [hmeas_x0]
    have hkern : treeStepKernel n x₀ {σ (n + 1)} = transPlusWeight (σ (n / 2)) (σ (n + 1)) :=
      transPlusMeasure_singleton (σ (n / 2)) (σ (n + 1))
    rw [hkern]
    simp only [muPlusPrefixFormula, Finset.prod_range_succ]
    ring

private lemma tree_step_identity (a b c : Bool) :
    treeBoundaryFactor a * transPlusWeight a b * transPlusWeight a c =
      (1 / 225 : ℝ≥0∞) * (isingPairWeight a b : ℝ≥0∞) * (isingPairWeight a c : ℝ≥0∞) *
        treeBoundaryFactor b * treeBoundaryFactor c := by
  have h15 : ((15 : ℝ≥0∞)⁻¹) ^ 2 = (225 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.inv_pow]; norm_num
  cases a <;> cases b <;> cases c <;>
    simp only [treeBoundaryFactor, transPlusWeight, isingPairWeight, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, ENNReal.coe_ofNat, div_eq_mul_inv] <;>
    (ring_nf; rw [h15])

private lemma muPlusPrefixFormula_two_mul (M : ℕ) (σ : ℕ → Bool) :
    muPlusPrefixFormula (2 * M) σ =
      (1 / (5 * (225 : ℝ≥0∞) ^ M)) *
        (∏ k ∈ Finset.range (2 * M), (isingPairWeight (σ (k / 2)) (σ (k + 1)) : ℝ≥0∞)) *
        (∏ j ∈ Finset.Icc M (2 * M), treeBoundaryFactor (σ j)) := by
  induction M with
  | zero =>
    simp only [mul_zero, muPlusPrefixFormula, Finset.range_zero, Finset.prod_empty, mul_one,
      pow_zero, Finset.Icc_self, Finset.prod_singleton]
    cases σ 0 <;> simp [piPlusWeight, treeBoundaryFactor, div_eq_mul_inv, mul_comm]
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    have hstep_lhs : muPlusPrefixFormula (2 * (m + 1)) σ =
        muPlusPrefixFormula (2 * m) σ * transPlusWeight (σ m) (σ (2 * m + 1)) *
          transPlusWeight (σ m) (σ (2 * m + 2)) := by
      simp only [muPlusPrefixFormula, h2, Finset.prod_range_succ]
      rw [show (2 * m) / 2 = m by omega, show (2 * m + 1) / 2 = m by omega]; ring
    have hIcc_m : Finset.Icc m (2 * m) = insert m (Finset.Icc (m + 1) (2 * m)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc_succ : Finset.Icc (m + 1) (2 * (m + 1)) =
        insert (2 * m + 2) (insert (2 * m + 1) (Finset.Icc (m + 1) (2 * m))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hprod_Icc_m : ∏ j ∈ Finset.Icc m (2 * m), treeBoundaryFactor (σ j) =
        treeBoundaryFactor (σ m) * ∏ j ∈ Finset.Icc (m + 1) (2 * m), treeBoundaryFactor (σ j) := by
      rw [hIcc_m, Finset.prod_insert (by simp)]
    have hprod_Icc_succ : ∏ j ∈ Finset.Icc (m + 1) (2 * (m + 1)), treeBoundaryFactor (σ j) =
        treeBoundaryFactor (σ (2 * m + 2)) * treeBoundaryFactor (σ (2 * m + 1)) *
          ∏ j ∈ Finset.Icc (m + 1) (2 * m), treeBoundaryFactor (σ j) := by
      rw [hIcc_succ, Finset.prod_insert (by simp), Finset.prod_insert (by simp), mul_assoc]
    have hprod_w :
        ∏ k ∈ Finset.range (2 * (m + 1)), (isingPairWeight (σ (k / 2)) (σ (k + 1)) : ℝ≥0∞) =
          (∏ k ∈ Finset.range (2 * m), (isingPairWeight (σ (k / 2)) (σ (k + 1)) : ℝ≥0∞)) *
            (isingPairWeight (σ m) (σ (2 * m + 1)) : ℝ≥0∞) *
            (isingPairWeight (σ m) (σ (2 * m + 2)) : ℝ≥0∞) := by
      simp only [h2, Finset.prod_range_succ]
      rw [show (2 * m) / 2 = m by omega, show (2 * m + 1) / 2 = m by omega]
    have hpow : (1 / (5 * (225 : ℝ≥0∞) ^ m)) * (1 / 225 : ℝ≥0∞) =
        1 / (5 * (225 : ℝ≥0∞) ^ (m + 1)) := by
      rw [pow_succ, one_div, one_div, one_div,
        ← ENNReal.mul_inv (Or.inl (by positivity))
          (Or.inl (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (by simp))))]
      congr 1; ring
    rw [hstep_lhs, ih, hprod_Icc_m, hprod_Icc_succ, hprod_w]
    have hid := tree_step_identity (σ m) (σ (2 * m + 1)) (σ (2 * m + 2))
    calc (1 / (5 * (225 : ℝ≥0∞) ^ m)) *
          (∏ k ∈ Finset.range (2 * m), (isingPairWeight (σ (k / 2)) (σ (k + 1)) : ℝ≥0∞)) *
          (treeBoundaryFactor (σ m) *
            ∏ j ∈ Finset.Icc (m + 1) (2 * m), treeBoundaryFactor (σ j)) *
          transPlusWeight (σ m) (σ (2 * m + 1)) * transPlusWeight (σ m) (σ (2 * m + 2))
        = (1 / (5 * (225 : ℝ≥0∞) ^ m)) *
          (∏ k ∈ Finset.range (2 * m), (isingPairWeight (σ (k / 2)) (σ (k + 1)) : ℝ≥0∞)) *
          (∏ j ∈ Finset.Icc (m + 1) (2 * m), treeBoundaryFactor (σ j)) *
          (treeBoundaryFactor (σ m) * transPlusWeight (σ m) (σ (2 * m + 1)) *
            transPlusWeight (σ m) (σ (2 * m + 2))) := by ring
      _ = (1 / (5 * (225 : ℝ≥0∞) ^ m)) *
          (∏ k ∈ Finset.range (2 * m), (isingPairWeight (σ (k / 2)) (σ (k + 1)) : ℝ≥0∞)) *
          (∏ j ∈ Finset.Icc (m + 1) (2 * m), treeBoundaryFactor (σ j)) *
          ((1 / 225 : ℝ≥0∞) * (isingPairWeight (σ m) (σ (2 * m + 1)) : ℝ≥0∞) *
            (isingPairWeight (σ m) (σ (2 * m + 2)) : ℝ≥0∞) *
            treeBoundaryFactor (σ (2 * m + 1)) * treeBoundaryFactor (σ (2 * m + 2))) := by
          rw [hid]
      _ = ((1 / (5 * (225 : ℝ≥0∞) ^ m)) * (1 / 225 : ℝ≥0∞)) *
          ((∏ k ∈ Finset.range (2 * m), (isingPairWeight (σ (k / 2)) (σ (k + 1)) : ℝ≥0∞)) *
            (isingPairWeight (σ m) (σ (2 * m + 1)) : ℝ≥0∞) *
            (isingPairWeight (σ m) (σ (2 * m + 2)) : ℝ≥0∞)) *
          (treeBoundaryFactor (σ (2 * m + 2)) * treeBoundaryFactor (σ (2 * m + 1)) *
            ∏ j ∈ Finset.Icc (m + 1) (2 * m), treeBoundaryFactor (σ j)) := by ring
      _ = _ := by rw [hpow]

private lemma tree_edgesTouching_subset_range (Λ : Finset ℕ) (M : ℕ)
    (hM : ∀ v ∈ Λ, v < M) :
    ∀ e ∈ treeHypergraph.edgesTouchingFinset treeHypergraph_isLocallyFinite Λ,
      treeEdgeIndex e < 2 * M := by
  intro e he
  obtain ⟨v, hvΛ, hve⟩ := treeHypergraph.mem_edgesTouchingFinset_iff_exists.mp he
  have hvlt : v < M := hM v hvΛ
  rw [← treeEdge_treeEdgeIndex e] at hve
  simp only [treeEdge, Set.mem_insert_iff, Set.mem_singleton_iff] at hve
  omega

private lemma muPlusPrefixFormula_ratio_eq (Λ : Finset ℕ) (M : ℕ)
    (hM : ∀ v ∈ Λ, v < M) (σ η : ℕ → Bool) (heq : ∀ k ∉ Λ, σ k = η k) :
    muPlusPrefixFormula (2 * M) σ *
        (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ η : ℝ≥0∞) =
      muPlusPrefixFormula (2 * M) η *
        (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ σ : ℝ≥0∞) := by
  classical
  rw [muPlusPrefixFormula_two_mul, muPlusPrefixFormula_two_mul]
  have hbdry : ∏ j ∈ Finset.Icc M (2 * M), treeBoundaryFactor (σ j) =
      ∏ j ∈ Finset.Icc M (2 * M), treeBoundaryFactor (η j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_ge : M ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_not : j ∉ Λ := fun hjΛ ↦ by have := hM j hjΛ; omega
    rw [heq j hj_not]
  let E_Λ : Finset ℕ :=
    (treeHypergraph.edgesTouchingFinset treeHypergraph_isLocallyFinite Λ).image treeEdgeIndex
  have hsub : E_Λ ⊆ Finset.range (2 * M) := fun k hk ↦ by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (tree_edgesTouching_subset_range Λ M hM e he)
  have hprod_EΛ : ∀ ξ : ℕ → Bool,
      (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ ξ : ℝ≥0∞) =
        ∏ k ∈ E_Λ, (isingPairWeight (ξ (k / 2)) (ξ (k + 1)) : ℝ≥0∞) := fun ξ ↦ by
    rw [preModProdWeight_apply]
    push_cast
    symm
    refine Finset.prod_image fun e₁ _ e₂ _ heq_idx ↦
      Subtype.ext ((treeEdge_treeEdgeIndex e₁).symm.trans (heq_idx ▸ treeEdge_treeEdgeIndex e₂))
  have hsdiff :
      ∏ k ∈ Finset.range (2 * M) \ E_Λ, (isingPairWeight (σ (k / 2)) (σ (k + 1)) : ℝ≥0∞) =
        ∏ k ∈ Finset.range (2 * M) \ E_Λ, (isingPairWeight (η (k / 2)) (η (k + 1)) : ℝ≥0∞) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk_not : k ∉ E_Λ := (Finset.mem_sdiff.mp hk).2
    have hnot_touch : (⟨treeEdge k, ⟨k, rfl⟩⟩ : ↥E(treeHypergraph)) ∉
        treeHypergraph.edgesTouchingFinset treeHypergraph_isLocallyFinite Λ := fun hmem ↦
      hk_not (Finset.mem_image.mpr ⟨⟨treeEdge k, ⟨k, rfl⟩⟩, hmem, treeEdgeIndex_mk k⟩)
    have h1 : k / 2 ∉ Λ := fun hmem ↦
      hnot_touch (treeHypergraph.mem_edgesTouchingFinset_iff_exists.mpr
        ⟨k / 2, hmem, Or.inl rfl⟩)
    have h2 : k + 1 ∉ Λ := fun hmem ↦
      hnot_touch (treeHypergraph.mem_edgesTouchingFinset_iff_exists.mpr
        ⟨k + 1, hmem, Or.inr rfl⟩)
    rw [heq (k / 2) h1, heq (k + 1) h2]
  rw [hprod_EΛ σ, hprod_EΛ η, hbdry,
    ← Finset.prod_sdiff hsub (f := fun k ↦ (isingPairWeight (σ (k / 2)) (σ (k + 1)) : ℝ≥0∞)),
    ← Finset.prod_sdiff hsub (f := fun k ↦ (isingPairWeight (η (k / 2)) (η (k + 1)) : ℝ≥0∞)),
    hsdiff]
  ring

private lemma measure_pi_fairBool_singleton {α : Type*} [Fintype α] (ξ : α → Bool) :
    (Measure.pi fun _ : α ↦ fairBool) {ξ} = (1 / 2 : ℝ≥0∞) ^ Fintype.card α := by
  have hpi : ({ξ} : Set (α → Bool)) = Set.univ.pi fun a ↦ {ξ a} := by ext f; simp [funext_iff]
  rw [hpi, Measure.pi_pi]
  simp [fairBool_singleton]

private lemma preModKernel_tree_cylinder_eq (Λ : Finset ℕ) (M : ℕ) (hM : ∀ v ∈ Λ, v < M)
    (σ η : ℕ → Bool) :
    preModKernel treeHypergraph treeHypergraph_isLocallyFinite treeWeight fairBool Λ η
        {τ : ℕ → Bool | ∀ i ≤ 2 * M, τ i = σ i} =
      if ∀ i ≤ 2 * M, i ∉ Λ → η i = σ i then
        (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ σ : ℝ≥0∞) /
          ∑ ξ : ↥Λ → Bool,
            (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ
              (patchFinset Λ ξ η) : ℝ≥0∞)
      else 0 := by
  classical
  have hset_meas : MeasurableSet {τ : ℕ → Bool | ∀ i ≤ 2 * M, τ i = σ i} := by
    rw [show {τ : ℕ → Bool | ∀ i ≤ 2 * M, τ i = σ i} =
        Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) (2 * M) ⁻¹'
          {Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) (2 * M) σ} by
      ext τ; simp [funext_iff, Preorder.frestrictLe_apply]]
    exact (Preorder.measurable_frestrictLe (2 * M)) (measurableSet_singleton _)
  have hw := isPreModWeights_treeWeight
  have hZ : preModPartition treeHypergraph treeHypergraph_isLocallyFinite treeWeight fairBool Λ η =
      (1 / 2 : ℝ≥0∞) ^ Fintype.card ↥Λ *
        ∑ ξ : ↥Λ → Bool,
          (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ
            (patchFinset Λ ξ η) : ℝ≥0∞) := by
    rw [preModPartition_def, lintegral_fintype]
    simp_rw [measure_pi_fairBool_singleton, mul_comm _ ((1 / 2 : ℝ≥0∞) ^ Fintype.card ↥Λ),
      ← Finset.mul_sum]
  have hm_prod : Measurable fun x : ℕ → Bool ↦
      (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ x : ℝ≥0∞) *
        {τ : ℕ → Bool | ∀ i ≤ 2 * M, τ i = σ i}.indicator 1 x :=
    (measurable_coe_nnreal_ennreal.comp
      (measurable_preModProdWeight treeHypergraph_isLocallyFinite hw Λ)).mul
      (measurable_one.indicator hset_meas)
  rw [← lintegral_indicator_one hset_meas,
    lintegral_preModKernel treeHypergraph_isLocallyFinite hw fairBool Λ η
      (measurable_one.indicator hset_meas),
    lintegral_preModRefKernel fairBool Λ η hm_prod, lintegral_fintype, hZ]
  simp_rw [measure_pi_fairBool_singleton]
  have hpow_ne0 : ((1 / 2 : ℝ≥0∞) ^ Fintype.card ↥Λ) ≠ 0 :=
    pow_ne_zero _ (ENNReal.div_ne_zero.mpr ⟨by norm_num, by simp⟩)
  have hpow_neTop : ((1 / 2 : ℝ≥0∞) ^ Fintype.card ↥Λ) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  split_ifs with hmatch
  · let ξ₀ : ↥Λ → Bool := fun v ↦ σ v.1
    have hsum_single :
        ∑ ξ : ↥Λ → Bool,
          (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ
              (patchFinset Λ ξ η) : ℝ≥0∞) *
            ({τ : ℕ → Bool | ∀ i ≤ 2 * M, τ i = σ i}.indicator 1 (patchFinset Λ ξ η)) *
            (1 / 2 : ℝ≥0∞) ^ Fintype.card ↥Λ =
          (1 / 2 : ℝ≥0∞) ^ Fintype.card ↥Λ *
            (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ
              (patchFinset Λ ξ₀ η) : ℝ≥0∞) := by
      rw [Finset.sum_eq_single ξ₀]
      · have hmem : patchFinset Λ ξ₀ η ∈ {τ : ℕ → Bool | ∀ i ≤ 2 * M, τ i = σ i} := fun i hi ↦ by
          by_cases hiΛ : i ∈ Λ
          · simp [hiΛ, ξ₀]
          · simp [hiΛ, hmatch i hi hiΛ]
        rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, mul_comm]
      · intro ξ _ hne
        have hnot : patchFinset Λ ξ η ∉ {τ : ℕ → Bool | ∀ i ≤ 2 * M, τ i = σ i} := fun hmem ↦ by
          apply hne; ext ⟨v, hvΛ⟩
          have hvle : v ≤ 2 * M := by have := hM v hvΛ; omega
          simpa [hvΛ, ξ₀] using hmem v hvle
        simp [hnot]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum_single, ENNReal.mul_div_mul_left _ _ hpow_ne0 hpow_neTop]
    congr 1
    have hpeq : preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ
        (patchFinset Λ ξ₀ η) =
        preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ σ := by
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have he_lt := tree_edgesTouching_subset_range Λ M hM e he
      have hpatch_eq : ∀ i ≤ 2 * M, patchFinset Λ ξ₀ η i = σ i := fun i hi ↦ by
        by_cases hiΛ : i ∈ Λ
        · simp [hiΛ, ξ₀]
        · simp [hiΛ, hmatch i hi hiΛ]
      dsimp only [treeWeight]
      rw [hpatch_eq _ (by omega), hpatch_eq _ (by omega)]
    rw [hpeq]
  · have hsum_zero :
        ∑ ξ : ↥Λ → Bool,
          (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ
              (patchFinset Λ ξ η) : ℝ≥0∞) *
            ({τ : ℕ → Bool | ∀ i ≤ 2 * M, τ i = σ i}.indicator 1 (patchFinset Λ ξ η)) *
            (1 / 2 : ℝ≥0∞) ^ Fintype.card ↥Λ = 0 := by
      refine Finset.sum_eq_zero fun ξ _ ↦ ?_
      have hnot : patchFinset Λ ξ η ∉ {τ : ℕ → Bool | ∀ i ≤ 2 * M, τ i = σ i} := fun hmem ↦
        hmatch fun i hi hiΛ ↦ by simpa [hiΛ] using hmem i hi
      simp [hnot]
    rw [hsum_zero, ENNReal.zero_div]

private lemma muPlus_bind_preModKernel_even (Λ : Finset ℕ) (M : ℕ) (hM : ∀ v ∈ Λ, v < M) :
    (muPlus.bind
        (preModKernel treeHypergraph treeHypergraph_isLocallyFinite treeWeight fairBool Λ)).map
        (Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) (2 * M)) =
      muPlus.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) (2 * M)) := by
  classical
  have hw := isPreModWeights_treeWeight
  have hmk := isMarkovKernel_preModKernel treeHypergraph_isLocallyFinite hw fairBool Λ
  refine Measure.ext_of_singleton fun s ↦ ?_
  let σ : ℕ → Bool := fun i ↦ if hi : i ≤ 2 * M then s ⟨i, Finset.mem_Iic.mpr hi⟩ else false
  have hpre : Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) (2 * M) ⁻¹' {s} =
      {τ : ℕ → Bool | ∀ i ≤ 2 * M, τ i = σ i} := by
    ext τ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff,
      Preorder.frestrictLe_apply, Subtype.forall, Finset.mem_Iic, σ]
    exact forall₂_congr fun i hi ↦ by simp [hi]
  have hset_meas : MeasurableSet {τ : ℕ → Bool | ∀ i ≤ 2 * M, τ i = σ i} :=
    hpre ▸ (Preorder.measurable_frestrictLe (2 * M)) (measurableSet_singleton s)
  rw [Measure.map_apply (Preorder.measurable_frestrictLe (2 * M)) (measurableSet_singleton s),
    Measure.map_apply (Preorder.measurable_frestrictLe (2 * M)) (measurableSet_singleton s),
    hpre, Measure.bind_apply hset_meas (Kernel.measurable _).aemeasurable]
  simp_rw [preModKernel_tree_cylinder_eq Λ M hM σ]
  let g : (∀ _ : Finset.Iic (2 * M), Bool) → ℝ≥0∞ := fun t ↦
    let η : ℕ → Bool := fun i ↦ if hi : i ≤ 2 * M then t ⟨i, Finset.mem_Iic.mpr hi⟩ else false
    if ∀ i ≤ 2 * M, i ∉ Λ → η i = σ i then
      (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ σ : ℝ≥0∞) /
        ∑ ξ : ↥Λ → Bool,
          (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ
            (patchFinset Λ ξ η) : ℝ≥0∞)
    else 0
  have hcomp : (fun η : ℕ → Bool ↦
      if ∀ i ≤ 2 * M, i ∉ Λ → η i = σ i then
        (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ σ : ℝ≥0∞) /
          ∑ ξ : ↥Λ → Bool,
            (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ
              (patchFinset Λ ξ η) : ℝ≥0∞)
      else 0) = g ∘ Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) (2 * M) := by
    ext η
    dsimp only [Function.comp_apply, g]
    have hagree : ∀ i ≤ 2 * M,
        (if hi : i ≤ 2 * M then Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) (2 * M) η
          ⟨i, Finset.mem_Iic.mpr hi⟩ else false) = η i := fun i hi ↦ by
      simp [hi, Preorder.frestrictLe_apply]
    have hcond : (∀ i ≤ 2 * M, i ∉ Λ → η i = σ i) ↔
        (∀ i ≤ 2 * M, i ∉ Λ →
          (if hi : i ≤ 2 * M then Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) (2 * M) η
            ⟨i, Finset.mem_Iic.mpr hi⟩ else false) = σ i) :=
      forall₃_congr fun i hi _ ↦ by rw [hagree i hi]
    by_cases hc : ∀ i ≤ 2 * M, i ∉ Λ → η i = σ i
    · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc)]
      congr 1
      refine Finset.sum_congr rfl fun ξ _ ↦ congrArg ((↑) : ℝ≥0 → ℝ≥0∞) ?_
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have he_lt := tree_edgesTouching_subset_range Λ M hM e he
      have h1 : treeEdgeIndex e / 2 ≤ 2 * M := by omega
      have h2 : treeEdgeIndex e + 1 ≤ 2 * M := by omega
      dsimp only [treeWeight]
      by_cases hm1 : treeEdgeIndex e / 2 ∈ Λ <;> by_cases hm2 : treeEdgeIndex e + 1 ∈ Λ
      · simp [hm1, hm2]
      · rw [patchFinset_of_mem _ _ hm1, patchFinset_of_mem _ _ hm1,
          patchFinset_of_notMem _ _ hm2, patchFinset_of_notMem _ _ hm2, hagree _ h2]
      · rw [patchFinset_of_notMem _ _ hm1, patchFinset_of_notMem _ _ hm1,
          patchFinset_of_mem _ _ hm2, patchFinset_of_mem _ _ hm2, hagree _ h1]
      · rw [patchFinset_of_notMem _ _ hm1, patchFinset_of_notMem _ _ hm1,
          patchFinset_of_notMem _ _ hm2, patchFinset_of_notMem _ _ hm2,
          hagree _ h1, hagree _ h2]
    · rw [ite_eq_right hc, ite_eq_right (mt hcond.mpr hc)]
  have hlint : ∫⁻ η, g (Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) (2 * M) η) ∂muPlus =
      ∫⁻ t, g t ∂(muPlus.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) (2 * M))) :=
    (lintegral_map Measurable.of_discrete (Preorder.measurable_frestrictLe (2 * M))).symm
  rw [show (∫⁻ η, (if ∀ i ≤ 2 * M, i ∉ Λ → η i = σ i then
        (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ σ : ℝ≥0∞) /
          ∑ ξ : ↥Λ → Bool,
            (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ
              (patchFinset Λ ξ η) : ℝ≥0∞)
      else 0) ∂muPlus) =
      ∫⁻ η, g (Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) (2 * M) η) ∂muPlus from
    lintegral_congr fun η ↦ congrFun hcomp η, hlint, lintegral_fintype, muPlus_cylinder_eq]
  let patchPrefix : (↥Λ → Bool) → (∀ _ : Finset.Iic (2 * M), Bool) := fun ξ i ↦
    if hi : i.1 ∈ Λ then ξ ⟨i.1, hi⟩ else σ i.1
  have hpatch_inj : Function.Injective patchPrefix := fun ξ₁ ξ₂ heq ↦ by
    ext ⟨v, hv⟩
    have hv_le : v ≤ 2 * M := by have := hM v hv; omega
    simpa [patchPrefix, hv] using congrFun heq ⟨v, Finset.mem_Iic.mpr hv_le⟩
  let S_Λ : Finset (∀ _ : Finset.Iic (2 * M), Bool) := Finset.univ.image patchPrefix
  have hsum_restrict :
      ∑ t : ∀ _ : Finset.Iic (2 * M), Bool,
          g t * (muPlus.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) (2 * M))) {t} =
        ∑ t ∈ S_Λ,
          g t * (muPlus.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) (2 * M))) {t} := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S_Λ) fun t _ ht ↦ ?_
    have hnot : ¬ (∀ i ≤ 2 * M, i ∉ Λ →
        (if hi : i ≤ 2 * M then t ⟨i, Finset.mem_Iic.mpr hi⟩ else false) = σ i) := fun hcond ↦ by
      apply ht
      refine Finset.mem_image.mpr
        ⟨fun v ↦ t ⟨v.1, Finset.mem_Iic.mpr (by have := hM v.1 v.2; omega)⟩,
          Finset.mem_univ _, ?_⟩
      ext ⟨i, hi⟩
      have hi_le : i ≤ 2 * M := Finset.mem_Iic.mp hi
      by_cases hiΛ : i ∈ Λ
      · simp [patchPrefix, hiΛ]
      · simpa [patchPrefix, hiΛ, hi_le] using (hcond i hi_le hiΛ).symm
    simp [g, hnot]
  rw [hsum_restrict, Finset.sum_image (fun _ _ _ _ h ↦ hpatch_inj h)]
  have hterm_eq : ∀ ξ : ↥Λ → Bool,
      g (patchPrefix ξ) *
        (muPlus.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) (2 * M))) {patchPrefix ξ} =
        ((preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ
            (patchFinset Λ ξ σ) : ℝ≥0∞) /
          ∑ ζ : ↥Λ → Bool,
            (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ
              (patchFinset Λ ζ σ) : ℝ≥0∞)) *
          muPlusPrefixFormula (2 * M) σ := fun ξ ↦ by
    let η_ξ : ℕ → Bool := fun i ↦
      if hi : i ≤ 2 * M then patchPrefix ξ ⟨i, Finset.mem_Iic.mpr hi⟩ else false
    have hcond_ξ : ∀ i ≤ 2 * M, i ∉ Λ → η_ξ i = σ i := fun i hi hiΛ ↦ by
      simp [η_ξ, patchPrefix, hi, hiΛ]
    have hg_val : g (patchPrefix ξ) =
        (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ σ : ℝ≥0∞) /
          ∑ ζ : ↥Λ → Bool,
            (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ
              (patchFinset Λ ζ σ) : ℝ≥0∞) := by
      change (if ∀ i ≤ 2 * M, i ∉ Λ → η_ξ i = σ i then _ else 0) = _
      rw [ite_eq_left hcond_ξ]
      congr 1
      refine Finset.sum_congr rfl fun ζ _ ↦ congrArg ((↑) : ℝ≥0 → ℝ≥0∞) ?_
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have he_lt := tree_edgesTouching_subset_range Λ M hM e he
      have h1 : treeEdgeIndex e / 2 ≤ 2 * M := by omega
      have h2 : treeEdgeIndex e + 1 ≤ 2 * M := by omega
      dsimp only [treeWeight]
      by_cases hm1 : treeEdgeIndex e / 2 ∈ Λ <;> by_cases hm2 : treeEdgeIndex e + 1 ∈ Λ
      · simp [hm1, hm2]
      · rw [patchFinset_of_mem _ _ hm1, patchFinset_of_mem _ _ hm1,
          patchFinset_of_notMem _ _ hm2, patchFinset_of_notMem _ _ hm2]
        exact congrArg (isingPairWeight _) (hcond_ξ _ h2 hm2)
      · rw [patchFinset_of_notMem _ _ hm1, patchFinset_of_notMem _ _ hm1,
          patchFinset_of_mem _ _ hm2, patchFinset_of_mem _ _ hm2]
        exact congrArg (fun x ↦ isingPairWeight x _) (hcond_ξ _ h1 hm1)
      · rw [patchFinset_of_notMem _ _ hm1, patchFinset_of_notMem _ _ hm1,
          patchFinset_of_notMem _ _ hm2, patchFinset_of_notMem _ _ hm2]
        exact congrArg₂ isingPairWeight (hcond_ξ _ h1 hm1) (hcond_ξ _ h2 hm2)
    have hmu_val :
        (muPlus.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) (2 * M))) {patchPrefix ξ} =
          muPlusPrefixFormula (2 * M) (patchFinset Λ ξ σ) := by
      rw [Measure.map_apply (Preorder.measurable_frestrictLe (2 * M)) (measurableSet_singleton _)]
      have hpre_ξ : Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) (2 * M) ⁻¹' {patchPrefix ξ} =
          {τ : ℕ → Bool | ∀ i ≤ 2 * M, τ i = patchFinset Λ ξ σ i} := by
        ext τ
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff,
          Preorder.frestrictLe_apply, Subtype.forall, Finset.mem_Iic]
        exact forall₂_congr fun i _ ↦ by by_cases hiΛ : i ∈ Λ <;> simp [patchPrefix, hiΛ]
      rw [hpre_ξ, muPlus_cylinder_eq]
    rw [hg_val, hmu_val]
    have hratio := muPlusPrefixFormula_ratio_eq Λ M hM σ (patchFinset Λ ξ σ)
      (fun k hk ↦ (patchFinset_of_notMem _ _ hk).symm)
    simp only [div_eq_mul_inv]
    calc (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ σ : ℝ≥0∞) *
          (∑ ζ : ↥Λ → Bool, (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite
            treeWeight Λ (patchFinset Λ ζ σ) : ℝ≥0∞))⁻¹ *
          muPlusPrefixFormula (2 * M) (patchFinset Λ ξ σ)
        = muPlusPrefixFormula (2 * M) (patchFinset Λ ξ σ) *
          (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ σ : ℝ≥0∞) *
          (∑ ζ : ↥Λ → Bool, (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite
            treeWeight Λ (patchFinset Λ ζ σ) : ℝ≥0∞))⁻¹ := by ring
      _ = muPlusPrefixFormula (2 * M) σ *
          (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ
            (patchFinset Λ ξ σ) : ℝ≥0∞) *
          (∑ ζ : ↥Λ → Bool, (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite
            treeWeight Λ (patchFinset Λ ζ σ) : ℝ≥0∞))⁻¹ := by rw [← hratio]
      _ = _ := by ring
  simp_rw [hterm_eq, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← div_eq_mul_inv]
  have hden_pos : (∑ ζ : ↥Λ → Bool,
      (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ
        (patchFinset Λ ζ σ) : ℝ≥0∞)) ≠ 0 := by
    intro h0
    have hzero := Finset.sum_eq_zero_iff.mp h0 (fun _ ↦ false) (Finset.mem_univ _)
    exact (ENNReal.coe_pos.mpr
      (preModProdWeight_pos treeHypergraph_isLocallyFinite hw Λ _)).ne' hzero
  have hden_neTop : (∑ ζ : ↥Λ → Bool,
      (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ
        (patchFinset Λ ζ σ) : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.coe_ne_top
  rw [ENNReal.div_self hden_pos hden_neTop, one_mul]

private lemma muPlus_bind_preModKernel_eq (Λ : Finset ℕ) :
    muPlus.bind (preModKernel treeHypergraph treeHypergraph_isLocallyFinite treeWeight fairBool Λ) =
      muPlus := by
  let ν := muPlus.bind
    (preModKernel treeHypergraph treeHypergraph_isLocallyFinite treeWeight fairBool Λ)
  let M₀ : ℕ := Λ.sup id + 1
  have hM₀ : ∀ v ∈ Λ, v < M₀ := fun v hv ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hv)
  have hmap_eq : ∀ n : ℕ, 2 * M₀ ≤ n →
      ν.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) n) =
        muPlus.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) n) := fun n _ ↦ by
    let M : ℕ := n + M₀
    have hM : ∀ v ∈ Λ, v < M := fun v hv ↦ lt_of_lt_of_le (hM₀ v hv) (Nat.le_add_left M₀ n)
    have hn_le : n ≤ 2 * M := by omega
    rw [← Preorder.frestrictLe₂_comp_frestrictLe (π := fun _ : ℕ ↦ Bool) hn_le,
      ← Measure.map_map (Preorder.measurable_frestrictLe₂ hn_le)
        (Preorder.measurable_frestrictLe (2 * M)),
      ← Measure.map_map (Preorder.measurable_frestrictLe₂ hn_le)
        (Preorder.measurable_frestrictLe (2 * M)),
      muPlus_bind_preModKernel_even Λ M hM]
  have hP_proj := MeasureTheory.isProjectiveMeasureFamily_inducedFamily
    (X := fun _ : ℕ ↦ Bool)
    (fun n ↦ muPlus.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) n)) fun a b hab ↦ by
      rw [Measure.map_map (Preorder.measurable_frestrictLe₂ hab)
        (Preorder.measurable_frestrictLe b),
        Preorder.frestrictLe₂_comp_frestrictLe hab]
  have hμ_lim := (MeasureTheory.isProjectiveLimit_nat_iff hP_proj muPlus).mpr fun n ↦ by
    rw [MeasureTheory.inducedFamily_Iic]
  have hν_lim := (MeasureTheory.isProjectiveLimit_nat_iff' hP_proj ν (2 * M₀)).mpr fun n hn ↦ by
    rw [MeasureTheory.inducedFamily_Iic, hmap_eq n hn]
  have _ : ∀ I : Finset ℕ, IsFiniteMeasure
      (MeasureTheory.inducedFamily (X := fun _ : ℕ ↦ Bool)
        (fun n ↦ muPlus.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) n)) I) := fun I ↦ by
    rw [← hμ_lim I]
    exact ⟨by rw [Measure.map_apply (Finset.measurable_restrict I) MeasurableSet.univ]; simp⟩
  exact hν_lim.unique hμ_lim

private lemma isVolDLRCompatible_of_bind_eq {V S : Type*} [MeasurableSpace S]
    {H : Hypergraph V} (hH : H.IsLocallyFinite) {h : ↥E(H) → (V → S) → ℝ≥0}
    {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M) (χ : Measure S)
    [IsProbabilityMeasure χ] {μ : Measure (V → S)} [IsProbabilityMeasure μ]
    (hbind : ∀ Γ : Finset V, μ.bind (preModKernel H hH h χ Γ) = μ) :
    IsVolDLRCompatible (preModKernel H hH h χ) μ := by
  rw [isVolDLRCompatible_iff]
  intro Γ g hg ⟨M₀, hM₀⟩
  have hmk := isMarkovKernel_preModKernel hH hw χ Γ
  have hsplice : ∀ ξ : V → S,
      ∫ ξ', g (spliceConfig Γ ξ' ξ) ∂(preModKernel H hH h χ Γ ξ) =
        ∫ ξ', g ξ' ∂(preModKernel H hH h χ Γ ξ) := fun ξ ↦ by
    have hm_sp : Measurable (fun ξ' : V → S ↦ spliceConfig Γ ξ' ξ) :=
      (measurable_uncurry_spliceConfig Γ).comp (measurable_id.prodMk measurable_const)
    change ∫ ξ', (g ∘ fun ξ' ↦ spliceConfig Γ ξ' ξ) ξ' ∂(preModKernel H hH h χ Γ ξ) = _
    rw [integral_preModKernel hH hw χ Γ ξ (hg.comp hm_sp), integral_preModKernel hH hw χ Γ ξ hg]
    congr 1
    have hm_w := NNReal.continuous_coe.measurable.comp (measurable_preModProdWeight hH hw Γ)
    have hL := integral_preModRefKernel χ Γ ξ (hm_w.mul (hg.comp hm_sp))
    have hR := integral_preModRefKernel χ Γ ξ (hm_w.mul hg)
    dsimp only [Pi.mul_apply, Function.comp_apply] at hL hR ⊢
    rw [hL, hR]; simp_rw [spliceConfig_patchFinset]
  simp_rw [hsplice]
  let m_prod := μ.compProd (preModKernel H hH h χ Γ)
  have hmap : m_prod.map Prod.snd = μ.bind (preModKernel H hH h χ Γ) := by
    ext A hA
    rw [Measure.map_apply measurable_snd hA, Measure.compProd_apply (measurable_snd hA),
      Measure.bind_apply hA (preModKernel H hH h χ Γ).measurable.aemeasurable]; rfl
  have hg_int : Integrable g (μ.bind (preModKernel H hH h χ Γ)) := by
    rw [hbind Γ]
    exact Integrable.of_bound hg.aestronglyMeasurable M₀
      (Filter.Eventually.of_forall fun ξ ↦ by simpa [Real.norm_eq_abs] using hM₀ ξ)
  calc ∫ ξ, g ξ ∂μ = ∫ ξ, g ξ ∂(μ.bind (preModKernel H hH h χ Γ)) := by rw [hbind Γ]
    _ = ∫ ξ, g ξ ∂(m_prod.map Prod.snd) := by rw [hmap]
    _ = ∫ p, g p.2 ∂m_prod := integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable
    _ = ∫ ξ, (∫ ξ', g ξ' ∂(preModKernel H hH h χ Γ ξ)) ∂μ :=
        Measure.integral_compProd ((hmap ▸ hg_int).comp_measurable measurable_snd)

private def spinFlip (τ : ℕ → Bool) : ℕ → Bool := fun n ↦ !(τ n)

private lemma measurable_spinFlip : Measurable spinFlip :=
  measurable_pi_iff.mpr fun n ↦ Measurable.of_discrete.comp (measurable_pi_apply n)

private noncomputable def muMinus : Measure (ℕ → Bool) := muPlus.map spinFlip

private instance instIsProbabilityMeasureMuMinus : IsProbabilityMeasure muMinus :=
  ⟨by rw [muMinus, Measure.map_apply measurable_spinFlip MeasurableSet.univ]; simp⟩

private lemma preModRefKernel_tree_map_spinFlip (Λ : Finset ℕ) (η : ℕ → Bool) :
    (preModRefKernel fairBool Λ η).map spinFlip = preModRefKernel fairBool Λ (spinFlip η) := by
  rw [preModRefKernel_apply, preModRefKernel_apply,
    Measure.map_map measurable_spinFlip (measurable_patchFinset_left Λ η)]
  let flipΛ : (↥Λ → Bool) → (↥Λ → Bool) := fun ξ v ↦ !(ξ v)
  have hm_flipΛ : Measurable flipΛ := Measurable.of_discrete
  have hpi_flip : (Measure.pi fun _ : ↥Λ ↦ fairBool).map flipΛ =
      Measure.pi fun _ : ↥Λ ↦ fairBool := by
    refine Measure.ext_of_singleton fun ξ ↦ ?_
    rw [Measure.map_apply hm_flipΛ (measurableSet_singleton ξ)]
    have hpre : flipΛ ⁻¹' {ξ} = {flipΛ ξ} := by
      ext ζ; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, flipΛ]
      exact forall_congr' fun v ↦ by cases ζ v <;> cases ξ v <;> decide
    rw [hpre, measure_pi_fairBool_singleton, measure_pi_fairBool_singleton]
  have hcomm : spinFlip ∘ (fun ξ ↦ patchFinset Λ ξ η) =
      (fun ξ ↦ patchFinset Λ ξ (spinFlip η)) ∘ flipΛ := by
    ext ξ k; by_cases hk : k ∈ Λ <;> simp [spinFlip, flipΛ, hk]
  rw [hcomm, ← Measure.map_map (measurable_patchFinset_left Λ (spinFlip η)) hm_flipΛ, hpi_flip]

private lemma treeWeight_spinFlip (e : ↥E(treeHypergraph)) (σ : ℕ → Bool) :
    treeWeight e (spinFlip σ) = treeWeight e σ := by
  have hnot : ∀ a b : Bool, isingPairWeight (!a) (!b) = isingPairWeight a b := by
    intro a b; cases a <;> cases b <;> rfl
  exact hnot _ _

private lemma preModProdWeight_tree_spinFlip (Λ : Finset ℕ) (σ : ℕ → Bool) :
    preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ (spinFlip σ) =
      preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ σ := by
  simp only [preModProdWeight_apply, treeWeight_spinFlip]

private lemma preModKernel_tree_map_spinFlip (Λ : Finset ℕ) (η : ℕ → Bool) :
    (preModKernel treeHypergraph treeHypergraph_isLocallyFinite treeWeight fairBool Λ η).map
        spinFlip =
      preModKernel treeHypergraph treeHypergraph_isLocallyFinite treeWeight fairBool Λ
        (spinFlip η) := by
  have hw := isPreModWeights_treeWeight
  have hm_w : Measurable fun σ : ℕ → Bool ↦
      (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ σ : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp
      (measurable_preModProdWeight treeHypergraph_isLocallyFinite hw Λ)
  have hZ : preModPartition treeHypergraph treeHypergraph_isLocallyFinite treeWeight fairBool Λ
        (spinFlip η) =
      preModPartition treeHypergraph treeHypergraph_isLocallyFinite treeWeight fairBool Λ η := by
    rw [preModPartition_eq_lintegral_preModRefKernel treeHypergraph_isLocallyFinite hw,
      preModPartition_eq_lintegral_preModRefKernel treeHypergraph_isLocallyFinite hw,
      ← preModRefKernel_tree_map_spinFlip Λ η, lintegral_map hm_w measurable_spinFlip]
    simp_rw [preModProdWeight_tree_spinFlip]
  ext A hA
  have hm_prod : Measurable fun σ : ℕ → Bool ↦
      (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight Λ σ : ℝ≥0∞) *
        A.indicator 1 σ := hm_w.mul (measurable_one.indicator hA)
  rw [Measure.map_apply measurable_spinFlip hA, ← lintegral_indicator_one (measurable_spinFlip hA),
    ← lintegral_indicator_one hA,
    lintegral_preModKernel treeHypergraph_isLocallyFinite hw fairBool Λ η
      (measurable_one.indicator (measurable_spinFlip hA)),
    lintegral_preModKernel treeHypergraph_isLocallyFinite hw fairBool Λ (spinFlip η)
      (measurable_one.indicator hA), hZ, ← preModRefKernel_tree_map_spinFlip Λ η,
    lintegral_map hm_prod measurable_spinFlip]
  congr 1
  refine lintegral_congr fun σ ↦ ?_
  rw [preModProdWeight_tree_spinFlip]
  by_cases hσ : spinFlip σ ∈ A <;> simp [hσ]

private lemma muMinus_bind_preModKernel_eq (Λ : Finset ℕ) :
    muMinus.bind
        (preModKernel treeHypergraph treeHypergraph_isLocallyFinite treeWeight fairBool Λ) =
      muMinus := by
  have hw := isPreModWeights_treeWeight
  have hmk := isMarkovKernel_preModKernel treeHypergraph_isLocallyFinite hw fairBool Λ
  ext A hA
  rw [muMinus, Measure.bind_apply hA (Kernel.measurable _).aemeasurable,
    lintegral_map ((preModKernel treeHypergraph treeHypergraph_isLocallyFinite treeWeight
      fairBool Λ).measurable_coe hA) measurable_spinFlip,
    Measure.map_apply measurable_spinFlip hA]
  have hstep : ∀ η : ℕ → Bool,
      preModKernel treeHypergraph treeHypergraph_isLocallyFinite treeWeight fairBool Λ
        (spinFlip η) A =
      preModKernel treeHypergraph treeHypergraph_isLocallyFinite treeWeight fairBool Λ η
        (spinFlip ⁻¹' A) := fun η ↦ by
    rw [← preModKernel_tree_map_spinFlip Λ η, Measure.map_apply measurable_spinFlip hA]
  simp_rw [hstep]
  rw [← Measure.bind_apply (measurable_spinFlip hA) (Kernel.measurable _).aemeasurable,
    muPlus_bind_preModKernel_eq Λ]

private def twoTreeEdge (p : Bool × ℕ) : Set (Bool × ℕ) :=
  {(p.1, p.2 / 2), (p.1, p.2 + 1)}

private lemma twoTreeEdge_injective : Function.Injective twoTreeEdge := by
  rintro ⟨b₁, k₁⟩ ⟨b₂, k₂⟩ hab
  have h1 : (b₁, k₁ + 1) ∈ twoTreeEdge (b₂, k₂) := hab ▸ (Or.inr rfl)
  have h2 : (b₂, k₂ + 1) ∈ twoTreeEdge (b₁, k₁) := hab.symm ▸ (Or.inr rfl)
  simp only [twoTreeEdge, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h1 h2
  rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
    (congr 1; omega)

private def twoTreeHypergraph : Hypergraph (Bool × ℕ) where
  vertexSet := Set.univ
  edgeSet := Set.range twoTreeEdge
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma twoTreeHypergraph_isLocallyFinite : twoTreeHypergraph.IsLocallyFinite := by
  rintro ⟨b, v⟩
  refine ({twoTreeEdge (b, 2 * v), twoTreeEdge (b, 2 * v + 1), twoTreeEdge (b, v - 1)} :
      Set (Set (Bool × ℕ))).toFinite.subset ?_
  rintro e ⟨⟨⟨b', k⟩, rfl⟩, hmem⟩
  simp only [twoTreeEdge, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem ⊢
  rcases hmem with ⟨rfl, h1⟩ | ⟨rfl, h2⟩
  · have hk : k = 2 * v ∨ k = 2 * v + 1 := by omega
    rcases hk with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · right; right
    have hk : k = v - 1 := by omega
    rw [hk]

private lemma twoTreeHypergraph_hasFiniteEdges : ∀ e ∈ E(twoTreeHypergraph), e.Finite :=
  fun _ ⟨p, hp⟩ ↦ hp ▸ ((Set.finite_singleton (p.1, p.2 + 1)).insert (p.1, p.2 / 2))

private lemma twoTreeHypergraph_infinite_edgeSet : E(twoTreeHypergraph).Infinite :=
  Set.infinite_range_of_injective twoTreeEdge_injective

private lemma twoTreeHypergraph_two_uniform :
    ∀ e ∈ E(twoTreeHypergraph), e.ncard = 2 := by
  rintro _ ⟨⟨b, k⟩, rfl⟩
  refine Set.ncard_pair fun h ↦ ?_
  have hk := (Prod.mk.inj h).2
  omega

private noncomputable def twoTreeEdgeIndex (e : ↥E(twoTreeHypergraph)) : Bool × ℕ :=
  Classical.choose e.2

private lemma twoTreeEdge_twoTreeEdgeIndex (e : ↥E(twoTreeHypergraph)) :
    twoTreeEdge (twoTreeEdgeIndex e) = e.1 := Classical.choose_spec e.2

private lemma twoTreeEdgeIndex_mk (p : Bool × ℕ) :
    twoTreeEdgeIndex ⟨twoTreeEdge p, ⟨p, rfl⟩⟩ = p :=
  twoTreeEdge_injective (twoTreeEdge_twoTreeEdgeIndex ⟨twoTreeEdge p, ⟨p, rfl⟩⟩)

private noncomputable def twoTreeWeight (e : ↥E(twoTreeHypergraph))
    (σ : Bool × ℕ → Bool) : ℝ≥0 :=
  isingPairWeight (σ ((twoTreeEdgeIndex e).1, (twoTreeEdgeIndex e).2 / 2))
    (σ ((twoTreeEdgeIndex e).1, (twoTreeEdgeIndex e).2 + 1))

private lemma isPreModWeights_twoTreeWeight :
    IsPreModWeights twoTreeHypergraph twoTreeWeight (fun _ ↦ 2) (fun _ ↦ 7) := by
  refine ⟨fun e ↦ ?_, fun _ ↦ by norm_num, fun e σ ↦ ?_⟩
  · have hmem1 : ((twoTreeEdgeIndex e).1, (twoTreeEdgeIndex e).2 / 2) ∈ e.1 := by
      rw [← twoTreeEdge_twoTreeEdgeIndex e]; exact Or.inl rfl
    have hmem2 : ((twoTreeEdgeIndex e).1, (twoTreeEdgeIndex e).2 + 1) ∈ e.1 := by
      rw [← twoTreeEdge_twoTreeEdgeIndex e]; exact Or.inr rfl
    have hm1 : Measurable[cylinderEvents (X := fun _ : Bool × ℕ ↦ Bool) e.1, inferInstance]
        (fun σ : Bool × ℕ → Bool ↦ σ ((twoTreeEdgeIndex e).1, (twoTreeEdgeIndex e).2 / 2)) :=
      measurable_cylinderEvent_apply hmem1
    have hm2 : Measurable[cylinderEvents (X := fun _ : Bool × ℕ ↦ Bool) e.1, inferInstance]
        (fun σ : Bool × ℕ → Bool ↦ σ ((twoTreeEdgeIndex e).1, (twoTreeEdgeIndex e).2 + 1)) :=
      measurable_cylinderEvent_apply hmem2
    exact (Measurable.of_discrete (f := fun p : Bool × Bool ↦ isingPairWeight p.1 p.2)).comp
      (hm1.prodMk hm2)
  · dsimp only [twoTreeWeight, isingPairWeight]
    split_ifs <;> norm_num

private def pairToTwoTree : (ℕ → Bool) × (ℕ → Bool) ≃ᵐ (Bool × ℕ → Bool) where
  toFun p := fun x ↦ if x.1 then p.2 x.2 else p.1 x.2
  invFun σ := (fun n ↦ σ (false, n), fun n ↦ σ (true, n))
  left_inv p := by ext n <;> simp
  right_inv σ := by ext ⟨b, n⟩; cases b <;> simp
  measurable_toFun := by
    rw [measurable_pi_iff]
    rintro ⟨b, n⟩
    cases b
    · exact (measurable_pi_apply n).comp measurable_fst
    · exact (measurable_pi_apply n).comp measurable_snd
  measurable_invFun :=
    (measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (false, n)).prodMk
      (measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (true, n))

private def sliceFinset (Λ : Finset (Bool × ℕ)) (b : Bool) : Finset ℕ :=
  (Λ.filter fun x ↦ x.1 = b).image Prod.snd

private lemma mem_sliceFinset_iff (Λ : Finset (Bool × ℕ)) (b : Bool) (n : ℕ) :
    n ∈ sliceFinset Λ b ↔ (b, n) ∈ Λ := by
  simp only [sliceFinset, Finset.mem_image, Finset.mem_filter, Prod.exists]
  exact ⟨fun ⟨_, _, ⟨hmem, rfl⟩, rfl⟩ ↦ hmem, fun h ↦ ⟨b, n, ⟨h, rfl⟩, rfl⟩⟩

private lemma twoTree_prod_filter_eq (Λ : Finset (Bool × ℕ)) (b : Bool)
    (p : (ℕ → Bool) × (ℕ → Bool)) :
    ∏ e ∈ (twoTreeHypergraph.edgesTouchingFinset twoTreeHypergraph_isLocallyFinite Λ).filter
        (fun e ↦ (twoTreeEdgeIndex e).1 = b), twoTreeWeight e (pairToTwoTree p) =
      preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight
        (sliceFinset Λ b) (if b then p.2 else p.1) := by
  classical
  rw [preModProdWeight_apply]
  refine Finset.prod_bij
    (fun e _ ↦ ⟨treeEdge (twoTreeEdgeIndex e).2, ⟨(twoTreeEdgeIndex e).2, rfl⟩⟩) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨heΛ, hb⟩ := Finset.mem_filter.mp he
    obtain ⟨⟨b', v⟩, hvΛ, hve⟩ := twoTreeHypergraph.mem_edgesTouchingFinset_iff_exists.mp heΛ
    rw [← twoTreeEdge_twoTreeEdgeIndex e] at hve
    simp only [twoTreeEdge, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hve
    refine treeHypergraph.mem_edgesTouchingFinset_iff_exists.mpr ⟨v, ?_, ?_⟩
    · rw [mem_sliceFinset_iff]
      rcases hve with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rwa [← hb]
    · rcases hve with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
  · intro e₁ he₁ e₂ he₂ heq
    have hb₁ := (Finset.mem_filter.mp he₁).2
    have hb₂ := (Finset.mem_filter.mp he₂).2
    have hk := treeEdge_injective (congrArg Subtype.val heq)
    have hidx : twoTreeEdgeIndex e₁ = twoTreeEdgeIndex e₂ := Prod.ext (hb₁.trans hb₂.symm) hk
    exact Subtype.ext ((twoTreeEdge_twoTreeEdgeIndex e₁).symm.trans
      (hidx ▸ twoTreeEdge_twoTreeEdgeIndex e₂))
  · intro e he
    obtain ⟨v, hv, hve⟩ := treeHypergraph.mem_edgesTouchingFinset_iff_exists.mp he
    rw [mem_sliceFinset_iff] at hv
    let k := treeEdgeIndex e
    let e' : ↥E(twoTreeHypergraph) := ⟨twoTreeEdge (b, k), ⟨(b, k), rfl⟩⟩
    refine ⟨e', Finset.mem_filter.mpr ⟨?_, by simp [e', twoTreeEdgeIndex_mk]⟩, ?_⟩
    · refine twoTreeHypergraph.mem_edgesTouchingFinset_iff_exists.mpr ⟨(b, v), hv, ?_⟩
      rw [← treeEdge_treeEdgeIndex e] at hve
      rcases hve with h | h
      · exact Or.inl (Prod.ext rfl h)
      · exact Or.inr (Prod.ext rfl h)
    · exact Subtype.ext (by simp [e', twoTreeEdgeIndex_mk, k, treeEdge_treeEdgeIndex])
  · intro e he
    have hb := (Finset.mem_filter.mp he).2
    dsimp only [twoTreeWeight, treeWeight, pairToTwoTree]
    rw [treeEdgeIndex_mk, hb]
    cases b <;> rfl

private lemma twoTree_preModProdWeight_factor (Λ : Finset (Bool × ℕ))
    (p : (ℕ → Bool) × (ℕ → Bool)) :
    preModProdWeight twoTreeHypergraph twoTreeHypergraph_isLocallyFinite twoTreeWeight Λ
        (pairToTwoTree p) =
      preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight
          (sliceFinset Λ false) p.1 *
        preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight
          (sliceFinset Λ true) p.2 := by
  classical
  let EΛ := twoTreeHypergraph.edgesTouchingFinset twoTreeHypergraph_isLocallyFinite Λ
  rw [preModProdWeight_apply,
    ← Finset.prod_filter_mul_prod_filter_not EΛ (fun e ↦ (twoTreeEdgeIndex e).1 = false)]
  have hnot : EΛ.filter (fun e ↦ ¬ (twoTreeEdgeIndex e).1 = false) =
      EΛ.filter (fun e ↦ (twoTreeEdgeIndex e).1 = true) := by
    ext e; simp only [Finset.mem_filter]
    cases (twoTreeEdgeIndex e).1 <;> simp
  rw [hnot, twoTree_prod_filter_eq Λ false p, twoTree_prod_filter_eq Λ true p]
  rfl

private lemma twoTree_preModRefKernel_eq_map_prod (Λ : Finset (Bool × ℕ))
    (p : (ℕ → Bool) × (ℕ → Bool)) :
    preModRefKernel fairBool Λ (pairToTwoTree p) =
      ((preModRefKernel fairBool (sliceFinset Λ false) p.1).prod
        (preModRefKernel fairBool (sliceFinset Λ true) p.2)).map pairToTwoTree := by
  classical
  let e_dom : ↥(sliceFinset Λ false) ⊕ ↥(sliceFinset Λ true) ≃ ↥Λ :=
    { toFun := fun s ↦ match s with
        | Sum.inl ⟨n, hn⟩ => ⟨(false, n), (mem_sliceFinset_iff Λ false n).mp hn⟩
        | Sum.inr ⟨n, hn⟩ => ⟨(true, n), (mem_sliceFinset_iff Λ true n).mp hn⟩
      invFun := fun ⟨⟨b, n⟩, hbn⟩ ↦ match b, hbn with
        | false, hbn => Sum.inl ⟨n, (mem_sliceFinset_iff Λ false n).mpr hbn⟩
        | true, hbn => Sum.inr ⟨n, (mem_sliceFinset_iff Λ true n).mpr hbn⟩
      left_inv := fun s ↦ by rcases s with ⟨n, hn⟩ | ⟨n, hn⟩ <;> rfl
      right_inv := fun ⟨⟨b, n⟩, hbn⟩ ↦ by cases b <;> rfl }
  let e_cfg : (↥(sliceFinset Λ false) → Bool) × (↥(sliceFinset Λ true) → Bool) ≃ (↥Λ → Bool) :=
    { toFun := fun q x ↦ match e_dom.symm x with
        | Sum.inl u => q.1 u
        | Sum.inr u => q.2 u
      invFun := fun ξ ↦ (fun u ↦ ξ (e_dom (Sum.inl u)), fun u ↦ ξ (e_dom (Sum.inr u)))
      left_inv := fun ⟨q1, q2⟩ ↦ by ext u <;> simp [e_dom]
      right_inv := fun ξ ↦ by ext ⟨⟨b, n⟩, hbn⟩; cases b <;> simp [e_dom] }
  have hpi_map : ((Measure.pi fun _ : ↥(sliceFinset Λ false) ↦ fairBool).prod
      (Measure.pi fun _ : ↥(sliceFinset Λ true) ↦ fairBool)).map e_cfg =
      Measure.pi fun _ : ↥Λ ↦ fairBool := by
    refine Measure.ext_of_singleton fun ξ ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton ξ)]
    have hpre : e_cfg ⁻¹' {ξ} = ({(e_cfg.symm ξ).1} ×ˢ {(e_cfg.symm ξ).2}) := by
      ext ⟨q1, q2⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod]
      constructor
      · intro h
        exact Prod.ext_iff.mp (e_cfg.injective (h.trans (e_cfg.apply_symm_apply ξ).symm))
      · rintro ⟨rfl, rfl⟩; exact e_cfg.apply_symm_apply ξ
    rw [hpre, Measure.prod_prod, measure_pi_fairBool_singleton, measure_pi_fairBool_singleton,
      measure_pi_fairBool_singleton, ← pow_add]
    congr 1
    rw [← Fintype.card_sum]
    exact Fintype.card_congr e_dom
  have hpatch : ∀ q : (↥(sliceFinset Λ false) → Bool) × (↥(sliceFinset Λ true) → Bool),
      patchFinset Λ (e_cfg q) (pairToTwoTree p) =
        pairToTwoTree (patchFinset (sliceFinset Λ false) q.1 p.1,
          patchFinset (sliceFinset Λ true) q.2 p.2) := fun q ↦ by
    ext ⟨b, n⟩
    cases b
    · by_cases hmem : (false, n) ∈ Λ
      · have hn : n ∈ sliceFinset Λ false := (mem_sliceFinset_iff Λ false n).mpr hmem
        simp [pairToTwoTree, hmem, hn, e_cfg, e_dom]
      · have hn : n ∉ sliceFinset Λ false := fun h ↦ hmem ((mem_sliceFinset_iff Λ false n).mp h)
        simp [pairToTwoTree, hmem, hn]
    · by_cases hmem : (true, n) ∈ Λ
      · have hn : n ∈ sliceFinset Λ true := (mem_sliceFinset_iff Λ true n).mpr hmem
        simp [pairToTwoTree, hmem, hn, e_cfg, e_dom]
      · have hn : n ∉ sliceFinset Λ true := fun h ↦ hmem ((mem_sliceFinset_iff Λ true n).mp h)
        simp [pairToTwoTree, hmem, hn]
  rw [preModRefKernel_apply, preModRefKernel_apply, preModRefKernel_apply,
    Measure.map_prod_map _ _ (measurable_patchFinset_left _ p.1)
      (measurable_patchFinset_left _ p.2),
    Measure.map_map pairToTwoTree.measurable
      ((measurable_patchFinset_left _ p.1).prodMap (measurable_patchFinset_left _ p.2)),
    ← hpi_map, Measure.map_map (measurable_patchFinset_left Λ _) Measurable.of_discrete]
  congr 1
  ext q ⟨b, n⟩
  exact congrFun (hpatch q) (b, n)

private lemma twoTree_preModKernel_eq_map_prod (Λ : Finset (Bool × ℕ))
    (p : (ℕ → Bool) × (ℕ → Bool)) :
    preModKernel twoTreeHypergraph twoTreeHypergraph_isLocallyFinite twoTreeWeight fairBool Λ
        (pairToTwoTree p) =
      ((preModKernel treeHypergraph treeHypergraph_isLocallyFinite treeWeight fairBool
          (sliceFinset Λ false) p.1).prod
        (preModKernel treeHypergraph treeHypergraph_isLocallyFinite treeWeight fairBool
          (sliceFinset Λ true) p.2)).map pairToTwoTree := by
  have hw2 := isPreModWeights_twoTreeWeight
  have hw1 := isPreModWeights_treeWeight
  have hmk0 := isMarkovKernel_preModKernel treeHypergraph_isLocallyFinite hw1 fairBool
    (sliceFinset Λ false)
  have hmk1 := isMarkovKernel_preModKernel treeHypergraph_isLocallyFinite hw1 fairBool
    (sliceFinset Λ true)
  have hm_w2 : Measurable fun σ : Bool × ℕ → Bool ↦
      (preModProdWeight twoTreeHypergraph twoTreeHypergraph_isLocallyFinite twoTreeWeight Λ σ :
        ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp
      (measurable_preModProdWeight twoTreeHypergraph_isLocallyFinite hw2 Λ)
  have hm_w0 : Measurable fun x : ℕ → Bool ↦
      (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight
        (sliceFinset Λ false) x : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp
      (measurable_preModProdWeight treeHypergraph_isLocallyFinite hw1 _)
  have hm_w1 : Measurable fun y : ℕ → Bool ↦
      (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight
        (sliceFinset Λ true) y : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp
      (measurable_preModProdWeight treeHypergraph_isLocallyFinite hw1 _)
  have hZ_factor :
      preModPartition twoTreeHypergraph twoTreeHypergraph_isLocallyFinite twoTreeWeight fairBool Λ
          (pairToTwoTree p) =
        preModPartition treeHypergraph treeHypergraph_isLocallyFinite treeWeight fairBool
            (sliceFinset Λ false) p.1 *
          preModPartition treeHypergraph treeHypergraph_isLocallyFinite treeWeight fairBool
            (sliceFinset Λ true) p.2 := by
    rw [preModPartition_eq_lintegral_preModRefKernel twoTreeHypergraph_isLocallyFinite hw2,
      preModPartition_eq_lintegral_preModRefKernel treeHypergraph_isLocallyFinite hw1,
      preModPartition_eq_lintegral_preModRefKernel treeHypergraph_isLocallyFinite hw1,
      twoTree_preModRefKernel_eq_map_prod Λ p, lintegral_map hm_w2 pairToTwoTree.measurable]
    simp_rw [twoTree_preModProdWeight_factor Λ, ENNReal.coe_mul]
    have hm_prod01 : Measurable fun a : (ℕ → Bool) × (ℕ → Bool) ↦
        (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight
            (sliceFinset Λ false) a.1 : ℝ≥0∞) *
          (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight
            (sliceFinset Λ true) a.2 : ℝ≥0∞) :=
      (hm_w0.comp measurable_fst).mul (hm_w1.comp measurable_snd)
    rw [lintegral_prod _ hm_prod01.aemeasurable]
    simp_rw [lintegral_const_mul _ hm_w1, lintegral_mul_const _ hm_w0]
  ext A hA
  have hm_ind : Measurable fun q : (ℕ → Bool) × (ℕ → Bool) ↦
      (pairToTwoTree ⁻¹' A).indicator (1 : (ℕ → Bool) × (ℕ → Bool) → ℝ≥0∞) q :=
    measurable_one.indicator (pairToTwoTree.measurable hA)
  have hm_prod_A : Measurable fun σ : Bool × ℕ → Bool ↦
      (preModProdWeight twoTreeHypergraph twoTreeHypergraph_isLocallyFinite twoTreeWeight Λ σ :
        ℝ≥0∞) * A.indicator 1 σ := hm_w2.mul (measurable_one.indicator hA)
  rw [Measure.map_apply pairToTwoTree.measurable hA, ← lintegral_indicator_one hA,
    ← lintegral_indicator_one (pairToTwoTree.measurable hA),
    lintegral_preModKernel twoTreeHypergraph_isLocallyFinite hw2 fairBool Λ (pairToTwoTree p)
      (measurable_one.indicator hA),
    twoTree_preModRefKernel_eq_map_prod Λ p,
    lintegral_map hm_prod_A pairToTwoTree.measurable, hZ_factor]
  have hlhs_eq :
      (∫⁻ q, (preModProdWeight twoTreeHypergraph twoTreeHypergraph_isLocallyFinite twoTreeWeight Λ
          (pairToTwoTree q) : ℝ≥0∞) * A.indicator 1 (pairToTwoTree q)
        ∂((preModRefKernel fairBool (sliceFinset Λ false) p.1).prod
          (preModRefKernel fairBool (sliceFinset Λ true) p.2))) =
        ∫⁻ x, (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight
            (sliceFinset Λ false) x : ℝ≥0∞) *
          (∫⁻ y, (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight
              (sliceFinset Λ true) y : ℝ≥0∞) *
            (pairToTwoTree ⁻¹' A).indicator 1 (x, y)
            ∂(preModRefKernel fairBool (sliceFinset Λ true) p.2))
          ∂(preModRefKernel fairBool (sliceFinset Λ false) p.1) := by
    have hrew : (fun q : (ℕ → Bool) × (ℕ → Bool) ↦
        (preModProdWeight twoTreeHypergraph twoTreeHypergraph_isLocallyFinite twoTreeWeight Λ
          (pairToTwoTree q) : ℝ≥0∞) * A.indicator 1 (pairToTwoTree q)) =
        fun q ↦ ((preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight
            (sliceFinset Λ false) q.1 : ℝ≥0∞) *
          ((preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight
            (sliceFinset Λ true) q.2 : ℝ≥0∞) * (pairToTwoTree ⁻¹' A).indicator 1 q)) := by
      ext ⟨x, y⟩
      rw [twoTree_preModProdWeight_factor Λ (x, y), ENNReal.coe_mul, mul_assoc]
      by_cases hmem : pairToTwoTree (x, y) ∈ A <;> simp [hmem]
    have hm_f : Measurable fun q : (ℕ → Bool) × (ℕ → Bool) ↦
        (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight
            (sliceFinset Λ false) q.1 : ℝ≥0∞) *
          ((preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight
            (sliceFinset Λ true) q.2 : ℝ≥0∞) * (pairToTwoTree ⁻¹' A).indicator 1 q) :=
      (hm_w0.comp measurable_fst).mul ((hm_w1.comp measurable_snd).mul hm_ind)
    rw [hrew, lintegral_prod _ hm_f.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    have hm_y : Measurable fun y : ℕ → Bool ↦
        (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight
          (sliceFinset Λ true) y : ℝ≥0∞) * (pairToTwoTree ⁻¹' A).indicator 1 (x, y) :=
      hm_w1.mul (hm_ind.comp (measurable_const.prodMk measurable_id))
    dsimp only
    exact lintegral_const_mul _ hm_y
  rw [hlhs_eq, lintegral_prod _ hm_ind.aemeasurable]
  have hrhs_inner : ∀ x : ℕ → Bool,
      ∫⁻ y, (pairToTwoTree ⁻¹' A).indicator 1 (x, y)
        ∂(preModKernel treeHypergraph treeHypergraph_isLocallyFinite treeWeight fairBool
          (sliceFinset Λ true) p.2) =
        (∫⁻ y, (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight
            (sliceFinset Λ true) y : ℝ≥0∞) * (pairToTwoTree ⁻¹' A).indicator 1 (x, y)
          ∂(preModRefKernel fairBool (sliceFinset Λ true) p.2)) /
          preModPartition treeHypergraph treeHypergraph_isLocallyFinite treeWeight fairBool
            (sliceFinset Λ true) p.2 := fun x ↦
    lintegral_preModKernel treeHypergraph_isLocallyFinite hw1 fairBool (sliceFinset Λ true) p.2
      (hm_ind.comp (measurable_const.prodMk measurable_id))
  simp_rw [hrhs_inner]
  have hm_inner : Measurable fun x : ℕ → Bool ↦
      (∫⁻ y, (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight
          (sliceFinset Λ true) y : ℝ≥0∞) * (pairToTwoTree ⁻¹' A).indicator 1 (x, y)
        ∂(preModRefKernel fairBool (sliceFinset Λ true) p.2)) :=
    Measurable.lintegral_prod_right' ((hm_w1.comp measurable_snd).mul hm_ind)
  have hm_w0_inner : Measurable fun x : ℕ → Bool ↦
      (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight
        (sliceFinset Λ false) x : ℝ≥0∞) *
      (∫⁻ y, (preModProdWeight treeHypergraph treeHypergraph_isLocallyFinite treeWeight
          (sliceFinset Λ true) y : ℝ≥0∞) * (pairToTwoTree ⁻¹' A).indicator 1 (x, y)
        ∂(preModRefKernel fairBool (sliceFinset Λ true) p.2)) := hm_w0.mul hm_inner
  rw [lintegral_preModKernel treeHypergraph_isLocallyFinite hw1 fairBool (sliceFinset Λ false) p.1
      (hm_inner.div_const _)]
  simp_rw [div_eq_mul_inv, ← mul_assoc]
  rw [lintegral_mul_const _ hm_w0_inner, mul_assoc,
    ← ENNReal.mul_inv
      (Or.inl (preModPartition_pos treeHypergraph_isLocallyFinite hw1 fairBool _ _).ne')
      (Or.inl (preModPartition_lt_top treeHypergraph_isLocallyFinite hw1 fairBool _ _).ne),
    mul_comm (preModPartition treeHypergraph _ _ _ (sliceFinset Λ true) p.2)]

private lemma map_prod_bind_twoTreeKernel_eq {ν₁ ν₂ : Measure (ℕ → Bool)}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h1 : ∀ Γ : Finset ℕ, ν₁.bind (preModKernel treeHypergraph treeHypergraph_isLocallyFinite
      treeWeight fairBool Γ) = ν₁)
    (h2 : ∀ Γ : Finset ℕ, ν₂.bind (preModKernel treeHypergraph treeHypergraph_isLocallyFinite
      treeWeight fairBool Γ) = ν₂)
    (Λ : Finset (Bool × ℕ)) :
    ((ν₁.prod ν₂).map pairToTwoTree).bind
        (preModKernel twoTreeHypergraph twoTreeHypergraph_isLocallyFinite twoTreeWeight
          fairBool Λ) =
      (ν₁.prod ν₂).map pairToTwoTree := by
  have hw2 := isPreModWeights_twoTreeWeight
  have hw1 := isPreModWeights_treeWeight
  have hmk2 := isMarkovKernel_preModKernel twoTreeHypergraph_isLocallyFinite hw2 fairBool Λ
  have hmk0 := isMarkovKernel_preModKernel treeHypergraph_isLocallyFinite hw1 fairBool
    (sliceFinset Λ false)
  have hmk1 := isMarkovKernel_preModKernel treeHypergraph_isLocallyFinite hw1 fairBool
    (sliceFinset Λ true)
  let κ0 := preModKernel treeHypergraph treeHypergraph_isLocallyFinite treeWeight fairBool
    (sliceFinset Λ false)
  let κ1 := preModKernel treeHypergraph treeHypergraph_isLocallyFinite treeWeight fairBool
    (sliceFinset Λ true)
  ext A hA
  rw [Measure.bind_apply hA (Kernel.measurable _).aemeasurable,
    lintegral_map ((preModKernel twoTreeHypergraph twoTreeHypergraph_isLocallyFinite twoTreeWeight
      fairBool Λ).measurable_coe hA) pairToTwoTree.measurable,
    Measure.map_apply pairToTwoTree.measurable hA]
  have hm_pre : MeasurableSet (pairToTwoTree ⁻¹' A) := pairToTwoTree.measurable hA
  have hrew : ∀ p : (ℕ → Bool) × (ℕ → Bool),
      preModKernel twoTreeHypergraph twoTreeHypergraph_isLocallyFinite twoTreeWeight fairBool Λ
        (pairToTwoTree p) A =
        ((κ0 p.1).prod (κ1 p.2)) (pairToTwoTree ⁻¹' A) := fun p ↦ by
    rw [twoTree_preModKernel_eq_map_prod Λ p, Measure.map_apply pairToTwoTree.measurable hA]
  simp_rw [hrew, Measure.prod_apply hm_pre]
  have hm_k1 : Measurable fun q : (ℕ → Bool) × (ℕ → Bool) ↦
      κ1 q.1 (Prod.mk q.2 ⁻¹' (pairToTwoTree ⁻¹' A)) := by
    let η1 : Kernel ((ℕ → Bool) × (ℕ → Bool)) (ℕ → Bool) := κ1.comap Prod.fst measurable_fst
    have hset_t : MeasurableSet {u : ((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool) |
        (u.1.2, u.2) ∈ pairToTwoTree ⁻¹' A} :=
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd) hm_pre
    have hm := Kernel.measurable_kernel_prodMk_left (κ := η1) hset_t
    have heq : (fun q : (ℕ → Bool) × (ℕ → Bool) ↦
        κ1 q.1 (Prod.mk q.2 ⁻¹' (pairToTwoTree ⁻¹' A))) =
        fun q ↦ η1 q (Prod.mk q ⁻¹' {u : ((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool) |
          (u.1.2, u.2) ∈ pairToTwoTree ⁻¹' A}) := by
      ext q; rw [Kernel.comap_apply]; rfl
    rwa [heq]
  have hm_outer : Measurable fun p : (ℕ → Bool) × (ℕ → Bool) ↦
      ∫⁻ x, κ1 p.2 (Prod.mk x ⁻¹' (pairToTwoTree ⁻¹' A)) ∂(κ0 p.1) := by
    let η : Kernel ((ℕ → Bool) × (ℕ → Bool)) (ℕ → Bool) := κ0.comap Prod.fst measurable_fst
    have hη_eq : ∀ p : (ℕ → Bool) × (ℕ → Bool), η p = κ0 p.1 := fun _ ↦ Kernel.comap_apply _ _ _
    simp_rw [← hη_eq]
    exact Measurable.lintegral_kernel_prod_right'
      (hm_k1.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  rw [lintegral_prod _ hm_outer.aemeasurable]
  have hstep1 : ∀ y : ℕ → Bool,
      ∫⁻ x₀, (∫⁻ x, κ1 y (Prod.mk x ⁻¹' (pairToTwoTree ⁻¹' A)) ∂(κ0 x₀)) ∂ν₁ =
        ∫⁻ x, κ1 y (Prod.mk x ⁻¹' (pairToTwoTree ⁻¹' A)) ∂ν₁ := fun y ↦ by
    have hm_y : Measurable fun x : ℕ → Bool ↦ κ1 y (Prod.mk x ⁻¹' (pairToTwoTree ⁻¹' A)) :=
      hm_k1.comp (measurable_const.prodMk measurable_id)
    rw [← Measure.lintegral_bind κ0.measurable.aemeasurable hm_y.aemeasurable,
      h1 (sliceFinset Λ false)]
  dsimp only
  calc ∫⁻ x₀, ∫⁻ y, ∫⁻ x, κ1 y (Prod.mk x ⁻¹' (pairToTwoTree ⁻¹' A)) ∂(κ0 x₀) ∂ν₂ ∂ν₁
      = ∫⁻ y, ∫⁻ x₀, ∫⁻ x, κ1 y (Prod.mk x ⁻¹' (pairToTwoTree ⁻¹' A)) ∂(κ0 x₀) ∂ν₁ ∂ν₂ :=
        lintegral_lintegral_swap hm_outer.aemeasurable
    _ = ∫⁻ y, ∫⁻ x, κ1 y (Prod.mk x ⁻¹' (pairToTwoTree ⁻¹' A)) ∂ν₁ ∂ν₂ := by simp_rw [hstep1]
    _ = ∫⁻ x, ∫⁻ y, κ1 y (Prod.mk x ⁻¹' (pairToTwoTree ⁻¹' A)) ∂ν₂ ∂ν₁ :=
        lintegral_lintegral_swap hm_k1.aemeasurable
    _ = ∫⁻ x, ν₂ (Prod.mk x ⁻¹' (pairToTwoTree ⁻¹' A)) ∂ν₁ := by
        refine lintegral_congr fun x ↦ ?_
        rw [← Measure.bind_apply (measurable_prodMk_left hm_pre) κ1.measurable.aemeasurable,
          h2 (sliceFinset Λ true)]

private lemma half_add_bind_eq {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (κ : Kernel α α) (hμ : μ.bind κ = μ) (hν : ν.bind κ = ν) :
    ((1 / 2 : ℝ≥0∞) • μ + (1 / 2 : ℝ≥0∞) • ν).bind κ =
      (1 / 2 : ℝ≥0∞) • μ + (1 / 2 : ℝ≥0∞) • ν := by
  ext A hA
  rw [Measure.bind_apply hA κ.measurable.aemeasurable, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure,
    ← Measure.bind_apply hA κ.measurable.aemeasurable,
    ← Measure.bind_apply hA κ.measurable.aemeasurable, hμ, hν]
  rfl

private lemma muPlus_root_true : muPlus {τ : ℕ → Bool | τ 0 = true} = 4 / 5 := by
  have h := muPlus_cylinder_eq 0 (fun _ ↦ true)
  have hset : {τ : ℕ → Bool | ∀ i ≤ 0, τ i = true} = {τ : ℕ → Bool | τ 0 = true} := by
    ext τ; simp
  rw [hset] at h
  simpa [muPlusPrefixFormula, piPlusWeight] using h

private lemma muMinus_root_true : muMinus {τ : ℕ → Bool | τ 0 = true} = 1 / 5 := by
  have hA : MeasurableSet {τ : ℕ → Bool | τ 0 = true} :=
    measurableSet_eq_fun (measurable_pi_apply (a := (0 : ℕ))) measurable_const
  rw [muMinus, Measure.map_apply measurable_spinFlip hA]
  have hpre : spinFlip ⁻¹' {τ : ℕ → Bool | τ 0 = true} = {τ : ℕ → Bool | τ 0 = false} := by
    ext τ; simp [spinFlip]
  rw [hpre]
  have h := muPlus_cylinder_eq 0 (fun _ ↦ false)
  have hset : {τ : ℕ → Bool | ∀ i ≤ 0, τ i = false} = {τ : ℕ → Bool | τ 0 = false} := by
    ext τ; simp
  rw [hset] at h
  simpa [muPlusPrefixFormula, piPlusWeight] using h

/-- **Disproof of Proposition `1pn`**: on the locally finite `2`-uniform infinite hypergraph on
`Bool × ℕ` consisting of two disjoint binary heap trees, with uniform spin reference measure `χ`
on `Bool` and strictly positive bounded pre-modification weights `h` (`m ≡ 2`, `M ≡ 7`), there
exist two distinct DLR-compatible probability measures `μ₁ ≠ μ₂` whose single-site marginals agree
at every site `x : Bool × ℕ` and every measurable set `A : Set Bool`. -/
theorem exists_distinct_dlr_same_single_site_marginals :
    ∃ (H : Hypergraph (Bool × ℕ)) (hH : H.IsLocallyFinite) (χ : Measure Bool)
      (_ : IsProbabilityMeasure χ) (h : ↥E(H) → ((Bool × ℕ) → Bool) → ℝ≥0)
      (m M : ↥E(H) → ℝ≥0) (μ₁ μ₂ : Measure ((Bool × ℕ) → Bool)),
      (∀ e ∈ E(H), e.Finite) ∧ E(H).Infinite ∧ (∀ e ∈ E(H), e.ncard = 2) ∧
      (∀ e, m e = 2) ∧ (∀ e, M e = 7) ∧ IsPreModWeights H h m M ∧
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
      IsVolDLRCompatible (preModKernel H hH h χ) μ₁ ∧
      IsVolDLRCompatible (preModKernel H hH h χ) μ₂ ∧
      (∀ (x : Bool × ℕ) (A : Set Bool), MeasurableSet A →
        μ₁ {σ | σ x ∈ A} = μ₂ {σ | σ x ∈ A}) ∧
      μ₁ ≠ μ₂ := by
  let νPP : Measure ((Bool × ℕ) → Bool) := (muPlus.prod muPlus).map pairToTwoTree
  let νMM : Measure ((Bool × ℕ) → Bool) := (muMinus.prod muMinus).map pairToTwoTree
  let νPM : Measure ((Bool × ℕ) → Bool) := (muPlus.prod muMinus).map pairToTwoTree
  let νMP : Measure ((Bool × ℕ) → Bool) := (muMinus.prod muPlus).map pairToTwoTree
  have hνPP_prob : IsProbabilityMeasure νPP :=
    ⟨by rw [Measure.map_apply pairToTwoTree.measurable MeasurableSet.univ]; simp⟩
  have hνMM_prob : IsProbabilityMeasure νMM :=
    ⟨by rw [Measure.map_apply pairToTwoTree.measurable MeasurableSet.univ]; simp⟩
  have hνPM_prob : IsProbabilityMeasure νPM :=
    ⟨by rw [Measure.map_apply pairToTwoTree.measurable MeasurableSet.univ]; simp⟩
  have hνMP_prob : IsProbabilityMeasure νMP :=
    ⟨by rw [Measure.map_apply pairToTwoTree.measurable MeasurableSet.univ]; simp⟩
  let μ₁ : Measure ((Bool × ℕ) → Bool) := (1 / 2 : ℝ≥0∞) • νPP + (1 / 2 : ℝ≥0∞) • νMM
  let μ₂ : Measure ((Bool × ℕ) → Bool) := (1 / 2 : ℝ≥0∞) • νPM + (1 / 2 : ℝ≥0∞) • νMP
  have hμ₁_prob : IsProbabilityMeasure μ₁ := ⟨by
    simp only [μ₁, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  have hμ₂_prob : IsProbabilityMeasure μ₂ := ⟨by
    simp only [μ₂, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  have hμ₁_dlr : IsVolDLRCompatible
      (preModKernel twoTreeHypergraph twoTreeHypergraph_isLocallyFinite twoTreeWeight fairBool)
      μ₁ :=
    isVolDLRCompatible_of_bind_eq twoTreeHypergraph_isLocallyFinite isPreModWeights_twoTreeWeight
      fairBool fun Λ ↦ half_add_bind_eq _
        (map_prod_bind_twoTreeKernel_eq muPlus_bind_preModKernel_eq muPlus_bind_preModKernel_eq Λ)
        (map_prod_bind_twoTreeKernel_eq muMinus_bind_preModKernel_eq muMinus_bind_preModKernel_eq Λ)
  have hμ₂_dlr : IsVolDLRCompatible
      (preModKernel twoTreeHypergraph twoTreeHypergraph_isLocallyFinite twoTreeWeight fairBool)
      μ₂ :=
    isVolDLRCompatible_of_bind_eq twoTreeHypergraph_isLocallyFinite isPreModWeights_twoTreeWeight
      fairBool fun Λ ↦ half_add_bind_eq _
        (map_prod_bind_twoTreeKernel_eq muPlus_bind_preModKernel_eq muMinus_bind_preModKernel_eq Λ)
        (map_prod_bind_twoTreeKernel_eq muMinus_bind_preModKernel_eq muPlus_bind_preModKernel_eq Λ)
  have hmarg : ∀ (x : Bool × ℕ) (A : Set Bool), MeasurableSet A →
      μ₁ {σ | σ x ∈ A} = μ₂ {σ | σ x ∈ A} := by
    rintro ⟨b, n⟩ A hA
    have hset_m : MeasurableSet {σ : Bool × ℕ → Bool | σ (b, n) ∈ A} :=
      (measurable_pi_apply (b, n)) hA
    have hpre_false : pairToTwoTree ⁻¹' {σ : Bool × ℕ → Bool | σ (false, n) ∈ A} =
        {τ : ℕ → Bool | τ n ∈ A} ×ˢ Set.univ := by
      ext ⟨τ₁, τ₂⟩; simp [pairToTwoTree]
    have hpre_true : pairToTwoTree ⁻¹' {σ : Bool × ℕ → Bool | σ (true, n) ∈ A} =
        Set.univ ×ˢ {τ : ℕ → Bool | τ n ∈ A} := by
      ext ⟨τ₁, τ₂⟩; simp [pairToTwoTree]
    cases b
    · simp only [μ₁, μ₂, νPP, νMM, νPM, νMP, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Measure.map_apply pairToTwoTree.measurable hset_m,
        hpre_false, Measure.prod_prod, measure_univ, mul_one]
    · simp only [μ₁, μ₂, νPP, νMM, νPM, νMP, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Measure.map_apply pairToTwoTree.measurable hset_m,
        hpre_true, Measure.prod_prod, measure_univ, one_mul]
      ring
  have hne : μ₁ ≠ μ₂ := by
    intro heq
    let E : Set (Bool × ℕ → Bool) := {σ | σ (false, 0) = true ∧ σ (true, 0) = true}
    have hE_m : MeasurableSet E :=
      (measurableSet_eq_fun (measurable_pi_apply (a := ((false, 0) : Bool × ℕ)))
        measurable_const).inter
        (measurableSet_eq_fun (measurable_pi_apply (a := ((true, 0) : Bool × ℕ)))
          measurable_const)
    have hpre : pairToTwoTree ⁻¹' E =
        {τ : ℕ → Bool | τ 0 = true} ×ˢ {τ : ℕ → Bool | τ 0 = true} := by
      ext ⟨τ₁, τ₂⟩; simp [E, pairToTwoTree]
    have h50 : (2 : ℝ≥0∞)⁻¹ * ((5 : ℝ≥0∞)⁻¹ * (5 : ℝ≥0∞)⁻¹) = (50 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)),
        ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp))]
      congr 1; norm_num
    have h1 : μ₁ E = 17 / 50 := by
      simp only [μ₁, νPP, νMM, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Measure.map_apply pairToTwoTree.measurable hE_m, hpre, Measure.prod_prod,
        muPlus_root_true, muMinus_root_true, div_eq_mul_inv, one_mul]
      rw [← h50]
      ring
    have h2 : μ₂ E = 8 / 50 := by
      simp only [μ₂, νPM, νMP, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Measure.map_apply pairToTwoTree.measurable hE_m, hpre, Measure.prod_prod,
        muPlus_root_true, muMinus_root_true, div_eq_mul_inv, one_mul]
      rw [← h50]
      ring
    have h12 : (17 / 50 : ℝ≥0∞) = 8 / 50 := by rw [← h1, ← h2, heq]
    have hmul := congrArg (· * (50 : ℝ≥0∞)) h12
    rw [ENNReal.div_mul_cancel (by norm_num) (by simp),
      ENNReal.div_mul_cancel (by norm_num) (by simp)] at hmul
    norm_num at hmul
  exact ⟨twoTreeHypergraph, twoTreeHypergraph_isLocallyFinite, fairBool,
    instIsProbabilityMeasureFairBool, twoTreeWeight, fun _ ↦ 2, fun _ ↦ 7, μ₁, μ₂,
    twoTreeHypergraph_hasFiniteEdges, twoTreeHypergraph_infinite_edgeSet,
    twoTreeHypergraph_two_uniform, fun _ ↦ rfl, fun _ ↦ rfl, isPreModWeights_twoTreeWeight,
    hμ₁_prob, hμ₂_prob, hμ₁_dlr, hμ₂_dlr, hmarg, hne⟩

end Erratum1pn

end Papers.arxiv_2304_11369
