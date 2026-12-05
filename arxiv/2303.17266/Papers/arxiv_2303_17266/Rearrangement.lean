module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carole Bernard, Jinghui Chen,
   Ludger Rüschendorf, Steven Vanduffel, "Coskewness under dependence uncertainty",
   arXiv:2303.17266, https://arxiv.org/abs/2303.17266. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Wasserstein
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.HasLaw
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Basic

import PaperLib.Probability.Coupling.ProductRearrangement
import PaperLib.Statistics.Dependence.Quadrant.Hoeffding
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.ParallelComp
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import TauCeti.MeasureTheory.Measure.Real

/-!
# Block Comonotonicity Necessary Conditions and the Block Rearrangement Algorithm

This module formalizes Section 3.2 of `ARXIV.tex`
(arXiv:2303.17266): Lemma 3.3 and Algorithm 3.1.

1. **Block Re-coupling Construction**: Given a multi-coupling `π` of `F : Fin d → Measure ℝ`
   and a block `I : Finset (Fin d)`, regular conditional disintegration on the standard Borel
   block spaces `({i // i ∈ I} → ℝ)` and `({i // i ∉ I} → ℝ)` coupled along an arbitrary bivariate
   coupling `γ` of the block-product laws produces a new multi-coupling `π'` of `F` whose
   block-product pair has law `γ` (specializing to `quantileCoupling` and `antitheticCoupling`).
2. **Strict Hoeffding Equality Rigidity**: For any probability law `ρ` on `ℝ × ℝ` with square-
   integrable coordinates, achieving the Fréchet–Hoeffding upper (resp. lower) product expectation
   forces `ρ = ρ.fst.quantileCoupling ρ.snd` (resp. `ρ = ρ.fst.antitheticCoupling ρ.snd`), and
   hence `IsComonotoneLaw ρ` (resp. `IsCountermonotoneLaw ρ`).
3. **Necessary Condition for Extremal Expected Products (Lemma 3.3)**: Any multi-coupling or random
   vector maximizing (resp. minimizing) `E[∏ i, X_i]` over all multi-couplings of `F` has
   comonotone (resp. countermonotone) block products `∏ i ∈ I, X_i` and `∏ i ∈ Iᶜ, X_i` for every
   subset `I : Finset (Fin d)`.
4. **Block Rearrangement Algorithm (Algorithm 3.1)**: On an `n × d` matrix `M`, a single block
   rearrangement step permutes the rows of block `I` to make the block product `braBlockProd M' I`
   comonotonic (resp. antimonotonic) with `braBlockProd M' Iᶜ`, preserves every column up to
   permutation, weakly increases (resp. decreases) the empirical expected product `braObjective`,
   and fixes `braObjective` if and only if the original block products are already comonotonic
   (resp. antimonotonic).

## Main declarations

* `Papers.arxiv_2303_17266.blockProdFun`: block product observable `x ↦ ∏ i ∈ I, x i` on
  `Fin d → ℝ`.
* `Papers.arxiv_2303_17266.exists_isMultiCoupling_blockProd_quantileCoupling`,
  `Papers.arxiv_2303_17266.exists_isMultiCoupling_blockProd_antitheticCoupling`: block
  re-coupling constructions via regular conditional disintegration.
* `Papers.arxiv_2303_17266.eq_quantileCoupling_of_integral_mul_eq`,
  `Papers.arxiv_2303_17266.eq_antitheticCoupling_of_integral_mul_eq`: strict Hoeffding equality
  rigidity.
* `Papers.arxiv_2303_17266.isComonotoneLaw_blockProd_of_maximizes`,
  `Papers.arxiv_2303_17266.isCountermonotoneLaw_blockProd_of_minimizes`,
  `Papers.arxiv_2303_17266.isComonotone_blockProd_of_maximizes_expectedProduct`,
  `Papers.arxiv_2303_17266.isCountermonotone_blockProd_of_minimizes_expectedProduct`: Lemma 3.3
  in coupling and random-variable forms.
* `Papers.arxiv_2303_17266.braBlockProd`, `Papers.arxiv_2303_17266.braObjective`,
  `Papers.arxiv_2303_17266.IsVecComonotone`,
  `Papers.arxiv_2303_17266.IsVecAntimonotone`,
  `Papers.arxiv_2303_17266.braRearrangePermMax`, `Papers.arxiv_2303_17266.braStepMax`,
  `Papers.arxiv_2303_17266.braRearrangePermMin`, `Papers.arxiv_2303_17266.braStepMin`:
  Block Rearrangement Algorithm (Algorithm 3.1) definitions.
* `Papers.arxiv_2303_17266.braStepMax_col_perm`,
  `Papers.arxiv_2303_17266.braStepMin_col_perm`,
  `Papers.arxiv_2303_17266.isVecComonotone_braStepMax`,
  `Papers.arxiv_2303_17266.isVecAntimonotone_braStepMin`,
  `Papers.arxiv_2303_17266.braObjective_le_braStepMax`,
  `Papers.arxiv_2303_17266.braStepMin_le_braObjective`,
  `Papers.arxiv_2303_17266.isVecComonotone_of_braObjective_eq_braStepMax`,
  `Papers.arxiv_2303_17266.isVecAntimonotone_of_braObjective_eq_braStepMin`: marginal
  preservation, monotonicity, comonotonicity/antimonotonicity after a step, and fixed-point
  characterization.

## Source correspondence

* Lemma 3.3 in `ARXIV.tex`:
  `isComonotoneLaw_blockProd_of_maximizes`, `isCountermonotoneLaw_blockProd_of_minimizes`,
  `isComonotone_blockProd_of_maximizes_expectedProduct`,
  `isCountermonotone_blockProd_of_minimizes_expectedProduct`.
* Algorithm 3.1 in `ARXIV.tex`:
  `braBlockProd`, `braObjective`, `IsVecComonotone`, `IsVecAntimonotone`,
  `braRearrangePermMax`, `braStepMax`, `braRearrangePermMin`, `braStepMin`,
  `braStepMax_col_perm`, `braStepMin_col_perm`, `isVecComonotone_braStepMax`,
  `isVecAntimonotone_braStepMin`, `braObjective_le_braStepMax`, `braStepMin_le_braObjective`,
  `isVecComonotone_of_braObjective_eq_braStepMax`,
  `isVecAntimonotone_of_braObjective_eq_braStepMin`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2303_17266

/-! ### 1. Block Product Observable and Block Re-coupling via Disintegration -/

section BlockRecoupling

/-- The block-product observable `x ↦ ∏ i ∈ I, x i` on `Fin d → ℝ`. -/
def blockProdFun {d : ℕ} (I : Finset (Fin d)) (x : Fin d → ℝ) : ℝ :=
  ∏ i ∈ I, x i

/-- Definitional unfolding of `Papers.arxiv_2303_17266.blockProdFun`. -/
theorem blockProdFun_def {d : ℕ} (I : Finset (Fin d)) (x : Fin d → ℝ) :
    blockProdFun I x = ∏ i ∈ I, x i := (rfl)

/-- `blockProdFun I` is Borel measurable. -/
@[fun_prop]
theorem measurable_blockProdFun {d : ℕ} (I : Finset (Fin d)) :
    Measurable (blockProdFun I) := by
  unfold blockProdFun
  exact Finset.measurable_prod I fun i _ ↦ measurable_pi_apply i

/-- Product decomposition `blockProdFun I x * blockProdFun Iᶜ x = ∏ i, x i`. -/
theorem blockProdFun_mul_compl {d : ℕ} (I : Finset (Fin d)) (x : Fin d → ℝ) :
    blockProdFun I x * blockProdFun Iᶜ x = ∏ i : Fin d, x i := by
  simp only [blockProdFun_def]
  rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]


private lemma exists_isMultiCoupling_blockProd_of_isCoupling {d : ℕ}
    {F : Fin d → Measure ℝ}
    {π : Measure (Fin d → ℝ)} [IsProbabilityMeasure π]
    (hπ : TauCeti.Measure.IsMultiCoupling π F)
    (I : Finset (Fin d)) {γ : Measure (ℝ × ℝ)}
    (hγ : TauCeti.IsCoupling γ (π.map (blockProdFun I)) (π.map (blockProdFun Iᶜ))) :
    ∃ π' : Measure (Fin d → ℝ),
      IsProbabilityMeasure π' ∧
      TauCeti.Measure.IsMultiCoupling π' F ∧
      π'.map (fun x ↦ (blockProdFun I x, blockProdFun Iᶜ x)) = γ := by
  let A := {i : Fin d // i ∈ I} → ℝ
  let B := {i : Fin d // i ∉ I} → ℝ
  let projA : (Fin d → ℝ) → A := fun x i ↦ x i.1
  let projB : (Fin d → ℝ) → B := fun x i ↦ x i.1
  let prodA : A → ℝ := fun y ↦ ∏ i : {i : Fin d // i ∈ I}, y i
  let prodB : B → ℝ := fun z ↦ ∏ i : {i : Fin d // i ∉ I}, z i
  let glue : A × B → (Fin d → ℝ) := fun p i ↦
    if hi : i ∈ I then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
  have hprojA_meas : Measurable projA := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hprojB_meas : Measurable projB := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hprodA_meas : Measurable prodA :=
    Finset.measurable_prod Finset.univ fun i _ ↦ measurable_pi_apply i
  have hprodB_meas : Measurable prodB :=
    Finset.measurable_prod Finset.univ fun i _ ↦ measurable_pi_apply i
  have hglue_meas : Measurable glue := by
    refine Measurable.of_eval fun i ↦ ?_
    by_cases hi : i ∈ I
    · have hfn : (fun p : A × B ↦ glue p i) = fun p : A × B ↦ p.1 ⟨i, hi⟩ :=
        funext fun p ↦ dite_eq_left_of_eq_true (eq_true hi)
      rw [hfn]
      exact (measurable_pi_apply (⟨i, hi⟩ : {j : Fin d // j ∈ I})).comp measurable_fst
    · have hfn : (fun p : A × B ↦ glue p i) = fun p : A × B ↦ p.2 ⟨i, hi⟩ :=
        funext fun p ↦ dite_eq_right_of_eq_false (eq_false hi)
      rw [hfn]
      exact (measurable_pi_apply (⟨i, hi⟩ : {j : Fin d // j ∉ I})).comp measurable_snd
  have hprodA_comp : prodA ∘ projA = blockProdFun I := by
    ext x
    simp only [Function.comp_apply, prodA, projA, blockProdFun_def]
    exact Finset.prod_coe_sort I x
  have hprodB_comp : prodB ∘ projB = blockProdFun Iᶜ := by
    ext x
    simp only [Function.comp_apply, prodB, projB, blockProdFun_def]
    rw [← Finset.prod_coe_sort Iᶜ x]
    exact Fintype.prod_equiv
      (Equiv.subtypeEquivRight fun i ↦ Finset.mem_compl.symm) _ _ fun _ ↦ rfl
  have hfA_meas : Measurable (fun x ↦ (prodA (projA x), projA x)) :=
    (hprodA_meas.comp hprojA_meas).prodMk hprojA_meas
  have hfB_meas : Measurable (fun x ↦ (prodB (projB x), projB x)) :=
    (hprodB_meas.comp hprojB_meas).prodMk hprojB_meas
  let ρA : Measure (ℝ × A) := π.map fun x ↦ (prodA (projA x), projA x)
  let ρB : Measure (ℝ × B) := π.map fun x ↦ (prodB (projB x), projB x)
  have hρA_prob : IsProbabilityMeasure ρA :=
    (Measure.isProbabilityMeasure_map_iff hfA_meas.aemeasurable).mpr ‹_›
  have hρB_prob : IsProbabilityMeasure ρB :=
    (Measure.isProbabilityMeasure_map_iff hfB_meas.aemeasurable).mpr ‹_›
  have hρA_fst : ρA.fst = π.map (blockProdFun I) := by
    dsimp only [ρA]
    rw [Measure.fst, Measure.map_map measurable_fst hfA_meas]
    change π.map (prodA ∘ projA) = π.map (blockProdFun I)
    exact congrArg π.map hprodA_comp
  have hρB_fst : ρB.fst = π.map (blockProdFun Iᶜ) := by
    dsimp only [ρB]
    rw [Measure.fst, Measure.map_map measurable_fst hfB_meas]
    change π.map (prodB ∘ projB) = π.map (blockProdFun Iᶜ)
    exact congrArg π.map hprodB_comp
  have hρA_snd : ρA.snd = π.map projA := by
    dsimp only [ρA]
    rw [Measure.snd, Measure.map_map measurable_snd hfA_meas]
    rfl
  have hρB_snd : ρB.snd = π.map projB := by
    dsimp only [ρB]
    rw [Measure.snd, Measure.map_map measurable_snd hfB_meas]
    rfl
  let κA : Kernel ℝ A := ρA.condKernel
  let κB : Kernel ℝ B := ρB.condKernel
  have hκA_comp : κA ∘ₘ (π.map (blockProdFun I)) = π.map projA := by
    rw [← hρA_fst, ← Measure.snd_compProd, ρA.disintegrate κA, hρA_snd]
  have hκB_comp : κB ∘ₘ (π.map (blockProdFun Iᶜ)) = π.map projB := by
    rw [← hρB_fst, ← Measure.snd_compProd, ρB.disintegrate κB, hρB_snd]
  have hκA_ae : ∀ᵐ u ∂(π.map (blockProdFun I)), ∀ᵐ y ∂(κA u), prodA y = u := by
    have hdiag : ∀ᵐ p ∂ρA, prodA p.2 = p.1 := by
      refine (ae_map_iff ((hprodA_meas.comp hprojA_meas).prodMk hprojA_meas).aemeasurable
        (measurableSet_eq_fun (hprodA_meas.comp measurable_snd) measurable_fst)).mpr ?_
      exact Eventually.of_forall fun _ ↦ rfl
    rw [← ρA.disintegrate κA] at hdiag
    rw [← hρA_fst]
    exact Measure.ae_ae_of_ae_compProd hdiag
  have hκB_ae : ∀ᵐ v ∂(π.map (blockProdFun Iᶜ)), ∀ᵐ z ∂(κB v), prodB z = v := by
    have hdiag : ∀ᵐ p ∂ρB, prodB p.2 = p.1 := by
      refine (ae_map_iff ((hprodB_meas.comp hprojB_meas).prodMk hprojB_meas).aemeasurable
        (measurableSet_eq_fun (hprodB_meas.comp measurable_snd) measurable_fst)).mpr ?_
      exact Eventually.of_forall fun _ ↦ rfl
    rw [← ρB.disintegrate κB] at hdiag
    rw [← hρB_fst]
    exact Measure.ae_ae_of_ae_compProd hdiag
  let μAB : Measure (A × B) := (κA ∥ₖ κB) ∘ₘ γ
  let π' : Measure (Fin d → ℝ) := μAB.map glue
  have hγ_prob : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hμAB_prob : IsProbabilityMeasure μAB := inferInstance
  have hπ'_prob : IsProbabilityMeasure π' :=
    (Measure.isProbabilityMeasure_map_iff hglue_meas.aemeasurable).mpr hμAB_prob
  have hμAB_fst : μAB.fst = π.map projA := by
    dsimp only [μAB]
    rw [Measure.fst, Measure.map_comp _ _ measurable_fst]
    have hker : (κA ∥ₖ κB).map Prod.fst = κA.comap Prod.fst measurable_fst := by
      ext ⟨u, v⟩ s hs
      rw [Kernel.map_apply' _ measurable_fst _ hs, Kernel.comap_apply,
        Kernel.parallelComp_apply, ← Measure.map_apply measurable_fst hs,
        ← Measure.fst, Measure.fst_prod]
    rw [hker, Measure.comp_eq_comp_const_apply, ← Kernel.comp_deterministic_eq_comap]
    rw [Kernel.comp_assoc]
    have hdet : Kernel.deterministic Prod.fst measurable_fst ∘ₖ Kernel.const Unit γ =
        Kernel.const Unit (γ.map Prod.fst) := by
      ext ⟨⟩ s hs
      rw [Kernel.comp_apply, Kernel.const_apply, Kernel.const_apply,
        Measure.deterministic_comp_eq_map]
    rw [hdet, Kernel.comp_const, Kernel.const_apply, ← Measure.fst, hγ.fst_eq, hκA_comp]
  have hμAB_snd : μAB.snd = π.map projB := by
    dsimp only [μAB]
    rw [Measure.snd, Measure.map_comp _ _ measurable_snd]
    have hker : (κA ∥ₖ κB).map Prod.snd = κB.comap Prod.snd measurable_snd := by
      ext ⟨u, v⟩ s hs
      rw [Kernel.map_apply' _ measurable_snd _ hs, Kernel.comap_apply,
        Kernel.parallelComp_apply, ← Measure.map_apply measurable_snd hs,
        ← Measure.snd, Measure.snd_prod]
    rw [hker, Measure.comp_eq_comp_const_apply, ← Kernel.comp_deterministic_eq_comap]
    rw [Kernel.comp_assoc]
    have hdet : Kernel.deterministic Prod.snd measurable_snd ∘ₖ Kernel.const Unit γ =
        Kernel.const Unit (γ.map Prod.snd) := by
      ext ⟨⟩ s hs
      rw [Kernel.comp_apply, Kernel.const_apply, Kernel.const_apply,
        Measure.deterministic_comp_eq_map]
    rw [hdet, Kernel.comp_const, Kernel.const_apply, ← Measure.snd, hγ.snd_eq, hκB_comp]
  refine ⟨π', hπ'_prob, ⟨fun i ↦ ?_⟩, ?_⟩
  · dsimp only [π']
    rw [Measure.map_map (measurable_pi_apply i) hglue_meas]
    by_cases hi : i ∈ I
    · have hcomp : Function.eval i ∘ glue = (fun y : A ↦ y ⟨i, hi⟩) ∘ Prod.fst := by
        ext ⟨y, z⟩; simp [glue, hi]
      rw [hcomp, ← Measure.map_map (measurable_pi_apply (⟨i, hi⟩ : {j : Fin d // j ∈ I}))
          measurable_fst,
        ← Measure.fst, hμAB_fst,
        Measure.map_map (measurable_pi_apply (⟨i, hi⟩ : {j : Fin d // j ∈ I})) hprojA_meas]
      exact hπ.marginal_eq i
    · have hcomp : Function.eval i ∘ glue = (fun z : B ↦ z ⟨i, hi⟩) ∘ Prod.snd := by
        ext ⟨y, z⟩; simp [glue, hi]
      rw [hcomp, ← Measure.map_map (measurable_pi_apply (⟨i, hi⟩ : {j : Fin d // j ∉ I}))
          measurable_snd,
        ← Measure.snd, hμAB_snd,
        Measure.map_map (measurable_pi_apply (⟨i, hi⟩ : {j : Fin d // j ∉ I})) hprojB_meas]
      exact hπ.marginal_eq i
  · dsimp only [π']
    rw [Measure.map_map ((measurable_blockProdFun I).prodMk (measurable_blockProdFun Iᶜ))
      hglue_meas]
    have hcomp_prod : (fun x ↦ (blockProdFun I x, blockProdFun Iᶜ x)) ∘ glue =
        Prod.map prodA prodB := by
      ext ⟨y, z⟩
      · simp only [Function.comp_apply, Prod.map_fst, blockProdFun_def, prodA]
        rw [← Finset.prod_coe_sort I (glue (y, z))]
        exact Finset.prod_congr rfl fun j _ ↦ by simp [glue, j.2]
      · simp only [Function.comp_apply, Prod.map_snd, blockProdFun_def, prodB]
        rw [← Finset.prod_coe_sort Iᶜ (glue (y, z))]
        refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun j ↦ Finset.mem_compl) _ _
          fun j ↦ ?_
        have hj : j.1 ∉ I := Finset.mem_compl.mp j.2
        simp [glue, hj]; rfl
    dsimp only [μAB]
    rw [hcomp_prod, Measure.map_comp _ _ (hprodA_meas.prodMap hprodB_meas)]
    have hker_ae : ((κA ∥ₖ κB).map (Prod.map prodA prodB)) =ᵐ[γ] Kernel.id := by
      have h1 : ∀ᵐ uv ∂γ, ∀ᵐ y ∂(κA uv.1), prodA y = uv.1 :=
        hγ.measurePreserving_fst.quasiMeasurePreserving.ae hκA_ae
      have h2 : ∀ᵐ uv ∂γ, ∀ᵐ z ∂(κB uv.2), prodB z = uv.2 :=
        hγ.measurePreserving_snd.quasiMeasurePreserving.ae hκB_ae
      filter_upwards [h1, h2] with ⟨u, v⟩ hu hv
      rw [Kernel.map_apply _ (hprodA_meas.prodMap hprodB_meas), Kernel.parallelComp_apply,
        Kernel.id_apply, ← Measure.map_prod_map _ _ hprodA_meas hprodB_meas]
      have hmapA : (κA u).map prodA = Measure.dirac u := by
        have : prodA =ᵐ[κA u] fun _ ↦ u := hu
        rw [Measure.map_congr this, Measure.map_const, measure_univ, one_smul]
      have hmapB : (κB v).map prodB = Measure.dirac v := by
        have : prodB =ᵐ[κB v] fun _ ↦ v := hv
        rw [Measure.map_congr this, Measure.map_const, measure_univ, one_smul]
      rw [hmapA, hmapB, Measure.dirac_prod_dirac]
    rw [Measure.comp_congr hker_ae, Kernel.id, Measure.deterministic_comp_eq_map, Measure.map_id]

/-- **Comonotone block re-coupling**: given a probability multi-coupling `π` of `F` and a block
`I : Finset (Fin d)`, there exists a probability multi-coupling `π'` of `F` whose block-product
pair `(blockProdFun I, blockProdFun Iᶜ)` has the monotone quantile coupling law of the block
marginals. -/
theorem exists_isMultiCoupling_blockProd_quantileCoupling {d : ℕ}
    {F : Fin d → Measure ℝ}
    {π : Measure (Fin d → ℝ)} [IsProbabilityMeasure π]
    (hπ : TauCeti.Measure.IsMultiCoupling π F) (I : Finset (Fin d)) :
    ∃ π' : Measure (Fin d → ℝ),
      IsProbabilityMeasure π' ∧
      TauCeti.Measure.IsMultiCoupling π' F ∧
      π'.map (fun x ↦ (blockProdFun I x, blockProdFun Iᶜ x)) =
        (π.map (blockProdFun I)).quantileCoupling (π.map (blockProdFun Iᶜ)) := by
  have h1 : IsProbabilityMeasure (π.map (blockProdFun I)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_blockProdFun I).aemeasurable).mpr ‹_›
  have h2 : IsProbabilityMeasure (π.map (blockProdFun Iᶜ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_blockProdFun Iᶜ).aemeasurable).mpr ‹_›
  exact exists_isMultiCoupling_blockProd_of_isCoupling hπ I
    ((π.map (blockProdFun I)).isCoupling_quantileCoupling (π.map (blockProdFun Iᶜ)))

/-- **Countermonotone block re-coupling**: given a probability multi-coupling `π` of `F` and a block
`I : Finset (Fin d)`, there exists a probability multi-coupling `π'` of `F` whose block-product
pair `(blockProdFun I, blockProdFun Iᶜ)` has the antithetic quantile coupling law of the block
marginals. -/
theorem exists_isMultiCoupling_blockProd_antitheticCoupling {d : ℕ}
    {F : Fin d → Measure ℝ}
    {π : Measure (Fin d → ℝ)} [IsProbabilityMeasure π]
    (hπ : TauCeti.Measure.IsMultiCoupling π F) (I : Finset (Fin d)) :
    ∃ π' : Measure (Fin d → ℝ),
      IsProbabilityMeasure π' ∧
      TauCeti.Measure.IsMultiCoupling π' F ∧
      π'.map (fun x ↦ (blockProdFun I x, blockProdFun Iᶜ x)) =
        (π.map (blockProdFun I)).antitheticCoupling (π.map (blockProdFun Iᶜ)) := by
  have h1 : IsProbabilityMeasure (π.map (blockProdFun I)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_blockProdFun I).aemeasurable).mpr ‹_›
  have h2 : IsProbabilityMeasure (π.map (blockProdFun Iᶜ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_blockProdFun Iᶜ).aemeasurable).mpr ‹_›
  exact exists_isMultiCoupling_blockProd_of_isCoupling hπ I
    ((π.map (blockProdFun I)).isCoupling_antitheticCoupling (π.map (blockProdFun Iᶜ)))

end BlockRecoupling

/-! ### 2. Strict Hoeffding Equality Rigidity -/

section HoeffdingRigidity

private lemma exists_mem_Ioo_prod_of_ae_vol {P : ℝ × ℝ → Prop} (hP : ∀ᵐ p ∂volume, P p)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ∃ p ∈ Set.Ioo a b ×ˢ Set.Ioo c d, P p := by
  by_contra hnone
  push Not at hnone
  have hvol_zero : volume (Set.Ioo a b ×ˢ Set.Ioo c d) = 0 :=
    measure_mono_null (fun p hp ↦ hnone p hp) (ae_iff.mp hP)
  have hvol_pos : 0 < volume (Set.Ioo a b ×ˢ Set.Ioo c d) := by
    change 0 < (volume : Measure ℝ).prod (volume : Measure ℝ) (Set.Ioo a b ×ˢ Set.Ioo c d)
    rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)).ne'
  exact hvol_pos.ne' hvol_zero

private def approxDownRightSeq {D : ℝ × ℝ → ℝ} (hD : ∀ᵐ p ∂volume, D p = 0) (x₀ y₀ : ℝ) :
    ℕ → {p : ℝ × ℝ // x₀ < p.1 ∧ y₀ < p.2 ∧ D p = 0}
  | 0 =>
    let hex := exists_mem_Ioo_prod_of_ae_vol hD (lt_add_one x₀) (lt_add_one y₀)
    ⟨hex.choose, hex.choose_spec.1.1.1, hex.choose_spec.1.2.1, hex.choose_spec.2⟩
  | n + 1 =>
    let prev := approxDownRightSeq hD x₀ y₀ n
    let δ := min (1 / ((n : ℝ) + 1)) (min (prev.1.1 - x₀) (prev.1.2 - y₀))
    have hδ : 0 < δ := lt_min (by positivity)
      (lt_min (sub_pos.mpr prev.2.1) (sub_pos.mpr prev.2.2.1))
    let hex := exists_mem_Ioo_prod_of_ae_vol hD
      (lt_add_of_pos_right x₀ hδ) (lt_add_of_pos_right y₀ hδ)
    ⟨hex.choose, hex.choose_spec.1.1.1, hex.choose_spec.1.2.1, hex.choose_spec.2⟩

private lemma eq_of_jointCdf_sub_ae_eq_zero {π₁ π₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (h_ae : (fun p : ℝ × ℝ ↦ jointCdf π₁ p.1 p.2 - jointCdf π₂ p.1 p.2) =ᵐ[volume] 0) :
    π₁ = π₂ := by
  refine eq_of_jointCdf_eq fun x₀ y₀ ↦ ?_
  let D : ℝ × ℝ → ℝ := fun p ↦ jointCdf π₁ p.1 p.2 - jointCdf π₂ p.1 p.2
  have hD : ∀ᵐ p ∂volume, D p = 0 := h_ae
  let s := approxDownRightSeq hD x₀ y₀
  let u : ℕ → ℝ := fun n ↦ (s n).1.1
  let v : ℕ → ℝ := fun n ↦ (s n).1.2
  have hstep (n : ℕ) :
      u (n + 1) < x₀ + min (1 / ((n : ℝ) + 1)) (min (u n - x₀) (v n - y₀)) ∧
      v (n + 1) < y₀ + min (1 / ((n : ℝ) + 1)) (min (u n - x₀) (v n - y₀)) := by
    let δ := min (1 / ((n : ℝ) + 1)) (min (u n - x₀) (v n - y₀))
    have hδ : 0 < δ := lt_min (by positivity)
      (lt_min (sub_pos.mpr (s n).2.1) (sub_pos.mpr (s n).2.2.1))
    let hex := exists_mem_Ioo_prod_of_ae_vol hD
      (lt_add_of_pos_right x₀ hδ) (lt_add_of_pos_right y₀ hδ)
    exact ⟨hex.choose_spec.1.1.2, hex.choose_spec.1.2.2⟩
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun n ↦ by
    have h := (hstep n).1
    have hmin : min (1 / ((n : ℝ) + 1)) (min (u n - x₀) (v n - y₀)) ≤ u n - x₀ :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hv_anti : Antitone v := antitone_nat_of_succ_le fun n ↦ by
    have h := (hstep n).2
    have hmin : min (1 / ((n : ℝ) + 1)) (min (u n - x₀) (v n - y₀)) ≤ v n - y₀ :=
      (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hlim_aux (z : ℝ) : Tendsto (fun n : ℕ ↦ z + 1 / ((n : ℝ) + 1)) atTop (𝓝 z) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := z)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hu_lim : Tendsto u atTop (𝓝 x₀) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := x₀)) (hlim_aux x₀)
      (fun n ↦ (s (n + 1)).2.1.le) fun n ↦ ?_
    linarith [(hstep n).1, min_le_left (1 / ((n : ℝ) + 1)) (min (u n - x₀) (v n - y₀))]
  have hv_lim : Tendsto v atTop (𝓝 y₀) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := y₀)) (hlim_aux y₀)
      (fun n ↦ (s (n + 1)).2.2.1.le) fun n ↦ ?_
    linarith [(hstep n).2, min_le_left (1 / ((n : ℝ) + 1)) (min (u n - x₀) (v n - y₀))]
  have hlhs : Tendsto (fun n ↦ jointCdf π₁ (u n) (v n)) atTop (𝓝 (jointCdf π₁ x₀ y₀)) :=
    tendsto_jointCdf_of_antitone π₁ hu_anti hv_anti hu_lim hv_lim
  have hrhs : Tendsto (fun n ↦ jointCdf π₂ (u n) (v n)) atTop (𝓝 (jointCdf π₂ x₀ y₀)) :=
    tendsto_jointCdf_of_antitone π₂ hu_anti hv_anti hu_lim hv_lim
  have heq_seq : (fun n ↦ jointCdf π₁ (u n) (v n)) = fun n ↦ jointCdf π₂ (u n) (v n) :=
    funext fun n ↦ sub_eq_zero.mp (s n).2.2.2
  rw [heq_seq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

private lemma eq_of_jointCdf_le_of_integral_mul_eq {π₁ π₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hfst_eq : π₁.fst = π₂.fst) (hsnd_eq : π₁.snd = π₂.snd)
    (hfst₁ : MemLp Prod.fst 2 π₁) (hsnd₁ : MemLp Prod.snd 2 π₁)
    (hcdf : ∀ x y : ℝ, jointCdf π₁ x y ≤ jointCdf π₂ x y)
    (hint : (∫ z, z.1 * z.2 ∂π₁) = ∫ z, z.1 * z.2 ∂π₂) :
    π₁ = π₂ := by
  have hμ : MemLp id 2 π₁.fst :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mpr hfst₁
  have hν : MemLp id 2 π₁.snd :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mpr hsnd₁
  have hfst₂ : MemLp Prod.fst 2 π₂ :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp (by
      change MemLp id 2 π₂.fst; rw [← hfst_eq]; exact hμ)
  have hsnd₂ : MemLp Prod.snd 2 π₂ :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mp (by
      change MemLp id 2 π₂.snd; rw [← hsnd_eq]; exact hν)
  have hcov_eq : cov[Prod.fst, Prod.snd; π₁] = cov[Prod.fst, Prod.snd; π₂] := by
    rw [covariance_eq_sub hfst₁ hsnd₁, covariance_eq_sub hfst₂ hsnd₂]
    have hm1 : ∫ z, z.1 ∂π₁ = ∫ z, z.1 ∂π₂ := by
      have h1 : ∫ x, x ∂π₁.fst = ∫ z, z.1 ∂π₁ :=
        integral_map measurable_fst.aemeasurable aestronglyMeasurable_id
      have h2 : ∫ x, x ∂π₂.fst = ∫ z, z.1 ∂π₂ :=
        integral_map measurable_fst.aemeasurable aestronglyMeasurable_id
      rw [← h1, ← h2, hfst_eq]
    have hm2 : ∫ z, z.2 ∂π₁ = ∫ z, z.2 ∂π₂ := by
      have h1 : ∫ y, y ∂π₁.snd = ∫ z, z.2 ∂π₁ :=
        integral_map measurable_snd.aemeasurable aestronglyMeasurable_id
      have h2 : ∫ y, y ∂π₂.snd = ∫ z, z.2 ∂π₂ :=
        integral_map measurable_snd.aemeasurable aestronglyMeasurable_id
      rw [← h1, ← h2, hsnd_eq]
    change (∫ z, z.1 * z.2 ∂π₁) - (∫ z, z.1 ∂π₁) * (∫ z, z.2 ∂π₁) =
      (∫ z, z.1 * z.2 ∂π₂) - (∫ z, z.1 ∂π₂) * (∫ z, z.2 ∂π₂)
    rw [hint, hm1, hm2]
  have hint1 := integrable_jointCdf_sub hfst₁ hsnd₁
  have hint2 := integrable_jointCdf_sub hfst₂ hsnd₂
  have hdiff_eq : (fun p : ℝ × ℝ ↦ jointCdf π₂ p.1 p.2 - jointCdf π₁ p.1 p.2) =
      fun p : ℝ × ℝ ↦
        (jointCdf π₂ p.1 p.2 - cdf π₂.fst p.1 * cdf π₂.snd p.2) -
        (jointCdf π₁ p.1 p.2 - cdf π₁.fst p.1 * cdf π₁.snd p.2) := by
    ext p; rw [hfst_eq, hsnd_eq]; ring
  have hdiff_int : Integrable (fun p : ℝ × ℝ ↦ jointCdf π₂ p.1 p.2 - jointCdf π₁ p.1 p.2) volume :=
    hdiff_eq ▸ hint2.sub hint1
  have hdiff_zero : ∫ p : ℝ × ℝ, (jointCdf π₂ p.1 p.2 - jointCdf π₁ p.1 p.2) = 0 := by
    rw [hdiff_eq, integral_sub hint2 hint1,
      ← covariance_fst_snd_eq_integral_jointCdf_sub hfst₂ hsnd₂,
      ← covariance_fst_snd_eq_integral_jointCdf_sub hfst₁ hsnd₁, hcov_eq, sub_self]
  have hdiff_nonneg : 0 ≤ fun p : ℝ × ℝ ↦ jointCdf π₂ p.1 p.2 - jointCdf π₁ p.1 p.2 :=
    fun p ↦ sub_nonneg.mpr (hcdf p.1 p.2)
  have hae := (integral_eq_zero_iff_of_nonneg hdiff_nonneg hdiff_int).mp hdiff_zero
  exact (eq_of_jointCdf_sub_ae_eq_zero hae).symm

/-- **Strict Hoeffding upper equality rigidity**: a bivariate probability law `ρ` with
square-integrable coordinates attaining the comonotone product expectation
`∫ z, z.1 * z.2 ∂(ρ.fst.quantileCoupling ρ.snd)` must equal `ρ.fst.quantileCoupling ρ.snd`. -/
theorem eq_quantileCoupling_of_integral_mul_eq {ρ : Measure (ℝ × ℝ)} [IsProbabilityMeasure ρ]
    (hfst : MemLp Prod.fst 2 ρ) (hsnd : MemLp Prod.snd 2 ρ)
    (heq : (∫ z, z.1 * z.2 ∂ρ) = ∫ z, z.1 * z.2 ∂(ρ.fst.quantileCoupling ρ.snd)) :
    ρ = ρ.fst.quantileCoupling ρ.snd := by
  have hc_id : TauCeti.IsCoupling ρ ρ.fst ρ.snd := ⟨rfl, rfl⟩
  have hc_q := ρ.fst.isCoupling_quantileCoupling ρ.snd
  refine eq_of_jointCdf_le_of_integral_mul_eq hc_q.fst_eq.symm hc_q.snd_eq.symm hfst hsnd
    (fun x y ↦ ?_) heq
  rw [jointCdf_quantileCoupling]
  exact jointCdf_le_frechetUpper hc_id x y

/-- **Strict Hoeffding lower equality rigidity**: a bivariate probability law `ρ` with
square-integrable coordinates attaining the countermonotone product expectation
`∫ z, z.1 * z.2 ∂(ρ.fst.antitheticCoupling ρ.snd)` must equal `ρ.fst.antitheticCoupling ρ.snd`. -/
theorem eq_antitheticCoupling_of_integral_mul_eq {ρ : Measure (ℝ × ℝ)} [IsProbabilityMeasure ρ]
    (hfst : MemLp Prod.fst 2 ρ) (hsnd : MemLp Prod.snd 2 ρ)
    (heq : (∫ z, z.1 * z.2 ∂ρ) = ∫ z, z.1 * z.2 ∂(ρ.fst.antitheticCoupling ρ.snd)) :
    ρ = ρ.fst.antitheticCoupling ρ.snd := by
  have hc_id : TauCeti.IsCoupling ρ ρ.fst ρ.snd := ⟨rfl, rfl⟩
  have hc_a := ρ.fst.isCoupling_antitheticCoupling ρ.snd
  have hμ : MemLp id 2 ρ.fst :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mpr hfst
  have hν : MemLp id 2 ρ.snd :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mpr hsnd
  have hfst_a : MemLp Prod.fst 2 (ρ.fst.antitheticCoupling ρ.snd) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp
      (by rw [← Measure.fst, hc_a.fst_eq]; exact hμ)
  have hsnd_a : MemLp Prod.snd 2 (ρ.fst.antitheticCoupling ρ.snd) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mp
      (by rw [← Measure.snd, hc_a.snd_eq]; exact hν)
  refine (eq_of_jointCdf_le_of_integral_mul_eq hc_a.fst_eq hc_a.snd_eq hfst_a hsnd_a
    (fun x y ↦ ?_) heq.symm).symm
  rw [jointCdf_antitheticCoupling]
  exact frechetLower_le_jointCdf hc_id x y

end HoeffdingRigidity

/-! ### 3. Necessary Conditions for Extremal Expected Products (Lemma 3.3) -/

section Lemma33

private lemma integral_prod_eq_integral_mul_map_blockProd {d : ℕ}
    (π : Measure (Fin d → ℝ)) (I : Finset (Fin d)) :
    (∫ x, ∏ i : Fin d, x i ∂π) =
      ∫ z : ℝ × ℝ, z.1 * z.2 ∂(π.map fun x ↦ (blockProdFun I x, blockProdFun Iᶜ x)) := by
  have hmeas : Measurable (fun x : Fin d → ℝ ↦ (blockProdFun I x, blockProdFun Iᶜ x)) :=
    (measurable_blockProdFun I).prodMk (measurable_blockProdFun Iᶜ)
  rw [integral_map hmeas.aemeasurable (by fun_prop)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (blockProdFun_mul_compl I x).symm)

private lemma fst_map_blockProd {d : ℕ} (π : Measure (Fin d → ℝ)) (I : Finset (Fin d)) :
    (π.map fun x ↦ (blockProdFun I x, blockProdFun Iᶜ x)).fst = π.map (blockProdFun I) := by
  rw [Measure.fst, Measure.map_map measurable_fst
    ((measurable_blockProdFun I).prodMk (measurable_blockProdFun Iᶜ))]
  rfl

private lemma snd_map_blockProd {d : ℕ} (π : Measure (Fin d → ℝ)) (I : Finset (Fin d)) :
    (π.map fun x ↦ (blockProdFun I x, blockProdFun Iᶜ x)).snd = π.map (blockProdFun Iᶜ) := by
  rw [Measure.snd, Measure.map_map measurable_snd
    ((measurable_blockProdFun I).prodMk (measurable_blockProdFun Iᶜ))]
  rfl

/-- **Coupling-level Lemma 3.3 (maximization)**: if a probability multi-coupling `π` of `F`
maximizes `∫ x, ∏ i, x i ∂π'` among all integrable probability multi-couplings `π'` of `F`, and
both block products `blockProdFun I` and `blockProdFun Iᶜ` lie in `L²(π)`, then the joint law of
`(blockProdFun I, blockProdFun Iᶜ)` under `π` is comonotone. -/
theorem isComonotoneLaw_blockProd_of_maximizes {d : ℕ}
    {F : Fin d → Measure ℝ}
    {π : Measure (Fin d → ℝ)} [IsProbabilityMeasure π]
    (hπ : TauCeti.Measure.IsMultiCoupling π F)
    (hmax : ∀ π' : Measure (Fin d → ℝ), IsProbabilityMeasure π' →
      TauCeti.Measure.IsMultiCoupling π' F →
      Integrable (fun x : Fin d → ℝ ↦ ∏ i : Fin d, x i) π' →
      (∫ x, ∏ i : Fin d, x i ∂π') ≤ ∫ x, ∏ i : Fin d, x i ∂π)
    (I : Finset (Fin d))
    (hI : MemLp (blockProdFun I) 2 π) (hIc : MemLp (blockProdFun Iᶜ) 2 π) :
    IsComonotoneLaw (π.map fun x ↦ (blockProdFun I x, blockProdFun Iᶜ x)) := by
  let ρ := π.map fun x ↦ (blockProdFun I x, blockProdFun Iᶜ x)
  have hmeas_pair : Measurable (fun x : Fin d → ℝ ↦ (blockProdFun I x, blockProdFun Iᶜ x)) :=
    (measurable_blockProdFun I).prodMk (measurable_blockProdFun Iᶜ)
  have hρ_prob : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hmeas_pair.aemeasurable).mpr ‹_›
  have hρ_fst : ρ.fst = π.map (blockProdFun I) := fst_map_blockProd π I
  have hρ_snd : ρ.snd = π.map (blockProdFun Iᶜ) := snd_map_blockProd π I
  have hfst_L2 : MemLp Prod.fst 2 ρ :=
    (memLp_map_measure_iff measurable_fst.aestronglyMeasurable hmeas_pair.aemeasurable).mpr hI
  have hsnd_L2 : MemLp Prod.snd 2 ρ :=
    (memLp_map_measure_iff measurable_snd.aestronglyMeasurable hmeas_pair.aemeasurable).mpr hIc
  have hμ_L2 : MemLp id 2 ρ.fst :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mpr hfst_L2
  have hν_L2 : MemLp id 2 ρ.snd :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mpr hsnd_L2
  obtain ⟨π', hπ'_prob, hπ'_mc, hπ'_map⟩ :=
    exists_isMultiCoupling_blockProd_quantileCoupling hπ I
  have hπ'_int : Integrable (fun x : Fin d → ℝ ↦ ∏ i : Fin d, x i) π' := by
    have hmul_int : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2)
        (ρ.fst.quantileCoupling ρ.snd) :=
      integrable_mul_of_isCoupling_of_memLp
        (ρ.fst.isCoupling_quantileCoupling ρ.snd) hμ_L2 hν_L2
    rw [hρ_fst, hρ_snd, ← hπ'_map] at hmul_int
    have hint' := (integrable_map_measure (by fun_prop) hmeas_pair.aemeasurable).mp hmul_int
    exact hint'.congr (Eventually.of_forall fun x ↦ blockProdFun_mul_compl I x)
  have hle_max : (∫ z, z.1 * z.2 ∂(ρ.fst.quantileCoupling ρ.snd)) ≤ ∫ z, z.1 * z.2 ∂ρ := by
    rw [hρ_fst, hρ_snd, ← hπ'_map, ← integral_prod_eq_integral_mul_map_blockProd π' I,
      ← integral_prod_eq_integral_mul_map_blockProd π I]
    exact hmax π' hπ'_prob hπ'_mc hπ'_int
  have hle_fh : (∫ z, z.1 * z.2 ∂ρ) ≤ ∫ z, z.1 * z.2 ∂(ρ.fst.quantileCoupling ρ.snd) :=
    integral_mul_le_quantileCoupling_of_memLp (⟨rfl, rfl⟩ : TauCeti.IsCoupling ρ ρ.fst ρ.snd)
      hμ_L2 hν_L2
  have hρ_eq : ρ = ρ.fst.quantileCoupling ρ.snd :=
    eq_quantileCoupling_of_integral_mul_eq hfst_L2 hsnd_L2 (le_antisymm hle_fh hle_max)
  change IsComonotoneLaw ρ
  rw [hρ_eq]
  exact isComonotoneLaw_quantileCoupling ρ.fst ρ.snd

/-- **Coupling-level Lemma 3.3 (minimization)**: if a probability multi-coupling `π` of `F`
minimizes `∫ x, ∏ i, x i ∂π'` among all integrable probability multi-couplings `π'` of `F`, and
both block products `blockProdFun I` and `blockProdFun Iᶜ` lie in `L²(π)`, then the joint law of
`(blockProdFun I, blockProdFun Iᶜ)` under `π` is countermonotone. -/
theorem isCountermonotoneLaw_blockProd_of_minimizes {d : ℕ}
    {F : Fin d → Measure ℝ}
    {π : Measure (Fin d → ℝ)} [IsProbabilityMeasure π]
    (hπ : TauCeti.Measure.IsMultiCoupling π F)
    (hmin : ∀ π' : Measure (Fin d → ℝ), IsProbabilityMeasure π' →
      TauCeti.Measure.IsMultiCoupling π' F →
      Integrable (fun x : Fin d → ℝ ↦ ∏ i : Fin d, x i) π' →
      (∫ x, ∏ i : Fin d, x i ∂π) ≤ ∫ x, ∏ i : Fin d, x i ∂π')
    (I : Finset (Fin d))
    (hI : MemLp (blockProdFun I) 2 π) (hIc : MemLp (blockProdFun Iᶜ) 2 π) :
    IsCountermonotoneLaw (π.map fun x ↦ (blockProdFun I x, blockProdFun Iᶜ x)) := by
  let ρ := π.map fun x ↦ (blockProdFun I x, blockProdFun Iᶜ x)
  have hmeas_pair : Measurable (fun x : Fin d → ℝ ↦ (blockProdFun I x, blockProdFun Iᶜ x)) :=
    (measurable_blockProdFun I).prodMk (measurable_blockProdFun Iᶜ)
  have hρ_prob : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hmeas_pair.aemeasurable).mpr ‹_›
  have hρ_fst : ρ.fst = π.map (blockProdFun I) := fst_map_blockProd π I
  have hρ_snd : ρ.snd = π.map (blockProdFun Iᶜ) := snd_map_blockProd π I
  have hfst_L2 : MemLp Prod.fst 2 ρ :=
    (memLp_map_measure_iff measurable_fst.aestronglyMeasurable hmeas_pair.aemeasurable).mpr hI
  have hsnd_L2 : MemLp Prod.snd 2 ρ :=
    (memLp_map_measure_iff measurable_snd.aestronglyMeasurable hmeas_pair.aemeasurable).mpr hIc
  have hμ_L2 : MemLp id 2 ρ.fst :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mpr hfst_L2
  have hν_L2 : MemLp id 2 ρ.snd :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mpr hsnd_L2
  obtain ⟨π', hπ'_prob, hπ'_mc, hπ'_map⟩ :=
    exists_isMultiCoupling_blockProd_antitheticCoupling hπ I
  have hπ'_int : Integrable (fun x : Fin d → ℝ ↦ ∏ i : Fin d, x i) π' := by
    have hmul_int : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2)
        (ρ.fst.antitheticCoupling ρ.snd) :=
      integrable_mul_of_isCoupling_of_memLp
        (ρ.fst.isCoupling_antitheticCoupling ρ.snd) hμ_L2 hν_L2
    rw [hρ_fst, hρ_snd, ← hπ'_map] at hmul_int
    have hint' := (integrable_map_measure (by fun_prop) hmeas_pair.aemeasurable).mp hmul_int
    exact hint'.congr (Eventually.of_forall fun x ↦ blockProdFun_mul_compl I x)
  have hle_min : (∫ z, z.1 * z.2 ∂ρ) ≤ ∫ z, z.1 * z.2 ∂(ρ.fst.antitheticCoupling ρ.snd) := by
    rw [hρ_fst, hρ_snd, ← hπ'_map, ← integral_prod_eq_integral_mul_map_blockProd π' I,
      ← integral_prod_eq_integral_mul_map_blockProd π I]
    exact hmin π' hπ'_prob hπ'_mc hπ'_int
  have hle_fh : (∫ z, z.1 * z.2 ∂(ρ.fst.antitheticCoupling ρ.snd)) ≤ ∫ z, z.1 * z.2 ∂ρ :=
    integral_mul_antitheticCoupling_le_of_memLp (⟨rfl, rfl⟩ : TauCeti.IsCoupling ρ ρ.fst ρ.snd)
      hμ_L2 hν_L2
  have hρ_eq : ρ = ρ.fst.antitheticCoupling ρ.snd :=
    eq_antitheticCoupling_of_integral_mul_eq hfst_L2 hsnd_L2 (le_antisymm hle_min hle_fh)
  change IsCountermonotoneLaw ρ
  rw [hρ_eq]
  exact isCountermonotoneLaw_antitheticCoupling ρ.fst ρ.snd

/-- **Lemma 3.3 (random-variable form, maximization)**: if `X : Fin d → Ω → ℝ` has marginals
`HasLaw (X i) (F i) P`, maximizes the expected product over all integrable probability
multi-couplings of `F`, and both block products `∏ i ∈ I, X i` and `∏ i ∈ Iᶜ, X i` lie in
`L²(P)`, then `∏ i ∈ I, X i` and `∏ i ∈ Iᶜ, X i` are comonotone under `P`. -/
theorem isComonotone_blockProd_of_maximizes_expectedProduct {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {F : Fin d → Measure ℝ}
    {X : Fin d → Ω → ℝ} (hX_law : ∀ i, HasLaw (X i) (F i) P)
    (hmax : ∀ π' : Measure (Fin d → ℝ), IsProbabilityMeasure π' →
      TauCeti.Measure.IsMultiCoupling π' F →
      Integrable (fun x : Fin d → ℝ ↦ ∏ i : Fin d, x i) π' →
      (∫ x, ∏ i : Fin d, x i ∂π') ≤ ∫ ω, ∏ i : Fin d, X i ω ∂P)
    (I : Finset (Fin d))
    (hI : MemLp (fun ω ↦ ∏ i ∈ I, X i ω) 2 P)
    (hIc : MemLp (fun ω ↦ ∏ i ∈ Iᶜ, X i ω) 2 P) :
    IsComonotone P (fun ω ↦ ∏ i ∈ I, X i ω) (fun ω ↦ ∏ i ∈ Iᶜ, X i ω) := by
  let vec : Ω → (Fin d → ℝ) := fun ω i ↦ X i ω
  have hvec_ae : AEMeasurable vec P :=
    AEMeasurable.of_eval fun i ↦ (hX_law i).aemeasurable
  let π := P.map vec
  have hπ_prob : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff hvec_ae).mpr ‹_›
  have hπ_mc : TauCeti.Measure.IsMultiCoupling π F := ⟨fun i ↦ by
    dsimp only [π]
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hvec_ae]
    exact (hX_law i).map_eq⟩
  have hprod_meas : Measurable (fun x : Fin d → ℝ ↦ ∏ i : Fin d, x i) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ measurable_pi_apply i
  have hint_eq : (∫ x, ∏ i : Fin d, x i ∂π) = ∫ ω, ∏ i : Fin d, X i ω ∂P :=
    integral_map hvec_ae hprod_meas.aestronglyMeasurable
  have hI' : MemLp (blockProdFun I) 2 π :=
    (memLp_map_measure_iff (measurable_blockProdFun I).aestronglyMeasurable hvec_ae).mpr hI
  have hIc' : MemLp (blockProdFun Iᶜ) 2 π :=
    (memLp_map_measure_iff (measurable_blockProdFun Iᶜ).aestronglyMeasurable hvec_ae).mpr hIc
  have hlaw := isComonotoneLaw_blockProd_of_maximizes hπ_mc
    (fun π' h1 h2 h3 ↦ hint_eq.symm ▸ hmax π' h1 h2 h3) I hI' hIc'
  rw [isComonotone_def]
  have hmap_eq : (P.map fun ω ↦ (∏ i ∈ I, X i ω, ∏ i ∈ Iᶜ, X i ω)) =
      π.map fun x ↦ (blockProdFun I x, blockProdFun Iᶜ x) := by
    dsimp only [π]
    rw [AEMeasurable.map_map_of_aemeasurable
      ((measurable_blockProdFun I).prodMk (measurable_blockProdFun Iᶜ)).aemeasurable hvec_ae]
    rfl
  rwa [hmap_eq]

/-- **Lemma 3.3 (random-variable form, minimization)**: if `X : Fin d → Ω → ℝ` has marginals
`HasLaw (X i) (F i) P`, minimizes the expected product over all integrable probability
multi-couplings of `F`, and both block products `∏ i ∈ I, X i` and `∏ i ∈ Iᶜ, X i` lie in
`L²(P)`, then `∏ i ∈ I, X i` and `∏ i ∈ Iᶜ, X i` are countermonotone under `P`. -/
theorem isCountermonotone_blockProd_of_minimizes_expectedProduct {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {F : Fin d → Measure ℝ}
    {X : Fin d → Ω → ℝ} (hX_law : ∀ i, HasLaw (X i) (F i) P)
    (hmin : ∀ π' : Measure (Fin d → ℝ), IsProbabilityMeasure π' →
      TauCeti.Measure.IsMultiCoupling π' F →
      Integrable (fun x : Fin d → ℝ ↦ ∏ i : Fin d, x i) π' →
      (∫ ω, ∏ i : Fin d, X i ω ∂P) ≤ ∫ x, ∏ i : Fin d, x i ∂π')
    (I : Finset (Fin d))
    (hI : MemLp (fun ω ↦ ∏ i ∈ I, X i ω) 2 P)
    (hIc : MemLp (fun ω ↦ ∏ i ∈ Iᶜ, X i ω) 2 P) :
    IsCountermonotone P (fun ω ↦ ∏ i ∈ I, X i ω) (fun ω ↦ ∏ i ∈ Iᶜ, X i ω) := by
  let vec : Ω → (Fin d → ℝ) := fun ω i ↦ X i ω
  have hvec_ae : AEMeasurable vec P :=
    AEMeasurable.of_eval fun i ↦ (hX_law i).aemeasurable
  let π := P.map vec
  have hπ_prob : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff hvec_ae).mpr ‹_›
  have hπ_mc : TauCeti.Measure.IsMultiCoupling π F := ⟨fun i ↦ by
    dsimp only [π]
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hvec_ae]
    exact (hX_law i).map_eq⟩
  have hprod_meas : Measurable (fun x : Fin d → ℝ ↦ ∏ i : Fin d, x i) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ measurable_pi_apply i
  have hint_eq : (∫ x, ∏ i : Fin d, x i ∂π) = ∫ ω, ∏ i : Fin d, X i ω ∂P :=
    integral_map hvec_ae hprod_meas.aestronglyMeasurable
  have hI' : MemLp (blockProdFun I) 2 π :=
    (memLp_map_measure_iff (measurable_blockProdFun I).aestronglyMeasurable hvec_ae).mpr hI
  have hIc' : MemLp (blockProdFun Iᶜ) 2 π :=
    (memLp_map_measure_iff (measurable_blockProdFun Iᶜ).aestronglyMeasurable hvec_ae).mpr hIc
  have hlaw := isCountermonotoneLaw_blockProd_of_minimizes hπ_mc
    (fun π' h1 h2 h3 ↦ hint_eq.symm ▸ hmin π' h1 h2 h3) I hI' hIc'
  rw [isCountermonotone_def]
  have hmap_eq : (P.map fun ω ↦ (∏ i ∈ I, X i ω, ∏ i ∈ Iᶜ, X i ω)) =
      π.map fun x ↦ (blockProdFun I x, blockProdFun Iᶜ x) := by
    dsimp only [π]
    rw [AEMeasurable.map_map_of_aemeasurable
      ((measurable_blockProdFun I).prodMk (measurable_blockProdFun Iᶜ)).aemeasurable hvec_ae]
    rfl
  rwa [hmap_eq]

end Lemma33

/-! ### 4. Block Rearrangement Algorithm (Algorithm 3.1) -/

section BRA

/-- Row-wise block product vector `j ↦ ∏ i ∈ I, M j i` of an `n × d` matrix `M`. -/
def braBlockProd {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) (I : Finset (Fin d)) (j : Fin n) : ℝ :=
  ∏ i ∈ I, M j i

/-- Definitional unfolding of `Papers.arxiv_2303_17266.braBlockProd`. -/
theorem braBlockProd_def {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) (I : Finset (Fin d))
    (j : Fin n) : braBlockProd M I j = ∏ i ∈ I, M j i := (rfl)

/-- Empirical expected product `Λ = n⁻¹ * ∑ j, ∏ i, M j i` (Algorithm 3.1 Step 3.4). -/
def braObjective {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, ∏ i : Fin d, M j i

/-- Definitional unfolding of `Papers.arxiv_2303_17266.braObjective`. -/
theorem braObjective_def {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) :
    braObjective M = (n : ℝ)⁻¹ * ∑ j : Fin n, ∏ i : Fin d, M j i := (rfl)

/-- Discrete comonotonicity of two vectors `u, v : Fin n → ℝ`:
`(u j₁ - u j₂) * (v j₁ - v j₂) ≥ 0` for all pairs `(j₁, j₂)`. -/
def IsVecComonotone {n : ℕ} (u v : Fin n → ℝ) : Prop :=
  ∀ j₁ j₂ : Fin n, 0 ≤ (u j₁ - u j₂) * (v j₁ - v j₂)

/-- Definitional unfolding of `Papers.arxiv_2303_17266.IsVecComonotone`. -/
theorem isVecComonotone_def {n : ℕ} {u v : Fin n → ℝ} :
    IsVecComonotone u v ↔ ∀ j₁ j₂ : Fin n, 0 ≤ (u j₁ - u j₂) * (v j₁ - v j₂) := Iff.rfl

/-- Discrete antimonotonicity of two vectors `u, v : Fin n → ℝ`:
`(u j₁ - u j₂) * (v j₁ - v j₂) ≤ 0` for all pairs `(j₁, j₂)`. -/
def IsVecAntimonotone {n : ℕ} (u v : Fin n → ℝ) : Prop :=
  ∀ j₁ j₂ : Fin n, (u j₁ - u j₂) * (v j₁ - v j₂) ≤ 0

/-- Definitional unfolding of `Papers.arxiv_2303_17266.IsVecAntimonotone`. -/
theorem isVecAntimonotone_def {n : ℕ} {u v : Fin n → ℝ} :
    IsVecAntimonotone u v ↔ ∀ j₁ j₂ : Fin n, (u j₁ - u j₂) * (v j₁ - v j₂) ≤ 0 := Iff.rfl

private lemma isVecComonotone_iff_monovary {n : ℕ} {u v : Fin n → ℝ} :
    IsVecComonotone u v ↔ Monovary u v := by
  constructor
  · intro h j₁ j₂ hv
    have hmul := h j₁ j₂
    by_contra hlt
    push Not at hlt
    have hneg : (u j₁ - u j₂) * (v j₁ - v j₂) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (sub_neg.mpr hv)
    linarith
  · intro h j₁ j₂
    rcases lt_trichotomy (v j₁) (v j₂) with hlt | heq | hgt
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h hlt)) (sub_nonpos.mpr hlt.le)
    · rw [heq, sub_self, mul_zero]
    · exact mul_nonneg (sub_nonneg.mpr (h hgt)) (sub_nonneg.mpr hgt.le)

private lemma isVecAntimonotone_iff_antivary {n : ℕ} {u v : Fin n → ℝ} :
    IsVecAntimonotone u v ↔ Antivary u v := by
  constructor
  · intro h j₁ j₂ hv
    have hmul := h j₁ j₂
    by_contra hlt
    push Not at hlt
    have hpos : 0 < (u j₁ - u j₂) * (v j₁ - v j₂) :=
      mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr hv)
    linarith
  · intro h j₁ j₂
    rcases lt_trichotomy (v j₁) (v j₂) with hlt | heq | hgt
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h hlt)) (sub_nonpos.mpr hlt.le)
    · rw [heq, sub_self, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h hgt)) (sub_nonneg.mpr hgt.le)

/-- Row permutation of block `I` that rearranges `braBlockProd M I` in the same order as
`braBlockProd M Iᶜ` (maximization step of Algorithm 3.1). -/
def braRearrangePermMax {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) (I : Finset (Fin d)) :
    Equiv.Perm (Fin n) :=
  (Tuple.sort (braBlockProd M Iᶜ)).symm.trans (Tuple.sort (braBlockProd M I))

/-- Single maximization block-rearrangement step (Algorithm 3.1 Step 3.3 for problem `(M)`):
permutes the rows of columns in `I` by `braRearrangePermMax M I` and leaves columns outside `I`
unchanged. -/
def braStepMax {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) (I : Finset (Fin d)) :
    Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun j i ↦ if i ∈ I then M (braRearrangePermMax M I j) i else M j i

/-- Row permutation of block `I` that rearranges `braBlockProd M I` in the opposite order to
`braBlockProd M Iᶜ` (minimization step of Algorithm 3.1). -/
def braRearrangePermMin {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) (I : Finset (Fin d)) :
    Equiv.Perm (Fin n) :=
  (Tuple.sort (braBlockProd M Iᶜ)).symm.trans (Tuple.sortDesc (braBlockProd M I))

/-- Single minimization block-rearrangement step (Algorithm 3.1 Step 3.3 for problem `(m)`):
permutes the rows of columns in `I` by `braRearrangePermMin M I` and leaves columns outside `I`
unchanged. -/
def braStepMin {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) (I : Finset (Fin d)) :
    Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun j i ↦ if i ∈ I then M (braRearrangePermMin M I j) i else M j i

private lemma braBlockProd_braStepMax_I {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ)
    (I : Finset (Fin d)) :
    braBlockProd (braStepMax M I) I = braBlockProd M I ∘ braRearrangePermMax M I := by
  ext j
  simp only [braBlockProd_def, braStepMax, Matrix.of_apply, Function.comp_apply]
  exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]

private lemma braBlockProd_braStepMax_compl {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ)
    (I : Finset (Fin d)) :
    braBlockProd (braStepMax M I) Iᶜ = braBlockProd M Iᶜ := by
  ext j
  simp only [braBlockProd_def, braStepMax, Matrix.of_apply]
  exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi]

private lemma braBlockProd_braStepMin_I {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ)
    (I : Finset (Fin d)) :
    braBlockProd (braStepMin M I) I = braBlockProd M I ∘ braRearrangePermMin M I := by
  ext j
  simp only [braBlockProd_def, braStepMin, Matrix.of_apply, Function.comp_apply]
  exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]

private lemma braBlockProd_braStepMin_compl {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ)
    (I : Finset (Fin d)) :
    braBlockProd (braStepMin M I) Iᶜ = braBlockProd M Iᶜ := by
  ext j
  simp only [braBlockProd_def, braStepMin, Matrix.of_apply]
  exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi]

private lemma braObjective_eq_blockProd {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ)
    (I : Finset (Fin d)) :
    braObjective M = (n : ℝ)⁻¹ * ∑ j : Fin n, braBlockProd M I j * braBlockProd M Iᶜ j := by
  simp only [braObjective_def, braBlockProd_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]

/-- **Empirical marginal preservation (maximization step)**: every column of `braStepMax M I` is a
row permutation of the corresponding column of `M`. -/
theorem braStepMax_col_perm {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) (I : Finset (Fin d))
    (i : Fin d) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n, braStepMax M I j i = M (σ j) i := by
  by_cases hi : i ∈ I
  · exact ⟨braRearrangePermMax M I, fun j ↦ by simp [braStepMax, hi]⟩
  · exact ⟨Equiv.refl (Fin n), fun j ↦ by simp [braStepMax, hi]⟩

/-- **Empirical marginal preservation (minimization step)**: every column of `braStepMin M I` is a
row permutation of the corresponding column of `M`. -/
theorem braStepMin_col_perm {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) (I : Finset (Fin d))
    (i : Fin d) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n, braStepMin M I j i = M (σ j) i := by
  by_cases hi : i ∈ I
  · exact ⟨braRearrangePermMin M I, fun j ↦ by simp [braStepMin, hi]⟩
  · exact ⟨Equiv.refl (Fin n), fun j ↦ by simp [braStepMin, hi]⟩

/-- **Comonotonicity after one maximization BRA step**: `braBlockProd (braStepMax M I) I` and
`braBlockProd (braStepMax M I) Iᶜ` are comonotonic. -/
theorem isVecComonotone_braStepMax {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) (I : Finset (Fin d)) :
    IsVecComonotone (braBlockProd (braStepMax M I) I) (braBlockProd (braStepMax M I) Iᶜ) := by
  rw [braBlockProd_braStepMax_I, braBlockProd_braStepMax_compl, isVecComonotone_iff_monovary]
  intro j₁ j₂ hlt
  let τ := Tuple.sort (braBlockProd M Iᶜ)
  let σ := Tuple.sort (braBlockProd M I)
  have hmono_b : Monotone (braBlockProd M Iᶜ ∘ τ) := Tuple.monotone_sort _
  have hmono_a : Monotone (braBlockProd M I ∘ σ) := Tuple.monotone_sort _
  have hidx : τ.symm j₁ < τ.symm j₂ := by
    by_contra hge
    push Not at hge
    have hle := hmono_b hge
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hle
    exact hlt.not_ge hle
  have ha := hmono_a hidx.le
  simpa only [braRearrangePermMax, Equiv.trans_apply, Function.comp_apply] using ha

/-- **Antimonotonicity after one minimization BRA step**: `braBlockProd (braStepMin M I) I` and
`braBlockProd (braStepMin M I) Iᶜ` are antimonotonic. -/
theorem isVecAntimonotone_braStepMin {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ)
    (I : Finset (Fin d)) :
    IsVecAntimonotone (braBlockProd (braStepMin M I) I) (braBlockProd (braStepMin M I) Iᶜ) := by
  rw [braBlockProd_braStepMin_I, braBlockProd_braStepMin_compl, isVecAntimonotone_iff_antivary]
  intro j₁ j₂ hlt
  let τ := Tuple.sort (braBlockProd M Iᶜ)
  let σ := Tuple.sortDesc (braBlockProd M I)
  have hmono_b : Monotone (braBlockProd M Iᶜ ∘ τ) := Tuple.monotone_sort _
  have hanti_a : Antitone (braBlockProd M I ∘ σ) := Tuple.antitone_sortDesc _
  have hidx : τ.symm j₁ < τ.symm j₂ := by
    by_contra hge
    push Not at hge
    have hle := hmono_b hge
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hle
    exact hlt.not_ge hle
  have ha := hanti_a hidx.le
  simpa only [braRearrangePermMin, Equiv.trans_apply, Function.comp_apply] using ha

/-- **Monotonicity of the maximization BRA step**: `braObjective M ≤ braObjective (braStepMax M I)`.
-/
theorem braObjective_le_braStepMax {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) (I : Finset (Fin d)) :
    braObjective M ≤ braObjective (braStepMax M I) := by
  rw [braObjective_eq_blockProd M I, braObjective_eq_blockProd (braStepMax M I) I,
    braBlockProd_braStepMax_compl]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hmono : Monovary (braBlockProd (braStepMax M I) I) (braBlockProd M Iᶜ) := by
    rw [← braBlockProd_braStepMax_compl M I, ← isVecComonotone_iff_monovary]
    exact isVecComonotone_braStepMax M I
  have hrew : braBlockProd M I =
      braBlockProd (braStepMax M I) I ∘ (braRearrangePermMax M I).symm := by
    rw [braBlockProd_braStepMax_I, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  conv_lhs => rw [hrew]
  exact hmono.sum_comp_perm_mul_le_sum_mul

/-- **Monotonicity of the minimization BRA step**: `braObjective (braStepMin M I) ≤ braObjective M`.
-/
theorem braStepMin_le_braObjective {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) (I : Finset (Fin d)) :
    braObjective (braStepMin M I) ≤ braObjective M := by
  rw [braObjective_eq_blockProd (braStepMin M I) I, braObjective_eq_blockProd M I,
    braBlockProd_braStepMin_compl]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hanti : Antivary (braBlockProd (braStepMin M I) I) (braBlockProd M Iᶜ) := by
    rw [← braBlockProd_braStepMin_compl M I, ← isVecAntimonotone_iff_antivary]
    exact isVecAntimonotone_braStepMin M I
  have hrew : braBlockProd M I =
      braBlockProd (braStepMin M I) I ∘ (braRearrangePermMin M I).symm := by
    rw [braBlockProd_braStepMin_I, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  conv_rhs => rw [hrew]
  exact hanti.sum_mul_le_sum_comp_perm_mul

/-- **Discrete fixed-point characterization (maximization step)**: if `n ≥ 1` and a maximization
block step does not change `braObjective`, then `braBlockProd M I` and `braBlockProd M Iᶜ` are
already comonotonic (matching Algorithm 3.1 Step 4 and footnote 1). -/
theorem isVecComonotone_of_braObjective_eq_braStepMax {n d : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin d) ℝ) (I : Finset (Fin d))
    (heq : braObjective M = braObjective (braStepMax M I)) :
    IsVecComonotone (braBlockProd M I) (braBlockProd M Iᶜ) := by
  have hn_ne : ((n : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [braObjective_eq_blockProd M I, braObjective_eq_blockProd (braStepMax M I) I,
    braBlockProd_braStepMax_compl] at heq
  have hsum : ∑ j : Fin n, braBlockProd M I j * braBlockProd M Iᶜ j =
      ∑ j : Fin n, braBlockProd (braStepMax M I) I j * braBlockProd M Iᶜ j :=
    mul_left_cancel₀ hn_ne heq
  have hmono : Monovary (braBlockProd (braStepMax M I) I) (braBlockProd M Iᶜ) := by
    rw [← braBlockProd_braStepMax_compl M I, ← isVecComonotone_iff_monovary]
    exact isVecComonotone_braStepMax M I
  have hrew : braBlockProd M I =
      braBlockProd (braStepMax M I) I ∘ (braRearrangePermMax M I).symm := by
    rw [braBlockProd_braStepMax_I, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  rw [isVecComonotone_iff_monovary, hrew]
  rw [hrew] at hsum
  exact (hmono.sum_comp_perm_mul_eq_sum_mul_iff (σ := (braRearrangePermMax M I).symm)).mp hsum

/-- **Discrete fixed-point characterization (minimization step)**: if `n ≥ 1` and a minimization
block step does not change `braObjective`, then `braBlockProd M I` and `braBlockProd M Iᶜ` are
already antimonotonic (matching Algorithm 3.1 Step 4 and footnote 1). -/
theorem isVecAntimonotone_of_braObjective_eq_braStepMin {n d : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin d) ℝ) (I : Finset (Fin d))
    (heq : braObjective M = braObjective (braStepMin M I)) :
    IsVecAntimonotone (braBlockProd M I) (braBlockProd M Iᶜ) := by
  have hn_ne : ((n : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [braObjective_eq_blockProd M I, braObjective_eq_blockProd (braStepMin M I) I,
    braBlockProd_braStepMin_compl] at heq
  have hsum : ∑ j : Fin n, braBlockProd M I j * braBlockProd M Iᶜ j =
      ∑ j : Fin n, braBlockProd (braStepMin M I) I j * braBlockProd M Iᶜ j :=
    mul_left_cancel₀ hn_ne heq
  have hanti : Antivary (braBlockProd (braStepMin M I) I) (braBlockProd M Iᶜ) := by
    rw [← braBlockProd_braStepMin_compl M I, ← isVecAntimonotone_iff_antivary]
    exact isVecAntimonotone_braStepMin M I
  have hrew : braBlockProd M I =
      braBlockProd (braStepMin M I) I ∘ (braRearrangePermMin M I).symm := by
    rw [braBlockProd_braStepMin_I, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  rw [isVecAntimonotone_iff_antivary, hrew]
  rw [hrew] at hsum
  exact (hanti.sum_comp_perm_mul_eq_sum_mul_iff (σ := (braRearrangePermMin M I).symm)).mp hsum

end BRA

end Papers.arxiv_2303_17266

end

end
