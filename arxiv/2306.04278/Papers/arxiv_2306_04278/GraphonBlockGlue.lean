module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Kelvin Rivera-Lopez, "The
   permuton limit of random recursive separable permutations", arXiv:2306.04278,
   https://arxiv.org/abs/2306.04278. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04278.Defs
public import Papers.arxiv_2306_04278.IntensityFixedPoint

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Combinatorics.DenseGraphLimits.AEEqFun.Basic
import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.Basic
import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.Convergence
import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.HomDensity
import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Structural
import TauCeti.Combinatorics.DenseGraphLimits.Separation.Inverse
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Graphon Block Gluing and Homomorphism Density Expansion

This module constructs the block-gluing operator on graphons, `GraphonSpaceI`, and probability
distributions over `GraphonSpaceI`, together with the explicit polynomial homomorphism-density
expansion used in Proposition 1.13 (`prop:self_similarity_graphs`) of Valentin Féray and Kelvin
Rivera-Lopez, *The permuton limit of random recursive separable permutations* (`arXiv:2306.04278`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.04278».graphonBlockGlue`,
  `Papers.«arxiv-2306.04278».graphonBlockGlue_apply`:
  glues `W₁, W₂` on `[0, u]^2` and `(u, 1]^2` with off-diagonal entry `s ∈ [0, 1]`.
* `Papers.«arxiv-2306.04278».homDensity_graphonBlockGlue`,
  `Papers.«arxiv-2306.04278».homDensityOnSpace_graphonBlockGlueOnSpace`:
  exact homomorphism-density expansion over vertex subsets `A ⊆ Fin k`.
* `Papers.«arxiv-2306.04278».graphonBlockGlueOnSpace`,
  `Papers.«arxiv-2306.04278».continuous_graphonBlockGlueOnSpace`,
  `Papers.«arxiv-2306.04278».graphonBlockGlueLaw`:
  quotient lift, joint continuity, and distributional block-gluing operator on `GraphonSpaceI`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2306_04278

/-! ### 1. Graphon Block Gluing and Homomorphism Density Expansion -/

private def scaleLeft (u t : I) : I :=
  ⟨(u : ℝ) * (t : ℝ), mul_nonneg u.2.1 t.2.1,
    (mul_le_of_le_one_right u.2.1 t.2.2).trans u.2.2⟩

private def scaleRight (u t : I) : I :=
  ⟨(u : ℝ) + (1 - (u : ℝ)) * (t : ℝ),
    add_nonneg u.2.1 (mul_nonneg (sub_nonneg.mpr u.2.2) t.2.1),
    by nlinarith [u.2.2, t.2.2]⟩

private lemma measurable_scaleLeft (u : I) : Measurable (scaleLeft u) :=
  (Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _).measurable

private lemma measurable_scaleRight (u : I) : Measurable (scaleRight u) :=
  (Continuous.subtype_mk
    (continuous_const.add (continuous_const.mul continuous_subtype_val)) _).measurable

lemma scaleDivLeft_mem {u x : ℝ} (hu : 0 < u) (hx0 : 0 ≤ x) (hxu : x ≤ u) :
    x / u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hx0 hu.le, (div_le_one hu).mpr hxu⟩

lemma scaleDivRight_mem {u x : ℝ} (hux : u < x) (hx1 : x ≤ 1) :
    (x - u) / (1 - u) ∈ Set.Icc (0 : ℝ) 1 :=
  have hu1 : 0 < 1 - u := sub_pos.mpr (hux.trans_le hx1)
  ⟨div_nonneg (sub_nonneg.mpr hux.le) hu1.le, (div_le_one hu1).mpr (by linarith)⟩

private lemma measurable_graphonBlockGlue_fun (u s : unitInterval)
    (W₁ W₂ : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) :
    Measurable fun p : I × I ↦
      if hx : (p.1 : ℝ) ≤ (u : ℝ) then
        if hy : (p.2 : ℝ) ≤ (u : ℝ) then
          if hu : 0 < (u : ℝ) then
            W₁ ⟨(p.1 : ℝ) / (u : ℝ), scaleDivLeft_mem hu p.1.2.1 hx⟩
               ⟨(p.2 : ℝ) / (u : ℝ), scaleDivLeft_mem hu p.2.2.1 hy⟩
          else (s : ℝ)
        else (s : ℝ)
      else
        if hy : (p.2 : ℝ) ≤ (u : ℝ) then (s : ℝ)
        else
          W₂ ⟨((p.1 : ℝ) - (u : ℝ)) / (1 - (u : ℝ)), scaleDivRight_mem (not_le.mp hx) p.1.2.2⟩
             ⟨((p.2 : ℝ) - (u : ℝ)) / (1 - (u : ℝ)), scaleDivRight_mem (not_le.mp hy) p.2.2.2⟩ := by
  let pL : I × I → I × I := fun p ↦
    (Set.projIcc (0 : ℝ) 1 zero_le_one ((p.1 : ℝ) / (u : ℝ)),
     Set.projIcc (0 : ℝ) 1 zero_le_one ((p.2 : ℝ) / (u : ℝ)))
  let pR : I × I → I × I := fun p ↦
    (Set.projIcc (0 : ℝ) 1 zero_le_one (((p.1 : ℝ) - (u : ℝ)) / (1 - (u : ℝ))),
     Set.projIcc (0 : ℝ) 1 zero_le_one (((p.2 : ℝ) - (u : ℝ)) / (1 - (u : ℝ))))
  have hpL : Measurable pL :=
    (continuous_projIcc.measurable.comp ((continuous_subtype_val.measurable.comp
      measurable_fst).div_const _)).prodMk
    (continuous_projIcc.measurable.comp ((continuous_subtype_val.measurable.comp
      measurable_snd).div_const _))
  have hpR : Measurable pR :=
    (continuous_projIcc.measurable.comp (((continuous_subtype_val.measurable.comp
      measurable_fst).sub measurable_const).div_const _)).prodMk
    (continuous_projIcc.measurable.comp (((continuous_subtype_val.measurable.comp
      measurable_snd).sub measurable_const).div_const _))
  have hL_eq : ∀ {x y : I} (hx : (x : ℝ) ≤ (u : ℝ)) (hy : (y : ℝ) ≤ (u : ℝ))
      (hu : 0 < (u : ℝ)),
      W₁ ⟨(x : ℝ) / (u : ℝ), scaleDivLeft_mem hu x.2.1 hx⟩
         ⟨(y : ℝ) / (u : ℝ), scaleDivLeft_mem hu y.2.1 hy⟩ =
      Function.uncurry W₁ (pL (x, y)) := fun {x y} hx hy hu ↦ by
    dsimp only [Function.uncurry_def, pL]
    exact congrArg₂ W₁
      (Set.projIcc_of_mem zero_le_one (scaleDivLeft_mem hu x.2.1 hx)).symm
      (Set.projIcc_of_mem zero_le_one (scaleDivLeft_mem hu y.2.1 hy)).symm
  have hR_eq : ∀ {x y : I} (hx : ¬ (x : ℝ) ≤ (u : ℝ)) (hy : ¬ (y : ℝ) ≤ (u : ℝ)),
      W₂ ⟨((x : ℝ) - (u : ℝ)) / (1 - (u : ℝ)), scaleDivRight_mem (not_le.mp hx) x.2.2⟩
         ⟨((y : ℝ) - (u : ℝ)) / (1 - (u : ℝ)), scaleDivRight_mem (not_le.mp hy) y.2.2⟩ =
      Function.uncurry W₂ (pR (x, y)) := fun {x y} hx hy ↦ by
    dsimp only [Function.uncurry_def, pR]
    exact congrArg₂ W₂
      (Set.projIcc_of_mem zero_le_one (scaleDivRight_mem (not_le.mp hx) x.2.2)).symm
      (Set.projIcc_of_mem zero_le_one (scaleDivRight_mem (not_le.mp hy) y.2.2)).symm
  have hfun : (fun p : I × I ↦
      if hx : (p.1 : ℝ) ≤ (u : ℝ) then
        if hy : (p.2 : ℝ) ≤ (u : ℝ) then
          if hu : 0 < (u : ℝ) then
            W₁ ⟨(p.1 : ℝ) / (u : ℝ), scaleDivLeft_mem hu p.1.2.1 hx⟩
               ⟨(p.2 : ℝ) / (u : ℝ), scaleDivLeft_mem hu p.2.2.1 hy⟩
          else (s : ℝ)
        else (s : ℝ)
      else
        if hy : (p.2 : ℝ) ≤ (u : ℝ) then (s : ℝ)
        else
          W₂ ⟨((p.1 : ℝ) - (u : ℝ)) / (1 - (u : ℝ)),
                scaleDivRight_mem (not_le.mp hx) p.1.2.2⟩
             ⟨((p.2 : ℝ) - (u : ℝ)) / (1 - (u : ℝ)),
                scaleDivRight_mem (not_le.mp hy) p.2.2.2⟩) =
      fun p : I × I ↦
        if (p.1 : ℝ) ≤ (u : ℝ) ∧ (p.2 : ℝ) ≤ (u : ℝ) ∧ 0 < (u : ℝ) then
          Function.uncurry W₁ (pL p)
        else if ¬ (p.1 : ℝ) ≤ (u : ℝ) ∧ ¬ (p.2 : ℝ) ≤ (u : ℝ) then
          Function.uncurry W₂ (pR p)
        else (s : ℝ) := by
    ext ⟨x, y⟩
    by_cases hx : (x : ℝ) ≤ (u : ℝ) <;> by_cases hy : (y : ℝ) ≤ (u : ℝ) <;>
      by_cases hu : 0 < (u : ℝ) <;> simp [hx, hy, hu, hL_eq, hR_eq]
  rw [hfun]
  have hm0 : MeasurableSet {p : I × I | 0 < (u : ℝ)} := by
    by_cases hu : 0 < (u : ℝ) <;> simp [hu]
  have hm1 : MeasurableSet
      {p : I × I | (p.1 : ℝ) ≤ (u : ℝ) ∧ (p.2 : ℝ) ≤ (u : ℝ) ∧ 0 < (u : ℝ)} :=
    (measurableSet_le (continuous_subtype_val.measurable.comp measurable_fst)
      measurable_const).inter
      ((measurableSet_le (continuous_subtype_val.measurable.comp measurable_snd)
        measurable_const).inter hm0)
  have hm2 : MeasurableSet {p : I × I | ¬ (p.1 : ℝ) ≤ (u : ℝ) ∧ ¬ (p.2 : ℝ) ≤ (u : ℝ)} :=
    (measurableSet_le (continuous_subtype_val.measurable.comp measurable_fst)
      measurable_const).compl.inter
      (measurableSet_le (continuous_subtype_val.measurable.comp measurable_snd)
        measurable_const).compl
  exact Measurable.ite hm1 (W₁.meas'.comp hpL)
    (Measurable.ite hm2 (W₂.meas'.comp hpR) measurable_const)

/-- Block-glued graphon `W₁ ⊗_{(u, s)} W₂` on `(I, volume)`: equals `W₁(x/u, y/u)` for
`x, y ≤ u` (when `0 < u`), `W₂((x - u)/(1 - u), (y - u)/(1 - u))` for `x, y > u`, and `s`
on the off-diagonal blocks `(x ≤ u < y)` or `(y ≤ u < x)`. -/
def graphonBlockGlue (u s : unitInterval)
    (W₁ W₂ : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) :
    TauCeti.DenseGraphLimits.Graphon I (volume : Measure I) where
  toFun x y :=
    if hx : (x : ℝ) ≤ (u : ℝ) then
      if hy : (y : ℝ) ≤ (u : ℝ) then
        if hu : 0 < (u : ℝ) then
          W₁ ⟨(x : ℝ) / (u : ℝ), scaleDivLeft_mem hu x.2.1 hx⟩
             ⟨(y : ℝ) / (u : ℝ), scaleDivLeft_mem hu y.2.1 hy⟩
        else (s : ℝ)
      else (s : ℝ)
    else
      if hy : (y : ℝ) ≤ (u : ℝ) then (s : ℝ)
      else
        W₂ ⟨((x : ℝ) - (u : ℝ)) / (1 - (u : ℝ)), scaleDivRight_mem (not_le.mp hx) x.2.2⟩
           ⟨((y : ℝ) - (u : ℝ)) / (1 - (u : ℝ)), scaleDivRight_mem (not_le.mp hy) y.2.2⟩
  symm' x y := by
    by_cases hx : (x : ℝ) ≤ (u : ℝ) <;> by_cases hy : (y : ℝ) ≤ (u : ℝ)
    · simp only [hx, hy, ↓reduceDIte]
      split_ifs with hu
      · exact W₁.symm _ _
      · rfl
    · simp only [hx, hy, ↓reduceDIte]
    · simp only [hx, hy, ↓reduceDIte]
    · simp only [hx, hy, ↓reduceDIte]
      exact W₂.symm _ _
  meas' := measurable_graphonBlockGlue_fun u s W₁ W₂
  bdd' := ⟨1, fun x y ↦ by
    split_ifs <;>
      first
      | exact (Real.norm_of_nonneg (W₁.nonneg _ _)).trans_le (W₁.le_one _ _)
      | exact (Real.norm_of_nonneg (W₂.nonneg _ _)).trans_le (W₂.le_one _ _)
      | exact (Real.norm_of_nonneg s.2.1).trans_le s.2.2⟩
  mem01' x y := by
    split_ifs <;> first | exact W₁.mem01' _ _ | exact W₂.mem01' _ _ | exact s.2

@[simp]
theorem graphonBlockGlue_apply (u s : unitInterval)
    (W₁ W₂ : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) (x y : I) :
    graphonBlockGlue u s W₁ W₂ x y =
      if hx : (x : ℝ) ≤ (u : ℝ) then
        if hy : (y : ℝ) ≤ (u : ℝ) then
          if hu : 0 < (u : ℝ) then
            W₁ ⟨(x : ℝ) / (u : ℝ), scaleDivLeft_mem hu x.2.1 hx⟩
               ⟨(y : ℝ) / (u : ℝ), scaleDivLeft_mem hu y.2.1 hy⟩
          else (s : ℝ)
        else (s : ℝ)
      else
        if hy : (y : ℝ) ≤ (u : ℝ) then (s : ℝ)
        else
          W₂ ⟨((x : ℝ) - (u : ℝ)) / (1 - (u : ℝ)), scaleDivRight_mem (not_le.mp hx) x.2.2⟩
             ⟨((y : ℝ) - (u : ℝ)) / (1 - (u : ℝ)), scaleDivRight_mem (not_le.mp hy) y.2.2⟩ := by
  rfl

private lemma volume_eq_smul_map_scale (u : unitInterval) :
    ENNReal.ofReal (u : ℝ) • (volume : Measure I).map (scaleLeft u) +
      ENNReal.ofReal (1 - (u : ℝ)) • (volume : Measure I).map (scaleRight u) =
      (volume : Measure I) := by
  apply unitInterval.measurableEmbedding_coe.map_injective
  rw [Measure.map_add _ _ continuous_subtype_val.measurable,
    Measure.map_smul _ continuous_subtype_val.aemeasurable,
    Measure.map_smul _ continuous_subtype_val.aemeasurable,
    Measure.map_map continuous_subtype_val.measurable (measurable_scaleLeft u),
    Measure.map_map continuous_subtype_val.measurable (measurable_scaleRight u),
    show (Subtype.val ∘ scaleLeft u) = (fun x : ℝ ↦ (u : ℝ) * x) ∘ Subtype.val from rfl,
    show (Subtype.val ∘ scaleRight u) =
      (fun x : ℝ ↦ (u : ℝ) + (1 - (u : ℝ)) * x) ∘ Subtype.val from rfl,
    ← Measure.map_map (by fun_prop : Measurable fun x : ℝ ↦ (u : ℝ) * x)
      continuous_subtype_val.measurable,
    ← Measure.map_map (by fun_prop : Measurable fun x : ℝ ↦ (u : ℝ) + (1 - (u : ℝ)) * x)
      continuous_subtype_val.measurable,
    unitInterval.measurePreserving_coe.map_eq, ← unitUniformMeasure_def]
  exact unitUniformMeasure_split u

private def blockMap {k : ℕ} (u : unitInterval) (A : Finset (Fin k))
    (y : Fin k → I) (i : Fin k) : I :=
  if i ∈ A then scaleLeft u (y i) else scaleRight u (y i)

private lemma measurable_blockMap {k : ℕ} (u : unitInterval) (A : Finset (Fin k)) :
    Measurable (blockMap u A) :=
  measurable_pi_iff.mpr fun i ↦ by
    dsimp only [blockMap]
    split_ifs
    · exact (measurable_scaleLeft u).comp (measurable_pi_apply i)
    · exact (measurable_scaleRight u).comp (measurable_pi_apply i)

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, m i) t = ∑ i ∈ s, m i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma measure_pi_volume_eq_sum_block (k : ℕ) (u : unitInterval) :
    (Measure.pi fun _ : Fin k ↦ (volume : Measure I)) =
      ∑ A : Finset (Fin k),
        ENNReal.ofReal ((u : ℝ) ^ A.card * (1 - (u : ℝ)) ^ (k - A.card)) •
          ((Measure.pi fun _ : Fin k ↦ (volume : Measure I)).map (blockMap u A)) := by
  refine Measure.ext_pi fun s hs ↦ ?_
  have hpi_map : ∀ A : Finset (Fin k),
      (Measure.pi fun _ : Fin k ↦ (volume : Measure I)).map (blockMap u A) =
        Measure.pi fun i : Fin k ↦
          (volume : Measure I).map (if i ∈ A then scaleLeft u else scaleRight u) := fun A ↦ by
    have heq : blockMap u A = fun (y : Fin k → I) (i : Fin k) ↦
        (if i ∈ A then scaleLeft u else scaleRight u) (y i) := funext fun y ↦ funext fun i ↦ by
      dsimp only [blockMap]; split_ifs <;> rfl
    rw [heq]
    exact Measure.pi_map_pi fun i ↦ by
      split_ifs <;> [exact (measurable_scaleLeft u).aemeasurable;
        exact (measurable_scaleRight u).aemeasurable]
  let μL : Measure I := (volume : Measure I).map (scaleLeft u)
  let μR : Measure I := (volume : Measure I).map (scaleRight u)
  rw [Measure.pi_pi]
  have hprod : (∏ i : Fin k, (volume : Measure I) (s i)) =
      ∏ i ∈ (Finset.univ : Finset (Fin k)),
        (ENNReal.ofReal (u : ℝ) * μL (s i) + ENNReal.ofReal (1 - (u : ℝ)) * μR (s i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [← volume_eq_smul_map_scale u]
    simp [μL, μR, smul_apply]
  rw [hprod, Finset.prod_add, Finset.powerset_univ]
  symm
  rw [finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp only [smul_apply, smul_eq_mul]
  rw [hpi_map A, Measure.pi_pi]
  have hcard : k - A.card = (Finset.univ \ A).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hpow : ENNReal.ofReal ((u : ℝ) ^ A.card * (1 - (u : ℝ)) ^ (k - A.card)) =
      ENNReal.ofReal (u : ℝ) ^ A.card * ENNReal.ofReal (1 - (u : ℝ)) ^ (Finset.univ \ A).card := by
    rw [hcard, ENNReal.ofReal_mul (pow_nonneg u.2.1 _),
      ENNReal.ofReal_pow u.2.1, ENNReal.ofReal_pow (unitInterval.one_sub_nonneg u)]
  have hL : (∏ i ∈ A, ENNReal.ofReal (u : ℝ) * μL (s i)) =
      ENNReal.ofReal (u : ℝ) ^ A.card * ∏ i ∈ A, μL (s i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hR : (∏ i ∈ Finset.univ \ A, ENNReal.ofReal (1 - (u : ℝ)) * μR (s i)) =
      ENNReal.ofReal (1 - (u : ℝ)) ^ (Finset.univ \ A).card *
        ∏ i ∈ Finset.univ \ A, μR (s i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hsplit : (∏ i : Fin k,
        ((volume : Measure I).map (if i ∈ A then scaleLeft u else scaleRight u)) (s i)) =
      (∏ i ∈ A, μL (s i)) * ∏ i ∈ Finset.univ \ A, μR (s i) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ A), mul_comm]
    refine congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i hi ↦ by simp [hi, μL])
      (Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2, μR])
  rw [hpow, hsplit, hL, hR]; ring

private lemma integrable_and_integral_finset_sum_measure {α : Type*} [MeasurableSpace α]
    {ι : Type*} (s : Finset ι) (μ : ι → Measure α) {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) ∧ ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a t ha ih =>
    obtain ⟨ht_int, ht_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a t)
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_insert ha]; exact ha_int.add_measure ht_int
    · rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure ha_int ht_int, ht_eq]

/-- Edges of `F : SimpleGraph (Fin k)` crossing between `A` and `Aᶜ`. -/
def crossEdges {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (A : Finset (Fin k)) : Finset (Sym2 (Fin k)) :=
  F.edgeFinset.filter fun e ↦ (∃ i ∈ e, i ∈ A) ∧ (∃ j ∈ e, j ∉ A)

@[simp]
lemma crossEdges_empty {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] :
    crossEdges F ∅ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  rintro e he
  obtain ⟨_, ⟨i, _, hi⟩, _⟩ := Finset.mem_filter.mp he
  exact absurd hi (by simp)

@[simp]
lemma crossEdges_univ {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] :
    crossEdges F Finset.univ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  rintro e he
  obtain ⟨_, _, ⟨j, _, hj⟩⟩ := Finset.mem_filter.mp he
  exact absurd (Finset.mem_univ j) hj

private def leftEdges {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (A : Finset (Fin k)) : Finset (Sym2 (Fin k)) :=
  F.edgeFinset.filter fun e ↦ ∀ i ∈ e, i ∈ A

private def rightEdges {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (A : Finset (Fin k)) : Finset (Sym2 (Fin k)) :=
  F.edgeFinset.filter fun e ↦ ∀ i ∈ e, i ∉ A

private lemma edgeFinset_partition {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (A : Finset (Fin k)) :
    leftEdges F A ∪ rightEdges F A ∪ crossEdges F A = F.edgeFinset ∧
    Disjoint (leftEdges F A) (rightEdges F A) ∧
    Disjoint (leftEdges F A ∪ rightEdges F A) (crossEdges F A) := by
  refine ⟨?_, ?_, ?_⟩
  · ext e; simp only [Finset.mem_union, leftEdges, rightEdges, crossEdges, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hL : ∀ i ∈ e, i ∈ A
      · exact Or.inl (Or.inl ⟨h, hL⟩)
      · by_cases hR : ∀ i ∈ e, i ∉ A
        · exact Or.inl (Or.inr ⟨h, hR⟩)
        · push Not at hL hR; exact Or.inr ⟨h, hR, hL⟩
  · rw [Finset.disjoint_left]
    intro e hL hR
    induction e using Sym2.ind with | _ i j =>
      exact (Finset.mem_filter.mp hR).2 i (by simp) ((Finset.mem_filter.mp hL).2 i (by simp))
  · rw [Finset.disjoint_left]
    rintro e he hX
    obtain ⟨_, ⟨i, hi, hiA⟩, ⟨j, hj, hjA⟩⟩ := Finset.mem_filter.mp hX
    rcases Finset.mem_union.mp he with hL | hR
    · exact hjA ((Finset.mem_filter.mp hL).2 j hj)
    · exact (Finset.mem_filter.mp hR).2 i hi hiA

private lemma prod_leftEdges_eq {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (A : Finset (Fin k)) (W₁ : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I))
    (y : Fin k → I) (f : Sym2 (Fin k) → ℝ)
    (hf : ∀ e ∈ leftEdges F A, ∀ i ∈ e, ∀ j ∈ e, e = s(i, j) →
      f e = W₁ (y i) (y j)) :
    (∏ e ∈ leftEdges F A, f e) =
      ∏ e ∈ (F.induce (A : Set (Fin k))).edgeFinset,
        TauCeti.DenseGraphLimits.edgeFactor W₁ (fun a : {i : Fin k // i ∈ A} ↦ y a.1) e := by
  refine Finset.prod_bij (fun e he ↦ Sym2.map (fun a : {i : Fin k // i ∈ A} ↦ a.1) e)
    ?_ ?_ ?_ ?_ |>.symm
  · intro e he
    induction e using Sym2.ind with | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he
      exact Finset.mem_filter.mpr ⟨F.mem_edgeFinset.mpr he, fun i hi ↦ by
        change i ∈ s(a.1, b.1) at hi; rw [Sym2.mem_iff] at hi
        rcases hi with rfl | rfl <;> exact Subtype.coe_prop _⟩
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective Subtype.val_injective heq
  · intro e he
    induction e using Sym2.ind with | _ i j =>
      obtain ⟨heF, hall⟩ := Finset.mem_filter.mp he
      have hi : i ∈ A := hall i (by simp)
      have hj : j ∈ A := hall j (by simp)
      refine ⟨s(⟨i, hi⟩, ⟨j, hj⟩), ?_, by simp⟩
      simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
        using F.mem_edgeFinset.mp heF
  · intro e he
    induction e using Sym2.ind with | _ a b =>
      rw [TauCeti.DenseGraphLimits.edgeFactor_mk]
      have hmem : s(a.1, b.1) ∈ leftEdges F A := by
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.induce_adj] at he
        exact Finset.mem_filter.mpr ⟨F.mem_edgeFinset.mpr he, fun i hi ↦ by
          simp only [Sym2.mem_iff] at hi
          rcases hi with rfl | rfl <;> exact Subtype.coe_prop _⟩
      exact (hf s(a.1, b.1) hmem a.1 (by simp) b.1 (by simp) rfl).symm

private lemma prod_rightEdges_eq {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (A : Finset (Fin k)) (W₂ : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I))
    (y : Fin k → I) (f : Sym2 (Fin k) → ℝ)
    (hf : ∀ e ∈ rightEdges F A, ∀ i ∈ e, ∀ j ∈ e, e = s(i, j) →
      f e = W₂ (y i) (y j)) :
    (∏ e ∈ rightEdges F A, f e) =
      ∏ e ∈ (F.induce (A : Set (Fin k))ᶜ).edgeFinset,
        TauCeti.DenseGraphLimits.edgeFactor W₂ (fun b : {i : Fin k // i ∉ A} ↦ y b.1) e := by
  refine Finset.prod_bij (fun e he ↦ Sym2.map (fun b : {i : Fin k // i ∉ A} ↦ b.1) e)
    ?_ ?_ ?_ ?_ |>.symm
  · intro e he
    induction e using Sym2.ind with | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he
      exact Finset.mem_filter.mpr ⟨F.mem_edgeFinset.mpr he, fun i hi ↦ by
        change i ∈ s(a.1, b.1) at hi; rw [Sym2.mem_iff] at hi
        rcases hi with rfl | rfl
        · exact a.2
        · exact b.2⟩
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective Subtype.val_injective heq
  · intro e he
    induction e using Sym2.ind with | _ i j =>
      obtain ⟨heF, hall⟩ := Finset.mem_filter.mp he
      have hi : i ∉ A := hall i (by simp)
      have hj : j ∉ A := hall j (by simp)
      refine ⟨s(⟨i, hi⟩, ⟨j, hj⟩), ?_, by simp⟩
      simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
        using F.mem_edgeFinset.mp heF
  · intro e he
    induction e using Sym2.ind with | _ a b =>
      rw [TauCeti.DenseGraphLimits.edgeFactor_mk]
      have hmem : s(a.1, b.1) ∈ rightEdges F A := by
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.induce_adj] at he
        exact Finset.mem_filter.mpr ⟨F.mem_edgeFinset.mpr he, fun i hi ↦ by
          simp only [Sym2.mem_iff] at hi
          rcases hi with rfl | rfl
          · exact a.2
          · exact b.2⟩
      exact (hf s(a.1, b.1) hmem a.1 (by simp) b.1 (by simp) rfl).symm

/-- Homomorphism density expansion for `graphonBlockGlue`: for every finite simple graph `F` on
`Fin k`, `homDensity F (graphonBlockGlue u s W₁ W₂)` is a polynomial in `(u : ℝ)`, `(s : ℝ)`,
and the induced subgraph homomorphism densities of `W₁` and `W₂`. -/
theorem homDensity_graphonBlockGlue {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (u s : unitInterval) (W₁ W₂ : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) :
    TauCeti.DenseGraphLimits.homDensity F (graphonBlockGlue u s W₁ W₂) =
      ∑ A : Finset (Fin k),
        (u : ℝ) ^ A.card * (1 - (u : ℝ)) ^ (k - A.card) * (s : ℝ) ^ (crossEdges F A).card *
          TauCeti.DenseGraphLimits.homDensity (F.induce (A : Set (Fin k))) W₁ *
          TauCeti.DenseGraphLimits.homDensity (F.induce (A : Set (Fin k))ᶜ) W₂ := by
  classical
  by_cases hu0 : (u : ℝ) = 0
  · have huI : u = 0 := Subtype.ext hu0
    subst huI
    have hae : ∀ᵐ p : I × I ∂((volume : Measure I).prod (volume : Measure I)),
        graphonBlockGlue 0 s W₁ W₂ p.1 p.2 = W₂ p.1 p.2 := by
      have hp1 : ∀ᵐ p : I × I ∂((volume : Measure I).prod (volume : Measure I)),
          (p.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_fst.ae ae_mem_Ioo_unitInterval
      have hp2 : ∀ᵐ p : I × I ∂((volume : Measure I).prod (volume : Measure I)),
          (p.2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_snd.ae ae_mem_Ioo_unitInterval
      filter_upwards [hp1, hp2] with ⟨x, y⟩ hx hy
      rw [graphonBlockGlue_apply]
      have hx0 : ¬ (x : ℝ) ≤ (0 : unitInterval) := not_le.mpr hx.1
      have hy0 : ¬ (y : ℝ) ≤ (0 : unitInterval) := not_le.mpr hy.1
      simp only [hx0, hy0, ↓reduceDIte]
      exact congrArg₂ W₂ (Subtype.ext (by simp)) (Subtype.ext (by simp))
    rw [TauCeti.DenseGraphLimits.homDensity_congr_ae F hae,
      Finset.sum_eq_single (∅ : Finset (Fin k))]
    · have hEmpty : IsEmpty {i : Fin k // i ∈ ((∅ : Finset (Fin k)) : Set (Fin k))} :=
        ⟨fun x ↦ absurd x.2 (by simp)⟩
      have he1 : TauCeti.DenseGraphLimits.homDensity
            (F.induce ((∅ : Finset (Fin k)) : Set (Fin k))) W₁ = 1 := by
        let iso : (⊥ : SimpleGraph Empty) ≃g F.induce ((∅ : Finset (Fin k)) : Set (Fin k)) :=
          { toEquiv := Equiv.equivOfIsEmpty _ _, map_rel_iff' := fun {a} ↦ isEmptyElim a }
        exact (TauCeti.DenseGraphLimits.homDensity_eq_of_iso iso W₁).trans
          (TauCeti.DenseGraphLimits.homDensity_bot W₁)
      have he2 : TauCeti.DenseGraphLimits.homDensity
            (F.induce ((∅ : Finset (Fin k)) : Set (Fin k))ᶜ) W₂ =
          TauCeti.DenseGraphLimits.homDensity F W₂ := by
        let e : {i : Fin k // i ∉ (∅ : Finset (Fin k))} ≃ Fin k :=
          { toFun := Subtype.val, invFun := fun i ↦ ⟨i, by simp⟩,
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        exact (TauCeti.DenseGraphLimits.homDensity_eq_of_iso
          { toEquiv := e, map_rel_iff' := Iff.rfl } W₂).symm
      simp [he1, he2]
    · intro A _ hA
      have hpos : A.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
      simp [zero_pow hpos]
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hu1 : (u : ℝ) = 1
    · have huI : u = 1 := Subtype.ext hu1
      subst huI
      have hcongr : ∀ x y : I, graphonBlockGlue 1 s W₁ W₂ x y = W₁ x y := fun x y ↦ by
        rw [graphonBlockGlue_apply]
        simp only [show ((1 : unitInterval) : ℝ) = 1 from rfl, x.2.2, y.2.2, ↓reduceDIte,
          zero_lt_one]
        exact congrArg₂ W₁ (Subtype.ext (by simp)) (Subtype.ext (by simp))
      rw [TauCeti.DenseGraphLimits.homDensity_congr_ae F (Eventually.of_forall fun p ↦
          hcongr p.1 p.2), Finset.sum_eq_single (Finset.univ : Finset (Fin k))]
      · have he1 : TauCeti.DenseGraphLimits.homDensity
              (F.induce ((Finset.univ : Finset (Fin k)) : Set (Fin k))) W₁ =
            TauCeti.DenseGraphLimits.homDensity F W₁ := by
          let e : {i : Fin k // i ∈ (Finset.univ : Finset (Fin k))} ≃ Fin k :=
            { toFun := Subtype.val, invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩,
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
          exact (TauCeti.DenseGraphLimits.homDensity_eq_of_iso
            { toEquiv := e, map_rel_iff' := Iff.rfl } W₁).symm
        have he2 : TauCeti.DenseGraphLimits.homDensity
              (F.induce ((Finset.univ : Finset (Fin k)) : Set (Fin k))ᶜ) W₂ = 1 := by
          have hEmpty : IsEmpty {i : Fin k // i ∉ (Finset.univ : Finset (Fin k))} :=
            ⟨fun x ↦ absurd (Finset.mem_univ x.1) x.2⟩
          let iso : (⊥ : SimpleGraph Empty) ≃g
              F.induce ((Finset.univ : Finset (Fin k)) : Set (Fin k))ᶜ :=
            { toEquiv := Equiv.equivOfIsEmpty _ _, map_rel_iff' := fun {a} ↦ isEmptyElim a }
          exact (TauCeti.DenseGraphLimits.homDensity_eq_of_iso iso W₂).trans
            (TauCeti.DenseGraphLimits.homDensity_bot W₂)
        simp [he1, he2]
      · intro A _ hA
        have hlt : A.card < k := by
          simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hA)
        have hpos : k - A.card ≠ 0 := by omega
        simp [zero_pow hpos]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hu_pos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu0)
      have hu_lt : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 hu1
      have hu1_pos : 0 < 1 - (u : ℝ) := sub_pos.mpr hu_lt
      have hm_prod : Measurable fun x : Fin k → I ↦
          ∏ e ∈ F.edgeFinset,
            TauCeti.DenseGraphLimits.edgeFactor (graphonBlockGlue u s W₁ W₂) x e :=
        TauCeti.DenseGraphLimits.measurable_prod_edgeFactor F.edgeFinset
          (fun _ ↦ graphonBlockGlue u s W₁ W₂)
      rw [TauCeti.DenseGraphLimits.homDensity_def, measure_pi_volume_eq_sum_block k u,
        (integrable_and_integral_finset_sum_measure Finset.univ _ (fun A _ ↦ by
          have : IsProbabilityMeasure
              ((Measure.pi fun _ : Fin k ↦ (volume : Measure I)).map (blockMap u A)) :=
            (Measure.isProbabilityMeasure_map_iff (measurable_blockMap u A).aemeasurable).mpr
              inferInstance
          refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
          exact Integrable.of_bound hm_prod.aestronglyMeasurable 1
            (Eventually.of_forall fun x ↦ by
              rw [Real.norm_of_nonneg
                (TauCeti.DenseGraphLimits.homDensity_integrand_nonneg F _ x)]
              exact TauCeti.DenseGraphLimits.homDensity_integrand_le_one F _ x))).2]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_ofReal
          (mul_nonneg (pow_nonneg u.2.1 _) (pow_nonneg (sub_nonneg.mpr u.2.2) _)),
        integral_map (measurable_blockMap u A).aemeasurable hm_prod.aestronglyMeasurable,
        mul_assoc (_ ^ A.card * _), mul_assoc (_ ^ A.card * _),
        mul_assoc (_ ^ (crossEdges F A).card)]
      congr 1
      let μk := Measure.pi fun _ : Fin k ↦ (volume : Measure I)
      have hae_y : ∀ᵐ y ∂μk, ∀ i : Fin k, (y i : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
        ae_all_iff.mpr fun i ↦ (measurePreserving_eval (fun _ : Fin k ↦ (volume : Measure I))
          i).quasiMeasurePreserving.ae ae_mem_Ioo_unitInterval
      have hae_prod : (fun y : Fin k → I ↦ ∏ e ∈ F.edgeFinset,
            TauCeti.DenseGraphLimits.edgeFactor (graphonBlockGlue u s W₁ W₂)
              (blockMap u A y) e) =ᵐ[μk]
          fun y ↦ (s : ℝ) ^ (crossEdges F A).card *
            ((∏ e ∈ (F.induce (A : Set (Fin k))).edgeFinset,
              TauCeti.DenseGraphLimits.edgeFactor W₁
                (fun a : {i : Fin k // i ∈ A} ↦ y a.1) e) *
            (∏ e ∈ (F.induce (A : Set (Fin k))ᶜ).edgeFinset,
              TauCeti.DenseGraphLimits.edgeFactor W₂
                (fun b : {i : Fin k // i ∉ A} ↦ y b.1) e)) := by
        filter_upwards [hae_y] with y hy
        obtain ⟨hpart, hdisjLR, hdisjLRX⟩ := edgeFinset_partition F A
        rw [← hpart, Finset.prod_union hdisjLRX, Finset.prod_union hdisjLR]
        have hcross : ∀ e ∈ crossEdges F A,
            TauCeti.DenseGraphLimits.edgeFactor (graphonBlockGlue u s W₁ W₂)
              (blockMap u A y) e = (s : ℝ) := fun e he ↦ by
          induction e using Sym2.ind with | _ i j =>
            rw [TauCeti.DenseGraphLimits.edgeFactor_mk, graphonBlockGlue_apply]
            obtain ⟨_, ⟨a, ha, haA⟩, ⟨b, hb, hbA⟩⟩ := Finset.mem_filter.mp he
            simp only [Sym2.mem_iff] at ha hb
            have hle : ∀ z : Fin k, z ∈ A → (blockMap u A y z : ℝ) ≤ (u : ℝ) := fun z hz ↦ by
              simp only [blockMap, hz, ↓reduceIte, scaleLeft]
              exact mul_le_of_le_one_right u.2.1 (y z).2.2
            have hgt : ∀ z : Fin k, z ∉ A → ¬ (blockMap u A y z : ℝ) ≤ (u : ℝ) :=
              fun z hz ↦ by
                simp only [blockMap, hz, ↓reduceIte, scaleRight, not_le]
                linarith [mul_pos hu1_pos (hy z).1]
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd haA hbA
            · simp [hle a haA, hgt b hbA]
            · simp [hgt b hbA, hle a haA]
            · exact absurd haA hbA
        have hX_prod : (∏ e ∈ crossEdges F A,
              TauCeti.DenseGraphLimits.edgeFactor (graphonBlockGlue u s W₁ W₂)
                (blockMap u A y) e) = (s : ℝ) ^ (crossEdges F A).card := by
          rw [Finset.prod_congr rfl hcross, Finset.prod_const]
        have hL_prod := prod_leftEdges_eq F A W₁ y
          (TauCeti.DenseGraphLimits.edgeFactor (graphonBlockGlue u s W₁ W₂) (blockMap u A y))
          fun e he i hi j hj heq ↦ by
            subst heq
            have hiA : i ∈ A := (Finset.mem_filter.mp he).2 i hi
            have hjA : j ∈ A := (Finset.mem_filter.mp he).2 j hj
            have hxi : (blockMap u A y i : ℝ) ≤ (u : ℝ) := by
              simp only [blockMap, hiA, ↓reduceIte, scaleLeft]
              exact mul_le_of_le_one_right u.2.1 (y i).2.2
            have hxj : (blockMap u A y j : ℝ) ≤ (u : ℝ) := by
              simp only [blockMap, hjA, ↓reduceIte, scaleLeft]
              exact mul_le_of_le_one_right u.2.1 (y j).2.2
            rw [TauCeti.DenseGraphLimits.edgeFactor_mk, graphonBlockGlue_apply]
            simp only [hxi, hxj, hu_pos, ↓reduceDIte]
            exact congrArg₂ W₁
              (Subtype.ext (by simp [blockMap, hiA, scaleLeft,
                mul_div_cancel_left₀ _ hu_pos.ne']))
              (Subtype.ext (by simp [blockMap, hjA, scaleLeft,
                mul_div_cancel_left₀ _ hu_pos.ne']))
        have hR_prod := prod_rightEdges_eq F A W₂ y
          (TauCeti.DenseGraphLimits.edgeFactor (graphonBlockGlue u s W₁ W₂) (blockMap u A y))
          fun e he i hi j hj heq ↦ by
            subst heq
            have hiA : i ∉ A := (Finset.mem_filter.mp he).2 i hi
            have hjA : j ∉ A := (Finset.mem_filter.mp he).2 j hj
            have hxi : ¬ (blockMap u A y i : ℝ) ≤ (u : ℝ) := by
              simp only [blockMap, hiA, ↓reduceIte, scaleRight, not_le]
              linarith [mul_pos hu1_pos (hy i).1]
            have hxj : ¬ (blockMap u A y j : ℝ) ≤ (u : ℝ) := by
              simp only [blockMap, hjA, ↓reduceIte, scaleRight, not_le]
              linarith [mul_pos hu1_pos (hy j).1]
            rw [TauCeti.DenseGraphLimits.edgeFactor_mk, graphonBlockGlue_apply]
            simp only [hxi, hxj, ↓reduceDIte]
            exact congrArg₂ W₂
              (Subtype.ext (by simp [blockMap, hiA, scaleRight,
                mul_div_cancel_left₀ _ hu1_pos.ne']))
              (Subtype.ext (by simp [blockMap, hjA, scaleRight,
                mul_div_cancel_left₀ _ hu1_pos.ne']))
        rw [hX_prod, hL_prod, hR_prod]; ring
      rw [integral_congr_ae hae_prod, integral_const_mul]
      congr 1
      have hmp := (measurePreserving_piEquivPiSubtypeProd
        (fun _ : Fin k ↦ (volume : Measure I)) (fun i ↦ i ∈ A)).symm
      dsimp only [μk]
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable ?_]
      · let g₁ : (↥(A : Set (Fin k)) → I) → ℝ := fun yL ↦
          ∏ e ∈ (F.induce (A : Set (Fin k))).edgeFinset,
            TauCeti.DenseGraphLimits.edgeFactor W₁ yL e
        let g₂ : (↥(A : Set (Fin k))ᶜ → I) → ℝ := fun yR ↦
          ∏ e ∈ (F.induce (A : Set (Fin k))ᶜ).edgeFinset,
            TauCeti.DenseGraphLimits.edgeFactor W₂ yR e
        have heq_fg : (fun q : ({i : Fin k // i ∈ A} → I) × ({i : Fin k // i ∉ A} → I) ↦
              g₁ q.1 * g₂ q.2) = fun q ↦
            (∏ e ∈ (F.induce (A : Set (Fin k))).edgeFinset,
              TauCeti.DenseGraphLimits.edgeFactor W₁
                (fun a : {i : Fin k // i ∈ A} ↦
                  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k ↦ I)
                    (fun i ↦ i ∈ A)).symm q a.1) e) *
            (∏ e ∈ (F.induce (A : Set (Fin k))ᶜ).edgeFinset,
              TauCeti.DenseGraphLimits.edgeFactor W₂
                (fun b : {i : Fin k // i ∉ A} ↦
                  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k ↦ I)
                    (fun i ↦ i ∈ A)).symm q b.1) e) := by
          ext ⟨yL, yR⟩
          refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun e _ ↦ ?_)
            (Finset.prod_congr rfl fun e _ ↦ ?_)
          · induction e using Sym2.ind with | _ u v =>
              simp only [TauCeti.DenseGraphLimits.edgeFactor_mk]
              refine congrArg₂ W₁ ?_ ?_ <;>
                simp [MeasurableEquiv.piEquivPiSubtypeProd]
          · induction e using Sym2.ind with | _ u v =>
              simp only [TauCeti.DenseGraphLimits.edgeFactor_mk]
              have hu : u.1 ∉ A := u.2
              have hv : v.1 ∉ A := v.2
              refine congrArg₂ W₂ ?_ ?_ <;>
                simp [MeasurableEquiv.piEquivPiSubtypeProd, dite_eq_right hu, dite_eq_right hv]
        let μL : Measure (↥(A : Set (Fin k)) → I) :=
          @Measure.pi {i : Fin k // i ∈ A} (fun _ ↦ I) (Subtype.fintype fun i ↦ i ∈ A) _
            (fun _ ↦ (volume : Measure I))
        let μR : Measure (↥(A : Set (Fin k))ᶜ → I) :=
          @Measure.pi {i : Fin k // i ∉ A} (fun _ ↦ I) (Subtype.fintype fun i ↦ i ∉ A) _
            (fun _ ↦ (volume : Measure I))
        have hmul := integral_prod_mul (μ := μL) (ν := μR) g₁ g₂
        have hL_eq : (∫ yL, g₁ yL ∂μL) =
            TauCeti.DenseGraphLimits.homDensity (F.induce (A : Set (Fin k))) W₁ := by
          rw [TauCeti.DenseGraphLimits.homDensity_def]
          exact congr_arg
            (fun inst ↦ ∫ yL, g₁ yL ∂(@Measure.pi ↥(A : Set (Fin k)) (fun _ ↦ I) inst _
              (fun _ ↦ (volume : Measure I))))
            (Subsingleton.elim _ _)
        have hR_eq : (∫ yR, g₂ yR ∂μR) =
            TauCeti.DenseGraphLimits.homDensity (F.induce (A : Set (Fin k))ᶜ) W₂ := by
          rw [TauCeti.DenseGraphLimits.homDensity_def]
          exact congr_arg
            (fun inst ↦ ∫ yR, g₂ yR ∂(@Measure.pi ↥(A : Set (Fin k))ᶜ (fun _ ↦ I) inst _
              (fun _ ↦ (volume : Measure I))))
            (Subsingleton.elim _ _)
        rw [← hL_eq, ← hR_eq]
        exact (integral_congr_ae (Eventually.of_forall fun q ↦ (congrFun heq_fg q).symm)).trans
          hmul
      · exact ((TauCeti.DenseGraphLimits.measurable_prod_edgeFactor _ (fun _ ↦ W₁)).comp
          (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply a.1)).mul
          ((TauCeti.DenseGraphLimits.measurable_prod_edgeFactor _ (fun _ ↦ W₂)).comp
            (measurable_pi_iff.mpr fun b ↦ measurable_pi_apply b.1)) |>.aestronglyMeasurable

/-! ### 2. Lifting to `GraphonSpaceI` and the Distributional Operator `graphonBlockGlueLaw` -/

/-- Block gluing on `GraphonSpaceI`, well-defined since `homDensity` depends only on the
equivalence classes of `W₁` and `W₂`. -/
def graphonBlockGlueOnSpace (u s : unitInterval) :
    TauCeti.DenseGraphLimits.GraphonSpaceI → TauCeti.DenseGraphLimits.GraphonSpaceI →
      TauCeti.DenseGraphLimits.GraphonSpaceI :=
  SeparationQuotient.lift₂ (fun W₁ W₂ ↦ SeparationQuotient.mk (graphonBlockGlue u s W₁ W₂))
    fun W₁ W₂ W₁' W₂' h₁ h₂ ↦ by
      rw [TauCeti.DenseGraphLimits.graphonSpace_mk_eq_mk_iff,
        TauCeti.DenseGraphLimits.cutDist_eq_zero_iff_forall_homDensity_eq_cross]
      intro k F _
      rw [homDensity_graphonBlockGlue, homDensity_graphonBlockGlue]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      have hw1 : (SeparationQuotient.mk W₁ : TauCeti.DenseGraphLimits.GraphonSpaceI) =
          SeparationQuotient.mk W₁' := SeparationQuotient.mk_eq_mk.mpr h₁
      have hw2 : (SeparationQuotient.mk W₂ : TauCeti.DenseGraphLimits.GraphonSpaceI) =
          SeparationQuotient.mk W₂' := SeparationQuotient.mk_eq_mk.mpr h₂
      have e1 : TauCeti.DenseGraphLimits.homDensity (F.induce (A : Set (Fin k))) W₁ =
          TauCeti.DenseGraphLimits.homDensity (F.induce (A : Set (Fin k))) W₁' := by
        rw [← TauCeti.DenseGraphLimits.homDensityOnSpace_mk _ W₁,
          ← TauCeti.DenseGraphLimits.homDensityOnSpace_mk _ W₁', hw1]
      have e2 : TauCeti.DenseGraphLimits.homDensity (F.induce (A : Set (Fin k))ᶜ) W₂ =
          TauCeti.DenseGraphLimits.homDensity (F.induce (A : Set (Fin k))ᶜ) W₂' := by
        rw [← TauCeti.DenseGraphLimits.homDensityOnSpace_mk _ W₂,
          ← TauCeti.DenseGraphLimits.homDensityOnSpace_mk _ W₂', hw2]
      rw [e1, e2]

@[simp]
theorem graphonBlockGlueOnSpace_mk (u s : unitInterval)
    (W₁ W₂ : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) :
    graphonBlockGlueOnSpace u s (SeparationQuotient.mk W₁) (SeparationQuotient.mk W₂) =
      SeparationQuotient.mk (graphonBlockGlue u s W₁ W₂) := by
  rfl

theorem homDensityOnSpace_graphonBlockGlueOnSpace {k : ℕ} (F : SimpleGraph (Fin k))
    [DecidableRel F.Adj] (u s : unitInterval)
    (W₁ W₂ : TauCeti.DenseGraphLimits.GraphonSpaceI) :
    TauCeti.DenseGraphLimits.homDensityOnSpace F (graphonBlockGlueOnSpace u s W₁ W₂) =
      ∑ A : Finset (Fin k),
        (u : ℝ) ^ A.card * (1 - (u : ℝ)) ^ (k - A.card) * (s : ℝ) ^ (crossEdges F A).card *
          TauCeti.DenseGraphLimits.homDensityOnSpace (F.induce (A : Set (Fin k))) W₁ *
          TauCeti.DenseGraphLimits.homDensityOnSpace (F.induce (A : Set (Fin k))ᶜ) W₂ := by
  obtain ⟨W₁, rfl⟩ := SeparationQuotient.surjective_mk W₁
  obtain ⟨W₂, rfl⟩ := SeparationQuotient.surjective_mk W₂
  rw [graphonBlockGlueOnSpace_mk, TauCeti.DenseGraphLimits.homDensityOnSpace_mk,
    homDensity_graphonBlockGlue]
  simp only [TauCeti.DenseGraphLimits.homDensityOnSpace_mk]

private lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Joint continuity of `(u, s, W₁, W₂) ↦ graphonBlockGlueOnSpace u s W₁ W₂`. -/
theorem continuous_graphonBlockGlueOnSpace :
    Continuous (fun q : (unitInterval × unitInterval) ×
        (TauCeti.DenseGraphLimits.GraphonSpaceI × TauCeti.DenseGraphLimits.GraphonSpaceI) ↦
      graphonBlockGlueOnSpace q.1.1 q.1.2 q.2.1 q.2.2) := by
  rw [continuous_iff_continuousAt]
  intro q₀
  rw [ContinuousAt, TauCeti.DenseGraphLimits.tendsto_graphonSpace_iff_forall_homDensity]
  intro k F _
  simp_rw [homDensityOnSpace_graphonBlockGlueOnSpace]
  refine tendsto_finset_sum_real _ fun A _ ↦ ?_
  have hu : ContinuousAt (fun q : (unitInterval × unitInterval) ×
        (TauCeti.DenseGraphLimits.GraphonSpaceI × TauCeti.DenseGraphLimits.GraphonSpaceI) ↦
      (q.1.1 : ℝ)) q₀ :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).continuousAt
  have hs : ContinuousAt (fun q : (unitInterval × unitInterval) ×
        (TauCeti.DenseGraphLimits.GraphonSpaceI × TauCeti.DenseGraphLimits.GraphonSpaceI) ↦
      (q.1.2 : ℝ)) q₀ :=
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).continuousAt
  have hw1 : ContinuousAt (fun q : (unitInterval × unitInterval) ×
        (TauCeti.DenseGraphLimits.GraphonSpaceI × TauCeti.DenseGraphLimits.GraphonSpaceI) ↦
      TauCeti.DenseGraphLimits.homDensityOnSpace (F.induce (A : Set (Fin k))) q.2.1) q₀ :=
    ((TauCeti.DenseGraphLimits.continuous_homDensityOnSpace _).comp
      (continuous_fst.comp continuous_snd)).continuousAt
  have hw2 : ContinuousAt (fun q : (unitInterval × unitInterval) ×
        (TauCeti.DenseGraphLimits.GraphonSpaceI × TauCeti.DenseGraphLimits.GraphonSpaceI) ↦
      TauCeti.DenseGraphLimits.homDensityOnSpace (F.induce (A : Set (Fin k))ᶜ) q.2.2) q₀ :=
    ((TauCeti.DenseGraphLimits.continuous_homDensityOnSpace _).comp
      (continuous_snd.comp continuous_snd)).continuousAt
  exact ((((hu.pow _).mul ((continuousAt_const.sub hu).pow _)).mul
    (hs.pow _)).mul hw1).mul hw2

/-- Distributional block-gluing operator on probability measures over `GraphonSpaceI`: takes
independent `U ~ Unif([0, 1])`, `S ~ Bernoulli(1 - p)`, and `W₁, W₂ ~ P`, and returns the law of
`graphonBlockGlueOnSpace U S W₁ W₂`. -/
def graphonBlockGlueLaw (p : unitInterval)
    (P : Measure TauCeti.DenseGraphLimits.GraphonSpaceI) :
    Measure TauCeti.DenseGraphLimits.GraphonSpaceI :=
  (((volume : Measure I).prod (bernoulliMeasure (1 : I) (0 : I) (unitInterval.symm p))).prod
      (P.prod P)).map
    fun q ↦ graphonBlockGlueOnSpace q.1.1 q.1.2 q.2.1 q.2.2

theorem graphonBlockGlueLaw_def (p : unitInterval)
    (P : Measure TauCeti.DenseGraphLimits.GraphonSpaceI) :
    graphonBlockGlueLaw p P =
      (((volume : Measure I).prod (bernoulliMeasure (1 : I) (0 : I) (unitInterval.symm p))).prod
          (P.prod P)).map
        fun q ↦ graphonBlockGlueOnSpace q.1.1 q.1.2 q.2.1 q.2.2 := by
  rfl

instance instIsProbabilityMeasureGraphonBlockGlueLaw (p : unitInterval)
    (P : Measure TauCeti.DenseGraphLimits.GraphonSpaceI) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (graphonBlockGlueLaw p P) := by
  rw [graphonBlockGlueLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    continuous_graphonBlockGlueOnSpace.measurable.aemeasurable).mpr inferInstance

end Papers.arxiv_2306_04278
