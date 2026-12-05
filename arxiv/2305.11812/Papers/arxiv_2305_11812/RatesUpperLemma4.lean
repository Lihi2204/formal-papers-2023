module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Khan, Martin Saveski, Johan Ugander,
   "Off-policy evaluation beyond overlap: partial identification through smoothness",
   arXiv:2305.11812 (v1), https://arxiv.org/abs/2305.11812. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11812.RatesUpperDefs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.ProductMeasure

/-!
# Nearest-Overlap-Neighbor Distance Bounds: Counterexamples and Sharp Repair

Counterexamples to the literal nearest-neighbor distance bound (`contents/proofs.tex:443-472`)
without cone regularity, bounded support, and overlap restriction, together with the sharp
repaired finite-sample upper bound `expected_nnOverlapDistSq_le` for all $d \ge 1$ and $n \ge 1$
in Khan, Saveski, and Ugander (2023) (`arXiv:2305.11812v1`).

## Main declarations

- `Papers.«arxiv-2305.11812».lemma4_literal_counterexample_unitSquare`: unit-square corner
  counterexample ($d = 2, n = 1$) with full overlap and density $b = 1$.
- `Papers.«arxiv-2305.11812».lemma4_literal_counterexample_1d`: one-dimensional $n = 2$ corner
  counterexample.
- `Papers.«arxiv-2305.11812».lemma4_literal_counterexample_noOverlap`: missing overlap restriction
  counterexample for all $n \ge 2$.
- `Papers.«arxiv-2305.11812».expected_nnOverlapDistSq_le`: sharp repaired nearest-overlap-neighbor
  squared-distance upper bound for all $d \ge 1$ and $n \ge 1$.

## Source correspondence

- `contents/proofs.tex`: Appendix A.5 (`\label{lem:expected_dist}`, `\label{eq:integral}`).

## Formalization notes

- Appendix A.5 (`contents/proofs.tex:443-472`) omits overlap restriction on $X_j$, boundedness
  of the support/overlap diameter, and interior/cone regularity $\alpha$, causing the literal
  bound $2(c_d b n)^{-2/d}$ to fail even on uniform $[0, 1]^2$ at the corner $0$ and on
  uniform $[0, 1]$ for $n = 2$.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2305_11812

public section

/-! ### Erratum 2a: Counterexamples to the literal nearest-neighbor distance lemma -/

section Lemma4Counterexamples

/-- Unit-square corner counterexample ($d = 2, n = 1$): for $X_0 \sim \mathrm{Unif}([0, 1]^2)$
with full overlap $\pi_b \equiv 1$ and $x^* = 0$, the expected squared nearest-neighbor
distance is $2 / 3 > 2 / \pi = 2 (c_2 \cdot 1 \cdot 1)^{-2/2}$. -/
theorem lemma4_literal_counterexample_unitSquare (D : ℝ) :
    let P_X : Measure (EuclideanSpace ℝ (Fin 2)) :=
      volume.restrict (unitCube 2)
    let π_b : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let x_star : EuclideanSpace ℝ (Fin 2) := 0
    IsProbabilityMeasure P_X ∧ x_star ∈ unitCube 2 ∧ 0 < π_b x_star ∧
      (∀ s, MeasurableSet s → s ⊆ unitCube 2 → P_X s = volume s) ∧
      (∫ X : Fin 1 → EuclideanSpace ℝ (Fin 2),
          nnOverlapDistSq π_b X x_star D ∂(Measure.pi fun _ ↦ P_X) = 2 / 3) ∧
      2 * (unitBallVol 2 * 1 * 1) ^ (-(2 : ℝ) / 2) <
        ∫ X : Fin 1 → EuclideanSpace ℝ (Fin 2),
          nnOverlapDistSq π_b X x_star D ∂(Measure.pi fun _ ↦ P_X) := by
  intro P_X π_b x_star
  have hprob : IsProbabilityMeasure P_X := isProbabilityMeasure_volume_restrict_unitCube 2
  have hx_mem : x_star ∈ unitCube 2 := mem_unitCube_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hdens : ∀ s, MeasurableSet s → s ⊆ unitCube 2 → P_X s = volume s := fun s hs hsub ↦ by
    rw [Measure.restrict_apply hs, Set.inter_eq_left.mpr hsub]
  have hint_eq :
      ∫ X : Fin 1 → EuclideanSpace ℝ (Fin 2),
          nnOverlapDistSq π_b X x_star D ∂(Measure.pi fun _ ↦ P_X) = 2 / 3 := by
    have hfn : (fun X : Fin 1 → EuclideanSpace ℝ (Fin 2) ↦ nnOverlapDistSq π_b X x_star D) =
        fun X ↦ dist x_star (X 0) ^ 2 := by
      ext X
      exact le_antisymm (nnOverlapDistSq_le_sq_of_mem π_b (j := 0) zero_lt_one) (by
        rcases exists_dist_sq_eq_nnOverlapDistSq π_b x_star D ⟨(0 : Fin 1), zero_lt_one⟩ with
          ⟨j, _, hj⟩
        rw [Fin.eq_zero j] at hj
        exact hj.le)
    rw [hfn]
    have hmp_map : (Measure.pi fun _ : Fin 1 ↦ P_X).map (Function.eval (0 : Fin 1)) = P_X :=
      (measurePreserving_eval (fun _ : Fin 1 ↦ P_X) (0 : Fin 1)).map_eq
    have him : ∫ X : Fin 1 → EuclideanSpace ℝ (Fin 2), dist x_star (X 0) ^ 2
        ∂(Measure.pi fun _ ↦ P_X) = ∫ y : EuclideanSpace ℝ (Fin 2), dist x_star y ^ 2 ∂P_X := by
      have hint := integral_map (μ := Measure.pi fun _ : Fin 1 ↦ P_X)
        (φ := Function.eval (0 : Fin 1)) (measurable_pi_apply (0 : Fin 1)).aemeasurable
        (f := fun y : EuclideanSpace ℝ (Fin 2) ↦ dist x_star y ^ 2)
        (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦
          dist x_star y ^ 2).aestronglyMeasurable
      rw [hmp_map] at hint
      exact hint.symm
    rw [him]
    dsimp only [P_X]
    have heq_sq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ dist x_star y ^ 2) =
        fun y ↦ y 0 ^ 2 + y 1 ^ 2 := by
      ext y
      rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
      simp [x_star, Real.dist_eq]
    rw [heq_sq]
    let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ :=
      { toFun := fun v ↦ (v 0, v 1)
        invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun p ↦ by ext <;> rfl
        measurable_toFun := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
        measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
          fin_cases i
          · exact measurable_fst
          · exact measurable_snd }
    have he2_mp : MeasurePreserving e2 volume (volume.prod volume) := by
      have hsucc := volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0
      have huniq := volume_preserving_funUnique (Fin 1) ℝ
      have hcomp := ((MeasurePreserving.id volume).prod huniq).comp hsucc
      convert hcomp using 1
      ext v <;> rfl
    have hcube_pre : (@WithLp.toLp 2 (Fin 2 → ℝ)) ⁻¹' unitCube 2 =
        Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
      ext v
      simp only [Set.mem_preimage, mem_unitCube_iff, Set.mem_pi, Set.mem_univ, true_implies]
    have hset : ∫ y in unitCube 2, (y 0 ^ 2 + y 1 ^ 2) ∂volume =
        ∫ v in Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1), (v 0 ^ 2 + v 1 ^ 2) ∂volume := by
      rw [← hcube_pre]
      exact ((PiLp.volume_preserving_toLp (Fin 2)).setIntegral_preimage_emb
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
        (fun y ↦ y 0 ^ 2 + y 1 ^ 2) (unitCube 2)).symm
    have he2_pre : e2 ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) =
        Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
      ext v
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies,
        Fin.forall_fin_two, e2]
      rfl
    have hset2 : ∫ v in Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1),
          (v 0 ^ 2 + v 1 ^ 2) ∂volume =
        ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
          (p.1 ^ 2 + p.2 ^ 2) ∂(volume.prod volume) := by
      rw [← he2_pre]
      exact he2_mp.setIntegral_preimage_emb e2.measurableEmbedding
        (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
    have hi1 : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 ^ 2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) :=
      ((continuous_fst.pow 2).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc))
    have hi2 : IntegrableOn (fun p : ℝ × ℝ ↦ p.2 ^ 2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) :=
      ((continuous_snd.pow 2).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc))
    have hsq : ∫ x in Set.Icc (0 : ℝ) 1, x ^ 2 = 1 / 3 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        integral_pow]
      norm_num
    have hvol1 : ∫ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ) = 1 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc]
      norm_num
    rw [hset, hset2, integral_add hi1 hi2]
    have hp1 : ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, p.1 ^ 2 ∂(volume.prod volume) =
        1 / 3 := by
      have h := setIntegral_prod_mul (μ := volume) (ν := volume)
        (f := fun x : ℝ ↦ x ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ))
        (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
      simpa [hsq, hvol1] using h
    have hp2 : ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, p.2 ^ 2 ∂(volume.prod volume) =
        1 / 3 := by
      have h := setIntegral_prod_mul (μ := volume) (ν := volume)
        (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun y : ℝ ↦ y ^ 2)
        (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
      simpa [hsq, hvol1] using h
    rw [hp1, hp2]
    norm_num
  refine ⟨hprob, hx_mem, zero_lt_one, hdens, hint_eq, ?_⟩
  rw [hint_eq, unitBallVol_two, mul_one, mul_one, show -(2 : ℝ) / 2 = -1 by norm_num,
    Real.rpow_neg_one, ← div_eq_mul_inv]
  exact div_lt_div_of_pos_left zero_lt_two (by norm_num) Real.pi_gt_three

/-- One-dimensional $n = 2$ corner counterexample: for $X_0, X_1 \sim \mathrm{Unif}([0, 1])$
with full overlap $\pi_b \equiv 1$ and $x^* = 0$, $\mathbb{E}[\min(X_0, X_1)^2] = 1/6 > 1/8 =
2(c_1 \cdot 1 \cdot 2)^{-2}$. -/
theorem lemma4_literal_counterexample_1d (D : ℝ) :
    let P_X : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.restrict (unitCube 1)
    let π_b : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let x_star : EuclideanSpace ℝ (Fin 1) := 0
    IsProbabilityMeasure P_X ∧ x_star ∈ unitCube 1 ∧ 0 < π_b x_star ∧
      (∀ s, MeasurableSet s → s ⊆ unitCube 1 → P_X s = volume s) ∧
      (∫ X : Fin 2 → EuclideanSpace ℝ (Fin 1),
          nnOverlapDistSq π_b X x_star D ∂(Measure.pi fun _ ↦ P_X) = 1 / 6) ∧
      2 * (unitBallVol 1 * 1 * 2) ^ (-(2 : ℝ) / 1) <
        ∫ X : Fin 2 → EuclideanSpace ℝ (Fin 1),
          nnOverlapDistSq π_b X x_star D ∂(Measure.pi fun _ ↦ P_X) := by
  intro P_X π_b x_star
  have hprob : IsProbabilityMeasure P_X := isProbabilityMeasure_volume_restrict_unitCube 1
  have hx_mem : x_star ∈ unitCube 1 := mem_unitCube_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hdens : ∀ s, MeasurableSet s → s ⊆ unitCube 1 → P_X s = volume s := fun s hs hsub ↦ by
    rw [Measure.restrict_apply hs, Set.inter_eq_left.mpr hsub]
  have hint_eq :
      ∫ X : Fin 2 → EuclideanSpace ℝ (Fin 1),
          nnOverlapDistSq π_b X x_star D ∂(Measure.pi fun _ ↦ P_X) = 1 / 6 := by
    let ι1 : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
    have hι1_vol : MeasurePreserving ι1 volume volume :=
      (PiLp.volume_preserving_toLp (Fin 1)).comp
        (volume_preserving_funUnique (Fin 1) ℝ).symm
    let I1 : Set ℝ := Set.Icc (0 : ℝ) 1
    have hI1_pre : ι1 ⁻¹' unitCube 1 = I1 := by
      ext t
      simp only [Set.mem_preimage, mem_unitCube_iff, Fin.forall_fin_one, ι1,
        MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp, MeasurableEquiv.funUnique_symm_apply,
        I1]
      rfl
    have hmap1 : (volume.restrict I1).map ι1 = P_X := by
      dsimp only [P_X]
      rw [← hI1_pre]
      exact (hι1_vol.restrict_preimage_emb ι1.measurableEmbedding (unitCube 1)).map_eq
    let e : (ℝ × ℝ) ≃ᵐ (Fin 2 → EuclideanSpace ℝ (Fin 1)) :=
      { toFun := fun p ↦ ![ι1 p.1, ι1 p.2]
        invFun := fun X ↦ (ι1.symm (X 0), ι1.symm (X 1))
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun X ↦ by ext i; fin_cases i <;> simp
        measurable_toFun := measurable_pi_iff.mpr fun i ↦ by
          fin_cases i
          · exact ι1.measurable.comp measurable_fst
          · exact ι1.measurable.comp measurable_snd
        measurable_invFun :=
          (ι1.symm.measurable.comp (measurable_pi_apply 0)).prodMk
            (ι1.symm.measurable.comp (measurable_pi_apply 1)) }
    have he_mp : MeasurePreserving e ((volume.restrict I1).prod (volume.restrict I1))
        (Measure.pi fun _ : Fin 2 ↦ P_X) := by
      have hpi2 : MeasurePreserving (fun v : Fin 2 → ℝ ↦ fun i : Fin 2 ↦ ι1 (v i))
          (Measure.pi fun _ : Fin 2 ↦ volume.restrict I1)
          (Measure.pi fun _ : Fin 2 ↦ P_X) :=
        ⟨measurable_pi_iff.mpr fun i ↦ ι1.measurable.comp (measurable_pi_apply i), by
          rw [Measure.pi_map_pi fun _ ↦ ι1.measurable.aemeasurable, hmap1]⟩
      have hsucc := (measurePreserving_piFinSuccAbove
        (fun _ : Fin 2 ↦ volume.restrict I1) 0).symm
      have huniq := (measurePreserving_funUnique (volume.restrict I1) (Fin 1)).symm
      have hcomp := hpi2.comp (hsucc.comp ((MeasurePreserving.id _).prod huniq))
      convert hcomp using 1
      ext p i; fin_cases i <;> rfl
    have hdist_sq (t : ℝ) : dist x_star (ι1 t) ^ 2 = t ^ 2 := by
      rw [PiLp.dist_eq_of_L2, Fin.sum_univ_one, Real.sq_sqrt (by positivity)]
      simp [x_star, ι1, Real.dist_eq]
    have hnn_eq (p : ℝ × ℝ) : nnOverlapDistSq π_b (e p) x_star D = min (p.1 ^ 2) (p.2 ^ 2) := by
      have hle0 : nnOverlapDistSq π_b (e p) x_star D ≤ p.1 ^ 2 :=
        (nnOverlapDistSq_le_sq_of_mem (X := e p) (x := x_star) (fallback := D)
          π_b (j := 0) zero_lt_one).trans_eq (by simpa [e] using hdist_sq p.1)
      have hle1 : nnOverlapDistSq π_b (e p) x_star D ≤ p.2 ^ 2 :=
        (nnOverlapDistSq_le_sq_of_mem (X := e p) (x := x_star) (fallback := D)
          π_b (j := 1) zero_lt_one).trans_eq (by simpa [e] using hdist_sq p.2)
      refine le_antisymm (le_min hle0 hle1) ?_
      rcases exists_dist_sq_eq_nnOverlapDistSq π_b (X := e p) x_star D ⟨0, zero_lt_one⟩ with
        ⟨j, _, hj⟩
      rw [← hj]
      fin_cases j
      · calc min (p.1 ^ 2) (p.2 ^ 2) ≤ p.1 ^ 2 := min_le_left _ _
          _ = dist x_star (e p 0) ^ 2 := by simpa [e] using (hdist_sq p.1).symm
      · calc min (p.1 ^ 2) (p.2 ^ 2) ≤ p.2 ^ 2 := min_le_right _ _
          _ = dist x_star (e p 1) ^ 2 := by simpa [e] using (hdist_sq p.2).symm
    rw [← he_mp.integral_comp' fun X ↦ nnOverlapDistSq π_b X x_star D]
    simp_rw [hnn_eq, Measure.prod_restrict]
    have hi_prod : IntegrableOn (fun p : ℝ × ℝ ↦ min (p.1 ^ 2) (p.2 ^ 2)) (I1 ×ˢ I1)
        (volume.prod volume) :=
      ((continuous_fst.pow 2).min (continuous_snd.pow 2)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [setIntegral_prod _ hi_prod]
    have h_inner (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
        (∫ y in I1, min (x ^ 2) (y ^ 2)) = x ^ 2 - 2 / 3 * x ^ 3 := by
      have h0x : (0 : ℝ) ≤ x := hx.1.le
      have hx1 : x ≤ 1 := hx.2
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_add_adjacent_intervals
          ((by fun_prop : Continuous fun y : ℝ ↦ min (x ^ 2) (y ^ 2)).intervalIntegrable 0 x)
          ((by fun_prop : Continuous fun y : ℝ ↦ min (x ^ 2) (y ^ 2)).intervalIntegrable x 1)]
      have hleft : ∫ y in (0 : ℝ)..x, min (x ^ 2) (y ^ 2) = x ^ 3 / 3 := by
        have hcon : ∫ y in (0 : ℝ)..x, min (x ^ 2) (y ^ 2) = ∫ y in (0 : ℝ)..x, y ^ 2 := by
          refine intervalIntegral.integral_congr fun y hy ↦ ?_
          rw [Set.uIcc_of_le h0x] at hy
          exact min_eq_right (pow_le_pow_left₀ hy.1 hy.2 2)
        rw [hcon, integral_pow]
        ring
      have hright : ∫ y in x..1, min (x ^ 2) (y ^ 2) = (1 - x) * x ^ 2 := by
        have hcon : ∫ y in x..1, min (x ^ 2) (y ^ 2) = ∫ _ in x..1, x ^ 2 := by
          refine intervalIntegral.integral_congr fun y hy ↦ ?_
          rw [Set.uIcc_of_le hx1] at hy
          exact min_eq_left (pow_le_pow_left₀ h0x hy.1 2)
        rw [hcon, intervalIntegral.integral_const, smul_eq_mul]
      rw [hleft, hright]
      ring
    rw [integral_Icc_eq_integral_Ioc, setIntegral_congr_fun measurableSet_Ioc h_inner,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun x : ℝ ↦ (2 / 3 : ℝ) * x ^ 3).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    norm_num
  refine ⟨hprob, hx_mem, zero_lt_one, hdens, hint_eq, ?_⟩
  rw [hint_eq, unitBallVol_one]
  norm_num [show (-(2 : ℝ) / 1) = (-2 : ℝ) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]

/-- Missing overlap restriction counterexample: for $X_j \sim \mathrm{Unif}([0, 1])$ on
$\mathbb{R}^1$, $\pi_b = \mathbf{1}_{\{0\} \cup [1/2, 1]}$, and
$x^* = 0 \in \mathrm{overlapSet}(\pi_b)$, every observed overlap point lies in $[1/2, 1]$ a.s.,
so $\mathbb{E}[\mathrm{nnOverlapDistSq}] \ge \frac{1}{4}(1 - 2^{-n}) > 2(2n)^{-2}$ for all
$n \ge 2$. -/
theorem lemma4_literal_counterexample_noOverlap {n : ℕ} (hn : 2 ≤ n) (D : ℝ) :
    let P_X : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.restrict (unitCube 1)
    let π_b : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x 0 = 0 ∨ 1 / 2 ≤ x 0 then 1 else 0
    let x_star : EuclideanSpace ℝ (Fin 1) := 0
    IsProbabilityMeasure P_X ∧ x_star ∈ overlapSet π_b ∧
      (∀ s, MeasurableSet s → s ⊆ unitCube 1 → P_X s = volume s) ∧
      (1 / 4 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) ≤
        ∫ X : Fin n → EuclideanSpace ℝ (Fin 1),
          nnOverlapDistSq π_b X x_star D ∂(Measure.pi fun _ ↦ P_X) ∧
      2 * (unitBallVol 1 * 1 * n) ^ (-(2 : ℝ) / 1) <
        ∫ X : Fin n → EuclideanSpace ℝ (Fin 1),
          nnOverlapDistSq π_b X x_star D ∂(Measure.pi fun _ ↦ P_X) := by
  intro P_X π_b x_star
  have hprob : IsProbabilityMeasure P_X := isProbabilityMeasure_volume_restrict_unitCube 1
  have hπb_meas : Measurable π_b := by
    have hs : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x 0 = 0 ∨ 1 / 2 ≤ x 0} :=
      (measurableSet_eq_fun (PiLp.continuous_apply 2 _ 0).measurable measurable_const).union
        (measurableSet_le measurable_const (PiLp.continuous_apply 2 _ 0).measurable)
    exact Measurable.ite hs measurable_const measurable_const
  have hx_ov : x_star ∈ overlapSet π_b := by
    rw [mem_overlapSet_iff]
    simp [π_b, x_star]
  have hdens : ∀ s, MeasurableSet s → s ⊆ unitCube 1 → P_X s = volume s := fun s hs hsub ↦ by
    rw [Measure.restrict_apply hs, Set.inter_eq_left.mpr hsub]
  let P_pi : Measure (Fin n → EuclideanSpace ℝ (Fin 1)) := Measure.pi fun _ ↦ P_X
  let f : (Fin n → EuclideanSpace ℝ (Fin 1)) → ℝ := fun X ↦ nnOverlapDistSq π_b X x_star D
  have hf_meas : Measurable f := measurable_nnOverlapDistSq hπb_meas n x_star D
  let e1 : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he1_vol : MeasurePreserving e1 volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hcube_pre : e1 ⁻¹' Set.Icc (0 : ℝ) 1 = unitCube 1 := by
    ext x
    simp only [Set.mem_preimage, mem_unitCube_iff, Fin.forall_fin_one, e1,
      MeasurableEquiv.trans_apply, MeasurableEquiv.funUnique_apply]
    rfl
  have hP_X_Icc : ∀ s : Set ℝ, MeasurableSet s →
      P_X (e1 ⁻¹' s) = volume (s ∩ Set.Icc (0 : ℝ) 1) := by
    intro s hs
    dsimp only [P_X]
    rw [Measure.restrict_apply (hs.preimage e1.measurable), ← hcube_pre, ← Set.preimage_inter,
      he1_vol.measure_preimage (hs.inter measurableSet_Icc).nullMeasurableSet]
  have hS_zero : P_X {x | x 0 = 0} = 0 := by
    have hpre : e1 ⁻¹' {0} = {x : EuclideanSpace ℝ (Fin 1) | x 0 = 0} := by
      ext x; simp [e1]
    rw [← hpre, hP_X_Icc _ (measurableSet_singleton 0)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  have hS_ov : P_X {x | 0 < π_b x} = 1 / 2 := by
    have h1 : P_X {x | 1 / 2 ≤ x 0} = 1 / 2 := by
      have hpre : e1 ⁻¹' Set.Ici (1 / 2 : ℝ) = {x : EuclideanSpace ℝ (Fin 1) | 1 / 2 ≤ x 0} := by
        ext x; simp [e1]
      have hinter : Set.Ici (1 / 2 : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (1 / 2 : ℝ) 1 := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]; constructor
        · intro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
        · intro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
      rw [← hpre, hP_X_Icc _ measurableSet_Ici, hinter, Real.volume_Icc]
      norm_num
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have heq_ae : ({x : EuclideanSpace ℝ (Fin 1) | 0 < π_b x} : Set _) =ᵐ[P_X]
        {x : EuclideanSpace ℝ (Fin 1) | 1 / 2 ≤ x 0} := by
      refine ae_iff.mpr (measure_mono_null ?_ hS_zero)
      intro x hx
      simp only [Set.mem_ofPred_eq, π_b] at hx ⊢
      by_contra hne
      have hiff : (0 < if x 0 = 0 ∨ 1 / 2 ≤ x 0 then (1 : ℝ) else 0) ↔ 1 / 2 ≤ x 0 := by
        split_ifs with h
        · rcases h with h0 | hhalf
          · exact absurd h0 hne
          · exact ⟨fun _ ↦ hhalf, fun _ ↦ zero_lt_one⟩
        · exact ⟨fun hpos ↦ absurd hpos (lt_irrefl 0), fun hhalf ↦ absurd (Or.inr hhalf) h⟩
      exact hx hiff
    rw [measure_congr heq_ae, h1]
  have hP_X_ae_le : ∀ᵐ x ∂P_X, dist x_star x ≤ 1 := by
    have hmem : ∀ᵐ x ∂P_X, x ∈ unitCube 1 := ae_restrict_mem (measurableSet_unitCube 1)
    filter_upwards [hmem] with x hx
    rw [PiLp.dist_eq_of_L2, Fin.sum_univ_one]
    simp only [x_star, PiLp.zero_apply, Real.dist_eq, zero_sub, abs_neg,
      Real.sqrt_sq (abs_nonneg _)]
    have hx0 := mem_unitCube_iff.mp hx 0
    exact abs_le.mpr ⟨by linarith [hx0.1], hx0.2⟩
  have hf_int : Integrable f P_pi := by
    have hae : ∀ᵐ X ∂P_pi, ∀ j : Fin n, dist x_star (X j) ≤ 1 :=
      ae_all_iff.mpr fun j ↦
        (measurePreserving_eval (fun _ ↦ P_X) j).quasiMeasurePreserving.ae hP_X_ae_le
    refine (integrable_const (max (1 : ℝ) (D ^ 2))).mono hf_meas.aestronglyMeasurable ?_
    filter_upwards [hae] with X hX
    rw [Real.norm_eq_abs, abs_of_nonneg (nnOverlapDistSq_nonneg π_b X x_star D),
      Real.norm_of_nonneg (le_max_of_le_left zero_le_one)]
    by_cases hov : ∃ j : Fin n, 0 < π_b (X j)
    · rcases hov with ⟨j, hj⟩
      refine (nnOverlapDistSq_le_sq_of_mem π_b hj).trans (le_trans ?_ (le_max_left 1 (D ^ 2)))
      have hd := hX j
      have hd0 : 0 ≤ dist x_star (X j) := dist_nonneg
      nlinarith
    · rw [nnOverlapDistSq_eq_fallback_sq π_b x_star D (fun j hj ↦ hov ⟨j, hj⟩)]
      exact le_max_right 1 (D ^ 2)
  let good : Set (Fin n → EuclideanSpace ℝ (Fin 1)) :=
    {X | (∃ j : Fin n, 0 < π_b (X j)) ∧ ∀ j : Fin n, 0 < π_b (X j) → 1 / 2 ≤ (X j) 0}
  have hgood_meas : MeasurableSet good := by
    have h1 : MeasurableSet
        {X : Fin n → EuclideanSpace ℝ (Fin 1) | ∃ j : Fin n, 0 < π_b (X j)} := by
      rw [show {X : Fin n → EuclideanSpace ℝ (Fin 1) | ∃ j : Fin n, 0 < π_b (X j)} =
          ⋃ j, {X | 0 < π_b (X j)} by ext X; simp]
      exact MeasurableSet.iUnion fun j ↦
        measurableSet_lt measurable_const (hπb_meas.comp (measurable_pi_apply j))
    have h2 : MeasurableSet
        {X : Fin n → EuclideanSpace ℝ (Fin 1) | ∀ j : Fin n, 0 < π_b (X j) → 1 / 2 ≤ (X j) 0} := by
      rw [show {X : Fin n → EuclideanSpace ℝ (Fin 1) |
          ∀ j : Fin n, 0 < π_b (X j) → 1 / 2 ≤ (X j) 0} =
          ⋂ j : Fin n, ({X : Fin n → EuclideanSpace ℝ (Fin 1) | 0 < π_b (X j)}ᶜ ∪
            {X | 1 / 2 ≤ (X j) 0}) by
        ext X; simp [imp_iff_not_or]]
      refine MeasurableSet.iInter fun j ↦ ?_
      have hm_j : Measurable fun X : Fin n → EuclideanSpace ℝ (Fin 1) ↦ (X j) 0 :=
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (continuous_apply j)).measurable
      exact (measurableSet_lt measurable_const (hπb_meas.comp (measurable_pi_apply j))).compl.union
        (measurableSet_le measurable_const hm_j)
    exact h1.inter h2
  have hgood_prob : 1 - (1 / 2 : ℝ) ^ n ≤ P_pi.real good := by
    have hcompl_sub : goodᶜ ⊆
        (Set.univ.pi fun _ : Fin n ↦ {x | ¬ 0 < π_b x}) ∪
          ⋃ j : Fin n,
            {X : Fin n → EuclideanSpace ℝ (Fin 1) | 0 < π_b (X j) ∧ (X j) 0 < 1 / 2} := by
      intro X hX
      simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_forall, not_le] at hX
      by_cases hov : ∃ j, 0 < π_b (X j)
      · rcases hX hov with ⟨j, hj, hlt⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨j, hj, hlt⟩)
      · exact Or.inl fun j _ hj ↦ hov ⟨j, hj⟩
    have hpi_none : P_pi (Set.univ.pi fun _ : Fin n ↦ {x | ¬ 0 < π_b x}) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
      have hcompl_ov : P_X {x | ¬ 0 < π_b x} = 1 / 2 := by
        have hcomp : {x : EuclideanSpace ℝ (Fin 1) | ¬ 0 < π_b x} = {x | 0 < π_b x}ᶜ := rfl
        rw [hcomp, measure_compl (measurableSet_lt measurable_const hπb_meas) (measure_ne_top _ _),
          measure_univ, hS_ov]
        norm_num
      dsimp only [P_pi]
      rw [Measure.pi_pi]
      simp only [hcompl_ov, Finset.prod_const, Finset.card_fin]
      rw [one_div, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_inv_of_pos zero_lt_two,
        ← ENNReal.ofReal_pow (by norm_num)]
      norm_num
    have hunion_zero : P_pi (⋃ j : Fin n,
        {X : Fin n → EuclideanSpace ℝ (Fin 1) | 0 < π_b (X j) ∧ (X j) 0 < 1 / 2}) = 0 := by
      refine measure_iUnion_null fun j ↦ ?_
      have hbad : P_X {x : EuclideanSpace ℝ (Fin 1) | 0 < π_b x ∧ x 0 < 1 / 2} = 0 := by
        refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hS_zero
        by_contra hne
        have hif : π_b x = 0 := ite_eq_right_iff.mpr fun h ↦ by
          rcases h with h0 | hhalf
          · exact absurd h0 hne
          · exact absurd hhalf (not_le.mpr hx2)
        rw [hif] at hx1
        exact lt_irrefl 0 hx1
      have hSbad_meas : MeasurableSet
          {x : EuclideanSpace ℝ (Fin 1) | 0 < π_b x ∧ x 0 < 1 / 2} := by
        rw [show {x : EuclideanSpace ℝ (Fin 1) | 0 < π_b x ∧ x 0 < 1 / 2} =
            {x | 0 < π_b x} ∩ {x | x 0 < 1 / 2} from rfl]
        exact (measurableSet_lt measurable_const hπb_meas).inter
          (measurableSet_lt (PiLp.continuous_apply 2 _ 0).measurable measurable_const)
      have hpre : (Function.eval j) ⁻¹'
          {x : EuclideanSpace ℝ (Fin 1) | 0 < π_b x ∧ x 0 < 1 / 2} =
          {X : Fin n → EuclideanSpace ℝ (Fin 1) | 0 < π_b (X j) ∧ (X j) 0 < 1 / 2} := rfl
      rw [← hpre, (measurePreserving_eval (fun _ : Fin n ↦ P_X) j).measure_preimage
        hSbad_meas.nullMeasurableSet]
      exact hbad
    have hcompl_le : P_pi goodᶜ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
      (measure_mono hcompl_sub).trans
        ((measure_union_le _ _).trans (by rw [hpi_none, hunion_zero, add_zero]))
    have hcompl_real : P_pi.real goodᶜ ≤ (1 / 2 : ℝ) ^ n := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcompl_le
      rwa [ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at this
    have : IsProbabilityMeasure P_pi := inferInstance
    rw [measureReal_compl hgood_meas, measureReal_def, measure_univ,
      ENNReal.toReal_one] at hcompl_real
    linarith
  have hf_ge : (1 / 4 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) ≤ ∫ X, f X ∂P_pi := by
    have hconst : (1 / 4 : ℝ) * P_pi.real good = ∫ _ in good, (1 / 4 : ℝ) ∂P_pi := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hmono1 : ∫ _ in good, (1 / 4 : ℝ) ∂P_pi ≤ ∫ X in good, f X ∂P_pi := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
        hf_int.integrableOn hgood_meas fun X ⟨⟨j₀, hj₀⟩, hj_ge⟩ ↦ ?_
      rcases exists_dist_sq_eq_nnOverlapDistSq π_b (X := X) x_star D ⟨j₀, hj₀⟩ with ⟨j, hj, hjeq⟩
      dsimp only [f]
      rw [← hjeq, PiLp.dist_eq_of_L2, Fin.sum_univ_one, Real.sq_sqrt (by positivity)]
      simp only [x_star, PiLp.zero_apply, Real.dist_eq, zero_sub, abs_neg, sq_abs]
      have hge := hj_ge j hj
      nlinarith
    have hmono2 : ∫ X in good, f X ∂P_pi ≤ ∫ X, f X ∂P_pi :=
      setIntegral_le_integral hf_int
        (Eventually.of_forall fun X ↦ nnOverlapDistSq_nonneg π_b X x_star D)
    calc (1 / 4 : ℝ) * (1 - (1 / 2 : ℝ) ^ n)
        ≤ (1 / 4 : ℝ) * P_pi.real good := mul_le_mul_of_nonneg_left hgood_prob (by norm_num)
      _ = ∫ _ in good, (1 / 4 : ℝ) ∂P_pi := hconst
      _ ≤ ∫ X in good, f X ∂P_pi := hmono1
      _ ≤ ∫ X, f X ∂P_pi := hmono2
  refine ⟨hprob, hx_ov, hdens, hf_ge, ?_⟩
  have hpow_le : (1 / 2 : ℝ) ^ n ≤ 1 / 4 := by
    calc (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      _ = 1 / 4 := by norm_num
  have hn_pos : (0 : ℝ) < n := by positivity
  have hrhs : 2 * (unitBallVol 1 * 1 * (n : ℝ)) ^ (-(2 : ℝ) / 1) ≤ 1 / 8 := by
    rw [unitBallVol_one, mul_one, show (-(2 : ℝ) / 1) = (-2 : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_two]
    have hsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hdiv : 2 * ((2 * (n : ℝ)) ^ 2)⁻¹ = 1 / (2 * (n : ℝ) ^ 2) := by
      field_simp
    rw [hdiv]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  linarith

end Lemma4Counterexamples

/-! ### Repaired nearest-overlap-neighbor squared-distance bound -/

section Lemma4Repaired

private lemma integral_Ioc_one_sub_sqrt_pow_le {a : ℝ} (ha : 0 < a) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (har : a * r₀ ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in Set.Ioc 0 (r₀ ^ 2), (1 - a * t ^ ((1 : ℝ) / 2)) ^ n ≤
      2 * (a * (n : ℝ)) ^ (-(2 : ℝ) / 1) := by
  have hrew : (fun t : ℝ ↦ (1 - a * t ^ ((1 : ℝ) / 2)) ^ n) = fun t ↦ (1 - a * √t) ^ n := by
    ext t; rw [Real.sqrt_eq_rpow]
  rw [hrew, ← intervalIntegral.integral_of_le (sq_nonneg r₀)]
  have hcov : ∫ s in (0 : ℝ)..r₀, (1 - a * √(s ^ 2)) ^ n * (2 * s) =
      ∫ t in (0 : ℝ)..(r₀ ^ 2), (1 - a * √t) ^ n := by
    have h := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := r₀)
      (f := fun s ↦ s ^ 2) (f' := fun s ↦ 2 * s) (g := fun t ↦ (1 - a * √t) ^ n)
      (fun s _ ↦ by simpa using hasDerivAt_pow 2 s)
      (continuous_const.mul continuous_id).continuousOn
      (((continuous_const.sub (continuous_const.mul Real.continuous_sqrt)).pow n).continuousOn)
    simpa using h
  rw [← hcov]
  have hsub_eq : ∫ s in (0 : ℝ)..r₀, (1 - a * √(s ^ 2)) ^ n * (2 * s) =
      (2 / a) * ((∫ s in (0 : ℝ)..r₀, (1 - a * s) ^ n) -
        (∫ s in (0 : ℝ)..r₀, (1 - a * s) ^ (n + 1))) := by
    have hcongr : ∫ s in (0 : ℝ)..r₀, (1 - a * √(s ^ 2)) ^ n * (2 * s) =
        ∫ s in (0 : ℝ)..r₀, (2 / a) * ((1 - a * s) ^ n - (1 - a * s) ^ (n + 1)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hr₀.le] at hs
      rw [Real.sqrt_sq hs.1]
      field_simp [ha.ne']
      ring
    have hi_pow (k : ℕ) : IntervalIntegrable (fun s : ℝ ↦ (1 - a * s) ^ k) volume 0 r₀ :=
      (by fun_prop : Continuous fun s : ℝ ↦ (1 - a * s) ^ k).intervalIntegrable 0 r₀
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hi_pow n) (hi_pow (n + 1))]
  have hint_pow (k : ℕ) :
      ∫ s in (0 : ℝ)..r₀, (1 - a * s) ^ k =
        (1 - (1 - a * r₀) ^ (k + 1)) / (a * ((k : ℝ) + 1)) := by
    let F : ℝ → ℝ := fun s ↦ -(1 - a * s) ^ (k + 1) / (a * ((k : ℝ) + 1))
    have hderiv (s : ℝ) (_ : s ∈ Set.uIcc 0 r₀) : HasDerivAt F ((1 - a * s) ^ k) s := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - a * s) (-a) s := by
        simpa using ((hasDerivAt_id s).const_mul a).const_sub 1
      have h2 : HasDerivAt (fun s : ℝ ↦ (1 - a * s) ^ (k + 1))
          (((k : ℝ) + 1) * (1 - a * s) ^ k * (-a)) s := by
        simpa using h1.fun_pow (k + 1)
      have h3 := (h2.fun_neg).div_const (a * ((k : ℝ) + 1))
      convert h3 using 1
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [ha.ne', hk1]
    have hcont : Continuous (fun s : ℝ ↦ (1 - a * s) ^ k) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 r₀)]
    dsimp only [F]
    simp only [mul_zero, sub_zero, one_pow]
    ring
  rw [hsub_eq, hint_pow n, hint_pow (n + 1)]
  let w : ℝ := 1 - a * r₀
  have hw_nonneg : 0 ≤ w := sub_nonneg.mpr har
  have hw_le_one : w ≤ 1 := by
    dsimp only [w]; linarith [mul_pos ha hr₀]
  have hfrac : (1 - w ^ (n + 1)) / (a * ((n : ℝ) + 1)) -
      (1 - w ^ (n + 1 + 1)) / (a * (((n + 1 : ℕ) : ℝ) + 1)) ≤
      1 / (a * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    have hsplit : (1 - w ^ (n + 1)) / (a * ((n : ℝ) + 1)) -
        (1 - w ^ (n + 1 + 1)) / (a * (((n + 1 : ℕ) : ℝ) + 1)) =
        (1 / (a * ((n : ℝ) + 1)) - 1 / (a * ((n : ℝ) + 2))) +
        (w ^ (n + 2) / (a * ((n : ℝ) + 2)) - w ^ (n + 1) / (a * ((n : ℝ) + 1))) := by
      push_cast; ring
    have hdiff1 : 1 / (a * ((n : ℝ) + 1)) - 1 / (a * ((n : ℝ) + 2)) =
        1 / (a * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [ha.ne', hn1, hn2]; ring
    have hdiff2 : w ^ (n + 2) / (a * ((n : ℝ) + 2)) ≤ w ^ (n + 1) / (a * ((n : ℝ) + 1)) := by
      have hnum : w ^ (n + 2) ≤ w ^ (n + 1) := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hw_nonneg _) hw_le_one
      have hden : a * ((n : ℝ) + 1) ≤ a * ((n : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) ha.le
      exact div_le_div₀ (pow_nonneg hw_nonneg _) hnum (by positivity) hden
    linarith
  have h1 : (2 / a) * ((1 - w ^ (n + 1)) / (a * ((n : ℝ) + 1)) -
      (1 - w ^ (n + 1 + 1)) / (a * (((n + 1 : ℕ) : ℝ) + 1))) ≤
      2 / (a ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    calc (2 / a) * ((1 - w ^ (n + 1)) / (a * ((n : ℝ) + 1)) -
          (1 - w ^ (n + 1 + 1)) / (a * (((n + 1 : ℕ) : ℝ) + 1)))
        ≤ (2 / a) * (1 / (a * ((n : ℝ) + 1) * ((n : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 2 / (a ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
          field_simp [ha.ne']
  have h2 : 2 / (a ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ 2 * (a * (n : ℝ)) ^ (-(2 : ℝ) / 1) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    rw [show (-(2 : ℝ) / 1) = (-2 : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_two,
      ← div_eq_mul_inv, mul_pow]
    exact div_le_div_of_nonneg_left zero_le_two (by positivity) (by nlinarith)
  exact h1.trans h2

private lemma integral_Ioc_one_sub_rpow_le {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (har : a * r₀ ^ d ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in Set.Ioc 0 (r₀ ^ 2), (1 - a * t ^ ((d : ℝ) / 2)) ^ n ≤
      2 * (a * (n : ℝ)) ^ (-(2 : ℝ) / d) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let f : ℝ → ℝ := fun t ↦ (1 - a * t ^ ((d : ℝ) / 2)) ^ n
  have hf_cont : Continuous f :=
    ((continuous_const.sub (continuous_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)))).pow n)
  have hf_le_one : ∀ t ∈ Set.Icc (0 : ℝ) (r₀ ^ 2), 0 ≤ f t ∧ f t ≤ 1 := by
    intro t ht
    have hpow_le : t ^ ((d : ℝ) / 2) ≤ r₀ ^ d := by
      calc t ^ ((d : ℝ) / 2) ≤ (r₀ ^ 2) ^ ((d : ℝ) / 2) :=
            Real.rpow_le_rpow ht.1 ht.2 (by positivity)
        _ = r₀ ^ ((2 : ℝ) * ((d : ℝ) / 2)) := by
            rw [← Real.rpow_natCast r₀ 2, ← Real.rpow_mul hr₀.le]
            norm_cast
        _ = r₀ ^ d := by
            rw [show (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by ring, Real.rpow_natCast]
    have ha_nonneg : 0 ≤ a * t ^ ((d : ℝ) / 2) :=
      mul_nonneg ha.le (Real.rpow_nonneg ht.1 _)
    have ha_le : a * t ^ ((d : ℝ) / 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hpow_le ha.le).trans har
    exact ⟨pow_nonneg (by linarith) n, pow_le_one₀ (by linarith) (by linarith)⟩
  let c : ℝ := (a * (n : ℝ)) ^ (-(2 : ℝ) / d)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (mul_pos ha hn_pos) _
  rw [← intervalIntegral.integral_of_le (sq_nonneg r₀)]
  by_cases hrc : r₀ ^ 2 ≤ c
  · have hle : ∫ t in (0 : ℝ)..(r₀ ^ 2), f t ≤ ∫ _ in (0 : ℝ)..(r₀ ^ 2), (1 : ℝ) :=
      intervalIntegral.integral_mono_on (sq_nonneg r₀) (hf_cont.intervalIntegrable 0 (r₀ ^ 2))
        intervalIntegrable_const fun t ht ↦ (hf_le_one t ht).2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle
    exact hle.trans (hrc.trans (by linarith))
  · push Not at hrc
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 c) (hf_cont.intervalIntegrable c (r₀ ^ 2))]
    have hleft : ∫ t in (0 : ℝ)..c, f t ≤ c := by
      have hle : ∫ t in (0 : ℝ)..c, f t ≤ ∫ _ in (0 : ℝ)..c, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hc_pos.le (hf_cont.intervalIntegrable 0 c)
          intervalIntegrable_const fun t ht ↦ (hf_le_one t ⟨ht.1, ht.2.trans hrc.le⟩).2
      simpa using hle
    have hc_pow : c ^ ((d : ℝ) / 2) = (a * (n : ℝ))⁻¹ := by
      dsimp only [c]
      rw [← Real.rpow_mul (mul_pos ha hn_pos).le,
        show (-(2 : ℝ) / d) * ((d : ℝ) / 2) = -1 by field_simp [hd_pos.ne'],
        Real.rpow_neg_one]
    have hright : ∫ t in c..(r₀ ^ 2), f t ≤ c := by
      have hpt : ∀ t ∈ Set.Icc c (r₀ ^ 2), f t ≤ Real.exp (-(t / c)) := by
        intro t ht
        have ht_pos : 0 < t := hc_pos.trans_le ht.1
        have hbase_le : 1 - a * t ^ ((d : ℝ) / 2) ≤ Real.exp (-(a * t ^ ((d : ℝ) / 2))) := by
          linarith [Real.add_one_le_exp (-(a * t ^ ((d : ℝ) / 2)))]
        have hbase_nn : 0 ≤ 1 - a * t ^ ((d : ℝ) / 2) := by
          have ht0 : t ∈ Set.Icc (0 : ℝ) (r₀ ^ 2) := ⟨ht_pos.le, ht.2⟩
          have ha_le : a * t ^ ((d : ℝ) / 2) ≤ 1 := by
            calc a * t ^ ((d : ℝ) / 2) ≤ a * (r₀ ^ 2) ^ ((d : ℝ) / 2) :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0.1 ht0.2 (by positivity)) ha.le
              _ = a * r₀ ^ d := by
                  congr 1
                  rw [← Real.rpow_natCast r₀ 2, ← Real.rpow_mul hr₀.le]
                  norm_cast
                  rw [show (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by ring, Real.rpow_natCast]
              _ ≤ 1 := har
          linarith
        have hpow_exp : f t ≤ Real.exp (-((n : ℝ) * a * t ^ ((d : ℝ) / 2))) := by
          calc f t ≤ (Real.exp (-(a * t ^ ((d : ℝ) / 2)))) ^ n :=
                pow_le_pow_left₀ hbase_nn hbase_le n
            _ = Real.exp ((n : ℝ) * (-(a * t ^ ((d : ℝ) / 2)))) :=
                (Real.exp_nat_mul _ n).symm
            _ = Real.exp (-((n : ℝ) * a * t ^ ((d : ℝ) / 2))) := by ring_nf
        have hexp_ge : t / c ≤ (n : ℝ) * a * t ^ ((d : ℝ) / 2) := by
          have h1tc : 1 ≤ t / c := (one_le_div hc_pos).mpr ht.1
          have hd2 : (1 : ℝ) ≤ (d : ℝ) / 2 := by
            have : (2 : ℝ) ≤ d := by exact_mod_cast hd
            linarith
          have hrpow_ge : t / c ≤ (t / c) ^ ((d : ℝ) / 2) :=
            Real.self_le_rpow_of_one_le h1tc hd2
          have hdiv_eq : (t / c) ^ ((d : ℝ) / 2) = (n : ℝ) * a * t ^ ((d : ℝ) / 2) := by
            rw [Real.div_rpow ht_pos.le hc_pos.le, hc_pow, div_inv_eq_mul]
            ring
          exact hrpow_ge.trans_eq hdiv_eq
        exact hpow_exp.trans (Real.exp_le_exp.mpr (by linarith))
      have hint_exp : ∫ t in c..(r₀ ^ 2), Real.exp (-(t / c)) =
          c * (Real.exp (-1) - Real.exp (-(r₀ ^ 2 / c))) := by
        let G : ℝ → ℝ := fun t ↦ -c * Real.exp (-(t / c))
        have hG (t : ℝ) (_ : t ∈ Set.uIcc c (r₀ ^ 2)) :
            HasDerivAt G (Real.exp (-(t / c))) t := by
          have h1 : HasDerivAt (fun t : ℝ ↦ -(t / c)) (-c⁻¹) t := by
            simpa [div_eq_mul_inv] using ((hasDerivAt_id t).div_const c).fun_neg
          convert (h1.exp).const_mul (-c) using 1
          field_simp [hc_pos.ne']
        have hc_exp : Continuous (fun t : ℝ ↦ Real.exp (-(t / c))) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
          (hc_exp.intervalIntegrable c (r₀ ^ 2))]
        dsimp only [G]
        rw [div_self hc_pos.ne']
        ring
      have hmono : ∫ t in c..(r₀ ^ 2), f t ≤ ∫ t in c..(r₀ ^ 2), Real.exp (-(t / c)) :=
        intervalIntegral.integral_mono_on hrc.le (hf_cont.intervalIntegrable c (r₀ ^ 2))
          ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(t / c))).intervalIntegrable c
            (r₀ ^ 2)) hpt
      rw [hint_exp] at hmono
      have hexp_le : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have hexp_pos : 0 ≤ Real.exp (-(r₀ ^ 2 / c)) := (Real.exp_pos _).le
      calc ∫ t in c..(r₀ ^ 2), f t
          ≤ c * (Real.exp (-1) - Real.exp (-(r₀ ^ 2 / c))) := hmono
        _ ≤ c * 1 := mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
        _ = c := mul_one c
    linarith

/-- Sharp repaired nearest-overlap-neighbor squared-distance bound for all $d \ge 1$ and $n \ge 1$
under overlap cone regularity `OverlapConeLowerBound P_X π_b x α b r₀` and diameter bound
`dist x y ≤ D` for $P_X$-a.e. overlap point $y$. -/
theorem expected_nnOverlapDistSq_le {d n : ℕ} [NeZero d]
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_X]
    {π_b : EuclideanSpace ℝ (Fin d) → ℝ} (hπb : Measurable π_b)
    (x : EuclideanSpace ℝ (Fin d)) {α b r₀ D : ℝ}
    (hα : 0 < α) (hb : 0 < b) (hr₀ : 0 < r₀) (hr₀D : r₀ ≤ D)
    (hcone : OverlapConeLowerBound P_X π_b x α b r₀)
    (hdiam : ∀ᵐ y ∂P_X, 0 < π_b y → dist x y ≤ D)
    (hn : 1 ≤ n) :
    ∫ X : Fin n → EuclideanSpace ℝ (Fin d),
        nnOverlapDistSq π_b X x D ∂(Measure.pi fun _ ↦ P_X) ≤
      2 * (α * unitBallVol d * b * n) ^ (-(2 : ℝ) / d) +
        D ^ 2 * (1 - α * unitBallVol d * b * r₀ ^ d) ^ n := by
  let P_pi : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ P_X
  let f : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun X ↦ nnOverlapDistSq π_b X x D
  have ha : 0 < α * unitBallVol d * b := mul_pos (mul_pos hα (unitBallVol_pos d)) hb
  have hD_nonneg : 0 ≤ D := hr₀.le.trans hr₀D
  have har_le : α * unitBallVol d * b * r₀ ^ d ≤ 1 := by
    have hcone_r₀ := (overlapConeLowerBound_iff.mp hcone) r₀ ⟨hr₀.le, le_rfl⟩
    have hle1 : P_X.real {y | dist x y ≤ r₀ ∧ 0 < π_b y} ≤ 1 :=
      measureReal_le_one
    exact hcone_r₀.trans hle1
  have hf_meas : Measurable f := measurable_nnOverlapDistSq hπb n x D
  have hae_le : ∀ᵐ X ∂P_pi, f X ≤ D ^ 2 := by
    have hae_coord : ∀ᵐ X ∂P_pi, ∀ j : Fin n, 0 < π_b (X j) → dist x (X j) ≤ D :=
      ae_all_iff.mpr fun j ↦
        (measurePreserving_eval (fun _ ↦ P_X) j).quasiMeasurePreserving.ae hdiam
    filter_upwards [hae_coord] with X hX
    by_cases hov : ∃ j : Fin n, 0 < π_b (X j)
    · rcases hov with ⟨j, hj⟩
      exact (nnOverlapDistSq_le_sq_of_mem π_b hj).trans (pow_le_pow_left₀ dist_nonneg (hX j hj) 2)
    · exact (nnOverlapDistSq_eq_fallback_sq π_b x D (fun j hj ↦ hov ⟨j, hj⟩)).le
  have hf_int : Integrable f P_pi := by
    refine (integrable_const (D ^ 2)).mono hf_meas.aestronglyMeasurable ?_
    filter_upwards [hae_le] with X hX
    rw [Real.norm_eq_abs, abs_of_nonneg (nnOverlapDistSq_nonneg π_b X x D),
      Real.norm_of_nonneg (sq_nonneg D)]
    exact hX
  have hf_nn : 0 ≤ᵐ[P_pi] f := Eventually.of_forall fun X ↦ nnOverlapDistSq_nonneg π_b X x D
  have hlayer : ∫ X, f X ∂P_pi =
      ∫ t in Set.Ioc 0 (D ^ 2), P_pi.real {X | t < f X} := by
    rw [hf_int.integral_eq_integral_Ioc_meas_le hf_nn hae_le]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [meas_le_ae_eq_meas_lt P_pi volume f] with t ht _
    exact congrArg ENNReal.toReal ht
  have hr₀D_sq : r₀ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hr₀.le hr₀D 2
  have htail_bound : ∀ t ∈ Set.Ioo (0 : ℝ) (D ^ 2), ∀ r ∈ Set.Icc 0 r₀,
      r ^ 2 ≤ t → P_pi.real {X | t < f X} ≤ (1 - α * unitBallVol d * b * r ^ d) ^ n := by
    intro t ht r hr hr_le
    let B : Set (EuclideanSpace ℝ (Fin d)) := {y | dist x y ≤ r ∧ 0 < π_b y}
    have hB_eq : B = {y | dist x y ≤ r} ∩ overlapSet π_b := by
      ext y; simp [B, mem_overlapSet_iff]
    have hB_meas : MeasurableSet B := by
      rw [hB_eq]
      exact (measurableSet_le (continuous_const.dist continuous_id).measurable
        measurable_const).inter (measurableSet_overlapSet hπb)
    have hsub : {X : Fin n → EuclideanSpace ℝ (Fin d) | t < f X} ⊆ Set.univ.pi (fun _ ↦ Bᶜ) := by
      intro X hX j _ hmem
      have hlt_dist := (lt_nnOverlapDistSq_iff ht.2).mp hX j hmem.2
      have hsq : dist x (X j) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hmem.1 2
      linarith
    have hpi_meas : P_pi (Set.univ.pi fun _ : Fin n ↦ Bᶜ) = (P_X Bᶜ) ^ n := by
      dsimp only [P_pi]
      rw [Measure.pi_pi]
      simp
    have hB_compl : P_X.real Bᶜ = 1 - P_X.real B := by
      rw [measureReal_compl hB_meas, measureReal_def, measure_univ, ENNReal.toReal_one]
    have hcomp_nonneg : 0 ≤ P_X.real Bᶜ := measureReal_nonneg
    have hcomp_le : P_X.real Bᶜ ≤ 1 - α * unitBallVol d * b * r ^ d := by
      rw [hB_compl]
      linarith [overlapConeLowerBound_iff.mp hcone r hr]
    calc P_pi.real {X | t < f X}
        ≤ P_pi.real (Set.univ.pi fun _ : Fin n ↦ Bᶜ) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ = (P_X.real Bᶜ) ^ n := by
          rw [measureReal_def, hpi_meas, ENNReal.toReal_pow, ← measureReal_def]
      _ ≤ (1 - α * unitBallVol d * b * r ^ d) ^ n :=
          pow_le_pow_left₀ hcomp_nonneg hcomp_le n
  have hI_int : IntegrableOn (fun t : ℝ ↦ P_pi.real {X | t < f X}) (Set.Ioc 0 (D ^ 2)) := by
    have hmeas_anti : Antitone (fun t : ℝ ↦ P_pi.real {X | t < f X}) := fun s t hst ↦
      measureReal_mono (fun X hX ↦ hst.trans_lt hX) (measure_ne_top _ _)
    exact IntegrableOn.of_bound measure_Ioc_lt_top hmeas_anti.measurable.aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
  have hsplit : ∫ t in Set.Ioc 0 (D ^ 2), P_pi.real {X | t < f X} =
      (∫ t in Set.Ioc 0 (r₀ ^ 2), P_pi.real {X | t < f X}) +
        (∫ t in Set.Ioc (r₀ ^ 2) (D ^ 2), P_pi.real {X | t < f X}) := by
    rw [← intervalIntegral.integral_of_le (sq_nonneg D),
      ← intervalIntegral.integral_of_le (sq_nonneg r₀),
      ← intervalIntegral.integral_of_le hr₀D_sq]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (sq_nonneg r₀)).mpr
        (hI_int.mono_set (Set.Ioc_subset_Ioc_right hr₀D_sq)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr₀D_sq).mpr
        (hI_int.mono_set (Set.Ioc_subset_Ioc_left (sq_nonneg r₀))))).symm
  have hmain_int : ∫ t in Set.Ioc 0 (r₀ ^ 2), P_pi.real {X | t < f X} ≤
      2 * (α * unitBallVol d * b * n) ^ (-(2 : ℝ) / d) := by
    have hcont_g : Continuous (fun t : ℝ ↦ (1 - α * unitBallVol d * b * t ^ ((d : ℝ) / 2)) ^ n) :=
      ((continuous_const.sub (continuous_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)))).pow n)
    have hmono : ∫ t in Set.Ioc 0 (r₀ ^ 2), P_pi.real {X | t < f X} ≤
        ∫ t in Set.Ioc 0 (r₀ ^ 2), (1 - α * unitBallVol d * b * t ^ ((d : ℝ) / 2)) ^ n := by
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_on
        (hI_int.mono_set (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right hr₀D_sq)))
        (hcont_g.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        measurableSet_Ioo fun t ht ↦ ?_
      have hsqrt_mem : √t ∈ Set.Icc 0 r₀ :=
        ⟨Real.sqrt_nonneg t, (Real.sqrt_le_sqrt ht.2.le).trans_eq (Real.sqrt_sq hr₀.le)⟩
      have hpow_eq : (√t) ^ d = t ^ ((d : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)) d, ← Real.rpow_mul ht.1.le]
        ring_nf
      have hbd :=
        htail_bound t ⟨ht.1, ht.2.trans_le hr₀D_sq⟩ (√t) hsqrt_mem (Real.sq_sqrt ht.1.le).le
      rwa [hpow_eq] at hbd
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d) : 1 ≤ d) with hd1 | hd2
    · subst hd1
      have har1 : α * unitBallVol 1 * b * r₀ ≤ 1 := by simpa using har_le
      have hmono' : ∫ t in Set.Ioc 0 (r₀ ^ 2), P_pi.real {X | t < f X} ≤
          ∫ t in Set.Ioc 0 (r₀ ^ 2), (1 - α * unitBallVol 1 * b * t ^ ((1 : ℝ) / 2)) ^ n := by
        simpa using hmono
      have h1d := integral_Ioc_one_sub_sqrt_pow_le ha hr₀ har1 hn
      simpa using hmono'.trans h1d
    · exact hmono.trans (integral_Ioc_one_sub_rpow_le hd2 ha hr₀ har_le hn)
  have htail_int : ∫ t in Set.Ioc (r₀ ^ 2) (D ^ 2), P_pi.real {X | t < f X} ≤
      D ^ 2 * (1 - α * unitBallVol d * b * r₀ ^ d) ^ n := by
    rw [integral_Ioc_eq_integral_Ioo]
    have hconst : ∫ _ in Set.Ioo (r₀ ^ 2) (D ^ 2),
        (1 - α * unitBallVol d * b * r₀ ^ d) ^ n =
        (D ^ 2 - r₀ ^ 2) * (1 - α * unitBallVol d * b * r₀ ^ d) ^ n := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
        max_eq_left (sub_nonneg.mpr hr₀D_sq)]
    have hmono : ∫ t in Set.Ioo (r₀ ^ 2) (D ^ 2), P_pi.real {X | t < f X} ≤
        ∫ _ in Set.Ioo (r₀ ^ 2) (D ^ 2), (1 - α * unitBallVol d * b * r₀ ^ d) ^ n :=
      setIntegral_mono_on
        (hI_int.mono_set (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_left (sq_nonneg r₀))))
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun t ht ↦
          htail_bound t ⟨(sq_nonneg r₀).trans_lt ht.1, ht.2⟩ r₀ ⟨hr₀.le, le_rfl⟩ ht.1.le
    calc ∫ t in Set.Ioo (r₀ ^ 2) (D ^ 2), P_pi.real {X | t < f X}
        ≤ (D ^ 2 - r₀ ^ 2) * (1 - α * unitBallVol d * b * r₀ ^ d) ^ n := hmono.trans_eq hconst
      _ ≤ D ^ 2 * (1 - α * unitBallVol d * b * r₀ ^ d) ^ n :=
          mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg r₀))
            (pow_nonneg (sub_nonneg.mpr har_le) n)
  rw [hlayer, hsplit]
  exact add_le_add hmain_int htail_int

end Lemma4Repaired

end

end Papers.arxiv_2305_11812
