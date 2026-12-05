module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, "Prime Hasse principles via
   Diophantine second moments", arXiv:2304.08674, https://arxiv.org/abs/2304.08674, DOI:
   https://doi.org/10.56994/JAMR.003.001.001. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08674.Archimedean

import PaperLib.Analysis.Fourier.CompactPoissonResidue
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Archimedean Moment Identities and Poisson Quadrature (§2.2)

This module formalizes the second half of Section 2.2 ("Archimedean work") of Victor Y. Wang,
*Prime Hasse principles via Diophantine second moments* (`arXiv:2304.08674v1`,
`main.tex` lines 930--1031), together with the 3D $L^2$ Poisson
quadrature estimate from Section 2.3 (`main.tex` lines 1149--1154), proved under standard Lean
axioms:

1. **Archimedean local moment identities and polynomial bound** (Proposition 2.11):
   `tendsto_sixCubesRealDensity_tensorSquareWeight`, `integral_fiberRealDensity_sq_one`,
   `inv_cube_mul_integral_fiberRealDensity_sq`,
   `integral_mul_fiberRealDensity_sumThreeCubes_one`,
   `inv_cube_mul_integral_div_mul_fiberRealDensity`,
   `sixCubesRealDensity_tensorSquareWeight_nonneg`, and
   `exists_sixCubesRealDensity_tensorSquareWeight_le`.
2. **Dense residue-class Poisson quadrature** (Proposition 2.12, eqs. `(2.14)`--`(2.15)`):
   `exists_abs_tsum_fiberRealDensity_sq_sub_le`,
   `exists_abs_tsum_fiberRealDensity_sq_sub_le_zmod`,
   `exists_abs_tsum_mul_fiberRealDensity_sub_le`,
   `exists_abs_tsum_mul_fiberRealDensity_sub_le_zmod`,
   `exists_poisson_quadrature_fiberRealDensity`, and
   `exists_poisson_quadrature_fiberRealDensity_zmod`.
3. **3D $L^2$ Poisson quadrature along congruence classes** (`main.tex:1149--1154`):
   `exists_abs_tsum_sq_modEq_sub_l2NormSq_le` and
   `exists_abs_tsum_sq_zmod_sub_l2NormSq_le`.

## Main declarations

- `Papers.arxiv_2304_08674.tendsto_sixCubesRealDensity_tensorSquareWeight`,
  `Papers.arxiv_2304_08674.integral_fiberRealDensity_sq_one`,
  `Papers.arxiv_2304_08674.inv_cube_mul_integral_fiberRealDensity_sq`,
  `Papers.arxiv_2304_08674.integral_mul_fiberRealDensity_sumThreeCubes_one`,
  `Papers.arxiv_2304_08674.inv_cube_mul_integral_div_mul_fiberRealDensity`,
  `Papers.arxiv_2304_08674.sixCubesRealDensity_tensorSquareWeight_nonneg`,
  `Papers.arxiv_2304_08674.exists_sixCubesRealDensity_tensorSquareWeight_le`.
- `Papers.arxiv_2304_08674.exists_abs_tsum_fiberRealDensity_sq_sub_le`,
  `Papers.arxiv_2304_08674.exists_abs_tsum_fiberRealDensity_sq_sub_le_zmod`,
  `Papers.arxiv_2304_08674.exists_abs_tsum_mul_fiberRealDensity_sub_le`,
  `Papers.arxiv_2304_08674.exists_abs_tsum_mul_fiberRealDensity_sub_le_zmod`,
  `Papers.arxiv_2304_08674.exists_poisson_quadrature_fiberRealDensity`,
  `Papers.arxiv_2304_08674.exists_poisson_quadrature_fiberRealDensity_zmod`.
- `Papers.arxiv_2304_08674.exists_abs_tsum_sq_modEq_sub_l2NormSq_le`,
  `Papers.arxiv_2304_08674.exists_abs_tsum_sq_zmod_sub_l2NormSq_le`.

## Source correspondence

* `arXiv:2304.08674v1` (`main.tex`):
  - `\label{PROP:real-local-probabilistic-calculation}` (`main.tex:930--973`):
    `tendsto_sixCubesRealDensity_tensorSquareWeight`, `integral_fiberRealDensity_sq_one`,
    `inv_cube_mul_integral_fiberRealDensity_sq`,
    `integral_mul_fiberRealDensity_sumThreeCubes_one`,
    `inv_cube_mul_integral_div_mul_fiberRealDensity`,
    `sixCubesRealDensity_tensorSquareWeight_nonneg`,
    `exists_sixCubesRealDensity_tensorSquareWeight_le`.
  - `\label{PROP:replace-dense-sum-with-integral}` (`main.tex:975--1030`):
    `exists_abs_tsum_fiberRealDensity_sq_sub_le`,
    `exists_abs_tsum_fiberRealDensity_sq_sub_le_zmod`,
    `exists_abs_tsum_mul_fiberRealDensity_sub_le`,
    `exists_abs_tsum_mul_fiberRealDensity_sub_le_zmod`,
    `exists_poisson_quadrature_fiberRealDensity`,
    `exists_poisson_quadrature_fiberRealDensity_zmod`.
  - `\label{THM:conditional-variance-evalulation-over-primes}` (`main.tex:1149--1154`):
    `exists_abs_tsum_sq_modEq_sub_l2NormSq_le`,
    `exists_abs_tsum_sq_zmod_sub_l2NormSq_le`.

## Formalization Notes

None.
-/

public section

open Diophantine Filter Finset Function MeasureTheory
open scoped ContDiff Topology

namespace Papers.arxiv_2304_08674

/-! ### 1. Pure $L^2$ and Mixed $L^1$ Archimedean Moments (Proposition 2.11) -/

private noncomputable def pairToSixMeasurableEquiv :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) ≃ᵐ (Fin 6 → ℝ) :=
  ((MeasurableEquiv.sumPiEquivProdPi fun _ : Fin 3 ⊕ Fin 3 ↦ ℝ).symm).trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin 6 ↦ ℝ) finSumFinEquiv)

private lemma pairToSixMeasurableEquiv_apply (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    pairToSixMeasurableEquiv p = appendThree p.1 p.2 := by
  ext k
  refine Fin.addCases (m := 3) (n := 3)
    (motive := fun k ↦ pairToSixMeasurableEquiv p k = appendThree p.1 p.2 k) ?_ ?_ k
  · intro i
    have hL : (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (Sum.inl i) = Fin.castAdd 3 i :=
      finSumFinEquiv_apply_left i
    have hLHS : pairToSixMeasurableEquiv p (Fin.castAdd 3 i) = p.1 i := by
      change (MeasurableEquiv.piCongrLeft (fun _ : Fin 6 ↦ ℝ) finSumFinEquiv)
          ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 3 ⊕ Fin 3 ↦ ℝ)).symm p)
          (Fin.castAdd 3 i) = p.1 i
      rw [← hL, MeasurableEquiv.coe_piCongrLeft, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
        Equiv.piCongrLeft_sumInl (fun _ : Fin 6 ↦ ℝ) finSumFinEquiv p.1 p.2 i]
    exact hLHS.trans (appendThree_castAdd p.1 p.2 i).symm
  · intro j
    have hR : (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (Sum.inr j) = Fin.natAdd 3 j :=
      finSumFinEquiv_apply_right j
    have hnat : Fin.natAdd 3 j = j.addNat 3 := by ext; simp [Fin.addNat]
    have hLHS : pairToSixMeasurableEquiv p (Fin.natAdd 3 j) = p.2 j := by
      change (MeasurableEquiv.piCongrLeft (fun _ : Fin 6 ↦ ℝ) finSumFinEquiv)
          ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 3 ⊕ Fin 3 ↦ ℝ)).symm p)
          (Fin.natAdd 3 j) = p.2 j
      rw [← hR, MeasurableEquiv.coe_piCongrLeft, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
        Equiv.piCongrLeft_sumInr (fun _ : Fin 6 ↦ ℝ) finSumFinEquiv p.1 p.2 j]
    exact hLHS.trans (by rw [hnat, appendThree_addNat])

private lemma measurePreserving_pairToSix :
    MeasurePreserving pairToSixMeasurableEquiv volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin 6 ↦ ℝ)
    (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6)).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 3 ⊕ Fin 3 ↦ ℝ))

private lemma continuous_sumThreeCubes_real : Continuous (sumThreeCubes (R := ℝ)) := by
  rw [show (sumThreeCubes (R := ℝ)) = fun y ↦ y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 from
    funext sumThreeCubes_def]
  exact (((continuous_apply 0).pow 3).add ((continuous_apply 1).pow 3)).add
    ((continuous_apply 2).pow 3)

private lemma continuous_sixCubesForm_real : Continuous (sixCubesForm (R := ℝ)) := by
  rw [show (sixCubesForm (R := ℝ)) =
      fun x ↦ sumThreeCubes (firstThree x) - sumThreeCubes (lastThree x) from
    funext fun x ↦ sixCubesForm_def x]
  have hf : Continuous (firstThree (α := ℝ)) := by
    rw [show (firstThree (α := ℝ)) = fun x i ↦ x (Fin.castAdd 3 i) from
      funext firstThree_def]
    exact continuous_pi fun i ↦ continuous_apply (Fin.castAdd 3 i)
  have hl : Continuous (lastThree (α := ℝ)) := by
    rw [show (lastThree (α := ℝ)) = fun x i ↦ x (i.addNat 3) from
      funext lastThree_def]
    exact continuous_pi fun i ↦ continuous_apply (i.addNat 3)
  exact (continuous_sumThreeCubes_real.comp hf).sub (continuous_sumThreeCubes_real.comp hl)

private lemma tendsto_icc_average_of_continuous {H : ℝ → ℝ} (hH : Continuous H) (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ (2 * ε)⁻¹ * ∫ t in Set.Icc (-ε) ε, H (c + t))
      (𝓝[>] (0 : ℝ)) (𝓝 (H c)) := by
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp (hH.continuousAt (x := c))
    (η / 2) (half_pos hη)
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  have hε0 : 0 < ε := hε.1
  have hvol : volume.real (Set.Icc (-ε) ε) = 2 * ε := by
    rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hconst : (2 * ε)⁻¹ * (∫ _t in Set.Icc (-ε) ε, H c) = H c := by
    rw [setIntegral_const, smul_eq_mul, hvol, inv_mul_cancel_left₀ (by positivity)]
  have hint1 : IntegrableOn (fun t ↦ H (c + t)) (Set.Icc (-ε) ε) :=
    (hH.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_Icc
  rw [Real.dist_eq, ← hconst, ← mul_sub,
    ← integral_sub hint1 continuousOn_const.integrableOn_Icc, abs_mul, abs_of_pos (by positivity)]
  have hbound : ‖∫ t in Set.Icc (-ε) ε, (H (c + t) - H c)‖ ≤
      (η / 2) * volume.real (Set.Icc (-ε) ε) := by
    refine norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top fun t ht ↦ ?_
    have hdist : dist (c + t) c < r := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_lt]
      exact ⟨by linarith [ht.1, hε.2], by linarith [ht.2, hε.2]⟩
    exact (Real.dist_eq _ _ ▸ hball hdist).le
  rw [Real.norm_eq_abs, hvol] at hbound
  calc (2 * ε)⁻¹ * |∫ t in Set.Icc (-ε) ε, (H (c + t) - H c)|
      ≤ (2 * ε)⁻¹ * ((η / 2) * (2 * ε)) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = η / 2 := by field_simp
    _ < η := half_lt_self hη

private lemma tendsto_sixCubesRealDensity_and_mixed {ν : (Fin 3 → ℝ) → ℝ}
    (hν : ContDiff ℝ ∞ ν) (hsupp : HasCompactSupport ν) (h0 : (0 : Fin 3 → ℝ) ∉ tsupport ν) :
    Tendsto
      (fun ε : ℝ ↦ (2 * ε)⁻¹ * ∫ x in {x : Fin 6 → ℝ | |sixCubesForm x| ≤ ε},
        tensorSquareWeight ν x)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z : Fin 3 → ℝ, ν z * fiberRealDensity (sumThreeCubes z) ν 1)) := by
  let F : ℝ → (Fin 3 → ℝ) → ℝ := fun ε z ↦
    ν z * ((2 * ε)⁻¹ * ∫ y in {y : Fin 3 → ℝ | |sumThreeCubes y - sumThreeCubes z| ≤ ε}, ν y)
  have hF_eq : ∀ ε : ℝ,
      (2 * ε)⁻¹ * ∫ x in {x : Fin 6 → ℝ | |sixCubesForm x| ≤ ε}, tensorSquareWeight ν x =
        ∫ z : Fin 3 → ℝ, F ε z := fun ε ↦ by
    set S₆ : Set (Fin 6 → ℝ) := {x : Fin 6 → ℝ | |sixCubesForm x| ≤ ε}
    have hS₆_m : MeasurableSet S₆ :=
      (isClosed_le continuous_sixCubesForm_real.abs continuous_const).measurableSet
    have hw_int : Integrable (S₆.indicator (tensorSquareWeight ν)) :=
      ((contDiff_tensorSquareWeight hν).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_tensorSquareWeight hsupp)).indicator hS₆_m
    have hp_int : Integrable
        (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
          S₆.indicator (tensorSquareWeight ν) (pairToSixMeasurableEquiv p)) (volume.prod volume) :=
      Measure.volume_eq_prod (Fin 3 → ℝ) (Fin 3 → ℝ) ▸
        measurePreserving_pairToSix.integrable_comp_of_integrable hw_int
    have hpre : ∀ y z : Fin 3 → ℝ,
        S₆.indicator (tensorSquareWeight ν) (appendThree y z) =
          ({u : Fin 3 → ℝ | |sumThreeCubes u - sumThreeCubes z| ≤ ε}.indicator
            (fun u ↦ ν u * ν z) y) := fun y z ↦ by
      have hmem : appendThree y z ∈ S₆ ↔ |sumThreeCubes y - sumThreeCubes z| ≤ ε := by
        simp [S₆, sixCubesForm_appendThree]
      by_cases hyz : |sumThreeCubes y - sumThreeCubes z| ≤ ε
      · rw [Set.indicator_of_mem (hmem.mpr hyz), Set.indicator_of_mem hyz,
          tensorSquareWeight_apply, firstThree_appendThree, lastThree_appendThree]
      · rw [Set.indicator_of_notMem (mt hmem.mp hyz), Set.indicator_of_notMem hyz]
    rw [← integral_indicator hS₆_m, ← measurePreserving_pairToSix.integral_comp'
        (S₆.indicator (tensorSquareWeight ν)),
      Measure.volume_eq_prod, integral_prod_symm _ hp_int]
    simp_rw [pairToSixMeasurableEquiv_apply, hpre]
    have hint_eq : ∀ z : Fin 3 → ℝ,
        (∫ y : Fin 3 → ℝ,
          ({u : Fin 3 → ℝ | |sumThreeCubes u - sumThreeCubes z| ≤ ε}.indicator
            (fun u ↦ ν u * ν z) y)) =
          ν z * ∫ y in {y : Fin 3 → ℝ | |sumThreeCubes y - sumThreeCubes z| ≤ ε}, ν y := by
      intro z
      have hm : MeasurableSet {u : Fin 3 → ℝ | |sumThreeCubes u - sumThreeCubes z| ≤ ε} :=
        (isClosed_le (continuous_sumThreeCubes_real.sub continuous_const).abs
          continuous_const).measurableSet
      rw [integral_indicator hm, integral_mul_const, mul_comm]
    simp_rw [hint_eq, F, ← integral_const_mul, mul_left_comm]
  simp_rw [hF_eq]
  obtain ⟨M, _, hM⟩ := exists_abs_thickening_integral_le hν hsupp h0
  have hF_meas : ∀ ε : ℝ, AEStronglyMeasurable (F ε) volume := fun ε ↦ by
    set S₆ : Set (Fin 6 → ℝ) := {x : Fin 6 → ℝ | |sixCubesForm x| ≤ ε}
    have hS₆_m : MeasurableSet S₆ :=
      (isClosed_le continuous_sixCubesForm_real.abs continuous_const).measurableSet
    have h1 : Integrable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        S₆.indicator (tensorSquareWeight ν) (pairToSixMeasurableEquiv p)) (volume.prod volume) :=
      Measure.volume_eq_prod (Fin 3 → ℝ) (Fin 3 → ℝ) ▸
        measurePreserving_pairToSix.integrable_comp_of_integrable
          (((contDiff_tensorSquareWeight hν).continuous.integrable_of_hasCompactSupport
            (hasCompactSupport_tensorSquareWeight hsupp)).indicator hS₆_m)
    have hprod_meas := (h1.integral_prod_left.aestronglyMeasurable).const_mul (2 * ε)⁻¹
    refine hprod_meas.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [F]
    have hm : MeasurableSet {u : Fin 3 → ℝ | |sumThreeCubes u - sumThreeCubes z| ≤ ε} :=
      (isClosed_le (continuous_sumThreeCubes_real.sub continuous_const).abs
        continuous_const).measurableSet
    have hmem_fn : ∀ y : Fin 3 → ℝ,
        S₆.indicator (tensorSquareWeight ν) (pairToSixMeasurableEquiv (z, y)) =
          ({u : Fin 3 → ℝ | |sumThreeCubes u - sumThreeCubes z| ≤ ε}.indicator
            (fun u ↦ ν z * ν u) y) := fun y ↦ by
      rw [pairToSixMeasurableEquiv_apply]
      have hmem : appendThree z y ∈ S₆ ↔ |sumThreeCubes y - sumThreeCubes z| ≤ ε := by
        simp [S₆, sixCubesForm_appendThree, abs_sub_comm]
      by_cases hzy : |sumThreeCubes y - sumThreeCubes z| ≤ ε
      · rw [Set.indicator_of_mem (hmem.mpr hzy), Set.indicator_of_mem hzy,
          tensorSquareWeight_apply, firstThree_appendThree, lastThree_appendThree]
      · rw [Set.indicator_of_notMem (mt hmem.mp hzy), Set.indicator_of_notMem hzy]
    simp_rw [hmem_fn]
    rw [integral_indicator hm, integral_const_mul]; ring
  refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ M * |ν z|)
    (Filter.Eventually.of_forall hF_meas) ?_
    ((hν.continuous.integrable_of_hasCompactSupport hsupp).abs.const_mul M) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine Filter.Eventually.of_forall fun z ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, mul_comm M |ν z|]
    exact mul_le_mul_of_nonneg_left (hM hε (sumThreeCubes z)) (abs_nonneg _)
  · refine Filter.Eventually.of_forall fun z ↦ ?_
    exact tendsto_const_nhds.mul (tendsto_fiberRealDensity_one hν hsupp h0 (sumThreeCubes z))

/-- Convergence of the $\varepsilon$-thickening limit defining $\sigma_{\infty, \nu^{\otimes 2}}$
and equality with the mixed $L^1$ moment. -/
theorem tendsto_sixCubesRealDensity_tensorSquareWeight {ν : (Fin 3 → ℝ) → ℝ}
    (hν : ContDiff ℝ ∞ ν) (hsupp : HasCompactSupport ν) (h0 : (0 : Fin 3 → ℝ) ∉ tsupport ν) :
    Tendsto
      (fun ε : ℝ ↦ (2 * ε)⁻¹ * ∫ x in {x : Fin 6 → ℝ | |sixCubesForm x| ≤ ε},
        tensorSquareWeight ν x)
      (𝓝[>] (0 : ℝ)) (𝓝 (sixCubesRealDensity (tensorSquareWeight ν))) := by
  have ht := tendsto_sixCubesRealDensity_and_mixed hν hsupp h0
  rw [sixCubesRealDensity_def]
  exact ht.limUnder_eq.symm ▸ ht

/-- Mixed $L^1$ moment at unit scale:
$\int_{\mathbb{R}^3} \nu(z) \sigma_{\infty, F_0(z), \nu}(1)\,dz = \sigma_{\infty, \nu^{\otimes 2}}$.
-/
theorem integral_mul_fiberRealDensity_sumThreeCubes_one {ν : (Fin 3 → ℝ) → ℝ}
    (hν : ContDiff ℝ ∞ ν) (hsupp : HasCompactSupport ν) (h0 : (0 : Fin 3 → ℝ) ∉ tsupport ν) :
    ∫ z : Fin 3 → ℝ, ν z * fiberRealDensity (sumThreeCubes z) ν 1 =
      sixCubesRealDensity (tensorSquareWeight ν) := by
  rw [sixCubesRealDensity_def]
  exact (tendsto_sixCubesRealDensity_and_mixed hν hsupp h0).limUnder_eq.symm

/-- Mixed $L^1$ moment at arbitrary positive scale $X > 0$:
$X^{-3} \int_{\mathbb{R}^3} \nu(z / X) \sigma_{\infty, F_0(z), \nu}(X)\,dz =
\sigma_{\infty, \nu^{\otimes 2}}$. -/
theorem inv_cube_mul_integral_div_mul_fiberRealDensity {ν : (Fin 3 → ℝ) → ℝ}
    (hν : ContDiff ℝ ∞ ν) (hsupp : HasCompactSupport ν) (h0 : (0 : Fin 3 → ℝ) ∉ tsupport ν)
    {X : ℝ} (hX : 0 < X) :
    (X ^ 3)⁻¹ *
        ∫ z : Fin 3 → ℝ, ν (fun i ↦ z i / X) * fiberRealDensity (sumThreeCubes z) ν X =
      sixCubesRealDensity (tensorSquareWeight ν) := by
  let g : (Fin 3 → ℝ) → ℝ := fun u ↦ ν u * fiberRealDensity (sumThreeCubes u) ν 1
  have hfn : (fun z : Fin 3 → ℝ ↦ ν (fun i ↦ z i / X) * fiberRealDensity (sumThreeCubes z) ν X) =
      fun z ↦ g (X⁻¹ • z) := by
    ext z
    have hsm : (X⁻¹ • z) = fun i ↦ z i / X := by ext i; simp [div_eq_inv_mul]
    simp only [g, hsm]
    rw [fiberRealDensity_eq_div_cube ν hX]
    congr 2
    have hcube : sumThreeCubes (fun i ↦ z i / X) = sumThreeCubes z / X ^ 3 := by
      rw [show (fun i ↦ z i / X) = X⁻¹ • z from hsm.symm, sumThreeCubes_smul]
      ring
    exact hcube.symm
  rw [hfn, Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin 3 → ℝ))) g hX.le,
    show Module.finrank ℝ (Fin 3 → ℝ) = 3 by simp, smul_eq_mul,
    inv_mul_cancel_left₀ (pow_ne_zero 3 hX.ne')]
  exact integral_mul_fiberRealDensity_sumThreeCubes_one hν hsupp h0

/-- Pure $L^2$ moment at unit scale:
$\int_{\mathbb{R}} \sigma_{\infty, t, \nu}(1)^2\,dt = \sigma_{\infty, \nu^{\otimes 2}}$. -/
theorem integral_fiberRealDensity_sq_one {ν : (Fin 3 → ℝ) → ℝ} (hν : ContDiff ℝ ∞ ν)
    (hsupp : HasCompactSupport ν) (h0 : (0 : Fin 3 → ℝ) ∉ tsupport ν) :
    ∫ t : ℝ, (fiberRealDensity t ν 1) ^ 2 = sixCubesRealDensity (tensorSquareWeight ν) := by
  let h : ℝ → ℝ := fun t ↦ fiberRealDensity t ν 1
  have hh_cd : ContDiff ℝ ∞ h := contDiff_fiberRealDensity_one hν hsupp h0
  have hh_cs : HasCompactSupport h := hasCompactSupport_fiberRealDensity_one hsupp h0
  have hh_int : Integrable h := hh_cd.continuous.integrable_of_hasCompactSupport hh_cs
  have hν_int : Integrable ν := hν.continuous.integrable_of_hasCompactSupport hsupp
  obtain ⟨M, _, hMb⟩ := exists_abs_thickening_integral_le hν hsupp h0
  obtain ⟨K, hKb⟩ := (hh_cs.isCompact_range hh_cd.continuous).isBounded.exists_norm_le
  set Kpos : ℝ := max K 0
  have hh_bd : ∀ t : ℝ, |h t| ≤ Kpos := fun t ↦
    (Real.norm_eq_abs _ ▸ hKb (h t) (Set.mem_range_self t)).trans (le_max_left K 0)
  let I₁ : ℝ → ℝ := fun ε ↦
    ∫ t : ℝ, h t * ((2 * ε)⁻¹ * ∫ y in {y : Fin 3 → ℝ | |sumThreeCubes y - t| ≤ ε}, ν y)
  let I₂ : ℝ → ℝ := fun ε ↦
    ∫ y : Fin 3 → ℝ, ν y * ((2 * ε)⁻¹ * ∫ s in Set.Icc (-ε) ε, h (sumThreeCubes y + s))
  have hFubini : ∀ {ε : ℝ}, 0 < ε → I₁ ε = I₂ ε := fun {ε} _ ↦ by
    set S : Set ((Fin 3 → ℝ) × ℝ) := {p | |sumThreeCubes p.1 - p.2| ≤ ε}
    have hS_m : MeasurableSet S :=
      (isClosed_le (continuous_sumThreeCubes_real.comp continuous_fst |>.sub
        continuous_snd).abs continuous_const).measurableSet
    have hprod_int : Integrable (S.indicator fun p : (Fin 3 → ℝ) × ℝ ↦ ν p.1 * h p.2)
        (volume.prod volume) :=
      (hν_int.mul_prod hh_int).indicator hS_m
    have heq_y : ∀ t : ℝ,
        (∫ y : Fin 3 → ℝ, S.indicator (fun p : (Fin 3 → ℝ) × ℝ ↦ ν p.1 * h p.2) (y, t)) =
          h t * ∫ y in {y : Fin 3 → ℝ | |sumThreeCubes y - t| ≤ ε}, ν y := fun t ↦ by
      have hm : MeasurableSet {y : Fin 3 → ℝ | |sumThreeCubes y - t| ≤ ε} :=
        (isClosed_le (continuous_sumThreeCubes_real.sub continuous_const).abs
          continuous_const).measurableSet
      have hind : (fun y : Fin 3 → ℝ ↦
            S.indicator (fun p : (Fin 3 → ℝ) × ℝ ↦ ν p.1 * h p.2) (y, t)) =
          {y : Fin 3 → ℝ | |sumThreeCubes y - t| ≤ ε}.indicator (fun y ↦ ν y * h t) := by
        ext y; by_cases hy : |sumThreeCubes y - t| ≤ ε
        · rw [Set.indicator_of_mem (by simpa [S] using hy), Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem (by simpa [S] using hy), Set.indicator_of_notMem hy]
      rw [hind, integral_indicator hm, integral_mul_const, mul_comm]
    have heq_t : ∀ y : Fin 3 → ℝ,
        (∫ t : ℝ, S.indicator (fun p : (Fin 3 → ℝ) × ℝ ↦ ν p.1 * h p.2) (y, t)) =
          ν y * ∫ s in Set.Icc (-ε) ε, h (sumThreeCubes y + s) := fun y ↦ by
      have hsh := integral_add_left_eq_self (μ := (volume : Measure ℝ))
        (fun t : ℝ ↦ S.indicator (fun p : (Fin 3 → ℝ) × ℝ ↦ ν p.1 * h p.2) (y, t))
        (sumThreeCubes y)
      have hind : (fun s : ℝ ↦
            S.indicator (fun p : (Fin 3 → ℝ) × ℝ ↦ ν p.1 * h p.2) (y, sumThreeCubes y + s)) =
          (Set.Icc (-ε) ε).indicator (fun s ↦ ν y * h (sumThreeCubes y + s)) := by
        ext s
        have hmem : (y, sumThreeCubes y + s) ∈ S ↔ s ∈ Set.Icc (-ε) ε := by
          change |sumThreeCubes y - (sumThreeCubes y + s)| ≤ ε ↔ -ε ≤ s ∧ s ≤ ε
          rw [show sumThreeCubes y - (sumThreeCubes y + s) = -s by ring, abs_neg, abs_le]
        by_cases hs : s ∈ Set.Icc (-ε) ε
        · rw [Set.indicator_of_mem (hmem.mpr hs), Set.indicator_of_mem hs]
        · rw [Set.indicator_of_notMem (mt hmem.mp hs), Set.indicator_of_notMem hs]
      rw [← hsh, hind, integral_indicator measurableSet_Icc, integral_const_mul]
    have hfub := integral_prod _ hprod_int
    have hfub_s := integral_prod_symm _ hprod_int
    have hprod_eq : (∫ t : ℝ, ∫ y : Fin 3 → ℝ,
          S.indicator (fun p : (Fin 3 → ℝ) × ℝ ↦ ν p.1 * h p.2) (y, t)) =
        ∫ y : Fin 3 → ℝ, ∫ t : ℝ,
          S.indicator (fun p : (Fin 3 → ℝ) × ℝ ↦ ν p.1 * h p.2) (y, t) :=
      hfub_s.symm.trans hfub
    simp_rw [heq_y, heq_t] at hprod_eq
    have hmul_eq := congrArg ((2 * ε)⁻¹ * ·) hprod_eq
    simpa only [I₁, I₂, ← integral_const_mul, mul_left_comm] using hmul_eq
  have ht1 : Tendsto I₁ (𝓝[>] (0 : ℝ)) (𝓝 (∫ t : ℝ, (h t) ^ 2)) := by
    have heq_sq : (fun t : ℝ ↦ (h t) ^ 2) = fun t ↦ h t * h t := by ext t; ring
    rw [heq_sq]
    have hmeas1 : ∀ ε : ℝ, AEStronglyMeasurable
        (fun t ↦ h t * ((2 * ε)⁻¹ * ∫ y in {y : Fin 3 → ℝ | |sumThreeCubes y - t| ≤ ε}, ν y))
        volume := fun ε ↦ by
      set S : Set ((Fin 3 → ℝ) × ℝ) := {p | |sumThreeCubes p.1 - p.2| ≤ ε}
      have hS_m : MeasurableSet S :=
        (isClosed_le (continuous_sumThreeCubes_real.comp continuous_fst |>.sub
          continuous_snd).abs continuous_const).measurableSet
      have hp_int : Integrable (S.indicator fun p : (Fin 3 → ℝ) × ℝ ↦ ν p.1 * h p.2)
          (volume.prod volume) :=
        (hν_int.mul_prod hh_int).indicator hS_m
      have hm_right := (hp_int.integral_prod_right.aestronglyMeasurable).const_mul (2 * ε)⁻¹
      refine hm_right.congr (Filter.Eventually.of_forall fun t ↦ ?_)
      have hm : MeasurableSet {y : Fin 3 → ℝ | |sumThreeCubes y - t| ≤ ε} :=
        (isClosed_le (continuous_sumThreeCubes_real.sub continuous_const).abs
          continuous_const).measurableSet
      have hind : (fun y : Fin 3 → ℝ ↦
            S.indicator (fun p : (Fin 3 → ℝ) × ℝ ↦ ν p.1 * h p.2) (y, t)) =
          {y : Fin 3 → ℝ | |sumThreeCubes y - t| ≤ ε}.indicator (fun y ↦ ν y * h t) := by
        ext y; by_cases hy : |sumThreeCubes y - t| ≤ ε
        · rw [Set.indicator_of_mem (by simpa [S] using hy), Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem (by simpa [S] using hy), Set.indicator_of_notMem hy]
      dsimp only
      rw [hind, integral_indicator hm, integral_mul_const]; ring
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ M * |h t|)
      (Filter.Eventually.of_forall hmeas1) ?_ (hh_int.abs.const_mul M) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Filter.Eventually.of_forall fun t ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, mul_comm M |h t|]
      exact mul_le_mul_of_nonneg_left (hMb hε t) (abs_nonneg _)
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      exact tendsto_const_nhds.mul (tendsto_fiberRealDensity_one hν hsupp h0 t)
  have ht2 : Tendsto I₂ (𝓝[>] (0 : ℝ))
      (𝓝 (∫ y : Fin 3 → ℝ, ν y * h (sumThreeCubes y))) := by
    have hmeas2 : ∀ ε : ℝ, AEStronglyMeasurable
        (fun y ↦ ν y * ((2 * ε)⁻¹ * ∫ s in Set.Icc (-ε) ε, h (sumThreeCubes y + s)))
        volume := fun ε ↦ by
      let F : (Fin 3 → ℝ) → ℝ → ℝ :=
        fun y s ↦ (Set.Icc (-ε) ε).indicator (fun r ↦ h (sumThreeCubes y + r)) s
      have hF_eq : ∀ y : Fin 3 → ℝ,
          ∫ s in Set.Icc (-ε) ε, h (sumThreeCubes y + s) = ∫ s : ℝ, F y s := fun y ↦
        (integral_indicator measurableSet_Icc).symm
      have hcont_in : Continuous (fun y : Fin 3 → ℝ ↦ ∫ s : ℝ, F y s) := by
        refine continuous_of_dominated (bound := (Set.Icc (-ε) ε).indicator (fun _ ↦ Kpos))
          (fun y ↦ ?_) (fun y ↦ ?_) ?_ ?_
        · exact ((hh_cd.continuous.comp
            (continuous_const.add continuous_id)).aestronglyMeasurable).indicator measurableSet_Icc
        · refine Filter.Eventually.of_forall fun s ↦ ?_
          by_cases hs : s ∈ Set.Icc (-ε) ε
          · rw [Set.indicator_of_mem hs]
            simpa [F, hs, Real.norm_eq_abs] using hh_bd (sumThreeCubes y + s)
          · simp [F, hs]
        · exact (integrableOn_const (C := Kpos) isCompact_Icc.measure_lt_top.ne
            (by simp)).integrable_indicator measurableSet_Icc
        · refine Filter.Eventually.of_forall fun s ↦ ?_
          by_cases hs : s ∈ Set.Icc (-ε) ε
          · have hFun : (fun y : Fin 3 → ℝ ↦ F y s) = fun y ↦ h (sumThreeCubes y + s) :=
              funext fun y ↦ Set.indicator_of_mem (f := fun r ↦ h (sumThreeCubes y + r)) hs
            rw [hFun]
            exact hh_cd.continuous.comp (continuous_sumThreeCubes_real.add continuous_const)
          · have hFun : (fun y : Fin 3 → ℝ ↦ F y s) = fun _ ↦ 0 :=
              funext fun y ↦ Set.indicator_of_notMem (f := fun r ↦ h (sumThreeCubes y + r)) hs
            rw [hFun]
            exact continuous_const
      simp_rw [hF_eq]
      exact (hν.continuous.mul (continuous_const.mul hcont_in)).aestronglyMeasurable
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ Kpos * |ν y|)
      (Filter.Eventually.of_forall hmeas2) ?_ (hν_int.abs.const_mul Kpos) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := hε
      refine Filter.Eventually.of_forall fun y ↦ ?_
      have hvol : volume.real (Set.Icc (-ε) ε) = 2 * ε := by
        rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
      have hb : |∫ s in Set.Icc (-ε) ε, h (sumThreeCubes y + s)| ≤ Kpos * (2 * ε) := by
        have hle : ‖∫ s in Set.Icc (-ε) ε, h (sumThreeCubes y + s)‖ ≤
            Kpos * volume.real (Set.Icc (-ε) ε) :=
          norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
            fun s _ ↦ (Real.norm_eq_abs _).trans_le (hh_bd _)
        rwa [Real.norm_eq_abs, hvol] at hle
      have h2ε0 : 0 < (2 * ε)⁻¹ := inv_pos.mpr (by linarith)
      calc ‖ν y * ((2 * ε)⁻¹ * ∫ s in Set.Icc (-ε) ε, h (sumThreeCubes y + s))‖
          = |ν y| * ((2 * ε)⁻¹ * |∫ s in Set.Icc (-ε) ε, h (sumThreeCubes y + s)|) := by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h2ε0]
        _ ≤ |ν y| * ((2 * ε)⁻¹ * (Kpos * (2 * ε))) := by gcongr
        _ = Kpos * |ν y| := by field_simp
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      exact tendsto_const_nhds.mul (tendsto_icc_average_of_continuous hh_cd.continuous _)
  have ht2' : Tendsto I₁ (𝓝[>] (0 : ℝ))
      (𝓝 (∫ y : Fin 3 → ℝ, ν y * h (sumThreeCubes y))) := by
    refine ht2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hFubini hε).symm
  have heq : ∫ t : ℝ, (h t) ^ 2 = ∫ y : Fin 3 → ℝ, ν y * h (sumThreeCubes y) :=
    tendsto_nhds_unique ht1 ht2'
  exact heq.trans (integral_mul_fiberRealDensity_sumThreeCubes_one hν hsupp h0)

/-- Pure $L^2$ moment at arbitrary positive scale $X > 0$:
$X^{-3} \int_{\mathbb{R}} \sigma_{\infty, a, \nu}(X)^2\,da = \sigma_{\infty, \nu^{\otimes 2}}$. -/
theorem inv_cube_mul_integral_fiberRealDensity_sq {ν : (Fin 3 → ℝ) → ℝ}
    (hν : ContDiff ℝ ∞ ν) (hsupp : HasCompactSupport ν) (h0 : (0 : Fin 3 → ℝ) ∉ tsupport ν)
    {X : ℝ} (hX : 0 < X) :
    (X ^ 3)⁻¹ * ∫ a : ℝ, (fiberRealDensity a ν X) ^ 2 =
      sixCubesRealDensity (tensorSquareWeight ν) := by
  let g : ℝ → ℝ := fun t ↦ (fiberRealDensity t ν 1) ^ 2
  have hfn : (fun a : ℝ ↦ (fiberRealDensity a ν X) ^ 2) = fun a ↦ g (a / X ^ 3) := by
    ext a; simp only [g, fiberRealDensity_eq_div_cube ν hX]
  rw [hfn, Measure.integral_comp_div g (X ^ 3), smul_eq_mul, abs_of_pos (pow_pos hX 3),
    inv_mul_cancel_left₀ (pow_ne_zero 3 hX.ne')]
  exact integral_fiberRealDensity_sq_one hν hsupp h0

/-- Nonnegativity $0 \le \sigma_{\infty, \nu^{\otimes 2}}$ for $\nu \in C^\infty_c(\mathbb{R}^3)$
with $0 \notin \mathrm{Supp}(\nu)$. -/
theorem sixCubesRealDensity_tensorSquareWeight_nonneg {ν : (Fin 3 → ℝ) → ℝ}
    (hν : ContDiff ℝ ∞ ν) (hsupp : HasCompactSupport ν) (h0 : (0 : Fin 3 → ℝ) ∉ tsupport ν) :
    0 ≤ sixCubesRealDensity (tensorSquareWeight ν) := by
  rw [← integral_fiberRealDensity_sq_one hν hsupp h0]
  exact integral_nonneg fun t ↦ sq_nonneg _

/-- Polynomial bound $\sigma_{\infty, \nu^{\otimes 2}} \ll \|\nu\|_{0, \infty}^2 B(\nu)^{11}$
over all $\nu \in C^\infty_c(\mathbb{R}^3)$ with $0 \notin \mathrm{Supp}(\nu)$. -/
theorem exists_sixCubesRealDensity_tensorSquareWeight_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ ν : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ ν → HasCompactSupport ν →
        (0 : Fin 3 → ℝ) ∉ tsupport ν →
          sixCubesRealDensity (tensorSquareWeight ν) ≤
            C * sobolevSupNorm 0 ν ^ 2 * (annularSupportBound ν : ℝ) ^ 11 := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_abs_iteratedDeriv_fiberRealDensity_le 0
  refine ⟨6 * C₀ ^ 2, by positivity, fun ν hν hsupp h0 ↦ ?_⟩
  rw [← integral_fiberRealDensity_sq_one hν hsupp h0]
  set B := annularSupportBound ν
  have hB : IsAnnularSupportBound ν B := isAnnularSupportBound_annularSupportBound hsupp h0
  set R : ℝ := 3 * (B : ℝ) ^ 3
  have hsupp_g : ∀ t : ℝ, t ∉ Set.Icc (-R) R → (fiberRealDensity t ν 1) ^ 2 = 0 := fun t ht ↦ by
    have hgt : 3 * (B : ℝ) ^ 3 < |t / (1 : ℝ) ^ 3| := by
      simpa only [div_one, one_pow, Set.mem_Icc, ← abs_le, not_le] using ht
    rw [fiberRealDensity_eq_zero_of_abs_gt hB one_pos hgt, sq, mul_zero]
  have hpt : ∀ t : ℝ, (fiberRealDensity t ν 1) ^ 2 ≤
      (Set.Icc (-R) R).indicator (fun _ ↦ C₀ ^ 2 * sobolevSupNorm 0 ν ^ 2 * (B : ℝ) ^ 8) t := by
    intro t
    by_cases ht : t ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem ht]
      have h0_le : |fiberRealDensity t ν 1| ≤ C₀ * sobolevSupNorm 0 ν * (B : ℝ) ^ 4 := by
        simpa only [one_pow, one_mul, div_one, iteratedDeriv_zero] using
          hbd ν hν hsupp h0 t 1 one_pos
      calc (fiberRealDensity t ν 1) ^ 2 = |fiberRealDensity t ν 1| ^ 2 := (sq_abs _).symm
        _ ≤ (C₀ * sobolevSupNorm 0 ν * (B : ℝ) ^ 4) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h0_le 2
        _ = C₀ ^ 2 * sobolevSupNorm 0 ν ^ 2 * (B : ℝ) ^ 8 := by ring
    · rw [Set.indicator_of_notMem ht, hsupp_g t ht]
  have hcd_sq : Integrable (fun t : ℝ ↦ (fiberRealDensity t ν 1) ^ 2) :=
    ((contDiff_fiberRealDensity_one hν hsupp h0).continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht ↦ by
        by_contra hnot; exact ht (hsupp_g t hnot))
  have hdom_int : Integrable
      ((Set.Icc (-R) R).indicator fun _ : ℝ ↦ C₀ ^ 2 * sobolevSupNorm 0 ν ^ 2 * (B : ℝ) ^ 8) :=
    (integrableOn_const (C := C₀ ^ 2 * sobolevSupNorm 0 ν ^ 2 * (B : ℝ) ^ 8)
      isCompact_Icc.measure_lt_top.ne (by finiteness)).integrable_indicator measurableSet_Icc
  have hvol : volume.real (Set.Icc (-R) R) = 6 * (B : ℝ) ^ 3 := by
    have hR : 0 ≤ R := by positivity
    rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    simp only [R]; ring
  calc ∫ t : ℝ, (fiberRealDensity t ν 1) ^ 2
      ≤ ∫ t : ℝ, (Set.Icc (-R) R).indicator
          (fun _ ↦ C₀ ^ 2 * sobolevSupNorm 0 ν ^ 2 * (B : ℝ) ^ 8) t :=
        integral_mono hcd_sq hdom_int hpt
    _ = (C₀ ^ 2 * sobolevSupNorm 0 ν ^ 2 * (B : ℝ) ^ 8) * volume.real (Set.Icc (-R) R) := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_comm]
    _ = (6 * C₀ ^ 2) * sobolevSupNorm 0 ν ^ 2 * (B : ℝ) ^ 11 := by
        rw [hvol]; ring

/-! ### 2. Dense Residue-Class Poisson Quadrature (Proposition 2.12) -/

private lemma abs_iteratedDeriv_fiberRealDensity_one_le (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ν : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ ν → HasCompactSupport ν →
        (0 : Fin 3 → ℝ) ∉ tsupport ν → ∀ p ≤ j, ∀ t : ℝ,
          |iteratedDeriv p (fun s : ℝ ↦ fiberRealDensity s ν 1) t| ≤
            C * sobolevSupNorm j ν * (annularSupportBound ν : ℝ) ^ (4 + 4 * j) := by
  choose F hF_pos hF_bd using exists_abs_iteratedDeriv_fiberRealDensity_le
  have hsum_nn : 0 ≤ ∑ p ∈ Finset.range (j + 1), F p :=
    Finset.sum_nonneg fun p _ ↦ (hF_pos p).le
  refine ⟨1 + ∑ p ∈ Finset.range (j + 1), F p, by linarith, fun ν hν hsupp h0 p hpj t ↦ ?_⟩
  have hB1 : (1 : ℝ) ≤ (annularSupportBound ν : ℝ) := by
    exact_mod_cast one_le_annularSupportBound ν
  have hp_bd := hF_bd p ν hν hsupp h0 t 1 one_pos
  simp only [one_pow, one_mul, div_one] at hp_bd
  have hF_le : F p ≤ 1 + ∑ q ∈ Finset.range (j + 1), F q := by
    have := Finset.single_le_sum (f := F) (fun q _ ↦ (hF_pos q).le)
      (Finset.mem_range_succ_iff.mpr hpj)
    linarith
  have hsob := sobolevSupNorm_mono hpj ν
  have hpow : (annularSupportBound ν : ℝ) ^ (4 + 4 * p) ≤
      (annularSupportBound ν : ℝ) ^ (4 + 4 * j) :=
    pow_le_pow_right₀ hB1 (by omega)
  calc |iteratedDeriv p (fun s : ℝ ↦ fiberRealDensity s ν 1) t|
      ≤ F p * sobolevSupNorm p ν * (annularSupportBound ν : ℝ) ^ (4 + 4 * p) := hp_bd
    _ ≤ (1 + ∑ q ∈ Finset.range (j + 1), F q) * sobolevSupNorm j ν *
          (annularSupportBound ν : ℝ) ^ (4 + 4 * j) := by
        refine mul_le_mul (mul_le_mul hF_le hsob (sobolevSupNorm_nonneg p ν) (by linarith))
          hpow (by positivity) (mul_nonneg (by linarith) (sobolevSupNorm_nonneg j ν))

private lemma exists_abs_iteratedDeriv_fiberRealDensity_sq_le (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ν : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ ν → HasCompactSupport ν →
        (0 : Fin 3 → ℝ) ∉ tsupport ν → ∀ p ≤ j, ∀ t : ℝ,
          |iteratedDeriv p (fun s : ℝ ↦ (fiberRealDensity s ν 1) ^ 2) t| ≤
            C * sobolevSupNorm j ν ^ 2 * (annularSupportBound ν : ℝ) ^ (8 + 8 * j) := by
  obtain ⟨D, hD_pos, hD⟩ := abs_iteratedDeriv_fiberRealDensity_one_le j
  refine ⟨2 ^ j * D ^ 2, by positivity, fun ν hν hsupp h0 p hpj t ↦ ?_⟩
  set f : ℝ → ℝ := fun s ↦ fiberRealDensity s ν 1
  have hf_cd : ContDiff ℝ ∞ f := contDiff_fiberRealDensity_one hν hsupp h0
  have hsq : (fun s : ℝ ↦ (fiberRealDensity s ν 1) ^ 2) = f * f := by ext s; simp [f, sq]
  rw [hsq, iteratedDeriv_mul (hf_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    (hf_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  set B := annularSupportBound ν
  have hterm : ∀ i ∈ Finset.range (p + 1),
      |(p.choose i : ℝ) * iteratedDeriv i f t * iteratedDeriv (p - i) f t| ≤
        (p.choose i : ℝ) * (D * sobolevSupNorm j ν * (B : ℝ) ^ (4 + 4 * j)) ^ 2 := by
    intro i hi
    have hip : i ≤ j := (Finset.mem_range_succ_iff.mp hi).trans hpj
    have hpi : p - i ≤ j := (Nat.sub_le p i).trans hpj
    have h1 := hD ν hν hsupp h0 i hip t
    have h2 := hD ν hν hsupp h0 (p - i) hpi t
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (mul_nonneg hD_pos.le
        (sobolevSupNorm_nonneg j ν)) (by positivity)))
      (Nat.cast_nonneg _)
  calc |∑ i ∈ Finset.range (p + 1),
          (p.choose i : ℝ) * iteratedDeriv i f t * iteratedDeriv (p - i) f t|
      ≤ ∑ i ∈ Finset.range (p + 1),
          |(p.choose i : ℝ) * iteratedDeriv i f t * iteratedDeriv (p - i) f t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (p + 1),
          (p.choose i : ℝ) * (D * sobolevSupNorm j ν * (B : ℝ) ^ (4 + 4 * j)) ^ 2 :=
        Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ p * (D * sobolevSupNorm j ν * (B : ℝ) ^ (4 + 4 * j)) ^ 2 := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 2 ^ j * (D * sobolevSupNorm j ν * (B : ℝ) ^ (4 + 4 * j)) ^ 2 := by
        gcongr; norm_num
    _ = (2 ^ j * D ^ 2) * sobolevSupNorm j ν ^ 2 * (B : ℝ) ^ (8 + 8 * j) := by ring

/-- First Poisson quadrature bound for dense arithmetic progressions ($X, N \ge 1$,
$b \in \mathbb{Z}$, $j \ge 4$):
$$
\left|\sum_{a \equiv b \pmod N} \sigma_{\infty, a, \nu}(X)^2 -
\frac{X^3 \sigma_{\infty, \nu^{\otimes 2}}}{N}\right|
\le C_j \frac{\|\nu\|_{j, \infty}^2 B(\nu)^{11 + 8 j}}{(X^3 / N)^{j - 1}}.
$$ -/
theorem exists_abs_tsum_fiberRealDensity_sq_sub_le {j : ℕ} (hj : 4 ≤ j) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ν : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ ν → HasCompactSupport ν →
        (0 : Fin 3 → ℝ) ∉ tsupport ν → ∀ {X N : ℕ}, 1 ≤ X → 1 ≤ N → ∀ b : ℤ,
          |(∑' a : ℤ, if a ≡ b [ZMOD (N : ℤ)] then
                (fiberRealDensity (a : ℝ) ν (X : ℝ)) ^ 2 else 0) -
              (X : ℝ) ^ 3 * sixCubesRealDensity (tensorSquareWeight ν) / (N : ℝ)| ≤
            C * sobolevSupNorm j ν ^ 2 * (annularSupportBound ν : ℝ) ^ (11 + 8 * j) /
              ((X : ℝ) ^ 3 / (N : ℝ)) ^ (j - 1) := by
  obtain ⟨D, hD_pos, hD⟩ := exists_abs_iteratedDeriv_fiberRealDensity_sq_le j
  refine ⟨24 * 2 ^ j * D, by positivity, fun ν hν hsupp h0 {X N} hX hN b ↦ ?_⟩
  set B := annularSupportBound ν
  have hB : IsAnnularSupportBound ν B := isAnnularSupportBound_annularSupportBound hsupp h0
  set R : ℝ := 3 * (B : ℝ) ^ 3
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast one_le_annularSupportBound ν
  have hR : 0 < R := by positivity
  set g : ℝ → ℝ := fun s ↦ (fiberRealDensity s ν 1) ^ 2
  have hg_cd : ContDiff ℝ ∞ g := (contDiff_fiberRealDensity_one hν hsupp h0).pow 2
  have hg_supp : tsupport g ⊆ Set.Icc (-R) R := by
    refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
    rw [Function.mem_support] at ht
    have hgt : fiberRealDensity t ν 1 ≠ 0 := fun hz ↦ ht (by simp [g, hz])
    exact tsupport_fiberRealDensity_one_subset hB (subset_tsupport _ (Function.mem_support.mpr hgt))
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  set M : ℕ := Nat.ceil (R * (X : ℝ) ^ 3)
  have hM : R * (X : ℝ) ^ 3 ≤ (M : ℝ) := Nat.le_ceil _
  have hsum_eq :
      (∑' a : ℤ, if a ≡ b [ZMOD (N : ℤ)] then (fiberRealDensity (a : ℝ) ν (X : ℝ)) ^ 2 else 0) =
        ∑ a ∈ (Finset.Icc (-(M : ℤ)) M).filter (· ≡ b [ZMOD (N : ℤ)]),
          g ((a : ℝ) / (X : ℝ) ^ 3) := by
    have hite : ∀ a : ℤ,
        (if a ≡ b [ZMOD (N : ℤ)] then (fiberRealDensity (a : ℝ) ν (X : ℝ)) ^ 2 else 0) =
          if a ≡ b [ZMOD (N : ℤ)] then g ((a : ℝ) / (X : ℝ) ^ 3) else 0 := fun a ↦ by
      simp only [g, fiberRealDensity_eq_div_cube ν hXpos]
    simp_rw [hite]
    rw [tsum_eq_sum (s := Finset.Icc (-(M : ℤ)) M) fun a ha ↦ ?_]
    · rw [Finset.sum_filter]
    · split_ifs with hmod
      · have hgt : 3 * (B : ℝ) ^ 3 < |(a : ℝ) / (X : ℝ) ^ 3| := by
          rw [abs_div, abs_of_pos (pow_pos hXpos 3), lt_div_iff₀ (pow_pos hXpos 3)]
          have hlt : (M : ℝ) < |(a : ℝ)| := by
            rw [Finset.mem_Icc, not_and_or, not_le, not_le] at ha
            rcases ha with h1 | h2
            · rw [abs_of_neg (by
                have : (a : ℝ) < -(M : ℝ) := by exact_mod_cast h1
                linarith [Nat.cast_nonneg (α := ℝ) M])]
              exact_mod_cast (by omega : M < -a)
            · rw [abs_of_pos (by
                have : (M : ℝ) < (a : ℝ) := by exact_mod_cast h2
                linarith [Nat.cast_nonneg (α := ℝ) M])]
              exact_mod_cast h2
          exact hM.trans_lt hlt
        simp [g, fiberRealDensity_eq_zero_of_abs_gt hB one_pos (by simpa using hgt)]
      · rfl
  have hpoi := Fourier.abs_sum_filter_modEq_sub_integral_le hg_cd hR hg_supp (by omega : 2 ≤ j)
    (fun p hp t ↦ hD ν hν hsupp h0 p hp t) (pow_pos hXpos 3) hN b hM
  have hint_g : ∫ y : ℝ, g y = sixCubesRealDensity (tensorSquareWeight ν) :=
    integral_fiberRealDensity_sq_one hν hsupp h0
  rw [← hsum_eq, hint_g] at hpoi
  have hrhs :
      (X : ℝ) ^ 3 * sixCubesRealDensity (tensorSquareWeight ν) / (N : ℝ) =
        (X : ℝ) ^ 3 / (N : ℝ) * sixCubesRealDensity (tensorSquareWeight ν) := by ring
  rw [hrhs]
  refine hpoi.trans (le_of_eq ?_)
  have hpow_div : ((N : ℝ) / (X : ℝ) ^ 3) ^ (j - 1) =
      (((X : ℝ) ^ 3 / (N : ℝ)) ^ (j - 1))⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hpow_div, div_eq_mul_inv]
  simp only [R]
  ring

private lemma abs_iteratedFDeriv_sumThreeCubes_le {m : ℕ} (hm : 1 ≤ m)
    {z : Fin 3 → ℝ} {R : ℝ} (hR : 1 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖iteratedFDeriv ℝ m (sumThreeCubes (R := ℝ)) z‖ ≤ 18 * R ^ (3 - m) := by
  have hz_coord : ∀ i : Fin 3, |z i| ≤ R := fun i ↦
    (Real.norm_eq_abs _ ▸ norm_le_pi_norm z i).trans hz
  let LCoord (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have hL_norm : ∀ i : Fin 3, ‖LCoord i‖ ≤ 1 := fun i ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [one_mul]; simpa [LCoord, Real.norm_eq_abs] using norm_le_pi_norm v i
  let gᵢ (i : Fin 3) : (Fin 3 → ℝ) → ℝ := fun u ↦ (LCoord i u) ^ 3
  have hgᵢ_cd : ∀ i : Fin 3, ContDiff ℝ ∞ (gᵢ i) := fun i ↦
    (contDiff_id.pow 3).comp (LCoord i).contDiff
  have hsum_eq : (sumThreeCubes (R := ℝ)) = fun v ↦ ∑ i ∈ Finset.univ, gᵢ i v := by
    ext v
    simp only [sumThreeCubes_def, Fin.sum_univ_three, gᵢ, LCoord, ContinuousLinearMap.proj_apply]
  have hgᵢ_bd : ∀ i : Fin 3, ‖iteratedFDeriv ℝ m (gᵢ i) z‖ ≤ 6 * R ^ (3 - m) := fun i ↦ by
    have hcomp : gᵢ i = (fun x : ℝ ↦ x ^ 3) ∘ LCoord i := rfl
    have hpow_cd : ContDiff ℝ m (fun x : ℝ ↦ x ^ 3) :=
      ((contDiff_id : ContDiff ℝ ∞ fun x : ℝ ↦ x).pow 3).of_le (WithTop.coe_le_coe.mpr le_top)
    rw [hcomp, (LCoord i).iteratedFDeriv_comp_right hpow_cd z (i := m) le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hpow_deriv : iteratedDeriv m (fun x : ℝ ↦ x ^ 3) (LCoord i z) =
        (Nat.descFactorial 3 m : ℝ) * (LCoord i z) ^ (3 - m) := by simp
    rw [hpow_deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hdesc : (Nat.descFactorial 3 m : ℝ) ≤ 6 := by
      rcases m with _ | _ | _ | _ | m'
      · omega
      · norm_num [Nat.descFactorial_succ]
      · norm_num [Nat.descFactorial_succ]
      · norm_num [Nat.descFactorial_succ]
      · rw [Nat.descFactorial_of_lt (by omega : 3 < m' + 4)]; norm_num
    have hpow_z : |LCoord i z| ^ (3 - m) ≤ R ^ (3 - m) :=
      pow_le_pow_left₀ (abs_nonneg _) (hz_coord i) _
    have hL_pow : ‖LCoord i‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) (hL_norm i)
    calc (Nat.descFactorial 3 m : ℝ) * |LCoord i z| ^ (3 - m) * ‖LCoord i‖ ^ m
        ≤ 6 * R ^ (3 - m) * 1 :=
          mul_le_mul (mul_le_mul hdesc hpow_z (by positivity) (by norm_num)) hL_pow
            (by positivity) (by positivity)
      _ = 6 * R ^ (3 - m) := mul_one _
  rw [hsum_eq, iteratedFDeriv_fun_sum_apply fun i _ ↦
    (hgᵢ_cd i).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)]
  calc ‖∑ i ∈ Finset.univ, iteratedFDeriv ℝ m (gᵢ i) z‖
      ≤ ∑ i ∈ Finset.univ, ‖iteratedFDeriv ℝ m (gᵢ i) z‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.univ, 6 * R ^ (3 - m) := Finset.sum_le_sum fun i _ ↦ hgᵢ_bd i
    _ = 18 * R ^ (3 - m) := by simp [Finset.sum_const, Fintype.card_fin]; ring

private lemma contDiff_sumThreeCubes_real : ContDiff ℝ ∞ (sumThreeCubes (R := ℝ)) := by
  rw [show (sumThreeCubes (R := ℝ)) = fun u ↦ u 0 ^ 3 + u 1 ^ 3 + u 2 ^ 3 from
    funext sumThreeCubes_def]
  exact (((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).pow 3).add
    ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).pow 3)).add
    ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2).pow 3)

private lemma abs_iteratedFDeriv_fiberRealDensity_comp_sumThreeCubes_le (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ν : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ ν → HasCompactSupport ν →
        (0 : Fin 3 → ℝ) ∉ tsupport ν → ∀ p ≤ j, ∀ z : Fin 3 → ℝ,
          ‖z‖ ≤ (annularSupportBound ν : ℝ) →
          ‖iteratedFDeriv ℝ p (fun u : Fin 3 → ℝ ↦ fiberRealDensity (sumThreeCubes u) ν 1) z‖ ≤
            C * sobolevSupNorm j ν * (annularSupportBound ν : ℝ) ^ (4 + 6 * j) := by
  obtain ⟨D, hD_pos, hD⟩ := abs_iteratedDeriv_fiberRealDensity_one_le j
  let g_0 : (Fin 3 → ℝ) → ℝ := fun u ↦ sumThreeCubes u
  have hg₀_cd : ContDiff ℝ ∞ g_0 := contDiff_sumThreeCubes_real
  refine ⟨j.factorial * D * 18 ^ j, by positivity, fun ν hν hsupp h0 p hpj z hzB ↦ ?_⟩
  set B := annularSupportBound ν
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast one_le_annularSupportBound ν
  set f : ℝ → ℝ := fun s ↦ fiberRealDensity s ν 1
  have hf_cd : ContDiff ℝ ∞ f := contDiff_fiberRealDensity_one hν hsupp h0
  set C_f : ℝ := D * sobolevSupNorm j ν * (B : ℝ) ^ (4 + 4 * j)
  have hCf_nn : 0 ≤ C_f := mul_nonneg (mul_nonneg hD_pos.le (sobolevSupNorm_nonneg j ν))
    (by positivity)
  have hC_step : ∀ i ≤ p, ‖iteratedFDeriv ℝ i f (g_0 z)‖ ≤ C_f := fun i hip ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact hD ν hν hsupp h0 i (hip.trans hpj) (g_0 z)
  have hD_step : ∀ m, 1 ≤ m → m ≤ p →
      ‖iteratedFDeriv ℝ m g_0 z‖ ≤ (18 * (B : ℝ) ^ 2) ^ m := fun m hm1 _ ↦ by
    have hm_le : ‖iteratedFDeriv ℝ m g_0 z‖ ≤ 18 * (B : ℝ) ^ (3 - m) :=
      abs_iteratedFDeriv_sumThreeCubes_le hm1 hB1 hzB
    have hpow_B : (B : ℝ) ^ (3 - m) ≤ (B : ℝ) ^ (2 * m) :=
      pow_le_pow_right₀ hB1 (by omega)
    have h18_pow : (18 : ℝ) ≤ 18 ^ m :=
      le_self_pow₀ (by norm_num) (by omega)
    calc ‖iteratedFDeriv ℝ m g_0 z‖
        ≤ 18 * (B : ℝ) ^ (3 - m) := hm_le
      _ ≤ 18 ^ m * (B : ℝ) ^ (2 * m) := mul_le_mul h18_pow hpow_B (by positivity) (by positivity)
      _ = (18 * (B : ℝ) ^ 2) ^ m := by rw [mul_pow, ← pow_mul]
  have hcomp := norm_iteratedFDeriv_comp_le hf_cd hg₀_cd (WithTop.coe_le_coe.mpr le_top) z
    hC_step hD_step
  have hfac : (p.factorial : ℝ) ≤ (j.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hpj
  have h18_j : ((18 : ℝ) * (B : ℝ) ^ 2) ^ p ≤ (18 : ℝ) ^ j * (B : ℝ) ^ (2 * j) := by
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hpj)
      (pow_le_pow_right₀ hB1 (by omega)) (by positivity) (by positivity)
  calc ‖iteratedFDeriv ℝ p (f ∘ g_0) z‖
      ≤ (p.factorial : ℝ) * C_f * (18 * (B : ℝ) ^ 2) ^ p := hcomp
    _ ≤ (j.factorial : ℝ) * C_f * ((18 : ℝ) ^ j * (B : ℝ) ^ (2 * j)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hfac hCf_nn) h18_j (by positivity) (by positivity)
    _ = (j.factorial * D * 18 ^ j) * sobolevSupNorm j ν * (B : ℝ) ^ (4 + 6 * j) := by
        simp only [C_f]
        have hexp : 4 + 4 * j + 2 * j = 4 + 6 * j := by ring
        rw [show (j.factorial : ℝ) * (D * sobolevSupNorm j ν * (B : ℝ) ^ (4 + 4 * j)) *
              (18 ^ j * (B : ℝ) ^ (2 * j)) =
            (j.factorial * D * 18 ^ j) * sobolevSupNorm j ν *
              ((B : ℝ) ^ (4 + 4 * j) * (B : ℝ) ^ (2 * j)) by ring, ← pow_add, hexp]

private lemma tsum_modEq_eq_sum_box_mul {ν : (Fin 3 → ℝ) → ℝ} {B : ℕ}
    (hB : IsAnnularSupportBound ν B) {X : ℕ} (hX : 1 ≤ X) (N : ℕ) (e : Fin 3 → ℤ)
    (F : (Fin 3 → ℝ) → ℝ) (hF_vanish : ∀ u, ν u = 0 → F u = 0) :
    (∑' z : Fin 3 → ℤ, if (∀ i, z i ≡ e i [ZMOD (N : ℤ)]) then
        F (fun i ↦ (z i : ℝ) / (X : ℝ)) else 0) =
      ∑ z ∈ (Fintype.piFinset fun _ : Fin 3 ↦
            Finset.Icc (-((B * X : ℕ) : ℤ)) (B * X : ℕ)).filter
          (fun z ↦ ∀ i, z i ≡ e i [ZMOD (N : ℤ)]),
        F (fun i ↦ (z i : ℝ) / (X : ℝ)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hM : (B : ℝ) * (X : ℝ) ≤ ((B * X : ℕ) : ℝ) := by push_cast; exact le_rfl
  rw [tsum_eq_sum
      (s := Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-((B * X : ℕ) : ℤ)) (B * X : ℕ))
      fun z hz ↦ ?_]
  · rw [Finset.sum_filter]
  · split_ifs with hzmod
    · by_contra hne
      have hν0 : ν (fun i ↦ (z i : ℝ) / (X : ℝ)) ≠ 0 := fun h0 ↦ hne (hF_vanish _ h0)
      have hnorm := ((isAnnularSupportBound_iff.mp hB).2 _
        (subset_tsupport ν (Function.mem_support.mpr hν0))).2
      apply hz; rw [Fintype.mem_piFinset]; intro i
      have hi : |(z i : ℝ)| / (X : ℝ) ≤ (B : ℝ) := by
        have := (norm_le_pi_norm (fun r ↦ (z r : ℝ) / (X : ℝ)) i).trans hnorm
        rwa [Real.norm_eq_abs, abs_div, abs_of_pos hXpos] at this
      have hcast := abs_le.mp (((div_le_iff₀ hXpos).mp hi).trans hM)
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hcast.1, by exact_mod_cast hcast.2⟩
    · rfl

private lemma tsupport_mul_subset_box {ν : (Fin 3 → ℝ) → ℝ} {B : ℕ}
    (hB : IsAnnularSupportBound ν B) (F : (Fin 3 → ℝ) → ℝ) (hF_vanish : ∀ u, ν u = 0 → F u = 0) :
    tsupport F ⊆ Set.pi Set.univ fun _ : Fin 3 ↦ Set.Icc (-(B : ℝ)) (B : ℝ) := by
  refine closure_minimal (fun z hz i _ ↦ ?_) (isClosed_set_pi fun _ _ ↦ isClosed_Icc)
  rw [Function.mem_support] at hz
  have hνz : z ∈ tsupport ν :=
    subset_tsupport ν (Function.mem_support.mpr fun h0 ↦ hz (hF_vanish z h0))
  have hnorm := ((isAnnularSupportBound_iff.mp hB).2 z hνz).2
  exact abs_le.mp ((Real.norm_eq_abs _ ▸ norm_le_pi_norm z i).trans hnorm)

/-- Second Poisson quadrature bound for dense residue classes ($X, N \ge 1$, $e \in \mathbb{Z}^3$,
$j \ge 4$):
$$
\left|\sum_{z \equiv e \pmod N} \nu(z / X) \sigma_{\infty, F_0(z), \nu}(X) -
\frac{X^3 \sigma_{\infty, \nu^{\otimes 2}}}{N^3}\right|
\le C_j \frac{\|\nu\|_{j, \infty}^2 B(\nu)^{7 + 6 j}}{(X / N)^{j - 3}}.
$$ -/
theorem exists_abs_tsum_mul_fiberRealDensity_sub_le {j : ℕ} (hj : 4 ≤ j) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ν : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ ν → HasCompactSupport ν →
        (0 : Fin 3 → ℝ) ∉ tsupport ν → ∀ {X N : ℕ}, 1 ≤ X → 1 ≤ N → ∀ e : Fin 3 → ℤ,
          |(∑' z : Fin 3 → ℤ, if (∀ i, z i ≡ e i [ZMOD (N : ℤ)]) then
                ν (fun i ↦ (z i : ℝ) / (X : ℝ)) *
                  fiberRealDensity (sumThreeCubes (fun i ↦ (z i : ℝ))) ν (X : ℝ)
              else 0) -
              (X : ℝ) ^ 3 * sixCubesRealDensity (tensorSquareWeight ν) / (N : ℝ) ^ 3| ≤
            C * sobolevSupNorm j ν ^ 2 * (annularSupportBound ν : ℝ) ^ (7 + 6 * j) /
              ((X : ℝ) / (N : ℝ)) ^ (j - 3) := by
  obtain ⟨D, hD_pos, hD⟩ := abs_iteratedFDeriv_fiberRealDensity_comp_sumThreeCubes_le j
  refine ⟨864 * 12 ^ j * D, by positivity, fun ν hν hsupp h0 {X N} hX hN e ↦ ?_⟩
  set B := annularSupportBound ν
  have hB : IsAnnularSupportBound ν B := isAnnularSupportBound_annularSupportBound hsupp h0
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast one_le_annularSupportBound ν
  set G : (Fin 3 → ℝ) → ℝ := fun z ↦ ν z * fiberRealDensity (sumThreeCubes z) ν 1
  have hf_cd : ContDiff ℝ ∞ (fun u : Fin 3 → ℝ ↦ fiberRealDensity (sumThreeCubes u) ν 1) :=
    (contDiff_fiberRealDensity_one hν hsupp h0).comp contDiff_sumThreeCubes_real
  have hG_cd : ContDiff ℝ ∞ G := hν.mul hf_cd
  have hG_supp : tsupport G ⊆ Set.pi Set.univ fun _ : Fin 3 ↦ Set.Icc (-(B : ℝ)) (B : ℝ) :=
    tsupport_mul_subset_box hB G fun u hu ↦ by simp [G, hu]
  set C_G : ℝ := 6 ^ j * D * sobolevSupNorm j ν ^ 2 * (B : ℝ) ^ (4 + 6 * j)
  have hG_deriv : ∀ p ≤ j, ∀ z : Fin 3 → ℝ, ‖iteratedFDeriv ℝ p G z‖ ≤ C_G := fun p hpj z ↦ by
    by_cases hzm : z ∈ tsupport ν
    · have hzB : ‖z‖ ≤ (B : ℝ) := ((isAnnularSupportBound_iff.mp hB).2 z hzm).2
      refine (norm_iteratedFDeriv_mul_le hν hf_cd z (by simp)).trans ?_
      have hterm : ∀ r ∈ Finset.range (p + 1),
          (p.choose r : ℝ) * ‖iteratedFDeriv ℝ r ν z‖ *
            ‖iteratedFDeriv ℝ (p - r) (fun u ↦ fiberRealDensity (sumThreeCubes u) ν 1) z‖ ≤
          (p.choose r : ℝ) * (3 ^ j * sobolevSupNorm j ν) *
            (D * sobolevSupNorm j ν * (B : ℝ) ^ (4 + 6 * j)) := fun r hr ↦ by
        have hrj : r ≤ j := (Finset.mem_range_succ_iff.mp hr).trans hpj
        have h1 : ‖iteratedFDeriv ℝ r ν z‖ ≤ 3 ^ j * sobolevSupNorm j ν :=
          (norm_iteratedFDeriv_le_sobolevSupNorm hrj hν hsupp z).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hrj)
              (sobolevSupNorm_nonneg j ν))
        have h2 := hD ν hν hsupp h0 (p - r) ((Nat.sub_le p r).trans hpj) z hzB
        have hnn_rhs : 0 ≤ (p.choose r : ℝ) * (3 ^ j * sobolevSupNorm j ν) :=
          mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (sobolevSupNorm_nonneg j ν))
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
          (norm_nonneg _) hnn_rhs
      calc ∑ r ∈ Finset.range (p + 1),
            (p.choose r : ℝ) * ‖iteratedFDeriv ℝ r ν z‖ *
              ‖iteratedFDeriv ℝ (p - r) (fun u ↦ fiberRealDensity (sumThreeCubes u) ν 1) z‖
          ≤ ∑ r ∈ Finset.range (p + 1),
              (p.choose r : ℝ) * (3 ^ j * sobolevSupNorm j ν) *
                (D * sobolevSupNorm j ν * (B : ℝ) ^ (4 + 6 * j)) := Finset.sum_le_sum hterm
        _ = (2 : ℝ) ^ p * (3 ^ j * sobolevSupNorm j ν) *
              (D * sobolevSupNorm j ν * (B : ℝ) ^ (4 + 6 * j)) := by
            simp_rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
              Nat.cast_ofNat]
        _ ≤ 2 ^ j * (3 ^ j * sobolevSupNorm j ν) *
              (D * sobolevSupNorm j ν * (B : ℝ) ^ (4 + 6 * j)) := by
            have hnn : 0 ≤ (3 ^ j * sobolevSupNorm j ν) *
                (D * sobolevSupNorm j ν * (B : ℝ) ^ (4 + 6 * j)) :=
              mul_nonneg (mul_nonneg (by positivity) (sobolevSupNorm_nonneg j ν))
                (mul_nonneg (mul_nonneg hD_pos.le (sobolevSupNorm_nonneg j ν)) (by positivity))
            have h2 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hpj
            calc (2 : ℝ) ^ p * (3 ^ j * sobolevSupNorm j ν) *
                  (D * sobolevSupNorm j ν * (B : ℝ) ^ (4 + 6 * j))
                = (2 : ℝ) ^ p * ((3 ^ j * sobolevSupNorm j ν) *
                    (D * sobolevSupNorm j ν * (B : ℝ) ^ (4 + 6 * j))) := by ring
              _ ≤ 2 ^ j * ((3 ^ j * sobolevSupNorm j ν) *
                    (D * sobolevSupNorm j ν * (B : ℝ) ^ (4 + 6 * j))) :=
                  mul_le_mul_of_nonneg_right h2 hnn
              _ = 2 ^ j * (3 ^ j * sobolevSupNorm j ν) *
                    (D * sobolevSupNorm j ν * (B : ℝ) ^ (4 + 6 * j)) := by ring
        _ = C_G := by simp only [C_G]; rw [show (6 : ℝ) ^ j = 2 ^ j * 3 ^ j by
            rw [← mul_pow]; norm_num]; ring
    · have hev_zero : G =ᶠ[𝓝 z] (0 : (Fin 3 → ℝ) → ℝ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hzm] with w hw
        change ν w * fiberRealDensity (sumThreeCubes w) ν 1 = 0
        have hw0 : ν w = 0 := hw
        rw [hw0, zero_mul]
      rw [(hev_zero.iteratedFDeriv ℝ p).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hD_pos.le)
        (sq_nonneg _)) (by positivity)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hM : (B : ℝ) * (X : ℝ) ≤ ((B * X : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hsum_eq :
      (∑' z : Fin 3 → ℤ, if (∀ i, z i ≡ e i [ZMOD (N : ℤ)]) then
          ν (fun i ↦ (z i : ℝ) / (X : ℝ)) *
            fiberRealDensity (sumThreeCubes (fun i ↦ (z i : ℝ))) ν (X : ℝ) else 0) =
        ∑ z ∈ (Fintype.piFinset fun _ : Fin 3 ↦
              Finset.Icc (-((B * X : ℕ) : ℤ)) (B * X : ℕ)).filter
            (fun z ↦ ∀ i, z i ≡ e i [ZMOD (N : ℤ)]),
          G (fun i ↦ (z i : ℝ) / (X : ℝ)) := by
    have hite : ∀ z : Fin 3 → ℤ,
        (if (∀ i, z i ≡ e i [ZMOD (N : ℤ)]) then
            ν (fun i ↦ (z i : ℝ) / (X : ℝ)) *
              fiberRealDensity (sumThreeCubes (fun i ↦ (z i : ℝ))) ν (X : ℝ) else 0) =
          if (∀ i, z i ≡ e i [ZMOD (N : ℤ)]) then G (fun i ↦ (z i : ℝ) / (X : ℝ)) else 0 := by
      intro z
      split_ifs with hzmod
      · dsimp only [G]
        congr 1
        rw [fiberRealDensity_eq_div_cube ν hXpos]
        congr 1
        have hsm : (fun i ↦ (z i : ℝ) / (X : ℝ)) = (X : ℝ)⁻¹ • (fun i ↦ (z i : ℝ)) := by
          ext i; simp [div_eq_inv_mul]
        rw [hsm, sumThreeCubes_smul]
        ring
      · rfl
    simp_rw [hite]
    exact tsum_modEq_eq_sum_box_mul hB hX N e G fun u hu ↦ by simp [G, hu]
  have hpoi := Fourier.abs_sum_three_pi_modEq_sub_integral_le hG_cd (by positivity) hG_supp hj
    hG_deriv hXpos hN e hM
  have hint_G : ∫ y : Fin 3 → ℝ, G y = sixCubesRealDensity (tensorSquareWeight ν) :=
    integral_mul_fiberRealDensity_sumThreeCubes_one hν hsupp h0
  rw [← hsum_eq, hint_G] at hpoi
  have hrhs :
      (X : ℝ) ^ 3 * sixCubesRealDensity (tensorSquareWeight ν) / (N : ℝ) ^ 3 =
        ((X : ℝ) / (N : ℝ)) ^ 3 * sixCubesRealDensity (tensorSquareWeight ν) := by ring
  rw [hrhs]
  refine hpoi.trans (le_of_eq ?_)
  have hpow_div : ((N : ℝ) / (X : ℝ)) ^ (j - 3) = (((X : ℝ) / (N : ℝ)) ^ (j - 3))⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hpow_div, div_eq_mul_inv]
  simp only [C_G]
  rw [show (12 : ℝ) ^ j = 2 ^ j * 6 ^ j by rw [← mul_pow]; norm_num]
  ring

private lemma intCast_zmod_eq_iff_modEq {N : ℕ} (hN : 1 ≤ N) (a : ℤ) (b : ZMod N) :
    ((a : ZMod N) = b) ↔ a ≡ (b.val : ℤ) [ZMOD (N : ℤ)] := by
  have : NeZero N := ⟨by omega⟩
  have hb_cast : ((b.val : ℤ) : ZMod N) = b := by simp
  conv_lhs => rw [← hb_cast]
  exact ZMod.intCast_eq_intCast_iff a (b.val : ℤ) N

/-- First Poisson quadrature bound for dense residue classes indexed by `ZMod N` ($X, N \ge 1$,
$b \in \mathbb{Z}/N\mathbb{Z}$, $j \ge 4$). -/
theorem exists_abs_tsum_fiberRealDensity_sq_sub_le_zmod {j : ℕ} (hj : 4 ≤ j) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ν : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ ν → HasCompactSupport ν →
        (0 : Fin 3 → ℝ) ∉ tsupport ν → ∀ {X N : ℕ}, 1 ≤ X → 1 ≤ N → ∀ b : ZMod N,
          |(∑' a : ℤ, if (a : ZMod N) = b then
                (fiberRealDensity (a : ℝ) ν (X : ℝ)) ^ 2 else 0) -
              (X : ℝ) ^ 3 * sixCubesRealDensity (tensorSquareWeight ν) / (N : ℝ)| ≤
            C * sobolevSupNorm j ν ^ 2 * (annularSupportBound ν : ℝ) ^ (11 + 8 * j) /
              ((X : ℝ) ^ 3 / (N : ℝ)) ^ (j - 1) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_tsum_fiberRealDensity_sq_sub_le hj
  refine ⟨C, hC, fun ν hν hsupp h0 {X N} hX hN b ↦ ?_⟩
  simpa only [intCast_zmod_eq_iff_modEq hN _ b] using hbd ν hν hsupp h0 hX hN (b.val : ℤ)

/-- Second Poisson quadrature bound for dense residue classes indexed by `Fin 3 → ZMod N`
($X, N \ge 1$, $\bm{e} \in (\mathbb{Z}/N\mathbb{Z})^3$, $j \ge 4$). -/
theorem exists_abs_tsum_mul_fiberRealDensity_sub_le_zmod {j : ℕ} (hj : 4 ≤ j) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ν : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ ν → HasCompactSupport ν →
        (0 : Fin 3 → ℝ) ∉ tsupport ν → ∀ {X N : ℕ}, 1 ≤ X → 1 ≤ N → ∀ e : Fin 3 → ZMod N,
          |(∑' z : Fin 3 → ℤ, if (∀ i, (z i : ZMod N) = e i) then
                ν (fun i ↦ (z i : ℝ) / (X : ℝ)) *
                  fiberRealDensity (sumThreeCubes (fun i ↦ (z i : ℝ))) ν (X : ℝ)
              else 0) -
              (X : ℝ) ^ 3 * sixCubesRealDensity (tensorSquareWeight ν) / (N : ℝ) ^ 3| ≤
            C * sobolevSupNorm j ν ^ 2 * (annularSupportBound ν : ℝ) ^ (7 + 6 * j) /
              ((X : ℝ) / (N : ℝ)) ^ (j - 3) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_tsum_mul_fiberRealDensity_sub_le hj
  refine ⟨C, hC, fun ν hν hsupp h0 {X N} hX hN e ↦ ?_⟩
  simpa only [intCast_zmod_eq_iff_modEq hN] using hbd ν hν hsupp h0 hX hN (fun i ↦ ((e i).val : ℤ))

/-- Combined dense-sum Poisson quadrature bounds with uniform exponent witnesses
$A_2, A_3, A_4, A_5 \in [1, 30]$ (`A₂ = 11`, `A₃ = 8`, `A₄ = 7`, `A₅ = 6`). -/
theorem exists_poisson_quadrature_fiberRealDensity :
    ∃ A₂ A₃ A₄ A₅ : ℕ,
      A₂ ∈ Set.Icc 1 30 ∧ A₃ ∈ Set.Icc 1 30 ∧ A₄ ∈ Set.Icc 1 30 ∧ A₅ ∈ Set.Icc 1 30 ∧
      ∀ {j : ℕ}, 4 ≤ j → ∃ C : ℝ, 0 < C ∧
        ∀ ν : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ ν → HasCompactSupport ν →
          (0 : Fin 3 → ℝ) ∉ tsupport ν → ∀ {X N : ℕ}, 1 ≤ X → 1 ≤ N →
            (∀ b : ℤ,
              |(∑' a : ℤ, if a ≡ b [ZMOD (N : ℤ)] then
                    (fiberRealDensity (a : ℝ) ν (X : ℝ)) ^ 2 else 0) -
                  (X : ℝ) ^ 3 * sixCubesRealDensity (tensorSquareWeight ν) / (N : ℝ)| ≤
                C * sobolevSupNorm j ν ^ 2 * (annularSupportBound ν : ℝ) ^ (A₂ + A₃ * j) /
                  ((X : ℝ) ^ 3 / (N : ℝ)) ^ (j - 1)) ∧
            (∀ e : Fin 3 → ℤ,
              |(∑' z : Fin 3 → ℤ, if (∀ i, z i ≡ e i [ZMOD (N : ℤ)]) then
                    ν (fun i ↦ (z i : ℝ) / (X : ℝ)) *
                      fiberRealDensity (sumThreeCubes (fun i ↦ (z i : ℝ))) ν (X : ℝ)
                  else 0) -
                  (X : ℝ) ^ 3 * sixCubesRealDensity (tensorSquareWeight ν) / (N : ℝ) ^ 3| ≤
                C * sobolevSupNorm j ν ^ 2 * (annularSupportBound ν : ℝ) ^ (A₄ + A₅ * j) /
                  ((X : ℝ) / (N : ℝ)) ^ (j - 3)) := by
  refine ⟨11, 8, 7, 6, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, fun {j} hj ↦ ?_⟩
  obtain ⟨C₁, hC₁, h1⟩ := exists_abs_tsum_fiberRealDensity_sq_sub_le hj
  obtain ⟨C₂, hC₂, h2⟩ := exists_abs_tsum_mul_fiberRealDensity_sub_le hj
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun ν hν hsupp h0 {X N} hX hN ↦
    ⟨fun b ↦ (h1 ν hν hsupp h0 hX hN b).trans ?_,
     fun e ↦ (h2 ν hν hsupp h0 hX hN e).trans ?_⟩⟩
  · gcongr; exact le_max_left C₁ C₂
  · gcongr; exact le_max_right C₁ C₂

/-- Combined dense-sum Poisson quadrature bounds indexed by `b : ZMod N` and
`e : Fin 3 → ZMod N` with uniform exponent witnesses $A_2, A_3, A_4, A_5 \in [1, 30]$. -/
theorem exists_poisson_quadrature_fiberRealDensity_zmod :
    ∃ A₂ A₃ A₄ A₅ : ℕ,
      A₂ ∈ Set.Icc 1 30 ∧ A₃ ∈ Set.Icc 1 30 ∧ A₄ ∈ Set.Icc 1 30 ∧ A₅ ∈ Set.Icc 1 30 ∧
      ∀ {j : ℕ}, 4 ≤ j → ∃ C : ℝ, 0 < C ∧
        ∀ ν : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ ν → HasCompactSupport ν →
          (0 : Fin 3 → ℝ) ∉ tsupport ν → ∀ {X N : ℕ}, 1 ≤ X → 1 ≤ N →
            (∀ b : ZMod N,
              |(∑' a : ℤ, if (a : ZMod N) = b then
                    (fiberRealDensity (a : ℝ) ν (X : ℝ)) ^ 2 else 0) -
                  (X : ℝ) ^ 3 * sixCubesRealDensity (tensorSquareWeight ν) / (N : ℝ)| ≤
                C * sobolevSupNorm j ν ^ 2 * (annularSupportBound ν : ℝ) ^ (A₂ + A₃ * j) /
                  ((X : ℝ) ^ 3 / (N : ℝ)) ^ (j - 1)) ∧
            (∀ e : Fin 3 → ZMod N,
              |(∑' z : Fin 3 → ℤ, if (∀ i, (z i : ZMod N) = e i) then
                    ν (fun i ↦ (z i : ℝ) / (X : ℝ)) *
                      fiberRealDensity (sumThreeCubes (fun i ↦ (z i : ℝ))) ν (X : ℝ)
                  else 0) -
                  (X : ℝ) ^ 3 * sixCubesRealDensity (tensorSquareWeight ν) / (N : ℝ) ^ 3| ≤
                C * sobolevSupNorm j ν ^ 2 * (annularSupportBound ν : ℝ) ^ (A₄ + A₅ * j) /
                  ((X : ℝ) / (N : ℝ)) ^ (j - 3)) := by
  obtain ⟨A₂, A₃, A₄, A₅, h2, h3, h4, h5, hbd⟩ := exists_poisson_quadrature_fiberRealDensity
  refine ⟨A₂, A₃, A₄, A₅, h2, h3, h4, h5, fun {j} hj ↦ ?_⟩
  obtain ⟨C, hC, hmain⟩ := hbd hj
  refine ⟨C, hC, fun ν hν hsupp h0 {X N} hX hN ↦
    ⟨fun b ↦ by
        simpa only [intCast_zmod_eq_iff_modEq hN _ b] using
          (hmain ν hν hsupp h0 hX hN).1 (b.val : ℤ),
     fun e ↦ by
        simpa only [intCast_zmod_eq_iff_modEq hN] using
          (hmain ν hν hsupp h0 hX hN).2 (fun i ↦ ((e i).val : ℤ))⟩⟩

/-! ### 3. 3D $L^2$ Poisson Quadrature (`main.tex:1149--1154`) -/

/-- Quantitative 3D $L^2$ Poisson quadrature for $\nu(y / X)^2$ along $y \equiv e \pmod d$
(`k ≥ 4`):
$$
\left|\sum_{y \equiv e \pmod d} \nu(y / X)^2 - \frac{X^3 \|\nu\|_{L^2(\mathbb{R}^3)}^2}{d^3}\right|
\le C_k \frac{\|\nu\|_{k, \infty}^2 B(\nu)^3}{(X / d)^{k - 3}}.
$$ -/
theorem exists_abs_tsum_sq_modEq_sub_l2NormSq_le {k : ℕ} (hk : 4 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ν : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ ν → HasCompactSupport ν →
        (0 : Fin 3 → ℝ) ∉ tsupport ν → ∀ {X d : ℕ}, 1 ≤ X → 1 ≤ d → ∀ e : Fin 3 → ℤ,
          |(∑' y : Fin 3 → ℤ, if (∀ i, y i ≡ e i [ZMOD (d : ℤ)]) then
                (ν (fun i ↦ (y i : ℝ) / (X : ℝ))) ^ 2 else 0) -
              (X : ℝ) ^ 3 * l2NormSq ν / (d : ℝ) ^ 3| ≤
            C * sobolevSupNorm k ν ^ 2 * (annularSupportBound ν : ℝ) ^ 3 /
              ((X : ℝ) / (d : ℝ)) ^ (k - 3) := by
  refine ⟨864 * 36 ^ k, by positivity, fun ν hν hsupp h0 {X d} hX hd e ↦ ?_⟩
  set B := annularSupportBound ν
  have hB : IsAnnularSupportBound ν B := isAnnularSupportBound_annularSupportBound hsupp h0
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast one_le_annularSupportBound ν
  set G : (Fin 3 → ℝ) → ℝ := fun y ↦ (ν y) ^ 2
  have hG_cd : ContDiff ℝ ∞ G := hν.pow 2
  have hG_supp : tsupport G ⊆ Set.pi Set.univ fun _ : Fin 3 ↦ Set.Icc (-(B : ℝ)) (B : ℝ) :=
    tsupport_mul_subset_box hB G fun u hu ↦ by simp [G, hu]
  set C_G : ℝ := (18 : ℝ) ^ k * sobolevSupNorm k ν ^ 2
  have hG_deriv : ∀ p ≤ k, ∀ y : Fin 3 → ℝ, ‖iteratedFDeriv ℝ p G y‖ ≤ C_G := fun p hpk y ↦ by
    have hG_eq : G = fun u ↦ ν u * ν u := by ext u; simp [G, sq]
    rw [hG_eq]
    refine (norm_iteratedFDeriv_mul_le hν hν y (by simp)).trans ?_
    have hterm : ∀ r ∈ Finset.range (p + 1),
        (p.choose r : ℝ) * ‖iteratedFDeriv ℝ r ν y‖ * ‖iteratedFDeriv ℝ (p - r) ν y‖ ≤
        (p.choose r : ℝ) * (3 ^ k * sobolevSupNorm k ν) * (3 ^ k * sobolevSupNorm k ν) := by
      intro r hr
      have hrk : r ≤ k := (Finset.mem_range_succ_iff.mp hr).trans hpk
      have h1 : ‖iteratedFDeriv ℝ r ν y‖ ≤ 3 ^ k * sobolevSupNorm k ν :=
        (norm_iteratedFDeriv_le_sobolevSupNorm hrk hν hsupp y).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hrk)
            (sobolevSupNorm_nonneg k ν))
      have hpr : p - r ≤ k := (Nat.sub_le p r).trans hpk
      have h2 : ‖iteratedFDeriv ℝ (p - r) ν y‖ ≤ 3 ^ k * sobolevSupNorm k ν :=
        (norm_iteratedFDeriv_le_sobolevSupNorm hpr hν hsupp y).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hpr)
            (sobolevSupNorm_nonneg k ν))
      have hnn_rhs : 0 ≤ (p.choose r : ℝ) * (3 ^ k * sobolevSupNorm k ν) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (sobolevSupNorm_nonneg k ν))
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
        (norm_nonneg _) hnn_rhs
    calc ∑ r ∈ Finset.range (p + 1),
          (p.choose r : ℝ) * ‖iteratedFDeriv ℝ r ν y‖ * ‖iteratedFDeriv ℝ (p - r) ν y‖
        ≤ ∑ r ∈ Finset.range (p + 1),
            (p.choose r : ℝ) * (3 ^ k * sobolevSupNorm k ν) * (3 ^ k * sobolevSupNorm k ν) :=
          Finset.sum_le_sum hterm
      _ = (2 : ℝ) ^ p * (3 ^ k * sobolevSupNorm k ν) * (3 ^ k * sobolevSupNorm k ν) := by
          simp_rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
            Nat.cast_ofNat]
      _ ≤ 2 ^ k * (3 ^ k * sobolevSupNorm k ν) * (3 ^ k * sobolevSupNorm k ν) := by
          have hnn : 0 ≤ (3 ^ k * sobolevSupNorm k ν) * (3 ^ k * sobolevSupNorm k ν) :=
            mul_self_nonneg _
          have h2 : (2 : ℝ) ^ p ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hpk
          calc (2 : ℝ) ^ p * (3 ^ k * sobolevSupNorm k ν) * (3 ^ k * sobolevSupNorm k ν)
              = (2 : ℝ) ^ p * ((3 ^ k * sobolevSupNorm k ν) * (3 ^ k * sobolevSupNorm k ν)) := by
                  ring
            _ ≤ 2 ^ k * ((3 ^ k * sobolevSupNorm k ν) * (3 ^ k * sobolevSupNorm k ν)) :=
                mul_le_mul_of_nonneg_right h2 hnn
            _ = 2 ^ k * (3 ^ k * sobolevSupNorm k ν) * (3 ^ k * sobolevSupNorm k ν) := by ring
      _ = C_G := by
          simp only [C_G]
          rw [show (18 : ℝ) ^ k = 2 ^ k * 3 ^ k * 3 ^ k by
            rw [← mul_pow, ← mul_pow]; norm_num]
          ring
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hM : (B : ℝ) * (X : ℝ) ≤ ((B * X : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hsum_eq :
      (∑' y : Fin 3 → ℤ, if (∀ i, y i ≡ e i [ZMOD (d : ℤ)]) then
          (ν (fun i ↦ (y i : ℝ) / (X : ℝ))) ^ 2 else 0) =
        ∑ y ∈ (Fintype.piFinset fun _ : Fin 3 ↦
              Finset.Icc (-((B * X : ℕ) : ℤ)) (B * X : ℕ)).filter
            (fun y ↦ ∀ i, y i ≡ e i [ZMOD (d : ℤ)]),
          G (fun i ↦ (y i : ℝ) / (X : ℝ)) :=
    tsum_modEq_eq_sum_box_mul hB hX d e G fun u hu ↦ by simp [G, hu]
  have hpoi := Fourier.abs_sum_three_pi_modEq_sub_integral_le hG_cd hBpos hG_supp hk
    hG_deriv hXpos hd e hM
  have hint_G : ∫ y : Fin 3 → ℝ, G y = l2NormSq ν := (l2NormSq_def ν).symm
  rw [← hsum_eq, hint_G] at hpoi
  have hrhs :
      (X : ℝ) ^ 3 * l2NormSq ν / (d : ℝ) ^ 3 = ((X : ℝ) / (d : ℝ)) ^ 3 * l2NormSq ν := by ring
  rw [hrhs]
  refine hpoi.trans (le_of_eq ?_)
  have hpow_div : ((d : ℝ) / (X : ℝ)) ^ (k - 3) = (((X : ℝ) / (d : ℝ)) ^ (k - 3))⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hpow_div, div_eq_mul_inv]
  simp only [C_G]
  rw [show (36 : ℝ) ^ k = 2 ^ k * 18 ^ k by rw [← mul_pow]; norm_num]
  ring

/-- Quantitative 3D $L^2$ Poisson quadrature for $\nu(y / X)^2$ along residue classes
$\bm{e} \in (\mathbb{Z}/d\mathbb{Z})^3$ (`k ≥ 4`). -/
theorem exists_abs_tsum_sq_zmod_sub_l2NormSq_le {k : ℕ} (hk : 4 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ν : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ ν → HasCompactSupport ν →
        (0 : Fin 3 → ℝ) ∉ tsupport ν → ∀ {X d : ℕ}, 1 ≤ X → 1 ≤ d → ∀ e : Fin 3 → ZMod d,
          |(∑' y : Fin 3 → ℤ, if (∀ i, (y i : ZMod d) = e i) then
                (ν (fun i ↦ (y i : ℝ) / (X : ℝ))) ^ 2 else 0) -
              (X : ℝ) ^ 3 * l2NormSq ν / (d : ℝ) ^ 3| ≤
            C * sobolevSupNorm k ν ^ 2 * (annularSupportBound ν : ℝ) ^ 3 /
              ((X : ℝ) / (d : ℝ)) ^ (k - 3) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_tsum_sq_modEq_sub_l2NormSq_le hk
  refine ⟨C, hC, fun ν hν hsupp h0 {X d} hX hd e ↦ ?_⟩
  simpa only [intCast_zmod_eq_iff_modEq hd] using hbd ν hν hsupp h0 hX hd (fun i ↦ ((e i).val : ℤ))

end Papers.arxiv_2304_08674
