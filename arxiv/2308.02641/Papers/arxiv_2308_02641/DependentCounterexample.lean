module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. B. Kologrivova, E. A. Pchelintsev,
   "Improved parameter estimation for a family of exponential distributions", arXiv:2308.02641,
   https://arxiv.org/abs/2308.02641. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2308_02641.Basic

import PaperLib.Statistics.Estimation.HudsonIdentity.GaussianCovariance
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Marginal Dependence Counterexample for Theorem 2.1

This module formalizes the correlated bivariate Gaussian counterexample showing that the
marginal-density assumption in Theorem 2.1 of S. B. Kologrivova and E. A. Pchelintsev, *Improved
parameter estimation for a family of exponential distributions* (`arXiv:2308.02641`, `v1`), cannot
hold for dependent observation vectors without component independence.

## Main declarations

- **Dependence counterexample (`Papers.arxiv_2308_02641`)**:
  `theorem_2_1_dependent_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2308.02641`, `v1`, lines 97, 143, 161–167,
  205–206): `theorem_2_1_dependent_counterexample`.

## Formalization Notes

- For a correlated bivariate Gaussian vector `Y ~ N_2(0, V)` with
  `V = !![1, 1 - 2⁻⁸⁰; 1 - 2⁻⁸⁰, 1]`, each coordinate marginal equals `gaussianReal 0 1`, yet
  Theorem 2.1(a)'s formula `2 + c^2 - 2c E[‖Y‖⁻¹]` becomes strictly negative at `c = 1`,
  contradicting `0 ≤ quadRisk`.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2308_02641

/-- **Erratum counterexample for dependent vectors in Theorem 2.1(a) (`main.tex:97, 143, 161–167,
205–206`)**: let `V = !![(1 : ℝ), 1 - 1 / 2 ^ 80; 1 - 1 / 2 ^ 80, 1]` and let `P` be the law on
`Fin 2 → ℝ` pushed forward from `multivariateGaussian 0 V`. Each coordinate marginal of `P` equals
`gaussianReal 0 1 = gaussianHudsonFamily.measure 0` (so Theorem 2.1's marginal hypothesis holds),
yet `2 + 1^2 - 2 * 1 * (2 - 1) * E_P[‖X‖⁻¹] < 0 ≤ quadRisk P 0 (shrinkageEstimator id 1)` because
`V` has smallest eigenvalue `2⁻⁸⁰` along `(1, -1)/√2`, driving `E[‖X‖⁻¹] > 3/2`. -/
theorem theorem_2_1_dependent_counterexample :
    let V : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1 - 1 / 2 ^ 80; 1 - 1 / 2 ^ 80, 1]
    let P : Measure (Fin 2 → ℝ) := (multivariateGaussian 0 V).map WithLp.ofLp
    V.PosDef ∧
    (∀ i : Fin 2, P.map (Function.eval i) = gaussianHudsonFamily.measure 0) ∧
    (Fintype.card (Fin 2) : ℝ) + (1 : ℝ) ^ 2 -
        2 * 1 * ((Fintype.card (Fin 2) : ℝ) - 1) *
          ∫ x : Fin 2 → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ)) ∂P < 0 ∧
    (Fintype.card (Fin 2) : ℝ) + (1 : ℝ) ^ 2 -
        2 * 1 * ((Fintype.card (Fin 2) : ℝ) - 1) *
          ∫ x : Fin 2 → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ)) ∂P ≠
      quadRisk P 0 (shrinkageEstimator id 1) := by
  classical
  dsimp only
  let ε : ℝ := 1 / (2 : ℝ) ^ 80
  let V : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1 - ε; 1 - ε, 1]
  let P : Measure (Fin 2 → ℝ) := (multivariateGaussian 0 V).map WithLp.ofLp
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < 1 := by dsimp [ε]; norm_num
  have hV : V.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [V], fun x hx ↦ ?_⟩
    rw [show star x ⬝ᵥ V.mulVec x =
        x 0 ^ 2 + 2 * (1 - ε) * (x 0 * x 1) + x 1 ^ 2 by
      simp [V, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
    have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h0; apply hx; ext i; fin_cases i <;> simp [h0.1, h0.2]
    have hquad : x 0 ^ 2 + 2 * (1 - ε) * (x 0 * x 1) + x 1 ^ 2 =
        ε * (x 0 ^ 2 + x 1 ^ 2) + (1 - ε) * (x 0 + x 1) ^ 2 := by ring
    rw [hquad]
    rcases hx01 with h0 | h1
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]
  have hmarg (i : Fin 2) : P.map (Function.eval i) = gaussianHudsonFamily.measure 0 := by
    rw [gaussianHudsonFamily_measure 0]
    let f : Fin 1 → Fin 2 := fun _ ↦ i
    have hmap := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) hV.posSemidef f
    have hsub : V.submatrix f f = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext a b; fin_cases a; fin_cases b; fin_cases i <;> simp [V, f]
    rw [hsub] at hmap
    have hpi : (WithLp.toLp 2 fun k : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 2)).ofLp (f k)) =
        (0 : EuclideanSpace ℝ (Fin 1)) := by
      ext k; simp
    rw [hpi, TauCeti.Probability.multivariateGaussian_one_eq_map_pi] at hmap
    have h0eq : (fun i : Fin 1 ↦ gaussianReal ((0 : EuclideanSpace ℝ (Fin 1)) i) 1) =
        fun _ : Fin 1 ↦ gaussianReal 0 1 := funext fun _ ↦ rfl
    rw [h0eq] at hmap
    have hmeas1 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (WithLp.toLp 2 fun k : Fin 1 ↦ x.ofLp (f k) : EuclideanSpace ℝ (Fin 1))) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
        (continuous_pi fun k ↦
          PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) (f k)).measurable
    have hmeas2 : Measurable (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
    have hmeas_ol : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
    have hcomp1 : P.map (Function.eval i) =
        (multivariateGaussian 0 V).map (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) := by
      dsimp only [P]
      rw [Measure.map_map (measurable_pi_apply i) hmeas_ol]; rfl
    have hcomp2 : (multivariateGaussian 0 V).map (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) =
        (((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).map (WithLp.toLp 2))).map
          (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) := by
      rw [← hmap, Measure.map_map hmeas2 hmeas1]
      rfl
    have hcomp3 : (((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).map (WithLp.toLp 2))).map
          (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) =
        gaussianReal 0 1 := by
      rw [Measure.map_map hmeas2 (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable]
      change (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).map (Function.eval 0) = gaussianReal 0 1
      exact (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).map_eq
    exact hcomp1.trans (hcomp2.trans hcomp3)
  have hinv_eq :
      (∫ x : Fin 2 → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ)) ∂P) =
        ∫ y : EuclideanSpace ℝ (Fin 2), ‖y‖⁻¹ ∂(multivariateGaussian 0 V) := by
    have hmeas_ol : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
    have hmeas_inv : Measurable (fun x : Fin 2 → ℝ ↦ (canonNormSq id x) ^ (-(1 / 2 : ℝ))) := by
      simp only [canonNormSq_def, id_eq]; fun_prop
    rw [show P = (multivariateGaussian 0 V).map WithLp.ofLp from rfl,
      integral_map hmeas_ol.aemeasurable hmeas_inv.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hnn : 0 ≤ ∑ i : Fin 2, y i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (y i)
    simp only [canonNormSq_apply, id_eq, Real.rpow_neg hnn, ← Real.sqrt_eq_rpow]
    congr 1
    rw [← Real.sqrt_sq (norm_nonneg y), EuclideanSpace.real_norm_sq_eq]
  let L : Matrix (Fin 2) (Fin 2) ℝ :=
    !![1 / Real.sqrt 2, -(1 / Real.sqrt 2); 1 / Real.sqrt 2, 1 / Real.sqrt 2]
  have hdiag : L * V * L.transpose = !![ε, 0; 0, 2 - ε] := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, V, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> simp [hs2] <;> ring
  let D : Matrix (Fin 2) (Fin 2) ℝ := !![Real.sqrt ε, 0; 0, Real.sqrt (2 - ε)]
  have hD_map : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        (1 : Matrix (Fin 2) (Fin 2) ℝ)).map (fun z ↦ D.toEuclideanLin z) =
      multivariateGaussian 0 (L * V * L.transpose) := by
    have h1 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
          (1 : Matrix (Fin 2) (Fin 2) ℝ)).map (fun z ↦ D.toEuclideanLin z) =
        multivariateGaussian 0 (D * (1 : Matrix (Fin 2) (Fin 2) ℝ) * D.transpose) := by
      simpa using TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one D 0
    have hsq1 : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_pos.le
    have hsq2 : Real.sqrt (2 - ε) * Real.sqrt (2 - ε) = 2 - ε :=
      Real.mul_self_sqrt (by linarith)
    rw [h1, Matrix.mul_one, hdiag]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [D, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two]
    · simpa using hsq1
    · norm_num
    · norm_num
    · simpa using hsq2
  have hL_map : (multivariateGaussian 0 V).map (fun y ↦ L.toEuclideanLin y) =
      multivariateGaussian 0 (L * V * L.transpose) := by
    simpa using TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) hV.posSemidef L 0
  have hL_norm (y : EuclideanSpace ℝ (Fin 2)) : ‖L.toEuclideanLin y‖ = ‖y‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : (L.toEuclideanLin y) 0 = (y 0 - y 1) / Real.sqrt 2 := by
      simp [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
        Fin.sum_univ_two]; ring
    have h1 : (L.toEuclideanLin y) 1 = (y 0 + y 1) / Real.sqrt 2 := by
      simp [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
        Fin.sum_univ_two]; ring
    rw [h0, h1]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [hs2]; ring
  let Q : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let f : (Fin 2 → ℝ) → ℝ :=
    fun z ↦ (ε * z 0 ^ 2 + (2 - ε) * z 1 ^ 2) ^ (-(1 / 2 : ℝ))
  have hD_norm (z : Fin 2 → ℝ) :
      ‖D.toEuclideanLin (WithLp.toLp 2 z)‖⁻¹ = f z := by
    have hsq : ‖D.toEuclideanLin (WithLp.toLp 2 z)‖ =
        Real.sqrt (ε * z 0 ^ 2 + (2 - ε) * z 1 ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have h0 : (D.toEuclideanLin (WithLp.toLp 2 z)) 0 = Real.sqrt ε * z 0 := by
        simp [D, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
          Fin.sum_univ_two]
      have h1 : (D.toEuclideanLin (WithLp.toLp 2 z)) 1 = Real.sqrt (2 - ε) * z 1 := by
        simp [D, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
          Fin.sum_univ_two]
      rw [h0, h1, mul_pow, mul_pow, Real.sq_sqrt hε_pos.le, Real.sq_sqrt (by linarith)]
    have hnn : 0 ≤ ε * z 0 ^ 2 + (2 - ε) * z 1 ^ 2 := by positivity
    rw [hsq]; dsimp only [f]; rw [Real.rpow_neg hnn, ← Real.sqrt_eq_rpow]
  have hrot_inv :
      ∫ y : EuclideanSpace ℝ (Fin 2), ‖y‖⁻¹ ∂(multivariateGaussian 0 V) =
        ∫ z : Fin 2 → ℝ, f z ∂Q := by
    have hinv_map : ∫ y : EuclideanSpace ℝ (Fin 2), ‖y‖⁻¹ ∂(multivariateGaussian 0 V) =
        ∫ u : EuclideanSpace ℝ (Fin 2), ‖u‖⁻¹ ∂(multivariateGaussian 0 (L * V * L.transpose)) := by
      rw [← hL_map, integral_map (by fun_prop) (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only; rw [hL_norm]
    rw [hinv_map, ← hD_map, integral_map (by fun_prop) (by fun_prop),
      TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
      integral_map (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.aemeasurable
        (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun z ↦ hD_norm z)
  have hint_f : Integrable f Q := by
    have hinv_int : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖⁻¹)
        (multivariateGaussian 0 V) :=
      integrable_inv_norm_multivariateGaussian (by simp) 0 hV
    have h1 : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖u‖⁻¹)
        (multivariateGaussian 0 (L * V * L.transpose)) := by
      rw [← hL_map, integrable_map_measure (by fun_prop) (by fun_prop)]
      exact hinv_int.congr (ae_of_all _ fun y ↦ by dsimp only [Function.comp_apply]; rw [hL_norm])
    rw [← hD_map, integrable_map_measure (by fun_prop) (by fun_prop),
      TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
      integrable_map_measure (by fun_prop)
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.aemeasurable] at h1
    exact h1.congr (ae_of_all _ fun z ↦ hD_norm z)
  have hinv_gt :
      (3 / 2 : ℝ) < ∫ y : EuclideanSpace ℝ (Fin 2), ‖y‖⁻¹ ∂(multivariateGaussian 0 V) := by
    rw [hrot_inv]
    have hprobQ : IsProbabilityMeasure Q := inferInstance
    let r : ℝ := 1 / (2 : ℝ) ^ 34
    have hr_pos : 0 < r := by positivity
    let J0 : Set ℝ := Set.Icc (-(3 / 4 : ℝ)) (3 / 4)
    let J1 : Fin 30 → Set ℝ := fun k ↦ Set.Ioc ((2 : ℝ) ^ k.1 * r) ((2 : ℝ) ^ (k.1 + 1) * r)
    let B : Fin 30 → Set (Fin 2 → ℝ) := fun k ↦
      {z : Fin 2 → ℝ | z 0 ∈ J0 ∧ z 1 ∈ J1 k}
    have hB_meas (k : Fin 30) : MeasurableSet (B k) := by
      have hB_eq : B k = ((fun z : Fin 2 → ℝ ↦ z 0) ⁻¹' J0) ∩
          ((fun z : Fin 2 → ℝ ↦ z 1) ⁻¹' (J1 k)) := rfl
      rw [hB_eq]
      exact (measurableSet_Icc.preimage (measurable_pi_apply (0 : Fin 2))).inter
        (measurableSet_Ioc.preimage (measurable_pi_apply (1 : Fin 2)))
    have hB_pi (k : Fin 30) : B k = (Set.pi Set.univ fun i : Fin 2 ↦
        if i = 0 then J0 else J1 k) := by
      ext z; simp only [B, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
        Fin.forall_fin_two, Fin.isValue, ↓reduceIte, one_ne_zero]
    have hB_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 30)) B := by
      intro k _ l _ hkl
      rw [Function.onFun, Set.disjoint_left]
      intro z hzk hzl
      have hne : k.1 ≠ l.1 := fun h ↦ hkl (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h2le : ((2 : ℝ) ^ (k.1 + 1)) ≤ (2 : ℝ) ^ l.1 :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
        have hupper : z 1 ≤ (2 : ℝ) ^ (k.1 + 1) * r := hzk.2.2
        have hlower : (2 : ℝ) ^ l.1 * r < z 1 := hzl.2.1
        have hmul : (2 : ℝ) ^ (k.1 + 1) * r ≤ (2 : ℝ) ^ l.1 * r :=
          mul_le_mul_of_nonneg_right h2le hr_pos.le
        linarith
      · have h2le : ((2 : ℝ) ^ (l.1 + 1)) ≤ (2 : ℝ) ^ k.1 :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
        have hupper : z 1 ≤ (2 : ℝ) ^ (l.1 + 1) * r := hzl.2.2
        have hlower : (2 : ℝ) ^ k.1 * r < z 1 := hzk.2.1
        have hmul : (2 : ℝ) ^ (l.1 + 1) * r ≤ (2 : ℝ) ^ k.1 * r :=
          mul_le_mul_of_nonneg_right h2le hr_pos.le
        linarith
    have hr2pi_lt : Real.sqrt (2 * Real.pi) < (251 / 100 : ℝ) :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_d2])
    have hs_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hinv_s : (100 / 251 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ := by
      have h1 : (251 / 100 : ℝ)⁻¹ < (Real.sqrt (2 * Real.pi))⁻¹ := inv_strictAnti₀ hs_pos hr2pi_lt
      linarith [show (251 / 100 : ℝ)⁻¹ = 100 / 251 by norm_num]
    have hgauss_int (a b : ℝ) (hab : a ≤ b) (C : ℝ)
        (hpt : ∀ u ∈ Set.Icc a b, C ≤ gaussianPDFReal 0 1 u) :
        C * (b - a) ≤ (gaussianReal 0 1 (Set.Ioc a b)).toReal := by
      have hprob1 : IsProbabilityMeasure (gaussianReal 0 1) := inferInstance
      have hm_eq : ∫ _ in Set.Ioc a b, (1 : ℝ) ∂(gaussianReal 0 1) =
          (gaussianReal 0 1 (Set.Ioc a b)).toReal := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
      have hdens : (gaussianReal 0 1 (Set.Ioc a b)).toReal =
          ∫ u in Set.Ioc a b, gaussianPDFReal 0 1 u := by
        rw [← hm_eq, gaussianReal_of_var_ne_zero 0 one_ne_zero,
          setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF 0 1)
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun _ ↦ (1 : ℝ)) measurableSet_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
        rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul,
          mul_one]
      have hconst : ∫ _ in Set.Ioc a b, C = C * (b - a) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul, mul_comm]
      rw [hdens, ← hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        ?_ measurableSet_Ioc fun u hu ↦ hpt u ⟨hu.1.le, hu.2⟩
      have hprob : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gaussianReal 0 1) := integrable_const 1
      rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero] at hprob
      exact (by simpa using hprob : Integrable (gaussianPDFReal 0 1)).integrableOn
    have hQ0 : (21 / 50 : ℝ) ≤ (gaussianReal 0 1 J0).toReal := by
      have hsub : (gaussianReal 0 1 (Set.Ioc (-(3 / 4 : ℝ)) (3 / 4))).toReal ≤
          (gaussianReal 0 1 J0).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.Ioc_subset_Icc_self)
      have hlow := hgauss_int (-(3 / 4 : ℝ)) (3 / 4) (by norm_num)
        ((100 / 251 : ℝ) * (23 / 32 : ℝ)) fun u hu ↦ by
        rw [TauCeti.Probability.gaussianPDFReal_zero_one]
        have ha : |u| ≤ 3 / 4 := abs_le.mpr hu
        have hsq : u ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
          rw [← sq_abs u]; exact sq_le_sq' (by linarith [abs_nonneg u]) ha
        have hexp : (23 / 32 : ℝ) ≤ Real.exp (-(u ^ 2 / 2)) := by
          have h := Real.add_one_le_exp (-(u ^ 2 / 2))
          linarith
        exact mul_le_mul hinv_s.le hexp (by norm_num) (by positivity)
      linarith
    have hQ1 (k : Fin 30) : (39 / 100 : ℝ) * ((2 : ℝ) ^ k.1 * r) ≤
        (gaussianReal 0 1 (J1 k)).toReal := by
      have h2k_pos : 0 < (2 : ℝ) ^ k.1 := by positivity
      have hlen : (2 : ℝ) ^ (k.1 + 1) * r - (2 : ℝ) ^ k.1 * r = (2 : ℝ) ^ k.1 * r := by
        rw [pow_succ]; ring
      have hk_le : (2 : ℝ) ^ (k.1 + 1) ≤ (2 : ℝ) ^ 30 :=
        pow_le_pow_right₀ (by norm_num) k.isLt
      have hhi : (2 : ℝ) ^ (k.1 + 1) * r ≤ 1 / 16 := by
        have h230r : (2 : ℝ) ^ 30 * r = 1 / 16 := by dsimp [r]; norm_num
        nlinarith [mul_le_mul_of_nonneg_right hk_le hr_pos.le]
      have hlow := hgauss_int ((2 : ℝ) ^ k.1 * r) ((2 : ℝ) ^ (k.1 + 1) * r)
        (by nlinarith [hr_pos]) ((100 / 251 : ℝ) * (511 / 512 : ℝ)) fun u hu ↦ by
        rw [TauCeti.Probability.gaussianPDFReal_zero_one]
        have hu0 : 0 ≤ u := by nlinarith [hu.1, h2k_pos, hr_pos]
        have hu16 : u ≤ 1 / 16 := hu.2.trans hhi
        have hsq : u ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith
        have hexp : (511 / 512 : ℝ) ≤ Real.exp (-(u ^ 2 / 2)) := by
          have h := Real.add_one_le_exp (-(u ^ 2 / 2))
          linarith
        exact mul_le_mul hinv_s.le hexp (by norm_num) (by positivity)
      rw [hlen] at hlow
      have hmul : (39 / 100 : ℝ) ≤ (100 / 251 : ℝ) * (511 / 512 : ℝ) := by norm_num
      change (39 / 100 : ℝ) * ((2 : ℝ) ^ k.1 * r) ≤
        (gaussianReal 0 1 (Set.Ioc ((2 : ℝ) ^ k.1 * r) ((2 : ℝ) ^ (k.1 + 1) * r))).toReal
      nlinarith [mul_le_mul_of_nonneg_right hmul (mul_pos h2k_pos hr_pos).le]
    have hQB (k : Fin 30) : (21 / 50 : ℝ) * ((39 / 100 : ℝ) * ((2 : ℝ) ^ k.1 * r)) ≤
        (Q (B k)).toReal := by
      have hpi : Q (B k) = gaussianReal 0 1 J0 * gaussianReal 0 1 (J1 k) := by
        dsimp only [Q]
        rw [hB_pi k, Measure.pi_pi, Fin.prod_univ_two]; simp
      rw [hpi, ENNReal.toReal_mul]
      exact mul_le_mul hQ0 (hQ1 k) (by positivity) ENNReal.toReal_nonneg
    have hterm (k : Fin 30) : (1 / 18 : ℝ) ≤ ∫ z in B k, f z ∂Q := by
      have h2k_pos : 0 < (2 : ℝ) ^ k.1 := by positivity
      let c_k : ℝ := (25 / 71 : ℝ) / ((2 : ℝ) ^ k.1 * r)
      have hck_pos : 0 < c_k := by dsimp [c_k]; positivity
      have hf_ge : ∫ _ in B k, c_k ∂Q ≤ ∫ z in B k, f z ∂Q := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top Q _))
          hint_f.integrableOn (hB_meas k) fun z hz ↦ ?_
        have hz0_abs : |z 0| ≤ 3 / 4 := abs_le.mpr hz.1
        have hz0_sq : z 0 ^ 2 ≤ 1 := by
          rw [← sq_abs (z 0)]; nlinarith [abs_nonneg (z 0)]
        have hz1_lo : r ≤ z 1 := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k.1 := one_le_pow₀ (by norm_num)
          nlinarith [hz.2.1, hr_pos]
        have hz1_pos : 0 < z 1 := lt_of_lt_of_le hr_pos hz1_lo
        have hz1_sq : r ^ 2 ≤ z 1 ^ 2 := by nlinarith
        have hε_bound : ε * z 0 ^ 2 ≤ (1 / 100 : ℝ) * z 1 ^ 2 := by
          have h1 : ε ≤ (1 / 100 : ℝ) * r ^ 2 := by dsimp [ε, r]; norm_num
          have h2 : ε * z 0 ^ 2 ≤ ε := by nlinarith [hε_pos]
          have h3 : (1 / 100 : ℝ) * r ^ 2 ≤ (1 / 100 : ℝ) * z 1 ^ 2 :=
            mul_le_mul_of_nonneg_left hz1_sq (by norm_num)
          exact h2.trans (h1.trans h3)
        have hquad_le : ε * z 0 ^ 2 + (2 - ε) * z 1 ^ 2 ≤ (201 / 100 : ℝ) * z 1 ^ 2 := by
          nlinarith [sq_nonneg (z 1), hε_pos]
        have hz1_hi : z 1 ≤ 2 * ((2 : ℝ) ^ k.1 * r) := by
          have h2eq : (2 : ℝ) ^ (k.1 + 1) * r = 2 * ((2 : ℝ) ^ k.1 * r) := by rw [pow_succ]; ring
          linarith [hz.2.2]
        have hz1_sq_hi : z 1 ^ 2 ≤ (2 * ((2 : ℝ) ^ k.1 * r)) ^ 2 := by
          nlinarith [hz1_pos]
        have htot_le : ε * z 0 ^ 2 + (2 - ε) * z 1 ^ 2 ≤
            ((142 / 100 : ℝ) * (2 * ((2 : ℝ) ^ k.1 * r))) ^ 2 := by
          have h201 : (201 / 100 : ℝ) ≤ (142 / 100 : ℝ) ^ 2 := by norm_num
          have hq1 : (201 / 100 : ℝ) * z 1 ^ 2 ≤
              (201 / 100 : ℝ) * (2 * ((2 : ℝ) ^ k.1 * r)) ^ 2 :=
            mul_le_mul_of_nonneg_left hz1_sq_hi (by norm_num)
          have hq2 : (201 / 100 : ℝ) * (2 * ((2 : ℝ) ^ k.1 * r)) ^ 2 ≤
              (142 / 100 : ℝ) ^ 2 * (2 * ((2 : ℝ) ^ k.1 * r)) ^ 2 :=
            mul_le_mul_of_nonneg_right h201 (sq_nonneg _)
          calc ε * z 0 ^ 2 + (2 - ε) * z 1 ^ 2
              ≤ (201 / 100 : ℝ) * z 1 ^ 2 := hquad_le
            _ ≤ (142 / 100 : ℝ) ^ 2 * (2 * ((2 : ℝ) ^ k.1 * r)) ^ 2 := hq1.trans hq2
            _ = ((142 / 100 : ℝ) * (2 * ((2 : ℝ) ^ k.1 * r))) ^ 2 := by ring
        have hq_pos : 0 < ε * z 0 ^ 2 + (2 - ε) * z 1 ^ 2 := by
          have h2me : 0 < 2 - ε := by linarith
          positivity
        have hsqrt_le : Real.sqrt (ε * z 0 ^ 2 + (2 - ε) * z 1 ^ 2) ≤
            (142 / 100 : ℝ) * (2 * ((2 : ℝ) ^ k.1 * r)) :=
          Real.sqrt_le_iff.mpr ⟨by positivity, htot_le⟩
        dsimp only [f]
        rw [Real.rpow_neg hq_pos.le, ← Real.sqrt_eq_rpow]
        have hinv := inv_anti₀ (Real.sqrt_pos.mpr hq_pos) hsqrt_le
        have hck_eq : c_k = ((142 / 100 : ℝ) * (2 * ((2 : ℝ) ^ k.1 * r)))⁻¹ := by
          dsimp [c_k]
          field_simp [h2k_pos.ne', hr_pos.ne']
          norm_num
        linarith
      have hconst_ge : (1 / 18 : ℝ) ≤ ∫ _ in B k, c_k ∂Q := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
        have h1 : c_k * ((21 / 50 : ℝ) * ((39 / 100 : ℝ) * ((2 : ℝ) ^ k.1 * r))) ≤
            c_k * (Q (B k)).toReal :=
          mul_le_mul_of_nonneg_left (hQB k) hck_pos.le
        have hprod_eq : c_k * ((21 / 50 : ℝ) * ((39 / 100 : ℝ) * ((2 : ℝ) ^ k.1 * r))) =
            (25 / 71 : ℝ) * (21 / 50 : ℝ) * (39 / 100 : ℝ) := by
          dsimp [c_k]; field_simp [h2k_pos.ne', hr_pos.ne']
        have hnum : (1 / 18 : ℝ) ≤ (25 / 71 : ℝ) * (21 / 50 : ℝ) * (39 / 100 : ℝ) := by norm_num
        linarith
      exact hconst_ge.trans hf_ge
    have hsum_eq : ∫ z in (⋃ k ∈ (Finset.univ : Finset (Fin 30)), B k), f z ∂Q =
        ∑ k : Fin 30, ∫ z in B k, f z ∂Q :=
      integral_biUnion_finset Finset.univ (fun k _ ↦ hB_meas k) hB_disj fun k _ ↦
        hint_f.integrableOn
    have hmono_univ : ∫ z in (⋃ k ∈ (Finset.univ : Finset (Fin 30)), B k), f z ∂Q ≤
        ∫ z : Fin 2 → ℝ, f z ∂Q :=
      (setIntegral_mono_set hint_f.integrableOn
        (ae_of_all _ fun z ↦ Real.rpow_nonneg (by positivity) _)
        (Eventually.of_forall fun z _ ↦ Set.mem_univ z)).trans_eq setIntegral_univ
    have hsum_30 : (5 / 3 : ℝ) ≤ ∑ k : Fin 30, ∫ z in B k, f z ∂Q := by
      calc (5 / 3 : ℝ) = ∑ _ : Fin 30, (1 / 18 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
        _ ≤ ∑ k : Fin 30, ∫ z in B k, f z ∂Q := Finset.sum_le_sum fun k _ ↦ hterm k
    linarith
  have hrisk_nn : 0 ≤ quadRisk P 0 (shrinkageEstimator id 1) := by
    rw [quadRisk_def]; exact integral_nonneg fun x ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h_eq_V : P = Measure.map WithLp.ofLp
      (multivariateGaussian 0 !![(1 : ℝ), 1 - 1 / 2 ^ 80; 1 - 1 / 2 ^ 80, 1]) := rfl
  refine ⟨hV, hmarg, ?_, ?_⟩
  · rw [← h_eq_V, hinv_eq]; simp only [Fintype.card_fin, Nat.cast_ofNat]; linarith
  · rw [← h_eq_V, hinv_eq]; simp only [Fintype.card_fin, Nat.cast_ofNat]
    exact ne_of_lt (by linarith)

end Papers.arxiv_2308_02641
