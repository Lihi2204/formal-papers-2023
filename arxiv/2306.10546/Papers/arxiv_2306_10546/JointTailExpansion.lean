module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabaneet Das, Subir K. Bhandari,
   "Correction Factor of FWER for Normal Distribution in Nearly Independent Setup",
   arXiv:2306.10546 (v1), https://arxiv.org/abs/2306.10546. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10546.MainApproximation

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Section 4 (Part 2): First- and Second-Order Joint Upper-Tail Expansions

This module formalizes in Lean with standard axioms the non-asymptotic Radon–Nikodym joint
upper-tail expansion and the resulting first- and second-order uniform joint-tail asymptotics
from Section 4 of Das and Bhandari (`arXiv:2306.10546v1`, lines 191–232):

1. **Non-asymptotic Radon–Nikodym expansion**:
   `multivariateGaussianQ_div_pow_sub_one_sub_offDiag_le` bounds
   $|F(c\mathbf{1}_k, W) / Q(c)^k - (1 + \frac{c^2}{2}\sum_{i \ne j} W_{ij})| \le
   C_k(r + c^4 r^2)$ via shifted positive-orthant Laplace-dominated integration.
2. **First- and second-order subset-sequence equivalences**:
   $P(\forall u \in S_n,\, X_{n,u} > c_n) \sim (\alpha / n)^k$
   (`isEquivalent_subsetJointTail_pow_div`,
   `isEquivalent_subsetJointTail_pow_div_nearlyIndependent`) and the display-(230) second-order
   equivalence
   $P(\forall u \in S_n,\, X_{n,u} > c_n) \sim (\alpha / n)^k
   (1 + \frac{c_n^2}{2}\sum_{u \ne v \in S_n} (R_n)_{uv})$
   (`isEquivalent_subsetJointTail_pow_div_corr`,
   `isEquivalent_subsetJointTail_pow_div_corr_nearlyIndependent`).
3. **Uniform second-order expansion over all $k$-subsets**:
   `subsetJointTail_div_gaussianQ_pow_uniform` and
   `subsetJointTail_div_gaussianQ_pow_uniform_nearlyIndependent` establish
   $F_S(c_n) / Q(c_n)^k - (1 + \frac{c_n^2}{2}\sum_{u \ne v \in S} (R_n)_{uv}) =
   o(c_n^2 \max_{i \ne j} |(R_n)_{ij}|)$ uniformly over all $S \in \binom{[n]}{k}$.

## Main declarations

- `multivariateGaussianQ_div_pow_sub_one_sub_offDiag_le`
- `isEquivalent_subsetJointTail_pow_div`, `isEquivalent_subsetJointTail_pow_div_nearlyIndependent`
- `isEquivalent_subsetJointTail_pow_div_corr`,
  `isEquivalent_subsetJointTail_pow_div_corr_nearlyIndependent`
- `subsetJointTail_div_gaussianQ_pow_uniform`,
  `subsetJointTail_div_gaussianQ_pow_uniform_nearlyIndependent`

## Source correspondence (`arXiv:2306.10546v1`, Section 4, lines 191–232)

- Lines 191–228: `multivariateGaussianQ_div_pow_sub_one_sub_offDiag_le`,
  `subsetJointTail_div_gaussianQ_pow_uniform`.
- Lines 229–232: `isEquivalent_subsetJointTail_pow_div`,
  `isEquivalent_subsetJointTail_pow_div_corr`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_10546

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Asymptotics Topology NNReal RealInnerProductSpace

private lemma abs_exp_sub_one_le (z : ℝ) : |Real.exp z - 1| ≤ |z| * Real.exp |z| := by
  by_cases hz : 0 ≤ z
  · have hmul : (1 - z) * Real.exp z ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-z)] : 1 - z ≤ Real.exp (-z))
        (Real.exp_pos z).le).trans_eq (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hz)), abs_of_nonneg hz]; linarith
  · have hz_neg : z < 0 := lt_of_not_ge hz
    have h1 : 1 + z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
    have hge1 : 1 ≤ Real.exp (-z) := Real.one_le_exp (neg_pos.mpr hz_neg).le
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hz_neg.le)), abs_of_neg hz_neg]
    nlinarith

private lemma abs_exp_sub_one_sub_le {y M : ℝ} (hy : |y| ≤ M) :
    |Real.exp y - (1 + y)| ≤ Real.exp M * y ^ 2 := by
  have hint_eq : Real.exp y - (1 + y) = ∫ t in (0 : ℝ)..y, (Real.exp t - 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (Real.hasDerivAt_exp t).sub (hasDerivAt_id t))
      (Continuous.intervalIntegrable (by fun_prop) 0 y)]
    simp only [Pi.sub_apply, id_eq, Real.exp_zero, sub_zero]; ring
  rw [hint_eq, ← Real.norm_eq_abs]
  have hnorm_le : ∀ t ∈ Set.uIoc (0 : ℝ) y, ‖Real.exp t - 1‖ ≤ |y| * Real.exp M := fun t ht ↦ by
    have ht_abs : |t| ≤ |y| := by
      rcases le_total 0 y with h0y | hy0
      · rw [Set.uIoc_of_le h0y] at ht; rw [abs_of_pos ht.1, abs_of_nonneg h0y]; exact ht.2
      · rw [Set.uIoc_of_ge hy0] at ht; rw [abs_of_nonpos ht.2, abs_of_nonpos hy0]; linarith [ht.1]
    rw [Real.norm_eq_abs]
    exact (abs_exp_sub_one_le t).trans (mul_le_mul ht_abs
      (Real.exp_le_exp.mpr (ht_abs.trans hy)) (Real.exp_pos _).le (abs_nonneg y))
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_le
  rw [sub_zero] at hbound; exact hbound.trans_eq (by rw [mul_right_comm, ← sq_abs]; ring)

private lemma integrableOn_pow_mul_exp_half_Ioi {c : ℝ} (hc : 0 < c) (m : ℕ) :
    IntegrableOn (fun s : ℝ ↦ s ^ m * Real.exp (-(c / 2) * s)) (Set.Ioi 0) := by
  have hc2 : 0 < c / 2 := half_pos hc
  rw [show (fun s : ℝ ↦ s ^ m * Real.exp (-(c / 2) * s)) =
      fun s ↦ (c / 2)⁻¹ * ((c / 2 * Real.exp (-(c / 2 * s))) • s ^ m) from funext fun s ↦ by
    simp only [smul_eq_mul]; rw [show -(c / 2) * s = -(c / 2 * s) by ring]; field_simp [hc2.ne']]
  exact ((TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hc2
    (fun s : ℝ ↦ s ^ m)).mp (TauCeti.Probability.integrable_pow_expMeasure hc2 m)).const_mul _

private lemma integral_pow_mul_exp_half_Ioi {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∫ s in Set.Ioi (0 : ℝ), s ^ m * Real.exp (-(c / 2) * s) =
      (Nat.factorial m : ℝ) * (2 / c) ^ (m + 1) := by
  have hc2 : 0 < c / 2 := half_pos hc
  have h := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hc2 (fun s : ℝ ↦ s ^ m)
  rw [TauCeti.Probability.integral_pow_expMeasure hc2 m] at h
  have heq : ∫ s in Set.Ioi (0 : ℝ), s ^ m * Real.exp (-(c / 2) * s) =
      (c / 2)⁻¹ * ∫ s in Set.Ioi (0 : ℝ), (c / 2 * Real.exp (-(c / 2 * s))) • s ^ m := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    simp only [smul_eq_mul]; rw [show -(c / 2) * s = -(c / 2 * s) by ring]; field_simp [hc2.ne']
  have h1 : (c / 2) ^ m * (2 / c) ^ m = 1 := by
    rw [← mul_pow, show (c / 2) * (2 / c) = 1 by field_simp [hc.ne'], one_pow]
  rw [heq, ← h, show (c / 2)⁻¹ * ((Nat.factorial m : ℝ) / (c / 2) ^ m) =
      (Nat.factorial m : ℝ) * (2 / c) ^ (m + 1) by
    rw [show (c / 2)⁻¹ = 2 / c by field_simp [hc.ne'], pow_succ]
    calc (2 / c) * ((Nat.factorial m : ℝ) / (c / 2) ^ m)
      _ = (2 / c) * ((Nat.factorial m : ℝ) / (c / 2) ^ m) * ((c / 2) ^ m * (2 / c) ^ m) := by
          rw [h1, mul_one]
      _ = (Nat.factorial m : ℝ) * ((2 / c) ^ m * (2 / c)) := by field_simp [hc2.ne']]

private lemma gaussianPDFReal_div_gaussianQ_le_two_mul {c : ℝ} (hc : 1 ≤ c) :
    ProbabilityTheory.gaussianPDFReal 0 1 c / ProbabilityTheory.gaussianQ c ≤ 2 * c := by
  have hm := ProbabilityTheory.div_add_one_lt_millsRatio c
  have hQ_pos := ProbabilityTheory.gaussianQ_pos c
  have hφ_pos := ProbabilityTheory.gaussianPDFReal_pos 0 1 c one_ne_zero
  rw [ProbabilityTheory.millsRatio_def] at hm
  have hc_pos : 0 < c := by linarith
  have hmul : c * ProbabilityTheory.gaussianPDFReal 0 1 c <
      (c ^ 2 + 1) * ProbabilityTheory.gaussianQ c := by
    have h1 := (div_lt_div_iff₀ (by positivity : 0 < c ^ 2 + 1) hφ_pos).mp hm; linarith
  rw [div_le_iff₀ hQ_pos]
  have hdiv := (div_le_div_iff_of_pos_right hc_pos).mpr
    (hmul.le.trans (mul_le_mul_of_nonneg_right (by nlinarith : c ^ 2 + 1 ≤ 2 * c ^ 2) hQ_pos.le))
  nlinarith [mul_div_cancel_left₀ (ProbabilityTheory.gaussianPDFReal 0 1 c) hc_pos.ne']

private lemma multivariateGaussianPDFReal_zero_one_eq_prod {k : ℕ}
    (x : EuclideanSpace ℝ (Fin k)) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin k) (Fin k) ℝ) x =
      ∏ i : Fin k, ProbabilityTheory.gaussianPDFReal 0 1 (x i) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.prod_gaussianPDFReal_zero_one, inv_one]
  simp only [Matrix.det_one, Fintype.card_fin, Real.one_rpow, mul_one, sub_zero,
    Matrix.toLpLin_apply, Matrix.one_mulVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [show (∑ i : Fin k, x i * x i) = ∑ i : Fin k, x i ^ 2 from
    Finset.sum_congr rfl fun i _ ↦ (sq (x i)).symm]

private lemma gaussianPDFReal_shift_mul_exp_le {c r : ℝ} {k : ℕ}
    (hc : 1 ≤ c) (hr : 2 * (k : ℝ) ^ 2 * r ≤ 1 / 4) (_hr0 : 0 ≤ r) {s : ℝ} (hs : 0 < s) :
    ProbabilityTheory.gaussianPDFReal 0 1 (c + s) *
        Real.exp (2 * (k : ℝ) ^ 2 * c * r * s + (k : ℝ) ^ 2 * r * s ^ 2) ≤
      ProbabilityTheory.gaussianPDFReal 0 1 c * Real.exp (-(c / 2) * s) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one,
    mul_assoc, mul_assoc ((Real.sqrt (2 * Real.pi))⁻¹), ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hcs : 0 ≤ c * s := mul_nonneg (by linarith) hs.le
  have hcs1 : (c / 2) * s ≤ c * s * (1 - 2 * (k : ℝ) ^ 2 * r) := by nlinarith
  have hsq : 0 ≤ s ^ 2 * (1 / 2 - (k : ℝ) ^ 2 * r) := mul_nonneg (sq_nonneg s) (by linarith)
  nlinarith

private lemma sum_sub_one_eq_offDiagSum {k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hW : IsCorrelationMatrix W) : ∑ i : Fin k, ∑ j : Fin k, (W - 1) i j = offDiagSum W := by
  rw [offDiagSum_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, hW.diag_eq_one, sub_self, zero_add]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [Matrix.one_apply_ne (Finset.ne_of_mem_erase hj).symm, sub_zero]

private lemma integrableOn_gaussianPDFReal_one {k : ℕ} (c : ℝ) :
    IntegrableOn (TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin k) (Fin k) ℝ))
      {x : EuclideanSpace ℝ (Fin k) | ∀ i, c < x i} := by
  have hd : ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ) =
      volume.withDensity (fun x ↦
        ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 1 x)) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one 0,
      TauCeti.Probability.multivariateGaussianPDF_def]
  exact (TauCeti.Probability.integrable_of_eq_withDensity hd
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 1).aemeasurable
    (ae_of_all volume (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 1))).integrableOn

private lemma exp_ratio_integral_sub_one_le {k : ℕ} (hk : 1 ≤ k) {W : Matrix (Fin k) (Fin k) ℝ}
    (hW : IsCorrelationMatrix W) {c : ℝ}
    (hr1 : 2 * (k : ℝ) ^ 2 * maxOffDiagAbs W ≤ 1 / 4) (hc : 1 ≤ c) :
    let H : Matrix (Fin k) (Fin k) ℝ := 1 - W⁻¹
    let Z : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦
      c * (∑ i : Fin k, ∑ j : Fin k, H i j * (x j - c)) +
        (1 / 2 : ℝ) * (∑ i : Fin k, ∑ j : Fin k, H i j * (x i - c) * (x j - c))
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin k) ↦
        TauCeti.Probability.multivariateGaussianPDFReal 0 1 x * Real.exp (Z x))
      {x : EuclideanSpace ℝ (Fin k) | ∀ i, c < x i} ∧
    |(∫ x in {x : EuclideanSpace ℝ (Fin k) | ∀ i, c < x i},
        TauCeti.Probability.multivariateGaussianPDFReal 0 1 x * Real.exp (Z x)) /
        ProbabilityTheory.gaussianQ c ^ k - 1| ≤
      48 * (k : ℝ) ^ 3 * (4 : ℝ) ^ (k - 1) * maxOffDiagAbs W := by
  intro H Z
  set r : ℝ := maxOffDiagAbs W
  have hr0 : 0 ≤ r := maxOffDiagAbs_nonneg W
  have hk_lin : (k : ℝ) * r ≤ 1 / 2 := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hc0 : 0 < c := by linarith
  have hQ_pos : 0 < ProbabilityTheory.gaussianQ c := ProbabilityTheory.gaussianQ_pos c
  have hQ_pow_pos : 0 < ProbabilityTheory.gaussianQ c ^ k := pow_pos hQ_pos k
  let U : Set (EuclideanSpace ℝ (Fin k)) := {x | ∀ i, c < x i}
  let O₀ : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k ↦ Set.Ioi (0 : ℝ)
  have hO₀_meas : MeasurableSet O₀ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  have hU_meas : MeasurableSet U :=
    (show U = ⋂ i : Fin k, (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) ⁻¹' Set.Ioi c from by
      ext x; simp [U]) ▸ MeasurableSet.iInter fun i ↦
      measurableSet_Ioi.preimage (EuclideanSpace.proj i).continuous.measurable
  let shiftEmb : (Fin k → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin k) :=
    (MeasurableEquiv.toLp 2 (Fin k → ℝ)).trans (MeasurableEquiv.addLeft (constThreshold k c))
  have hshift_coord : ∀ (t : Fin k → ℝ) (i : Fin k), (shiftEmb t) i = c + t i :=
    fun t i ↦ by simp [shiftEmb]
  have hmp_shift : MeasurePreserving shiftEmb volume volume :=
    (measurePreserving_add_left volume (constThreshold k c)).comp (PiLp.volume_preserving_toLp _)
  have hpre_shift : shiftEmb ⁻¹' U = O₀ := by
    ext t; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hshift_coord, Set.mem_pi, Set.mem_univ,
      Set.mem_Ioi, forall_const, U, O₀]
    exact ⟨fun h i ↦ by linarith [h i], fun h i ↦ by linarith [h i]⟩
  let g : ℝ → ℝ := fun s ↦ ProbabilityTheory.gaussianPDFReal 0 1 c * Real.exp (-(c / 2) * s)
  let hterm : Fin k → Fin k → ℝ → ℝ := fun j m s ↦
    if m = j then (2 * (k : ℝ) ^ 2 * c * r * s + (k : ℝ) ^ 2 * r * s ^ 2) * g s else g s
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    rw [show g = fun s : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 c *
        (s ^ 0 * Real.exp (-(c / 2) * s)) from funext fun s ↦ by simp [g]]
    exact (integrableOn_pow_mul_exp_half_Ioi hc0 0).const_mul _
  have hhterm_int : ∀ j m : Fin k, IntegrableOn (hterm j m) (Set.Ioi 0) := fun j m ↦ by
    by_cases hmj : m = j
    · subst hmj
      rw [show hterm m m = fun s ↦
          (2 * (k : ℝ) ^ 2 * c * r * ProbabilityTheory.gaussianPDFReal 0 1 c) *
            (s ^ 1 * Real.exp (-(c / 2) * s)) +
          ((k : ℝ) ^ 2 * r * ProbabilityTheory.gaussianPDFReal 0 1 c) *
            (s ^ 2 * Real.exp (-(c / 2) * s)) from funext fun s ↦ by
          simp only [hterm, ite_true, g, pow_one]; ring]
      exact ((integrableOn_pow_mul_exp_half_Ioi hc0 1).const_mul _).add
        ((integrableOn_pow_mul_exp_half_Ioi hc0 2).const_mul _)
    · rw [show hterm j m = g from funext fun s ↦ by simp [hterm, hmj]]; exact hg_int
  have hrestrict_O₀ : (volume : Measure (Fin k → ℝ)).restrict O₀ =
      Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  have hprod_g_int : IntegrableOn (fun t : Fin k → ℝ ↦ ∏ m : Fin k, g (t m)) O₀ := by
    rw [IntegrableOn, hrestrict_O₀]; exact Integrable.fintype_prod fun _ ↦ hg_int
  have hprod_hterm_int : ∀ j : Fin k,
      IntegrableOn (fun t : Fin k → ℝ ↦ ∏ m : Fin k, hterm j m (t m)) O₀ := fun j ↦ by
    rw [IntegrableOn, hrestrict_O₀]; exact Integrable.fintype_prod fun m ↦ hhterm_int j m
  have hZ_fun : (fun t : Fin k → ℝ ↦ Z (shiftEmb t)) = fun t ↦
      c * (∑ i : Fin k, ∑ j : Fin k, H i j * t j) +
        (1 / 2 : ℝ) * (∑ i : Fin k, ∑ j : Fin k, H i j * t i * t j) :=
    funext fun t ↦ by simp only [Z, show ∀ i, (shiftEmb t) i - c = t i from fun i ↦ by
      rw [hshift_coord]; ring]
  have hZ_bound : ∀ t ∈ O₀, |Z (shiftEmb t)| ≤
      ∑ j : Fin k, (2 * (k : ℝ) ^ 2 * c * r * t j + (k : ℝ) ^ 2 * r * t j ^ 2) := fun t ht ↦ by
    have ht_pos : ∀ i : Fin k, 0 < t i := fun i ↦ ht i (Set.mem_univ i)
    rw [congrFun hZ_fun t]
    have hlin : |c * ∑ i : Fin k, ∑ j : Fin k, H i j * t j| ≤
        ∑ j : Fin k, 2 * (k : ℝ) ^ 2 * c * r * t j := by
      have h1 := calc |∑ i : Fin k, ∑ j : Fin k, H i j * t j|
        _ ≤ ∑ i : Fin k, ∑ j : Fin k, |H i j * t j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin k, ∑ j : Fin k, (2 * (k : ℝ) * r) * t j :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_of_pos (ht_pos j)]
              exact mul_le_mul_of_nonneg_right
                (abs_one_sub_inv_apply_le_of_small hW hk_lin i j) (ht_pos j).le
        _ = ∑ j : Fin k, 2 * (k : ℝ) ^ 2 * r * t j := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [abs_mul, abs_of_pos hc0]
      exact (mul_le_mul_of_nonneg_left h1 hc0.le).trans_eq (by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hquad : |(1 / 2 : ℝ) * ∑ i : Fin k, ∑ j : Fin k, H i j * t i * t j| ≤
        ∑ j : Fin k, (k : ℝ) ^ 2 * r * t j ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) t (fun _ ↦ (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hcs
      have h1 := calc |∑ i : Fin k, ∑ j : Fin k, H i j * t i * t j|
        _ ≤ ∑ i : Fin k, ∑ j : Fin k, |H i j * t i * t j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i : Fin k, ∑ j : Fin k, (2 * (k : ℝ) * r) * (t i * t j) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [mul_assoc, abs_mul, abs_of_pos (mul_pos (ht_pos i) (ht_pos j))]
              exact mul_le_mul_of_nonneg_right
                (abs_one_sub_inv_apply_le_of_small hW hk_lin i j)
                (mul_nonneg (ht_pos i).le (ht_pos j).le)
        _ = (2 * (k : ℝ) * r) * (∑ i : Fin k, t i) ^ 2 := by
            simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]
        _ ≤ (2 * (k : ℝ) * r) * ((k : ℝ) * ∑ j : Fin k, t j ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith [hcs]) (by positivity)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by
        rw [← mul_assoc, ← mul_assoc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    exact (abs_add_le _ _).trans ((add_le_add hlin hquad).trans_eq (Finset.sum_add_distrib).symm)
  have hpdf_exp_le : ∀ t ∈ O₀,
      TauCeti.Probability.multivariateGaussianPDFReal 0 1 (shiftEmb t) *
        Real.exp |Z (shiftEmb t)| ≤ ∏ m : Fin k, g (t m) := fun t ht ↦ by
    rw [multivariateGaussianPDFReal_zero_one_eq_prod,
      Finset.prod_congr rfl fun m _ ↦ by rw [hshift_coord]]
    have hexp_le : Real.exp |Z (shiftEmb t)| ≤
        ∏ m : Fin k, Real.exp (2 * (k : ℝ) ^ 2 * c * r * t m + (k : ℝ) ^ 2 * r * t m ^ 2) := by
      rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr (hZ_bound t ht)
    calc (∏ m : Fin k, ProbabilityTheory.gaussianPDFReal 0 1 (c + t m)) * Real.exp |Z (shiftEmb t)|
      _ ≤ ∏ m : Fin k, (ProbabilityTheory.gaussianPDFReal 0 1 (c + t m) *
            Real.exp (2 * (k : ℝ) ^ 2 * c * r * t m + (k : ℝ) ^ 2 * r * t m ^ 2)) :=
          (mul_le_mul_of_nonneg_left hexp_le
            (Finset.prod_nonneg fun m _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _)).trans_eq
            Finset.prod_mul_distrib.symm
      _ ≤ ∏ m : Fin k, g (t m) := by
          gcongr with m _
          · intro m _; exact mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _)
              (Real.exp_pos _).le
          · exact gaussianPDFReal_shift_mul_exp_le hc hr1 hr0 (ht m (Set.mem_univ m))
  have hint_U : IntegrableOn (fun x : EuclideanSpace ℝ (Fin k) ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 1 x * Real.exp (Z x)) U := by
    have hcont_Z : Continuous (fun t : Fin k → ℝ ↦ Z (shiftEmb t)) := by rw [hZ_fun]; fun_prop
    have hint_shift : IntegrableOn (fun t : Fin k → ℝ ↦
        TauCeti.Probability.multivariateGaussianPDFReal 0 1 (shiftEmb t) *
          Real.exp (Z (shiftEmb t))) (shiftEmb ⁻¹' U) := by
      rw [hpre_shift]
      have hm1 := (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 1).comp
        shiftEmb.measurable
      refine hprod_g_int.mono'
        (hm1.aestronglyMeasurable.mul (Real.continuous_exp.comp hcont_Z).aestronglyMeasurable)
        (ae_restrict_of_forall_mem hO₀_meas fun t ht ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 1 _),
        abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_abs_self _))
        (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 1 _)).trans (hpdf_exp_le t ht)
    exact (hmp_shift.integrableOn_comp_preimage shiftEmb.measurableEmbedding).mp hint_shift
  refine ⟨hint_U, ?_⟩
  have hQ_eq_int : ProbabilityTheory.gaussianQ c ^ k =
      ∫ x in U, TauCeti.Probability.multivariateGaussianPDFReal 0
        (1 : Matrix (Fin k) (Fin k) ℝ) x := by
    have h1 := ProbabilityTheory.multivariateGaussianQ_one (constThreshold k c)
    simp only [constThreshold_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    rw [← h1, ProbabilityTheory.multivariateGaussianQ_eq_setIntegral_pdf Matrix.PosDef.one]
    simp [U]
  have hpt_bound : ∀ t ∈ O₀,
      ‖TauCeti.Probability.multivariateGaussianPDFReal 0 1 (shiftEmb t) *
        (Real.exp (Z (shiftEmb t)) - 1)‖ ≤ ∑ j : Fin k, ∏ m : Fin k, hterm j m (t m) :=
    fun t ht ↦ by
      have hprod_sum : (∑ j : Fin k, (2 * (k : ℝ) ^ 2 * c * r * t j + (k : ℝ) ^ 2 * r * t j ^ 2)) *
          (∏ m : Fin k, g (t m)) = ∑ j : Fin k, ∏ m : Fin k, hterm j m (t m) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_prod_erase Finset.univ (fun m ↦ g (t m)) (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun m ↦ hterm j m (t m)) (Finset.mem_univ j)]
        simp only [hterm, ite_true, mul_assoc]; congr 2
        exact Finset.prod_congr rfl fun m hm ↦ by simp [(Finset.mem_erase.mp hm).1]
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 1 _), ← hprod_sum]
      calc TauCeti.Probability.multivariateGaussianPDFReal 0 1 (shiftEmb t) *
            |Real.exp (Z (shiftEmb t)) - 1|
        _ ≤ |Z (shiftEmb t)| * (TauCeti.Probability.multivariateGaussianPDFReal 0 1 (shiftEmb t) *
              Real.exp |Z (shiftEmb t)|) := by
            have h1 := mul_le_mul_of_nonneg_left (abs_exp_sub_one_le (Z (shiftEmb t)))
              (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 1 (shiftEmb t)); linarith
        _ ≤ _ := mul_le_mul (hZ_bound t ht) (hpdf_exp_le t ht)
            (mul_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 1 _)
              (Real.exp_pos _).le)
            (Finset.sum_nonneg fun j _ ↦ add_nonneg (mul_nonneg (by positivity)
              (ht j (Set.mem_univ j)).le) (mul_nonneg (by positivity) (sq_nonneg _)))
  have hint_diff_norm : IntegrableOn (fun t : Fin k → ℝ ↦
      ‖TauCeti.Probability.multivariateGaussianPDFReal 0 1 (shiftEmb t) *
        (Real.exp (Z (shiftEmb t)) - 1)‖) O₀ := by
    let fU : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 1 x * (Real.exp (Z x) - 1)
    have hint_fU : IntegrableOn fU U :=
      (hint_U.sub (integrableOn_gaussianPDFReal_one c)).congr_fun (fun x _ ↦ by
        change TauCeti.Probability.multivariateGaussianPDFReal 0 1 x * Real.exp (Z x) -
          TauCeti.Probability.multivariateGaussianPDFReal 0 1 x = fU x; dsimp only [fU]; ring)
        hU_meas
    rw [← hpre_shift]
    exact (hmp_shift.integrableOn_comp_preimage shiftEmb.measurableEmbedding).mpr hint_fU.norm
  have hc2_nonneg : 0 ≤ 2 / c := div_nonneg zero_le_two hc0.le
  have h24_nonneg : 0 ≤ 24 * (k : ℝ) ^ 2 * r / c := by positivity
  have hsingle_term : ∀ j : Fin k, ∫ t in O₀, ∏ m : Fin k, hterm j m (t m) ≤
      (ProbabilityTheory.gaussianPDFReal 0 1 c * (2 / c)) ^ (k - 1) *
        (ProbabilityTheory.gaussianPDFReal 0 1 c * (24 * (k : ℝ) ^ 2 * r / c)) := fun j ↦ by
    rw [hrestrict_O₀, integral_fintype_prod_eq_prod (fun m s ↦ hterm j m s),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
    have hg_val : ∫ s in Set.Ioi (0 : ℝ), g s =
        ProbabilityTheory.gaussianPDFReal 0 1 c * (2 / c) := by
      have h0 := integral_pow_mul_exp_half_Ioi hc0 0
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] at h0
      simp only [g, integral_const_mul, h0]
    have hrest : ∏ m ∈ Finset.univ.erase j, ∫ s in Set.Ioi (0 : ℝ), hterm j m s =
        (ProbabilityTheory.gaussianPDFReal 0 1 c * (2 / c)) ^ (k - 1) := by
      rw [Finset.prod_congr rfl fun m hm ↦ by
        rw [show hterm j m = g from funext fun s ↦ by simp [hterm, (Finset.mem_erase.mp hm).1],
          hg_val], Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin]
    have hj_val : ∫ s in Set.Ioi (0 : ℝ), hterm j j s ≤
        ProbabilityTheory.gaussianPDFReal 0 1 c * (24 * (k : ℝ) ^ 2 * r / c) := by
      rw [show hterm j j = fun s ↦
          (2 * (k : ℝ) ^ 2 * c * r * ProbabilityTheory.gaussianPDFReal 0 1 c) *
            (s ^ 1 * Real.exp (-(c / 2) * s)) +
          ((k : ℝ) ^ 2 * r * ProbabilityTheory.gaussianPDFReal 0 1 c) *
            (s ^ 2 * Real.exp (-(c / 2) * s)) from funext fun s ↦ by
          simp only [hterm, ite_true, g, pow_one]; ring,
        integral_add ((integrableOn_pow_mul_exp_half_Ioi hc0 1).const_mul _)
          ((integrableOn_pow_mul_exp_half_Ioi hc0 2).const_mul _),
        integral_const_mul, integral_const_mul,
        integral_pow_mul_exp_half_Ioi hc0 1, integral_pow_mul_exp_half_Ioi hc0 2]
      norm_num
      have h16 : (2 / c) ^ 3 ≤ 2 ^ 3 / c := by
        rw [div_pow, div_le_div_iff₀ (pow_pos hc0 3) hc0]; have hcsq : 1 ≤ c ^ 2 := by nlinarith
        nlinarith
      have h8 : 2 * (k : ℝ) ^ 2 * c * r * (2 / c) ^ 2 = 8 * (k : ℝ) ^ 2 * r / c := by
        field_simp [hc0.ne']; ring
      have hφ0 := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 c
      calc 2 * (k : ℝ) ^ 2 * c * r * ProbabilityTheory.gaussianPDFReal 0 1 c * (2 / c) ^ 2 +
            (k : ℝ) ^ 2 * r * ProbabilityTheory.gaussianPDFReal 0 1 c * (2 * (2 / c) ^ 3)
        _ = ProbabilityTheory.gaussianPDFReal 0 1 c *
              (8 * (k : ℝ) ^ 2 * r / c + 2 * (k : ℝ) ^ 2 * r * (2 / c) ^ 3) := by rw [← h8]; ring
        _ ≤ ProbabilityTheory.gaussianPDFReal 0 1 c *
              (8 * (k : ℝ) ^ 2 * r / c + 2 * (k : ℝ) ^ 2 * r * (2 ^ 3 / c)) := by gcongr
        _ = ProbabilityTheory.gaussianPDFReal 0 1 c * (24 * (k : ℝ) ^ 2 * r / c) := by ring
    rw [hrest]; exact mul_le_mul_of_nonneg_left hj_val (pow_nonneg (mul_nonneg
      (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 c) hc2_nonneg) _)
  have habs_diff : |(∫ x in U, TauCeti.Probability.multivariateGaussianPDFReal 0 1 x *
        Real.exp (Z x)) - ProbabilityTheory.gaussianQ c ^ k| ≤
      (k : ℝ) * (ProbabilityTheory.gaussianPDFReal 0 1 c * (2 / c)) ^ (k - 1) *
        (ProbabilityTheory.gaussianPDFReal 0 1 c * (24 * (k : ℝ) ^ 2 * r / c)) := by
    rw [hQ_eq_int, ← integral_sub hint_U (integrableOn_gaussianPDFReal_one c),
      show ∫ x in U, (TauCeti.Probability.multivariateGaussianPDFReal 0 1 x * Real.exp (Z x) -
          TauCeti.Probability.multivariateGaussianPDFReal 0 1 x) =
        ∫ x in U, TauCeti.Probability.multivariateGaussianPDFReal 0 1 x * (Real.exp (Z x) - 1) from
          setIntegral_congr_fun hU_meas fun x _ ↦ by ring, ← Real.norm_eq_abs]
    calc ‖∫ x in U, TauCeti.Probability.multivariateGaussianPDFReal 0 1 x * (Real.exp (Z x) - 1)‖
      _ ≤ ∫ x in U, ‖TauCeti.Probability.multivariateGaussianPDFReal 0 1 x *
            (Real.exp (Z x) - 1)‖ := norm_integral_le_integral_norm _
      _ = ∫ t in O₀, ‖TauCeti.Probability.multivariateGaussianPDFReal 0 1 (shiftEmb t) *
            (Real.exp (Z (shiftEmb t)) - 1)‖ := by
          rw [← hmp_shift.setIntegral_preimage_emb shiftEmb.measurableEmbedding
            (fun x ↦ ‖TauCeti.Probability.multivariateGaussianPDFReal 0 1 x *
              (Real.exp (Z x) - 1)‖) U, hpre_shift]
      _ ≤ ∫ t in O₀, ∑ j : Fin k, ∏ m : Fin k, hterm j m (t m) :=
          setIntegral_mono_on hint_diff_norm (integrable_finsetSum _ fun j _ ↦ hprod_hterm_int j)
            hO₀_meas hpt_bound
      _ = ∑ j : Fin k, ∫ t in O₀, ∏ m : Fin k, hterm j m (t m) :=
          integral_finsetSum Finset.univ fun j _ ↦ hprod_hterm_int j
      _ ≤ ∑ _j : Fin k, (ProbabilityTheory.gaussianPDFReal 0 1 c * (2 / c)) ^ (k - 1) *
            (ProbabilityTheory.gaussianPDFReal 0 1 c * (24 * (k : ℝ) ^ 2 * r / c)) :=
          Finset.sum_le_sum fun j _ ↦ hsingle_term j
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hratio_le : ∀ {a : ℝ}, 0 ≤ a →
      ProbabilityTheory.gaussianPDFReal 0 1 c * (a / c) ≤
        2 * a * ProbabilityTheory.gaussianQ c := fun {a} ha ↦ by
    refine (div_le_iff₀ hQ_pos).mp ?_; rw [mul_div_right_comm]
    have h2 := mul_le_mul_of_nonneg_right (gaussianPDFReal_div_gaussianQ_le_two_mul hc)
      (div_nonneg ha hc0.le)
    have hEq : (2 * c) * (a / c) = 2 * a := by field_simp [hc0.ne']
    linarith
  have hpow_le : (ProbabilityTheory.gaussianPDFReal 0 1 c * (2 / c)) ^ (k - 1) ≤
      (4 * ProbabilityTheory.gaussianQ c) ^ (k - 1) :=
    pow_le_pow_left₀ (mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 c) hc2_nonneg)
      ((hratio_le zero_le_two).trans_eq (by ring)) (k - 1)
  rw [← div_self hQ_pow_pos.ne', ← sub_div, abs_div, abs_of_pos hQ_pow_pos, div_le_iff₀ hQ_pow_pos]
  calc |(∫ x in U, TauCeti.Probability.multivariateGaussianPDFReal 0 1 x * Real.exp (Z x)) -
        ProbabilityTheory.gaussianQ c ^ k|
    _ ≤ (k : ℝ) * (ProbabilityTheory.gaussianPDFReal 0 1 c * (2 / c)) ^ (k - 1) *
          (ProbabilityTheory.gaussianPDFReal 0 1 c * (24 * (k : ℝ) ^ 2 * r / c)) := habs_diff
    _ ≤ (k : ℝ) * (4 * ProbabilityTheory.gaussianQ c) ^ (k - 1) *
          (48 * (k : ℝ) ^ 2 * r * ProbabilityTheory.gaussianQ c) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg k))
          ((hratio_le (by positivity)).trans_eq (by ring))
          (mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 c) h24_nonneg)
          (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (mul_nonneg (by norm_num) hQ_pos.le) _))
    _ = 48 * (k : ℝ) ^ 3 * (4 : ℝ) ^ (k - 1) * r * ProbabilityTheory.gaussianQ c ^ k := by
        rw [mul_pow, show ProbabilityTheory.gaussianQ c ^ k =
          ProbabilityTheory.gaussianQ c ^ (k - 1) * ProbabilityTheory.gaussianQ c by
            rw [← pow_succ, Nat.sub_add_cancel hk]]; ring

/-- **Non-asymptotic Radon–Nikodym joint upper-tail expansion**: for any $k \times k$ correlation
matrix $W$ with $2 k^2 \max_{i \ne j} |W_{ij}| \le 1 / 4$, $c \ge 1$, and
$c^2 \max_{i \ne j} |W_{ij}| \le 1$, the joint upper-tail ratio $F(c\mathbf{1}_k, W) / Q(c)^k$
approximates $1 + \frac{c^2}{2} \sum_{i \ne j} W_{ij}$ with error $O_k(r + c^4 r^2)$, where
$r = \max_{i \ne j} |W_{ij}|$. -/
theorem multivariateGaussianQ_div_pow_sub_one_sub_offDiag_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : Matrix (Fin k) (Fin k) ℝ) (c : ℝ),
      IsCorrelationMatrix W →
      2 * (k : ℝ) ^ 2 * maxOffDiagAbs W ≤ 1 / 4 →
      c ^ 2 * maxOffDiagAbs W ≤ 1 →
      1 ≤ c →
      |ProbabilityTheory.multivariateGaussianQ W (constThreshold k c) /
          (ProbabilityTheory.gaussianQ c ^ k) -
        (1 + (c ^ 2 / 2) * offDiagSum W)| ≤
        C * (maxOffDiagAbs W + c ^ 4 * maxOffDiagAbs W ^ 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, le_rfl, fun W c _ _ _ _ ↦ by simp [offDiagSum_def]⟩
  · let C_A : ℝ := 2 * ((2 : ℝ) ^ ((k : ℝ) / 2) + 1) * (Nat.factorial k : ℝ)
    let C_B : ℝ := Real.exp ((k : ℝ) ^ 3) * (k : ℝ) ^ 6 + (k : ℝ) ^ 4
    let C_AB : ℝ := C_A * Real.exp ((k : ℝ) ^ 3) + C_B
    let C_Q : ℝ := (2 : ℝ) ^ ((k : ℝ) / 2) * Real.exp ((k : ℝ) ^ 3) *
      (48 * (k : ℝ) ^ 3 * (4 : ℝ) ^ (k - 1))
    refine ⟨max C_Q C_AB, le_max_iff.mpr (Or.inl (by positivity)), fun W c hW hr₁ hcr hc ↦ ?_⟩
    set r : ℝ := maxOffDiagAbs W
    have hr0 : 0 ≤ r := maxOffDiagAbs_nonneg W
    have hk_lin : (k : ℝ) * r ≤ 1 / 2 := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hW_pd : W.PosDef := posDef_of_isCorrelationMatrix_small hW (by linarith)
    let H : Matrix (Fin k) (Fin k) ℝ := 1 - W⁻¹
    let Z : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦
      c * (∑ i : Fin k, ∑ j : Fin k, H i j * (x j - c)) +
        (1 / 2 : ℝ) * (∑ i : Fin k, ∑ j : Fin k, H i j * (x i - c) * (x j - c))
    have hH_symm : ∀ i j : Fin k, H j i = H i j := fun i j ↦ by
      have hsym := Matrix.isHermitian_iff_isSymm.mp hW_pd.inv.isHermitian
      simp only [H, Matrix.sub_apply, Matrix.one_apply, eq_comm, hsym.apply j i]
    have hpdf_fac : ∀ x : EuclideanSpace ℝ (Fin k),
        TauCeti.Probability.multivariateGaussianPDFReal 0 W x =
          (W.det ^ (-(1 : ℝ) / 2) * Real.exp ((c ^ 2 / 2) * ∑ i : Fin k, ∑ j : Fin k, H i j)) *
            (TauCeti.Probability.multivariateGaussianPDFReal 0 1 x * Real.exp (Z x)) := fun x ↦ by
      have hH_split : ∑ i : Fin k, ∑ j : Fin k, H i j * x i * x j =
          c ^ 2 * (∑ i : Fin k, ∑ j : Fin k, H i j) +
            c * (∑ i : Fin k, ∑ j : Fin k, H i j * (x i - c)) +
            c * (∑ i : Fin k, ∑ j : Fin k, H i j * (x j - c)) +
            ∑ i : Fin k, ∑ j : Fin k, H i j * (x i - c) * (x j - c) := by
        simp_rw [show ∀ i j : Fin k, H i j * x i * x j = c ^ 2 * H i j +
          c * (H i j * (x i - c)) + c * (H i j * (x j - c)) +
          H i j * (x i - c) * (x j - c) from fun i j ↦ by ring,
          Finset.sum_add_distrib, Finset.mul_sum]
      have hsym_sum : ∑ i : Fin k, ∑ j : Fin k, H i j * (x i - c) =
          ∑ i : Fin k, ∑ j : Fin k, H i j * (x j - c) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hH_symm i j]
      have hdp : x.ofLp ⬝ᵥ (W⁻¹).mulVec x.ofLp =
          (∑ i : Fin k, x i ^ 2) - ∑ i : Fin k, ∑ j : Fin k, H i j * x i * x j := by
        have hrow : ∀ i : Fin k, x i * ∑ j : Fin k, (W⁻¹) i j * x j =
            x i ^ 2 - ∑ j : Fin k, H i j * x i * x j := fun i ↦ by
          simp_rw [show ∀ j : Fin k, (W⁻¹) i j * x j =
            (1 : Matrix (Fin k) (Fin k) ℝ) i j * x j - H i j * x j from fun j ↦ by simp [H]; ring,
            Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_sub, Finset.mul_sum]
          congr 1; · ring
          · exact Finset.sum_congr rfl fun j _ ↦ by ring
        calc x.ofLp ⬝ᵥ (W⁻¹).mulVec x.ofLp
          _ = ∑ i : Fin k, (x i ^ 2 - ∑ j : Fin k, H i j * x i * x j) :=
              Finset.sum_congr rfl fun i _ ↦ hrow i
          _ = (∑ i : Fin k, x i ^ 2) - ∑ i : Fin k, ∑ j : Fin k, H i j * x i * x j := by
              simp only [Finset.sum_sub_distrib]
      have hdot : ⟪x - 0, (W⁻¹).toEuclideanLin (x - 0)⟫ = x.ofLp ⬝ᵥ (W⁻¹).mulVec x.ofLp := by
        simp only [sub_zero, PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply,
          conj_trivial, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [TauCeti.Probability.multivariateGaussianPDFReal_def 0 W]; dsimp only
      rw [show -⟪x - 0, (W⁻¹).toEuclideanLin (x - 0)⟫ / 2 =
          -(1 / 2 : ℝ) * (∑ i : Fin k, x i ^ 2) +
            ((c ^ 2 / 2) * ∑ i : Fin k, ∑ j : Fin k, H i j) + Z x by
          rw [hdot, hdp, hH_split, hsym_sum]; dsimp only [Z]; ring,
        Real.exp_add, Real.exp_add, multivariateGaussianPDFReal_zero_one_eq_prod,
        TauCeti.Probability.prod_gaussianPDFReal_zero_one, Fintype.card_fin,
        show -(∑ i : Fin k, x i ^ 2) / 2 = -(1 / 2 : ℝ) * ∑ i : Fin k, x i ^ 2 by ring]
      ring
    set A : ℝ := W.det ^ (-(1 : ℝ) / 2)
    set S₁ : ℝ := (c ^ 2 / 2) * ∑ i : Fin k, ∑ j : Fin k, H i j
    set S₀ : ℝ := (c ^ 2 / 2) * offDiagSum W
    set B : ℝ := Real.exp S₁
    let U : Set (EuclideanSpace ℝ (Fin k)) := {x | ∀ i, c < x i}
    have hmain_int := exp_ratio_integral_sub_one_le hk hW hr₁ hc
    set J : ℝ := ∫ x in U, TauCeti.Probability.multivariateGaussianPDFReal 0 1 x * Real.exp (Z x)
    set Q_rat : ℝ := J / ProbabilityTheory.gaussianQ c ^ k
    have hF_eq : ProbabilityTheory.multivariateGaussianQ W (constThreshold k c) /
        ProbabilityTheory.gaussianQ c ^ k = A * B * Q_rat := by
      rw [ProbabilityTheory.multivariateGaussianQ_eq_setIntegral_pdf hW_pd]
      have hU_meas : MeasurableSet U :=
        (show U = ⋂ i : Fin k, (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) ⁻¹' Set.Ioi c from by
          ext x; simp [U]) ▸ MeasurableSet.iInter fun i ↦
          measurableSet_Ioi.preimage (EuclideanSpace.proj i).continuous.measurable
      have hint_eq :
          (∫ x in U, TauCeti.Probability.multivariateGaussianPDFReal 0 W x) = A * B * J := by
        rw [← integral_const_mul]; exact setIntegral_congr_fun hU_meas fun x _ ↦ hpdf_fac x
      rw [show {x : EuclideanSpace ℝ (Fin k) | ∀ i, constThreshold k c i < x i} = U from by
        ext x; simp [U], hint_eq, mul_div_assoc]
    have hc4_ge_1 : 1 ≤ c ^ 4 := one_le_pow₀ hc
    have hA_bound : |A| ≤ (2 : ℝ) ^ ((k : ℝ) / 2) :=
      (abs_of_nonneg (Real.rpow_nonneg hW_pd.det_pos.le _)).trans_le
        (det_rpow_neg_half_le_of_small hW hk_lin)
    have hH_sum : |∑ i : Fin k, ∑ j : Fin k, H i j| ≤ 2 * (k : ℝ) ^ 3 * r :=
      calc |∑ i : Fin k, ∑ j : Fin k, H i j|
        _ ≤ ∑ i : Fin k, ∑ j : Fin k, |H i j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, 2 * (k : ℝ) * r :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              abs_one_sub_inv_apply_le_of_small hW hk_lin i j
        _ = 2 * (k : ℝ) ^ 3 * r := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have habs_S₁ : |S₁| ≤ (k : ℝ) ^ 3 * c ^ 2 * r := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < c ^ 2 / 2)]
      exact (mul_le_mul_of_nonneg_left hH_sum (by positivity)).trans_eq (by ring)
    have hS₁_bound : |S₁| ≤ (k : ℝ) ^ 3 := habs_S₁.trans (by
      calc (k : ℝ) ^ 3 * c ^ 2 * r = (k : ℝ) ^ 3 * (c ^ 2 * r) := by ring
        _ ≤ (k : ℝ) ^ 3 * 1 := mul_le_mul_of_nonneg_left hcr (by positivity)
        _ = (k : ℝ) ^ 3 := mul_one _)
    have hS_diff : |S₁ - S₀| ≤ (k : ℝ) ^ 4 * c ^ 4 * r ^ 2 := by
      have hsum_diff := calc |∑ i : Fin k, ∑ j : Fin k, H i j - offDiagSum W|
        _ = |∑ i : Fin k, ∑ j : Fin k, (H i j - (W - 1) i j)| := by
            rw [← sum_sub_one_eq_offDiagSum hW, ← Finset.sum_sub_distrib]
            simp_rw [← Finset.sum_sub_distrib]
        _ ≤ ∑ i : Fin k, ∑ j : Fin k, |H i j - (W - 1) i j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, 2 * (k : ℝ) ^ 2 * r ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              abs_one_sub_inv_sub_apply_le_of_small hW hk_lin i j
        _ = 2 * (k : ℝ) ^ 4 * r ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [show S₁ - S₀ = (c ^ 2 / 2) * ((∑ i : Fin k, ∑ j : Fin k, H i j) - offDiagSum W) by
        dsimp only [S₁, S₀]; ring, abs_mul, abs_of_pos (by positivity : 0 < c ^ 2 / 2)]
      exact (mul_le_mul_of_nonneg_left hsum_diff (by positivity)).trans (by
        rw [show (c ^ 2 / 2) * (2 * (k : ℝ) ^ 4 * r ^ 2) = (k : ℝ) ^ 4 * c ^ 2 * r ^ 2 by ring]
        gcongr; norm_num)
    have hB_bound : |B| ≤ Real.exp ((k : ℝ) ^ 3) := (abs_of_pos (Real.exp_pos _)).trans_le
      (Real.exp_le_exp.mpr ((le_abs_self S₁).trans hS₁_bound))
    have hB_err : |B - (1 + S₀)| ≤ C_B * (c ^ 4 * r ^ 2) := by
      have hS₁_sq : S₁ ^ 2 ≤ (k : ℝ) ^ 6 * c ^ 4 * r ^ 2 := by
        rw [← sq_abs S₁]; exact (pow_le_pow_left₀ (abs_nonneg _) habs_S₁ 2).trans_eq (by ring)
      rw [show B - (1 + S₀) = (B - (1 + S₁)) + (S₁ - S₀) by ring]
      exact (abs_add_le _ _).trans ((add_le_add ((abs_exp_sub_one_sub_le hS₁_bound).trans
        (mul_le_mul_of_nonneg_left hS₁_sq (Real.exp_pos _).le)) hS_diff).trans_eq
          (by dsimp only [C_B]; ring))
    have hAB_err : |A * B - (1 + S₀)| ≤ C_AB * (c ^ 4 * r ^ 2) := by
      rw [show A * B - (1 + S₀) = (A - 1) * B + (B - (1 + S₀)) by ring]
      have hr2_le : r ^ 2 ≤ c ^ 4 * r ^ 2 := le_mul_of_one_le_left (sq_nonneg r) hc4_ge_1
      calc |(A - 1) * B + (B - (1 + S₀))|
        _ ≤ |A - 1| * |B| + |B - (1 + S₀)| := (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ (C_A * (c ^ 4 * r ^ 2)) * Real.exp ((k : ℝ) ^ 3) + C_B * (c ^ 4 * r ^ 2) :=
            add_le_add ((mul_le_mul (abs_det_rpow_neg_half_sub_one_le hW hk_lin) hB_bound
              (abs_nonneg B) (by positivity)).trans (by gcongr)) hB_err
        _ = C_AB * (c ^ 4 * r ^ 2) := by dsimp only [C_AB]; ring
    rw [hF_eq, show A * B * Q_rat - (1 + S₀) = (A * B) * (Q_rat - 1) + (A * B - (1 + S₀)) by ring]
    calc |(A * B) * (Q_rat - 1) + (A * B - (1 + S₀))|
      _ ≤ |A| * |B| * |Q_rat - 1| + |A * B - (1 + S₀)| := by
          have h1 := abs_add_le ((A * B) * (Q_rat - 1)) (A * B - (1 + S₀))
          rwa [abs_mul, abs_mul] at h1
      _ ≤ C_Q * r + C_AB * (c ^ 4 * r ^ 2) := add_le_add ((mul_le_mul (mul_le_mul hA_bound
          hB_bound (abs_nonneg B) (by positivity)) hmain_int.2 (abs_nonneg _)
          (by positivity)).trans_eq (by dsimp only [C_Q]; ring)) hAB_err
      _ ≤ max C_Q C_AB * (r + c ^ 4 * r ^ 2) := by
          have := mul_le_mul_of_nonneg_right (le_max_left C_Q C_AB) hr0
          have := mul_le_mul_of_nonneg_right (le_max_right C_Q C_AB)
            (mul_nonneg (pow_nonneg (by linarith : 0 ≤ c) 4) (sq_nonneg r)); linarith

private lemma offDiagSum_submatrix_orderEmb {n k : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    {S : Finset (Fin n)} (hS : S.card = k) :
    offDiagSum (R.submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS)) =
      ∑ u ∈ S, ∑ v ∈ S.erase u, R u v := by
  rw [offDiagSum_def]; let e := S.orderEmbOfFin hS
  have himg : (Finset.univ : Finset (Fin k)).image e = S := by
    ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ S.orderEmbOfFin_mem hS i, fun hu ↦ ?_⟩
    have hmap : (Finset.univ : Finset (Fin k)).map e.toEmbedding = S := by ext x; simp [e]
    rw [← hmap, Finset.mem_map] at hu; obtain ⟨i, _, hi⟩ := hu; exact ⟨i, hi⟩
  calc ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, R (e i) (e j)
    _ = ∑ i : Fin k, ∑ v ∈ (Finset.univ.erase i).image e, R (e i) v :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.sum_image fun a _ b _ h ↦ e.injective h).symm
    _ = ∑ i : Fin k, ∑ v ∈ S.erase (e i), R (e i) v :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Finset.image_erase e.injective Finset.univ i, himg]
    _ = ∑ u ∈ (Finset.univ : Finset (Fin k)).image e, ∑ v ∈ S.erase u, R u v :=
        (Finset.sum_image (f := fun u ↦ ∑ v ∈ S.erase u, R u v) fun i _ j _ h ↦ e.injective h).symm
    _ = ∑ u ∈ S, ∑ v ∈ S.erase u, R u v := by rw [himg]

private lemma submatrix_expansion_bound {n k : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsCorrelationMatrix R) {c C : ℝ} (hc1 : 1 ≤ c)
    (hmax_n : maxOffDiagAbs R ≤ 1 / (8 * (k : ℝ) ^ 2 + 4)) (hcr_n : c ^ 2 * maxOffDiagAbs R ≤ 1)
    (hC : ∀ (W : Matrix (Fin k) (Fin k) ℝ) (c : ℝ),
      IsCorrelationMatrix W → 2 * (k : ℝ) ^ 2 * maxOffDiagAbs W ≤ 1 / 4 →
      c ^ 2 * maxOffDiagAbs W ≤ 1 → 1 ≤ c →
      |ProbabilityTheory.multivariateGaussianQ W (constThreshold k c) /
          (ProbabilityTheory.gaussianQ c ^ k) - (1 + (c ^ 2 / 2) * offDiagSum W)| ≤
        C * (maxOffDiagAbs W + c ^ 4 * maxOffDiagAbs W ^ 2))
    {S : Finset (Fin n)} (hSk : S.card = k) :
    maxOffDiagAbs (R.submatrix (S.orderEmbOfFin hSk) (S.orderEmbOfFin hSk)) ≤ maxOffDiagAbs R ∧
    |subsetJointTail R c S / ProbabilityTheory.gaussianQ c ^ k -
        (1 + (c ^ 2 / 2) * ∑ u ∈ S, ∑ v ∈ S.erase u, R u v)| ≤
      C * (maxOffDiagAbs (R.submatrix (S.orderEmbOfFin hSk) (S.orderEmbOfFin hSk)) +
        c ^ 4 * maxOffDiagAbs (R.submatrix (S.orderEmbOfFin hSk) (S.orderEmbOfFin hSk)) ^ 2) := by
  let e := (S.orderEmbOfFin hSk).toEmbedding; let W := R.submatrix e e
  have hrW : maxOffDiagAbs W ≤ maxOffDiagAbs R := maxOffDiagAbs_submatrix_le R e
  have hrW₁ : 2 * (k : ℝ) ^ 2 * maxOffDiagAbs W ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (hrW.trans hmax_n) (by positivity)).trans (by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hmain := hC W c (hR.submatrix e) hrW₁
    ((mul_le_mul_of_nonneg_left hrW (sq_nonneg _)).trans hcr_n) hc1
  rw [← show subsetJointTail R c S = ProbabilityTheory.multivariateGaussianQ W (constThreshold k c)
    by rw [subsetJointTail_eq_orderEmbOfFin hR.posSemidef c hSk,
      ProbabilityTheory.multivariateGaussianQ_def]; congr 1; ext x; simp,
    show W = R.submatrix (S.orderEmbOfFin hSk) (S.orderEmbOfFin hSk) from rfl,
    offDiagSum_submatrix_orderEmb R hSk] at hmain
  exact ⟨hrW, hmain⟩

private lemma abs_sum_erase_le_sq_mul_maxOffDiagAbs {n k : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    {S : Finset (Fin n)} (hSk : S.card = k) :
    |∑ u ∈ S, ∑ v ∈ S.erase u, R u v| ≤ (k : ℝ) ^ 2 * maxOffDiagAbs R :=
  calc |∑ u ∈ S, ∑ v ∈ S.erase u, R u v|
    _ ≤ ∑ u ∈ S, ∑ v ∈ S.erase u, |R u v| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _u ∈ S, ∑ _v ∈ S, maxOffDiagAbs R :=
        Finset.sum_le_sum fun u _ ↦ (Finset.sum_le_sum fun v hv ↦
          abs_apply_le_maxOffDiagAbs R (Finset.ne_of_mem_erase hv).symm).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset u S)
            fun _ _ _ ↦ maxOffDiagAbs_nonneg R)
    _ = (k : ℝ) ^ 2 * maxOffDiagAbs R := by
        simp only [Finset.sum_const, hSk, nsmul_eq_mul]; ring

/-- **First-order joint upper-tail asymptotic**: under $n Q(c_n) \to \alpha > 0$ and
$c_n^2 \max_{i \ne j} |(R_n)_{ij}| \to 0$, any sequence of $k$-element subsets $S_n$ eventually
of cardinality $k$ satisfies $P(\forall u \in S_n,\, X_{n, u} > c_n) \sim (\alpha / n)^k$. -/
theorem isEquivalent_subsetJointTail_pow_div {k : ℕ}
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (hR : ∀ n, IsCorrelationMatrix (R n))
    {α : ℝ} {c : ℕ → ℝ} (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α))
    (hc_r : Filter.Tendsto (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (R n)) Filter.atTop (nhds 0))
    {S : ∀ n : ℕ, Finset (Fin n)} (hS : ∀ᶠ n : ℕ in Filter.atTop, (S n).card = k) :
    (fun n : ℕ ↦ subsetJointTail (R n) (c n) (S n)) ~[Filter.atTop]
      (fun n : ℕ ↦ (α / (n : ℝ)) ^ k) := by
  refine Asymptotics.IsEquivalent.trans ?_ ((isEquivalent_gaussianQ_const_div hα hc).pow k)
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  obtain ⟨C, hC0, hC⟩ := multivariateGaussianQ_div_pow_sub_one_sub_offDiag_le k
  have hmax := tendsto_maxOffDiagAbs_zero_of_tendsto_sq_mul hc hc_r
  have hcTop := tendsto_atTop_of_tendsto_gaussianQ_zero (tendsto_gaussianQ_zero_of_tendsto_mul hc)
  have hdiff_zero : Filter.Tendsto
      (fun n : ℕ ↦ subsetJointTail (R n) (c n) (S n) / ProbabilityTheory.gaussianQ (c n) ^ k - 1)
      Filter.atTop (nhds 0) := by
    have herr_lim : Filter.Tendsto
        (fun n : ℕ ↦ ((k : ℝ) ^ 2 / 2) * ((c n) ^ 2 * maxOffDiagAbs (R n)) +
          C * (maxOffDiagAbs (R n) + ((c n) ^ 2 * maxOffDiagAbs (R n)) ^ 2))
        Filter.atTop (nhds 0) := by
      have hlim := (hc_r.const_mul ((k : ℝ) ^ 2 / 2)).add
        ((hmax.add (hc_r.pow 2)).const_mul C)
      rw [zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_zero, mul_zero, add_zero] at hlim
      exact hlim
    refine squeeze_zero_norm' ?_ herr_lim
    filter_upwards [hS, hmax.eventually_le_const (show (0 : ℝ) < 1 / (8 * (k : ℝ) ^ 2 + 4) by
        positivity), hc_r.eventually_le_const zero_lt_one, hcTop.eventually_ge_atTop 1] with
        n hSn hmax_n hcr_n hc1
    obtain ⟨hrW, hmain⟩ := submatrix_expansion_bound (hR n) hc1 hmax_n hcr_n hC hSn
    let W := (R n).submatrix ((S n).orderEmbOfFin hSn) ((S n).orderEmbOfFin hSn)
    have hoff_le : |(c n ^ 2 / 2) * ∑ u ∈ S n, ∑ v ∈ (S n).erase u, R n u v| ≤
        ((k : ℝ) ^ 2 / 2) * ((c n) ^ 2 * maxOffDiagAbs (R n)) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg (c n)) zero_le_two)]
      exact (mul_le_mul_of_nonneg_left (abs_sum_erase_le_sq_mul_maxOffDiagAbs (R n) hSn)
        (div_nonneg (sq_nonneg (c n)) zero_le_two)).trans_eq (by ring)
    have hc4_eq : c n ^ 4 * maxOffDiagAbs W ^ 2 ≤ ((c n) ^ 2 * maxOffDiagAbs (R n)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (mul_nonneg (sq_nonneg (c n)) (maxOffDiagAbs_nonneg W))
        (mul_le_mul_of_nonneg_left hrW (sq_nonneg (c n))) 2
      linarith [show c n ^ 4 * maxOffDiagAbs W ^ 2 = (c n ^ 2 * maxOffDiagAbs W) ^ 2 by ring]
    rw [Real.norm_eq_abs, show subsetJointTail (R n) (c n) (S n) /
        ProbabilityTheory.gaussianQ (c n) ^ k - 1 =
        (subsetJointTail (R n) (c n) (S n) / ProbabilityTheory.gaussianQ (c n) ^ k -
          (1 + (c n ^ 2 / 2) * ∑ u ∈ S n, ∑ v ∈ (S n).erase u, R n u v)) +
          (c n ^ 2 / 2) * ∑ u ∈ S n, ∑ v ∈ (S n).erase u, R n u v by ring]
    have hadd := (abs_add_le _ _).trans (add_le_add hmain hoff_le)
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hrW hc4_eq) hC0
    linarith
  simpa [Pi.div_def] using hdiff_zero.add_const (1 : ℝ)

/-- First-order joint upper-tail asymptotic specialized to `IsNearlyIndependentSeq R β`. -/
theorem isEquivalent_subsetJointTail_pow_div_nearlyIndependent {k : ℕ}
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {β α : ℝ} {c : ℕ → ℝ}
    (hR : IsNearlyIndependentSeq R β) (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α))
    {S : ∀ n : ℕ, Finset (Fin n)} (hS : ∀ᶠ n : ℕ in Filter.atTop, (S n).card = k) :
    (fun n : ℕ ↦ subsetJointTail (R n) (c n) (S n)) ~[Filter.atTop]
      (fun n : ℕ ↦ (α / (n : ℝ)) ^ k) :=
  isEquivalent_subsetJointTail_pow_div hR.isCorrelationMatrix hα hc
    (hR.tendsto_sq_mul_maxOffDiagAbs_zero hα hc) hS

/-- **Second-order joint upper-tail asymptotic (Equation (230))**: under $n Q(c_n) \to \alpha > 0$
and $c_n^2 \max_{i \ne j} |(R_n)_{ij}| \to 0$, any sequence of coordinate subsets $S_n$ with
$|S_n| = k$ eventually satisfies
$P(\forall u \in S_n,\, X_{n, u} > c_n) \sim (\alpha / n)^k
(1 + \frac{c_n^2}{2} \sum_{u \ne v \in S_n} (R_n)_{uv})$. -/
theorem isEquivalent_subsetJointTail_pow_div_corr {k : ℕ}
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (hR : ∀ n, IsCorrelationMatrix (R n))
    {α : ℝ} {c : ℕ → ℝ} (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α))
    (hc_r : Filter.Tendsto (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (R n)) Filter.atTop (nhds 0))
    {S : ∀ n : ℕ, Finset (Fin n)} (hS : ∀ᶠ n : ℕ in Filter.atTop, (S n).card = k) :
    (fun n : ℕ ↦ subsetJointTail (R n) (c n) (S n)) ~[Filter.atTop]
      (fun n : ℕ ↦ (α / (n : ℝ)) ^ k *
        (1 + (c n) ^ 2 / 2 * ∑ u ∈ S n, ∑ v ∈ (S n).erase u, R n u v)) := by
  refine (isEquivalent_subsetJointTail_pow_div hR hα hc hc_r hS).trans ?_
  have hcorr_zero : Filter.Tendsto
      (fun n : ℕ ↦ (c n) ^ 2 / 2 * ∑ u ∈ S n, ∑ v ∈ (S n).erase u, R n u v)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hc_r.const_mul ((k : ℝ) ^ 2 / 2))
    filter_upwards [hS] with n hSn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg (c n)) zero_le_two)]
    exact (mul_le_mul_of_nonneg_left (abs_sum_erase_le_sq_mul_maxOffDiagAbs (R n) hSn)
      (div_nonneg (sq_nonneg (c n)) zero_le_two)).trans_eq (by ring)
  have hfactor : (fun n : ℕ ↦
      (1 : ℝ) + (c n) ^ 2 / 2 * ∑ u ∈ S n, ∑ v ∈ (S n).erase u, R n u v) ~[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) :=
    Asymptotics.isEquivalent_of_tendsto_one
      (by simpa [Pi.div_def] using hcorr_zero.const_add (1 : ℝ))
  refine ((Asymptotics.IsEquivalent.refl (l := Filter.atTop)
      (u := fun n : ℕ ↦ (α / (n : ℝ)) ^ k)).mul hfactor.symm).congr'
    (Filter.Eventually.of_forall fun _ ↦ by simp) EventuallyEq.rfl

/-- Second-order joint upper-tail asymptotic (Equation (230)) specialized to
`IsNearlyIndependentSeq R β`. -/
theorem isEquivalent_subsetJointTail_pow_div_corr_nearlyIndependent {k : ℕ}
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {β α : ℝ} {c : ℕ → ℝ}
    (hR : IsNearlyIndependentSeq R β) (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α))
    {S : ∀ n : ℕ, Finset (Fin n)} (hS : ∀ᶠ n : ℕ in Filter.atTop, (S n).card = k) :
    (fun n : ℕ ↦ subsetJointTail (R n) (c n) (S n)) ~[Filter.atTop]
      (fun n : ℕ ↦ (α / (n : ℝ)) ^ k *
        (1 + (c n) ^ 2 / 2 * ∑ u ∈ S n, ∑ v ∈ (S n).erase u, R n u v)) :=
  isEquivalent_subsetJointTail_pow_div_corr hR.isCorrelationMatrix hα hc
    (hR.tendsto_sq_mul_maxOffDiagAbs_zero hα hc) hS

/-- **Uniform second-order joint upper-tail expansion**: uniformly over all $k$-element
coordinate subsets $S \subseteq \{0, \dots, n - 1\}$,
$F_S(c_n) / Q(c_n)^k - (1 + \frac{c_n^2}{2}\sum_{u \ne v \in S} (R_n)_{uv}) =
o(c_n^2 \max_{i \ne j} |(R_n)_{ij}|)$. -/
theorem subsetJointTail_div_gaussianQ_pow_uniform (k : ℕ)
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (hR : ∀ n, IsCorrelationMatrix (R n))
    {α : ℝ} {c : ℕ → ℝ}
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α))
    (hc_r : Filter.Tendsto (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (R n)) Filter.atTop (nhds 0)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        |subsetJointTail (R n) (c n) S / ProbabilityTheory.gaussianQ (c n) ^ k -
            (1 + (c n ^ 2 / 2) * ∑ u ∈ S, ∑ v ∈ S.erase u, R n u v)| ≤
          ε * ((c n) ^ 2 * maxOffDiagAbs (R n)) := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := multivariateGaussianQ_div_pow_sub_one_sub_offDiag_le k
  have hmax := tendsto_maxOffDiagAbs_zero_of_tendsto_sq_mul hc hc_r
  have hcTop := tendsto_atTop_of_tendsto_gaussianQ_zero (tendsto_gaussianQ_zero_of_tendsto_mul hc)
  let C' := C + 1
  have hC'_pos : 0 < C' := by linarith
  have hinv_c : Filter.Tendsto (fun n : ℕ ↦ (c n)⁻¹ ^ 2) Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hcTop).pow 2
  filter_upwards [hmax.eventually_le_const (show (0 : ℝ) < 1 / (8 * (k : ℝ) ^ 2 + 4) by positivity),
    hc_r.eventually_le_const zero_lt_one, hcTop.eventually_ge_atTop 1,
    hinv_c.eventually_le_const (div_pos hε (by linarith : 0 < 2 * C')),
    hc_r.eventually_le_const (div_pos hε (by linarith : 0 < 2 * C'))] with
      n hmax_n hcr_n hc1 hinv_cn hcr_small S hSmem
  have hSk : S.card = k := (Finset.mem_powersetCard.mp hSmem).2
  obtain ⟨hrW, hmain⟩ := submatrix_expansion_bound (hR n) hc1 hmax_n hcr_n hC hSk
  let W := (R n).submatrix (S.orderEmbOfFin hSk) (S.orderEmbOfFin hSk)
  have hc_ne : c n ≠ 0 := by linarith
  have h1 : maxOffDiagAbs W ≤ (ε / (2 * C')) * ((c n) ^ 2 * maxOffDiagAbs (R n)) :=
    (show maxOffDiagAbs W = ((c n)⁻¹ ^ 2) * (c n ^ 2 * maxOffDiagAbs W) by field_simp [hc_ne]) ▸
      mul_le_mul hinv_cn (mul_le_mul_of_nonneg_left hrW (sq_nonneg _))
        (mul_nonneg (sq_nonneg (c n)) (maxOffDiagAbs_nonneg W)) (div_nonneg hε.le (by linarith))
  have h_cr_le := mul_le_mul_of_nonneg_left hrW (sq_nonneg (c n))
  have h2 : c n ^ 4 * maxOffDiagAbs W ^ 2 ≤ (ε / (2 * C')) * ((c n) ^ 2 * maxOffDiagAbs (R n)) :=
    (show c n ^ 4 * maxOffDiagAbs W ^ 2 = (c n ^ 2 * maxOffDiagAbs W) *
        (c n ^ 2 * maxOffDiagAbs W) by ring) ▸
      mul_le_mul (h_cr_le.trans hcr_small) h_cr_le
        (mul_nonneg (sq_nonneg (c n)) (maxOffDiagAbs_nonneg W)) (div_nonneg hε.le (by linarith))
  have hsum_12 : maxOffDiagAbs W + c n ^ 4 * maxOffDiagAbs W ^ 2 ≤
      (ε / C') * ((c n) ^ 2 * maxOffDiagAbs (R n)) := by
    have hε' : ε / (2 * C') * ((c n) ^ 2 * maxOffDiagAbs (R n)) +
        ε / (2 * C') * ((c n) ^ 2 * maxOffDiagAbs (R n)) =
        (ε / C') * ((c n) ^ 2 * maxOffDiagAbs (R n)) := by field_simp [hC'_pos.ne']; ring
    linarith [h1, h2]
  exact hmain.trans ((mul_le_mul (by linarith : C ≤ C') hsum_12
    (add_nonneg (maxOffDiagAbs_nonneg W) (mul_nonneg (pow_nonneg (by linarith : 0 ≤ c n) 4)
      (sq_nonneg _))) hC'_pos.le).trans_eq (by field_simp [hC'_pos.ne']))

/-- Uniform second-order joint upper-tail expansion specialized to `IsNearlyIndependentSeq R β`. -/
theorem subsetJointTail_div_gaussianQ_pow_uniform_nearlyIndependent (k : ℕ)
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {β α : ℝ} {c : ℕ → ℝ}
    (hR : IsNearlyIndependentSeq R β) (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        |subsetJointTail (R n) (c n) S / ProbabilityTheory.gaussianQ (c n) ^ k -
            (1 + (c n ^ 2 / 2) * ∑ u ∈ S, ∑ v ∈ S.erase u, R n u v)| ≤
          ε * ((c n) ^ 2 * maxOffDiagAbs (R n)) :=
  subsetJointTail_div_gaussianQ_pow_uniform k hR.isCorrelationMatrix hc
    (hR.tendsto_sq_mul_maxOffDiagAbs_zero hα hc)

end Papers.arxiv_2306_10546

end
end
