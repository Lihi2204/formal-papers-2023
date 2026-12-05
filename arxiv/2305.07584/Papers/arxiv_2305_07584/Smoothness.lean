module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biqian Feng, Chenyuan Feng, Daquan Feng,
   Yongpeng Wu, Xiang-Gen Xia, "Proactive Content Caching Scheme in Urban Vehicular Networks",
   arXiv:2305.07584 (v1), https://arxiv.org/abs/2305.07584. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SigmoidRegularity
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2305_07584.CachingGradients

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Global Lipschitz Continuity of Objective and Constraint Gradients (Proposition 0)

This module proves global Lipschitz continuity of the gradients of the sigmoid-relaxed RSU and
MBS capacity constraints and the relaxed total expected caching cost under standard Lean axioms,
establishing Proposition 0 (Equation (27) and Appendix A) of `arXiv:2305.07584v1`.

Because `Real.sigmoid` takes values in `(0, 1)` and both `Real.sigmoid` and `deriv Real.sigmoid`
are globally `(1 / 4)`-Lipschitz and uniformly bounded on `ℝ`, the gradients are globally
Lipschitz continuous across `EuclideanSpace ℝ (Fin F)` and `CachingJointSpace M R F` (strengthening
the local Lipschitz statement in the source paper).

## Main declarations

- **Constraint gradient smoothness**: `constraintGradLipConst`, `constraintGradLipConst_def`,
  `constraintGradLipConst_nonneg`, `rsuConstraintGrad_lipschitz`, `mbsConstraintGrad_lipschitz`,
  `hasLipschitzGrad_relaxedRsuConstraint`, `hasLipschitzGrad_relaxedMbsConstraint`.
- **Retrieval delay partial smoothness**: `retrievalDelayRsuPartialLip`,
  `retrievalDelayRsuPartialLip_def`, `lipschitzWith_retrievalDelayRsuPartial`,
  `exists_lipschitz_retrievalDelayRsuPartial`, `retrievalDelayMbsPartialLip`,
  `retrievalDelayMbsPartialLip_def`, `lipschitzWith_retrievalDelayMbsPartial`,
  `exists_lipschitz_retrievalDelayMbsPartial`.
- **Cost gradient smoothness and Proposition 0**: `costGradLipConst`, `costGradLipConst_def`,
  `costGradLipConst_nonneg`, `relaxedCachingCostGrad_lipschitz`,
  `hasLipschitzGrad_relaxedCachingCost`, `exists_lipschitz_relaxedCachingCostGrad`,
  `prop0_lipschitz_gradients`.
- **Non-vacuity**: `exists_nontrivial_prop0_caching_network`.

## Source correspondence

- `FINAL_VERSION.tex`: Section 6.2, Proposition 0
  (`\label{prop0}`, Equation (27)) and Appendix A.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_07584

open scoped ENNReal NNReal RealInnerProductSpace

public section

noncomputable section

/-! ### 1. Internal Boundedness, Lipschitz, and Joint-Norm Helpers -/

section PrivateHelpers

private lemma hasFDerivAt_innerSL_of_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g x : E}
    (hg : HasGradientAt f g x) :
    HasFDerivAt f (innerSL ℝ g) x := by
  refine (hasGradientAt_iff_hasFDerivAt.mp hg).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

private lemma edist_real_eq_ofReal_abs (u v : ℝ) : edist u v = ENNReal.ofReal |u - v| := by
  rw [edist_dist, Real.dist_eq]

private lemma lipschitzWith_const_mul_real {E : Type*} [PseudoEMetricSpace E]
    (c : ℝ) {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) :
    LipschitzWith (‖c‖₊ * K) fun z ↦ c * f z := by
  intro z₁ z₂
  have h1 := hf.edist_le_mul z₁ z₂
  rw [edist_real_eq_ofReal_abs, ← mul_sub, abs_mul, ENNReal.ofReal_mul (abs_nonneg c),
    ← Real.norm_eq_abs, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal,
    ← edist_real_eq_ofReal_abs]
  calc (‖c‖₊ : ℝ≥0∞) * edist (f z₁) (f z₂)
      ≤ (‖c‖₊ : ℝ≥0∞) * ((K : ℝ≥0∞) * edist z₁ z₂) :=
        mul_le_mul_of_nonneg_left h1 zero_le
    _ = ((‖c‖₊ * K : ℝ≥0) : ℝ≥0∞) * edist z₁ z₂ := by push_cast; ring

private lemma lipschitzWith_add_real {E : Type*} [PseudoEMetricSpace E]
    {Kf Kg : ℝ≥0} {f g : E → ℝ} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) :
    LipschitzWith (Kf + Kg) fun z ↦ f z + g z := by
  intro z₁ z₂
  have h1 := hf.edist_le_mul z₁ z₂
  have h2 := hg.edist_le_mul z₁ z₂
  calc edist (f z₁ + g z₁) (f z₂ + g z₂)
      = ENNReal.ofReal |(f z₁ - f z₂) + (g z₁ - g z₂)| := by
        rw [edist_real_eq_ofReal_abs]; ring_nf
    _ ≤ ENNReal.ofReal (|f z₁ - f z₂| + |g z₁ - g z₂|) :=
        ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = edist (f z₁) (f z₂) + edist (g z₁) (g z₂) := by
        rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), edist_real_eq_ofReal_abs,
          edist_real_eq_ofReal_abs]
    _ ≤ (Kf : ℝ≥0∞) * edist z₁ z₂ + (Kg : ℝ≥0∞) * edist z₁ z₂ := add_le_add h1 h2
    _ = ((Kf + Kg : ℝ≥0) : ℝ≥0∞) * edist z₁ z₂ := by push_cast; ring

private lemma lipschitzWith_mul_of_abs_le {E : Type*} [PseudoEMetricSpace E]
    {Bf Bg Kf Kg : ℝ≥0} {f g : E → ℝ}
    (hBf : ∀ z, |f z| ≤ Bf) (hf : LipschitzWith Kf f)
    (hBg : ∀ z, |g z| ≤ Bg) (hg : LipschitzWith Kg g) :
    LipschitzWith (Bf * Kg + Bg * Kf) fun z ↦ f z * g z := by
  intro z₁ z₂
  have hprod :
      |f z₁ * g z₁ - f z₂ * g z₂| ≤ (Bf : ℝ) * |g z₁ - g z₂| + (Bg : ℝ) * |f z₁ - f z₂| := by
    rw [show f z₁ * g z₁ - f z₂ * g z₂ = f z₁ * (g z₁ - g z₂) + (f z₁ - f z₂) * g z₂ by ring]
    have h1 := mul_le_mul_of_nonneg_right (hBf z₁) (abs_nonneg (g z₁ - g z₂))
    have h2 := mul_le_mul_of_nonneg_right (hBg z₂) (abs_nonneg (f z₁ - f z₂))
    linarith [abs_add_le (f z₁ * (g z₁ - g z₂)) ((f z₁ - f z₂) * g z₂),
      abs_mul (f z₁) (g z₁ - g z₂), abs_mul (f z₁ - f z₂) (g z₂)]
  calc edist (f z₁ * g z₁) (f z₂ * g z₂)
      = ENNReal.ofReal |f z₁ * g z₁ - f z₂ * g z₂| := edist_real_eq_ofReal_abs _ _
    _ ≤ ENNReal.ofReal ((Bf : ℝ) * |g z₁ - g z₂| + (Bg : ℝ) * |f z₁ - f z₂|) :=
        ENNReal.ofReal_le_ofReal hprod
    _ = (Bf : ℝ≥0∞) * edist (g z₁) (g z₂) + (Bg : ℝ≥0∞) * edist (f z₁) (f z₂) := by
        rw [ENNReal.ofReal_add (mul_nonneg Bf.coe_nonneg (abs_nonneg _))
          (mul_nonneg Bg.coe_nonneg (abs_nonneg _)),
          ENNReal.ofReal_mul Bf.coe_nonneg, ENNReal.ofReal_mul Bg.coe_nonneg,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
          edist_real_eq_ofReal_abs, edist_real_eq_ofReal_abs]
    _ ≤ (Bf : ℝ≥0∞) * ((Kg : ℝ≥0∞) * edist z₁ z₂) +
          (Bg : ℝ≥0∞) * ((Kf : ℝ≥0∞) * edist z₁ z₂) :=
        add_le_add (mul_le_mul_of_nonneg_left (hg.edist_le_mul z₁ z₂) zero_le)
          (mul_le_mul_of_nonneg_left (hf.edist_le_mul z₁ z₂) zero_le)
    _ = ((Bf * Kg + Bg * Kf : ℝ≥0) : ℝ≥0∞) * edist z₁ z₂ := by push_cast; ring

private lemma lipschitzWith_ite_zero {E : Type*} [PseudoEMetricSpace E]
    (p : Prop) [Decidable p] {K : ℝ≥0} {g : E → ℝ} (hg : LipschitzWith K g) :
    LipschitzWith K fun z ↦ if p then g z else 0 := by
  by_cases hp : p
  · simpa [hp] using hg
  · simpa [hp] using (LipschitzWith.const (0 : ℝ)).weaken (by positivity : (0 : ℝ≥0) ≤ K)

private lemma abs_ite_zero_le {p : Prop} [Decidable p] {x B : ℝ} (hB : 0 ≤ B) (hx : |x| ≤ B) :
    |if p then x else 0| ≤ B := by
  by_cases hp : p <;> simp [hp, hB, hx]

private lemma abs_const_mul_le_of_abs_le_one (c : ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    |c * x| ≤ (‖c‖₊ : ℝ) := by
  rw [abs_mul, coe_nnNorm, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hx (abs_nonneg c)).trans_eq (mul_one _)

private lemma abs_finset_prod_le_one {E ι : Type*} (s : Finset ι)
    (a : ι → E → ℝ) (ha : ∀ i ∈ s, ∀ z, |a i z| ≤ 1) (z : E) : |∏ i ∈ s, a i z| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk, abs_mul]
    have h1 := ha k (Finset.mem_insert_self k s) z
    have h2 := ih (fun i hi z' ↦ ha i (Finset.mem_insert_of_mem hi) z')
    simpa using mul_le_mul h1 h2 (abs_nonneg _) zero_le_one

private lemma lipschitzWith_finset_prod_of_abs_le_one {E ι : Type*} [PseudoEMetricSpace E]
    (s : Finset ι) (a : ι → E → ℝ) {K : ℝ≥0}
    (hB : ∀ i ∈ s, ∀ z, |a i z| ≤ 1) (hL : ∀ i ∈ s, LipschitzWith K (a i)) :
    LipschitzWith ((s.card : ℝ≥0) * K) fun z ↦ ∏ i ∈ s, a i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have hBk : ∀ z, |a k z| ≤ ((1 : ℝ≥0) : ℝ) := fun z ↦ by
      simpa using hB k (Finset.mem_insert_self k s) z
    have hBs : ∀ z, |∏ i ∈ s, a i z| ≤ ((1 : ℝ≥0) : ℝ) := fun z ↦ by
      simpa using abs_finset_prod_le_one s a
        (fun i hi z' ↦ hB i (Finset.mem_insert_of_mem hi) z') z
    have hmul := lipschitzWith_mul_of_abs_le hBk (hL k (Finset.mem_insert_self k s)) hBs
      (ih (fun i hi z' ↦ hB i (Finset.mem_insert_of_mem hi) z')
        (fun i hi ↦ hL i (Finset.mem_insert_of_mem hi)))
    have heq : (fun z ↦ ∏ i ∈ insert k s, a i z) = fun z ↦ a k z * ∏ i ∈ s, a i z := by
      ext z; exact Finset.prod_insert hk
    rw [heq]
    refine hmul.weaken (le_of_eq ?_)
    rw [Finset.card_insert_of_notMem hk]; push_cast; ring

private lemma lipschitzWith_rsuCoord {M R F : ℕ} (r : Fin R) (f : Fin F) :
    LipschitzWith 1 fun z : CachingJointSpace M R F ↦ z.ofLp.1 r f := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  have h1 : |z₁.ofLp.1 r f - z₂.ofLp.1 r f| ≤ ‖z₁.ofLp.1 r - z₂.ofLp.1 r‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z₁.ofLp.1 r - z₂.ofLp.1 r) f
  have h2 : ‖z₁.ofLp.1 r - z₂.ofLp.1 r‖ ≤ ‖z₁.ofLp.1 - z₂.ofLp.1‖ := by
    simpa using PiLp.norm_apply_le (z₁.ofLp.1 - z₂.ofLp.1) r
  have h3 : ‖z₁.ofLp.1 - z₂.ofLp.1‖ ≤ ‖z₁ - z₂‖ := by
    rw [WithLp.prod_norm_eq_of_L2 (z₁ - z₂)]
    refine (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt ?_)
    change ‖z₁.ofLp.1 - z₂.ofLp.1‖ ^ 2 ≤ ‖z₁.ofLp.1 - z₂.ofLp.1‖ ^ 2 + ‖z₁.ofLp.2 - z₂.ofLp.2‖ ^ 2
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact (h1.trans h2).trans h3

private lemma lipschitzWith_mbsCoord {M R F : ℕ} (m : Fin M) (f : Fin F) :
    LipschitzWith 1 fun z : CachingJointSpace M R F ↦ z.ofLp.2 m f := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  have h1 : |z₁.ofLp.2 m f - z₂.ofLp.2 m f| ≤ ‖z₁.ofLp.2 m - z₂.ofLp.2 m‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z₁.ofLp.2 m - z₂.ofLp.2 m) f
  have h2 : ‖z₁.ofLp.2 m - z₂.ofLp.2 m‖ ≤ ‖z₁.ofLp.2 - z₂.ofLp.2‖ := by
    simpa using PiLp.norm_apply_le (z₁.ofLp.2 - z₂.ofLp.2) m
  have h3 : ‖z₁.ofLp.2 - z₂.ofLp.2‖ ≤ ‖z₁ - z₂‖ := by
    rw [WithLp.prod_norm_eq_of_L2 (z₁ - z₂)]
    refine (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt ?_)
    change ‖z₁.ofLp.2 - z₂.ofLp.2‖ ^ 2 ≤ ‖z₁.ofLp.1 - z₂.ofLp.1‖ ^ 2 + ‖z₁.ofLp.2 - z₂.ofLp.2‖ ^ 2
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact (h1.trans h2).trans h3

private lemma abs_one_sub_sigmoid_le (t : ℝ) : |1 - Real.sigmoid t| ≤ 1 :=
  abs_le.mpr ⟨by linarith [Real.sigmoid_le_one t], by linarith [Real.sigmoid_nonneg t]⟩

private lemma lipschitzWith_one_sub_sigmoid_real :
    LipschitzWith (1 / 4 : ℝ≥0) fun t : ℝ ↦ 1 - Real.sigmoid t := by
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  have hs := Real.lipschitzWith_sigmoid.dist_le_mul t₁ t₂
  rw [Real.dist_eq, show (1 - Real.sigmoid t₁) - (1 - Real.sigmoid t₂) =
    -(Real.sigmoid t₁ - Real.sigmoid t₂) by ring, abs_neg]
  simpa [Real.dist_eq] using hs

private lemma lipschitzWith_neg_deriv_sigmoid_real :
    LipschitzWith (1 / 4 : ℝ≥0) fun t : ℝ ↦ -deriv Real.sigmoid t := by
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  have hs := Real.lipschitzWith_deriv_sigmoid.dist_le_mul t₁ t₂
  rw [Real.dist_eq, show -deriv Real.sigmoid t₁ - -deriv Real.sigmoid t₂ =
    -(deriv Real.sigmoid t₁ - deriv Real.sigmoid t₂) by ring, abs_neg]
  simpa [Real.dist_eq] using hs

private lemma lipschitzWith_one_sub_sigmoid_rsu {M R F : ℕ} (r : Fin R) (f : Fin F) :
    LipschitzWith (1 / 4 : ℝ≥0) fun z : CachingJointSpace M R F ↦
      1 - Real.sigmoid (z.ofLp.1 r f) :=
  (lipschitzWith_one_sub_sigmoid_real.comp (lipschitzWith_rsuCoord (M := M) r f)).weaken (by simp)

private lemma lipschitzWith_one_sub_sigmoid_mbs {M R F : ℕ} (m : Fin M) (f : Fin F) :
    LipschitzWith (1 / 4 : ℝ≥0) fun z : CachingJointSpace M R F ↦
      1 - Real.sigmoid (z.ofLp.2 m f) :=
  (lipschitzWith_one_sub_sigmoid_real.comp (lipschitzWith_mbsCoord (R := R) m f)).weaken (by simp)

private lemma lipschitzWith_neg_deriv_sigmoid_rsu {M R F : ℕ} (r : Fin R) (f : Fin F) :
    LipschitzWith (1 / 4 : ℝ≥0) fun z : CachingJointSpace M R F ↦
      -deriv Real.sigmoid (z.ofLp.1 r f) :=
  (lipschitzWith_neg_deriv_sigmoid_real.comp (lipschitzWith_rsuCoord (M := M) r f)).weaken
    (by simp)

private lemma lipschitzWith_neg_deriv_sigmoid_mbs {M R F : ℕ} (m : Fin M) (f : Fin F) :
    LipschitzWith (1 / 4 : ℝ≥0) fun z : CachingJointSpace M R F ↦
      -deriv Real.sigmoid (z.ofLp.2 m f) :=
  (lipschitzWith_neg_deriv_sigmoid_real.comp (lipschitzWith_mbsCoord (R := R) m f)).weaken
    (by simp)

private lemma abs_mul_le_of_abs_le_one {x y B : ℝ} (hB : 0 ≤ B) (hx : |x| ≤ B)
    (hy : |y| ≤ ((1 : ℝ≥0) : ℝ)) : |x * y| ≤ B := by
  rw [abs_mul]; exact (mul_le_mul hx hy (abs_nonneg _) hB).trans_eq (by simp)

private lemma abs_finset_prod_one_sub_sigmoid_rsu_le {M R F : ℕ}
    (T : Finset (Fin R)) (f : Fin F) (z : CachingJointSpace M R F) :
    |∏ r' ∈ T, (1 - Real.sigmoid (z.ofLp.1 r' f))| ≤ ((1 : ℝ≥0) : ℝ) :=
  (abs_finset_prod_le_one T
    (fun r' (u : CachingJointSpace M R F) ↦ 1 - Real.sigmoid (u.ofLp.1 r' f))
    (fun r' _ u ↦ abs_one_sub_sigmoid_le (u.ofLp.1 r' f)) z).trans_eq NNReal.coe_one.symm

private lemma abs_finset_prod_one_sub_sigmoid_mbs_le {M R F : ℕ}
    (T : Finset (Fin M)) (f : Fin F) (z : CachingJointSpace M R F) :
    |∏ m' ∈ T, (1 - Real.sigmoid (z.ofLp.2 m' f))| ≤ ((1 : ℝ≥0) : ℝ) :=
  (abs_finset_prod_le_one T
    (fun m' (u : CachingJointSpace M R F) ↦ 1 - Real.sigmoid (u.ofLp.2 m' f))
    (fun m' _ u ↦ abs_one_sub_sigmoid_le (u.ofLp.2 m' f)) z).trans_eq NNReal.coe_one.symm

private lemma lipschitzWith_finset_prod_one_sub_sigmoid_rsu {M R F : ℕ}
    (T : Finset (Fin R)) (f : Fin F) :
    LipschitzWith ((R : ℝ≥0) * (1 / 4 : ℝ≥0))
      fun z : CachingJointSpace M R F ↦ ∏ r' ∈ T, (1 - Real.sigmoid (z.ofLp.1 r' f)) := by
  refine (lipschitzWith_finset_prod_of_abs_le_one T
    (fun r' (z : CachingJointSpace M R F) ↦ 1 - Real.sigmoid (z.ofLp.1 r' f))
    (fun r' _ z ↦ abs_one_sub_sigmoid_le (z.ofLp.1 r' f))
    (fun r' _ ↦ lipschitzWith_one_sub_sigmoid_rsu (M := M) r' f)).weaken ?_
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((Finset.card_le_univ T).trans_eq (Fintype.card_fin R))) (by positivity)

private lemma lipschitzWith_finset_prod_one_sub_sigmoid_mbs {M R F : ℕ}
    (T : Finset (Fin M)) (f : Fin F) :
    LipschitzWith ((M : ℝ≥0) * (1 / 4 : ℝ≥0))
      fun z : CachingJointSpace M R F ↦ ∏ m' ∈ T, (1 - Real.sigmoid (z.ofLp.2 m' f)) := by
  refine (lipschitzWith_finset_prod_of_abs_le_one T
    (fun m' (z : CachingJointSpace M R F) ↦ 1 - Real.sigmoid (z.ofLp.2 m' f))
    (fun m' _ z ↦ abs_one_sub_sigmoid_le (z.ofLp.2 m' f))
    (fun m' _ ↦ lipschitzWith_one_sub_sigmoid_mbs (R := R) m' f)).weaken ?_
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((Finset.card_le_univ T).trans_eq (Fintype.card_fin M))) (by positivity)

private lemma abs_weighted_sum_diff_le {R V : ℕ} (w : Fin V → Fin R → ℝ)
    {g₁ g₂ : Fin R → ℝ} {K d : ℝ} (hg : ∀ r, |g₁ r - g₂ r| ≤ K * d) :
    |∑ r : Fin R, ∑ v : Fin V, w v r * (g₁ r - g₂ r)| ≤
      (∑ r : Fin R, ∑ v : Fin V, |w v r|) * K * d := by
  calc |∑ r : Fin R, ∑ v : Fin V, w v r * (g₁ r - g₂ r)|
      ≤ ∑ r : Fin R, |∑ v : Fin V, w v r * (g₁ r - g₂ r)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin R, ∑ v : Fin V, |w v r * (g₁ r - g₂ r)| :=
        Finset.sum_le_sum fun r _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin R, ∑ v : Fin V, |w v r| * (K * d) := by
        refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg r) (abs_nonneg _)
    _ = (∑ r : Fin R, ∑ v : Fin V, |w v r|) * K * d := by simp only [← Finset.sum_mul, mul_assoc]

private lemma sum_fin_sum_sq_coord_le {R F : ℕ} (a : Fin R → Fin F → ℝ) {b : Fin F → ℝ} {d : ℝ}
    (ha : ∀ r f, |a r f| ≤ b f * d) :
    ∑ r : Fin R, ∑ f : Fin F, a r f ^ 2 ≤ ((R : ℝ) * ∑ f : Fin F, b f ^ 2) * d ^ 2 := by
  calc ∑ r : Fin R, ∑ f : Fin F, a r f ^ 2
      ≤ ∑ _r : Fin R, ∑ f : Fin F, b f ^ 2 * d ^ 2 := by
        refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun f _ ↦ ?_
        rw [← sq_abs (a r f), ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (ha r f) 2
    _ = (R : ℝ) * ∑ f : Fin F, b f ^ 2 * d ^ 2 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ = ((R : ℝ) * ∑ f : Fin F, b f ^ 2) * d ^ 2 := by rw [← Finset.sum_mul]; ring

private lemma cachingJointSpace_norm_sq_eq {M R F : ℕ} (w : CachingJointSpace M R F) :
    ‖w‖ ^ 2 =
      (∑ r₀ : Fin R, ∑ f : Fin F, (w.ofLp.1 r₀ f) ^ 2) +
        (∑ m₀ : Fin M, ∑ f : Fin F, (w.ofLp.2 m₀ f) ^ 2) := by
  rw [WithLp.prod_norm_eq_of_L2 w, Real.sq_sqrt (by positivity)]
  change ‖w.ofLp.1‖ ^ 2 + ‖w.ofLp.2‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
    · rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun f _ ↦ by simp [Real.norm_eq_abs]

end PrivateHelpers

/-! ### 2. Global Lipschitz Gradient Bounds for Relaxed Constraints -/

section ConstraintSmoothness

/-- Explicit global Lipschitz constant `(1 / 4) * ‖fileSize‖₂` for the gradients of the
sigmoid-relaxed RSU and MBS capacity constraints. -/
def constraintGradLipConst {F : ℕ} (fileSize : Fin F → ℝ) : ℝ :=
  (1 / 4) * Real.sqrt (∑ f : Fin F, fileSize f ^ 2)

/-- Definitional formula for `constraintGradLipConst`. -/
theorem constraintGradLipConst_def {F : ℕ} (fileSize : Fin F → ℝ) :
    constraintGradLipConst fileSize = (1 / 4) * Real.sqrt (∑ f : Fin F, fileSize f ^ 2) := by
  unfold constraintGradLipConst; rfl

/-- Nonnegativity of `constraintGradLipConst`. -/
theorem constraintGradLipConst_nonneg {F : ℕ} (fileSize : Fin F → ℝ) :
    0 ≤ constraintGradLipConst fileSize := by rw [constraintGradLipConst_def]; positivity

/-- Global Lipschitz continuity of the sigmoid-relaxed RSU constraint gradient `p_r`. -/
theorem rsuConstraintGrad_lipschitz {F : ℕ} (fileSize : Fin F → ℝ)
    (xr₁ xr₂ : EuclideanSpace ℝ (Fin F)) :
    ‖relaxedRsuConstraintGrad fileSize xr₁ - relaxedRsuConstraintGrad fileSize xr₂‖ ≤
      constraintGradLipConst fileSize * ‖xr₁ - xr₂‖ := by
  have hsq :
      ‖relaxedRsuConstraintGrad fileSize xr₁ - relaxedRsuConstraintGrad fileSize xr₂‖ ^ 2 ≤
        (constraintGradLipConst fileSize * ‖xr₁ - xr₂‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ f : Fin F,
        ‖(relaxedRsuConstraintGrad fileSize xr₁ - relaxedRsuConstraintGrad fileSize xr₂) f‖ ^ 2 ≤
          fileSize f ^ 2 * ((1 / 4) ^ 2 * ‖xr₁ - xr₂‖ ^ 2) := by
      intro f
      have hdiff : (relaxedRsuConstraintGrad fileSize xr₁ -
          relaxedRsuConstraintGrad fileSize xr₂) f =
          fileSize f * (deriv Real.sigmoid (xr₁ f) - deriv Real.sigmoid (xr₂ f)) := by
        change relaxedRsuConstraintGrad fileSize xr₁ f - relaxedRsuConstraintGrad fileSize xr₂ f = _
        simp only [relaxedRsuConstraintGrad_apply]; ring
      have hlip := Real.lipschitzWith_deriv_sigmoid.dist_le_mul (xr₁ f) (xr₂ f)
      rw [Real.dist_eq, Real.dist_eq] at hlip
      have hcoord : |xr₁ f - xr₂ f| ≤ ‖xr₁ - xr₂‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (xr₁ - xr₂) f
      have hbound : |deriv Real.sigmoid (xr₁ f) - deriv Real.sigmoid (xr₂ f)| ≤
          (1 / 4) * ‖xr₁ - xr₂‖ :=
        hlip.trans (by
          simpa using mul_le_mul_of_nonneg_left hcoord (by norm_num : (0 : ℝ) ≤ 1 / 4))
      have hsq_d := pow_le_pow_left₀ (abs_nonneg _) hbound 2
      rw [sq_abs] at hsq_d
      rw [Real.norm_eq_abs, sq_abs, hdiff, mul_pow]
      nlinarith [sq_nonneg (fileSize f)]
    calc ∑ f : Fin F,
          ‖(relaxedRsuConstraintGrad fileSize xr₁ - relaxedRsuConstraintGrad fileSize xr₂) f‖ ^ 2
        ≤ ∑ f : Fin F, fileSize f ^ 2 * ((1 / 4) ^ 2 * ‖xr₁ - xr₂‖ ^ 2) :=
          Finset.sum_le_sum fun f _ ↦ hterm f
      _ = (∑ f : Fin F, fileSize f ^ 2) * ((1 / 4) ^ 2 * ‖xr₁ - xr₂‖ ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ = (constraintGradLipConst fileSize * ‖xr₁ - xr₂‖) ^ 2 := by
          rw [constraintGradLipConst_def, mul_pow, mul_pow,
            Real.sq_sqrt (Finset.sum_nonneg fun f _ ↦ sq_nonneg _)]; ring
  calc ‖relaxedRsuConstraintGrad fileSize xr₁ - relaxedRsuConstraintGrad fileSize xr₂‖
      = Real.sqrt
          (‖relaxedRsuConstraintGrad fileSize xr₁ - relaxedRsuConstraintGrad fileSize xr₂‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((constraintGradLipConst fileSize * ‖xr₁ - xr₂‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = constraintGradLipConst fileSize * ‖xr₁ - xr₂‖ :=
        Real.sqrt_sq (mul_nonneg (constraintGradLipConst_nonneg fileSize) (norm_nonneg _))

/-- Global Lipschitz continuity of the sigmoid-relaxed MBS constraint gradient `q_m`. -/
theorem mbsConstraintGrad_lipschitz {F : ℕ} (fileSize : Fin F → ℝ)
    (ym₁ ym₂ : EuclideanSpace ℝ (Fin F)) :
    ‖relaxedMbsConstraintGrad fileSize ym₁ - relaxedMbsConstraintGrad fileSize ym₂‖ ≤
      constraintGradLipConst fileSize * ‖ym₁ - ym₂‖ := by
  have h := rsuConstraintGrad_lipschitz fileSize ym₁ ym₂
  simpa only [relaxedMbsConstraintGrad_def, relaxedRsuConstraintGrad_def] using h

/-- The sigmoid-relaxed RSU constraint functional has globally Lipschitz continuous gradient. -/
theorem hasLipschitzGrad_relaxedRsuConstraint {F : ℕ} (fileSize : Fin F → ℝ) (capRSU : ℝ) :
    TauCeti.HasLipschitzGrad (constraintGradLipConst fileSize)
      (relaxedRsuConstraint fileSize capRSU) (relaxedRsuConstraintGrad fileSize) :=
  TauCeti.hasLipschitzGrad_iff.mpr
    ⟨constraintGradLipConst_nonneg fileSize,
      fun xr ↦ hasFDerivAt_innerSL_of_hasGradientAt
        (hasGradientAt_relaxedRsuConstraint fileSize capRSU xr),
      rsuConstraintGrad_lipschitz fileSize⟩

/-- The sigmoid-relaxed MBS constraint functional has globally Lipschitz continuous gradient. -/
theorem hasLipschitzGrad_relaxedMbsConstraint {F : ℕ} (fileSize : Fin F → ℝ) (capMBS : ℝ) :
    TauCeti.HasLipschitzGrad (constraintGradLipConst fileSize)
      (relaxedMbsConstraint fileSize capMBS) (relaxedMbsConstraintGrad fileSize) :=
  TauCeti.hasLipschitzGrad_iff.mpr
    ⟨constraintGradLipConst_nonneg fileSize,
      fun ym ↦ hasFDerivAt_innerSL_of_hasGradientAt
        (hasGradientAt_relaxedMbsConstraint fileSize capMBS ym),
      mbsConstraintGrad_lipschitz fileSize⟩

end ConstraintSmoothness

/-! ### 3. Global Lipschitz Continuity of Delay Partial Derivatives -/

section DelayPartialSmoothness

/-- Explicit global `NNReal` Lipschitz constant for `retrievalDelayRsuPartial` with respect to
`z : CachingJointSpace M R F`. -/
def retrievalDelayRsuPartialLip (M R : ℕ) (τMR τMM τCM s : ℝ) : ℝ≥0 :=
  (1 / 16 : ℝ≥0) *
    (‖τMR * s‖₊ * (M + R + 13) + ‖(τMM - τMR) * s‖₊ * (R + 5) +
      ‖(τCM - τMM - τMR) * s‖₊ * (M + R + 4))

/-- Definitional formula for `retrievalDelayRsuPartialLip`. -/
theorem retrievalDelayRsuPartialLip_def (M R : ℕ) (τMR τMM τCM s : ℝ) :
    retrievalDelayRsuPartialLip M R τMR τMM τCM s =
      (1 / 16 : ℝ≥0) *
        (‖τMR * s‖₊ * (M + R + 13) + ‖(τMM - τMR) * s‖₊ * (R + 5) +
          ‖(τCM - τMM - τMR) * s‖₊ * (M + R + 4)) := by
  unfold retrievalDelayRsuPartialLip; rfl

/-- Explicit global `NNReal` Lipschitz constant for `retrievalDelayMbsPartial` with respect to
`z : CachingJointSpace M R F`. -/
def retrievalDelayMbsPartialLip (M R : ℕ) (τMR τMM τCM s : ℝ) : ℝ≥0 :=
  (1 / 16 : ℝ≥0) *
    (‖τMR * s‖₊ * (M + R + 9) + ‖(τMM - τMR) * s‖₊ * (R + 4) +
      ‖(τCM - τMM - τMR) * s‖₊ * (M + R + 4))

/-- Definitional formula for `retrievalDelayMbsPartialLip`. -/
theorem retrievalDelayMbsPartialLip_def (M R : ℕ) (τMR τMM τCM s : ℝ) :
    retrievalDelayMbsPartialLip M R τMR τMM τCM s =
      (1 / 16 : ℝ≥0) *
        (‖τMR * s‖₊ * (M + R + 9) + ‖(τMM - τMR) * s‖₊ * (R + 4) +
          ‖(τCM - τMM - τMR) * s‖₊ * (M + R + 4)) := by
  unfold retrievalDelayMbsPartialLip; rfl

/-- Each RSU delay partial derivative `z ↦ retrievalDelayRsuPartial ... z r r₀ f` is globally
Lipschitz continuous on `CachingJointSpace M R F`. -/
theorem lipschitzWith_retrievalDelayRsuPartial {M R F : ℕ} (localMbs : Fin R → Fin M)
    (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ) (r r₀ : Fin R) (f : Fin F) :
    LipschitzWith (retrievalDelayRsuPartialLip M R τMR τMM τCM (fileSize f))
      fun z : CachingJointSpace M R F ↦
        retrievalDelayRsuPartial localMbs τMR τMM τCM fileSize z r r₀ f := by
  let α : Fin R → CachingJointSpace M R F → ℝ := fun r' z ↦ 1 - Real.sigmoid (z.ofLp.1 r' f)
  let βv : Fin M → CachingJointSpace M R F → ℝ := fun m' z ↦ 1 - Real.sigmoid (z.ofLp.2 m' f)
  let Q : CachingJointSpace M R F → ℝ := fun z ↦ ∏ m' : Fin M, βv m' z
  let S := clusterRsus localMbs (localMbs r)
  let P_S : CachingJointSpace M R F → ℝ := fun z ↦ ∏ r' ∈ S.erase r₀, α r' z
  let P_er : CachingJointSpace M R F → ℝ := fun z ↦ ∏ r' ∈ Finset.univ.erase r₀, α r' z
  let s : ℝ := fileSize f
  let a : ℝ≥0 := ‖τMR * s‖₊
  let b : ℝ≥0 := ‖(τMM - τMR) * s‖₊
  let c : ℝ≥0 := ‖(τCM - τMM - τMR) * s‖₊
  have hQB : ∀ z, |Q z| ≤ ((1 : ℝ≥0) : ℝ) :=
    abs_finset_prod_one_sub_sigmoid_mbs_le (M := M) (R := R) Finset.univ f
  have hQL := lipschitzWith_finset_prod_one_sub_sigmoid_mbs (M := M) (R := R) Finset.univ f
  have hPSB : ∀ z, |P_S z| ≤ ((1 : ℝ≥0) : ℝ) :=
    abs_finset_prod_one_sub_sigmoid_rsu_le (M := M) (R := R) (S.erase r₀) f
  have hPSL := lipschitzWith_finset_prod_one_sub_sigmoid_rsu (M := M) (R := R) (S.erase r₀) f
  have hPerB : ∀ z, |P_er z| ≤ ((1 : ℝ≥0) : ℝ) :=
    abs_finset_prod_one_sub_sigmoid_rsu_le (M := M) (R := R) (Finset.univ.erase r₀) f
  have hPerL :=
    lipschitzWith_finset_prod_one_sub_sigmoid_rsu (M := M) (R := R) (Finset.univ.erase r₀) f
  let t1_in : CachingJointSpace M R F → ℝ := fun z ↦ τMR * s * (1 + βv (localMbs r) z)
  have ht1_inB : ∀ z, |t1_in z| ≤ ((2 * a : ℝ≥0) : ℝ) := fun z ↦ by
    have h1β : |1 + βv (localMbs r) z| ≤ 2 := calc
      |1 + βv (localMbs r) z| ≤ |(1 : ℝ)| + |βv (localMbs r) z| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add (by norm_num) (abs_one_sub_sigmoid_le _)
      _ = 2 := by norm_num
    calc |t1_in z| = |τMR * s| * |1 + βv (localMbs r) z| := abs_mul _ _
      _ ≤ (a : ℝ) * 2 := mul_le_mul_of_nonneg_left h1β (abs_nonneg _)
      _ = ((2 * a : ℝ≥0) : ℝ) := by push_cast; simp [a, coe_nnNorm, Real.norm_eq_abs, mul_comm]
  have h1βL : LipschitzWith (1 / 4 : ℝ≥0) fun z : CachingJointSpace M R F ↦
      1 + βv (localMbs r) z := by
    dsimp only [βv]
    simpa using lipschitzWith_add_real (LipschitzWith.const (1 : ℝ))
      (lipschitzWith_one_sub_sigmoid_mbs (R := R) (localMbs r) f)
  have ht1_inL := lipschitzWith_const_mul_real (τMR * s) h1βL
  let t1 : CachingJointSpace M R F → ℝ := fun z ↦ if r = r₀ then t1_in z else 0
  have ht1B : ∀ z, |t1 z| ≤ ((2 * a : ℝ≥0) : ℝ) :=
    fun z ↦ abs_ite_zero_le (NNReal.coe_nonneg _) (ht1_inB z)
  have ht1L := lipschitzWith_ite_zero (r = r₀) ht1_inL
  let t2A : CachingJointSpace M R F → ℝ :=
    fun z ↦ τMR * s * Q z + (τMM - τMR) * s * βv (localMbs r) z
  have ht2AB : ∀ z, |t2A z| ≤ ((a + b : ℝ≥0) : ℝ) := fun z ↦ by
    have hq := abs_const_mul_le_of_abs_le_one (τMR * s) (by simpa using hQB z)
    have hb' := abs_const_mul_le_of_abs_le_one ((τMM - τMR) * s)
      (abs_one_sub_sigmoid_le (z.ofLp.2 (localMbs r) f))
    calc |t2A z| ≤ |τMR * s * Q z| + |(τMM - τMR) * s * βv (localMbs r) z| := abs_add_le _ _
      _ ≤ (a : ℝ) + (b : ℝ) := add_le_add hq hb'
      _ = ((a + b : ℝ≥0) : ℝ) := by push_cast; rfl
  have ht2AL := lipschitzWith_add_real (lipschitzWith_const_mul_real (τMR * s) hQL)
    (lipschitzWith_const_mul_real ((τMM - τMR) * s)
      (lipschitzWith_one_sub_sigmoid_mbs (R := R) (localMbs r) f))
  let t2_in : CachingJointSpace M R F → ℝ := fun z ↦ t2A z * P_S z
  have ht2_inB : ∀ z, |t2_in z| ≤ ((a + b : ℝ≥0) : ℝ) :=
    fun z ↦ abs_mul_le_of_abs_le_one (NNReal.coe_nonneg _) (ht2AB z) (hPSB z)
  have ht2_inL := lipschitzWith_mul_of_abs_le ht2AB ht2AL hPSB hPSL
  let t2 : CachingJointSpace M R F → ℝ := fun z ↦ if r₀ ∈ S then t2_in z else 0
  have ht2B : ∀ z, |t2 z| ≤ ((a + b : ℝ≥0) : ℝ) :=
    fun z ↦ abs_ite_zero_le (NNReal.coe_nonneg _) (ht2_inB z)
  have ht2L := lipschitzWith_ite_zero (r₀ ∈ S) ht2_inL
  let t3A : CachingJointSpace M R F → ℝ := fun z ↦ (τCM - τMM - τMR) * s * Q z
  have ht3AB : ∀ z, |t3A z| ≤ (c : ℝ) :=
    fun z ↦ abs_const_mul_le_of_abs_le_one ((τCM - τMM - τMR) * s) (by simpa using hQB z)
  have ht3AL := lipschitzWith_const_mul_real ((τCM - τMM - τMR) * s) hQL
  let t3 : CachingJointSpace M R F → ℝ := fun z ↦ t3A z * P_er z
  have ht3B : ∀ z, |t3 z| ≤ (c : ℝ) :=
    fun z ↦ abs_mul_le_of_abs_le_one (NNReal.coe_nonneg _) (ht3AB z) (hPerB z)
  have ht3L := lipschitzWith_mul_of_abs_le ht3AB ht3AL hPerB hPerL
  let dAlpha : CachingJointSpace M R F → ℝ := fun z ↦ (t1 z + t2 z) + t3 z
  have hdB : ∀ z, |dAlpha z| ≤ (((3 * a + b + c : ℝ≥0)) : ℝ) := fun z ↦ by
    calc |dAlpha z| ≤ |t1 z + t2 z| + |t3 z| := abs_add_le _ _
      _ ≤ (|t1 z| + |t2 z|) + |t3 z| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ ((2 * a : ℝ≥0) : ℝ) + ((a + b : ℝ≥0) : ℝ) + (c : ℝ) :=
          add_le_add (add_le_add (ht1B z) (ht2B z)) (ht3B z)
      _ = ((3 * a + b + c : ℝ≥0) : ℝ) := by push_cast; ring
  have hdL := lipschitzWith_add_real (lipschitzWith_add_real ht1L ht2L) ht3L
  let sigD : CachingJointSpace M R F → ℝ := fun z ↦ -deriv Real.sigmoid (z.ofLp.1 r₀ f)
  have hsigB : ∀ z, |sigD z| ≤ ((1 / 4 : ℝ≥0) : ℝ) := fun z ↦ by
    simpa [sigD, abs_neg] using Real.abs_deriv_sigmoid_le (z.ofLp.1 r₀ f)
  have hprod := lipschitzWith_mul_of_abs_le hsigB
    (lipschitzWith_neg_deriv_sigmoid_rsu (M := M) r₀ f) hdB hdL
  have heq : (fun z : CachingJointSpace M R F ↦
      retrievalDelayRsuPartial localMbs τMR τMM τCM fileSize z r r₀ f) =
      fun z ↦ sigD z * dAlpha z := by ext z; rw [retrievalDelayRsuPartial_def]
  rw [heq]
  refine hprod.weaken (le_of_eq ?_)
  rw [retrievalDelayRsuPartialLip_def]; ring

/-- Existential real-valued global Lipschitz bound for `retrievalDelayRsuPartial`. -/
theorem exists_lipschitz_retrievalDelayRsuPartial {M R F : ℕ} (localMbs : Fin R → Fin M)
    (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ) (r r₀ : Fin R) (f : Fin F) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z₁ z₂ : CachingJointSpace M R F,
      |retrievalDelayRsuPartial localMbs τMR τMM τCM fileSize z₁ r r₀ f -
       retrievalDelayRsuPartial localMbs τMR τMM τCM fileSize z₂ r r₀ f| ≤ L * ‖z₁ - z₂‖ :=
  ⟨retrievalDelayRsuPartialLip M R τMR τMM τCM (fileSize f), NNReal.coe_nonneg _, fun z₁ z₂ ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using
      (lipschitzWith_retrievalDelayRsuPartial localMbs τMR τMM τCM fileSize r r₀ f).dist_le_mul
        z₁ z₂⟩

/-- Each MBS delay partial derivative `z ↦ retrievalDelayMbsPartial ... z r m₀ f` is globally
Lipschitz continuous on `CachingJointSpace M R F`. -/
theorem lipschitzWith_retrievalDelayMbsPartial {M R F : ℕ} (localMbs : Fin R → Fin M)
    (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ) (r : Fin R) (m₀ : Fin M) (f : Fin F) :
    LipschitzWith (retrievalDelayMbsPartialLip M R τMR τMM τCM (fileSize f))
      fun z : CachingJointSpace M R F ↦
        retrievalDelayMbsPartial localMbs τMR τMM τCM fileSize z r m₀ f := by
  let α : Fin R → CachingJointSpace M R F → ℝ := fun r' z ↦ 1 - Real.sigmoid (z.ofLp.1 r' f)
  let βv : Fin M → CachingJointSpace M R F → ℝ := fun m' z ↦ 1 - Real.sigmoid (z.ofLp.2 m' f)
  let S := clusterRsus localMbs (localMbs r)
  let Pm : CachingJointSpace M R F → ℝ := fun z ↦ ∏ r' ∈ S, α r' z
  let P : CachingJointSpace M R F → ℝ := fun z ↦ ∏ r' : Fin R, α r' z
  let Q_er : CachingJointSpace M R F → ℝ := fun z ↦ ∏ m' ∈ Finset.univ.erase m₀, βv m' z
  let s : ℝ := fileSize f
  let a : ℝ≥0 := ‖τMR * s‖₊
  let b : ℝ≥0 := ‖(τMM - τMR) * s‖₊
  let c : ℝ≥0 := ‖(τCM - τMM - τMR) * s‖₊
  have hPmB : ∀ z, |Pm z| ≤ ((1 : ℝ≥0) : ℝ) :=
    abs_finset_prod_one_sub_sigmoid_rsu_le (M := M) (R := R) S f
  have hPmL := lipschitzWith_finset_prod_one_sub_sigmoid_rsu (M := M) (R := R) S f
  have hPB : ∀ z, |P z| ≤ ((1 : ℝ≥0) : ℝ) :=
    abs_finset_prod_one_sub_sigmoid_rsu_le (M := M) (R := R) Finset.univ f
  have hPL := lipschitzWith_finset_prod_one_sub_sigmoid_rsu (M := M) (R := R) Finset.univ f
  have hQerB : ∀ z, |Q_er z| ≤ ((1 : ℝ≥0) : ℝ) :=
    abs_finset_prod_one_sub_sigmoid_mbs_le (M := M) (R := R) (Finset.univ.erase m₀) f
  have hQerL :=
    lipschitzWith_finset_prod_one_sub_sigmoid_mbs (M := M) (R := R) (Finset.univ.erase m₀) f
  let m1_in : CachingJointSpace M R F → ℝ := fun z ↦ τMR * s * α r z + (τMM - τMR) * s * Pm z
  have hm1_inB : ∀ z, |m1_in z| ≤ ((a + b : ℝ≥0) : ℝ) := fun z ↦ by
    have h1 := abs_const_mul_le_of_abs_le_one (τMR * s) (abs_one_sub_sigmoid_le (z.ofLp.1 r f))
    have h2 := abs_const_mul_le_of_abs_le_one ((τMM - τMR) * s) (by simpa using hPmB z)
    calc |m1_in z| ≤ |τMR * s * α r z| + |(τMM - τMR) * s * Pm z| := abs_add_le _ _
      _ ≤ (a : ℝ) + (b : ℝ) := add_le_add h1 h2
      _ = ((a + b : ℝ≥0) : ℝ) := by push_cast; rfl
  have hm1_inL := lipschitzWith_add_real
    (lipschitzWith_const_mul_real (τMR * s) (lipschitzWith_one_sub_sigmoid_rsu (M := M) r f))
    (lipschitzWith_const_mul_real ((τMM - τMR) * s) hPmL)
  let m1 : CachingJointSpace M R F → ℝ := fun z ↦ if localMbs r = m₀ then m1_in z else 0
  have hm1B : ∀ z, |m1 z| ≤ ((a + b : ℝ≥0) : ℝ) :=
    fun z ↦ abs_ite_zero_le (NNReal.coe_nonneg _) (hm1_inB z)
  have hm1L := lipschitzWith_ite_zero (localMbs r = m₀) hm1_inL
  let m2A : CachingJointSpace M R F → ℝ :=
    fun z ↦ τMR * s * Pm z + (τCM - τMM - τMR) * s * P z
  have hm2AB : ∀ z, |m2A z| ≤ ((a + c : ℝ≥0) : ℝ) := fun z ↦ by
    have h1 := abs_const_mul_le_of_abs_le_one (τMR * s) (by simpa using hPmB z)
    have h2 := abs_const_mul_le_of_abs_le_one ((τCM - τMM - τMR) * s) (by simpa using hPB z)
    calc |m2A z| ≤ |τMR * s * Pm z| + |(τCM - τMM - τMR) * s * P z| := abs_add_le _ _
      _ ≤ (a : ℝ) + (c : ℝ) := add_le_add h1 h2
      _ = ((a + c : ℝ≥0) : ℝ) := by push_cast; rfl
  have hm2AL := lipschitzWith_add_real (lipschitzWith_const_mul_real (τMR * s) hPmL)
    (lipschitzWith_const_mul_real ((τCM - τMM - τMR) * s) hPL)
  let m2 : CachingJointSpace M R F → ℝ := fun z ↦ m2A z * Q_er z
  have hm2B : ∀ z, |m2 z| ≤ ((a + c : ℝ≥0) : ℝ) :=
    fun z ↦ abs_mul_le_of_abs_le_one (NNReal.coe_nonneg _) (hm2AB z) (hQerB z)
  have hm2L := lipschitzWith_mul_of_abs_le hm2AB hm2AL hQerB hQerL
  let dBeta : CachingJointSpace M R F → ℝ := fun z ↦ m1 z + m2 z
  have hdB : ∀ z, |dBeta z| ≤ (((2 * a + b + c : ℝ≥0)) : ℝ) := fun z ↦ by
    calc |dBeta z| ≤ |m1 z| + |m2 z| := abs_add_le _ _
      _ ≤ ((a + b : ℝ≥0) : ℝ) + ((a + c : ℝ≥0) : ℝ) := add_le_add (hm1B z) (hm2B z)
      _ = ((2 * a + b + c : ℝ≥0) : ℝ) := by push_cast; ring
  have hdL := lipschitzWith_add_real hm1L hm2L
  let sigD : CachingJointSpace M R F → ℝ := fun z ↦ -deriv Real.sigmoid (z.ofLp.2 m₀ f)
  have hsigB : ∀ z, |sigD z| ≤ ((1 / 4 : ℝ≥0) : ℝ) := fun z ↦ by
    simpa [sigD, abs_neg] using Real.abs_deriv_sigmoid_le (z.ofLp.2 m₀ f)
  have hprod := lipschitzWith_mul_of_abs_le hsigB
    (lipschitzWith_neg_deriv_sigmoid_mbs (R := R) m₀ f) hdB hdL
  have heq : (fun z : CachingJointSpace M R F ↦
      retrievalDelayMbsPartial localMbs τMR τMM τCM fileSize z r m₀ f) =
      fun z ↦ sigD z * dBeta z := by ext z; rw [retrievalDelayMbsPartial_def]
  rw [heq]
  refine hprod.weaken (le_of_eq ?_)
  rw [retrievalDelayMbsPartialLip_def]; ring

/-- Existential real-valued global Lipschitz bound for `retrievalDelayMbsPartial`. -/
theorem exists_lipschitz_retrievalDelayMbsPartial {M R F : ℕ} (localMbs : Fin R → Fin M)
    (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ) (r : Fin R) (m₀ : Fin M) (f : Fin F) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z₁ z₂ : CachingJointSpace M R F,
      |retrievalDelayMbsPartial localMbs τMR τMM τCM fileSize z₁ r m₀ f -
       retrievalDelayMbsPartial localMbs τMR τMM τCM fileSize z₂ r m₀ f| ≤ L * ‖z₁ - z₂‖ :=
  ⟨retrievalDelayMbsPartialLip M R τMR τMM τCM (fileSize f), NNReal.coe_nonneg _, fun z₁ z₂ ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using
      (lipschitzWith_retrievalDelayMbsPartial localMbs τMR τMM τCM fileSize r m₀ f).dist_le_mul
        z₁ z₂⟩

end DelayPartialSmoothness

/-! ### 4. Global Lipschitz Continuity of `relaxedCachingCostGrad` and Proposition 0 -/

section CachingCostSmoothnessAndProp0

/-- Explicit global Lipschitz constant for the gradient `w = ∇W̃` of `relaxedCachingCost` on
`CachingJointSpace M R F`. -/
def costGradLipConst (M : ℕ) {R V F : ℕ} (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ) : ℝ :=
  Real.sqrt
    ((R : ℝ) * ∑ f : Fin F,
        ((∑ r : Fin R, ∑ v : Fin V, |reqProb v f * resTime v r|) *
          (retrievalDelayRsuPartialLip M R τMR τMM τCM (fileSize f) : ℝ)) ^ 2 +
      (M : ℝ) * ∑ f : Fin F,
        ((∑ r : Fin R, ∑ v : Fin V, |reqProb v f * resTime v r|) *
          (retrievalDelayMbsPartialLip M R τMR τMM τCM (fileSize f) : ℝ)) ^ 2)

/-- Definitional formula for `costGradLipConst`. -/
theorem costGradLipConst_def (M : ℕ) {R V F : ℕ} (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ) :
    costGradLipConst M τMR τMM τCM fileSize reqProb resTime =
      Real.sqrt
        ((R : ℝ) * ∑ f : Fin F,
            ((∑ r : Fin R, ∑ v : Fin V, |reqProb v f * resTime v r|) *
              (retrievalDelayRsuPartialLip M R τMR τMM τCM (fileSize f) : ℝ)) ^ 2 +
          (M : ℝ) * ∑ f : Fin F,
            ((∑ r : Fin R, ∑ v : Fin V, |reqProb v f * resTime v r|) *
              (retrievalDelayMbsPartialLip M R τMR τMM τCM (fileSize f) : ℝ)) ^ 2) := by
  unfold costGradLipConst; rfl

/-- Nonnegativity of `costGradLipConst`. -/
theorem costGradLipConst_nonneg (M : ℕ) {R V F : ℕ} (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ) :
    0 ≤ costGradLipConst M τMR τMM τCM fileSize reqProb resTime := by
  rw [costGradLipConst_def]; exact Real.sqrt_nonneg _

/-- Global Lipschitz continuity of the relaxed caching cost gradient `w` on
`CachingJointSpace M R F`. -/
theorem relaxedCachingCostGrad_lipschitz {M R V F : ℕ} (localMbs : Fin R → Fin M)
    (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ) (reqProb : Fin V → Fin F → ℝ)
    (resTime : Fin V → Fin R → ℝ) (z₁ z₂ : CachingJointSpace M R F) :
    ‖relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z₁ -
     relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z₂‖ ≤
      costGradLipConst M τMR τMM τCM fileSize reqProb resTime * ‖z₁ - z₂‖ := by
  let w := relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z₁ -
    relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z₂
  let wSum : Fin F → ℝ := fun f ↦ ∑ r : Fin R, ∑ v : Fin V, |reqProb v f * resTime v r|
  let Lr : Fin F → ℝ := fun f ↦
    wSum f * (retrievalDelayRsuPartialLip M R τMR τMM τCM (fileSize f) : ℝ)
  let Lm : Fin F → ℝ := fun f ↦
    wSum f * (retrievalDelayMbsPartialLip M R τMR τMM τCM (fileSize f) : ℝ)
  have hcoordR : ∀ (r₀ : Fin R) (f : Fin F), |w.ofLp.1 r₀ f| ≤ Lr f * ‖z₁ - z₂‖ := fun r₀ f ↦ by
    have hdiff : w.ofLp.1 r₀ f = ∑ r : Fin R, ∑ v : Fin V, (reqProb v f * resTime v r) *
        (retrievalDelayRsuPartial localMbs τMR τMM τCM fileSize z₁ r r₀ f -
         retrievalDelayRsuPartial localMbs τMR τMM τCM fileSize z₂ r r₀ f) := by
      change (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z₁).ofLp.1 r₀ f -
        (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z₂).ofLp.1 r₀ f = _
      rw [relaxedCachingCostGrad_fst, relaxedCachingCostGrad_fst,
        relaxedCachingCostGradRsu_apply, relaxedCachingCostGradRsu_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hdiff]
    exact abs_weighted_sum_diff_le (fun v r ↦ reqProb v f * resTime v r) fun r ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using
        (lipschitzWith_retrievalDelayRsuPartial localMbs τMR τMM τCM fileSize r r₀ f).dist_le_mul
          z₁ z₂
  have hcoordM : ∀ (m₀ : Fin M) (f : Fin F), |w.ofLp.2 m₀ f| ≤ Lm f * ‖z₁ - z₂‖ := fun m₀ f ↦ by
    have hdiff : w.ofLp.2 m₀ f = ∑ r : Fin R, ∑ v : Fin V, (reqProb v f * resTime v r) *
        (retrievalDelayMbsPartial localMbs τMR τMM τCM fileSize z₁ r m₀ f -
         retrievalDelayMbsPartial localMbs τMR τMM τCM fileSize z₂ r m₀ f) := by
      change (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z₁).ofLp.2 m₀ f -
        (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z₂).ofLp.2 m₀ f = _
      rw [relaxedCachingCostGrad_snd, relaxedCachingCostGrad_snd,
        relaxedCachingCostGradMbs_apply, relaxedCachingCostGradMbs_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hdiff]
    exact abs_weighted_sum_diff_le (fun v r ↦ reqProb v f * resTime v r) fun r ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using
        (lipschitzWith_retrievalDelayMbsPartial localMbs τMR τMM τCM fileSize r m₀ f).dist_le_mul
          z₁ z₂
  have hsq :
      ‖w‖ ^ 2 ≤ (costGradLipConst M τMR τMM τCM fileSize reqProb resTime * ‖z₁ - z₂‖) ^ 2 := by
    rw [cachingJointSpace_norm_sq_eq]
    have hR := sum_fin_sum_sq_coord_le (fun r₀ f ↦ w.ofLp.1 r₀ f) hcoordR
    have hM := sum_fin_sum_sq_coord_le (fun m₀ f ↦ w.ofLp.2 m₀ f) hcoordM
    have hS : 0 ≤ (R : ℝ) * ∑ f : Fin F, Lr f ^ 2 + (M : ℝ) * ∑ f : Fin F, Lm f ^ 2 := by
      positivity
    calc (∑ r₀ : Fin R, ∑ f : Fin F, (w.ofLp.1 r₀ f) ^ 2) +
          (∑ m₀ : Fin M, ∑ f : Fin F, (w.ofLp.2 m₀ f) ^ 2)
        ≤ ((R : ℝ) * ∑ f : Fin F, Lr f ^ 2 + (M : ℝ) * ∑ f : Fin F, Lm f ^ 2) *
            ‖z₁ - z₂‖ ^ 2 := by linarith
      _ = (costGradLipConst M τMR τMM τCM fileSize reqProb resTime * ‖z₁ - z₂‖) ^ 2 := by
          rw [costGradLipConst_def, mul_pow, Real.sq_sqrt hS]
  calc ‖w‖ = Real.sqrt (‖w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg w)).symm
    _ ≤ Real.sqrt ((costGradLipConst M τMR τMM τCM fileSize reqProb resTime * ‖z₁ - z₂‖) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = costGradLipConst M τMR τMM τCM fileSize reqProb resTime * ‖z₁ - z₂‖ :=
        Real.sqrt_sq (mul_nonneg (costGradLipConst_nonneg M τMR τMM τCM fileSize reqProb resTime)
          (norm_nonneg _))

/-- The sigmoid-relaxed expected caching cost has globally Lipschitz continuous gradient. -/
theorem hasLipschitzGrad_relaxedCachingCost {M R V F : ℕ} (localMbs : Fin R → Fin M)
    (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ) (reqProb : Fin V → Fin F → ℝ)
    (resTime : Fin V → Fin R → ℝ) :
    TauCeti.HasLipschitzGrad (costGradLipConst M τMR τMM τCM fileSize reqProb resTime)
      (relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime)
      (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime) :=
  TauCeti.hasLipschitzGrad_iff.mpr
    ⟨costGradLipConst_nonneg M τMR τMM τCM fileSize reqProb resTime,
      fun z ↦ hasFDerivAt_innerSL_of_hasGradientAt
        (hasGradientAt_relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime z),
      relaxedCachingCostGrad_lipschitz localMbs τMR τMM τCM fileSize reqProb resTime⟩

/-- Existence of a nonnegative global Lipschitz constant for the gradient of
`relaxedCachingCost`. -/
theorem exists_lipschitz_relaxedCachingCostGrad {M R V F : ℕ} (localMbs : Fin R → Fin M)
    (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ) (reqProb : Fin V → Fin F → ℝ)
    (resTime : Fin V → Fin R → ℝ) :
    ∃ lamW : ℝ, 0 ≤ lamW ∧
      TauCeti.HasLipschitzGrad lamW
        (relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime)
        (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime) :=
  ⟨costGradLipConst M τMR τMM τCM fileSize reqProb resTime,
    costGradLipConst_nonneg M τMR τMM τCM fileSize reqProb resTime,
    hasLipschitzGrad_relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime⟩

/-- **Proposition 0 (Eq. (27))**: there exist nonnegative global Lipschitz constants
`lamW, lamR, lamM` for the gradients of the relaxed caching cost `W̃`, every relaxed RSU capacity
constraint `P̃_r`, and every relaxed MBS capacity constraint `Q̃_m`, satisfying both coordinate-free
`TauCeti.HasLipschitzGrad` and the explicit norm bounds. -/
theorem prop0_lipschitz_gradients {M R V F : ℕ} (localMbs : Fin R → Fin M)
    (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ) (capRSU : Fin R → ℝ) (capMBS : Fin M → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ) :
    ∃ (lamW lamR lamM : ℝ), 0 ≤ lamW ∧ 0 ≤ lamR ∧ 0 ≤ lamM ∧
      TauCeti.HasLipschitzGrad lamW
        (relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime)
        (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime) ∧
      (∀ r : Fin R, TauCeti.HasLipschitzGrad lamR
        (relaxedRsuConstraint fileSize (capRSU r)) (relaxedRsuConstraintGrad fileSize)) ∧
      (∀ m : Fin M, TauCeti.HasLipschitzGrad lamM
        (relaxedMbsConstraint fileSize (capMBS m)) (relaxedMbsConstraintGrad fileSize)) ∧
      (∀ z₁ z₂ : CachingJointSpace M R F,
        ‖relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z₁ -
         relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z₂‖ ≤
          lamW * ‖z₁ - z₂‖) ∧
      (∀ xr₁ xr₂ : EuclideanSpace ℝ (Fin F),
        ‖relaxedRsuConstraintGrad fileSize xr₁ - relaxedRsuConstraintGrad fileSize xr₂‖ ≤
          lamR * ‖xr₁ - xr₂‖) ∧
      (∀ ym₁ ym₂ : EuclideanSpace ℝ (Fin F),
        ‖relaxedMbsConstraintGrad fileSize ym₁ - relaxedMbsConstraintGrad fileSize ym₂‖ ≤
          lamM * ‖ym₁ - ym₂‖) :=
  ⟨costGradLipConst M τMR τMM τCM fileSize reqProb resTime,
    constraintGradLipConst fileSize,
    constraintGradLipConst fileSize,
    costGradLipConst_nonneg M τMR τMM τCM fileSize reqProb resTime,
    constraintGradLipConst_nonneg fileSize,
    constraintGradLipConst_nonneg fileSize,
    hasLipschitzGrad_relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime,
    fun r ↦ hasLipschitzGrad_relaxedRsuConstraint fileSize (capRSU r),
    fun m ↦ hasLipschitzGrad_relaxedMbsConstraint fileSize (capMBS m),
    relaxedCachingCostGrad_lipschitz localMbs τMR τMM τCM fileSize reqProb resTime,
    rsuConstraintGrad_lipschitz fileSize,
    mbsConstraintGrad_lipschitz fileSize⟩

end CachingCostSmoothnessAndProp0

/-! ### 5. Non-Vacuity Witness on a Multi-Cluster Network -/

section NonVacuity

/-- Concrete non-degenerate multi-cluster network witness (`M = 2`, `R = 3`, `V = 2`, `F = 2`)
instantiating `prop0_lipschitz_gradients` and `hasLipschitzGrad_relaxedRsuConstraint` with strictly
positive Lipschitz constants. -/
theorem exists_nontrivial_prop0_caching_network :
    ∃ (localMbs : Fin 3 → Fin 2) (τMR τMM τCM : ℝ) (fileSize : Fin 2 → ℝ)
      (capRSU : Fin 3 → ℝ) (capMBS : Fin 2 → ℝ)
      (reqProb : Fin 2 → Fin 2 → ℝ) (resTime : Fin 2 → Fin 3 → ℝ),
      0 < τMR ∧ 0 < τMM ∧ 0 < τCM ∧
      (∀ f, 0 < fileSize f) ∧ (∀ r, 0 < capRSU r) ∧ (∀ m, 0 < capMBS m) ∧
      (∀ v f, 0 < reqProb v f) ∧ (∀ v r, 0 < resTime v r) ∧
      0 < constraintGradLipConst fileSize ∧
      0 < costGradLipConst 2 τMR τMM τCM fileSize reqProb resTime ∧
      (∀ r : Fin 3, TauCeti.HasLipschitzGrad (constraintGradLipConst fileSize)
        (relaxedRsuConstraint fileSize (capRSU r)) (relaxedRsuConstraintGrad fileSize)) ∧
      ∃ (lamW lamR lamM : ℝ), 0 ≤ lamW ∧ 0 ≤ lamR ∧ 0 ≤ lamM ∧
        TauCeti.HasLipschitzGrad lamW
          (relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime)
          (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime) ∧
        (∀ r : Fin 3, TauCeti.HasLipschitzGrad lamR
          (relaxedRsuConstraint fileSize (capRSU r)) (relaxedRsuConstraintGrad fileSize)) ∧
        (∀ m : Fin 2, TauCeti.HasLipschitzGrad lamM
          (relaxedMbsConstraint fileSize (capMBS m)) (relaxedMbsConstraintGrad fileSize)) := by
  let localMbs : Fin 3 → Fin 2 := ![0, 0, 1]
  let fileSize : Fin 2 → ℝ := ![1, 2]
  let capRSU : Fin 3 → ℝ := ![2, 2, 2]
  let capMBS : Fin 2 → ℝ := ![3, 3]
  let reqProb : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let resTime : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ 1
  refine ⟨localMbs, 1 / 100, 1 / 50, 1 / 10, fileSize, capRSU, capMBS, reqProb, resTime,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun r ↦ hasLipschitzGrad_relaxedRsuConstraint fileSize (capRSU r), ?_⟩
  · intro f; fin_cases f <;> norm_num [fileSize]
  · intro r; fin_cases r <;> norm_num [capRSU]
  · intro m; fin_cases m <;> norm_num [capMBS]
  · intro _ _; norm_num [reqProb]
  · intro _ _; norm_num [resTime]
  · rw [constraintGradLipConst_def]
    have hsum : 0 < ∑ f : Fin 2, fileSize f ^ 2 := by rw [Fin.sum_univ_two]; norm_num [fileSize]
    positivity
  · rw [costGradLipConst_def]
    refine Real.sqrt_pos.mpr ?_
    have hR0 : 0 < ∑ f : Fin 2,
        ((∑ r : Fin 3, ∑ v : Fin 2, |reqProb v f * resTime v r|) *
          (retrievalDelayRsuPartialLip 2 3 (1 / 100) (1 / 50) (1 / 10) (fileSize f) : ℝ)) ^ 2 := by
      refine Finset.sum_pos (fun f _ ↦ sq_pos_of_ne_zero (mul_ne_zero ?_ ?_)) Finset.univ_nonempty
      · exact (Finset.sum_pos (fun r _ ↦ Finset.sum_pos
          (fun v _ ↦ by norm_num [reqProb, resTime]) Finset.univ_nonempty)
          Finset.univ_nonempty).ne'
      · rw [retrievalDelayRsuPartialLip_def]
        have hf : 0 < fileSize f := by fin_cases f <;> norm_num [fileSize]
        have hnn : 0 < ‖(1 / 100 : ℝ) * fileSize f‖₊ :=
          nnNorm_pos.mpr (mul_ne_zero (by norm_num) hf.ne')
        exact (NNReal.coe_pos.mpr (by positivity)).ne'
    have hM0 : 0 ≤ (2 : ℝ) * ∑ f : Fin 2,
        ((∑ r : Fin 3, ∑ v : Fin 2, |reqProb v f * resTime v r|) *
          (retrievalDelayMbsPartialLip 2 3 (1 / 100) (1 / 50) (1 / 10) (fileSize f) : ℝ)) ^ 2 :=
      by positivity
    linarith
  · obtain ⟨lamW, lamR, lamM, hlw, hlr, hlm, hW, hR, hM, _⟩ :=
      prop0_lipschitz_gradients localMbs (1 / 100) (1 / 50) (1 / 10) fileSize capRSU capMBS
        reqProb resTime
    exact ⟨lamW, lamR, lamM, hlw, hlr, hlm, hW, hR, hM⟩

end NonVacuity

end

end

end Papers.arxiv_2305_07584
