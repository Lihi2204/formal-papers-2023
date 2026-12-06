module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joonhun Lee, Myeongho Jeon, Myungjoo Kang,
   Kyunghyun Park, "Feature-aligned N-BEATS with Sinkhorn divergence", arXiv:2305.15196 (v1),
   https://arxiv.org/abs/2305.15196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2305_15196.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Lipschitz Continuity of Normalizers, Residual Blocks, and Stack Feature Maps

This module establishes the Euclidean Lipschitz bounds for the coordinate normalizing functions
(`tanh` and `softmax`), multilayer ReLU networks, linear basis-expansion operators, single-block
and iterated backcast residual operators, and accumulated stack-wise feature extractors `σ ∘ g^m`
from Joonhun Lee, Myeongho Jeon, Myungjoo Kang, and Kyunghyun Park, *Feature-aligned N-BEATS with
Sinkhorn divergence* (`arXiv:2305.15196v1`), Section 3.1 and Appendices A and B.1.

## Main declarations

* `Papers.arxiv_2305_15196.lipschitzWith_tanhVec`,
  `Papers.arxiv_2305_15196.lipschitzWith_tanhNormalizer`: `1`-Lipschitz continuity of
  `tanhVec` on `ℝ^γ` and `tanhNormalizer` into `(-1, 1)^γ`.
* `Papers.arxiv_2305_15196.lipschitzWith_softmaxVec`,
  `Papers.arxiv_2305_15196.lipschitzWith_softmaxNormalizer`: `1`-Lipschitz continuity of
  `softmaxVec` on `ℝ^γ` and `softmaxNormalizer` into `(0, 1)^γ` (for `2 ≤ γ`).
* `Papers.arxiv_2305_15196.lipschitzWith_reluVec`,
  `Papers.arxiv_2305_15196.matrixEuclideanOpNorm`,
  `Papers.arxiv_2305_15196.lipschitzWith_toEuclideanLin`,
  `Papers.arxiv_2305_15196.lipschitzWith_fcLayer`,
  `Papers.arxiv_2305_15196.annChainLipBound`,
  `Papers.arxiv_2305_15196.lipschitzWith_annChainReluEval`,
  `Papers.arxiv_2305_15196.lipschitzWith_basisLinearOp`: Euclidean operator norms and explicit
  Lipschitz constants for ReLU layers, multilayer `NeuralNetwork.ANNChain` extractors, and linear
  basis expansion operators.
* `Papers.arxiv_2305_15196.lipschitzWith_residualOp`,
  `Papers.arxiv_2305_15196.lipschitzWith_iterate_residualOp`,
  `Papers.arxiv_2305_15196.lipschitzWith_stackInput`: Lipschitz bounds for single-step,
  iterated, and inter-stack backcast residual operators.
* `Papers.arxiv_2305_15196.stackFeatureLipConst`,
  `Papers.arxiv_2305_15196.lipschitzWith_stackFeatureMap`,
  `Papers.arxiv_2305_15196.lipschitzWith_normalizedStackFeature`,
  `Papers.arxiv_2305_15196.continuous_normalizedStackFeature`,
  `Papers.arxiv_2305_15196.measurable_normalizedStackFeature`: accumulated stack Lipschitz
  constant `C_{σ ∘ g^m}`, Lipschitz continuity, continuity, and Borel measurability of `σ ∘ g^m`,
  together with concrete specializations to `NeuralNetwork.ANNChain`, `basisLinearOp`,
  `softmaxNormalizer`, and `tanhNormalizer`.

## Source correspondence

From `iclr2024_final.tex` (`arXiv:2305.15196v1`):
* Remark 3.2 (lines 190–196): `lipschitzWith_tanhVec`, `lipschitzWith_tanhNormalizer`,
  `lipschitzWith_softmaxVec`, `lipschitzWith_softmaxNormalizer`.
* Appendix A (lines 498–501): `lipschitzWith_reluVec`,
  `matrixEuclideanOpNorm`, `lipschitzWith_toEuclideanLin`, `lipschitzWith_fcLayer`,
  `annChainLipBound`, `lipschitzWith_annChainReluEval`, `lipschitzWith_basisLinearOp`.
* Lemma 3.4 and Appendix B, Eq. (B.1) (lines 208–215 and 514–539):
  `lipschitzWith_residualOp`, `lipschitzWith_iterate_residualOp`, `lipschitzWith_stackInput`,
  `stackFeatureLipConst`, `stackFeatureLipConst_zero`, `stackFeatureLipConst_pos`,
  `lipschitzWith_stackFeatureMap`, `lipschitzWith_normalizedStackFeature`,
  `continuous_normalizedStackFeature`, `measurable_normalizedStackFeature`,
  `lipschitzWith_normalizedStackFeature_softmax`, `lipschitzWith_normalizedStackFeature_tanh`.

## Formalization notes

* Lipschitz constants `Cσ`, `Cm`, and `CmUp` are typed as `ℝ≥0` (allowing `0`), strictly
  generalizing the `> 0` convention in Lemma 3.4 (`iclr2024_final.tex:209`).
* `lipschitzWith_softmaxVec` holds for all `γ : ℕ`, while `lipschitzWith_softmaxNormalizer` into
  `(0, 1)^γ` assumes `2 ≤ γ` (see `Papers.arxiv_2305_15196.softmaxVec_one_not_mem_openUnitBox`).
-/

public section

namespace Papers.arxiv_2305_15196

open MeasureTheory BigOperators NNReal

/-! ### Coordinatewise `1`-Lipschitz normalizers (`tanh` and `softmax`) -/

private lemma euclidean_dist_le_of_coord_le {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : ∀ (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d), |f x i - f y i| ≤ |x i - y i|)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dist (f x) (f y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖f x - f y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h x y i) 2
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg (x - y))).2

private lemma abs_tanh_sub_tanh_le (a b : ℝ) :
    |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  have hderiv : ∀ x ∈ (Set.univ : Set ℝ), ‖deriv Real.tanh x‖ ≤ 1 := by
    intro x _
    rw [(Real.hasDerivAt_tanh x).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith [Real.one_le_cosh x]) (by positivity)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun x _ ↦ (Real.hasDerivAt_tanh x).differentiableAt) hderiv convex_univ
    (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using h

/-- The coordinatewise hyperbolic tangent map `tanhVec` on `ℝ^γ` is `1`-Lipschitz with respect to
the Euclidean norm. -/
theorem lipschitzWith_tanhVec {γ : ℕ} : LipschitzWith 1 (tanhVec (γ := γ)) :=
  LipschitzWith.mk_one <| euclidean_dist_le_of_coord_le fun x y j ↦ by
    simpa only [tanhVec_apply] using abs_tanh_sub_tanh_le (x j) (y j)

/-- The `tanh` normalizer `ℝ^γ → (-1, 1)^γ` is `1`-Lipschitz with respect to the Euclidean
subspace metric. -/
theorem lipschitzWith_tanhNormalizer {γ : ℕ} : LipschitzWith 1 (tanhNormalizer (γ := γ)) :=
  LipschitzWith.mk_one fun x y ↦ by
    rw [Subtype.dist_eq, coe_tanhNormalizer, coe_tanhNormalizer]
    simpa using lipschitzWith_tanhVec.dist_le_mul x y

private lemma hasDerivAt_softmax_line {γ : ℕ} (hne : (Finset.univ : Finset (Fin γ)).Nonempty)
    (y v : EuclideanSpace ℝ (Fin γ)) (i : Fin γ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ softmaxVec (y + s • v) i)
      (softmaxVec (y + t • v) i *
        (v i - ∑ j : Fin γ, softmaxVec (y + t • v) j * v j)) t := by
  have hexp : ∀ j : Fin γ,
      HasDerivAt (fun s : ℝ ↦ Real.exp (y j + s * v j))
        (Real.exp (y j + t * v j) * v j) t := fun j ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ y j + s * v j) (v j) t := by
      simpa using ((hasDerivAt_id t).mul_const (v j)).const_add (y j)
    exact hlin.exp
  have hsum :
      HasDerivAt (fun s : ℝ ↦ ∑ j : Fin γ, Real.exp (y j + s * v j))
        (∑ j : Fin γ, Real.exp (y j + t * v j) * v j) t := by
    have h := HasDerivAt.sum (u := Finset.univ) fun j _ ↦ hexp j
    rwa [show (∑ j : Fin γ, fun s : ℝ ↦ Real.exp (y j + s * v j)) =
      fun s : ℝ ↦ ∑ j : Fin γ, Real.exp (y j + s * v j) by ext s; simp] at h
  set S : ℝ := ∑ j : Fin γ, Real.exp (y j + t * v j)
  have hS_pos : 0 < S := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) hne
  have hdiv := (hexp i).div hsum hS_pos.ne'
  have hfun : ((fun s : ℝ ↦ Real.exp (y i + s * v i)) /
      fun s : ℝ ↦ ∑ j : Fin γ, Real.exp (y j + s * v j)) =
      fun s : ℝ ↦ softmaxVec (y + s • v) i := by
    ext s
    simp [softmaxVec_apply]
  have hval :
      (Real.exp (y i + t * v i) * v i * S -
          Real.exp (y i + t * v i) * ∑ j : Fin γ, Real.exp (y j + t * v j) * v j) / S ^ 2 =
        softmaxVec (y + t • v) i *
          (v i - ∑ j : Fin γ, softmaxVec (y + t • v) j * v j) := by
    have hp : ∀ j : Fin γ, softmaxVec (y + t • v) j = Real.exp (y j + t * v j) / S := fun j ↦ by
      simp [softmaxVec_apply, S]
    simp_rw [hp, div_mul_eq_mul_div, ← Finset.sum_div]
    field_simp [hS_pos.ne']
  rw [hfun] at hdiv
  exact hval ▸ hdiv

private lemma sum_sq_softmax_centered_le {γ : ℕ} {q : Fin γ → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (hqsum : ∑ i : Fin γ, q i = 1)
    (v : EuclideanSpace ℝ (Fin γ)) :
    ∑ i : Fin γ, (q i * (v i - ∑ j : Fin γ, q j * v j)) ^ 2 ≤ ‖v‖ ^ 2 := by
  set vbar : ℝ := ∑ j : Fin γ, q j * v j
  have h1 : ∑ i : Fin γ, (q i * (v i - vbar)) ^ 2 ≤ ∑ i : Fin γ, q i * (v i - vbar) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hqsq : q i ^ 2 ≤ q i := by nlinarith [hq0 i, hq1 i]
    calc
      (q i * (v i - vbar)) ^ 2 = q i ^ 2 * (v i - vbar) ^ 2 := by ring
      _ ≤ q i * (v i - vbar) ^ 2 := mul_le_mul_of_nonneg_right hqsq (sq_nonneg _)
  have h2 : ∑ i : Fin γ, q i * (v i - vbar) ^ 2 = (∑ i : Fin γ, q i * v i ^ 2) - vbar ^ 2 := by
    have hexpand : ∀ i : Fin γ,
        q i * (v i - vbar) ^ 2 = q i * v i ^ 2 - 2 * vbar * (q i * v i) + q i * vbar ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hexpand]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hqsum]
    have hvbar : ∑ i : Fin γ, q i * v i = vbar := rfl
    rw [hvbar]
    ring
  have h3 : (∑ i : Fin γ, q i * v i ^ 2) - vbar ^ 2 ≤ ∑ i : Fin γ, v i ^ 2 := by
    refine (sub_le_self _ (sq_nonneg vbar)).trans ?_
    exact Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_left (sq_nonneg _) (hq1 i)
  have h4 : ∑ i : Fin γ, v i ^ 2 = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  exact h1.trans (h2.trans_le (h3.trans_eq h4))

/-- The coordinatewise `softmaxVec` map on `ℝ^γ` is `1`-Lipschitz with respect to the Euclidean
norm. -/
theorem lipschitzWith_softmaxVec {γ : ℕ} : LipschitzWith 1 (softmaxVec (γ := γ)) := by
  refine LipschitzWith.mk_one fun x y ↦ ?_
  rcases Nat.eq_zero_or_pos γ with rfl | hγpos
  · have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
    rw [hsub.elim (softmaxVec x) (softmaxVec y), dist_self]
    exact dist_nonneg
  · rw [dist_eq_norm, dist_eq_norm]
    have hne : (Finset.univ : Finset (Fin γ)).Nonempty := ⟨⟨0, hγpos⟩, Finset.mem_univ _⟩
    set v : EuclideanSpace ℝ (Fin γ) := x - y
    set w : EuclideanSpace ℝ (Fin γ) := softmaxVec x - softmaxVec y
    let F : ℝ → ℝ := fun t ↦ ∑ i : Fin γ, w i * softmaxVec (y + t • v) i
    let F' : ℝ → ℝ := fun t ↦
      ∑ i : Fin γ, w i *
        (softmaxVec (y + t • v) i * (v i - ∑ j : Fin γ, softmaxVec (y + t • v) j * v j))
    have hF : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t ↦ by
      have h := HasDerivAt.sum (u := Finset.univ) fun i _ ↦
        (hasDerivAt_softmax_line hne y v i t).const_mul (w i)
      rwa [show (∑ i : Fin γ, fun s : ℝ ↦ w i * softmaxVec (y + s • v) i) = F by ext s; simp [F]]
        at h
    have hF_cont : ContinuousOn F (Set.Icc 0 1) :=
      fun t _ ↦ (hF t).continuousAt.continuousWithinAt
    obtain ⟨t₀, -, ht₀⟩ :=
      exists_hasDerivAt_eq_slope F F' zero_lt_one hF_cont fun t _ ↦ hF t
    have hF1 : F 1 = ∑ i : Fin γ, w i * softmaxVec x i := by
      simp [F, v]
    have hF0 : F 0 = ∑ i : Fin γ, w i * softmaxVec y i := by
      simp [F]
    have hdiff : F 1 - F 0 = ‖w‖ ^ 2 := by
      rw [hF1, hF0, ← Finset.sum_sub_distrib, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hwi : softmaxVec x i - softmaxVec y i = w i := rfl
      rw [← mul_sub, hwi, Real.norm_eq_abs, sq_abs, sq]
    rw [sub_zero, div_one, hdiff] at ht₀
    set z₀ : EuclideanSpace ℝ (Fin γ) := y + t₀ • v
    let q : Fin γ → ℝ := fun i ↦ softmaxVec z₀ i
    let d : Fin γ → ℝ := fun i ↦ q i * (v i - ∑ j : Fin γ, q j * v j)
    have hq_eq : ∀ i : Fin γ, q i = Finset.univ.softmax (fun j : Fin γ ↦ z₀ j) i := fun i ↦ by
      simp [q, softmaxVec_apply, Finset.softmax_apply]
    have hq0 : ∀ i : Fin γ, 0 ≤ q i := fun i ↦ by
      rw [hq_eq i]
      exact Finset.univ.softmax_nonneg _ i
    have hq1 : ∀ i : Fin γ, q i ≤ 1 := fun i ↦ by
      rw [hq_eq i]
      exact Finset.univ.softmax_le_one _ (Finset.mem_univ i)
    have hqsum : ∑ i : Fin γ, q i = 1 := by
      simp_rw [hq_eq]
      exact Finset.sum_softmax hne _
    have hcs : F' t₀ ≤ ‖w‖ * ‖v‖ := by
      have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i : Fin γ ↦ w i) d
      have hw_sq : ∑ i : Fin γ, w i ^ 2 = ‖w‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp [Real.norm_eq_abs, sq_abs]
      have hd_sq : ∑ i : Fin γ, d i ^ 2 ≤ ‖v‖ ^ 2 :=
        sum_sq_softmax_centered_le hq0 hq1 hqsum v
      have hsqrt_w : √(∑ i : Fin γ, w i ^ 2) = ‖w‖ := by
        rw [hw_sq, Real.sqrt_sq (norm_nonneg w)]
      have hsqrt_d : √(∑ i : Fin γ, d i ^ 2) ≤ ‖v‖ :=
        (Real.sqrt_le_sqrt hd_sq).trans_eq (Real.sqrt_sq (norm_nonneg v))
      have hF'eq : F' t₀ = ∑ i : Fin γ, w i * d i := rfl
      rw [hF'eq]
      exact h1.trans (by rw [hsqrt_w]; exact mul_le_mul_of_nonneg_left hsqrt_d (norm_nonneg w))
    have hsq_le : ‖w‖ ^ 2 ≤ ‖w‖ * ‖v‖ := ht₀ ▸ hcs
    rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
    · rw [← hw0]
      exact norm_nonneg v
    · rw [sq] at hsq_le
      exact le_of_mul_le_mul_left hsq_le hw_pos

/-- For `γ ≥ 2`, the `softmax` normalizer `ℝ^γ → (0, 1)^γ` is `1`-Lipschitz with respect to the
Euclidean subspace metric. -/
theorem lipschitzWith_softmaxNormalizer {γ : ℕ} (hγ : 2 ≤ γ) :
    LipschitzWith 1 (softmaxNormalizer hγ) :=
  LipschitzWith.mk_one fun x y ↦ by
    rw [Subtype.dist_eq, coe_softmaxNormalizer, coe_softmaxNormalizer]
    simpa using lipschitzWith_softmaxVec.dist_le_mul x y

/-! ### ReLU networks and linear basis-expansion operators -/

/-- The coordinatewise rectified linear unit `reluVec` on `ℝ^d` is `1`-Lipschitz with respect to
the Euclidean norm. -/
theorem lipschitzWith_reluVec {d : ℕ} : LipschitzWith 1 (reluVec (d := d)) :=
  LipschitzWith.mk_one <| euclidean_dist_le_of_coord_le fun x y i ↦ by
    simp only [reluVec_apply_eq_max]
    have h := abs_max_sub_max_le_max (x i) 0 (y i) 0
    simpa [max_eq_left (abs_nonneg (x i - y i))] using h

/-- Euclidean operator norm `‖A‖_{2 → 2}` of a real `m × n` matrix acting from `ℝ^n` to `ℝ^m`. -/
@[nolint defsWithUnderscore]
noncomputable def matrixEuclideanOpNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ≥0 :=
  ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖₊

theorem matrixEuclideanOpNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixEuclideanOpNorm A = ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖₊ := by
  rfl

/-- Every matrix `A : Matrix (Fin m) (Fin n) ℝ` acts on Euclidean space with Lipschitz constant
`matrixEuclideanOpNorm A`. -/
theorem lipschitzWith_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    LipschitzWith (matrixEuclideanOpNorm A) (Matrix.toEuclideanLin A) :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap.lipschitzWith

/-- A single fully connected ReLU layer `fcLayer L` is Lipschitz continuous with constant
`matrixEuclideanOpNorm L.weight`. -/
theorem lipschitzWith_fcLayer {dIn dOut : ℕ} (L : NeuralNetwork.AffineLayer dIn dOut) :
    LipschitzWith (matrixEuclideanOpNorm L.weight) (fcLayer L) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  set b : EuclideanSpace ℝ (Fin dOut) := WithLp.toLp 2 L.bias
  calc
    dist (fcLayer L x) (fcLayer L y)
      = dist (reluVec (Matrix.toEuclideanLin L.weight x + b))
          (reluVec (Matrix.toEuclideanLin L.weight y + b)) := by
          simp only [fcLayer_eq_reluVec_toEuclideanLin, b]
    _ ≤ dist (Matrix.toEuclideanLin L.weight x + b)
          (Matrix.toEuclideanLin L.weight y + b) := by
        simpa only [NNReal.coe_one, one_mul] using lipschitzWith_reluVec.dist_le_mul _ _
    _ = dist (Matrix.toEuclideanLin L.weight x) (Matrix.toEuclideanLin L.weight y) :=
        dist_add_right _ _ b
    _ ≤ matrixEuclideanOpNorm L.weight * dist x y :=
        (lipschitzWith_toEuclideanLin L.weight).dist_le_mul x y

/-- Product of layer Euclidean operator norms bounding the Lipschitz constant of a multilayer
fully connected ReLU network `NeuralNetwork.ANNChain`. -/
@[nolint defsWithUnderscore]
noncomputable def annChainLipBound : {dIn dOut : ℕ} → NeuralNetwork.ANNChain dIn dOut → ℝ≥0
  | _, _, .single L => matrixEuclideanOpNorm L.weight
  | _, _, .cons head tail => matrixEuclideanOpNorm head.weight * annChainLipBound tail

@[simp]
theorem annChainLipBound_single {dIn dOut : ℕ} (L : NeuralNetwork.AffineLayer dIn dOut) :
    annChainLipBound (NeuralNetwork.ANNChain.single L) = matrixEuclideanOpNorm L.weight := by
  rfl

@[simp]
theorem annChainLipBound_cons {dIn dMid dOut : ℕ}
    (head : NeuralNetwork.AffineLayer dIn dMid) (tail : NeuralNetwork.ANNChain dMid dOut) :
    annChainLipBound (NeuralNetwork.ANNChain.cons head tail) =
      matrixEuclideanOpNorm head.weight * annChainLipBound tail := by
  rfl

/-- Forward evaluation `annChainReluEval net` of any multilayer fully connected ReLU network
`net : NeuralNetwork.ANNChain dIn dOut` is Lipschitz continuous with constant
`annChainLipBound net`. -/
theorem lipschitzWith_annChainReluEval {dIn dOut : ℕ} (net : NeuralNetwork.ANNChain dIn dOut) :
    LipschitzWith (annChainLipBound net) (annChainReluEval net) := by
  induction net with
  | single L =>
      have heval : annChainReluEval (NeuralNetwork.ANNChain.single L) = fcLayer L := by
        funext x
        exact annChainReluEval_single L x
      rw [annChainLipBound_single, heval]
      exact lipschitzWith_fcLayer L
  | cons head tail ih =>
      have heval :
          annChainReluEval (NeuralNetwork.ANNChain.cons head tail) =
            annChainReluEval tail ∘ fcLayer head := by
        funext x
        exact annChainReluEval_cons head tail x
      rw [annChainLipBound_cons, mul_comm, heval]
      exact ih.comp (lipschitzWith_fcLayer head)

/-- A linear basis-expansion branch `basisLinearOp V W` (`z ↦ V W z`) is Lipschitz continuous with
constant `matrixEuclideanOpNorm (V * W)`. -/
theorem lipschitzWith_basisLinearOp {dOut dBasis γ : ℕ}
    (V : Matrix (Fin dOut) (Fin dBasis) ℝ) (W : Matrix (Fin dBasis) (Fin γ) ℝ) :
    LipschitzWith (matrixEuclideanOpNorm (V * W)) (basisLinearOp V W) := by
  rw [basisLinearOp_def]
  exact lipschitzWith_toEuclideanLin (V * W)

/-! ### Doubly residual operators and stack-wise normalized feature maps -/

/-- If `ψm` is `Cm`-Lipschitz and `ξmUp` is `CmUp`-Lipschitz, then the single-block backcast
residual operator `r^m(x) = x - ξmUp (ψm x)` is `(1 + Cm * CmUp)`-Lipschitz. -/
theorem lipschitzWith_residualOp {α γ : ℕ} {Cm CmUp : ℝ≥0}
    {ψm : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ)}
    {ξmUp : EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)}
    (hψ : LipschitzWith Cm ψm) (hξ : LipschitzWith CmUp ξmUp) :
    LipschitzWith (1 + Cm * CmUp) (residualOp ψm ξmUp) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  calc
    dist (residualOp ψm ξmUp x) (residualOp ψm ξmUp y)
      = ‖(x - y) - (ξmUp (ψm x) - ξmUp (ψm y))‖ := by
          rw [dist_eq_norm, residualOp_apply, residualOp_apply, sub_sub_sub_comm]
    _ ≤ ‖x - y‖ + ‖ξmUp (ψm x) - ξmUp (ψm y)‖ := norm_sub_le _ _
    _ = dist x y + dist (ξmUp (ψm x)) (ξmUp (ψm y)) := by rw [← dist_eq_norm, ← dist_eq_norm]
    _ ≤ dist x y + (CmUp * Cm : ℝ≥0) * dist x y := by
          gcongr
          exact (hξ.comp hψ).dist_le_mul x y
    _ = ↑(1 + Cm * CmUp) * dist x y := by
          push_cast
          ring

/-- Iterating the backcast residual operator `residualOp ψm ξmUp` `k` times yields a
`((1 + Cm * CmUp) ^ k)`-Lipschitz map. -/
theorem lipschitzWith_iterate_residualOp {α γ : ℕ} {Cm CmUp : ℝ≥0}
    {ψm : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ)}
    {ξmUp : EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)}
    (hψ : LipschitzWith Cm ψm) (hξ : LipschitzWith CmUp ξmUp) (k : ℕ) :
    LipschitzWith ((1 + Cm * CmUp) ^ k) ((residualOp ψm ξmUp)^[k]) :=
  (lipschitzWith_residualOp hψ hξ).iterate k

private lemma finset_Iio_fin_zero {M : ℕ} (hM : 0 < M) :
    Finset.Iio (⟨0, hM⟩ : Fin M) = ∅ := by
  ext n
  simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, not_lt, Fin.le_def]
  exact Nat.zero_le _

private lemma finset_Iio_fin_succ {M k : ℕ} (hk : k + 1 < M) :
    Finset.Iio (⟨k + 1, hk⟩ : Fin M) =
      insert (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin M)
        (Finset.Iio (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin M)) := by
  ext n
  simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]
  omega

/-- The inter-stack input map `stackInput L ψ ξUp m` entering stack `m` after `L` residual steps
in each preceding stack `n < m` is Lipschitz with constant
`∏ n ∈ Finset.Iio m, (1 + Cm n * CmUp n) ^ L`. -/
theorem lipschitzWith_stackInput {α γ M : ℕ} (L : ℕ)
    {Cm CmUp : Fin M → ℝ≥0}
    {ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ)}
    {ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)}
    (hψ : ∀ n, LipschitzWith (Cm n) (ψ n))
    (hξ : ∀ n, LipschitzWith (CmUp n) (ξUp n))
    (m : Fin M) :
    LipschitzWith (∏ n ∈ Finset.Iio m, (1 + Cm n * CmUp n) ^ L)
      (stackInput L ψ ξUp m) := by
  rcases m with ⟨k, hk⟩
  induction k with
  | zero =>
      have hid : stackInput L ψ ξUp ⟨0, hk⟩ = id := by
        funext x
        exact stackInput_zero L ψ ξUp hk x
      rw [finset_Iio_fin_zero hk, Finset.prod_empty, hid]
      exact LipschitzWith.id
  | succ k ih =>
      let hk' : k < M := Nat.lt_of_succ_lt hk
      have hstep :
          stackInput L ψ ξUp ⟨k + 1, hk⟩ =
            (residualOp (ψ ⟨k, hk'⟩) (ξUp ⟨k, hk'⟩))^[L] ∘
              stackInput L ψ ξUp ⟨k, hk'⟩ := by
        funext x
        exact stackInput_succ L ψ ξUp hk x
      have hnotmem : (⟨k, hk'⟩ : Fin M) ∉ Finset.Iio (⟨k, hk'⟩ : Fin M) := by
        simp
      rw [finset_Iio_fin_succ hk, Finset.prod_insert hnotmem, hstep]
      exact (lipschitzWith_iterate_residualOp (hψ ⟨k, hk'⟩) (hξ ⟨k, hk'⟩) L).comp (ih hk')

/-- Accumulated Lipschitz constant
`C_{σ ∘ g^m} = C_σ C_m (1 + C_m C_{m,↑})^{L - 1} ∏_{n < m} (1 + C_n C_{n,↑})^L`
of the normalized stack feature map `σ ∘ g^m` at stack `m`. -/
@[nolint defsWithUnderscore]
def stackFeatureLipConst {M : ℕ} (L : ℕ) (Cσ : ℝ≥0) (Cm CmUp : Fin M → ℝ≥0)
    (m : Fin M) : ℝ≥0 :=
  Cσ * Cm m * (1 + Cm m * CmUp m) ^ (L - 1) *
    ∏ n ∈ Finset.Iio m, (1 + Cm n * CmUp n) ^ L

theorem stackFeatureLipConst_def {M : ℕ} (L : ℕ) (Cσ : ℝ≥0)
    (Cm CmUp : Fin M → ℝ≥0) (m : Fin M) :
    stackFeatureLipConst L Cσ Cm CmUp m =
      Cσ * Cm m * (1 + Cm m * CmUp m) ^ (L - 1) *
        ∏ n ∈ Finset.Iio m, (1 + Cm n * CmUp n) ^ L := by
  rfl

/-- At the initial stack `m = ⟨0, hM⟩`, the empty prefix product drops out and
`stackFeatureLipConst` equals `C_σ C_0 (1 + C_0 C_{0,↑})^{L - 1}`. -/
@[simp]
theorem stackFeatureLipConst_zero {M : ℕ} (L : ℕ) (Cσ : ℝ≥0)
    (Cm CmUp : Fin M → ℝ≥0) (hM : 0 < M) :
    stackFeatureLipConst L Cσ Cm CmUp ⟨0, hM⟩ =
      Cσ * Cm ⟨0, hM⟩ * (1 + Cm ⟨0, hM⟩ * CmUp ⟨0, hM⟩) ^ (L - 1) := by
  rw [stackFeatureLipConst_def, finset_Iio_fin_zero hM, Finset.prod_empty, mul_one]

/-- When `0 < Cσ` and `0 < Cm m`, the accumulated stack Lipschitz constant
`stackFeatureLipConst L Cσ Cm CmUp m` is strictly positive. -/
theorem stackFeatureLipConst_pos {M : ℕ} (L : ℕ) {Cσ : ℝ≥0}
    {Cm : Fin M → ℝ≥0} (CmUp : Fin M → ℝ≥0) (m : Fin M)
    (hCσ : 0 < Cσ) (hCm : 0 < Cm m) :
    0 < stackFeatureLipConst L Cσ Cm CmUp m := by
  rw [stackFeatureLipConst_def]
  have h1 : ∀ n : Fin M, 0 < 1 + Cm n * CmUp n := fun _ ↦ zero_lt_one.trans_le le_self_add
  refine mul_pos (mul_pos (mul_pos hCσ hCm) (pow_pos (h1 m) _)) ?_
  exact Finset.prod_pos fun n _ ↦ pow_pos (h1 n) L

/-- Coercion of `stackFeatureLipConst` from `ℝ≥0` to `ℝ`. -/
@[simp, norm_cast]
theorem coe_stackFeatureLipConst {M : ℕ} (L : ℕ) (Cσ : ℝ≥0)
    (Cm CmUp : Fin M → ℝ≥0) (m : Fin M) :
    ((stackFeatureLipConst L Cσ Cm CmUp m : ℝ≥0) : ℝ) =
      (Cσ : ℝ) * (Cm m : ℝ) * (1 + (Cm m : ℝ) * (CmUp m : ℝ)) ^ (L - 1) *
        ∏ n ∈ Finset.Iio m, (1 + (Cm n : ℝ) * (CmUp n : ℝ)) ^ L := by
  rw [stackFeatureLipConst_def]
  push_cast
  rfl

/-- If each stack feature extractor `ψ n` is `Cm n`-Lipschitz and each backcast operator `ξUp n` is
`CmUp n`-Lipschitz, then the unnormalized stack feature map `stackFeatureMap L ψ ξUp m` is
Lipschitz with constant
`Cm m * (1 + Cm m * CmUp m) ^ (L - 1) * ∏ n ∈ Finset.Iio m, (1 + Cm n * CmUp n) ^ L`. -/
theorem lipschitzWith_stackFeatureMap {α γ M : ℕ} (L : ℕ)
    {Cm CmUp : Fin M → ℝ≥0}
    {ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ)}
    {ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)}
    (hψ : ∀ m, LipschitzWith (Cm m) (ψ m))
    (hξ : ∀ m, LipschitzWith (CmUp m) (ξUp m))
    (m : Fin M) :
    LipschitzWith
      (Cm m * (1 + Cm m * CmUp m) ^ (L - 1) *
        ∏ n ∈ Finset.Iio m, (1 + Cm n * CmUp n) ^ L)
      (stackFeatureMap L ψ ξUp m) := by
  have hcomp :
      stackFeatureMap L ψ ξUp m =
        (ψ m ∘ (residualOp (ψ m) (ξUp m))^[L - 1]) ∘ stackInput L ψ ξUp m := by
    ext x
    simp [stackFeatureMap_apply]
  rw [hcomp]
  exact ((hψ m).comp (lipschitzWith_iterate_residualOp (hψ m) (hξ m) (L - 1))).comp
    (lipschitzWith_stackInput L hψ hξ m)

/-- Given a `Cσ`-Lipschitz normalizer `σ : ℝ^γ → Z̃`, `Cm m`-Lipschitz stack feature extractors
`ψ m`, and `CmUp m`-Lipschitz backcast operators `ξUp m`, the normalized stack feature map
`normalizedStackFeature L σ ψ ξUp m` (`σ ∘ g^m`) is Lipschitz continuous with constant
`stackFeatureLipConst L Cσ Cm CmUp m`. -/
theorem lipschitzWith_normalizedStackFeature {α γ M : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (L : ℕ)
    {Cσ : ℝ≥0} {Cm CmUp : Fin M → ℝ≥0}
    {σ : EuclideanSpace ℝ (Fin γ) → Ztilde}
    {ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ)}
    {ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)}
    (hσ : LipschitzWith Cσ σ)
    (hψ : ∀ m, LipschitzWith (Cm m) (ψ m))
    (hξ : ∀ m, LipschitzWith (CmUp m) (ξUp m))
    (m : Fin M) :
    LipschitzWith (stackFeatureLipConst L Cσ Cm CmUp m)
      (normalizedStackFeature L σ ψ ξUp m) := by
  rw [normalizedStackFeature_def]
  have h := hσ.comp (lipschitzWith_stackFeatureMap L hψ hξ m)
  have hconst :
      Cσ * (Cm m * (1 + Cm m * CmUp m) ^ (L - 1) *
          ∏ n ∈ Finset.Iio m, (1 + Cm n * CmUp n) ^ L) =
        stackFeatureLipConst L Cσ Cm CmUp m := by
    rw [stackFeatureLipConst_def]
    ring
  rwa [hconst] at h

/-- Under Lipschitz hypotheses on `σ`, `ψ`, and `ξUp`, the normalized stack feature map `σ ∘ g^m`
is continuous. -/
theorem continuous_normalizedStackFeature {α γ M : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (L : ℕ)
    {Cσ : ℝ≥0} {Cm CmUp : Fin M → ℝ≥0}
    {σ : EuclideanSpace ℝ (Fin γ) → Ztilde}
    {ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ)}
    {ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)}
    (hσ : LipschitzWith Cσ σ)
    (hψ : ∀ m, LipschitzWith (Cm m) (ψ m))
    (hξ : ∀ m, LipschitzWith (CmUp m) (ξUp m))
    (m : Fin M) :
    Continuous (normalizedStackFeature L σ ψ ξUp m) :=
  (lipschitzWith_normalizedStackFeature L hσ hψ hξ m).continuous

/-- Under Lipschitz hypotheses on `σ`, `ψ`, and `ξUp`, the normalized stack feature map `σ ∘ g^m`
is Borel measurable. -/
theorem measurable_normalizedStackFeature {α γ M : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (L : ℕ)
    {Cσ : ℝ≥0} {Cm CmUp : Fin M → ℝ≥0}
    {σ : EuclideanSpace ℝ (Fin γ) → Ztilde}
    {ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ)}
    {ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)}
    (hσ : LipschitzWith Cσ σ)
    (hψ : ∀ m, LipschitzWith (Cm m) (ψ m))
    (hξ : ∀ m, LipschitzWith (CmUp m) (ξUp m))
    (m : Fin M) :
    Measurable (normalizedStackFeature L σ ψ ξUp m) :=
  (continuous_normalizedStackFeature L hσ hψ hξ m).measurable

/-- Under Lipschitz hypotheses on `σ`, `ψ`, and `ξUp`, every pushforward marginal feature measure
`marginalFeatureMeasure L σ ψ ξUp P m k` induced by a joint probability measure `P k` is a
probability measure on `Z̃`. -/
theorem isProbabilityMeasure_marginalFeatureMeasure_of_lipschitz {α β γ M K : ℕ}
    {Ztilde : Set (EuclideanSpace ℝ (Fin γ))} (L : ℕ)
    {Cσ : ℝ≥0} {Cm CmUp : Fin M → ℝ≥0}
    {σ : EuclideanSpace ℝ (Fin γ) → Ztilde}
    {ψ : Fin M → EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin γ)}
    {ξUp : Fin M → EuclideanSpace ℝ (Fin γ) → EuclideanSpace ℝ (Fin α)}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (hσ : LipschitzWith Cσ σ)
    (hψ : ∀ m, LipschitzWith (Cm m) (ψ m))
    (hξ : ∀ m, LipschitzWith (CmUp m) (ξUp m))
    (m : Fin M) (k : Fin K) [IsProbabilityMeasure (P k)] :
    IsProbabilityMeasure (marginalFeatureMeasure L σ ψ ξUp P m k) :=
  isProbabilityMeasure_marginalFeatureMeasure L σ ψ ξUp P m k
    (measurable_normalizedStackFeature L hσ hψ hξ m)

/-! ### Concrete end-to-end corollaries for parameterized N-BEATS stacks -/

/-- End-to-end Lipschitz bound for a `softmax`-normalized (`2 ≤ γ`) N-BEATS stack feature map built
from multilayer ReLU extractors `net` and linear basis-expansion backcast branches
`basisLinearOp (VUp n) (WUp n)`. -/
theorem lipschitzWith_normalizedStackFeature_softmax {α γ M : ℕ}
    {dBasisUp : Fin M → ℕ} (L : ℕ) (hγ : 2 ≤ γ)
    (net : Fin M → NeuralNetwork.ANNChain α γ)
    (VUp : ∀ n : Fin M, Matrix (Fin α) (Fin (dBasisUp n)) ℝ)
    (WUp : ∀ n : Fin M, Matrix (Fin (dBasisUp n)) (Fin γ) ℝ)
    (m : Fin M) :
    LipschitzWith
      (stackFeatureLipConst L 1 (fun n ↦ annChainLipBound (net n))
        (fun n ↦ matrixEuclideanOpNorm (VUp n * WUp n)) m)
      (normalizedStackFeature L (softmaxNormalizer hγ)
        (fun n ↦ annChainReluEval (net n)) (fun n ↦ basisLinearOp (VUp n) (WUp n)) m) :=
  lipschitzWith_normalizedStackFeature L (lipschitzWith_softmaxNormalizer hγ)
    (fun n ↦ lipschitzWith_annChainReluEval (net n))
    (fun n ↦ lipschitzWith_basisLinearOp (VUp n) (WUp n)) m

/-- End-to-end Lipschitz bound for a `tanh`-normalized N-BEATS stack feature map built from
multilayer ReLU extractors `net` and linear basis-expansion backcast branches
`basisLinearOp (VUp n) (WUp n)`. -/
theorem lipschitzWith_normalizedStackFeature_tanh {α γ M : ℕ}
    {dBasisUp : Fin M → ℕ} (L : ℕ)
    (net : Fin M → NeuralNetwork.ANNChain α γ)
    (VUp : ∀ n : Fin M, Matrix (Fin α) (Fin (dBasisUp n)) ℝ)
    (WUp : ∀ n : Fin M, Matrix (Fin (dBasisUp n)) (Fin γ) ℝ)
    (m : Fin M) :
    LipschitzWith
      (stackFeatureLipConst L 1 (fun n ↦ annChainLipBound (net n))
        (fun n ↦ matrixEuclideanOpNorm (VUp n * WUp n)) m)
      (normalizedStackFeature L tanhNormalizer
        (fun n ↦ annChainReluEval (net n)) (fun n ↦ basisLinearOp (VUp n) (WUp n)) m) :=
  lipschitzWith_normalizedStackFeature L lipschitzWith_tanhNormalizer
    (fun n ↦ lipschitzWith_annChainReluEval (net n))
    (fun n ↦ lipschitzWith_basisLinearOp (VUp n) (WUp n)) m

end Papers.arxiv_2305_15196
