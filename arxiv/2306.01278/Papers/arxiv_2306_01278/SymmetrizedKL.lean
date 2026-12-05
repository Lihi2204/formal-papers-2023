module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Brodie A. J. Lawson, Kevin Burrage,
Kerrie Mengersen, and Rodrigo Weber dos Santos, "The Fisher Geometry and Geodesics of the
Multivariate Normals, without Differential Geometry", arXiv:2306.01278 (v1),
https://arxiv.org/abs/2306.01278v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Papers.arxiv_2306_01278.AffineTransform

/-!
# Symmetrized Kullback–Leibler Divergence and Second-Order Fisher Metric Limit

This module formalizes the symmetrized Kullback–Leibler divergence `mvnSymKL` (`D_{sKL}`) from
Sections 2.2 and 4.1 and Supplementary Algorithm S4 of Lawson, Burrage, Mengersen, and dos Santos
(`arXiv:2306.01278v1`), including:

- Symmetry `mvnSymKL_comm` and vanishing `mvnSymKL_self`.
- Exact identification `mvnSymKL_eq_half_toReal_jeffreysDiv` as one-half of
  `InformationTheory.jeffreysDiv` on `ProbabilityTheory.multivariateGaussian`, yielding
  nonnegativity `mvnSymKL_nonneg` and faithfulness `mvnSymKL_eq_zero_iff`.
- Invariance `mvnSymKL_affineParam` and `mvnSymKL_mvnOriginTarget` under invertible affine
  transformations and origin whitening.
- Exact second-order local Fisher metric expansion `tendsto_mvnSymKL_div_sq` and
  `tendsto_toReal_jeffreysDiv_div_sq`:
  `mvnSymKL (μ, S) (μ + ε • dμ, S + ε • dS) / ε ^ 2 → (1 / 2) * mvnFisherNormSq S (dμ, dS)` as
  `ε → 0`.

## Main declarations

- `Papers.arxiv_2306_01278.mvnSymKL`, `Papers.arxiv_2306_01278.mvnSymKL_def`,
  `Papers.arxiv_2306_01278.mvnSymKL_comm`, `Papers.arxiv_2306_01278.mvnSymKL_self`
- `Papers.arxiv_2306_01278.mvnSymKL_eq_half_toReal_jeffreysDiv`,
  `Papers.arxiv_2306_01278.mvnSymKL_nonneg`, `Papers.arxiv_2306_01278.mvnSymKL_eq_zero_iff`
- `Papers.arxiv_2306_01278.mvnSymKL_affineParam`,
  `Papers.arxiv_2306_01278.mvnSymKL_affineParam_of_posDef`,
  `Papers.arxiv_2306_01278.mvnSymKL_mvnOriginTarget`
- `Papers.arxiv_2306_01278.tendsto_mvnSymKL_div_sq`,
  `Papers.arxiv_2306_01278.tendsto_toReal_jeffreysDiv_div_sq`

All theorems in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

- `MVNgeodesics.tex` (`arXiv:2306.01278v1`):
  - Local KL–Fisher metric relation `\eqref{MVNmetric}` (line 191), symmetrized KL termination
    criterion `D_{sKL}` (Section 4.1, lines 512–516), and Algorithm S4 `symKL`
    (`\label{suppalg:subfunctions1}`, lines 958–960).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01278

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder RealInnerProductSpace Topology

/-! ### Private continuity and matrix-perturbation helpers -/

section PrivateHelpers

private lemma isUnit_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : IsUnit S :=
  (Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr hS.det_pos.ne')

private lemma det_cfcSqrt_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : 0 < (CFC.sqrt S).det := by
  have hpsd : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  refine (hpsd.posDef_iff_det_ne_zero.mpr fun hdet ↦ ?_).det_pos
  have hsq := congrArg Matrix.det (CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg)
  rw [Matrix.det_mul, hdet, zero_mul] at hsq
  exact hS.det_pos.ne' hsq.symm

private lemma isSymm_inv_cfcSqrt {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) :
    ((CFC.sqrt S)⁻¹).IsSymm := by
  have h : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, h]

private lemma cfcSqrt_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : CFC.sqrt S * (CFC.sqrt S)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_cfcSqrt_pos hS).ne')

private lemma inv_cfcSqrt_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : (CFC.sqrt S)⁻¹ * CFC.sqrt S = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_cfcSqrt_pos hS).ne')

private lemma continuous_finset_prod' {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun x ↦ ∏ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_finset_sum' {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_finset_sum' {α : Type*} (s : Finset α) {f : α → ℝ → ℝ} {l : α → ℝ}
    {x₀ : ℝ} (hf : ∀ a ∈ s, Filter.Tendsto (f a) (𝓝 x₀) (𝓝 (l a))) :
    Filter.Tendsto (fun x ↦ ∑ a ∈ s, f a x) (𝓝 x₀) (𝓝 (∑ a ∈ s, l a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_det_family {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : ∀ i j, Continuous (fun ε ↦ A ε i j)) :
    Continuous (fun ε ↦ (A ε).det) := by
  have heq : (fun ε ↦ (A ε).det) =
      fun ε ↦ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A ε (σ i) i := by
    ext ε; simp [Matrix.det_apply']
  rw [heq]
  exact continuous_finset_sum' _ fun σ _ ↦
    continuous_const.mul (continuous_finset_prod' _ fun i _ ↦ hA (σ i) i)

private lemma symKL_cov_perturbation_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S dS : Matrix ι ι ℝ} (hS : IsUnit S) {ε : ℝ} (hSε : IsUnit (S + ε • dS)) :
    (S + ε • dS)⁻¹ * S + S⁻¹ * (S + ε • dS) - (2 : ℝ) • 1 =
      ε ^ 2 • ((S + ε • dS)⁻¹ * dS * S⁻¹ * dS) := by
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hSεdet : IsUnit (S + ε • dS).det := (Matrix.isUnit_iff_isUnit_det _).mp hSε
  have hleft : (S + ε • dS) * ((S + ε • dS)⁻¹ * S + S⁻¹ * (S + ε • dS) - (2 : ℝ) • 1) =
      ε ^ 2 • (dS * S⁻¹ * dS) := by
    calc (S + ε • dS) * ((S + ε • dS)⁻¹ * S + S⁻¹ * (S + ε • dS) - (2 : ℝ) • 1)
      _ = ((S + ε • dS) * (S + ε • dS)⁻¹) * S + (S + ε • dS) * (S⁻¹ * S + ε • (S⁻¹ * dS)) -
            (2 : ℝ) • (S + ε • dS) := by
          rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add S⁻¹ S (ε • dS), Matrix.mul_smul,
            Matrix.mul_smul, mul_one, Matrix.mul_assoc]
      _ = S + (S + ε • dS) * (1 + ε • (S⁻¹ * dS)) - (2 : ℝ) • (S + ε • dS) := by
          rw [Matrix.mul_nonsing_inv _ hSεdet, one_mul, Matrix.nonsing_inv_mul S hSdet]
      _ = ε ^ 2 • (dS * S⁻¹ * dS) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, mul_one, mul_one, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add, ← Matrix.mul_assoc S S⁻¹ dS,
            ← Matrix.mul_assoc dS S⁻¹ dS, Matrix.mul_nonsing_inv S hSdet, one_mul, sq]
          ext i j
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
  calc (S + ε • dS)⁻¹ * S + S⁻¹ * (S + ε • dS) - (2 : ℝ) • 1
    _ = ((S + ε • dS)⁻¹ * (S + ε • dS)) *
          ((S + ε • dS)⁻¹ * S + S⁻¹ * (S + ε • dS) - (2 : ℝ) • 1) := by
        rw [Matrix.nonsing_inv_mul _ hSεdet, one_mul]
    _ = (S + ε • dS)⁻¹ *
          ((S + ε • dS) * ((S + ε • dS)⁻¹ * S + S⁻¹ * (S + ε • dS) - (2 : ℝ) • 1)) := by
        simp [Matrix.mul_assoc]
    _ = (S + ε • dS)⁻¹ * (ε ^ 2 • (dS * S⁻¹ * dS)) := by rw [hleft]
    _ = ε ^ 2 • ((S + ε • dS)⁻¹ * dS * S⁻¹ * dS) := by
        rw [Matrix.mul_smul]; simp only [Matrix.mul_assoc]

private lemma eventually_posDef_add_smul {ι : Type*} [Finite ι]
    {S dS : Matrix ι ι ℝ} (hS : S.PosDef) (hdS : dS.IsSymm) :
    ∀ᶠ ε : ℝ in 𝓝 0, (S + ε • dS).PosDef := by
  let _ := Fintype.ofFinite ι
  classical
  let W : Matrix ι ι ℝ := (CFC.sqrt S)⁻¹
  let M : Matrix ι ι ℝ := W * dS * W
  let B : ℝ := ∑ i : ι, ∑ j : ι, |M i j|
  have hM_symm : M.IsSymm := by
    dsimp only [M]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_inv_cfcSqrt S).eq,
      hdS.eq, Matrix.mul_assoc]
  have hball : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), |ε| * B < 1 :=
    (continuous_abs.mul continuous_const).continuousAt.eventually (Iio_mem_nhds (by simp))
  filter_upwards [hball] with ε hε
  have h1M_herm : (1 + ε • M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.isSymm_one.add (hM_symm.smul ε)).eq
  have h1M_pd : (1 + ε • M).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos h1M_herm fun x hx ↦ ?_
    have hx_pos : 0 < x ⬝ᵥ x := by
      have hne : WithLp.toLp 2 x ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct] using
        real_inner_self_pos.mpr hne
    have hquad_bound : |x ⬝ᵥ (M.mulVec x)| ≤ B * (x ⬝ᵥ x) := by
      have hexp : x ⬝ᵥ (M.mulVec x) = ∑ i : ι, ∑ j : ι, M i j * (x i * x j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp]
      calc |∑ i : ι, ∑ j : ι, M i j * (x i * x j)|
        _ ≤ ∑ i : ι, |∑ j : ι, M i j * (x i * x j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : ι, ∑ j : ι, |M i j * (x i * x j)| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : ι, ∑ j : ι, |M i j| * (x ⬝ᵥ x) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hi : (x i) ^ 2 ≤ x ⬝ᵥ x := by
              simpa only [dotProduct, sq] using
                Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (x k)) (Finset.mem_univ i)
            have hj : (x j) ^ 2 ≤ x ⬝ᵥ x := by
              simpa only [dotProduct, sq] using
                Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (x k)) (Finset.mem_univ j)
            have hab : 2 * |x i * x j| ≤ (x i) ^ 2 + (x j) ^ 2 := by
              have hsq : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
              rw [abs_mul]; nlinarith [sq_abs (x i), sq_abs (x j)]
            linarith
        _ = B * (x ⬝ᵥ x) := by simp only [B, Finset.sum_mul]
    have hsplit : star x ⬝ᵥ ((1 + ε • M).mulVec x) = x ⬝ᵥ x + ε * (x ⬝ᵥ (M.mulVec x)) := by
      simp only [star_trivial, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hsplit]
    have hneg_le : -(|ε| * (B * (x ⬝ᵥ x))) ≤ ε * (x ⬝ᵥ (M.mulVec x)) :=
      (neg_le_neg (mul_le_mul_of_nonneg_left hquad_bound (abs_nonneg ε))).trans
        (by rw [← abs_mul]; exact neg_abs_le _)
    have hpos_factor : 0 < 1 - |ε| * B := sub_pos.mpr hε
    nlinarith
  have hC_unit : IsUnit (CFC.sqrt S) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_cfcSqrt_pos hS).ne')
  have hC_star : star (CFC.sqrt S) = CFC.sqrt S := by
    rw [Matrix.star_eq_conjTranspose]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hconj : CFC.sqrt S * (1 + ε • M) * star (CFC.sqrt S) = S + ε • dS := by
    rw [hC_star, Matrix.mul_add, Matrix.add_mul, mul_one,
      CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg, Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    dsimp only [M, W]
    calc CFC.sqrt S * ((CFC.sqrt S)⁻¹ * dS * (CFC.sqrt S)⁻¹) * CFC.sqrt S
      _ = (CFC.sqrt S * (CFC.sqrt S)⁻¹) * dS * ((CFC.sqrt S)⁻¹ * CFC.sqrt S) := by
          simp [Matrix.mul_assoc]
      _ = dS := by rw [cfcSqrt_mul_inv hS, inv_cfcSqrt_mul hS, one_mul, mul_one]
  rw [← hconj]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hC_unit).mpr h1M_pd

end PrivateHelpers

/-! ### Symmetrized KL divergence `D_{sKL}` and second-order Fisher metric limit -/

section SymmetrizedKL

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetrized Kullback–Leibler divergence `D_{sKL}(θ, θ')` between multivariate normal parameter
pairs `θ = (μ, Σ)` and `θ' = (μ', Σ')`:
`D_{sKL}((μ, Σ), (μ', Σ')) =`
`(1 / 4) (tr(Σ'⁻¹ Σ + Σ⁻¹ Σ' - 2 I) + ⟪μ' - μ, (Σ⁻¹ + Σ'⁻¹)(μ' - μ)⟫)`. -/
def mvnSymKL (θ θ' : EuclideanSpace ℝ ι × Matrix ι ι ℝ) : ℝ :=
  (1 / 4 : ℝ) * ((θ'.2⁻¹ * θ.2 + θ.2⁻¹ * θ'.2 - (2 : ℝ) • 1).trace +
    ⟪θ'.1 - θ.1, (θ.2⁻¹ + θ'.2⁻¹).toEuclideanLin (θ'.1 - θ.1)⟫)

/-- Defining formula for `mvnSymKL`. -/
theorem mvnSymKL_def (θ θ' : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnSymKL θ θ' =
      (1 / 4 : ℝ) * ((θ'.2⁻¹ * θ.2 + θ.2⁻¹ * θ'.2 - (2 : ℝ) • 1).trace +
        ⟪θ'.1 - θ.1, (θ.2⁻¹ + θ'.2⁻¹).toEuclideanLin (θ'.1 - θ.1)⟫) := by rfl

/-- Exact symmetry `mvnSymKL θ θ' = mvnSymKL θ' θ`. -/
theorem mvnSymKL_comm (θ θ' : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnSymKL θ θ' = mvnSymKL θ' θ := by
  have htr : θ'.2⁻¹ * θ.2 + θ.2⁻¹ * θ'.2 - (2 : ℝ) • 1 =
      θ.2⁻¹ * θ'.2 + θ'.2⁻¹ * θ.2 - (2 : ℝ) • 1 := by
    rw [add_comm (θ'.2⁻¹ * θ.2)]
  have hquad : ⟪θ'.1 - θ.1, (θ.2⁻¹ + θ'.2⁻¹).toEuclideanLin (θ'.1 - θ.1)⟫ =
      ⟪θ.1 - θ'.1, (θ'.2⁻¹ + θ.2⁻¹).toEuclideanLin (θ.1 - θ'.1)⟫ := by
    have hneg : θ'.1 - θ.1 = -(θ.1 - θ'.1) := by abel
    rw [hneg, add_comm θ.2⁻¹ θ'.2⁻¹, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [mvnSymKL_def, mvnSymKL_def, htr, hquad]

/-- Vanishing of `mvnSymKL (μ, S) (μ, S)` for any invertible covariance matrix `S`. -/
theorem mvnSymKL_self_of_isUnit (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : IsUnit S) :
    mvnSymKL (μ, S) (μ, S) = 0 := by
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hzero_mat : S⁻¹ * S + S⁻¹ * S - (2 : ℝ) • 1 = 0 := by
    rw [Matrix.nonsing_inv_mul S hSdet]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.zero_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [mvnSymKL_def, hzero_mat, Matrix.trace_zero, sub_self, map_zero, inner_zero_left,
    add_zero, mul_zero]

/-- Vanishing of `mvnSymKL (μ, S) (μ, S)` for any positive-definite covariance matrix `S`. -/
@[simp, grind =]
theorem mvnSymKL_self (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    mvnSymKL (μ, S) (μ, S) = 0 :=
  mvnSymKL_self_of_isUnit μ (isUnit_of_posDef hS)

/-- Exact identification of `mvnSymKL (μ₀, S₀) (μ₁, S₁)` as one-half of the real-valued Jeffreys
divergence `InformationTheory.jeffreysDiv` between `multivariateGaussian μ₀ S₀` and
`multivariateGaussian μ₁ S₁`. -/
theorem mvnSymKL_eq_half_toReal_jeffreysDiv (μ₀ μ₁ : EuclideanSpace ℝ ι)
    {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    mvnSymKL (μ₀, S₀) (μ₁, S₁) =
      (1 / 2 : ℝ) *
        (InformationTheory.jeffreysDiv (multivariateGaussian μ₀ S₀)
          (multivariateGaussian μ₁ S₁)).toReal := by
  rw [mvnSymKL_def, InformationTheory.toReal_jeffreysDiv_multivariateGaussian μ₀ μ₁ hS₀ hS₁,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  ring

/-- Nonnegativity of `mvnSymKL (μ₀, S₀) (μ₁, S₁)` for positive-definite covariance matrices. -/
theorem mvnSymKL_nonneg (μ₀ μ₁ : EuclideanSpace ℝ ι) {S₀ S₁ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    0 ≤ mvnSymKL (μ₀, S₀) (μ₁, S₁) := by
  rw [mvnSymKL_eq_half_toReal_jeffreysDiv μ₀ μ₁ hS₀ hS₁]
  exact mul_nonneg (by norm_num) ENNReal.toReal_nonneg

/-- Faithfulness of `mvnSymKL`: for positive-definite covariances `S₀` and `S₁`,
`mvnSymKL (μ₀, S₀) (μ₁, S₁) = 0` if and only if `(μ₀, S₀) = (μ₁, S₁)`. -/
theorem mvnSymKL_eq_zero_iff (μ₀ μ₁ : EuclideanSpace ℝ ι) {S₀ S₁ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    mvnSymKL (μ₀, S₀) (μ₁, S₁) = 0 ↔ (μ₀, S₀) = (μ₁, S₁) := by
  constructor
  · intro h
    rw [mvnSymKL_eq_half_toReal_jeffreysDiv μ₀ μ₁ hS₀ hS₁] at h
    have htoReal : (InformationTheory.jeffreysDiv (multivariateGaussian μ₀ S₀)
        (multivariateGaussian μ₁ S₁)).toReal = 0 := by linarith
    have hjeff : InformationTheory.jeffreysDiv (multivariateGaussian μ₀ S₀)
        (multivariateGaussian μ₁ S₁) = 0 := by
      rw [← ENNReal.ofReal_toReal
          (InformationTheory.jeffreysDiv_multivariateGaussian_ne_top hS₀ hS₁),
        htoReal, ENNReal.ofReal_zero]
    have hmeas : multivariateGaussian μ₀ S₀ = multivariateGaussian μ₁ S₁ :=
      InformationTheory.jeffreysDiv_eq_zero_iff.mp hjeff
    have hmean : μ₀ = μ₁ := by
      have hm := congrArg (fun P : Measure (EuclideanSpace ℝ ι) ↦ ∫ x, x ∂P) hmeas
      simpa only [integral_id_multivariateGaussian] using hm
    have hcov : S₀ = S₁ := by
      have hc := congrArg TauCeti.covMatrix hmeas
      simpa only [TauCeti.Probability.covMatrix_multivariateGaussian _ hS₀.posSemidef,
        TauCeti.Probability.covMatrix_multivariateGaussian _ hS₁.posSemidef] using hc
    exact Prod.ext hmean hcov
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact mvnSymKL_self μ₀ hS₀

/-- Invariance of `mvnSymKL` under invertible affine parameter transformations `mvnAffineParam`.
-/
theorem mvnSymKL_affineParam {P : Matrix ι ι ℝ} (hP : IsUnit P) (r : EuclideanSpace ℝ ι)
    {θ θ' : EuclideanSpace ℝ ι × Matrix ι ι ℝ} (hS₀ : IsUnit θ.2) (hS₁ : IsUnit θ'.2) :
    mvnSymKL (mvnAffineParam P r θ) (mvnAffineParam P r θ') = mvnSymKL θ θ' := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPtdet : IsUnit Pᵀ.det := by simpa only [Matrix.det_transpose] using hPdet
  have hinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul _ hPdet
  have hPtinv : Pᵀ * (Pᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hPtdet
  have hinv_conj : ∀ {A : Matrix ι ι ℝ}, IsUnit A → (P * A * Pᵀ)⁻¹ = (Pᵀ)⁻¹ * A⁻¹ * P⁻¹ :=
    fun _ ↦ by rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hprod_conj : ∀ {A B : Matrix ι ι ℝ}, IsUnit A →
      (P * A * Pᵀ)⁻¹ * (P * B * Pᵀ) = (Pᵀ)⁻¹ * (A⁻¹ * B) * Pᵀ := by
    intro A B hA
    rw [hinv_conj hA]
    calc (Pᵀ)⁻¹ * A⁻¹ * P⁻¹ * (P * B * Pᵀ)
      _ = (Pᵀ)⁻¹ * (A⁻¹ * ((P⁻¹ * P) * B)) * Pᵀ := by simp [Matrix.mul_assoc]
      _ = (Pᵀ)⁻¹ * (A⁻¹ * B) * Pᵀ := by rw [hinvP, one_mul]
  have htr_conj : ∀ {A B : Matrix ι ι ℝ}, IsUnit A →
      ((P * A * Pᵀ)⁻¹ * (P * B * Pᵀ)).trace = (A⁻¹ * B).trace := by
    intro A B hA
    rw [hprod_conj hA, Matrix.trace_mul_comm ((Pᵀ)⁻¹ * (A⁻¹ * B)) Pᵀ, ← Matrix.mul_assoc,
      hPtinv, one_mul]
  have hsub_mean : (mvnAffineParam P r θ').1 - (mvnAffineParam P r θ).1 =
      P.toEuclideanLin (θ'.1 - θ.1) := by
    simp only [mvnAffineParam_fst, map_sub]; abel
  have hsum_inv : (P * θ.2 * Pᵀ)⁻¹ + (P * θ'.2 * Pᵀ)⁻¹ =
      (Pᵀ)⁻¹ * (θ.2⁻¹ + θ'.2⁻¹) * P⁻¹ := by
    rw [hinv_conj hS₀, hinv_conj hS₁]; simp only [Matrix.add_mul, Matrix.mul_add]
  have hquad : ⟪(mvnAffineParam P r θ').1 - (mvnAffineParam P r θ).1,
        ((P * θ.2 * Pᵀ)⁻¹ + (P * θ'.2 * Pᵀ)⁻¹).toEuclideanLin
          ((mvnAffineParam P r θ').1 - (mvnAffineParam P r θ).1)⟫ =
      ⟪θ'.1 - θ.1, (θ.2⁻¹ + θ'.2⁻¹).toEuclideanLin (θ'.1 - θ.1)⟫ := by
    rw [hsub_mean, hsum_inv, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    have hmat : Pᵀ * (((Pᵀ)⁻¹ * (θ.2⁻¹ + θ'.2⁻¹) * P⁻¹) * P) = θ.2⁻¹ + θ'.2⁻¹ := by
      calc Pᵀ * (((Pᵀ)⁻¹ * (θ.2⁻¹ + θ'.2⁻¹) * P⁻¹) * P)
        _ = (Pᵀ * (Pᵀ)⁻¹) * (θ.2⁻¹ + θ'.2⁻¹) * (P⁻¹ * P) := by simp [Matrix.mul_assoc]
        _ = θ.2⁻¹ + θ'.2⁻¹ := by rw [hPtinv, hinvP, one_mul, mul_one]
    rw [hmat]
  rw [mvnSymKL_def, mvnSymKL_def, mvnAffineParam_snd, mvnAffineParam_snd, Matrix.trace_sub,
    Matrix.trace_add, htr_conj hS₁, htr_conj hS₀, Matrix.trace_sub, Matrix.trace_add, hquad]

/-- Positive-definite specialization of `mvnSymKL_affineParam`. -/
theorem mvnSymKL_affineParam_of_posDef {P : Matrix ι ι ℝ} (hP : IsUnit P) (r : EuclideanSpace ℝ ι)
    {θ θ' : EuclideanSpace ℝ ι × Matrix ι ι ℝ} (hS₀ : θ.2.PosDef) (hS₁ : θ'.2.PosDef) :
    mvnSymKL (mvnAffineParam P r θ) (mvnAffineParam P r θ') = mvnSymKL θ θ' :=
  mvnSymKL_affineParam hP r (isUnit_of_posDef hS₀) (isUnit_of_posDef hS₁)

/-- Invariance of `mvnSymKL` under origin whitening `mvnOriginTarget`:
`mvnSymKL (0, 1) (mvnOriginTarget μ₀ S₀ R μ₁ S₁) = mvnSymKL (μ₀, S₀) (μ₁, S₁)`. -/
theorem mvnSymKL_mvnOriginTarget (μ₀ : EuclideanSpace ℝ ι) {S₀ R : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hR : R ∈ Matrix.orthogonalGroup ι ℝ) (μ₁ : EuclideanSpace ℝ ι)
    {S₁ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) :
    mvnSymKL (0, 1) (mvnOriginTarget μ₀ S₀ R μ₁ S₁) = mvnSymKL (μ₀, S₀) (μ₁, S₁) := by
  have hP := isUnit_mvnOriginMatrix hS₀ hR
  have h1 : mvnAffineParam (mvnOriginMatrix S₀ R) μ₀ (0, 1) = (μ₀, S₀) :=
    mvnAffineParam_mvnOriginMatrix_origin μ₀ hS₀ hR
  have h2 : mvnAffineParam (mvnOriginMatrix S₀ R) μ₀ (mvnOriginTarget μ₀ S₀ R μ₁ S₁) = (μ₁, S₁) :=
    mvnAffineParam_mvnOriginMatrix_target μ₀ hS₀ hR μ₁ S₁
  have hpos_t : (mvnOriginTarget μ₀ S₀ R μ₁ S₁).2.PosDef :=
    posDef_mvnOriginTarget_snd μ₀ hS₀ hR μ₁ hS₁
  have hinv := mvnSymKL_affineParam_of_posDef hP μ₀
    (θ := ((0 : EuclideanSpace ℝ ι), (1 : Matrix ι ι ℝ))) Matrix.PosDef.one hpos_t
  rw [h1, h2] at hinv
  exact hinv.symm

/-- Second-order local Fisher metric expansion of `mvnSymKL`: for any positive-definite covariance
`S`, tangent matrix `dS`, and mean vectors `μ, dμ`,
`lim_{ε → 0} mvnSymKL (μ, S) (μ + ε • dμ, S + ε • dS) / ε ^ 2 =`
`(1 / 2) * mvnFisherNormSq S (dμ, dS)`. -/
theorem tendsto_mvnSymKL_div_sq (μ dμ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (dS : Matrix ι ι ℝ) :
    Filter.Tendsto
      (fun ε : ℝ ↦ mvnSymKL (μ, S) (μ + ε • dμ, S + ε • dS) / ε ^ 2)
      (𝓝[≠] 0)
      (𝓝 ((1 / 2 : ℝ) * mvnFisherNormSq S (dμ, dS))) := by
  let S_ε : ℝ → Matrix ι ι ℝ := fun ε ↦ S + ε • dS
  have hS_unit : IsUnit S := isUnit_of_posDef hS
  have hdet_cont : Continuous (fun ε : ℝ ↦ (S_ε ε).det) :=
    continuous_det_family fun r c ↦ by
      simp only [S_ε, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
  have hev_det_pos : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), 0 < (S_ε ε).det :=
    hdet_cont.continuousAt.eventually (Ioi_mem_nhds (by simpa [S_ε] using hS.det_pos))
  have hev_det_ne : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), (S_ε ε).det ≠ 0 := by
    filter_upwards [hev_det_pos] with ε hε using hε.ne'
  have hinv_entry : ∀ i j : ι,
      Filter.Tendsto (fun ε : ℝ ↦ (S_ε ε)⁻¹ i j) (𝓝 0) (𝓝 (S⁻¹ i j)) := by
    intro i j
    have hadj : Continuous (fun ε : ℝ ↦ (S_ε ε).adjugate i j) := by
      simp_rw [Matrix.adjugate_apply]
      refine continuous_det_family fun r c ↦ ?_
      by_cases hr : r = j
      · subst hr; simp only [Matrix.updateRow_self]; exact continuous_const
      · simp only [Matrix.updateRow_ne hr, S_ε, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        fun_prop
    have hdet0 : (S_ε 0).det ≠ 0 := by simpa [S_ε] using hS.det_pos.ne'
    have hrat_cont : ContinuousAt (fun ε : ℝ ↦ ((S_ε ε).det)⁻¹ * (S_ε ε).adjugate i j) 0 :=
      (hdet_cont.continuousAt.inv₀ hdet0).mul hadj.continuousAt
    have hrat_val : ((S_ε 0).det)⁻¹ * (S_ε 0).adjugate i j = S⁻¹ i j := by
      have h0 : S_ε 0 = S := by simp [S_ε]
      rw [h0]
      simp [Matrix.inv_def, Ring.inverse_of_isUnit (isUnit_iff_ne_zero.mpr hS.det_pos.ne')]
    rw [← hrat_val]
    refine hrat_cont.tendsto.congr' ?_
    filter_upwards [hev_det_ne] with ε hε
    simp [Matrix.inv_def, Ring.inverse_of_isUnit (isUnit_iff_ne_zero.mpr hε)]
  have htr_tendsto : Filter.Tendsto
      (fun ε : ℝ ↦ ((S_ε ε)⁻¹ * dS * S⁻¹ * dS).trace) (𝓝 0)
      (𝓝 ((S⁻¹ * dS * S⁻¹ * dS).trace)) := by
    have hexp : ∀ M : Matrix ι ι ℝ, (M * dS * S⁻¹ * dS).trace =
        ∑ i : ι, ∑ l : ι, ∑ k : ι, ∑ j : ι, M i j * dS j k * S⁻¹ k l * dS l i := fun M ↦ by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    simp_rw [hexp]
    exact tendsto_finset_sum' _ fun i _ ↦ tendsto_finset_sum' _ fun l _ ↦
      tendsto_finset_sum' _ fun k _ ↦ tendsto_finset_sum' _ fun j _ ↦
        (((hinv_entry i j).mul_const _).mul_const _).mul_const _
  have hquad_tendsto : Filter.Tendsto
      (fun ε : ℝ ↦ ⟪dμ, (S⁻¹ + (S_ε ε)⁻¹).toEuclideanLin dμ⟫) (𝓝 0)
      (𝓝 (2 * ⟪dμ, S⁻¹.toEuclideanLin dμ⟫)) := by
    have hexp : ∀ ε : ℝ, ⟪dμ, (S⁻¹ + (S_ε ε)⁻¹).toEuclideanLin dμ⟫ =
        ∑ i : ι, ∑ j : ι, dμ i * (S⁻¹ i j + (S_ε ε)⁻¹ i j) * dμ j := fun ε ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Matrix.add_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hlim : 2 * ⟪dμ, S⁻¹.toEuclideanLin dμ⟫ =
        ∑ i : ι, ∑ j : ι, dμ i * (S⁻¹ i j + S⁻¹ i j) * dμ j := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]; rw [hlim]
    exact tendsto_finset_sum' _ fun i _ ↦ tendsto_finset_sum' _ fun j _ ↦
      (tendsto_const_nhds.mul (tendsto_const_nhds.add (hinv_entry i j))).mul_const _
  have hlim_eq : (1 / 4 : ℝ) *
      ((S⁻¹ * dS * S⁻¹ * dS).trace + 2 * ⟪dμ, S⁻¹.toEuclideanLin dμ⟫) =
      (1 / 2 : ℝ) * mvnFisherNormSq S (dμ, dS) := by
    rw [mvnFisherNormSq_def, mvnFisherInner_def]; ring
  have hmain_tendsto : Filter.Tendsto
      (fun ε : ℝ ↦ (1 / 4 : ℝ) * (((S_ε ε)⁻¹ * dS * S⁻¹ * dS).trace +
        ⟪dμ, (S⁻¹ + (S_ε ε)⁻¹).toEuclideanLin dμ⟫))
      (𝓝[≠] 0) (𝓝 ((1 / 2 : ℝ) * mvnFisherNormSq S (dμ, dS))) := by
    rw [← hlim_eq]
    exact ((htr_tendsto.add hquad_tendsto).const_mul (1 / 4 : ℝ)).mono_left nhdsWithin_le_nhds
  refine hmain_tendsto.congr' ?_
  filter_upwards [hev_det_ne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hdet hε0
  have hSε_unit : IsUnit (S_ε ε) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hcov_id := symKL_cov_perturbation_identity hS_unit hSε_unit
  have hsub : (μ + ε • dμ) - μ = ε • dμ := by abel
  have hquad_id : ⟪(μ + ε • dμ) - μ, (S⁻¹ + (S_ε ε)⁻¹).toEuclideanLin ((μ + ε • dμ) - μ)⟫ =
      ε ^ 2 * ⟪dμ, (S⁻¹ + (S_ε ε)⁻¹).toEuclideanLin dμ⟫ := by
    rw [hsub, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, sq, mul_assoc]
  have hε_ne : ε ≠ 0 := hε0
  rw [mvnSymKL_def]; dsimp only [S_ε] at hcov_id hquad_id ⊢
  rw [hcov_id, Matrix.trace_smul, smul_eq_mul, hquad_id]
  field_simp [hε_ne]

/-- Second-order local Fisher metric expansion of real-valued `InformationTheory.jeffreysDiv`
along Gaussian perturbations `(μ + ε • dμ, S + ε • dS)`. -/
theorem tendsto_toReal_jeffreysDiv_div_sq (μ dμ : EuclideanSpace ℝ ι) {S dS : Matrix ι ι ℝ}
    (hS : S.PosDef) (hdS : dS.IsSymm) :
    Filter.Tendsto
      (fun ε : ℝ ↦
        (InformationTheory.jeffreysDiv (multivariateGaussian μ S)
          (multivariateGaussian (μ + ε • dμ) (S + ε • dS))).toReal / ε ^ 2)
      (𝓝[≠] 0)
      (𝓝 (mvnFisherNormSq S (dμ, dS))) := by
  have h1 := (tendsto_mvnSymKL_div_sq μ dμ hS dS).const_mul (2 : ℝ)
  have hlim : (2 : ℝ) * ((1 / 2 : ℝ) * mvnFisherNormSq S (dμ, dS)) =
      mvnFisherNormSq S (dμ, dS) := by ring
  rw [hlim] at h1
  refine h1.congr' ?_
  filter_upwards [(eventually_posDef_add_smul hS hdS).filter_mono nhdsWithin_le_nhds] with ε hSε
  rw [mvnSymKL_eq_half_toReal_jeffreysDiv μ (μ + ε • dμ) hS hSε]; ring

end SymmetrizedKL

end Papers.arxiv_2306_01278

end
