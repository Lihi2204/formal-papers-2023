module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Kalarickal, David Rotunno, Salil
   Singh, and Tomasz Tkocz, "Convexity properties of sections of 1-symmetric bodies and
   Rademacher sums", arXiv:2312.13922 (v3), https://arxiv.org/abs/2312.13922 (published in
   Proc. Amer. Math. Soc. Ser. B 12 (2025), 187-196). Original paper copyright (c) 2023-2024
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or licensors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2312_13922.RademacherLogConvex

import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Vector-Valued Extension to Real Inner Product and Separable Hilbert Spaces

Formalization of Section 3.3 (`cor:hilbert`, Corollary 7) of Joseph Kalarickal, David Rotunno,
Salil Singh, and Tomasz Tkocz, *"Convexity properties of sections of 1-symmetric bodies and
Rademacher sums"* (`arXiv:2312.13922v3`), proved under standard Lean axioms.

The corollary extends Theorem 3 (`thm:radem-log-convex-p`) from scalar coefficients to vectors
`v₁, …, vₙ` in an arbitrary real inner product space `H` (in particular, any separable real
Hilbert space, without finite-dimensionality assumptions) via the finite-dimensional Gaussian
embedding on `span ℝ (Set.range v)` and the integral superposition property of multiplicative
log-convexity.

## Main declarations

* `Papers.arxiv_2312_13922.isMultLogConvex_expect_norm_sum_exp_mul_units`,
  `Papers.arxiv_2312_13922.expect_norm_sum_exp_mul_units_pos`,
  `Papers.arxiv_2312_13922.convexOn_log_expect_norm_sum_exp_mul_units`: finite sign-cube forms of
  Corollary 7 for any real inner product space `H`.
* `Papers.arxiv_2312_13922.integral_norm_sum_exp_mul_rademacher_eq`,
  `Papers.arxiv_2312_13922.isMultLogConvex_integral_norm_sum_exp_mul_rademacher`,
  `Papers.arxiv_2312_13922.convexOn_log_integral_norm_sum_exp_mul_rademacher`: general
  probability-space form of Corollary 7 (`cor:hilbert`), valid for every real inner product space
  `H` (including infinite-dimensional separable real Hilbert spaces).
* `Papers.arxiv_2312_13922.hilbertExtension_separable_lp2_witness`: non-vacuity witness on the
  infinite-dimensional separable real Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2312.13922v3`):
* Section 3.3 (`cor:hilbert`, lines 315–332):
  `Papers.arxiv_2312_13922.isMultLogConvex_expect_norm_sum_exp_mul_units`,
  `Papers.arxiv_2312_13922.convexOn_log_expect_norm_sum_exp_mul_units`,
  `Papers.arxiv_2312_13922.convexOn_log_integral_norm_sum_exp_mul_rademacher`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2312_13922

section GaussianEmbedding

private lemma integrable_abs_rpow_gaussianReal {p : ℝ} (hp : 0 < p) :
    Integrable (fun z : ℝ ↦ |z| ^ p) (gaussianReal 0 1) := by
  have hmem :=
    (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (ENNReal.ofReal p)
      ENNReal.ofReal_ne_top).norm_rpow (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
  rw [memLp_one_iff_integrable] at hmem
  simpa only [id_eq, Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using hmem

private lemma integral_abs_rpow_gaussianReal_pos {p : ℝ} (hp : 0 < p) :
    0 < ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1 := by
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (Ne.symm fun h0 ↦ ?_)
  have hae : (fun z : ℝ ↦ |z| ^ p) =ᵐ[gaussianReal 0 1] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      (integrable_abs_rpow_gaussianReal hp)).1 h0
  have hzero : ∀ᵐ z : ℝ ∂gaussianReal 0 1, z = 0 := hae.mono fun z hz ↦ by
    simpa [hp.ne'] using hz
  have hcompl : gaussianReal 0 1 ({0} : Set ℝ)ᶜ = 0 := ae_iff.1 hzero
  have hnull : gaussianReal 0 1 ({0} : Set ℝ) = 0 :=
    (nullSingletonClass_gaussianReal one_ne_zero).measure_singleton 0
  have huniv : gaussianReal 0 1 Set.univ = 0 := by
    rw [← measure_add_measure_compl (measurableSet_singleton (0 : ℝ)), hnull, hcompl, add_zero]
  exact one_ne_zero ((measure_univ (μ := gaussianReal 0 1)).symm.trans huniv)

private lemma integral_abs_inner_rpow_stdGaussian (d : ℕ) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ g : EuclideanSpace ℝ (Fin d), |⟪x, g⟫_ℝ| ^ p ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      (∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1) * ‖x‖ ^ p := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ x
  have hmap1 :
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map L =
        gaussianReal 0 (‖x‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm]
  have hmap2 :
      (gaussianReal (0 : ℝ) 1).map (fun z : ℝ ↦ ‖x‖ * z) =
        gaussianReal 0 (‖x‖ ^ 2).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [Real.coe_toNNReal']
  have hmeas_pow : AEStronglyMeasurable (fun y : ℝ ↦ |y| ^ p)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map L) :=
    (continuous_abs.measurable.pow_const p).aestronglyMeasurable
  have hmeas_pow2 : AEStronglyMeasurable (fun y : ℝ ↦ |y| ^ p)
      ((gaussianReal (0 : ℝ) 1).map (fun z : ℝ ↦ ‖x‖ * z)) :=
    (continuous_abs.measurable.pow_const p).aestronglyMeasurable
  calc ∫ g : EuclideanSpace ℝ (Fin d), |⟪x, g⟫_ℝ| ^ p ∂stdGaussian (EuclideanSpace ℝ (Fin d))
      = ∫ g : EuclideanSpace ℝ (Fin d), |L g| ^ p ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
          simp [L, innerSL_apply_apply]
    _ = ∫ y : ℝ, |y| ^ p ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).map L) := by
          rw [integral_map L.continuous.measurable.aemeasurable hmeas_pow]
    _ = ∫ y : ℝ, |y| ^ p ∂((gaussianReal (0 : ℝ) 1).map (fun z : ℝ ↦ ‖x‖ * z)) := by
          rw [hmap1, hmap2]
    _ = ∫ z : ℝ, |‖x‖ * z| ^ p ∂gaussianReal (0 : ℝ) 1 := by
          rw [integral_map (by fun_prop) hmeas_pow2]
    _ = ∫ z : ℝ, ‖x‖ ^ p * |z| ^ p ∂gaussianReal (0 : ℝ) 1 := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (norm_nonneg x), Real.mul_rpow (norm_nonneg x) (abs_nonneg z)]
    _ = ‖x‖ ^ p * ∫ z : ℝ, |z| ^ p ∂gaussianReal (0 : ℝ) 1 := integral_const_mul _ _
    _ = (∫ z : ℝ, |z| ^ p ∂gaussianReal (0 : ℝ) 1) * ‖x‖ ^ p := mul_comm _ _

private lemma isMultLogConvex_expect_norm_sum_exp_mul_units_of_finite
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (v : Fin n → E) :
    IsMultLogConvex (fun t : Fin n → ℝ ↦
      𝔼 σ : Fin n → ℤˣ, ‖∑ j, Real.exp (t j) • (((σ j : ℤ) : ℝ) • v j)‖ ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let d : ℕ := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  let w : Fin n → EuclideanSpace ℝ (Fin d) := fun j ↦ b.repr (v j)
  let c : ℝ := ∫ z : ℝ, |z| ^ p ∂gaussianReal (0 : ℝ) 1
  have hc_pos : 0 < c := integral_abs_rpow_gaussianReal_pos hp0
  have hint_sigma : ∀ (t : Fin n → ℝ) (σ : Fin n → ℤˣ),
      Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
        |∑ j, Real.exp (t j) * ⟪w j, g⟫_ℝ * ((σ j : ℤ) : ℝ)| ^ p)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun t σ ↦ by
    let x : EuclideanSpace ℝ (Fin d) :=
      ∑ j, (Real.exp (t j) * ((σ j : ℤ) : ℝ)) • w j
    have hmem := (IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin d)))
      (innerSL ℝ x) (ENNReal.ofReal p) ENNReal.ofReal_ne_top).norm_rpow
      (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    rw [memLp_one_iff_integrable] at hmem
    have heq :
        (fun g : EuclideanSpace ℝ (Fin d) ↦ ‖innerSL ℝ x g‖ ^ (ENNReal.ofReal p).toReal) =
          fun g ↦ |∑ j, Real.exp (t j) * ⟪w j, g⟫_ℝ * ((σ j : ℤ) : ℝ)| ^ p := by
      ext g
      rw [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le, innerSL_apply_apply]
      congr 2
      simp only [x, sum_inner, real_inner_smul_left]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    exact heq ▸ hmem
  have hmoment : ∀ t : Fin n → ℝ,
      𝔼 σ : Fin n → ℤˣ, ‖∑ j, Real.exp (t j) • (((σ j : ℤ) : ℝ) • v j)‖ ^ p =
        c⁻¹ * ∫ g : EuclideanSpace ℝ (Fin d),
          (𝔼 σ : Fin n → ℤˣ,
            |∑ j, Real.exp (t j) * ⟪w j, g⟫_ℝ * ((σ j : ℤ) : ℝ)| ^ p)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := fun t ↦ by
    have heach : ∀ σ : Fin n → ℤˣ,
        c * ‖∑ j, Real.exp (t j) • (((σ j : ℤ) : ℝ) • v j)‖ ^ p =
          ∫ g : EuclideanSpace ℝ (Fin d),
            |∑ j, Real.exp (t j) * ⟪w j, g⟫_ℝ * ((σ j : ℤ) : ℝ)| ^ p
            ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := fun σ ↦ by
      let x : EuclideanSpace ℝ (Fin d) :=
        ∑ j, (Real.exp (t j) * ((σ j : ℤ) : ℝ)) • w j
      have hnorm : ‖∑ j, Real.exp (t j) • (((σ j : ℤ) : ℝ) • v j)‖ = ‖x‖ := by
        calc ‖∑ j, Real.exp (t j) • (((σ j : ℤ) : ℝ) • v j)‖
            = ‖b.repr (∑ j, Real.exp (t j) • (((σ j : ℤ) : ℝ) • v j))‖ :=
              (b.repr.norm_map _).symm
          _ = ‖x‖ := by
              congr 1
              simp only [x, w, map_sum, map_smul, smul_smul]
      rw [hnorm, ← integral_abs_inner_rpow_stdGaussian d p x]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
      dsimp only
      congr 2
      simp only [x, sum_inner, real_inner_smul_left]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum :
        c * 𝔼 σ : Fin n → ℤˣ, ‖∑ j, Real.exp (t j) • (((σ j : ℤ) : ℝ) • v j)‖ ^ p =
          ∫ g : EuclideanSpace ℝ (Fin d),
            (𝔼 σ : Fin n → ℤˣ,
              |∑ j, Real.exp (t j) * ⟪w j, g⟫_ℝ * ((σ j : ℤ) : ℝ)| ^ p)
            ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
      calc c * 𝔼 σ : Fin n → ℤˣ, ‖∑ j, Real.exp (t j) • (((σ j : ℤ) : ℝ) • v j)‖ ^ p
          = 𝔼 σ : Fin n → ℤˣ, c * ‖∑ j, Real.exp (t j) • (((σ j : ℤ) : ℝ) • v j)‖ ^ p := by
            rw [Finset.mul_expect]
        _ = 𝔼 σ : Fin n → ℤˣ,
              ∫ g : EuclideanSpace ℝ (Fin d),
                |∑ j, Real.exp (t j) * ⟪w j, g⟫_ℝ * ((σ j : ℤ) : ℝ)| ^ p
                ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
            Finset.expect_congr rfl fun σ _ ↦ heach σ
        _ = ∫ g : EuclideanSpace ℝ (Fin d),
              (𝔼 σ : Fin n → ℤˣ,
                |∑ j, Real.exp (t j) * ⟪w j, g⟫_ℝ * ((σ j : ℤ) : ℝ)| ^ p)
              ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
            simp_rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
            rw [integral_const_mul, integral_finsetSum Finset.univ fun σ _ ↦ hint_sigma t σ]
    exact eq_inv_mul_iff_mul_eq₀ hc_pos.ne' |>.2 hsum
  have heq_fn :
      (fun t : Fin n → ℝ ↦
        𝔼 σ : Fin n → ℤˣ, ‖∑ j, Real.exp (t j) • (((σ j : ℤ) : ℝ) • v j)‖ ^ p) =
        fun t ↦ c⁻¹ * ∫ g : EuclideanSpace ℝ (Fin d),
          (𝔼 σ : Fin n → ℤˣ,
            |∑ j, Real.exp (t j) * ⟪w j, g⟫_ℝ * ((σ j : ℤ) : ℝ)| ^ p)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    ext t; exact hmoment t
  rw [heq_fn]
  refine (IsMultLogConvex.integral (fun g ↦
    isMultLogConvex_expect_abs_sum_exp_mul_weights (fun j ↦ ⟪w j, g⟫_ℝ) hp) fun t ↦ ?_).const_mul
    (inv_nonneg.2 hc_pos.le)
  simp_rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  exact (integrable_finsetSum Finset.univ fun σ _ ↦ hint_sigma t σ).const_mul _

end GaussianEmbedding

section HilbertExtension

/-- **Corollary 7 (multiplicative sign-cube form)**: for any real inner product space `H`, `n : ℕ`,
`p ≥ 1`, and vectors `v : Fin n → H`, the function
`t ↦ 𝔼 σ : Fin n → ℤˣ, ‖∑ j, Real.exp (t j) • ((σ j : ℝ) • v j)‖ ^ p`
is multiplicatively log-convex on `Fin n → ℝ`. -/
theorem isMultLogConvex_expect_norm_sum_exp_mul_units {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (v : Fin n → H) :
    IsMultLogConvex (fun t : Fin n → ℝ ↦
      𝔼 σ : Fin n → ℤˣ, ‖∑ j, Real.exp (t j) • (((σ j : ℤ) : ℝ) • v j)‖ ^ p) := by
  let V : Submodule ℝ H := Submodule.span ℝ (Set.range v)
  have hVfin : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  let v' : Fin n → V := fun j ↦ ⟨v j, Submodule.subset_span (Set.mem_range_self j)⟩
  have heq :
      (fun t : Fin n → ℝ ↦
        𝔼 σ : Fin n → ℤˣ, ‖∑ j, Real.exp (t j) • (((σ j : ℤ) : ℝ) • v j)‖ ^ p) =
        fun t ↦ 𝔼 σ : Fin n → ℤˣ, ‖∑ j, Real.exp (t j) • (((σ j : ℤ) : ℝ) • v' j)‖ ^ p := by
    ext t
    refine Finset.expect_congr rfl fun σ _ ↦ ?_
    congr 1
    have hcoe :
        ((∑ j, Real.exp (t j) • (((σ j : ℤ) : ℝ) • v' j) : V) : H) =
          ∑ j, Real.exp (t j) • (((σ j : ℤ) : ℝ) • v j) := by
      simp [v']
    rw [← hcoe]
    rfl
  rw [heq]
  exact @isMultLogConvex_expect_norm_sum_exp_mul_units_of_finite V _ _ hVfin n p hp v'

/-- Strict positivity of `𝔼 σ : Fin n → ℤˣ, ‖∑ j, Real.exp (t j) • ((σ j : ℝ) • v j)‖ ^ p`
whenever at least one vector `v j` is nonzero. -/
theorem expect_norm_sum_exp_mul_units_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {p : ℝ} (v : Fin n → H)
    (hNz : ∃ j, v j ≠ 0) (t : Fin n → ℝ) :
    0 < 𝔼 σ : Fin n → ℤˣ, ‖∑ j, Real.exp (t j) • (((σ j : ℤ) : ℝ) • v j)‖ ^ p := by
  obtain ⟨j₀, hj₀⟩ := hNz
  let σ₀ : Fin n → ℤˣ := fun _ ↦ 1
  let τ : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) := Equiv.mulLeft (Pi.mulSingle j₀ (-1))
  let σ₁ : Fin n → ℤˣ := τ σ₀
  have hdiff :
      (∑ j, Real.exp (t j) • (((σ₀ j : ℤ) : ℝ) • v j)) -
        (∑ j, Real.exp (t j) • (((σ₁ j : ℤ) : ℝ) • v j)) =
        (2 * Real.exp (t j₀)) • v j₀ := by
    rw [← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hrest :
        ∑ j ∈ Finset.univ.erase j₀,
          (Real.exp (t j) • (((σ₀ j : ℤ) : ℝ) • v j) -
            Real.exp (t j) • (((σ₁ j : ℤ) : ℝ) • v j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
        simp [σ₀, σ₁, τ, hne]
    rw [hrest, add_zero]
    have h0 : σ₀ j₀ = 1 := rfl
    have h1 : σ₁ j₀ = -1 := by simp [σ₀, σ₁, τ]
    rw [h0, h1]
    simp only [Units.val_one, Int.cast_one, one_smul, Units.val_neg, Int.cast_neg, neg_one_smul,
      smul_neg, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  have hne :
      ∑ j, Real.exp (t j) • (((σ₀ j : ℤ) : ℝ) • v j) ≠ 0 ∨
        ∑ j, Real.exp (t j) • (((σ₁ j : ℤ) : ℝ) • v j) ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rw [hboth.1, hboth.2, sub_zero] at hdiff
    have hzero := smul_ne_zero (mul_ne_zero two_ne_zero (Real.exp_pos (t j₀)).ne') hj₀
    exact hzero hdiff.symm
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin n → ℤˣ,
      0 < ‖∑ j, Real.exp (t j) • (((σ j : ℤ) : ℝ) • v j)‖ ^ p := by
    rcases hne with h0 | h1
    · exact ⟨σ₀, Real.rpow_pos_of_pos (norm_pos_iff.2 h0) p⟩
    · exact ⟨σ₁, Real.rpow_pos_of_pos (norm_pos_iff.2 h1) p⟩
  rw [Fintype.expect_eq_sum_div_card]
  have hcard : (0 : ℝ) < Fintype.card (Fin n → ℤˣ) := Nat.cast_pos.2 Fintype.card_pos
  exact div_pos (lt_of_lt_of_le hσ (Finset.single_le_sum
    (f := fun ε : Fin n → ℤˣ ↦ ‖∑ j, Real.exp (t j) • (((ε j : ℤ) : ℝ) • v j)‖ ^ p)
    (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (Finset.mem_univ σ))) hcard

/-- **Corollary 7 (sign-cube form)**: for any real inner product space `H`, `n : ℕ`, `p ≥ 1`, and
vectors `v : Fin n → H`, the function
`t ↦ Real.log (𝔼 σ : Fin n → ℤˣ, ‖∑ j, Real.exp (t j) • ((σ j : ℝ) • v j)‖ ^ p)`
is convex on `Set.univ`. -/
theorem convexOn_log_expect_norm_sum_exp_mul_units {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (v : Fin n → H) :
    ConvexOn ℝ Set.univ (fun t : Fin n → ℝ ↦
      Real.log (𝔼 σ : Fin n → ℤˣ, ‖∑ j, Real.exp (t j) • (((σ j : ℤ) : ℝ) • v j)‖ ^ p)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmlc := isMultLogConvex_expect_norm_sum_exp_mul_units hp v
  refine hmlc.convexOn_log_of_pos_or_zero ?_
  by_cases hNz : ∃ j, v j ≠ 0
  · exact Or.inr (expect_norm_sum_exp_mul_units_pos v hNz)
  · push Not at hNz
    refine Or.inl fun t ↦ ?_
    simp [hNz, Real.zero_rpow hp0.ne']

/-- Identification of `∫ ω, ‖∑ j, (e^{t_j} ε_j(ω)) • v_j‖^p ∂P` for independent Rademacher random
variables `ε` with its finite sign-cube expectation. -/
theorem integral_norm_sum_exp_mul_rademacher_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
    {ε : Fin n → Ω → ℝ} (hIndep : iIndepFun ε P)
    (hRad : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P)
    (p : ℝ) (v : Fin n → H) (t : Fin n → ℝ) :
    ∫ ω, ‖∑ j, (Real.exp (t j) * ε j ω) • v j‖ ^ p ∂P =
      𝔼 σ : Fin n → ℤˣ, ‖∑ j, Real.exp (t j) • (((σ j : ℤ) : ℝ) • v j)‖ ^ p := by
  have hcont :
      Continuous (fun x : Fin n → ℝ ↦ ‖∑ j, (Real.exp (t j) * x j) • v j‖) := by
    fun_prop
  have hΦ : Measurable (fun x : Fin n → ℝ ↦ ‖∑ j, (Real.exp (t j) * x j) • v j‖ ^ p) :=
    hcont.measurable.pow_const p
  calc ∫ ω, ‖∑ j, (Real.exp (t j) * ε j ω) • v j‖ ^ p ∂P
      = 𝔼 σ : Fin n → ℤˣ, ‖∑ j, (Real.exp (t j) * ((σ j : ℤ) : ℝ)) • v j‖ ^ p :=
        integral_comp_rademacher_eq_expect hIndep hRad hΦ
    _ = 𝔼 σ : Fin n → ℤˣ, ‖∑ j, Real.exp (t j) • (((σ j : ℤ) : ℝ) • v j)‖ ^ p := by
        refine Finset.expect_congr rfl fun σ _ ↦ ?_
        simp only [smul_smul]

/-- **Corollary 7 (multiplicative probability-space form)**: for any real inner product space `H`,
`n : ℕ`, `p ≥ 1`, `v : Fin n → H`, and independent Rademacher random variables `ε : Fin n → Ω → ℝ`,
`t ↦ ∫ ω, ‖∑ j, (Real.exp (t j) * ε j ω) • v j‖ ^ p ∂P` is multiplicatively log-convex. -/
theorem isMultLogConvex_integral_norm_sum_exp_mul_rademacher {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {ε : Fin n → Ω → ℝ}
    (hIndep : iIndepFun ε P)
    (hRad : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P) (v : Fin n → H) :
    IsMultLogConvex (fun t : Fin n → ℝ ↦
      ∫ ω, ‖∑ j, (Real.exp (t j) * ε j ω) • v j‖ ^ p ∂P) := by
  have heq :
      (fun t : Fin n → ℝ ↦ ∫ ω, ‖∑ j, (Real.exp (t j) * ε j ω) • v j‖ ^ p ∂P) =
        fun t ↦ 𝔼 σ : Fin n → ℤˣ, ‖∑ j, Real.exp (t j) • (((σ j : ℤ) : ℝ) • v j)‖ ^ p := by
    ext t; exact integral_norm_sum_exp_mul_rademacher_eq hIndep hRad p v t
  rw [heq]
  exact isMultLogConvex_expect_norm_sum_exp_mul_units hp v

/-- **Corollary 7 (`cor:hilbert`)**: for any real inner product space `H` (in particular, every
separable real Hilbert space, with no finite-dimensionality hypothesis), `n : ℕ`, `p ≥ 1`, vectors
`v : Fin n → H`, and independent Rademacher random variables `ε : Fin n → Ω → ℝ`, the function
`t ↦ Real.log (∫ ω, ‖∑ j, (Real.exp (t j) * ε j ω) • v j‖ ^ p ∂P)` is convex on `Set.univ`. -/
theorem convexOn_log_integral_norm_sum_exp_mul_rademacher {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {ε : Fin n → Ω → ℝ}
    (hIndep : iIndepFun ε P)
    (hRad : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P) (v : Fin n → H) :
    ConvexOn ℝ Set.univ (fun t : Fin n → ℝ ↦
      Real.log (∫ ω, ‖∑ j, (Real.exp (t j) * ε j ω) • v j‖ ^ p ∂P)) := by
  have heq :
      (fun t : Fin n → ℝ ↦ Real.log (∫ ω, ‖∑ j, (Real.exp (t j) * ε j ω) • v j‖ ^ p ∂P)) =
        fun t ↦ Real.log (𝔼 σ : Fin n → ℤˣ,
          ‖∑ j, Real.exp (t j) • (((σ j : ℤ) : ℝ) • v j)‖ ^ p) := by
    ext t; rw [integral_norm_sum_exp_mul_rademacher_eq hIndep hRad p v t]
  rw [heq]
  exact convexOn_log_expect_norm_sum_exp_mul_units hp v

/-- Non-vacuity witness on the infinite-dimensional separable real Hilbert space
`lp (fun _ : ℕ ↦ ℝ) 2`: certifies separability, completeness, infinite dimensionality, strict
positivity of the `p`-th moment, and convexity of `log 𝔼 ‖∑ j, e^{t_j} ε_j v_j‖^p` for
`v = ![e₀, e₁]`. -/
theorem hilbertExtension_separable_lp2_witness {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Fin 2 → Ω → ℝ} (hIndep : iIndepFun ε P)
    (hRad : ∀ j, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P) {p : ℝ} (hp : 1 ≤ p) :
    let v : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2 := ![lp.single 2 0 1, lp.single 2 1 1]
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      CompleteSpace (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      (∀ t : Fin 2 → ℝ, 0 < ∫ ω, ‖∑ j, (Real.exp (t j) * ε j ω) • v j‖ ^ p ∂P) ∧
      ConvexOn ℝ Set.univ (fun t : Fin 2 → ℝ ↦
        Real.log (∫ ω, ‖∑ j, (Real.exp (t j) * ε j ω) • v j‖ ^ p ∂P)) := by
  intro v
  have hsep : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace (E := fun _ : ℕ ↦ ℝ) (p := 2) ENNReal.ofNat_ne_top
  have hcomp : CompleteSpace (lp (fun _ : ℕ ↦ ℝ) 2) := inferInstance
  have hinf : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun _ ↦
    (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)).finite.false
  have hv0 : v 0 ≠ 0 := by
    intro h
    have hcoord := congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x 0) h
    simp [v] at hcoord
  refine ⟨hsep, hcomp, hinf, fun t ↦ ?_,
    convexOn_log_integral_norm_sum_exp_mul_rademacher hp hIndep hRad v⟩
  rw [integral_norm_sum_exp_mul_rademacher_eq hIndep hRad p v t]
  exact expect_norm_sum_exp_mul_units_pos v ⟨0, hv0⟩ t

end HilbertExtension

end Papers.arxiv_2312_13922

end
