module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatiana Tatarenko and Maryam Kamgarpour,
   "Convergence Rate of Learning a Strongly Variationally Stable Equilibrium", arXiv:2304.02355
   (v2), https://arxiv.org/abs/2304.02355. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Gaussian Exponential Growth, Norm Moments, and Tail Decay

Integrability, exact second and fourth norm moments, uniform tail bounds, and symmetry results
for the standard Gaussian measure `ProbabilityTheory.stdGaussian E` on a finite-dimensional real
inner product space `E`, supporting the one-point and two-point zeroth-order gradient analysis of
Tatarenko and Kamgarpour (`arXiv:2304.02355v2`).

## Main declarations

* `Papers.arxiv_2304_02355.integrable_exp_mul_norm_sq_stdGaussian`: integrability of
  `z ↦ Real.exp (c * ‖z‖ ^ 2)` against `stdGaussian E` for `c < 1 / 2`.
* `Papers.arxiv_2304_02355.integrable_norm_pow_mul_exp_subGaussian_stdGaussian`: integrability of
  `z ↦ ‖z‖ ^ p * Real.exp (C * ‖z‖ ^ α)` against `stdGaussian E` for `C ≥ 0` and `0 ≤ α < 2`.
* `Papers.arxiv_2304_02355.integral_norm_sq_stdGaussian` and
  `Papers.arxiv_2304_02355.integral_norm_pow_four_stdGaussian`: exact second moment `d` and fourth
  moment `d * (d + 2)` of `‖z‖` under `stdGaussian E`, where `d = Module.finrank ℝ E`.
* `Papers.arxiv_2304_02355.integral_norm_proj_sq_stdGaussian` and
  `Papers.arxiv_2304_02355.integral_norm_sq_mul_norm_proj_sq_stdGaussian`: block coordinate second
  moment `d` and cross fourth moment `N * d ^ 2 + 2 * d` on
  `PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))`.
* `Papers.arxiv_2304_02355.exists_bound_integral_exp_tail_stdGaussian`: uniform expectation and
  exponentially decaying tail bounds on `{z | 1 ≤ ‖σ • z‖}` for
  `‖z‖ ^ p * Real.exp (C * ‖μ + σ • z‖ ^ α)`.
* `Papers.arxiv_2304_02355.aux_bounded_sigma`, `Papers.arxiv_2304_02355.aux_tendsto_zero`,
  `Papers.arxiv_2304_02355.aux_tendsto_zero_uniform_dim`, and
  `Papers.arxiv_2304_02355.aux_tendsto_zero_uniform_jointAction`: uniform and
  dimension-independent bounds on `∫ z, f (μ + θ • σ • z) ∂(stdGaussian E)` for nonnegative
  continuous `O(exp (‖x‖ ^ α))` functions (`α < 2`) over compact `A`.
* `Papers.arxiv_2304_02355.integral_indicator_norm_le_linear_eq_zero`: vanishing of the integral
  of any linear functional over a centered ball under `stdGaussian E`.

## Source correspondence

* `ECC2024_Arxiv.tex` (`arXiv:2304.02355v2`), Appendix A, Lemma 3 (lines 673–679):
  `Papers.arxiv_2304_02355.aux_bounded_sigma`,
  `Papers.arxiv_2304_02355.aux_tendsto_zero`,
  `Papers.arxiv_2304_02355.aux_tendsto_zero_uniform_dim`, and
  `Papers.arxiv_2304_02355.aux_tendsto_zero_uniform_jointAction`.

## Formalization notes

- Appendix A Lemma 3 (`ECC2024_Arxiv.tex:678`) remarks that when $\sigma_t \to 0$, the asymptotic
  bound $c > 0$ is independent of $d$ and $N$. `aux_tendsto_zero` holds for any fixed space `E`,
  while `aux_tendsto_zero_uniform_dim` and `aux_tendsto_zero_uniform_jointAction` formalize the
  dimension-independent quantifier order (`∃ c > 0` before `∀ N d` / `∀ E`) whenever the growth
  parameters `(K, α, R_A)` do not depend on dimension.
-/

public section

open MeasureTheory Filter Asymptotics ProbabilityTheory
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2304_02355

section ElementaryBounds

private lemma norm_pow_le_mul_exp (p : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    r ^ p ≤ (1 + (8 : ℝ) ^ p * (p.factorial : ℝ)) * Real.exp ((1 / 8 : ℝ) * r ^ 2) := by
  have hexp_pos : 0 < Real.exp ((1 / 8 : ℝ) * r ^ 2) := Real.exp_pos _
  have h1 : (1 : ℝ) ≤ Real.exp ((1 / 8 : ℝ) * r ^ 2) :=
    Real.one_le_exp (by positivity)
  rcases le_or_gt r 1 with hr1 | hr1
  · have hrp : r ^ p ≤ 1 := pow_le_one₀ hr hr1
    have hcoeff : (1 : ℝ) ≤ 1 + (8 : ℝ) ^ p * (p.factorial : ℝ) :=
      le_add_of_nonneg_right (by positivity)
    nlinarith
  · have hrp : r ^ p ≤ (r ^ 2) ^ p := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hr1.le (by omega)
    have hpow :=
      Real.pow_div_factorial_le_exp ((1 / 8 : ℝ) * r ^ 2) (by positivity) p
    have hfac : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
    have h2 :
        (r ^ 2) ^ p ≤ (8 : ℝ) ^ p * (p.factorial : ℝ) * Real.exp ((1 / 8 : ℝ) * r ^ 2) := by
      rw [mul_pow, div_le_iff₀ hfac] at hpow
      have h8 : (8 : ℝ) ^ p * (1 / 8 : ℝ) ^ p = 1 := by
        rw [← mul_pow]
        norm_num
      calc (r ^ 2) ^ p
          = ((8 : ℝ) ^ p * (1 / 8 : ℝ) ^ p) * (r ^ 2) ^ p := by rw [h8, one_mul]
        _ = (8 : ℝ) ^ p * ((1 / 8 : ℝ) ^ p * (r ^ 2) ^ p) := by ring
        _ ≤ (8 : ℝ) ^ p * (Real.exp ((1 / 8 : ℝ) * r ^ 2) * (p.factorial : ℝ)) := by
            gcongr
        _ = (8 : ℝ) ^ p * (p.factorial : ℝ) * Real.exp ((1 / 8 : ℝ) * r ^ 2) := by ring
    have hnonneg : 0 ≤ Real.exp ((1 / 8 : ℝ) * r ^ 2) := hexp_pos.le
    linarith

private lemma mul_exp_le_exp_quarter {K r t : ℝ} (p : ℕ) (hr : 0 ≤ r)
    (ht : t ≤ K + (1 / 8 : ℝ) * r ^ 2) :
    r ^ p * Real.exp t ≤
      (1 + (8 : ℝ) ^ p * (p.factorial : ℝ)) * Real.exp K * Real.exp ((1 / 4 : ℝ) * r ^ 2) := by
  have h1 := norm_pow_le_mul_exp p hr
  have h2 : Real.exp t ≤ Real.exp (K + (1 / 8 : ℝ) * r ^ 2) := Real.exp_le_exp.mpr ht
  have hexp :
      Real.exp ((1 / 8 : ℝ) * r ^ 2) * Real.exp ((1 / 8 : ℝ) * r ^ 2) =
        Real.exp ((1 / 4 : ℝ) * r ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc r ^ p * Real.exp t
      ≤ ((1 + (8 : ℝ) ^ p * (p.factorial : ℝ)) * Real.exp ((1 / 8 : ℝ) * r ^ 2)) *
          Real.exp (K + (1 / 8 : ℝ) * r ^ 2) :=
        mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity)
    _ = (1 + (8 : ℝ) ^ p * (p.factorial : ℝ)) * Real.exp K *
          (Real.exp ((1 / 8 : ℝ) * r ^ 2) * Real.exp ((1 / 8 : ℝ) * r ^ 2)) := by
        rw [Real.exp_add]
        ring
    _ = (1 + (8 : ℝ) ^ p * (p.factorial : ℝ)) * Real.exp K *
          Real.exp ((1 / 4 : ℝ) * r ^ 2) := by rw [hexp]

private lemma exists_nonneg_mul_rpow_le_add_mul_sq {C α ε : ℝ}
    (hC : 0 ≤ C) (hα0 : 0 ≤ α) (hα2 : α < 2) (hε : 0 < ε) :
    ∃ K ≥ 0, ∀ r : ℝ, 0 ≤ r → C * r ^ α ≤ K + ε * r ^ 2 := by
  rcases eq_or_lt_of_le hα0 with rfl | hαpos
  · refine ⟨C, hC, fun r _ ↦ ?_⟩
    simp only [Real.rpow_zero, mul_one]
    linarith [mul_nonneg hε.le (sq_nonneg r)]
  · let p : ℝ := 2 / α
    let q : ℝ := 2 / (2 - α)
    have hp : 1 < p := (one_lt_div hαpos).mpr hα2
    have h2α : 0 < 2 - α := sub_pos.mpr hα2
    have hpq_inv : p⁻¹ + q⁻¹ = 1 := by
      simp only [p, q, inv_div]
      field_simp
      ring
    have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp, hpq_inv⟩
    let b : ℝ := C * (ε * p) ^ (-(α / 2))
    have hb : 0 ≤ b := mul_nonneg hC (Real.rpow_nonneg (by positivity) _)
    refine ⟨b ^ q / q, div_nonneg (Real.rpow_nonneg hb q) hpq.symm.nonneg, fun r hr ↦ ?_⟩
    let a : ℝ := (ε * p * r ^ 2) ^ (α / 2)
    have ha : 0 ≤ a := Real.rpow_nonneg (by positivity) _
    have hyoung := Real.young_inequality_of_nonneg ha hb hpq
    have hab : a * b = C * r ^ α := by
      have hεp : 0 < ε * p := mul_pos hε (zero_lt_one.trans hp)
      have hr2 : (r ^ 2) ^ (α / 2) = r ^ α := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr, Nat.cast_ofNat,
          mul_div_cancel₀ α two_ne_zero]
      calc a * b
          = ((ε * p) ^ (α / 2) * (r ^ 2) ^ (α / 2)) * (C * (ε * p) ^ (-(α / 2))) := by
            dsimp [a, b]
            rw [Real.mul_rpow (by positivity) (sq_nonneg r)]
        _ = C * (((ε * p) ^ (α / 2) * (ε * p) ^ (-(α / 2))) * (r ^ 2) ^ (α / 2)) := by ring
        _ = C * r ^ α := by
            rw [← Real.rpow_add hεp, add_neg_cancel, Real.rpow_zero, one_mul, hr2]
    have hap : a ^ p / p = ε * r ^ 2 := by
      have hap' : a ^ p = ε * p * r ^ 2 := by
        dsimp [a]
        rw [← Real.rpow_mul (by positivity)]
        have hexp : α / 2 * p = 1 := by
          dsimp [p]
          field_simp
        rw [hexp, Real.rpow_one]
      rw [hap']
      have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
      field_simp
    linarith

end ElementaryBounds

section GaussianGrowth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For any `c < 1 / 2`, the quadratic exponential `z ↦ Real.exp (c * ‖z‖ ^ 2)` is integrable
with respect to `stdGaussian E`. -/
theorem integrable_exp_mul_norm_sq_stdGaussian {c : ℝ} (hc : c < 1 / 2) :
    Integrable (fun z : E ↦ Real.exp (c * ‖z‖ ^ 2)) (stdGaussian E) := by
  let b := stdOrthonormalBasis ℝ E
  let φ : (Fin (Module.finrank ℝ E) → ℝ) → E := fun x ↦ ∑ i, x i • b i
  have hnorm (x : Fin (Module.finrank ℝ E) → ℝ) : ‖φ x‖ ^ 2 = ∑ i, x i ^ 2 := by
    have hre : φ x = ((EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).equiv b
        (Equiv.refl _)) (WithLp.toLp 2 x) := by
      simp [φ, OrthonormalBasis.equiv_apply_euclideanSpace]
    rw [hre, LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq]
  have hpi : Integrable (fun x : Fin (Module.finrank ℝ E) → ℝ ↦ Real.exp (c * ∑ i, x i ^ 2))
      (Measure.pi fun _ : Fin (Module.finrank ℝ E) ↦ gaussianReal 0 1) := by
    have hmem : c ∈ integrableExpSet
        (fun x : Fin (Module.finrank ℝ E) → ℝ ↦ ∑ i, (1 : ℝ) * x i ^ 2)
        (Measure.pi fun _ : Fin (Module.finrank ℝ E) ↦ gaussianReal 0 1) := by
      rw [TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff]
      intro j
      linarith
    simpa [integrableExpSet, Set.mem_ofPred_eq] using hmem
  rw [stdGaussian_eq_map_pi_orthonormalBasis b]
  refine (integrable_map_measure (by fun_prop) (Measurable.aemeasurable (by fun_prop))).mpr ?_
  simpa [Function.comp_def, φ, hnorm] using hpi

/-- Any norm power times a sub-quadratic exponential `‖z‖ ^ p * Real.exp (C * ‖z‖ ^ α)` with
`C ≥ 0` and `0 ≤ α < 2` is integrable with respect to `stdGaussian E`. -/
theorem integrable_norm_pow_mul_exp_subGaussian_stdGaussian
    {C α : ℝ} (hC : 0 ≤ C) (hα0 : 0 ≤ α) (hα2 : α < 2) (p : ℕ) :
    Integrable (fun z : E ↦ ‖z‖ ^ p * Real.exp (C * ‖z‖ ^ α)) (stdGaussian E) := by
  obtain ⟨K, _, hK⟩ :=
    exists_nonneg_mul_rpow_le_add_mul_sq hC hα0 hα2 (by norm_num : (0 : ℝ) < 1 / 8)
  let M : ℝ := (1 + (8 : ℝ) ^ p * (p.factorial : ℝ)) * Real.exp K
  have hdom : Integrable (fun z : E ↦ M * Real.exp ((1 / 4 : ℝ) * ‖z‖ ^ 2)) (stdGaussian E) :=
    (integrable_exp_mul_norm_sq_stdGaussian (by norm_num)).const_mul M
  refine hdom.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_exp_le_exp_quarter p (norm_nonneg z) (hK ‖z‖ (norm_nonneg z))

private lemma integral_inner_sq_mul_inner_sq_stdGaussian (u v : E) :
    ∫ z : E, ⟪u, z⟫ ^ 2 * ⟪v, z⟫ ^ 2 ∂(stdGaussian E) =
      ‖u‖ ^ 2 * ‖v‖ ^ 2 + 2 * ⟪u, v⟫ ^ 2 := by
  have h := IsGaussian.integral_mul_mul_mul_sub_dual (stdGaussian E)
    (InnerProductSpace.toDualMap ℝ E u) (InnerProductSpace.toDualMap ℝ E u)
    (InnerProductSpace.toDualMap ℝ E v) (InnerProductSpace.toDualMap ℝ E v)
  have hcov (x y : E) :
      covarianceBilinDual (stdGaussian E)
          (InnerProductSpace.toDualMap ℝ E x) (InnerProductSpace.toDualMap ℝ E y) = ⟪x, y⟫ := by
    rw [← covarianceBilin_eq_covarianceBilinDual, covarianceBilin_stdGaussian, innerSL_apply_apply]
  simp only [id_eq, integral_id_stdGaussian, sub_zero, hcov] at h
  have hlhs :
      (fun z : E ↦ (InnerProductSpace.toDualMap ℝ E u) z * (InnerProductSpace.toDualMap ℝ E u) z *
          (InnerProductSpace.toDualMap ℝ E v) z * (InnerProductSpace.toDualMap ℝ E v) z) =
        fun z : E ↦ ⟪u, z⟫ ^ 2 * ⟪v, z⟫ ^ 2 := by
    funext z
    simp only [InnerProductSpace.toDualMap_apply_apply]
    ring
  rw [hlhs] at h
  rw [h, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

private lemma integrable_inner_sq_stdGaussian (u : E) :
    Integrable (fun z : E ↦ ⟪u, z⟫ ^ 2) (stdGaussian E) := by
  have h := IsGaussian.integrable_prod_clm (stdGaussian E) (Finset.univ : Finset (Fin 2))
    (fun _ ↦ InnerProductSpace.toDualMap ℝ E u) 0
  simpa [Fin.prod_univ_two, pow_two, InnerProductSpace.toDualMap_apply_apply] using h

private lemma integrable_inner_sq_mul_inner_sq_stdGaussian (u v : E) :
    Integrable (fun z : E ↦ ⟪u, z⟫ ^ 2 * ⟪v, z⟫ ^ 2) (stdGaussian E) := by
  have h := IsGaussian.integrable_prod_clm (stdGaussian E) (Finset.univ : Finset (Fin 4))
    ![InnerProductSpace.toDualMap ℝ E u, InnerProductSpace.toDualMap ℝ E u,
      InnerProductSpace.toDualMap ℝ E v, InnerProductSpace.toDualMap ℝ E v] 0
  refine h.congr (.of_forall fun z ↦ ?_)
  simp [Fin.prod_univ_four, InnerProductSpace.toDualMap_apply_apply, pow_two]
  ring

/-- The expected squared norm of a standard Gaussian vector in `E` equals `Module.finrank ℝ E`. -/
theorem integral_norm_sq_stdGaussian :
    ∫ z : E, ‖z‖ ^ 2 ∂(stdGaussian E) = (Module.finrank ℝ E : ℝ) := by
  let b := stdOrthonormalBasis ℝ E
  have hnorm (z : E) : ‖z‖ ^ 2 = ∑ k, ⟪b k, z⟫ ^ 2 :=
    (b.sum_sq_inner_right z).symm
  simp_rw [hnorm]
  rw [integral_finsetSum _ fun k _ ↦ integrable_inner_sq_stdGaussian (b k)]
  have hterm (k : Fin (Module.finrank ℝ E)) :
      ∫ z : E, ⟪b k, z⟫ ^ 2 ∂(stdGaussian E) = 1 := by
    rw [TauCeti.Probability.integral_sq_inner_stdGaussian (b k), b.orthonormal.norm_eq_one k,
      one_pow]
  simp [hterm]

/-- The expected fourth power of the norm of a standard Gaussian vector in `E` equals
`d * (d + 2)`, where `d = Module.finrank ℝ E`. -/
theorem integral_norm_pow_four_stdGaussian :
    ∫ z : E, ‖z‖ ^ 4 ∂(stdGaussian E) =
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) := by
  let b := stdOrthonormalBasis ℝ E
  have hnorm (z : E) : ‖z‖ ^ 4 =
      ∑ k, ∑ l, ⟪b k, z⟫ ^ 2 * ⟪b l, z⟫ ^ 2 := by
    have h2 : ‖z‖ ^ 2 = ∑ k, ⟪b k, z⟫ ^ 2 := (b.sum_sq_inner_right z).symm
    calc ‖z‖ ^ 4
        = (‖z‖ ^ 2) * (‖z‖ ^ 2) := by ring
      _ = (∑ k, ⟪b k, z⟫ ^ 2) * (∑ l, ⟪b l, z⟫ ^ 2) := by rw [h2]
      _ = ∑ k, ∑ l, ⟪b k, z⟫ ^ 2 * ⟪b l, z⟫ ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
  simp_rw [hnorm]
  rw [integral_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun l _ ↦ integrable_inner_sq_mul_inner_sq_stdGaussian (b k) (b l)]
  have hinner (k : Fin (Module.finrank ℝ E)) :
      ∫ z : E, (∑ l, ⟪b k, z⟫ ^ 2 * ⟪b l, z⟫ ^ 2) ∂(stdGaussian E) =
        (Module.finrank ℝ E : ℝ) + 2 := by
    rw [integral_finsetSum _ fun l _ ↦ integrable_inner_sq_mul_inner_sq_stdGaussian (b k) (b l)]
    have hterm (l : Fin (Module.finrank ℝ E)) :
        ∫ z : E, ⟪b k, z⟫ ^ 2 * ⟪b l, z⟫ ^ 2 ∂(stdGaussian E) =
          1 + if k = l then 2 else 0 := by
      rw [integral_inner_sq_mul_inner_sq_stdGaussian (b k) (b l), b.orthonormal.norm_eq_one k,
        b.orthonormal.norm_eq_one l, orthonormal_iff_ite.mp b.orthonormal k l]
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun l _ ↦ hterm l]
    simp [Finset.sum_add_distrib]
  simp [hinner]
  ring

section PiLpBlocks

private noncomputable def blockBasisVec {N d : ℕ} (j : Fin N) (k : Fin d) :
    PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) :=
  PiLp.single 2 j (EuclideanSpace.single k (1 : ℝ))

private lemma inner_blockBasisVec {N d : ℕ} (j : Fin N) (k : Fin d)
    (z : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))) :
    ⟪blockBasisVec j k, z⟫ = (z j) k := by
  simp only [blockBasisVec, PiLp.inner_apply, PiLp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro m _ hm
    simp [hm]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

private lemma inner_blockBasisVec_self {N d : ℕ} (j₁ j₂ : Fin N) (k₁ k₂ : Fin d) :
    ⟪blockBasisVec j₁ k₁, blockBasisVec j₂ k₂⟫ = if j₁ = j₂ ∧ k₁ = k₂ then 1 else 0 := by
  rw [inner_blockBasisVec]
  simp only [blockBasisVec, PiLp.single_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    simp [PiLp.single_apply]
  · simp [hj]

private lemma norm_blockBasisVec_sq {N d : ℕ} (j : Fin N) (k : Fin d) :
    ‖blockBasisVec j k‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_blockBasisVec_self]
  simp

/-- For the block product space `PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))`, the
expected squared norm of the `i`-th coordinate block under `stdGaussian` is `d`. -/
theorem integral_norm_proj_sq_stdGaussian {N d : ℕ} (i : Fin N) :
    ∫ z : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)), ‖z i‖ ^ 2
      ∂(stdGaussian (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))) = (d : ℝ) := by
  have hnorm (z : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))) :
      ‖z i‖ ^ 2 = ∑ k : Fin d, ⟪blockBasisVec i k, z⟫ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_blockBasisVec]
  simp_rw [hnorm]
  rw [integral_finsetSum _ fun k _ ↦ integrable_inner_sq_stdGaussian (blockBasisVec i k)]
  have hterm (k : Fin d) :
      ∫ z : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)),
          ⟪blockBasisVec i k, z⟫ ^ 2
        ∂(stdGaussian (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))) = 1 := by
    rw [TauCeti.Probability.integral_sq_inner_stdGaussian (blockBasisVec i k),
      norm_blockBasisVec_sq]
  simp [hterm]

/-- For the block product space `PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))`, the
expected product `‖z‖ ^ 2 * ‖z i‖ ^ 2` under `stdGaussian` equals `N * d ^ 2 + 2 * d`. -/
theorem integral_norm_sq_mul_norm_proj_sq_stdGaussian {N d : ℕ} (i : Fin N) :
    ∫ z : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)), ‖z‖ ^ 2 * ‖z i‖ ^ 2
      ∂(stdGaussian (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))) =
        (N : ℝ) * (d : ℝ) ^ 2 + 2 * (d : ℝ) := by
  let E := PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))
  have hexp (z : E) :
      ‖z‖ ^ 2 * ‖z i‖ ^ 2 =
        ∑ j : Fin N, ∑ k : Fin d, ∑ l : Fin d,
          ⟪blockBasisVec j k, z⟫ ^ 2 * ⟪blockBasisVec i l, z⟫ ^ 2 := by
    have hz : ‖z‖ ^ 2 = ∑ j : Fin N, ∑ k : Fin d, ⟪blockBasisVec j k, z⟫ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_blockBasisVec]
    have hzi : ‖z i‖ ^ 2 = ∑ l : Fin d, ⟪blockBasisVec i l, z⟫ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [inner_blockBasisVec]
    rw [hz, hzi, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l _ ↦
        integrable_inner_sq_mul_inner_sq_stdGaussian (blockBasisVec j k) (blockBasisVec i l)]
  have houter (j : Fin N) :
      ∫ z : E, (∑ k : Fin d, ∑ l : Fin d,
          ⟪blockBasisVec j k, z⟫ ^ 2 * ⟪blockBasisVec i l, z⟫ ^ 2) ∂(stdGaussian E) =
        (d : ℝ) ^ 2 + if j = i then 2 * (d : ℝ) else 0 := by
    rw [integral_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l _ ↦
        integrable_inner_sq_mul_inner_sq_stdGaussian (blockBasisVec j k) (blockBasisVec i l)]
    have hmid (k : Fin d) :
        ∫ z : E, (∑ l : Fin d,
            ⟪blockBasisVec j k, z⟫ ^ 2 * ⟪blockBasisVec i l, z⟫ ^ 2) ∂(stdGaussian E) =
          (d : ℝ) + if j = i then 2 else 0 := by
      rw [integral_finsetSum _ fun l _ ↦
        integrable_inner_sq_mul_inner_sq_stdGaussian (blockBasisVec j k) (blockBasisVec i l)]
      have hterm (l : Fin d) :
          ∫ z : E, ⟪blockBasisVec j k, z⟫ ^ 2 * ⟪blockBasisVec i l, z⟫ ^ 2 ∂(stdGaussian E) =
            1 + if j = i ∧ k = l then 2 else 0 := by
        rw [integral_inner_sq_mul_inner_sq_stdGaussian (blockBasisVec j k) (blockBasisVec i l),
          norm_blockBasisVec_sq, norm_blockBasisVec_sq, inner_blockBasisVec_self]
        split_ifs <;> norm_num
      rw [Finset.sum_congr rfl fun l _ ↦ hterm l]
      rw [Finset.sum_add_distrib]
      by_cases hj : j = i
      · simp [hj]
      · simp [hj]
    rw [Finset.sum_congr rfl fun k _ ↦ hmid k]
    simp
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun j _ ↦ houter j]
  simp [Finset.sum_add_distrib]

end PiLpBlocks

private lemma integrable_norm_pow_mul_exp_add_smul_stdGaussian
    {C α : ℝ} (hC : 0 ≤ C) (hα0 : 0 ≤ α) (hα2 : α < 2) (μ : E) (σ : ℝ) (p : ℕ) :
    Integrable (fun z : E ↦ ‖z‖ ^ p * Real.exp (C * ‖μ + σ • z‖ ^ α)) (stdGaussian E) := by
  let σ₀ : ℝ := max |σ| 1
  have hσ₀ : 0 < σ₀ := by positivity
  obtain ⟨K, _, hK⟩ :=
    exists_nonneg_mul_rpow_le_add_mul_sq hC hα0 hα2 (by positivity : 0 < 1 / (16 * σ₀ ^ 2))
  let K₁ : ℝ := K + ‖μ‖ ^ 2 / (8 * σ₀ ^ 2)
  let A₀ : ℝ := (1 + (8 : ℝ) ^ p * (p.factorial : ℝ)) * Real.exp K₁
  have hdom : Integrable (fun z : E ↦ A₀ * Real.exp ((1 / 4 : ℝ) * ‖z‖ ^ 2)) (stdGaussian E) :=
    (integrable_exp_mul_norm_sq_stdGaussian (by norm_num)).const_mul A₀
  refine hdom.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
  have hnorm_sq : ‖μ + σ • z‖ ^ 2 ≤ 2 * ‖μ‖ ^ 2 + 2 * σ₀ ^ 2 * ‖z‖ ^ 2 := by
    have htri : ‖μ + σ • z‖ ≤ ‖μ‖ + σ₀ * ‖z‖ := by
      calc ‖μ + σ • z‖
          ≤ ‖μ‖ + ‖σ • z‖ := norm_add_le _ _
        _ = ‖μ‖ + |σ| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖μ‖ + σ₀ * ‖z‖ := by gcongr; exact le_max_left _ _
    have hsq : ‖μ + σ • z‖ ^ 2 ≤ (‖μ‖ + σ₀ * ‖z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖μ‖ - σ₀ * ‖z‖)]
  have hexp_bound : C * ‖μ + σ • z‖ ^ α ≤ K₁ + (1 / 8 : ℝ) * ‖z‖ ^ 2 := by
    have hk := hK ‖μ + σ • z‖ (norm_nonneg _)
    have hε : 0 ≤ 1 / (16 * σ₀ ^ 2) := by positivity
    calc C * ‖μ + σ • z‖ ^ α
        ≤ K + 1 / (16 * σ₀ ^ 2) * ‖μ + σ • z‖ ^ 2 := hk
      _ ≤ K + 1 / (16 * σ₀ ^ 2) * (2 * ‖μ‖ ^ 2 + 2 * σ₀ ^ 2 * ‖z‖ ^ 2) := by gcongr
      _ = K₁ + (1 / 8 : ℝ) * ‖z‖ ^ 2 := by
          dsimp [K₁]
          have hσ₀_ne : σ₀ ≠ 0 := hσ₀.ne'
          field_simp
          ring
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_exp_le_exp_quarter p (norm_nonneg z) hexp_bound

/-- For `C ≥ 0`, `0 ≤ α < 2`, `R_A : ℝ`, `σ_max > 0`, and `p : ℕ`, the integrals of
`‖z‖ ^ p * Real.exp (C * ‖μ + σ • z‖ ^ α)` against `stdGaussian E` are uniformly bounded over
`‖μ‖ ≤ R_A` and `σ ∈ Set.Ioc 0 σ_max`, and the tail integrals over `{z : E | 1 ≤ ‖σ • z‖}`
decay like `M_tail * Real.exp (-(1 / (8 * σ ^ 2)))`. -/
theorem exists_bound_integral_exp_tail_stdGaussian
    {C α R_A σ_max : ℝ} (hC : 0 ≤ C) (hα0 : 0 ≤ α) (hα2 : α < 2)
    (hσ_max : 0 < σ_max) (p : ℕ) :
    (∃ M > 0, ∀ μ : E, ‖μ‖ ≤ R_A → ∀ σ ∈ Set.Ioc 0 σ_max,
      ∫ z, ‖z‖ ^ p * Real.exp (C * ‖μ + σ • z‖ ^ α) ∂(stdGaussian E) ≤ M) ∧
    (∃ M_tail > 0, ∀ μ : E, ‖μ‖ ≤ R_A → ∀ σ ∈ Set.Ioc 0 σ_max,
      ∫ z in {z : E | 1 ≤ ‖σ • z‖}, ‖z‖ ^ p * Real.exp (C * ‖μ + σ • z‖ ^ α) ∂(stdGaussian E) ≤
        M_tail * Real.exp (-(1 / (8 * σ ^ 2)))) := by
  obtain ⟨K, _, hK⟩ :=
    exists_nonneg_mul_rpow_le_add_mul_sq hC hα0 hα2 (by positivity : 0 < 1 / (16 * σ_max ^ 2))
  let K₁ : ℝ := K + R_A ^ 2 / (8 * σ_max ^ 2)
  let A₀ : ℝ := (1 + (8 : ℝ) ^ p * (p.factorial : ℝ)) * Real.exp K₁
  have hA₀_pos : 0 < A₀ := by positivity
  have hpt (μ : E) (hμ : ‖μ‖ ≤ R_A) (σ : ℝ) (hσ : σ ∈ Set.Ioc 0 σ_max) (z : E) :
      ‖z‖ ^ p * Real.exp (C * ‖μ + σ • z‖ ^ α) ≤
        A₀ * Real.exp ((1 / 4 : ℝ) * ‖z‖ ^ 2) := by
    have htri : ‖μ + σ • z‖ ≤ R_A + σ_max * ‖z‖ := by
      calc ‖μ + σ • z‖
          ≤ ‖μ‖ + ‖σ • z‖ := norm_add_le _ _
        _ = ‖μ‖ + σ * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ.1]
        _ ≤ R_A + σ_max * ‖z‖ := by gcongr; exact hσ.2
    have hnorm_sq : ‖μ + σ • z‖ ^ 2 ≤ 2 * R_A ^ 2 + 2 * σ_max ^ 2 * ‖z‖ ^ 2 := by
      have hsq : ‖μ + σ • z‖ ^ 2 ≤ (R_A + σ_max * ‖z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (R_A - σ_max * ‖z‖)]
    have hexp_bound : C * ‖μ + σ • z‖ ^ α ≤ K₁ + (1 / 8 : ℝ) * ‖z‖ ^ 2 := by
      have hk := hK ‖μ + σ • z‖ (norm_nonneg _)
      have hε : 0 ≤ 1 / (16 * σ_max ^ 2) := by positivity
      calc C * ‖μ + σ • z‖ ^ α
          ≤ K + 1 / (16 * σ_max ^ 2) * ‖μ + σ • z‖ ^ 2 := hk
        _ ≤ K + 1 / (16 * σ_max ^ 2) * (2 * R_A ^ 2 + 2 * σ_max ^ 2 * ‖z‖ ^ 2) := by gcongr
        _ = K₁ + (1 / 8 : ℝ) * ‖z‖ ^ 2 := by
            dsimp [K₁]
            have hσm : σ_max ≠ 0 := hσ_max.ne'
            field_simp
            ring
    exact mul_exp_le_exp_quarter p (norm_nonneg z) hexp_bound
  have hint_quarter :
      Integrable (fun z : E ↦ Real.exp ((1 / 4 : ℝ) * ‖z‖ ^ 2)) (stdGaussian E) :=
    integrable_exp_mul_norm_sq_stdGaussian (by norm_num)
  have hint_three_eighths :
      Integrable (fun z : E ↦ Real.exp ((3 / 8 : ℝ) * ‖z‖ ^ 2)) (stdGaussian E) :=
    integrable_exp_mul_norm_sq_stdGaussian (by norm_num)
  have hpos_quarter : 0 < ∫ z : E, Real.exp ((1 / 4 : ℝ) * ‖z‖ ^ 2) ∂(stdGaussian E) := by
    have h1 : (1 : ℝ) ≤ ∫ z : E, Real.exp ((1 / 4 : ℝ) * ‖z‖ ^ 2) ∂(stdGaussian E) := by
      calc (1 : ℝ)
          = ∫ _ : E, (1 : ℝ) ∂(stdGaussian E) := by simp
        _ ≤ ∫ z : E, Real.exp ((1 / 4 : ℝ) * ‖z‖ ^ 2) ∂(stdGaussian E) :=
            integral_mono (integrable_const 1) hint_quarter fun z ↦ Real.one_le_exp (by positivity)
    linarith
  have hpos_three_eighths : 0 < ∫ z : E, Real.exp ((3 / 8 : ℝ) * ‖z‖ ^ 2) ∂(stdGaussian E) := by
    have h1 : (1 : ℝ) ≤ ∫ z : E, Real.exp ((3 / 8 : ℝ) * ‖z‖ ^ 2) ∂(stdGaussian E) := by
      calc (1 : ℝ)
          = ∫ _ : E, (1 : ℝ) ∂(stdGaussian E) := by simp
        _ ≤ ∫ z : E, Real.exp ((3 / 8 : ℝ) * ‖z‖ ^ 2) ∂(stdGaussian E) :=
            integral_mono (integrable_const 1) hint_three_eighths
              fun z ↦ Real.one_le_exp (by positivity)
    linarith
  refine ⟨⟨A₀ * ∫ z : E, Real.exp ((1 / 4 : ℝ) * ‖z‖ ^ 2) ∂(stdGaussian E),
      mul_pos hA₀_pos hpos_quarter, ?_⟩,
    ⟨A₀ * ∫ z : E, Real.exp ((3 / 8 : ℝ) * ‖z‖ ^ 2) ∂(stdGaussian E),
      mul_pos hA₀_pos hpos_three_eighths, ?_⟩⟩
  · intro μ hμ σ hσ
    calc ∫ z : E, ‖z‖ ^ p * Real.exp (C * ‖μ + σ • z‖ ^ α) ∂(stdGaussian E)
        ≤ ∫ z : E, A₀ * Real.exp ((1 / 4 : ℝ) * ‖z‖ ^ 2) ∂(stdGaussian E) :=
          integral_mono (integrable_norm_pow_mul_exp_add_smul_stdGaussian hC hα0 hα2 μ σ p)
            (hint_quarter.const_mul A₀) (hpt μ hμ σ hσ)
      _ = A₀ * ∫ z : E, Real.exp ((1 / 4 : ℝ) * ‖z‖ ^ 2) ∂(stdGaussian E) :=
          integral_const_mul _ _
  · intro μ hμ σ hσ
    let S : Set E := {z : E | 1 ≤ ‖σ • z‖}
    have hS : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
    have hdom_tail : Integrable
        (fun z : E ↦ A₀ * Real.exp ((3 / 8 : ℝ) * ‖z‖ ^ 2) * Real.exp (-(1 / (8 * σ ^ 2))))
        (stdGaussian E) :=
      (hint_three_eighths.const_mul A₀).mul_const _
    have hpt_tail : ∀ z ∈ S,
        ‖z‖ ^ p * Real.exp (C * ‖μ + σ • z‖ ^ α) ≤
          A₀ * Real.exp ((3 / 8 : ℝ) * ‖z‖ ^ 2) * Real.exp (-(1 / (8 * σ ^ 2))) := by
      intro z hz
      rw [Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hσ.1] at hz
      have hsq : 1 / σ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hσ.1)]
        have hsq' : (1 : ℝ) ^ 2 ≤ (σ * ‖z‖) ^ 2 := pow_le_pow_left₀ zero_le_one hz 2
        nlinarith
      have hexp_tail : (1 : ℝ) ≤ Real.exp ((1 / 8 : ℝ) * ‖z‖ ^ 2 - 1 / (8 * σ ^ 2)) := by
        refine Real.one_le_exp ?_
        have h8 : 1 / (8 * σ ^ 2) ≤ (1 / 8 : ℝ) * ‖z‖ ^ 2 := by
          calc 1 / (8 * σ ^ 2)
              = (1 / 8 : ℝ) * (1 / σ ^ 2) := by ring
            _ ≤ (1 / 8 : ℝ) * ‖z‖ ^ 2 := by gcongr
        linarith
      calc ‖z‖ ^ p * Real.exp (C * ‖μ + σ • z‖ ^ α)
          ≤ A₀ * Real.exp ((1 / 4 : ℝ) * ‖z‖ ^ 2) := hpt μ hμ σ hσ z
        _ ≤ (A₀ * Real.exp ((1 / 4 : ℝ) * ‖z‖ ^ 2)) *
              Real.exp ((1 / 8 : ℝ) * ‖z‖ ^ 2 - 1 / (8 * σ ^ 2)) :=
            le_mul_of_one_le_right (by positivity) hexp_tail
        _ = A₀ * (Real.exp ((1 / 4 : ℝ) * ‖z‖ ^ 2) *
              Real.exp ((1 / 8 : ℝ) * ‖z‖ ^ 2 - 1 / (8 * σ ^ 2))) := by ring
        _ = A₀ * Real.exp ((3 / 8 : ℝ) * ‖z‖ ^ 2 + -(1 / (8 * σ ^ 2))) := by
            rw [← Real.exp_add]
            congr 2
            ring
        _ = A₀ * Real.exp ((3 / 8 : ℝ) * ‖z‖ ^ 2) * Real.exp (-(1 / (8 * σ ^ 2))) := by
            rw [Real.exp_add]
            ring
    calc ∫ z in S, ‖z‖ ^ p * Real.exp (C * ‖μ + σ • z‖ ^ α) ∂(stdGaussian E)
        ≤ ∫ z in S, A₀ * Real.exp ((3 / 8 : ℝ) * ‖z‖ ^ 2) * Real.exp (-(1 / (8 * σ ^ 2)))
            ∂(stdGaussian E) :=
          setIntegral_mono_on
            (integrable_norm_pow_mul_exp_add_smul_stdGaussian hC hα0 hα2 μ σ p).integrableOn
            hdom_tail.integrableOn hS hpt_tail
      _ ≤ ∫ z : E, A₀ * Real.exp ((3 / 8 : ℝ) * ‖z‖ ^ 2) * Real.exp (-(1 / (8 * σ ^ 2)))
            ∂(stdGaussian E) :=
          setIntegral_le_integral hdom_tail (.of_forall fun _ ↦ by positivity)
      _ = (A₀ * ∫ z : E, Real.exp ((3 / 8 : ℝ) * ‖z‖ ^ 2) ∂(stdGaussian E)) *
            Real.exp (-(1 / (8 * σ ^ 2))) := by
          rw [integral_mul_const, integral_const_mul]

/-- Auxiliary uniform expectation bound for a nonnegative continuous function `f : E → ℝ` with
sub-quadratic exponential growth `f =O[cobounded E] (fun x ↦ Real.exp (‖x‖ ^ α))` (`α < 2`),
evaluated along `μ + θ • σ • z` for `μ` in a compact set `A`, `θ ∈ [0, 1]`, and `σ ∈ (0, σ_max]`. -/
theorem aux_bounded_sigma {f : E → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {α : ℝ} (hα : α < 2) (hf_bigO : f =O[Bornology.cobounded E] (fun x ↦ Real.exp (‖x‖ ^ α)))
    {A : Set E} (hA : IsCompact A) {σ_max : ℝ} (hσ_max : 0 < σ_max) :
    ∃ C > 0, ∀ σ ∈ Set.Ioc 0 σ_max, ∀ μ ∈ A, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ∫ z, f (μ + θ • σ • z) ∂(stdGaussian E) ≤ 2 ^ (Module.finrank ℝ E) * C := by
  let α' : ℝ := max α 0
  have hα'0 : 0 ≤ α' := le_max_right α 0
  have hα'2 : α' < 2 := max_lt hα two_pos
  obtain ⟨C₀, hC₀_ev⟩ := hf_bigO.bound
  rw [Filter.hasBasis_cobounded_norm.eventually_iff] at hC₀_ev
  obtain ⟨R₀, -, hR₀⟩ := hC₀_ev
  let R : ℝ := max R₀ 1
  have hR_ge_one : 1 ≤ R := le_max_right R₀ 1
  have hball_compact : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall 0 R
  obtain ⟨M₀, hM₀⟩ := hball_compact.bddAbove_image hf_cont.continuousOn
  let K : ℝ := max (max C₀ 0) (max M₀ 0) + 1
  have hK_pos : 0 < K := by positivity
  have hf_le (x : E) : f x ≤ K * Real.exp (1 * ‖x‖ ^ α') := by
    rw [one_mul]
    by_cases hx : R ≤ ‖x‖
    · have hRx : R₀ ≤ ‖x‖ := (le_max_left R₀ 1).trans hx
      have h1x : 1 ≤ ‖x‖ := hR_ge_one.trans hx
      have hbig := hR₀ hRx
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg x),
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hbig
      have hrpow : ‖x‖ ^ α ≤ ‖x‖ ^ α' :=
        Real.rpow_le_rpow_of_exponent_le h1x (le_max_left α 0)
      calc f x
          ≤ C₀ * Real.exp (‖x‖ ^ α) := hbig
        _ ≤ max C₀ 0 * Real.exp (‖x‖ ^ α') :=
            mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hrpow) (Real.exp_nonneg _)
              (le_max_right _ _)
        _ ≤ K * Real.exp (‖x‖ ^ α') :=
            mul_le_mul_of_nonneg_right (by linarith [le_max_left (max C₀ 0) (max M₀ 0)])
              (Real.exp_nonneg _)
    · have hxmem : x ∈ Metric.closedBall (0 : E) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (not_le.mp hx).le
      have hfx : f x ≤ M₀ := hM₀ ⟨x, hxmem, rfl⟩
      have hexp1 : 1 ≤ Real.exp (‖x‖ ^ α') :=
        Real.one_le_exp (Real.rpow_nonneg (norm_nonneg x) α')
      calc f x
          ≤ max M₀ 0 := hfx.trans (le_max_left _ _)
        _ ≤ K := by linarith [le_max_right (max C₀ 0) (max M₀ 0)]
        _ = K * 1 := (mul_one K).symm
        _ ≤ K * Real.exp (‖x‖ ^ α') := mul_le_mul_of_nonneg_left hexp1 hK_pos.le
  obtain ⟨R_A, _, hR_A⟩ := hA.isBounded.exists_pos_norm_le
  obtain ⟨M, hM_pos, hM⟩ :=
    (exists_bound_integral_exp_tail_stdGaussian (E := E) zero_le_one hα'0 hα'2 hσ_max 0).1
  let B : ℝ := max (K * M) (K * Real.exp (1 * R_A ^ α'))
  have hB_pos : 0 < B := lt_of_lt_of_le (mul_pos hK_pos hM_pos) (le_max_left _ _)
  refine ⟨B, hB_pos, fun σ hσ μ hμ θ hθ ↦ ?_⟩
  have hB_le : B ≤ 2 ^ (Module.finrank ℝ E) * B := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (Module.finrank ℝ E) :=
      one_le_pow₀ (by norm_num)
    nlinarith
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · have hconst : ∫ z : E, f (μ + (0 : ℝ) • σ • z) ∂(stdGaussian E) = f μ := by
      simp [integral_const]
    rw [hconst]
    have hfrpow : ‖μ‖ ^ α' ≤ R_A ^ α' :=
      Real.rpow_le_rpow (norm_nonneg μ) (hR_A μ hμ) hα'0
    have hfμ : f μ ≤ K * Real.exp (1 * R_A ^ α') := by
      calc f μ
          ≤ K * Real.exp (1 * ‖μ‖ ^ α') := hf_le μ
        _ ≤ K * Real.exp (1 * R_A ^ α') := by gcongr
    exact hfμ.trans ((le_max_right _ _).trans hB_le)
  · have hθσ_mem : θ * σ ∈ Set.Ioc 0 σ_max :=
      ⟨mul_pos hθ_pos hσ.1,
        (mul_le_of_le_one_left hσ.1.le hθ.2).trans hσ.2⟩
    have hint_dom : Integrable (fun z : E ↦ K * (‖z‖ ^ 0 * Real.exp (1 * ‖μ + (θ * σ) • z‖ ^ α')))
        (stdGaussian E) :=
      (integrable_norm_pow_mul_exp_add_smul_stdGaussian zero_le_one hα'0 hα'2 μ (θ * σ) 0).const_mul
        K
    have hint_f : Integrable (fun z : E ↦ f (μ + θ • σ • z)) (stdGaussian E) := by
      refine hint_dom.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg _), pow_zero, one_mul, smul_smul]
      exact hf_le _
    calc ∫ z : E, f (μ + θ • σ • z) ∂(stdGaussian E)
        ≤ ∫ z : E, K * (‖z‖ ^ 0 * Real.exp (1 * ‖μ + (θ * σ) • z‖ ^ α')) ∂(stdGaussian E) := by
          refine integral_mono hint_f hint_dom fun z ↦ ?_
          rw [pow_zero, one_mul, smul_smul]
          exact hf_le _
      _ = K * ∫ z : E, ‖z‖ ^ 0 * Real.exp (1 * ‖μ + (θ * σ) • z‖ ^ α') ∂(stdGaussian E) :=
          integral_const_mul _ _
      _ ≤ K * M := mul_le_mul_of_nonneg_left (hM μ (hR_A μ hμ) (θ * σ) hθσ_mem) hK_pos.le
      _ ≤ B := le_max_left _ _
      _ ≤ 2 ^ (Module.finrank ℝ E) * B := hB_le

/-- If `f : E → ℝ` is nonnegative, continuous, and satisfies
`f =O[Bornology.cobounded E] (fun x ↦ Real.exp (‖x‖ ^ α))` with `α < 2`, `A : Set E` is
compact, and `σ : ℕ → ℝ` is positive and tends to `0`, then the expectations
`∫ z, f (μ + θ • σ t • z) ∂(stdGaussian E)` are eventually uniformly bounded over `μ ∈ A` and
`θ ∈ [0, 1]`. -/
theorem aux_tendsto_zero {f : E → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {α : ℝ} (hα : α < 2) (hf_bigO : f =O[Bornology.cobounded E] (fun x ↦ Real.exp (‖x‖ ^ α)))
    {A : Set E} (hA : IsCompact A) {σ : ℕ → ℝ} (hσ_pos : ∀ t, 0 < σ t)
    (hσ_tendsto : Tendsto σ atTop (𝓝 0)) :
    ∃ c > 0, ∀ᶠ t in atTop, ∀ μ ∈ A, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ∫ z, f (μ + θ • σ t • z) ∂(stdGaussian E) ≤ c := by
  obtain ⟨C, hC_pos, hC⟩ :=
    aux_bounded_sigma hf_cont hf_nonneg hα hf_bigO hA one_pos
  refine ⟨2 ^ (Module.finrank ℝ E) * C, mul_pos (by positivity) hC_pos, ?_⟩
  have hev : ∀ᶠ t in atTop, σ t ≤ 1 := hσ_tendsto.eventually (Iic_mem_nhds one_pos)
  filter_upwards [hev] with t ht μ hμ θ hθ
  exact hC (σ t) ⟨hσ_pos t, ht⟩ μ hμ θ hθ

end GaussianGrowth

section UniformDimGaussianGrowth

/-- Dimension-independent form of Appendix A Lemma 3 (`ECC2024_Arxiv.tex:678`): given uniform
sub-quadratic exponential growth constants `K ≥ 0`, `0 ≤ α < 2`, and a uniform radius bound
`R_A ≥ 0`, there exists `c > 0` depending **only** on `(K, α, R_A)`—independent of the ambient
finite-dimensional real inner product space `E` (and hence of `N` and `d`), of `f`, and of
`A`—such that for any nonnegative continuous `f : E → ℝ` with
`∀ x, f x ≤ K * Real.exp (‖x‖ ^ α)`, any `A ⊆ Metric.closedBall (0 : E) R_A`, and any positive
sequence `σ t → 0`, eventually `∫ z, f (μ + θ • σ t • z) ∂(stdGaussian E) ≤ c` uniformly over
`μ ∈ A` and `θ ∈ [0, 1]`. -/
theorem aux_tendsto_zero_uniform_dim.{u}
    {K α R_A : ℝ} (hK : 0 ≤ K) (hα0 : 0 ≤ α) (hα2 : α < 2) (_hR_A : 0 ≤ R_A) :
    ∃ c > 0, ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      {f : E → ℝ}, Continuous f → (∀ x, 0 ≤ f x) →
      (∀ x, f x ≤ K * Real.exp (‖x‖ ^ α)) →
      ∀ {A : Set E}, A ⊆ Metric.closedBall (0 : E) R_A →
      ∀ {σ : ℕ → ℝ}, (∀ t, 0 < σ t) → Tendsto σ atTop (𝓝 0) →
      ∀ᶠ t in atTop, ∀ μ ∈ A, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        ∫ z, f (μ + θ • σ t • z) ∂(stdGaussian E) ≤ c := by
  let c : ℝ := K * Real.exp ((R_A + 1) ^ α) + 1
  refine ⟨c, by positivity, fun {E} _ _ _ _ _ {f} hf_cont hf_nonneg hf_le {A} hA_sub
      {σ} hσ_pos hσ_tendsto ↦ ?_⟩
  obtain ⟨K₀, _, hK₀⟩ :=
    exists_nonneg_mul_rpow_le_add_mul_sq (C := (1 : ℝ)) zero_le_one hα0 hα2
      (by norm_num : (0 : ℝ) < 1 / 8)
  let K₁ : ℝ := K₀ + R_A ^ 2 / 4
  let A₀ : ℝ := K * Real.exp K₁
  have hint_quarter :
      Integrable (fun z : E ↦ Real.exp ((1 / 4 : ℝ) * ‖z‖ ^ 2)) (stdGaussian E) :=
    integrable_exp_mul_norm_sq_stdGaussian (by norm_num)
  have hint_three_eighths :
      Integrable (fun z : E ↦ Real.exp ((3 / 8 : ℝ) * ‖z‖ ^ 2)) (stdGaussian E) :=
    integrable_exp_mul_norm_sq_stdGaussian (by norm_num)
  let M_tail : ℝ := A₀ * ∫ z : E, Real.exp ((3 / 8 : ℝ) * ‖z‖ ^ 2) ∂(stdGaussian E)
  have hM_tail_nn : 0 ≤ M_tail :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  have h_exp_tendsto :
      Tendsto (fun t : ℕ ↦ M_tail * Real.exp (-(1 / (8 * σ t ^ 2)))) atTop (𝓝 0) := by
    have h_inv_sq : Tendsto (fun t : ℕ ↦ -(1 / (8 * σ t ^ 2))) atTop atBot := by
      have h_sq_zero : Tendsto (fun t : ℕ ↦ 8 * σ t ^ 2) atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using (hσ_tendsto.pow 2).const_mul 8,
          Eventually.of_forall fun t ↦ mul_pos (by norm_num) (sq_pos_of_pos (hσ_pos t))⟩
      exact (Filter.tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp h_sq_zero)).congr
        fun t ↦ by simp [one_div]
    simpa using (Real.tendsto_exp_atBot.comp h_inv_sq).const_mul M_tail
  have hev_le1 : ∀ᶠ t in atTop, σ t ≤ 1 := hσ_tendsto.eventually (Iic_mem_nhds one_pos)
  have hev_tail : ∀ᶠ t in atTop, M_tail * Real.exp (-(1 / (8 * σ t ^ 2))) ≤ 1 :=
    h_exp_tendsto.eventually (Iic_mem_nhds one_pos)
  filter_upwards [hev_le1, hev_tail] with t ht_le1 ht_tail μ hμ θ hθ
  have hμ_norm : ‖μ‖ ≤ R_A := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hA_sub hμ
  have h_pt_dom (z : E) : f (μ + θ • σ t • z) ≤ A₀ * Real.exp ((1 / 4 : ℝ) * ‖z‖ ^ 2) := by
    have htri : ‖μ + θ • σ t • z‖ ≤ R_A + ‖z‖ := by
      have hmul : θ * (σ t * ‖z‖) ≤ 1 * ‖z‖ :=
        mul_le_mul hθ.2 (mul_le_of_le_one_left (norm_nonneg z) ht_le1)
          (mul_nonneg (hσ_pos t).le (norm_nonneg z)) zero_le_one
      calc ‖μ + θ • σ t • z‖
          ≤ ‖μ‖ + ‖θ • σ t • z‖ := norm_add_le _ _
        _ = ‖μ‖ + |θ| * (|σ t| * ‖z‖) := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ = ‖μ‖ + θ * (σ t * ‖z‖) := by rw [abs_of_nonneg hθ.1, abs_of_pos (hσ_pos t)]
        _ ≤ R_A + 1 * ‖z‖ := add_le_add hμ_norm hmul
        _ = R_A + ‖z‖ := by ring
    have hsq : ‖μ + θ • σ t • z‖ ^ 2 ≤ 2 * R_A ^ 2 + 2 * ‖z‖ ^ 2 := by
      have h1 : ‖μ + θ • σ t • z‖ ^ 2 ≤ (R_A + ‖z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (R_A - ‖z‖)]
    have hexp : ‖μ + θ • σ t • z‖ ^ α ≤ K₁ + (1 / 4 : ℝ) * ‖z‖ ^ 2 := by
      have hk := hK₀ ‖μ + θ • σ t • z‖ (norm_nonneg _)
      rw [one_mul] at hk
      calc ‖μ + θ • σ t • z‖ ^ α
          ≤ K₀ + (1 / 8 : ℝ) * ‖μ + θ • σ t • z‖ ^ 2 := hk
        _ ≤ K₀ + (1 / 8 : ℝ) * (2 * R_A ^ 2 + 2 * ‖z‖ ^ 2) := by gcongr
        _ = K₁ + (1 / 4 : ℝ) * ‖z‖ ^ 2 := by dsimp [K₁]; ring
    calc f (μ + θ • σ t • z)
        ≤ K * Real.exp (‖μ + θ • σ t • z‖ ^ α) := hf_le _
      _ ≤ K * Real.exp (K₁ + (1 / 4 : ℝ) * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hK
      _ = A₀ * Real.exp ((1 / 4 : ℝ) * ‖z‖ ^ 2) := by
          rw [Real.exp_add]; dsimp [A₀]; ring
  have hint_f : Integrable (fun z : E ↦ f (μ + θ • σ t • z)) (stdGaussian E) := by
    refine (hint_quarter.const_mul A₀).mono' (by fun_prop) (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg _)]
    exact h_pt_dom z
  let S : Set E := {z : E | 1 ≤ ‖σ t • z‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have h_split := integral_add_compl hS hint_f
  have h_in : ∫ z in Sᶜ, f (μ + θ • σ t • z) ∂(stdGaussian E) ≤ K * Real.exp ((R_A + 1) ^ α) := by
    have hconst_int : Integrable (fun _ : E ↦ K * Real.exp ((R_A + 1) ^ α)) (stdGaussian E) :=
      integrable_const _
    calc ∫ z in Sᶜ, f (μ + θ • σ t • z) ∂(stdGaussian E)
        ≤ ∫ _ in Sᶜ, K * Real.exp ((R_A + 1) ^ α) ∂(stdGaussian E) := by
          refine setIntegral_mono_on hint_f.integrableOn hconst_int.integrableOn hS.compl
            fun z hz ↦ ?_
          simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz
          have hnorm_in : ‖μ + θ • σ t • z‖ ≤ R_A + 1 := by
            have hmul : θ * ‖σ t • z‖ ≤ 1 * 1 := mul_le_mul hθ.2 hz.le (norm_nonneg _) zero_le_one
            calc ‖μ + θ • σ t • z‖
                ≤ ‖μ‖ + ‖θ • σ t • z‖ := norm_add_le _ _
              _ = ‖μ‖ + θ * ‖σ t • z‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
              _ ≤ R_A + 1 * 1 := add_le_add hμ_norm hmul
              _ = R_A + 1 := by ring
          have hrpow : ‖μ + θ • σ t • z‖ ^ α ≤ (R_A + 1) ^ α :=
            Real.rpow_le_rpow (norm_nonneg _) hnorm_in hα0
          exact (hf_le _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrpow) hK)
      _ = (stdGaussian E).real Sᶜ * (K * Real.exp ((R_A + 1) ^ α)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (K * Real.exp ((R_A + 1) ^ α)) := by
          gcongr
          exact measureReal_le_one
      _ = K * Real.exp ((R_A + 1) ^ α) := one_mul _
  have h_out : ∫ z in S, f (μ + θ • σ t • z) ∂(stdGaussian E) ≤
      M_tail * Real.exp (-(1 / (8 * σ t ^ 2))) := by
    have hdom_tail : Integrable
        (fun z : E ↦ A₀ * Real.exp ((3 / 8 : ℝ) * ‖z‖ ^ 2) * Real.exp (-(1 / (8 * σ t ^ 2))))
        (stdGaussian E) :=
      (hint_three_eighths.const_mul A₀).mul_const _
    calc ∫ z in S, f (μ + θ • σ t • z) ∂(stdGaussian E)
        ≤ ∫ z in S, A₀ * Real.exp ((3 / 8 : ℝ) * ‖z‖ ^ 2) * Real.exp (-(1 / (8 * σ t ^ 2)))
            ∂(stdGaussian E) := by
          refine setIntegral_mono_on hint_f.integrableOn hdom_tail.integrableOn hS fun z hz ↦ ?_
          rw [Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (hσ_pos t)] at hz
          have hsq : 1 / σ t ^ 2 ≤ ‖z‖ ^ 2 := by
            rw [div_le_iff₀ (sq_pos_of_pos (hσ_pos t))]
            have hsq' : (1 : ℝ) ^ 2 ≤ (σ t * ‖z‖) ^ 2 := pow_le_pow_left₀ zero_le_one hz 2
            nlinarith
          have hexp_tail : (1 : ℝ) ≤ Real.exp ((1 / 8 : ℝ) * ‖z‖ ^ 2 - 1 / (8 * σ t ^ 2)) := by
            refine Real.one_le_exp ?_
            have h8 : 1 / (8 * σ t ^ 2) ≤ (1 / 8 : ℝ) * ‖z‖ ^ 2 := by
              calc 1 / (8 * σ t ^ 2)
                  = (1 / 8 : ℝ) * (1 / σ t ^ 2) := by ring
                _ ≤ (1 / 8 : ℝ) * ‖z‖ ^ 2 := by gcongr
            linarith
          calc f (μ + θ • σ t • z)
              ≤ A₀ * Real.exp ((1 / 4 : ℝ) * ‖z‖ ^ 2) := h_pt_dom z
            _ ≤ (A₀ * Real.exp ((1 / 4 : ℝ) * ‖z‖ ^ 2)) *
                  Real.exp ((1 / 8 : ℝ) * ‖z‖ ^ 2 - 1 / (8 * σ t ^ 2)) :=
                le_mul_of_one_le_right (by positivity) hexp_tail
            _ = A₀ * Real.exp ((3 / 8 : ℝ) * ‖z‖ ^ 2) * Real.exp (-(1 / (8 * σ t ^ 2))) := by
                rw [mul_assoc, ← Real.exp_add,
                  show (1 / 4 : ℝ) * ‖z‖ ^ 2 + ((1 / 8 : ℝ) * ‖z‖ ^ 2 - 1 / (8 * σ t ^ 2)) =
                    (3 / 8 : ℝ) * ‖z‖ ^ 2 + -(1 / (8 * σ t ^ 2)) by ring,
                  Real.exp_add]
                ring
      _ ≤ ∫ z : E, A₀ * Real.exp ((3 / 8 : ℝ) * ‖z‖ ^ 2) * Real.exp (-(1 / (8 * σ t ^ 2)))
            ∂(stdGaussian E) :=
          setIntegral_le_integral hdom_tail (.of_forall fun _ ↦ by positivity)
      _ = M_tail * Real.exp (-(1 / (8 * σ t ^ 2))) := by
          rw [integral_mul_const, integral_const_mul]
  linarith [h_split, h_in, h_out, ht_tail]

/-- Specialization of `aux_tendsto_zero_uniform_dim` to the game-theoretic product spaces
`PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))`: the constant `c > 0` is explicitly quantified
before `N` and `d`. -/
theorem aux_tendsto_zero_uniform_jointAction
    {K α R_A : ℝ} (hK : 0 ≤ K) (hα0 : 0 ≤ α) (hα2 : α < 2) (hR_A : 0 ≤ R_A) :
    ∃ c > 0, ∀ (N d : ℕ)
      {f : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) → ℝ},
      Continuous f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ K * Real.exp (‖x‖ ^ α)) →
      ∀ {A : Set (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))},
      A ⊆ Metric.closedBall 0 R_A →
      ∀ {σ : ℕ → ℝ}, (∀ t, 0 < σ t) → Tendsto σ atTop (𝓝 0) →
      ∀ᶠ t in atTop, ∀ μ ∈ A, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        ∫ z, f (μ + θ • σ t • z)
          ∂(stdGaussian (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))) ≤ c := by
  obtain ⟨c, hc_pos, hc⟩ := aux_tendsto_zero_uniform_dim hK hα0 hα2 hR_A
  exact ⟨c, hc_pos, fun N d {f} hf_cont hf_nn hf_le {A} hA_sub {σ} hσ_pos hσ_lim ↦
    hc hf_cont hf_nn hf_le hA_sub hσ_pos hσ_lim⟩

end UniformDimGaussianGrowth

section GaussianGrowthTail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The integral of any linear functional `L : E →ₗ[ℝ] ℝ` over a centered closed ball
`{z : E | ‖z‖ ≤ r}` against `stdGaussian E` is zero. -/
theorem integral_indicator_norm_le_linear_eq_zero (L : E →ₗ[ℝ] ℝ) (r : ℝ) :
    ∫ z in {z : E | ‖z‖ ≤ r}, L z ∂(stdGaussian E) = 0 := by
  let S : Set E := {z : E | ‖z‖ ≤ r}
  have hS : MeasurableSet S := measurableSet_le continuous_norm.measurable measurable_const
  rw [← integral_indicator hS]
  have hodd : Function.Odd (S.indicator L) := by
    intro z
    by_cases hz : z ∈ S
    · have hnz : -z ∈ S := by
        simpa [S, norm_neg] using hz
      simp [Set.indicator_of_mem hz, Set.indicator_of_mem hnz, map_neg]
    · have hnz : -z ∉ S := by
        simpa [S, norm_neg] using hz
      simp [Set.indicator_of_notMem hz, Set.indicator_of_notMem hnz]
  have : (stdGaussian E).IsNegInvariant :=
    ⟨IsGaussian.map_neg_eq_self (stdGaussian E) integral_id_stdGaussian⟩
  exact MeasureTheory.integral_eq_zero_of_odd hodd

end GaussianGrowthTail

end Papers.arxiv_2304_02355
