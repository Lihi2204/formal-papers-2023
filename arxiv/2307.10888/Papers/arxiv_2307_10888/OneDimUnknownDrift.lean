module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Melnykova, Patricia Reynaud-Bouret,
   Adeline Samson, "Non-asymptotic statistical test of the diffusion coefficient of stochastic
   differential equations", arXiv:2307.10888 (v1), https://arxiv.org/abs/2307.10888. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2307_10888.Defs
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

import Mathlib.Analysis.Matrix.Hermitian
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.ChiSquared.Quantile
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.Distributions.NoncentralChiSquared.Quantile
import TauCeti.Probability.Quantile
import TauCeti.Probability.Quantile.Map

/-!
# 1D Centered Quadratic Test with Unknown Linear Drift (`arXiv:2307.10888v1`, Section 2.3)

Formalization under standard Lean axioms of:
* `lemma:mse_1d`: closed-form OLS estimator `θ̂ = mseDriftEst1D` as the unique global minimizer of
  the mean-square objective `mseObjective1D`, and its exact Gaussian law
  `N(θ, Δ σ² / ∑_i (∫ f_s ds)²)`.
* `lemma:S_hat_dist`: orthogonal-projection representation of the estimated centered increments
  `ξ̂ = (I - H) ξ = (I - H) ε` onto `(ℝ ∙ Z)ᗮ`, exact degenerate multivariate Gaussian law
  `N(0, σ² (I - H))`, existence of an orthonormal factor `C ∈ ℝ^{n × (n-1)}` satisfying
  `Cᵀ C = I_{n-1}` and `C Cᵀ = I_n - H`, exact `χ²_{n-1}` law of `‖Cᵀ ξ̂‖² / σ²` under that
  isometric factorization, and an explicit `n = 2` counterexample showing that the literal
  condition `(Cᵀ C)⁺ = I - H` in `lemma:S_hat_dist` fails to yield `χ²_{n-1}`.
* `prop:centeredstat_driftunknown`: exact scaled chi-squared law of `S̃ = statEst1D`, exact Type I
  error `α`, and necessary and sufficient Type II separability condition.

## Main declarations

* `Papers.«arxiv-2307.10888».mseObjective1D_eq_add_sq`, `mseObjective1D_mseDriftEst1D_le`,
  `mseObjective1D_eq_min_iff`, `hasLaw_mseDriftEst1D`.
* `Papers.«arxiv-2307.10888».hasLaw_estCenteredIncr1D`,
  `exists_orthonormal_factor_one_sub_estProjMatrix1D`, `hasLaw_norm_sq_mulVec_estCenteredIncr1D`,
  `moorePenrose_literal_condition_counterexample`.
* `Papers.«arxiv-2307.10888».hasLaw_statEst1D`, `prop_centeredstat_driftunknown_typeI`,
  `prop_centeredstat_driftunknown_typeII`, `prop_centeredstat_driftunknown_typeII_le`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2307.10888v1`):
  `lemma:mse_1d` (L395–L402, Appendix L970–L979), `lemma:S_hat_dist` (L411–L429, Appendix
  L982–L986), and `prop:centeredstat_driftunknown` (L440–L457).

## Formalization notes

* In `lemma:S_hat_dist` (`L420`), for rectangular `C ∈ ℝ^{n × (n-1)}` (`2 ≤ n`, `Z ≠ 0`),
  `Cᵀ C` has size `(n - 1) × (n - 1)` whereas `I - H` has size `n × n`; moreover, even for square
  `C`, `(Cᵀ C)⁺ = I - H` does not force `‖Cᵀ ξ̂‖² / σ² ~ χ²_{n-1}`
  (`moorePenrose_literal_condition_counterexample`). The intended isometric factorization (matching
  `C = U D^{-1/2}` at `L428`) is `Cᵀ C = I_{n-1}` and `C Cᵀ = I_n - H`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal BigOperators Matrix

namespace Papers.arxiv_2307_10888

/-! ### Auxiliary grid, norm, and chi-squared quantile helpers -/

section Helpers

private lemma uniformGrid_succ_real_est {Δ : ℝ} (hΔ : 0 ≤ Δ) (n : ℕ) (i : Fin n) :
    uniformGrid (NNReal.mk Δ hΔ) n i.succ = (((i + 1 : ℕ) : ℝ) * Δ).toNNReal := by
  apply NNReal.coe_injective
  rw [uniformGrid_apply, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_mk, Fin.val_succ,
    Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) hΔ)]

private lemma uniformGrid_castSucc_real_est {Δ : ℝ} (hΔ : 0 ≤ Δ) (n : ℕ) (i : Fin n) :
    uniformGrid (NNReal.mk Δ hΔ) n i.castSucc = ((i : ℝ) * Δ).toNNReal := by
  apply NNReal.coe_injective
  rw [uniformGrid_apply, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_mk, Fin.val_castSucc,
    Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) hΔ)]

private lemma uniformGrid_succ_sub_castSucc_est {Δ : ℝ} (hΔ : 0 ≤ Δ) (n : ℕ) (i : Fin n) :
    ((uniformGrid (NNReal.mk Δ hΔ) n i.succ : ℝ) -
      (uniformGrid (NNReal.mk Δ hΔ) n i.castSucc : ℝ)) = Δ := by
  rw [uniformGrid_apply, uniformGrid_apply, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast,
    NNReal.coe_natCast, NNReal.coe_mk, Fin.val_succ, Fin.val_castSucc]
  push_cast
  ring

private lemma strictMonoOn_cdf_chiSquaredMeasure_est {k : ℝ} (hk : 0 < k) :
    StrictMonoOn (cdf (TauCeti.Probability.chiSquaredMeasure k)) (Ici 0) := by
  rw [← TauCeti.Probability.noncentralChiSquaredMeasure_zero_noncentrality k]
  exact TauCeti.Probability.strictMonoOn_cdf_noncentralChiSquaredMeasure hk.le (Or.inl hk.ne')

private lemma quantile_chiSquaredMeasure_pos_est {k u : ℝ} (hk : 0 < k) (hu : u ∈ Ioo 0 1) :
    0 < (TauCeti.Probability.chiSquaredMeasure k).quantile u := by
  rw [← TauCeti.Probability.noncentralChiSquaredMeasure_zero_noncentrality k]
  exact TauCeti.Probability.quantile_noncentralChiSquaredMeasure_pos hk.le hu
    (by simp [hk.ne', hu.1])

private lemma norm_sq_driftBasisVec (f : ℝ → ℝ) (n : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ‖driftBasisVec f n Δ‖ ^ 2 =
      (∑ i : Fin n, (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) ^ 2) / Δ := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [driftBasisVec_apply, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hΔ.le,
    ← Finset.sum_div]

private lemma centeredIncr1D_linear_eq_normalizedBrownian {Ω : Type*} {X : ℝ → Ω → ℝ}
    {x₀ : Ω → ℝ} {f : ℝ → ℝ} {θ σ : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hX : IsTimeDriftSDE1D X x₀ (fun s ↦ θ * f s) σ W) {Δ : ℝ} (hΔ : 0 < Δ)
    (n : ℕ) (i : Fin n) (ω : Ω) :
    centeredIncr1D X (fun s ↦ θ * f s) Δ i ω =
      σ * TauCeti.normalizedBrownianIncrements W (uniformGrid (NNReal.mk Δ hΔ.le) n) ω i := by
  have hs : 0 ≤ (i : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg i) hΔ.le
  have hst : (i : ℝ) * Δ ≤ ((i + 1 : ℕ) : ℝ) * Δ := by
    push_cast
    nlinarith
  rw [centeredIncr1D_apply, hX.increment_eq hs hst ω, TauCeti.normalizedBrownianIncrements_apply,
    uniformGrid_succ_sub_castSucc_est hΔ.le n i, uniformGrid_succ_real_est hΔ.le n i,
    uniformGrid_castSucc_real_est hΔ.le n i]
  ring

private lemma normIncr1D_linear_decomp {Ω : Type*} {X : ℝ → Ω → ℝ} {x₀ : Ω → ℝ}
    {f : ℝ → ℝ} {θ σ : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hX : IsTimeDriftSDE1D X x₀ (fun s ↦ θ * f s) σ W) {Δ : ℝ} (hΔ : 0 < Δ)
    (n : ℕ) (i : Fin n) (ω : Ω) :
    normIncr1D X Δ i ω =
      θ * driftBasisVec f n Δ i + centeredIncr1D X (fun s ↦ θ * f s) Δ i ω := by
  have hs : 0 ≤ (i : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg i) hΔ.le
  have hst : (i : ℝ) * Δ ≤ ((i + 1 : ℕ) : ℝ) * Δ := by
    push_cast
    nlinarith
  rw [normIncr1D_apply, centeredIncr1D_apply, driftBasisVec_apply, hX.increment_eq hs hst ω,
    intervalIntegral.integral_const_mul]
  ring

end Helpers

/-! ### `lemma:mse_1d`: closed-form OLS estimator and exact Gaussian law -/

section MseEstimator

/-- Quadratic decomposition of the mean-square drift objective around `mseDriftEst1D`. -/
theorem mseObjective1D_eq_add_sq {Ω : Type*} (X : ℝ → Ω → ℝ) (f : ℝ → ℝ) (n : ℕ) (Δ : ℝ)
    (hsum : ∑ i : Fin n, (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) ^ 2 ≠ 0)
    (ω : Ω) (θ' : ℝ) :
    mseObjective1D X f n Δ ω θ' =
      mseObjective1D X f n Δ ω (mseDriftEst1D X f n Δ ω) +
        (θ' - mseDriftEst1D X f n Δ ω) ^ 2 *
          ∑ i : Fin n, (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) ^ 2 := by
  let a : Fin n → ℝ := fun i ↦ X (((i + 1 : ℕ) : ℝ) * Δ) ω - X ((i : ℝ) * Δ) ω
  let b : Fin n → ℝ := fun i ↦ ∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s
  let θhat : ℝ := (∑ i : Fin n, a i * b i) / (∑ i : Fin n, b i ^ 2)
  rw [mseObjective1D_apply, mseObjective1D_apply, mseDriftEst1D_apply]
  change (∑ i : Fin n, (a i - θ' * b i) ^ 2) =
    (∑ i : Fin n, (a i - θhat * b i) ^ 2) + (θ' - θhat) ^ 2 * ∑ i : Fin n, b i ^ 2
  have hcross : ∑ i : Fin n, (a i - θhat * b i) * b i = 0 := by
    have h1 : (∑ i : Fin n, (a i - θhat * b i) * b i) =
        (∑ i : Fin n, a i * b i) - θhat * ∑ i : Fin n, b i ^ 2 := by
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← sq, ← Finset.mul_sum]
    have hb : ∑ i : Fin n, b i ^ 2 ≠ 0 := hsum
    rw [h1]
    dsimp only [θhat]
    rw [div_mul_cancel₀ _ hb, sub_self]
  have hpoint : ∀ i : Fin n,
      (a i - θ' * b i) ^ 2 =
        (a i - θhat * b i) ^ 2 - 2 * (θ' - θhat) * ((a i - θhat * b i) * b i) +
          (θ' - θhat) ^ 2 * b i ^ 2 := fun i ↦ by ring
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcross,
    mul_zero, sub_zero]

/-- **`lemma:mse_1d` (i, global optimality)**: `mseDriftEst1D` minimizes `mseObjective1D` over all
`θ' : ℝ`. -/
theorem mseObjective1D_mseDriftEst1D_le {Ω : Type*} (X : ℝ → Ω → ℝ) (f : ℝ → ℝ) (n : ℕ)
    (Δ : ℝ)
    (hsum : ∑ i : Fin n, (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) ^ 2 ≠ 0)
    (ω : Ω) (θ' : ℝ) :
    mseObjective1D X f n Δ ω (mseDriftEst1D X f n Δ ω) ≤ mseObjective1D X f n Δ ω θ' := by
  rw [mseObjective1D_eq_add_sq X f n Δ hsum ω θ']
  have hnonneg : 0 ≤ (θ' - mseDriftEst1D X f n Δ ω) ^ 2 *
      ∑ i : Fin n, (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- **`lemma:mse_1d` (i, uniqueness of argmin)**: `θ'` achieves the minimum of `mseObjective1D` if
and only if `θ' = mseDriftEst1D X f n Δ ω`. -/
theorem mseObjective1D_eq_min_iff {Ω : Type*} (X : ℝ → Ω → ℝ) (f : ℝ → ℝ) (n : ℕ) (Δ : ℝ)
    (hsum : ∑ i : Fin n, (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) ^ 2 ≠ 0)
    (ω : Ω) (θ' : ℝ) :
    mseObjective1D X f n Δ ω θ' = mseObjective1D X f n Δ ω (mseDriftEst1D X f n Δ ω) ↔
      θ' = mseDriftEst1D X f n Δ ω := by
  have hpos : 0 < ∑ i : Fin n, (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum.symm
  rw [mseObjective1D_eq_add_sq X f n Δ hsum ω θ']
  constructor
  · intro heq
    have h0 : (θ' - mseDriftEst1D X f n Δ ω) ^ 2 *
        ∑ i : Fin n, (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) ^ 2 = 0 := by
      linarith
    rcases mul_eq_zero.mp h0 with hsq | hden
    · linarith [sq_eq_zero_iff.mp hsq]
    · exact absurd hden hpos.ne'
  · rintro rfl
    simp

/-- Isotropic multivariate Gaussian law `N(0, σ² I_n)` of the centered increment vector in
`EuclideanSpace ℝ (Fin n)`. -/
theorem hasLaw_centeredIncr1D_vec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {x₀ : Ω → ℝ} {f : ℝ → ℝ} {θ σ Δ : ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hX : IsTimeDriftSDE1D X x₀ (fun s ↦ θ * f s) σ W) (hW : IsPreBrownianReal W P)
    (hΔ : 0 < Δ) (n : ℕ) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun i : Fin n ↦ centeredIncr1D X (fun s ↦ θ * f s) Δ i ω)
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P := by
  let t : Fin (n + 1) → ℝ≥0 := uniformGrid (NNReal.mk Δ hΔ.le) n
  have ht : StrictMono t :=
    uniformGrid_strictMono (show (0 : ℝ≥0) < NNReal.mk Δ hΔ.le from hΔ) n
  have hnorm := hW.hasLaw_normalizedBrownianIncrements ht
  have htoLp : HasLaw
      (fun ω ↦ WithLp.toLp 2 (TauCeti.normalizedBrownianIncrements W t ω))
      (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) P := by
    have hm : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by fun_prop
    have h1 : HasLaw (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
        ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map (WithLp.toLp 2))
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := ⟨hm.aemeasurable, rfl⟩
    have hcomp := h1.comp hnorm
    have hpi : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (1 : Matrix (Fin n) (Fin n) ℝ) =
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
      simpa using TauCeti.Probability.multivariateGaussian_one_eq_map_pi
        (0 : EuclideanSpace ℝ (Fin n))
    rwa [← hpi] at hcomp
  have hscale : HasLaw (fun z : EuclideanSpace ℝ (Fin n) ↦ (0 : EuclideanSpace ℝ (Fin n)) + σ • z)
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)))
      (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    refine ⟨by fun_prop, ?_⟩
    simpa using TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one 0 σ
  have hres := hscale.comp htoLp
  refine hres.congr (.of_forall fun ω ↦ ?_)
  ext i
  simp only [Function.comp_apply, zero_add, PiLp.smul_apply, smul_eq_mul, t]
  exact centeredIncr1D_linear_eq_normalizedBrownian hX hΔ n i ω

/-- **`lemma:mse_1d` (ii)**: under `dX_t = θ f_t dt + σ dW_t`, the OLS estimator `mseDriftEst1D`
has exact normal law `N(θ, Δ σ² / ∑_{i=1}^n (∫_{(i-1)Δ}^{iΔ} f_s ds)²)`. -/
theorem hasLaw_mseDriftEst1D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {x₀ : Ω → ℝ} {f : ℝ → ℝ} {θ σ Δ : ℝ} {W : ℝ≥0 → Ω → ℝ} {n : ℕ}
    (hX : IsTimeDriftSDE1D X x₀ (fun s ↦ θ * f s) σ W) (hW : IsPreBrownianReal W P)
    (hΔ : 0 < Δ)
    (hsum : ∑ i : Fin n, (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) ^ 2 ≠ 0) :
    HasLaw (mseDriftEst1D X f n Δ)
      (gaussianReal θ
        ((Δ * σ ^ 2 /
          ∑ i : Fin n, (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) ^ 2).toNNReal))
      P := by
  let Ssum : ℝ := ∑ i : Fin n, (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) ^ 2
  have hS_pos : 0 < Ssum :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum.symm
  let w : Fin n → ℝ := fun i ↦
    (√Δ * ∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) / Ssum
  let L : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ i ↦ w i
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ θ
  have hvec := hasLaw_centeredIncr1D_vec hX hW hΔ n
  have hpsd : (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have haff : HasLaw (fun z : EuclideanSpace ℝ (Fin n) ↦ L.toEuclideanLin z + c)
      (multivariateGaussian (L.toEuclideanLin 0 + c)
        (L * (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * Lᵀ))
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) :=
    ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian 0 hpsd L c⟩
  have hcomp := haff.comp hvec
  have hpsd_out : (L * (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * Lᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hpsd.mul_mul_conjTranspose_same L
  have heval :=
    (measurePreserving_eval_multivariateGaussian (μ := L.toEuclideanLin 0 + c) hpsd_out
      (i := (0 : Fin 1))).hasLaw.comp hcomp
  have hmean : (L.toEuclideanLin 0 + c) 0 = θ := by simp [c]
  have hvar : (L * (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * Lᵀ) 0 0 =
      Δ * σ ^ 2 / Ssum := by
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, L, Matrix.of_apply]
    have hsum_w : (∑ i : Fin n, w i * w i) = Δ / Ssum := by
      have hw2 : ∀ i : Fin n, w i * w i =
          (Δ * (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) ^ 2) / Ssum ^ 2 := fun i ↦ by
        simp only [w]
        rw [div_mul_div_comm, mul_mul_mul_comm, ← sq (√Δ), Real.sq_sqrt hΔ.le, ← sq, ← sq]
      simp_rw [hw2, ← Finset.sum_div, ← Finset.mul_sum]
      change (Δ * Ssum) / Ssum ^ 2 = Δ / Ssum
      field_simp [hS_pos.ne']
    have hpull : (∑ j : Fin n, σ ^ 2 * w j * w j) = σ ^ 2 * ∑ j : Fin n, w j * w j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull, hsum_w]
    ring
  rw [hmean, hvar] at heval
  refine heval.congr (.of_forall fun ω ↦ ?_)
  simp only [Function.comp_apply, PiLp.add_apply, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, L, Matrix.of_apply, c]
  rw [mseDriftEst1D_apply]
  have hdecomp : ∀ i : Fin n,
      (X (((i + 1 : ℕ) : ℝ) * Δ) ω - X ((i : ℝ) * Δ) ω) *
          (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) =
        θ * (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) ^ 2 +
          centeredIncr1D X (fun s ↦ θ * f s) Δ i ω *
            (√Δ * ∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) := fun i ↦ by
    have hs : 0 ≤ (i : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg i) hΔ.le
    have hst : (i : ℝ) * Δ ≤ ((i + 1 : ℕ) : ℝ) * Δ := by
      push_cast
      nlinarith
    have hsqrt_ne : √Δ ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
    rw [centeredIncr1D_apply, hX.increment_eq hs hst ω, intervalIntegral.integral_const_mul]
    field_simp [hsqrt_ne]
    ring
  change (∑ i : Fin n, (X (((i + 1 : ℕ) : ℝ) * Δ) ω - X ((i : ℝ) * Δ) ω) *
      (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s)) / Ssum =
    (∑ i : Fin n, w i * centeredIncr1D X (fun s ↦ θ * f s) Δ i ω) + θ
  simp_rw [hdecomp, Finset.sum_add_distrib, ← Finset.mul_sum]
  change (θ * Ssum + ∑ i : Fin n, centeredIncr1D X (fun s ↦ θ * f s) Δ i ω *
      (√Δ * ∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s)) / Ssum =
    (∑ i : Fin n, w i * centeredIncr1D X (fun s ↦ θ * f s) Δ i ω) + θ
  rw [add_div, mul_div_cancel_right₀ θ hS_pos.ne', Finset.sum_div]
  have hcomm : (∑ i : Fin n, w i * centeredIncr1D X (fun s ↦ θ * f s) Δ i ω) =
      ∑ i : Fin n, centeredIncr1D X (fun s ↦ θ * f s) Δ i ω *
        (√Δ * ∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) / Ssum := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [w]
    ring
  linarith

end MseEstimator

/-! ### `lemma:S_hat_dist`: projection matrix, singular Gaussian law, and `χ²_{n-1}` reduction -/

section SHatDist

/-- Symmetry of the rank-1 projection matrix `H = estProjMatrix1D f n Δ`. -/
theorem isSymm_estProjMatrix1D (f : ℝ → ℝ) (n : ℕ) (Δ : ℝ) :
    (estProjMatrix1D f n Δ).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, estProjMatrix1D_apply, mul_comm]

/-- Idempotence `H * H = H` of `estProjMatrix1D f n Δ` when `driftBasisVec f n Δ ≠ 0`. -/
theorem estProjMatrix1D_mul_self (f : ℝ → ℝ) (n : ℕ) (Δ : ℝ)
    (hZ : driftBasisVec f n Δ ≠ 0) :
    estProjMatrix1D f n Δ * estProjMatrix1D f n Δ = estProjMatrix1D f n Δ := by
  have hnorm : ‖driftBasisVec f n Δ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hZ)
  have hsum_sq : ∑ k : Fin n, driftBasisVec f n Δ k ^ 2 = ‖driftBasisVec f n Δ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  ext i j
  simp only [Matrix.mul_apply, estProjMatrix1D_apply]
  have hterm : ∀ k : Fin n,
      (driftBasisVec f n Δ i * driftBasisVec f n Δ k / ‖driftBasisVec f n Δ‖ ^ 2) *
          (driftBasisVec f n Δ k * driftBasisVec f n Δ j / ‖driftBasisVec f n Δ‖ ^ 2) =
        ((driftBasisVec f n Δ i * driftBasisVec f n Δ j) /
          (‖driftBasisVec f n Δ‖ ^ 2) ^ 2) * driftBasisVec f n Δ k ^ 2 := fun k ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum, hsum_sq]
  field_simp [hnorm]

/-- Symmetry of the complementary projection matrix `1 - estProjMatrix1D f n Δ`. -/
theorem isSymm_one_sub_estProjMatrix1D (f : ℝ → ℝ) (n : ℕ) (Δ : ℝ) :
    (1 - estProjMatrix1D f n Δ).IsSymm :=
  Matrix.isSymm_one.sub (isSymm_estProjMatrix1D f n Δ)

/-- Idempotence `(1 - H) * (1 - H) = 1 - H` when `driftBasisVec f n Δ ≠ 0`. -/
theorem one_sub_estProjMatrix1D_mul_self (f : ℝ → ℝ) (n : ℕ) (Δ : ℝ)
    (hZ : driftBasisVec f n Δ ≠ 0) :
    (1 - estProjMatrix1D f n Δ) * (1 - estProjMatrix1D f n Δ) =
      1 - estProjMatrix1D f n Δ := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    estProjMatrix1D_mul_self f n Δ hZ]
  abel

/-- Positive semidefiniteness of `1 - estProjMatrix1D f n Δ` when `driftBasisVec f n Δ ≠ 0`. -/
theorem posSemidef_one_sub_estProjMatrix1D (f : ℝ → ℝ) (n : ℕ) (Δ : ℝ)
    (hZ : driftBasisVec f n Δ ≠ 0) :
    (1 - estProjMatrix1D f n Δ).PosSemidef := by
  have hsymm := isSymm_one_sub_estProjMatrix1D f n Δ
  have hidem := one_sub_estProjMatrix1D_mul_self f n Δ hZ
  have hsq : (1 - estProjMatrix1D f n Δ)ᴴ * (1 - estProjMatrix1D f n Δ) =
      1 - estProjMatrix1D f n Δ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hsymm.eq, hidem]
  rw [← hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Annihilation `(1 - H) Z = 0` of the drift basis vector `Z = driftBasisVec f n Δ`. -/
theorem one_sub_estProjMatrix1D_toEuclideanLin_driftBasisVec (f : ℝ → ℝ) (n : ℕ) (Δ : ℝ)
    (hZ : driftBasisVec f n Δ ≠ 0) :
    (1 - estProjMatrix1D f n Δ).toEuclideanLin (driftBasisVec f n Δ) = 0 := by
  have hnorm : ‖driftBasisVec f n Δ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hZ)
  have hsum_sq : ∑ j : Fin n, driftBasisVec f n Δ j ^ 2 = ‖driftBasisVec f n Δ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  ext i
  simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, PiLp.zero_apply,
    Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct,
    estProjMatrix1D_apply]
  have hterm : (∑ j : Fin n,
      (driftBasisVec f n Δ i * driftBasisVec f n Δ j / ‖driftBasisVec f n Δ‖ ^ 2) *
        driftBasisVec f n Δ j) =
      (driftBasisVec f n Δ i / ‖driftBasisVec f n Δ‖ ^ 2) *
        ∑ j : Fin n, driftBasisVec f n Δ j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hterm, hsum_sq, div_mul_cancel₀ _ hnorm, sub_self]

/-- Matrix representation `ξ̂ = (1 - H) ξ` of `estCenteredIncr1D` when `0 < Δ`. -/
theorem estCenteredIncr1D_eq_one_sub_estProjMatrix1D {Ω : Type*} (X : ℝ → Ω → ℝ)
    (f : ℝ → ℝ) (n : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) (ω : Ω) :
    estCenteredIncr1D X f n Δ ω =
      (1 - estProjMatrix1D f n Δ).toEuclideanLin
        (WithLp.toLp 2 fun i : Fin n ↦ normIncr1D X Δ i ω) := by
  have hsqrt_ne : √Δ ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  have htheta : mseDriftEst1D X f n Δ ω =
      (∑ j : Fin n, driftBasisVec f n Δ j * normIncr1D X Δ j ω) /
        ‖driftBasisVec f n Δ‖ ^ 2 := by
    rw [mseDriftEst1D_apply, norm_sq_driftBasisVec f n hΔ]
    have hnum : (∑ j : Fin n, (X (((j + 1 : ℕ) : ℝ) * Δ) ω - X ((j : ℝ) * Δ) ω) *
          (∫ s in ((j : ℝ) * Δ)..(((j + 1 : ℕ) : ℝ) * Δ), f s)) =
        Δ * ∑ j : Fin n, driftBasisVec f n Δ j * normIncr1D X Δ j ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [driftBasisVec_apply, normIncr1D_apply]
      field_simp [hsqrt_ne]
      rw [Real.sq_sqrt hΔ.le]
      ring
    rw [hnum]
    field_simp [hΔ.ne']
  ext i
  simp only [estCenteredIncr1D_apply, htheta, Matrix.toLpLin_apply, PiLp.toLp_apply,
    Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct,
    estProjMatrix1D_apply]
  congr 1
  rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Action of `(1 - H)` as the orthogonal projection onto `(ℝ ∙ Z)ᗮ`. -/
theorem one_sub_estProjMatrix1D_toEuclideanLin_eq_starProjection (f : ℝ → ℝ) (n : ℕ) (Δ : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (1 - estProjMatrix1D f n Δ).toEuclideanLin v =
      (ℝ ∙ driftBasisVec f n Δ)ᗮ.starProjection v := by
  let Z := driftBasisVec f n Δ
  have hadd := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ Z) v
  have hproj : (ℝ ∙ Z).starProjection v = (estProjMatrix1D f n Δ).toEuclideanLin v := by
    rw [Submodule.starProjection_singleton]
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, RCLike.ofReal_real_eq_id, id_eq, Matrix.toLpLin_apply, PiLp.toLp_apply,
      Matrix.mulVec, dotProduct, estProjMatrix1D_apply, Z]
    rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  ext i
  have hi := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) hadd
  simp only [PiLp.add_apply, hproj, Matrix.toLpLin_apply] at hi
  simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.sub_mulVec,
    Matrix.one_mulVec, Pi.sub_apply]
  linarith

/-- Orthogonal-projection characterization of `estCenteredIncr1D` both on `normIncr1D` and on
the unknown-parameter centered increments `centeredIncr1D`. -/
theorem estCenteredIncr1D_eq_starProjection_centeredIncr {Ω : Type*}
    {X : ℝ → Ω → ℝ} {x₀ : Ω → ℝ} {f : ℝ → ℝ} {θ σ Δ : ℝ} {W : ℝ≥0 → Ω → ℝ} {n : ℕ}
    (hX : IsTimeDriftSDE1D X x₀ (fun s ↦ θ * f s) σ W)
    (hΔ : 0 < Δ) (ω : Ω) :
    estCenteredIncr1D X f n Δ ω =
      (ℝ ∙ driftBasisVec f n Δ)ᗮ.starProjection
        (WithLp.toLp 2 fun i : Fin n ↦ centeredIncr1D X (fun s ↦ θ * f s) Δ i ω) := by
  rw [estCenteredIncr1D_eq_one_sub_estProjMatrix1D X f n hΔ ω,
    one_sub_estProjMatrix1D_toEuclideanLin_eq_starProjection f n Δ]
  have hvec : (WithLp.toLp 2 fun i : Fin n ↦ normIncr1D X Δ i ω) =
      θ • driftBasisVec f n Δ +
        WithLp.toLp 2 fun i : Fin n ↦ centeredIncr1D X (fun s ↦ θ * f s) Δ i ω := by
    ext i
    simpa using normIncr1D_linear_decomp hX hΔ n i ω
  rw [hvec, map_add, map_smul,
    Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero, zero_add]

/-- **`lemma:S_hat_dist` (part 1)**: the estimated centered increment vector `ξ̂` has degenerate
multivariate Gaussian law `N(0, σ² (1 - H))` under `P`. -/
theorem hasLaw_estCenteredIncr1D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {x₀ : Ω → ℝ} {f : ℝ → ℝ} {θ σ Δ : ℝ} {W : ℝ≥0 → Ω → ℝ} {n : ℕ}
    (hX : IsTimeDriftSDE1D X x₀ (fun s ↦ θ * f s) σ W) (hW : IsPreBrownianReal W P)
    (hΔ : 0 < Δ) (hZ : driftBasisVec f n Δ ≠ 0) :
    HasLaw (estCenteredIncr1D X f n Δ)
      (multivariateGaussian 0 (σ ^ 2 • (1 - estProjMatrix1D f n Δ))) P := by
  let Pmat : Matrix (Fin n) (Fin n) ℝ := 1 - estProjMatrix1D f n Δ
  have hvec := hasLaw_centeredIncr1D_vec hX hW hΔ n
  have hpsd : (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have haff : HasLaw (fun z : EuclideanSpace ℝ (Fin n) ↦ Pmat.toEuclideanLin z + 0)
      (multivariateGaussian (Pmat.toEuclideanLin 0 + 0)
        (Pmat * (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * Pmatᵀ))
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) :=
    ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian 0 hpsd Pmat 0⟩
  have hcomp := haff.comp hvec
  have hmean : Pmat.toEuclideanLin 0 + 0 = 0 := by simp
  have hcov : Pmat * (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * Pmatᵀ = σ ^ 2 • Pmat := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      (isSymm_one_sub_estProjMatrix1D f n Δ).eq,
      one_sub_estProjMatrix1D_mul_self f n Δ hZ]
  rw [hmean, hcov] at hcomp
  refine hcomp.congr (.of_forall fun ω ↦ ?_)
  simp only [Function.comp_apply, add_zero, Pmat]
  rw [one_sub_estProjMatrix1D_toEuclideanLin_eq_starProjection f n Δ,
    ← estCenteredIncr1D_eq_starProjection_centeredIncr hX hΔ ω]

/-- Existence of an orthonormal basis matrix `C ∈ ℝ^{n × (n-1)}` of `(ℝ ∙ Z)ᗮ` satisfying
`Cᵀ * C = 1` and `C * Cᵀ = 1 - estProjMatrix1D f n Δ` (matching the SVD choice `C = U D^{-1/2}`
described on L428 of `main_arxiv.tex`). -/
theorem exists_orthonormal_factor_one_sub_estProjMatrix1D (f : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (Δ : ℝ) (hZ : driftBasisVec f n Δ ≠ 0) :
    ∃ C : Matrix (Fin n) (Fin (n - 1)) ℝ,
      Cᵀ * C = 1 ∧ C * Cᵀ = 1 - estProjMatrix1D f n Δ := by
  have hfin : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let b : OrthonormalBasis (Fin (n - 1)) ℝ (ℝ ∙ driftBasisVec f n Δ)ᗮ :=
    OrthonormalBasis.fromOrthogonalSpanSingleton (n - 1) hZ
  let C : Matrix (Fin n) (Fin (n - 1)) ℝ := Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ (Fin n)) i
  refine ⟨C, ?_, ?_⟩
  · ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, C, Matrix.of_apply]
    have hinner : inner ℝ (b j) (b k) = if j = k then 1 else 0 :=
      orthonormal_iff_ite.mp b.orthonormal j k
    rw [Submodule.coe_inner, PiLp.inner_apply] at hinner
    simpa [RCLike.inner_apply, mul_comm] using hinner
  · have hproj := b.starProjection_eq_sum_rankOne
    ext i l
    have hl : (1 - estProjMatrix1D f n Δ) i l =
        ((1 - estProjMatrix1D f n Δ).toEuclideanLin (EuclideanSpace.single l 1)) i := by
      rw [Matrix.toLpLin_apply, PiLp.toLp_apply, PiLp.ofLp_single,
        Matrix.mulVec_single_one]
      rfl
    rw [hl, one_sub_estProjMatrix1D_toEuclideanLin_eq_starProjection f n Δ, hproj]
    have hsum_eval :
        ((∑ j : Fin (n - 1), InnerProductSpace.rankOne ℝ
            (b j : EuclideanSpace ℝ (Fin n)) (b j : EuclideanSpace ℝ (Fin n)))
          (EuclideanSpace.single l 1)) i =
        ∑ j : Fin (n - 1), (b j : EuclideanSpace ℝ (Fin n)) l *
          (b j : EuclideanSpace ℝ (Fin n)) i := by
      rw [FunLike.coe_sum, Finset.sum_apply]
      have hcoord : ∀ v : EuclideanSpace ℝ (Fin n), v i = v.ofLp i := fun _ ↦ rfl
      rw [hcoord, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_right]
    rw [hsum_eval]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, C, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **`lemma:S_hat_dist` (part 2)**: for any `C ∈ ℝ^{n × (n-1)}` satisfying `Cᵀ * C = 1` and
`C * Cᵀ = 1 - H` (for `2 ≤ n`), the projected quadratic form `‖Cᵀ ξ̂‖² / σ²` follows the central
chi-squared distribution `χ²_{n-1}`. -/
theorem hasLaw_norm_sq_mulVec_estCenteredIncr1D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {x₀ : Ω → ℝ} {f : ℝ → ℝ} {θ σ Δ : ℝ} {W : ℝ≥0 → Ω → ℝ} {n : ℕ}
    {C : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hX : IsTimeDriftSDE1D X x₀ (fun s ↦ θ * f s) σ W) (hW : IsPreBrownianReal W P)
    (hΔ : 0 < Δ) (hσ : σ ≠ 0) (hZ : driftBasisVec f n Δ ≠ 0)
    (hCtC : Cᵀ * C = 1) (hCCt : C * Cᵀ = 1 - estProjMatrix1D f n Δ) :
    HasLaw (fun ω ↦
        ∑ j : Fin (n - 1), (Cᵀ *ᵥ (estCenteredIncr1D X f n Δ ω : Fin n → ℝ)) j ^ 2 / σ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure ((n - 1 : ℕ) : ℝ)) P := by
  have hest := hasLaw_estCenteredIncr1D hX hW hΔ hZ
  have hpsd : (σ ^ 2 • (1 - estProjMatrix1D f n Δ)).PosSemidef :=
    (posSemidef_one_sub_estProjMatrix1D f n Δ hZ).smul (sq_nonneg σ)
  let L : Matrix (Fin (n - 1)) (Fin n) ℝ := σ⁻¹ • Cᵀ
  have haff : HasLaw (fun z : EuclideanSpace ℝ (Fin n) ↦ L.toEuclideanLin z + 0)
      (multivariateGaussian (L.toEuclideanLin 0 + 0)
        (L * (σ ^ 2 • (1 - estProjMatrix1D f n Δ)) * Lᵀ))
      (multivariateGaussian 0 (σ ^ 2 • (1 - estProjMatrix1D f n Δ))) :=
    ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian 0 hpsd L 0⟩
  have hvec := haff.comp hest
  have hmean : L.toEuclideanLin 0 + 0 = 0 := by simp
  have hcov : L * (σ ^ 2 • (1 - estProjMatrix1D f n Δ)) * Lᵀ = 1 := by
    have hinv : σ⁻¹ * (σ ^ 2 * σ⁻¹) = 1 := by field_simp [hσ]
    have hprod : Cᵀ * (1 - estProjMatrix1D f n Δ) * C = 1 := by
      rw [← hCCt, ← Matrix.mul_assoc, hCtC, Matrix.one_mul, hCtC]
    simp only [L, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hinv, one_smul, hprod]
  rw [hmean, hcov] at hvec
  have hsq := hvec.norm_sq_multivariateGaussian
  rw [Fintype.card_fin, nnNorm_zero, zero_pow two_ne_zero,
    TauCeti.Probability.noncentralChiSquaredMeasure_zero_noncentrality] at hsq
  refine hsq.congr (.of_forall fun ω ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [add_zero, L, Matrix.toLpLin_apply, PiLp.toLp_apply,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp [hσ]

/-- **Counterexample to the literal Moore–Penrose condition `(Cᵀ C)⁺ = I - H`
in `lemma:S_hat_dist` (L420 of `main_arxiv.tex`)**: first, for rectangular `C ∈ ℝ^{n × (n-1)}`,
`Cᵀ C` is `(n-1) × (n-1)` whereas `I - H` is `n × n`; second, even among `n × n` matrices
(`n = 2`, `Δ = 1`, `σ = 1`, `f = 1_{[0, 1]}`), the matrix `C = Matrix.of ![![0, 1], ![0, 0]]`
satisfies `(Cᵀ * C)⁺ = 1 - H` (via `LinearMap.IsMoorePenroseInverse`), yet `Cᵀ *ᵥ ξ̂ = 0`
identically so `‖Cᵀ ξ̂‖² / σ²` has law `Measure.dirac 0 ≠ chiSquaredMeasure 1`. -/
theorem moorePenrose_literal_condition_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ℝ → Ω → ℝ) (x₀ : Ω → ℝ) (f : ℝ → ℝ) (W : ℝ≥0 → Ω → ℝ)
      (C : Matrix (Fin 2) (Fin 2) ℝ),
      IsTimeDriftSDE1D X x₀ (fun s ↦ (0 : ℝ) * f s) 1 W ∧
      IsPreBrownianReal W P ∧
      driftBasisVec f 2 1 ≠ 0 ∧
      LinearMap.IsMoorePenroseInverse
        (Cᵀ * C).toEuclideanLin (1 - estProjMatrix1D f 2 1).toEuclideanLin ∧
      ¬ HasLaw (fun ω ↦
          ∑ j : Fin 2, (Cᵀ *ᵥ (estCenteredIncr1D X f 2 1 ω : Fin 2 → ℝ)) j ^ 2 / (1 : ℝ) ^ 2)
        (TauCeti.Probability.chiSquaredMeasure ((2 - 1 : ℕ) : ℝ)) P := by
  obtain ⟨Ω, mΩ, P, Wvec, hWvec⟩ := ProbabilityTheory.exists_isStandardBrownianVec 1
  let _ : MeasurableSpace Ω := mΩ
  have hprobP : IsProbabilityMeasure P := hWvec.isProbabilityMeasure
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ Wvec t ω 0
  have hW : IsPreBrownianReal W P := hWvec.coord_preBrownian 0
  let X : ℝ → Ω → ℝ := fun t ω ↦ W t.toNNReal ω
  let x₀ : Ω → ℝ := fun _ ↦ 0
  let f : ℝ → ℝ := Set.indicator (Icc (0 : ℝ) 1) (fun _ ↦ 1)
  have hX : IsTimeDriftSDE1D X x₀ (fun s ↦ (0 : ℝ) * f s) 1 W := by
    rw [isTimeDriftSDE1D_iff]
    refine ⟨fun _ _ _ _ ↦ by simp, fun t _ ω ↦ ?_⟩
    simp [X, x₀]
  have hf0 : ∫ s in (0 : ℝ)..1, f s = 1 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hsub : Ioc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self
    rw [MeasureTheory.setIntegral_indicator measurableSet_Icc, Set.inter_eq_left.mpr hsub]
    simp
  have hf1 : ∫ s in (1 : ℝ)..2, f s = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    have hdisj : Ioc (1 : ℝ) 2 ∩ Icc (0 : ℝ) 1 = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, mem_Icc, mem_empty_iff_false, iff_false]
      intro hx
      linarith [hx.1.1, hx.2.2]
    rw [MeasureTheory.setIntegral_indicator measurableSet_Icc, hdisj]
    simp
  have hZ0 : driftBasisVec f 2 1 0 = 1 := by
    rw [driftBasisVec_apply]
    simp [hf0]
  have hZ1 : driftBasisVec f 2 1 1 = 0 := by
    rw [driftBasisVec_apply]
    have h12 : (((1 : Fin 2) : ℝ) * 1) = 1 ∧ ((((1 : Fin 2) : ℕ) + 1 : ℕ) : ℝ) * 1 = 2 := by
      norm_num
    rw [h12.1]
    change (∫ s in (1 : ℝ)..((((1 + 1 : ℕ) : ℝ) * 1)), f s) / √1 = 0
    norm_num [hf1]
  have hZ_ne : driftBasisVec f 2 1 ≠ 0 := by
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [hZ0, PiLp.zero_apply] at h
    exact one_ne_zero h
  have hZ_norm : ‖driftBasisVec f 2 1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hZ0, hZ1]
    norm_num
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  have h1mH : 1 - estProjMatrix1D f 2 1 = Matrix.of ![![(0 : ℝ), 0], ![0, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j
    · change (1 : ℝ) - estProjMatrix1D f 2 1 0 0 = 0
      rw [estProjMatrix1D_apply, hZ0, hZ_norm]
      norm_num
    · change (0 : ℝ) - estProjMatrix1D f 2 1 0 1 = 0
      rw [estProjMatrix1D_apply, hZ1]
      norm_num
    · change (0 : ℝ) - estProjMatrix1D f 2 1 1 0 = 0
      rw [estProjMatrix1D_apply, hZ1]
      norm_num
    · change (1 : ℝ) - estProjMatrix1D f 2 1 1 1 = 1
      rw [estProjMatrix1D_apply, hZ1]
      norm_num
  have hCtC : Cᵀ * C = 1 - estProjMatrix1D f 2 1 := by
    rw [h1mH]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [C, Matrix.mul_apply, Fin.sum_univ_two]
  have hMP : LinearMap.IsMoorePenroseInverse
      (Cᵀ * C).toEuclideanLin (1 - estProjMatrix1D f 2 1).toEuclideanLin := by
    rw [hCtC]
    let Pmat := 1 - estProjMatrix1D f 2 1
    have hidem : Pmat.toEuclideanLin ∘ₗ Pmat.toEuclideanLin = Pmat.toEuclideanLin := by
      rw [← Matrix.toLpLin_mul_same, one_sub_estProjMatrix1D_mul_self f 2 1 hZ_ne]
    have hsymm : Pmat.toEuclideanLin.IsSymmetric := by
      rw [Matrix.isSymmetric_toEuclideanLin_iff, Matrix.IsHermitian,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      exact isSymm_one_sub_estProjMatrix1D f 2 1
    exact
      { comp_comp_self := by rw [hidem, hidem]
        comp_comp_self' := by rw [hidem, hidem]
        isSymmetric_comp := by rwa [hidem]
        isSymmetric_comp' := by rwa [hidem] }
  refine ⟨Ω, mΩ, P, X, x₀, f, W, C, hX, hW, hZ_ne, hMP, ?_⟩
  intro hlaw
  have hzero_fn : (fun ω : Ω ↦
      ∑ j : Fin 2, (Cᵀ *ᵥ (estCenteredIncr1D X f 2 1 ω : Fin 2 → ℝ)) j ^ 2 / (1 : ℝ) ^ 2) =
      fun _ ↦ 0 := by
    ext ω
    have hest0 : (estCenteredIncr1D X f 2 1 ω : Fin 2 → ℝ) 0 = 0 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
        (estCenteredIncr1D_eq_one_sub_estProjMatrix1D X f 2 zero_lt_one ω)
      rw [h1mH, Matrix.toLpLin_apply, PiLp.toLp_apply] at h
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    have hv : Cᵀ *ᵥ (estCenteredIncr1D X f 2 1 ω : Fin 2 → ℝ) = 0 := by
      ext j
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      fin_cases j
      · change C 0 0 * (estCenteredIncr1D X f 2 1 ω : Fin 2 → ℝ) 0 +
            C 1 0 * (estCenteredIncr1D X f 2 1 ω : Fin 2 → ℝ) 1 = 0
        simp [C]
      · change C 0 1 * (estCenteredIncr1D X f 2 1 ω : Fin 2 → ℝ) 0 +
            C 1 1 * (estCenteredIncr1D X f 2 1 ω : Fin 2 → ℝ) 1 = 0
        rw [hest0]
        simp [C]
    rw [hv]
    simp
  rw [hzero_fn] at hlaw
  have hnoatom : NullSingletonClass (TauCeti.Probability.chiSquaredMeasure ((2 - 1 : ℕ) : ℝ)) :=
    TauCeti.Probability.nullSingletonClass_chiSquaredMeasure (by norm_num)
  have h1 := hlaw.map_eq
  rw [Measure.map_const, measure_univ, one_smul] at h1
  have h0 : (Measure.dirac (0 : ℝ)) {(0 : ℝ)} =
      (TauCeti.Probability.chiSquaredMeasure ((2 - 1 : ℕ) : ℝ)) {(0 : ℝ)} :=
    congrArg (fun μ : Measure ℝ ↦ μ {0}) h1
  simp at h0

end SHatDist

/-! ### `prop:centeredstat_driftunknown`: Type I error and exact Type II separability -/

section UnknownDriftTest

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
  {x₀ : Ω → ℝ} {f : ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ}

private lemma cdf_quantile_chiSquared_sub_one {n : ℕ} {u : ℝ} (hn : 2 ≤ n) (hu : u ∈ Ioo 0 1) :
    cdf (TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 1))
      ((TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 1)).quantile u) = u := by
  have hn1_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hprob : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 1)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hn1_pos.le
  have hnoatom : NullSingletonClass (TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 1)) :=
    TauCeti.Probability.nullSingletonClass_chiSquaredMeasure hn1_pos
  exact Measure.cdf_quantile_of_noAtoms _ hu.1 hu.2

/-- Exact scaled central chi-squared law `S̃ ~ (σ² / (n - 1)) χ²_{n - 1}` of `statEst1D` under
`2 ≤ n`, `Cᵀ * C = 1`, and `C * Cᵀ = 1 - estProjMatrix1D f n Δ`. -/
theorem hasLaw_statEst1D {θ σ Δ : ℝ} {n : ℕ} {C : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hX : IsTimeDriftSDE1D X x₀ (fun s ↦ θ * f s) σ W) (hW : IsPreBrownianReal W P)
    (hΔ : 0 < Δ) (hσ : σ ≠ 0) (hn : 2 ≤ n) (hZ : driftBasisVec f n Δ ≠ 0)
    (hCtC : Cᵀ * C = 1) (hCCt : C * Cᵀ = 1 - estProjMatrix1D f n Δ) :
    HasLaw (statEst1D C X f Δ)
      ((TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 1)).map
        ((σ ^ 2 / ((n : ℝ) - 1)) * ·)) P := by
  have hchi := hasLaw_norm_sq_mulVec_estCenteredIncr1D hX hW hΔ hσ hZ hCtC hCCt
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hcast] at hchi
  have hscale : HasLaw ((σ ^ 2 / ((n : ℝ) - 1)) * ·)
      ((TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 1)).map
        ((σ ^ 2 / ((n : ℝ) - 1)) * ·))
      (TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 1)) :=
    ⟨(measurable_const_mul _).aemeasurable, rfl⟩
  refine (hscale.comp hchi).congr (.of_forall fun ω ↦ ?_)
  simp only [Function.comp_apply, statEst1D_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp [hσ]

/-- **`prop:centeredstat_driftunknown` (Type I error)**: the estimated-drift test `Υ̃` has exact
Type I error `α` under `H₀ : σ² = σ₀²` (`2 ≤ n`, `σ₀ ≠ 0`, `α ∈ (0, 1)`). -/
theorem prop_centeredstat_driftunknown_typeI {θ σ₀ α Δ : ℝ} {n : ℕ}
    {C : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hX : IsTimeDriftSDE1D X x₀ (fun s ↦ θ * f s) σ₀ W) (hW : IsPreBrownianReal W P)
    (hΔ : 0 < Δ) (hσ₀ : σ₀ ≠ 0) (hn : 2 ≤ n) (hZ : driftBasisVec f n Δ ≠ 0)
    (hCtC : Cᵀ * C = 1) (hCCt : C * Cᵀ = 1 - estProjMatrix1D f n Δ)
    (hα : α ∈ Ioo 0 1) :
    P.real {ω | testEst1DReject C f Δ σ₀ α X ω} = α := by
  have hn1_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hc_pos : 0 < σ₀ ^ 2 / ((n : ℝ) - 1) := div_pos (sq_pos_iff.mpr hσ₀) hn1_pos
  let ν := TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 1)
  have hprob : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hn1_pos.le
  have hnoatom : NullSingletonClass ν :=
    TauCeti.Probability.nullSingletonClass_chiSquaredMeasure hn1_pos
  have hlaw := hasLaw_statEst1D hX hW hΔ hσ₀ hn hZ hCtC hCCt
  have hpre : ((σ₀ ^ 2 / ((n : ℝ) - 1)) * ·) ⁻¹' Ici (thresholdEst1D n σ₀ α) =
      Ici (ν.quantile (1 - α)) := by
    ext x
    rw [mem_preimage, mem_Ici, mem_Ici, thresholdEst1D_def]
    exact mul_le_mul_iff_right₀ hc_pos
  have h1α : 1 - α ∈ Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hset : {ω | testEst1DReject C f Δ σ₀ α X ω} =
      {ω | thresholdEst1D n σ₀ α ≤ statEst1D C X f Δ ω} := by
    ext ω
    simp [testEst1DReject_iff]
  rw [hset, hlaw.measureReal_eq measurableSet_Ici]
  change (ν.map ((σ₀ ^ 2 / ((n : ℝ) - 1)) * ·)).real (Ici (thresholdEst1D n σ₀ α)) = α
  rw [measureReal_def, Measure.map_apply (measurable_const_mul _) measurableSet_Ici, hpre,
    ← measureReal_def, measureReal_congr Ioi_ae_eq_Ici.symm,
    Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_quantile_chiSquared_sub_one hn h1α]
  ring

/-- **`prop:centeredstat_driftunknown` (Type II error)**: under `σ₀ ≠ 0`, `σ ≠ 0`, `2 ≤ n`,
`α, β ∈ (0, 1)`, the Type II error `P_{σ²}(Υ̃ accepts H₀)` is at most `β` if and only if
`σ² ≥ σ₀² * (q_{χ²_{n-1}, 1-α} / q_{χ²_{n-1}, β})`. -/
theorem prop_centeredstat_driftunknown_typeII {θ σ₀ σ α β Δ : ℝ} {n : ℕ}
    {C : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hX : IsTimeDriftSDE1D X x₀ (fun s ↦ θ * f s) σ W) (hW : IsPreBrownianReal W P)
    (hΔ : 0 < Δ) (hσ₀ : σ₀ ≠ 0) (hσ : σ ≠ 0) (hn : 2 ≤ n) (hZ : driftBasisVec f n Δ ≠ 0)
    (hCtC : Cᵀ * C = 1) (hCCt : C * Cᵀ = 1 - estProjMatrix1D f n Δ)
    (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) :
    P.real {ω | ¬ testEst1DReject C f Δ σ₀ α X ω} ≤ β ↔
      σ ^ 2 ≥ σ₀ ^ 2 *
        ((TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 1)).quantile (1 - α) /
          (TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 1)).quantile β) := by
  have hn1_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hσ_pos : 0 < σ ^ 2 := sq_pos_iff.mpr hσ
  have hc_pos : 0 < σ ^ 2 / ((n : ℝ) - 1) := div_pos hσ_pos hn1_pos
  let ν := TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 1)
  have hprob : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hn1_pos.le
  have hnoatom : NullSingletonClass ν :=
    TauCeti.Probability.nullSingletonClass_chiSquaredMeasure hn1_pos
  have hstrict : StrictMonoOn (cdf ν) (Ici 0) := strictMonoOn_cdf_chiSquaredMeasure_est hn1_pos
  have hq1α_pos : 0 < ν.quantile (1 - α) :=
    quantile_chiSquaredMeasure_pos_est hn1_pos ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hx_pos : 0 < (σ₀ ^ 2 / σ ^ 2) * ν.quantile (1 - α) :=
    mul_pos (div_pos (sq_pos_iff.mpr hσ₀) hσ_pos) hq1α_pos
  have hqβ_pos : 0 < ν.quantile β := quantile_chiSquaredMeasure_pos_est hn1_pos hβ
  have hcdf_qβ : cdf ν (ν.quantile β) = β := cdf_quantile_chiSquared_sub_one hn hβ
  have hlaw := hasLaw_statEst1D hX hW hΔ hσ hn hZ hCtC hCCt
  have hpre : ((σ ^ 2 / ((n : ℝ) - 1)) * ·) ⁻¹' Iio (thresholdEst1D n σ₀ α) =
      Iio ((σ₀ ^ 2 / σ ^ 2) * ν.quantile (1 - α)) := by
    ext x
    rw [mem_preimage, mem_Iio, mem_Iio, thresholdEst1D_def, ← lt_div_iff₀' hc_pos]
    have hdiv : (σ₀ ^ 2 / ((n : ℝ) - 1)) * ν.quantile (1 - α) / (σ ^ 2 / ((n : ℝ) - 1)) =
        (σ₀ ^ 2 / σ ^ 2) * ν.quantile (1 - α) := by
      field_simp [hσ, hn1_pos.ne']
    rw [hdiv]
  have hnot_eq : {ω | ¬ testEst1DReject C f Δ σ₀ α X ω} =
      {ω | statEst1D C X f Δ ω < thresholdEst1D n σ₀ α} := by
    ext ω
    simp [testEst1DReject_iff]
  have hmeas_eq :
      P.real {ω | statEst1D C X f Δ ω < thresholdEst1D n σ₀ α} =
        cdf ν ((σ₀ ^ 2 / σ ^ 2) * ν.quantile (1 - α)) := by
    rw [hlaw.measureReal_eq measurableSet_Iio]
    change (ν.map ((σ ^ 2 / ((n : ℝ) - 1)) * ·)).real (Iio (thresholdEst1D n σ₀ α)) = _
    rw [measureReal_def, Measure.map_apply (measurable_const_mul _) measurableSet_Iio, hpre,
      ← measureReal_def, measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real]
  have hlhs : P.real {ω | ¬ testEst1DReject C f Δ σ₀ α X ω} ≤ β ↔
      (σ₀ ^ 2 / σ ^ 2) * ν.quantile (1 - α) ≤ ν.quantile β :=
    calc P.real {ω | ¬ testEst1DReject C f Δ σ₀ α X ω} ≤ β
      _ ↔ cdf ν ((σ₀ ^ 2 / σ ^ 2) * ν.quantile (1 - α)) ≤ β := by rw [hnot_eq, hmeas_eq]
      _ ↔ cdf ν ((σ₀ ^ 2 / σ ^ 2) * ν.quantile (1 - α)) ≤ cdf ν (ν.quantile β) := by rw [hcdf_qβ]
      _ ↔ (σ₀ ^ 2 / σ ^ 2) * ν.quantile (1 - α) ≤ ν.quantile β :=
          hstrict.le_iff_le hx_pos.le hqβ_pos.le
  rw [hlhs]
  constructor
  · intro hle
    change σ₀ ^ 2 * (ν.quantile (1 - α) / ν.quantile β) ≤ σ ^ 2
    rw [← mul_div_assoc, div_le_iff₀ hqβ_pos]
    have hmul := mul_le_mul_of_nonneg_right hle hσ_pos.le
    have hsimp : (σ₀ ^ 2 / σ ^ 2) * ν.quantile (1 - α) * σ ^ 2 =
        σ₀ ^ 2 * ν.quantile (1 - α) := by
      field_simp [hσ]
    linarith [hsimp]
  · intro hge
    change σ₀ ^ 2 * (ν.quantile (1 - α) / ν.quantile β) ≤ σ ^ 2 at hge
    rw [← mul_div_assoc, div_le_iff₀ hqβ_pos] at hge
    rw [show (σ₀ ^ 2 / σ ^ 2) * ν.quantile (1 - α) =
        (σ₀ ^ 2 * ν.quantile (1 - α)) / σ ^ 2 by ring, div_le_iff₀ hσ_pos]
    linarith

/-- **`prop:centeredstat_driftunknown` (Type II error, `≤` form)**: since `S̃` is atomless for
`2 ≤ n` and `σ ≠ 0`, `P_{σ²}(S̃ ≤ ẑ_α) ≤ β` obeys the same necessary and sufficient condition. -/
theorem prop_centeredstat_driftunknown_typeII_le {θ σ₀ σ α β Δ : ℝ} {n : ℕ}
    {C : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hX : IsTimeDriftSDE1D X x₀ (fun s ↦ θ * f s) σ W) (hW : IsPreBrownianReal W P)
    (hΔ : 0 < Δ) (hσ₀ : σ₀ ≠ 0) (hσ : σ ≠ 0) (hn : 2 ≤ n) (hZ : driftBasisVec f n Δ ≠ 0)
    (hCtC : Cᵀ * C = 1) (hCCt : C * Cᵀ = 1 - estProjMatrix1D f n Δ)
    (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) :
    P.real {ω | statEst1D C X f Δ ω ≤ thresholdEst1D n σ₀ α} ≤ β ↔
      σ ^ 2 ≥ σ₀ ^ 2 *
        ((TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 1)).quantile (1 - α) /
          (TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 1)).quantile β) := by
  have hn1_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hlaw := hasLaw_statEst1D hX hW hΔ hσ hn hZ hCtC hCCt
  let ν := TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 1)
  have hnoatom : NullSingletonClass ν :=
    TauCeti.Probability.nullSingletonClass_chiSquaredMeasure hn1_pos
  have hc_pos : 0 < σ ^ 2 / ((n : ℝ) - 1) := div_pos (sq_pos_iff.mpr hσ) hn1_pos
  have hsing : P {ω | statEst1D C X f Δ ω = thresholdEst1D n σ₀ α} = 0 := by
    change P ((statEst1D C X f Δ) ⁻¹' {thresholdEst1D n σ₀ α}) = 0
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton _),
      hlaw.map_eq, Measure.map_apply (measurable_const_mul _) (measurableSet_singleton _)]
    have hpre : ((σ ^ 2 / ((n : ℝ) - 1)) * ·) ⁻¹' {thresholdEst1D n σ₀ α} =
        {thresholdEst1D n σ₀ α / (σ ^ 2 / ((n : ℝ) - 1))} := by
      ext x
      simp [eq_div_iff hc_pos.ne', mul_comm]
    rw [hpre]
    exact measure_singleton _
  have hset_ae :
      ({ω | statEst1D C X f Δ ω ≤ thresholdEst1D n σ₀ α} : Set Ω) =ᵐ[P]
        {ω | ¬ testEst1DReject C f Δ σ₀ α X ω} := by
    have hne : ∀ᵐ ω ∂P, statEst1D C X f Δ ω ≠ thresholdEst1D n σ₀ α :=
      ae_iff.mpr (by simpa only [not_not] using hsing)
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hne] with ω hω
    rw [testEst1DReject_iff, not_le]
    exact ⟨fun h ↦ lt_of_le_of_ne h hω, fun h ↦ h.le⟩
  rw [measureReal_congr hset_ae]
  exact prop_centeredstat_driftunknown_typeII hX hW hΔ hσ₀ hσ hn hZ hCtC hCCt hα hβ

end UnknownDriftTest

end Papers.arxiv_2307_10888
