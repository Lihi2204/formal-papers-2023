module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hudson, Xingjie Helen Li, "Dynamical
   properties of coarse-grained linear SDEs", arXiv:2302.06535v2,
   https://arxiv.org/abs/2302.06535. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2302_06535.Basic

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Continuity

/-!
# Mori–Zwanzig Reduction, Exact Coarse-Graining Equivalence, and Equilibrium Statistics

Pathwise Mori–Zwanzig block elimination, asymptotic memory-kernel improper integrals, statistical
equivalence of split and merged rescaled Markovian noise, Hurwitz stability and continuous Lyapunov
identities, exact coarse-graining eigenspace equivalence, and uniqueness, ergodicity, and
pushforward agreement of Gaussian equilibrium laws over arbitrary finite index types over `ℝ` under
standard Lean axioms.

## Main declarations

- `posDef_isHurwitzStable_neg`, `lyapunov_cgRescaling_mul_cgEffectiveDrift`,
  `lyapunov_neg_cgRescaling_mul_cgEffectiveDrift`, `isHurwitzStable_neg_cgDirectDrift`,
  `isHurwitzStable_neg_cgEffectiveDrift`, `isHurwitzStable_neg_cgRescaling_mul_cgEffectiveDrift`,
  `isHurwitzStable_neg_cgEffectiveDrift_mul_cgRescaling`.
- `cgBlock_from_fullSDE`, `cgPathwiseStochConv`, `cgPathwiseStochConv_eq_integral_deriv`,
  `cgOrth_duhamel_solution`, `cgMoriZwanzig_elimination`, `integral_Ici_cgMemoryKernel_zero`,
  `integral_Ici_cgMemoryKernel_first`, `integral_Ici_cgNoiseKernel_zero`,
  `integral_Ici_cgNoiseKernel_first`, `cgApp2SplitDiffusion`, `cgApp2MergedDiffusion`,
  `cgApp2_noiseCovariance_eq`, `cgApp2_noiseCovariance_eq_smul_cgRescaling`, `cgApp2_noiseLaw_eq`.
- `RowsSpanEigenvectors`, `cgEquivalence_tfae`, `thm_equivalenceLemma`,
  `cgEquivalence_intrinsic_tfae`, `cgRescaling_eq_one_of_rowsSpanEigenvectors`,
  `cgAutocovApp1_eq_cgAutocovFull_of_rowsSpanEigenvectors`,
  `cgAutocovApp2_eq_cgAutocovFull_of_rowsSpanEigenvectors`.
- `fullEquilibriumMeasure`, `app0EquilibriumMeasure`, `app1EquilibriumMeasure`,
  `app2EquilibriumMeasure`, `infiniteControllabilityGramian_app0`,
  `infiniteControllabilityGramian_app1`, `infiniteControllabilityGramian_app2`,
  `lyapunov_stationary_app0_iff`, `lyapunov_stationary_app1_iff`, `lyapunov_stationary_app2_iff`,
  `cgMemoryDrift`, `tendsto_cgMemoryDrift_atTop_zero`, `tendsto_app0_equilibrium`,
  `tendsto_app1_equilibrium`, `tendsto_app2_equilibrium`,
  `app1EquilibriumMeasure_eq_map_fullEquilibriumMeasure`,
  `app2EquilibriumMeasure_eq_map_fullEquilibriumMeasure`,
  `app0EquilibriumMeasure_eq_map_fullEquilibriumMeasure_iff`.

## Source correspondence

Corresponds to `LinearCG_MMS_accepted.tex`:
- Section 2.2–2.3, `\eqref{eq:SDE_block}`, `\eqref{eq:SDE_block_zetageneralsoln}`,
  `\eqref{eq:XiCGEqn}`: `cgBlock_from_fullSDE`, `cgOrth_duhamel_solution`,
  `cgMoriZwanzig_elimination`.
- Section 3.1–3.2, `\eqref{eq:ItoApplication}`, improper integrals `I₁, I₂, J₁, J₂`,
  `\eqref{Approx_eq2}`, `\eqref{Approx_eq3'}`: `cgPathwiseStochConv`,
  `cgPathwiseStochConv_eq_integral_deriv`, `integral_Ici_cgMemoryKernel*`,
  `integral_Ici_cgNoiseKernel*`, `cgApp2_noiseCovariance_eq`, `cgApp2_noiseLaw_eq`.
- Section 4.1, Proposition 1, Lemma 2,
  and Appendix A.1: `RowsSpanEigenvectors`, `cgEquivalence_tfae`,
  `thm_equivalenceLemma`, `fullEquilibriumMeasure`, `app0EquilibriumMeasure`,
  `app1EquilibriumMeasure`, `app2EquilibriumMeasure`, `tendsto_app*_equilibrium`,
  `app*EquilibriumMeasure_eq_map_fullEquilibriumMeasure*`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2302_06535
open Filter MeasureTheory ProbabilityTheory Topology Matrix
open scoped InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

private lemma posDef_isSymm {κ : Type*} {M : Matrix κ κ ℝ} (hM : M.PosDef) : M.IsSymm := by
  rw [Matrix.IsSymm]
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian
private lemma posDef_isUnit_det {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℝ}
    (hM : M.PosDef) : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
private lemma posDef_vecMul_injective {κ : Type*} [Fintype κ] {M : Matrix κ κ ℝ}
    (hM : M.PosDef) : Function.Injective M.vecMul := by
  have hfun : M.vecMul = M.mulVec := by
    ext x i; rw [← Matrix.mulVec_transpose, (posDef_isSymm hM).eq]
  exact hfun ▸ hM.mulVec_injective

/-! ### 1. Continuous Lyapunov Equations and Hurwitz Stability -/

section HurwitzAndLyapunov
/-- If a real symmetric matrix `M` is positive definite, then `-M` is Hurwitz stable. -/
theorem posDef_isHurwitzStable_neg {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℝ}
    (hM : M.PosDef) : (-M).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]; intro z v hv hmv
  have hMv : M.map (algebraMap ℝ ℂ) *ᵥ v = (-z) • v := by
    have hmap : (-M).map (algebraMap ℝ ℂ) = -(M.map (algebraMap ℝ ℂ)) := by ext i j; simp
    rw [hmap, Matrix.neg_mulVec, neg_eq_iff_eq_neg, ← neg_smul] at hmv; exact hmv
  let u : κ → ℝ := fun i ↦ (v i).re; let w : κ → ℝ := fun i ↦ (v i).im
  have hquad_re : (star v ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ v)).re =
      u ⬝ᵥ (M *ᵥ u) + w ⬝ᵥ (M *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, RCLike.star_def,
      Complex.re_sum, Finset.mul_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.coe_algebraMap, Complex.ofReal_re, Complex.ofReal_im, u, w]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hnorm_re : (star v ⬝ᵥ v).re = u ⬝ᵥ u + w ⬝ᵥ w := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, u, w]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hnorm_im : (star v ⬝ᵥ v).im = 0 := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.im_sum, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    exact Finset.sum_eq_zero fun i _ ↦ by ring
  have hquad_rhs : (star v ⬝ᵥ ((-z) • v)).re = (-z.re) * (u ⬝ᵥ u + w ⬝ᵥ w) := by
    rw [dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.neg_re, Complex.neg_im, hnorm_re,
      hnorm_im, mul_zero, sub_zero]
  have huw : u ≠ 0 ∨ w ≠ 0 := by
    by_contra hcon; push Not at hcon; apply hv
    ext i; exact Complex.ext (congrFun hcon.1 i) (congrFun hcon.2 i)
  have h1pos {x : κ → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
    simpa [star_trivial] using (Matrix.PosDef.one (n := κ) (R := ℝ)).dotProduct_mulVec_pos hx
  have h1nn (x : κ → ℝ) : 0 ≤ x ⬝ᵥ x := by
    simpa [star_trivial] using
      (Matrix.PosDef.one (n := κ) (R := ℝ)).posSemidef.dotProduct_mulVec_nonneg x
  have hquad_pos : 0 < u ⬝ᵥ (M *ᵥ u) + w ⬝ᵥ (M *ᵥ w) := by
    rcases huw with hu | hw
    · linarith [show 0 < u ⬝ᵥ (M *ᵥ u) by simpa [star_trivial] using hM.dotProduct_mulVec_pos hu,
        show 0 ≤ w ⬝ᵥ (M *ᵥ w) by
          simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg w]
    · linarith [show 0 ≤ u ⬝ᵥ (M *ᵥ u) by
          simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg u,
        show 0 < w ⬝ᵥ (M *ᵥ w) by simpa [star_trivial] using hM.dotProduct_mulVec_pos hw]
  have hnorm_pos : 0 < u ⬝ᵥ u + w ⬝ᵥ w := by
    rcases huw with hu | hw <;> [linarith [h1pos hu, h1nn w]; linarith [h1nn u, h1pos hw]]
  have hlhs_eq : (star v ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ v)).re = (star v ⬝ᵥ ((-z) • v)).re := by
    rw [hMv]
  rw [hquad_re, hquad_rhs] at hlhs_eq
  linarith [(mul_pos_iff_of_pos_right hnorm_pos).mp (hlhs_eq ▸ hquad_pos)]
/-- Hurwitz stability of `-cgDirectDrift A Φ` when `A.PosDef` and `Φ * Φᵀ = 1`. -/
theorem isHurwitzStable_neg_cgDirectDrift {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) :
    (-cgDirectDrift A Φ).IsHurwitzStable :=
  posDef_isHurwitzStable_neg (posDef_cgDirectDrift hA hΦ)

section EffectiveHurwitz
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
/-- Hurwitz stability of `-cgEffectiveDrift A Φ` when `A.PosDef` and `Φ * Φᵀ = 1`. -/
theorem isHurwitzStable_neg_cgEffectiveDrift {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) : (-cgEffectiveDrift A Φ).IsHurwitzStable :=
  posDef_isHurwitzStable_neg (posDef_cgEffectiveDrift hA hΦ)
/-- Continuous Lyapunov identity `(C * B) * B⁻¹ + B⁻¹ * (C * B)ᵀ = 2 • C`. -/
theorem lyapunov_cgRescaling_mul_cgEffectiveDrift {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) :
    (cgRescaling A Φ * cgEffectiveDrift A Φ) * (cgEffectiveDrift A Φ)⁻¹ +
      (cgEffectiveDrift A Φ)⁻¹ * (cgRescaling A Φ * cgEffectiveDrift A Φ)ᵀ =
      (2 : ℝ) • cgRescaling A Φ := by
  let B := cgEffectiveDrift A Φ; let C := cgRescaling A Φ
  have hBdet : IsUnit B.det := posDef_isUnit_det (posDef_cgEffectiveDrift hA hΦ)
  rw [Matrix.mul_assoc, Matrix.transpose_mul, (isSymm_cgEffectiveDrift Φ (posDef_isSymm hA)).eq,
    (isSymm_cgRescaling Φ (posDef_isSymm hA)).eq, ← Matrix.mul_assoc B⁻¹ B C,
    Matrix.mul_nonsing_inv B hBdet, Matrix.nonsing_inv_mul B hBdet, Matrix.mul_one,
    Matrix.one_mul, ← two_smul ℝ C]
/-- Negated continuous Lyapunov identity `(-(C * B)) * B⁻¹ + B⁻¹ * (-(C * B))ᵀ = -(2 • C)`. -/
theorem lyapunov_neg_cgRescaling_mul_cgEffectiveDrift {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) :
    (-(cgRescaling A Φ * cgEffectiveDrift A Φ)) * (cgEffectiveDrift A Φ)⁻¹ +
      (cgEffectiveDrift A Φ)⁻¹ * (-(cgRescaling A Φ * cgEffectiveDrift A Φ))ᵀ =
      -((2 : ℝ) • cgRescaling A Φ) := by
  rw [Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, ← neg_add,
    lyapunov_cgRescaling_mul_cgEffectiveDrift hA hΦ]
/-- Hurwitz stability of `-(cgRescaling A Φ * cgEffectiveDrift A Φ)`. -/
theorem isHurwitzStable_neg_cgRescaling_mul_cgEffectiveDrift {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) :
    (-(cgRescaling A Φ * cgEffectiveDrift A Φ)).IsHurwitzStable := by
  let C := cgRescaling A Φ; let B := cgEffectiveDrift A Φ; let R := CFC.sqrt C; let S := R * B * R
  have hC : C.PosDef := posDef_cgRescaling hA hΦ
  have hR : R.PosDef := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).posDef_iff_isUnit.mpr
    (hC.isStrictlyPositive.isUnit_cfcSqrt C)
  have hS : S.PosDef := by
    dsimp [S]; nth_rw 2 [← (posDef_isSymm hR).eq]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posDef_cgEffectiveDrift hA hΦ).mul_mul_conjTranspose_same (posDef_vecMul_injective hR)
  have hconj : C * B = R * S * R⁻¹ := by
    calc C * B = (R * R) * B * (R * R⁻¹) := by
          rw [CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg,
            Matrix.mul_nonsing_inv R (posDef_isUnit_det hR), Matrix.mul_one]
      _ = R * S * R⁻¹ := by dsimp [S]; simp only [Matrix.mul_assoc]
  have hchar : (-(C * B)).charpoly = (-S).charpoly := by
    rw [hconj, ← Matrix.neg_mul, ← Matrix.mul_neg, Matrix.charpoly_mul_comm (R * (-S)) R⁻¹,
      ← Matrix.mul_assoc, Matrix.nonsing_inv_mul R (posDef_isUnit_det hR), Matrix.one_mul]
  rw [Matrix.isHurwitzStable_iff, hchar]
  exact Matrix.isHurwitzStable_iff.mp (posDef_isHurwitzStable_neg hS)
/-- Hurwitz stability of `-(cgEffectiveDrift A Φ * cgRescaling A Φ)`. -/
theorem isHurwitzStable_neg_cgEffectiveDrift_mul_cgRescaling {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) :
    (-(cgEffectiveDrift A Φ * cgRescaling A Φ)).IsHurwitzStable := by
  have htr : -(cgEffectiveDrift A Φ * cgRescaling A Φ) =
      (-(cgRescaling A Φ * cgEffectiveDrift A Φ))ᵀ := by
    rw [Matrix.transpose_neg, Matrix.transpose_mul,
      (isSymm_cgRescaling Φ (posDef_isSymm hA)).eq,
      (isSymm_cgEffectiveDrift Φ (posDef_isSymm hA)).eq]
  rw [htr, Matrix.isHurwitzStable_transpose_iff]
  exact isHurwitzStable_neg_cgRescaling_mul_cgEffectiveDrift hA hΦ
end EffectiveHurwitz
end HurwitzAndLyapunov

/-! ### 2. Mori–Zwanzig Pathwise Reduction, Memory-Kernel Integrals, and Noise Equivalence -/

section MoriZwanzigAndApproximations
private lemma continuous_exp_smul_mat {μ : Type*} [Fintype μ] [DecidableEq μ] (M : Matrix μ μ ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • M) := by
  let : NormedAlgebra ℚ (Matrix μ μ ℝ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
private lemma hasDerivAt_exp_smul_mat' {μ : Type*} [Fintype μ] [DecidableEq μ] (M : Matrix μ μ ℝ)
    (t : ℝ) : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M)) (M * NormedSpace.exp (t • M)) t := by
  let : NormedAlgebra ℚ (Matrix μ μ ℝ) := .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const' M t
private lemma hasDerivAt_exp_sub_smul {μ : Type*} [Fintype μ] [DecidableEq μ] (A₁ : Matrix μ μ ℝ)
    (s t : ℝ) : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u - t) • A₁))
      (A₁ * NormedSpace.exp ((s - t) • A₁)) s := by
  have hh : HasDerivAt (fun u : ℝ ↦ u - t) 1 s := by
    simpa only [id_eq, sub_zero] using (hasDerivAt_id s).sub_const t
  simpa only [Function.comp_def, one_smul] using (hasDerivAt_exp_smul_mat' A₁ (s - t)).scomp s hh
private lemma hasDerivAt_mulVec_sq {μ : Type*} [Fintype μ]
    {M : ℝ → Matrix μ μ ℝ} {M' : Matrix μ μ ℝ} {z : ℝ → (μ → ℝ)} {z' : μ → ℝ} {s : ℝ}
    (hM : HasDerivAt M M' s) (hz : HasDerivAt z z' s) :
    HasDerivAt (fun u ↦ M u *ᵥ z u) (M' *ᵥ z s + M s *ᵥ z') s := by
  classical
  let : NormedAddCommGroup (Matrix μ μ ℝ) := Matrix.instL2OpNormedAddCommGroup
  let : NormedSpace ℝ (Matrix μ μ ℝ) := Matrix.instL2OpNormedSpace
  have hM' : ∀ i j : μ, HasDerivAt (fun u ↦ M u i j) (M' i j) s := fun i j ↦ by
    rw [hasDerivAt_iff_tendsto_slope]
    exact ((continuous_id.matrix_elem i j).continuousAt.tendsto.comp
      (hasDerivAt_iff_tendsto_slope.mp hM)).congr fun u ↦ by
        simp [slope_def_module, Matrix.sub_apply, Matrix.smul_apply]
  rw [hasDerivAt_pi]; intro i
  have hz' : ∀ j : μ, HasDerivAt (fun u ↦ z u j) (z' j) s := fun j ↦ by
    rw [hasDerivAt_pi] at hz; exact hz j
  have hsum : HasDerivAt (∑ j : μ, fun u ↦ M u i j * z u j)
      (∑ j : μ, (M' i j * z s j + M s i j * z' j)) s :=
    HasDerivAt.sum (u := Finset.univ) fun j _ ↦ (hM' i j).mul (hz' j)
  have hfun : (∑ j : μ, fun u ↦ M u i j * z u j) = fun u ↦ (M u *ᵥ z u) i := by
    funext u; simp [Matrix.mulVec, dotProduct, Finset.sum_apply]
  have hval : (∑ j : μ, (M' i j * z s j + M s i j * z' j)) = (M' *ᵥ z s + M s *ᵥ z') i := by
    simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
  rwa [hfun, hval] at hsum
private lemma le_two_div_mul_exp_half {γ u : ℝ} (hγ : 0 < γ) :
    u ≤ (2 / γ) * Real.exp ((γ / 2) * u) := by
  have h1 := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp ((γ / 2) * u))
  calc u = (2 / γ) * ((γ / 2) * u) := by field_simp
    _ ≤ (2 / γ) * Real.exp ((γ / 2) * u) := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Pathwise integration-by-parts stochastic convolution functional for orthogonal noise paths. -/
def cgPathwiseStochConv {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ]
    (α : Matrix κ μ ℝ) (A₁ : Matrix μ μ ℝ) (w₁ : ℝ → (μ → ℝ)) (t : ℝ) : κ → ℝ :=
  α *ᵥ w₁ t - ∫ s in (0 : ℝ)..t, (α * A₁ * NormedSpace.exp ((s - t) • A₁)) *ᵥ w₁ s
/-- Function-level definitional expansion of `cgPathwiseStochConv`. -/
theorem cgPathwiseStochConv_def {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ]
    (α : Matrix κ μ ℝ) (A₁ : Matrix μ μ ℝ) (w₁ : ℝ → (μ → ℝ)) :
    cgPathwiseStochConv α A₁ w₁ = fun t ↦
      α *ᵥ w₁ t - ∫ s in (0 : ℝ)..t, (α * A₁ * NormedSpace.exp ((s - t) • A₁)) *ᵥ w₁ s := by rfl
/-- Time-`t` evaluation of `cgPathwiseStochConv`. -/
@[simp] theorem cgPathwiseStochConv_apply {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ]
    (α : Matrix κ μ ℝ) (A₁ : Matrix μ μ ℝ) (w₁ : ℝ → (μ → ℝ)) (t : ℝ) :
    cgPathwiseStochConv α A₁ w₁ t =
      α *ᵥ w₁ t - ∫ s in (0 : ℝ)..t, (α * A₁ * NormedSpace.exp ((s - t) • A₁)) *ᵥ w₁ s := by rfl
/-- Left matrix-vector linearity of `cgPathwiseStochConv` for continuous paths `w₁`. -/
theorem mulVec_cgPathwiseStochConv_one {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ]
    (α : Matrix κ μ ℝ) (A₁ : Matrix μ μ ℝ) {w₁ : ℝ → (μ → ℝ)} (hw₁ : Continuous w₁) (t : ℝ) :
    α *ᵥ cgPathwiseStochConv 1 A₁ w₁ t = cgPathwiseStochConv α A₁ w₁ t := by
  rw [cgPathwiseStochConv_apply, cgPathwiseStochConv_apply, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, Matrix.mul_one]; congr 1
  let L : (μ → ℝ) →L[ℝ] (κ → ℝ) := α.mulVecLin.toContinuousLinearMap
  have hker : Continuous fun s : ℝ ↦
      ((1 : Matrix μ μ ℝ) * A₁ * NormedSpace.exp ((s - t) • A₁)) *ᵥ w₁ s :=
    (continuous_const.matrix_mul ((continuous_exp_smul_mat A₁).comp
      (continuous_id.sub continuous_const))).matrix_mulVec hw₁
  have hint : IntervalIntegrable (fun s : ℝ ↦
      ((1 : Matrix μ μ ℝ) * A₁ * NormedSpace.exp ((s - t) • A₁)) *ᵥ w₁ s) volume 0 t :=
    hker.intervalIntegrable 0 t
  simpa only [L, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.one_mul,
    Matrix.mulVec_mulVec, Matrix.mul_assoc] using (L.intervalIntegral_comp_comm hint).symm
/-- Duhamel–Itô pathwise integration-by-parts identity for `C¹` paths `w₁` with `w₁ 0 = 0`. -/
theorem cgPathwiseStochConv_eq_integral_deriv {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq μ] (α : Matrix κ μ ℝ) (A₁ : Matrix μ μ ℝ) {w₁ : ℝ → (μ → ℝ)}
    (hw₁ : ContDiff ℝ 1 w₁) (hw₁0 : w₁ 0 = 0) (t : ℝ) :
    cgPathwiseStochConv α A₁ w₁ t =
      ∫ s in (0 : ℝ)..t, (α * NormedSpace.exp ((s - t) • A₁)) *ᵥ deriv w₁ s := by
  let L : (μ → ℝ) →L[ℝ] (κ → ℝ) := α.mulVecLin.toContinuousLinearMap
  let F : ℝ → (κ → ℝ) := fun s ↦ L (NormedSpace.exp ((s - t) • A₁) *ᵥ w₁ s)
  let g₁ : ℝ → (κ → ℝ) := fun s ↦ (α * A₁ * NormedSpace.exp ((s - t) • A₁)) *ᵥ w₁ s
  let g₂ : ℝ → (κ → ℝ) := fun s ↦ (α * NormedSpace.exp ((s - t) • A₁)) *ᵥ deriv w₁ s
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F (g₁ s + g₂ s) s := fun s _ ↦ by
    have h0 := hasDerivAt_mulVec_sq (hasDerivAt_exp_sub_smul A₁ s t)
      (hw₁.differentiable one_ne_zero s).hasDerivAt
    refine (L.hasFDerivAt.comp_hasDerivAt s h0).congr_deriv ?_
    simp only [L, g₁, g₂, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hg₁ : IntervalIntegrable g₁ volume 0 t :=
    ((continuous_const.matrix_mul ((continuous_exp_smul_mat A₁).comp
      (continuous_id.sub continuous_const))).matrix_mulVec hw₁.continuous).intervalIntegrable 0 t
  have hg₂ : IntervalIntegrable g₂ volume 0 t :=
    ((continuous_const.matrix_mul ((continuous_exp_smul_mat A₁).comp
      (continuous_id.sub continuous_const))).matrix_mulVec
      (hw₁.continuous_deriv le_rfl)).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg₁.add hg₂)
  rw [intervalIntegral.integral_add hg₁ hg₂] at hftc
  have hFt : F t = α *ᵥ w₁ t := by simp [F, L]
  have hF0 : F 0 = 0 := by simp [F, L, hw₁0]
  rw [hFt, hF0, sub_zero] at hftc; rw [cgPathwiseStochConv_apply, ← hftc, add_sub_cancel_left]
/-- Pathwise Duhamel variation-of-constants solution of the orthogonal coordinate equation. -/
theorem cgOrth_duhamel_solution {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ]
    {β : ℝ} (α : Matrix κ μ ℝ) (A₁ : Matrix μ μ ℝ) {ξ : ℝ → (κ → ℝ)} {ζ w₁ : ℝ → (μ → ℝ)}
    (hξ : Continuous ξ) (hζ : Continuous ζ) (hw₁ : Continuous w₁) (hw₁0 : w₁ 0 = 0)
    (hζ_eq : ∀ t : ℝ, ζ t = ζ 0 - (∫ s in (0 : ℝ)..t, (αᵀ *ᵥ ξ s + A₁ *ᵥ ζ s)) +
      Real.sqrt (2 * β⁻¹) • w₁ t) (t : ℝ) :
    ζ t = NormedSpace.exp ((-t) • A₁) *ᵥ ζ 0 -
      (∫ s in (0 : ℝ)..t, NormedSpace.exp ((s - t) • A₁) *ᵥ (αᵀ *ᵥ ξ s)) +
      Real.sqrt (2 * β⁻¹) • cgPathwiseStochConv 1 A₁ w₁ t := by
  let σ := Real.sqrt (2 * β⁻¹); let rhs : ℝ → (μ → ℝ) := fun s ↦ αᵀ *ᵥ ξ s + A₁ *ᵥ ζ s
  have hrhs_cont : Continuous rhs :=
    (continuous_const.matrix_mulVec hξ).add (continuous_const.matrix_mulVec hζ)
  let z : ℝ → (μ → ℝ) := fun s ↦ ζ s - σ • w₁ s
  have hz_eq : ∀ s : ℝ, z s = ζ 0 - ∫ u in (0 : ℝ)..s, rhs u := fun s ↦ by
    dsimp [z, σ]; rw [hζ_eq s, add_sub_cancel_right]
  let F : ℝ → (μ → ℝ) := fun s ↦ NormedSpace.exp ((s - t) • A₁) *ᵥ z s
  let g₁ : ℝ → (μ → ℝ) := fun s ↦ NormedSpace.exp ((s - t) • A₁) *ᵥ (αᵀ *ᵥ ξ s)
  let g₂ : ℝ → (μ → ℝ) := fun s ↦ (A₁ * NormedSpace.exp ((s - t) • A₁)) *ᵥ w₁ s
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F (-(g₁ s) - σ • g₂ s) s := fun s _ ↦ by
    have hz_deriv : HasDerivAt z (-(rhs s)) s := by
      have hint_d := intervalIntegral.integral_hasDerivAt_right
        (hrhs_cont.intervalIntegrable 0 s) (hrhs_cont.stronglyMeasurableAtFilter volume (𝓝 s))
        hrhs_cont.continuousAt
      have hsub := (hasDerivAt_const s (ζ 0)).sub hint_d; rw [zero_sub] at hsub
      exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall hz_eq)
    refine (hasDerivAt_mulVec_sq (hasDerivAt_exp_sub_smul A₁ s t) hz_deriv).congr_deriv ?_
    have hexp_comm : A₁ * NormedSpace.exp ((s - t) • A₁) = NormedSpace.exp ((s - t) • A₁) * A₁ :=
      exp_mul_eq_mul_exp_of_mul_eq (by rw [Matrix.smul_mul, Matrix.mul_smul])
    have hz_id : A₁ *ᵥ z s - rhs s = -(αᵀ *ᵥ ξ s) - σ • (A₁ *ᵥ w₁ s) := by
      dsimp [z, rhs, σ]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply]; ring
    calc (A₁ * NormedSpace.exp ((s - t) • A₁)) *ᵥ z s + NormedSpace.exp ((s - t) • A₁) *ᵥ -rhs s
        = NormedSpace.exp ((s - t) • A₁) *ᵥ (A₁ *ᵥ z s - rhs s) := by
          rw [hexp_comm, ← Matrix.mulVec_mulVec, Matrix.mulVec_neg, ← sub_eq_add_neg,
            ← Matrix.mulVec_sub]
      _ = -(g₁ s) - σ • g₂ s := by
          rw [hz_id, Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_smul,
            Matrix.mulVec_mulVec (w₁ s) (NormedSpace.exp ((s - t) • A₁)) A₁, ← hexp_comm]
  have hg₁ : IntervalIntegrable g₁ volume 0 t :=
    (((continuous_exp_smul_mat A₁).comp (continuous_id.sub continuous_const)).matrix_mulVec
      (continuous_const.matrix_mulVec hξ)).intervalIntegrable 0 t
  have hg₂ : IntervalIntegrable g₂ volume 0 t :=
    ((continuous_const.matrix_mul ((continuous_exp_smul_mat A₁).comp
      (continuous_id.sub continuous_const))).matrix_mulVec hw₁).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg₁.neg.sub (hg₂.smul σ))
  have hsplit : (∫ y in (0 : ℝ)..t, (-g₁ y - σ • g₂ y)) =
      -(∫ y in (0 : ℝ)..t, g₁ y) - σ • ∫ y in (0 : ℝ)..t, g₂ y := by
    change (∫ y in (0 : ℝ)..t, ((-g₁) y - (σ • g₂) y)) = _
    rw [intervalIntegral.integral_sub hg₁.neg (hg₂.smul σ)]
    simp only [Pi.neg_apply, Pi.smul_apply, intervalIntegral.integral_neg,
      intervalIntegral.integral_smul]
  have hFt : F t = ζ t - σ • w₁ t := by simp [F, z]
  have hF0 : F 0 = NormedSpace.exp ((-t) • A₁) *ᵥ ζ 0 := by simp [F, z, hw₁0]
  rw [hsplit, hFt, hF0] at hftc
  rw [cgPathwiseStochConv_apply, Matrix.one_mulVec, Matrix.one_mul, smul_sub]
  ext i; have hi := congrFun hftc i
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.add_apply] at hi ⊢
  dsimp [σ] at hi ⊢; linarith
/-- Pathwise Mori–Zwanzig elimination yielding the closed integrodifferential equation for `ξ`. -/
theorem cgMoriZwanzig_elimination {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ]
    {β : ℝ} (A₀ : Matrix κ κ ℝ) (α : Matrix κ μ ℝ) (A₁ : Matrix μ μ ℝ)
    {ξ w₀ : ℝ → (κ → ℝ)} {ζ w₁ : ℝ → (μ → ℝ)}
    (hξ : Continuous ξ) (hζ : Continuous ζ) (hw₁ : Continuous w₁) (hw₁0 : w₁ 0 = 0)
    (hξ_eq : ∀ t : ℝ, ξ t = ξ 0 - (∫ s in (0 : ℝ)..t, (A₀ *ᵥ ξ s + α *ᵥ ζ s)) +
      Real.sqrt (2 * β⁻¹) • w₀ t)
    (hζ_eq : ∀ t : ℝ, ζ t = ζ 0 - (∫ s in (0 : ℝ)..t, (αᵀ *ᵥ ξ s + A₁ *ᵥ ζ s)) +
      Real.sqrt (2 * β⁻¹) • w₁ t) (t : ℝ) :
    ξ t = ξ 0 -
      (∫ s in (0 : ℝ)..t, (A₀ *ᵥ ξ s + α *ᵥ (NormedSpace.exp ((-s) • A₁) *ᵥ ζ 0) -
        ∫ u in (0 : ℝ)..s, (α * NormedSpace.exp ((u - s) • A₁) * αᵀ) *ᵥ ξ u)) -
      (∫ s in (0 : ℝ)..t, Real.sqrt (2 * β⁻¹) • cgPathwiseStochConv α A₁ w₁ s) +
      Real.sqrt (2 * β⁻¹) • w₀ t := by
  let Lα : (μ → ℝ) →L[ℝ] (κ → ℝ) := α.mulVecLin.toContinuousLinearMap
  have hmem_eq : ∀ s : ℝ,
      α *ᵥ (∫ u in (0 : ℝ)..s, NormedSpace.exp ((u - s) • A₁) *ᵥ (αᵀ *ᵥ ξ u)) =
        ∫ u in (0 : ℝ)..s, (α * NormedSpace.exp ((u - s) • A₁) * αᵀ) *ᵥ ξ u := fun s ↦ by
    have hker : Continuous fun u : ℝ ↦ NormedSpace.exp ((u - s) • A₁) *ᵥ (αᵀ *ᵥ ξ u) :=
      ((continuous_exp_smul_mat A₁).comp (continuous_id.sub continuous_const)).matrix_mulVec
        (continuous_const.matrix_mulVec hξ)
    have hint_u : IntervalIntegrable
        (fun u : ℝ ↦ NormedSpace.exp ((u - s) • A₁) *ᵥ (αᵀ *ᵥ ξ u)) volume 0 s :=
      hker.intervalIntegrable 0 s
    simpa only [Lα, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, Matrix.mul_assoc] using (Lα.intervalIntegral_comp_comm hint_u).symm
  have hαζ : ∀ s : ℝ, α *ᵥ ζ s =
      (α *ᵥ (NormedSpace.exp ((-s) • A₁) *ᵥ ζ 0) -
        ∫ u in (0 : ℝ)..s, (α * NormedSpace.exp ((u - s) • A₁) * αᵀ) *ᵥ ξ u) +
        Real.sqrt (2 * β⁻¹) • cgPathwiseStochConv α A₁ w₁ s := fun s ↦ by
    rw [cgOrth_duhamel_solution α A₁ hξ hζ hw₁ hw₁0 hζ_eq s, Matrix.mulVec_add, Matrix.mulVec_sub,
      Matrix.mulVec_smul, hmem_eq s, mulVec_cgPathwiseStochConv_one α A₁ hw₁ s]
  have hstoch_cont :
      Continuous fun s : ℝ ↦ Real.sqrt (2 * β⁻¹) • cgPathwiseStochConv α A₁ w₁ s := by
    have hrew : (fun s : ℝ ↦ Real.sqrt (2 * β⁻¹) • cgPathwiseStochConv α A₁ w₁ s) =
        fun s : ℝ ↦ Real.sqrt (2 * β⁻¹) • (α *ᵥ w₁ s - (α * A₁ * NormedSpace.exp ((-s) • A₁)) *ᵥ
          ∫ u in (0 : ℝ)..s, NormedSpace.exp (u • A₁) *ᵥ w₁ u) := by
      funext s; rw [cgPathwiseStochConv_apply]; congr 2
      let Ls : (μ → ℝ) →L[ℝ] (κ → ℝ) :=
        (α * A₁ * NormedSpace.exp ((-s) • A₁)).mulVecLin.toContinuousLinearMap
      have hint_s : IntervalIntegrable (fun u : ℝ ↦ NormedSpace.exp (u • A₁) *ᵥ w₁ u)
          volume 0 s :=
        ((continuous_exp_smul_mat A₁).matrix_mulVec hw₁).intervalIntegrable 0 s
      have hcomm : Ls (∫ u in (0 : ℝ)..s, NormedSpace.exp (u • A₁) *ᵥ w₁ u) =
          ∫ u in (0 : ℝ)..s, Ls (NormedSpace.exp (u • A₁) *ᵥ w₁ u) :=
        (Ls.intervalIntegral_comp_comm hint_s).symm
      change ∫ u in (0 : ℝ)..s, (α * A₁ * NormedSpace.exp ((u - s) • A₁)) *ᵥ w₁ u =
        Ls (∫ u in (0 : ℝ)..s, NormedSpace.exp (u • A₁) *ᵥ w₁ u)
      rw [hcomm]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hexp_add : NormedSpace.exp ((-s) • A₁) * NormedSpace.exp (u • A₁) =
          NormedSpace.exp ((u - s) • A₁) := by
        rw [← Matrix.exp_add_of_commute ((-s) • A₁) (u • A₁)
          ((Commute.refl A₁).smul_left (-s) |>.smul_right u), ← add_smul, neg_add_eq_sub]
      simp only [Ls, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, Matrix.mul_assoc, hexp_add]
    rw [hrew]
    have hprim : Continuous fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, NormedSpace.exp (u • A₁) *ᵥ w₁ u :=
      intervalIntegral.continuous_primitive (μ := volume) (a := (0 : ℝ))
        (fun b₁ b₂ ↦ ((continuous_exp_smul_mat A₁).matrix_mulVec hw₁).intervalIntegrable b₁ b₂)
    have hmat_cont : Continuous fun s : ℝ ↦ α * A₁ * NormedSpace.exp ((-s) • A₁) :=
      (continuous_const : Continuous fun _ : ℝ ↦ α * A₁).matrix_mul
        ((continuous_exp_smul_mat A₁).comp continuous_neg)
    exact (continuous_const : Continuous fun _ : ℝ ↦ Real.sqrt (2 * β⁻¹)).smul
      (((continuous_const : Continuous fun _ : ℝ ↦ α).matrix_mulVec hw₁).sub
        (hmat_cont.matrix_mulVec hprim))
  have hdrift_int : IntervalIntegrable
      (fun s : ℝ ↦ A₀ *ᵥ ξ s + α *ᵥ (NormedSpace.exp ((-s) • A₁) *ᵥ ζ 0) -
        ∫ u in (0 : ℝ)..s, (α * NormedSpace.exp ((u - s) • A₁) * αᵀ) *ᵥ ξ u) volume 0 t := by
    have hrew : (fun s : ℝ ↦ A₀ *ᵥ ξ s + α *ᵥ (NormedSpace.exp ((-s) • A₁) *ᵥ ζ 0) -
        ∫ u in (0 : ℝ)..s, (α * NormedSpace.exp ((u - s) • A₁) * αᵀ) *ᵥ ξ u) =
        fun s : ℝ ↦ A₀ *ᵥ ξ s + α *ᵥ ζ s -
          Real.sqrt (2 * β⁻¹) • cgPathwiseStochConv α A₁ w₁ s := by
      funext s; rw [hαζ s]; abel
    rw [hrew]
    exact (((continuous_const.matrix_mulVec hξ).add (continuous_const.matrix_mulVec hζ)).sub
      hstoch_cont).intervalIntegrable 0 t
  have hsplit_int : (∫ s in (0 : ℝ)..t, (A₀ *ᵥ ξ s + α *ᵥ ζ s)) =
      (∫ s in (0 : ℝ)..t, (A₀ *ᵥ ξ s + α *ᵥ (NormedSpace.exp ((-s) • A₁) *ᵥ ζ 0) -
        ∫ u in (0 : ℝ)..s, (α * NormedSpace.exp ((u - s) • A₁) * αᵀ) *ᵥ ξ u)) +
      ∫ s in (0 : ℝ)..t, Real.sqrt (2 * β⁻¹) • cgPathwiseStochConv α A₁ w₁ s := by
    rw [← intervalIntegral.integral_add hdrift_int (hstoch_cont.intervalIntegrable 0 t)]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [hαζ s]; abel
  rw [hξ_eq t, hsplit_int]; abel
/-- Block decomposition of the full overdamped Langevin SDE along orthogonal complementary rows
`Φ` and `Ψ`: projecting `q` to `ξ t = Φ *ᵥ q t` and `ζ t = Ψ *ᵥ q t` turns
`dq = -A q dt + √(2β⁻¹) dw` into the coupled `(A₀, α, A₁)` block system driven by `w₀ t = Φ *ᵥ w t`
and `w₁ t = Ψ *ᵥ w t`. -/
theorem cgBlock_from_fullSDE {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype μ] [DecidableEq μ] {β : ℝ} (A : Matrix ι ι ℝ) (hA : A.IsSymm)
    (Φ : Matrix κ ι ℝ) (Ψ : Matrix μ ι ℝ) (hΦΨ : IsOrthogonalComplementRows Φ Ψ)
    {q w : ℝ → (ι → ℝ)} (hq : Continuous q)
    (hq_eq : ∀ t : ℝ, q t = q 0 - (∫ s in (0 : ℝ)..t, A *ᵥ q s) +
      Real.sqrt (2 * β⁻¹) • w t) (t : ℝ) :
    (fun s ↦ Φ *ᵥ q s) t = Φ *ᵥ q 0 -
        (∫ s in (0 : ℝ)..t, cgDirectDrift A Φ *ᵥ (Φ *ᵥ q s) + cgCoupling A Φ Ψ *ᵥ (Ψ *ᵥ q s)) +
        Real.sqrt (2 * β⁻¹) • (Φ *ᵥ w t) ∧
      (fun s ↦ Ψ *ᵥ q s) t = Ψ *ᵥ q 0 -
        (∫ s in (0 : ℝ)..t, (cgCoupling A Φ Ψ)ᵀ *ᵥ (Φ *ᵥ q s) + cgOrthDrift A Ψ *ᵥ (Ψ *ᵥ q s)) +
        Real.sqrt (2 * β⁻¹) • (Ψ *ᵥ w t) := by
  have hint_q : IntervalIntegrable (fun s : ℝ ↦ A *ᵥ q s) volume 0 t :=
    ((continuous_const : Continuous fun _ : ℝ ↦ A).matrix_mulVec hq).intervalIntegrable 0 t
  have hpart := (isOrthogonalComplementRows_iff.mp hΦΨ).2.2.2
  have htr : (cgCoupling A Φ Ψ)ᵀ = Ψ * A * Φᵀ := by
    rw [cgCoupling_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hA.eq, Matrix.mul_assoc]
  have hprojΦ :
      Φ *ᵥ q t = Φ *ᵥ q 0 -
        (∫ s in (0 : ℝ)..t, cgDirectDrift A Φ *ᵥ (Φ *ᵥ q s) + cgCoupling A Φ Ψ *ᵥ (Ψ *ᵥ q s)) +
        Real.sqrt (2 * β⁻¹) • (Φ *ᵥ w t) := by
    let LΦ : (ι → ℝ) →L[ℝ] (κ → ℝ) := Φ.mulVecLin.toContinuousLinearMap
    have hcomm : Φ *ᵥ (∫ s in (0 : ℝ)..t, A *ᵥ q s) =
        ∫ s in (0 : ℝ)..t, Φ *ᵥ (A *ᵥ q s) := by
      simpa only [LΦ, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] using
        (LΦ.intervalIntegral_comp_comm hint_q).symm
    have hdecΦ : Φ * A = cgDirectDrift A Φ * Φ + cgCoupling A Φ Ψ * Ψ := by
      calc Φ * A = (Φ * A) * (Φᵀ * Φ + Ψᵀ * Ψ) := by rw [hpart, Matrix.mul_one]
        _ = cgDirectDrift A Φ * Φ + cgCoupling A Φ Ψ * Ψ := by
            rw [cgDirectDrift_def, cgCoupling_def, Matrix.mul_add]; simp only [Matrix.mul_assoc]
    have hsplit : ∀ s : ℝ, Φ *ᵥ (A *ᵥ q s) =
        cgDirectDrift A Φ *ᵥ (Φ *ᵥ q s) + cgCoupling A Φ Ψ *ᵥ (Ψ *ᵥ q s) := fun s ↦ by
      rw [Matrix.mulVec_mulVec, hdecΦ, Matrix.add_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
    have hq0 := congrArg (Φ *ᵥ ·) (hq_eq t)
    rw [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, hcomm] at hq0
    simpa only [hsplit] using hq0
  have hprojΨ :
      Ψ *ᵥ q t = Ψ *ᵥ q 0 -
        (∫ s in (0 : ℝ)..t, (cgCoupling A Φ Ψ)ᵀ *ᵥ (Φ *ᵥ q s) + cgOrthDrift A Ψ *ᵥ (Ψ *ᵥ q s)) +
        Real.sqrt (2 * β⁻¹) • (Ψ *ᵥ w t) := by
    let LΨ : (ι → ℝ) →L[ℝ] (μ → ℝ) := Ψ.mulVecLin.toContinuousLinearMap
    have hcomm : Ψ *ᵥ (∫ s in (0 : ℝ)..t, A *ᵥ q s) =
        ∫ s in (0 : ℝ)..t, Ψ *ᵥ (A *ᵥ q s) := by
      simpa only [LΨ, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] using
        (LΨ.intervalIntegral_comp_comm hint_q).symm
    have hdecΨ : Ψ * A = (cgCoupling A Φ Ψ)ᵀ * Φ + cgOrthDrift A Ψ * Ψ := by
      calc Ψ * A = (Ψ * A) * (Φᵀ * Φ + Ψᵀ * Ψ) := by rw [hpart, Matrix.mul_one]
        _ = (cgCoupling A Φ Ψ)ᵀ * Φ + cgOrthDrift A Ψ * Ψ := by
            rw [htr, cgOrthDrift_def, Matrix.mul_add]; simp only [Matrix.mul_assoc]
    have hsplit : ∀ s : ℝ, Ψ *ᵥ (A *ᵥ q s) =
        (cgCoupling A Φ Ψ)ᵀ *ᵥ (Φ *ᵥ q s) + cgOrthDrift A Ψ *ᵥ (Ψ *ᵥ q s) := fun s ↦ by
      rw [Matrix.mulVec_mulVec, hdecΨ, Matrix.add_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
    have hq0 := congrArg (Ψ *ᵥ ·) (hq_eq t)
    rw [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, hcomm] at hq0
    simpa only [hsplit] using hq0
  exact ⟨hprojΦ, hprojΨ⟩

private lemma integrableOn_exp_neg_smul {μ : Type*} [Fintype μ] [DecidableEq μ]
    {A₁ : Matrix μ μ ℝ} (hA₁ : A₁.PosDef) :
    IntegrableOn (fun u : ℝ ↦ NormedSpace.exp ((-u) • A₁)) (Set.Ici (0 : ℝ)) := by
  obtain ⟨K, γ, _, hγ, hdecay⟩ := (posDef_isHurwitzStable_neg hA₁).exists_l2_opNorm_exp_smul_le
  refine ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
    ((integrableOn_exp_mul_Ioi (a := -γ) (by linarith) 0).const_mul K)).mono'
    ((continuous_exp_smul_mat A₁).comp continuous_neg).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
  rw [neg_smul, ← smul_neg]; exact hdecay u hu
private lemma integrableOn_smul_exp_neg_smul {μ : Type*} [Fintype μ] [DecidableEq μ]
    {A₁ : Matrix μ μ ℝ} (hA₁ : A₁.PosDef) :
    IntegrableOn (fun u : ℝ ↦ u • NormedSpace.exp ((-u) • A₁)) (Set.Ici (0 : ℝ)) := by
  obtain ⟨K, γ, hK, hγ, hdecay⟩ := (posDef_isHurwitzStable_neg hA₁).exists_l2_opNorm_exp_smul_le
  refine ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
    ((integrableOn_exp_mul_Ioi (a := -(γ / 2)) (by linarith) 0).const_mul (2 * K / γ))).mono'
    (continuous_id.smul ((continuous_exp_smul_mat A₁).comp continuous_neg)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
  have hu0 : 0 ≤ u := hu
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu0, neg_smul, ← smul_neg]
  calc u * ‖NormedSpace.exp (u • -A₁)‖
      ≤ ((2 / γ) * Real.exp ((γ / 2) * u)) * (K * Real.exp (-γ * u)) :=
        mul_le_mul (le_two_div_mul_exp_half hγ) (hdecay u hu0) (norm_nonneg _) (by positivity)
    _ = (2 * K / γ) * Real.exp (-(γ / 2) * u) := by
        rw [show ((2 / γ) * Real.exp ((γ / 2) * u)) * (K * Real.exp (-γ * u)) =
          (2 * K / γ) * (Real.exp ((γ / 2) * u) * Real.exp (-γ * u)) by ring, ← Real.exp_add]
        congr 2; ring
private lemma tendsto_smul_exp_neg_smul_atTop_zero {μ : Type*} [Fintype μ] [DecidableEq μ]
    {A₁ : Matrix μ μ ℝ} (hA₁ : A₁.PosDef) :
    Tendsto (fun u : ℝ ↦ u • NormedSpace.exp ((-u) • A₁)) atTop (𝓝 0) := by
  obtain ⟨K, γ, hK, hγ, hdecay⟩ := (posDef_isHurwitzStable_neg hA₁).exists_l2_opNorm_exp_smul_le
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  refine squeeze_zero_norm' (a := fun u : ℝ ↦ (2 * K / γ) * Real.exp (-(γ / 2) * u)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    calc ‖(u • NormedSpace.exp ((-u) • A₁)) i j‖
        ≤ ‖u • NormedSpace.exp ((-u) • A₁)‖ := Matrix.norm_apply_le_l2_opNorm _ i j
      _ = u * ‖NormedSpace.exp (u • -A₁)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu, neg_smul, ← smul_neg]
      _ ≤ ((2 / γ) * Real.exp ((γ / 2) * u)) * (K * Real.exp (-γ * u)) :=
          mul_le_mul (le_two_div_mul_exp_half hγ) (hdecay u hu) (norm_nonneg _) (by positivity)
      _ = (2 * K / γ) * Real.exp (-(γ / 2) * u) := by
          rw [show ((2 / γ) * Real.exp ((γ / 2) * u)) * (K * Real.exp (-γ * u)) =
            (2 * K / γ) * (Real.exp ((γ / 2) * u) * Real.exp (-γ * u)) by ring, ← Real.exp_add]
          congr 2; ring
  · have harg : Tendsto (fun u : ℝ ↦ -(γ / 2) * u) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul (2 * K / γ)
private lemma integral_Ici_exp_neg_smul {μ : Type*} [Fintype μ] [DecidableEq μ]
    {A₁ : Matrix μ μ ℝ} (hA₁ : A₁.PosDef) :
    ∫ u in Set.Ici (0 : ℝ), NormedSpace.exp ((-u) • A₁) = A₁⁻¹ := by
  let F : ℝ → Matrix μ μ ℝ := fun u ↦ -(A₁⁻¹ * NormedSpace.exp (u • (-A₁)))
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F (NormedSpace.exp ((-u) • A₁)) u := fun u _ ↦ by
    refine (((hasDerivAt_exp_smul_mat' (-A₁) u).const_mul A₁⁻¹).neg).congr_deriv ?_
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul A₁ (posDef_isUnit_det hA₁), Matrix.one_mul, neg_smul, smul_neg]
  have hlim : Tendsto F atTop (𝓝 0) := by
    simpa [F, Matrix.mul_zero] using
      ((posDef_isHurwitzStable_neg hA₁).tendsto_exp_smul_atTop_zero.const_mul A₁⁻¹).neg
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi,
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      ((integrableOn_Ici_iff_integrableOn_Ioi).mp (integrableOn_exp_neg_smul hA₁)) hlim]; simp [F]
private lemma integral_Ici_smul_exp_neg_smul {μ : Type*} [Fintype μ] [DecidableEq μ]
    {A₁ : Matrix μ μ ℝ} (hA₁ : A₁.PosDef) :
    ∫ u in Set.Ici (0 : ℝ), u • NormedSpace.exp ((-u) • A₁) = A₁⁻¹ ^ 2 := by
  have hAdet : IsUnit A₁.det := posDef_isUnit_det hA₁
  let F : ℝ → Matrix μ μ ℝ := fun u ↦
    -(u • (A₁⁻¹ * NormedSpace.exp (u • (-A₁)))) - (A₁⁻¹ ^ 2) * NormedSpace.exp (u • (-A₁))
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F (u • NormedSpace.exp ((-u) • A₁)) u :=
    fun u _ ↦ by
      have he : HasDerivAt (fun s : ℝ ↦ A₁⁻¹ * NormedSpace.exp (s • (-A₁)))
          (-(NormedSpace.exp (u • (-A₁)))) u := by
        refine ((hasDerivAt_exp_smul_mat' (-A₁) u).const_mul A₁⁻¹).congr_deriv ?_
        rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
          Matrix.nonsing_inv_mul A₁ hAdet, Matrix.one_mul]
      have h1 : HasDerivAt (fun s : ℝ ↦ -(s • (A₁⁻¹ * NormedSpace.exp (s • (-A₁)))))
          (-(A₁⁻¹ * NormedSpace.exp (u • (-A₁))) + u • NormedSpace.exp (u • (-A₁))) u := by
        refine ((hasDerivAt_id u).smul he).neg.congr_deriv ?_
        simp only [id_eq, one_smul, smul_neg]; abel
      have h2 : HasDerivAt (fun s : ℝ ↦ (A₁⁻¹ ^ 2) * NormedSpace.exp (s • (-A₁)))
          (-(A₁⁻¹ * NormedSpace.exp (u • (-A₁)))) u := by
        refine ((hasDerivAt_exp_smul_mat' (-A₁) u).const_mul (A₁⁻¹ ^ 2)).congr_deriv ?_
        rw [sq, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc A₁⁻¹ A₁⁻¹,
          ← Matrix.mul_assoc A₁⁻¹ A₁, Matrix.nonsing_inv_mul A₁ hAdet, Matrix.one_mul]
      refine (h1.sub h2).congr_deriv ?_
      rw [sub_neg_eq_add, neg_add_cancel_comm, neg_smul, smul_neg]
  have hlim : Tendsto F atTop (𝓝 0) := by
    have ht1 : Tendsto (fun u : ℝ ↦ -(u • (A₁⁻¹ * NormedSpace.exp (u • (-A₁))))) atTop (𝓝 0) := by
      have hrew : (fun u : ℝ ↦ -(u • (A₁⁻¹ * NormedSpace.exp (u • (-A₁))))) =
          fun u : ℝ ↦ -(A₁⁻¹ * (u • NormedSpace.exp ((-u) • A₁))) := by
        funext u; rw [Matrix.mul_smul, neg_smul, smul_neg]
      rw [hrew]
      simpa only [Matrix.mul_zero, neg_zero] using
        ((tendsto_smul_exp_neg_smul_atTop_zero hA₁).const_mul A₁⁻¹).neg
    have ht2 : Tendsto (fun u : ℝ ↦ (A₁⁻¹ ^ 2) * NormedSpace.exp (u • (-A₁))) atTop (𝓝 0) := by
      simpa only [Matrix.mul_zero] using
        (posDef_isHurwitzStable_neg hA₁).tendsto_exp_smul_atTop_zero.const_mul (A₁⁻¹ ^ 2)
    simpa only [F, sub_zero] using ht1.sub ht2
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi,
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      ((integrableOn_Ici_iff_integrableOn_Ioi).mp (integrableOn_smul_exp_neg_smul hA₁)) hlim]
  simp [F]
private def conjMatCLM {κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    (α : Matrix κ μ ℝ) : Matrix μ μ ℝ →L[ℝ] Matrix κ κ ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ α * M * αᵀ
      map_add' := fun M N ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
    (‖α‖ * ‖αᵀ‖) fun M ↦ by
      calc ‖α * M * αᵀ‖ ≤ (‖α‖ * ‖M‖) * ‖αᵀ‖ :=
            (Matrix.l2_opNorm_mul _ _).trans
              (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        _ = (‖α‖ * ‖αᵀ‖) * ‖M‖ := by ring
private def leftMulMatCLM {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ]
    (P : Matrix κ μ ℝ) : Matrix μ μ ℝ →L[ℝ] Matrix κ μ ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ P * M
      map_add' := fun M N ↦ Matrix.mul_add P M N
      map_smul' := fun c M ↦ by simp [Matrix.mul_smul] }
    ‖P‖ fun M ↦ Matrix.l2_opNorm_mul P M

/-- Zeroth-order improper memory-kernel integral `∫_[0, ∞) α * exp((-u) • A₁) * αᵀ = α * A₁⁻¹ * αᵀ`.
-/
theorem integral_Ici_cgMemoryKernel_zero {κ μ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] (α : Matrix κ μ ℝ) {A₁ : Matrix μ μ ℝ} (hA₁ : A₁.PosDef) :
    ∫ u in Set.Ici (0 : ℝ), α * NormedSpace.exp ((-u) • A₁) * αᵀ = α * A₁⁻¹ * αᵀ := by
  simpa only [conjMatCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    integral_Ici_exp_neg_smul hA₁] using
    (conjMatCLM α).integral_comp_comm (integrableOn_exp_neg_smul hA₁)
/-- First-order improper memory-kernel integral
`∫_[0, ∞) (-u) • (α * exp((-u) • A₁) * αᵀ) = -(α * (A₁⁻¹ ^ 2) * αᵀ)`. -/
theorem integral_Ici_cgMemoryKernel_first {κ μ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] (α : Matrix κ μ ℝ) {A₁ : Matrix μ μ ℝ} (hA₁ : A₁.PosDef) :
    ∫ u in Set.Ici (0 : ℝ), (-u) • (α * NormedSpace.exp ((-u) • A₁) * αᵀ) =
      -(α * (A₁⁻¹ ^ 2) * αᵀ) := by
  have hcomm := (-(conjMatCLM α)).integral_comp_comm (integrableOn_smul_exp_neg_smul hA₁)
  rw [integral_Ici_smul_exp_neg_smul hA₁] at hcomm
  have hrew : (fun u : ℝ ↦ (-u) • (α * NormedSpace.exp ((-u) • A₁) * αᵀ)) =
      fun u : ℝ ↦ (-(conjMatCLM α)) (u • NormedSpace.exp ((-u) • A₁)) := by
    funext u; simp [conjMatCLM, neg_smul]
  rw [hrew, hcomm]; rfl
/-- Zeroth-order improper noise-kernel integral `∫_[0, ∞) α * A₁ * exp((-u) • A₁) = α`. -/
theorem integral_Ici_cgNoiseKernel_zero {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ]
    (α : Matrix κ μ ℝ) {A₁ : Matrix μ μ ℝ} (hA₁ : A₁.PosDef) :
    ∫ u in Set.Ici (0 : ℝ), α * A₁ * NormedSpace.exp ((-u) • A₁) = α := by
  have hcomm := (leftMulMatCLM (α * A₁)).integral_comp_comm (integrableOn_exp_neg_smul hA₁)
  rw [integral_Ici_exp_neg_smul hA₁] at hcomm
  simpa only [leftMulMatCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv A₁ (posDef_isUnit_det hA₁), Matrix.mul_one] using
    hcomm
/-- First-order improper noise-kernel integral
`∫_[0, ∞) (-u) • (α * A₁ * exp((-u) • A₁)) = -(α * A₁⁻¹)`. -/
theorem integral_Ici_cgNoiseKernel_first {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ]
    (α : Matrix κ μ ℝ) {A₁ : Matrix μ μ ℝ} (hA₁ : A₁.PosDef) :
    ∫ u in Set.Ici (0 : ℝ), (-u) • (α * A₁ * NormedSpace.exp ((-u) • A₁)) = -(α * A₁⁻¹) := by
  have hcomm := (-(leftMulMatCLM (α * A₁))).integral_comp_comm (integrableOn_smul_exp_neg_smul hA₁)
  rw [integral_Ici_smul_exp_neg_smul hA₁] at hcomm
  have hrew : (fun u : ℝ ↦ (-u) • (α * A₁ * NormedSpace.exp ((-u) • A₁))) =
      fun u : ℝ ↦ (-(leftMulMatCLM (α * A₁))) (u • NormedSpace.exp ((-u) • A₁)) := by
    funext u; simp [leftMulMatCLM, neg_smul]
  rw [hrew, hcomm]
  simp only [neg_apply, leftMulMatCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, sq, Matrix.mul_assoc α A₁, ← Matrix.mul_assoc A₁ A₁⁻¹,
    Matrix.mul_nonsing_inv A₁ (posDef_isUnit_det hA₁), Matrix.one_mul]

section App2Noise
variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
/-- Unscaled two-channel diffusion matrix `C * [1 | α * A₁⁻¹]` for the rescaled Markovian SDE. -/
def cgApp2SplitDiffusion (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) (Ψ : Matrix μ ι ℝ) :
    Matrix κ (κ ⊕ μ) ℝ :=
  cgRescaling A Φ * Matrix.fromCols 1 (cgCoupling A Φ Ψ * (cgOrthDrift A Ψ)⁻¹)
/-- Definitional expansion of `cgApp2SplitDiffusion`. -/
theorem cgApp2SplitDiffusion_def (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) (Ψ : Matrix μ ι ℝ) :
    cgApp2SplitDiffusion A Φ Ψ =
      cgRescaling A Φ * Matrix.fromCols 1 (cgCoupling A Φ Ψ * (cgOrthDrift A Ψ)⁻¹) := by rfl
/-- Entrywise evaluation of `cgApp2SplitDiffusion`. -/
@[simp] theorem cgApp2SplitDiffusion_apply (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ)
    (Ψ : Matrix μ ι ℝ) (i : κ) (j : κ ⊕ μ) :
    cgApp2SplitDiffusion A Φ Ψ i j =
      (cgRescaling A Φ * Matrix.fromCols 1 (cgCoupling A Φ Ψ * (cgOrthDrift A Ψ)⁻¹)) i j := by rfl
/-- Unscaled merged single-channel diffusion matrix `CFC.sqrt (cgRescaling A Φ)`. -/
def cgApp2MergedDiffusion (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) : Matrix κ κ ℝ :=
  CFC.sqrt (cgRescaling A Φ)
/-- Definitional expansion of `cgApp2MergedDiffusion`. -/
theorem cgApp2MergedDiffusion_def (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) :
    cgApp2MergedDiffusion A Φ = CFC.sqrt (cgRescaling A Φ) := by rfl
/-- Entrywise evaluation of `cgApp2MergedDiffusion`. -/
@[simp] theorem cgApp2MergedDiffusion_apply (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) (i j : κ) :
    cgApp2MergedDiffusion A Φ i j = CFC.sqrt (cgRescaling A Φ) i j := by rfl
/-- Noise covariance equivalence between the split two-channel and merged single-channel diffusions.
-/
theorem cgApp2_noiseCovariance_eq (β : ℝ) {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    {Ψ : Matrix μ ι ℝ} (hA : A.PosDef) (hΦΨ : IsOrthogonalComplementRows Φ Ψ) :
    (Real.sqrt (2 * β⁻¹) • cgApp2SplitDiffusion A Φ Ψ) *
      (Real.sqrt (2 * β⁻¹) • cgApp2SplitDiffusion A Φ Ψ)ᵀ =
      (Real.sqrt (2 * β⁻¹) • cgApp2MergedDiffusion A Φ) *
        (Real.sqrt (2 * β⁻¹) • cgApp2MergedDiffusion A Φ)ᵀ := by
  let C := cgRescaling A Φ
  have hΦ := (isOrthogonalComplementRows_iff.mp hΦΨ).1
  have hCdet : IsUnit C.det := posDef_isUnit_det (posDef_cgRescaling hA hΦ)
  have hA₁symm : ((cgOrthDrift A Ψ)⁻¹)ᵀ = (cgOrthDrift A Ψ)⁻¹ :=
    (isSymm_cgOrthDrift Ψ (posDef_isSymm hA)).inv.eq
  have hraw : Matrix.fromCols (1 : Matrix κ κ ℝ) (cgCoupling A Φ Ψ * (cgOrthDrift A Ψ)⁻¹) *
      (Matrix.fromCols (1 : Matrix κ κ ℝ) (cgCoupling A Φ Ψ * (cgOrthDrift A Ψ)⁻¹))ᵀ = C⁻¹ := by
    rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, Matrix.transpose_one,
      Matrix.mul_one, Matrix.transpose_mul, hA₁symm, inv_cgRescaling_eq_block hA hΦΨ, sq]
    simp only [Matrix.mul_assoc]
  have hsplit : cgApp2SplitDiffusion A Φ Ψ * (cgApp2SplitDiffusion A Φ Ψ)ᵀ = C := by
    rw [cgApp2SplitDiffusion_def, Matrix.transpose_mul, Matrix.mul_assoc C,
      ← Matrix.mul_assoc _ _ Cᵀ, hraw, (isSymm_cgRescaling Φ (posDef_isSymm hA)).eq,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv C hCdet, Matrix.one_mul]
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hsplit, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, cgApp2MergedDiffusion_def,
    (posDef_cgRescaling hA hΦ).posSemidef.sqrt_mul_transpose_sqrt]
/-- For `0 < β`, both split and merged diffusion covariances equal `(2 * β⁻¹) • cgRescaling A Φ`. -/
theorem cgApp2_noiseCovariance_eq_smul_cgRescaling {β : ℝ} (hβ : 0 < β)
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} {Ψ : Matrix μ ι ℝ}
    (hA : A.PosDef) (hΦΨ : IsOrthogonalComplementRows Φ Ψ) :
    (Real.sqrt (2 * β⁻¹) • cgApp2SplitDiffusion A Φ Ψ) *
        (Real.sqrt (2 * β⁻¹) • cgApp2SplitDiffusion A Φ Ψ)ᵀ = (2 * β⁻¹) • cgRescaling A Φ ∧
      (Real.sqrt (2 * β⁻¹) • cgApp2MergedDiffusion A Φ) *
        (Real.sqrt (2 * β⁻¹) • cgApp2MergedDiffusion A Φ)ᵀ = (2 * β⁻¹) • cgRescaling A Φ := by
  have hmerged : (Real.sqrt (2 * β⁻¹) • cgApp2MergedDiffusion A Φ) *
      (Real.sqrt (2 * β⁻¹) • cgApp2MergedDiffusion A Φ)ᵀ = (2 * β⁻¹) • cgRescaling A Φ := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt (by positivity), cgApp2MergedDiffusion_def,
      (posDef_cgRescaling hA (isOrthogonalComplementRows_iff.mp hΦΨ).1
        ).posSemidef.sqrt_mul_transpose_sqrt]
  exact ⟨(cgApp2_noiseCovariance_eq β hA hΦΨ).trans hmerged, hmerged⟩
/-- Gaussian increment law equivalence of the split `(w₀, w₁)` noise and merged `w₀` noise. -/
theorem cgApp2_noiseLaw_eq {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    {Ψ : Matrix μ ι ℝ} (hA : A.PosDef) (hΦΨ : IsOrthogonalComplementRows Φ Ψ) :
    (multivariateGaussian 0 (1 : Matrix (κ ⊕ μ) (κ ⊕ μ) ℝ)).map
        (Matrix.toEuclideanLin (Real.sqrt (2 * β⁻¹) • cgApp2SplitDiffusion A Φ Ψ)) =
      (multivariateGaussian 0 (1 : Matrix κ κ ℝ)).map
        (Matrix.toEuclideanLin (Real.sqrt (2 * β⁻¹) • cgApp2MergedDiffusion A Φ)) := by
  obtain ⟨h1, h2⟩ := cgApp2_noiseCovariance_eq_smul_cgRescaling hβ hA hΦΨ
  have hmap1 := TauCeti.Probability.map_affine_multivariateGaussian 0
    (Matrix.PosDef.one (n := κ ⊕ μ) (R := ℝ)).posSemidef
    (Real.sqrt (2 * β⁻¹) • cgApp2SplitDiffusion A Φ Ψ) 0
  have hmap2 := TauCeti.Probability.map_affine_multivariateGaussian 0
    (Matrix.PosDef.one (n := κ) (R := ℝ)).posSemidef
    (Real.sqrt (2 * β⁻¹) • cgApp2MergedDiffusion A Φ) 0
  simp only [add_zero, map_zero, Matrix.mul_one] at hmap1 hmap2; rw [hmap1, hmap2, h1, h2]
end App2Noise
end MoriZwanzigAndApproximations

/-! ### 3. Exact Coarse-Graining Eigenspace Equivalence and Collapse -/

section EquivalenceLemma
/-- Predicate asserting that the rows of `Φ` span `card κ` linearly independent eigenvectors of `A`.
-/
def RowsSpanEigenvectors {ι κ : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) : Prop :=
  ∃ (v : κ → ι → ℝ) (μ : κ → ℝ),
    LinearIndependent ℝ v ∧ (∀ k, A *ᵥ v k = μ k • v k) ∧
      Submodule.span ℝ (Set.range (fun k i ↦ Φ k i)) = Submodule.span ℝ (Set.range v)
/-- Definitional expansion of `RowsSpanEigenvectors`. -/
theorem rowsSpanEigenvectors_def {ι κ : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) :
    RowsSpanEigenvectors A Φ =
      (∃ (v : κ → ι → ℝ) (μ : κ → ℝ),
        LinearIndependent ℝ v ∧ (∀ k, A *ᵥ v k = μ k • v k) ∧
          Submodule.span ℝ (Set.range (fun k i ↦ Φ k i)) = Submodule.span ℝ (Set.range v)) := by rfl
/-- Logical characterization of `RowsSpanEigenvectors`. -/
@[simp] theorem rowsSpanEigenvectors_iff {ι κ : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    {Φ : Matrix κ ι ℝ} :
    RowsSpanEigenvectors A Φ ↔
      ∃ (v : κ → ι → ℝ) (μ : κ → ℝ),
        LinearIndependent ℝ v ∧ (∀ k, A *ᵥ v k = μ k • v k) ∧
          Submodule.span ℝ (Set.range (fun k i ↦ Φ k i)) = Submodule.span ℝ (Set.range v) := by rfl

private lemma span_rows_eq_range_mulVecLin_transpose {ι κ : Type*} [Fintype κ]
    (Φ : Matrix κ ι ℝ) :
    Submodule.span ℝ (Set.range (fun k i ↦ Φ k i)) = LinearMap.range Φᵀ.mulVecLin := by
  classical
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; refine ⟨Pi.single k 1, ?_⟩; ext j; simp
  · rintro _ ⟨x, rfl⟩
    have hsum : Φᵀ.mulVecLin x = ∑ k : κ, x k • (fun i ↦ Φ k i) := by
      ext j; rw [Matrix.mulVecLin_apply]
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, mul_comm]
    rw [hsum]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ (x k) (Submodule.subset_span ⟨k, rfl⟩)
/-- Transpose symmetry equivalence `Φ * A = cgDirectDrift A Φ * Φ ↔ A * Φᵀ = Φᵀ * cgDirectDrift A Φ`
for symmetric `A`. -/
theorem mul_eq_cgDirectDrift_mul_iff_mul_transpose_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.IsSymm) :
    Φ * A = cgDirectDrift A Φ * Φ ↔ A * Φᵀ = Φᵀ * cgDirectDrift A Φ := by
  have hA₀ : (cgDirectDrift A Φ)ᵀ = cgDirectDrift A Φ := (isSymm_cgDirectDrift Φ hA).eq
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have ht := congrArg Matrix.transpose h
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, hA.eq, hA₀] at ht
  · have ht := congrArg Matrix.transpose h
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, hA₀] using ht
/-- Orthogonal block-diagonalization equivalence `cgCoupling A Φ Ψ = 0 ↔ RowsSpanEigenvectors A Φ`.
-/
theorem cgCoupling_eq_zero_iff_rowsSpanEigenvectors {ι κ μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} {Ψ : Matrix μ ι ℝ}
    (hA : A.IsSymm) (hΦΨ : IsOrthogonalComplementRows Φ Ψ) :
    cgCoupling A Φ Ψ = 0 ↔ RowsSpanEigenvectors A Φ := by
  obtain ⟨hΦ, _, _, _⟩ := isOrthogonalComplementRows_iff.mp hΦΨ
  refine ⟨fun hα ↦ ?_, ?_⟩
  · let U := Matrix.fromRows Φ Ψ
    have hUtU : Uᵀ * U = 1 := transpose_fromRows_mul_fromRows hΦΨ
    have hblock : U * A * Uᵀ = Matrix.fromBlocks (cgDirectDrift A Φ) 0 0 (cgOrthDrift A Ψ) := by
      simpa only [U, hα, Matrix.transpose_zero] using fromRows_mul_mul_transpose_fromRows Φ Ψ hA
    have hA₀ : (cgDirectDrift A Φ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (isSymm_cgDirectDrift Φ hA).eq
    let b : Module.Basis κ ℝ (κ → ℝ) :=
      hA₀.eigenvectorBasis.toBasis.map (WithLp.linearEquiv 2 ℝ (κ → ℝ))
    let w : κ → (κ → ℝ) := fun k ↦ b k; let lam : κ → ℝ := hA₀.eigenvalues
    let v : κ → (ι → ℝ) := fun k ↦ Φᵀ *ᵥ w k
    have hv_li : LinearIndependent ℝ v := b.linearIndependent.map' Φᵀ.mulVecLin
      (LinearMap.ker_eq_bot.mpr (mulVec_transpose_injective_of_mul_transpose_eq_one hΦ))
    have hv_eig : ∀ k, A *ᵥ v k = lam k • v k := fun k ↦ by
      let v₀ : κ ⊕ μ → ℝ := Sum.elim (w k) 0
      have hUt_v₀ : Uᵀ *ᵥ v₀ = v k := by
        simp [U, v₀, v, Matrix.transpose_fromRows, Matrix.fromCols_mulVec]
      have hblock_v₀ : (U * A * Uᵀ) *ᵥ v₀ = lam k • v₀ := by
        rw [hblock, Matrix.fromBlocks_mulVec]; ext (i | j)
        · simpa [v₀, w, b, lam] using congrFun (hA₀.mulVec_eigenvectorBasis k) i
        · simp [v₀]
      have hmul := congrArg (Uᵀ *ᵥ ·) hblock_v₀
      have hUUt_A : Uᵀ * (U * A * Uᵀ) = A * Uᵀ := by
        rw [← Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Uᵀ U A, hUtU, Matrix.one_mul]
      rw [Matrix.mulVec_mulVec, hUUt_A, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, hUt_v₀] at hmul
      exact hmul
    have hspan_v : Submodule.span ℝ (Set.range v) =
        Submodule.span ℝ (Set.range (fun k i ↦ Φ k i)) := by
      have hrange : Set.range v = Φᵀ.mulVecLin '' Set.range w := by
        ext y; simp only [v, Set.mem_range, Set.mem_image, Matrix.mulVecLin_apply]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨w k, ⟨k, rfl⟩, hk⟩, fun ⟨_, ⟨k, rfl⟩, hk⟩ ↦ ⟨k, hk⟩⟩
      rw [hrange, ← Submodule.map_span Φᵀ.mulVecLin (Set.range w), b.span_eq, Submodule.map_top,
        span_rows_eq_range_mulVecLin_transpose]
    exact ⟨v, lam, hv_li, hv_eig, hspan_v.symm⟩
  · rintro ⟨v, lam, _, hv_eig, hspan⟩
    have htr : (cgCoupling A Φ Ψ)ᵀ = Ψ * A * Φᵀ := by
      rw [cgCoupling_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hA.eq, Matrix.mul_assoc]
    have hvanish : ∀ y ∈ Submodule.span ℝ (Set.range v), Ψ *ᵥ (A *ᵥ y) = 0 := by
      intro y hy; refine Submodule.span_induction ?_ (by simp) ?_ ?_ hy
      · rintro _ ⟨k, rfl⟩
        obtain ⟨c, hc⟩ : v k ∈ LinearMap.range Φᵀ.mulVecLin := by
          rw [← span_rows_eq_range_mulVecLin_transpose, hspan]
          exact Submodule.subset_span ⟨k, rfl⟩
        rw [hv_eig k, ← hc, Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          hΦΨ.transpose_mul_eq_zero, Matrix.zero_mulVec, smul_zero]
      · intro x₁ x₂ _ _ hx₁ hx₂; rw [Matrix.mulVec_add, Matrix.mulVec_add, hx₁, hx₂, add_zero]
      · intro c x _ hx; rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hx, smul_zero]
    have hαT : (cgCoupling A Φ Ψ)ᵀ = 0 := by
      ext m k
      have h0 := hvanish (Φᵀ *ᵥ Pi.single k (1 : ℝ)) (by
        rw [← hspan, span_rows_eq_range_mulVecLin_transpose]; exact ⟨Pi.single k 1, rfl⟩)
      rw [Matrix.mulVec_mulVec (Φᵀ *ᵥ Pi.single k 1) Ψ A,
        Matrix.mulVec_mulVec (Pi.single k 1) (Ψ * A) Φᵀ, ← htr] at h0
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun h0 m
    simpa using congrArg Matrix.transpose hαT
/-- Equivalence between `cgCoupling A Φ Ψ = 0` and `Φ * A = cgDirectDrift A Φ * Φ`. -/
theorem cgCoupling_eq_zero_iff_mul_eq_cgDirectDrift_mul {ι κ μ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} {Ψ : Matrix μ ι ℝ}
    (hΦΨ : IsOrthogonalComplementRows Φ Ψ) :
    cgCoupling A Φ Ψ = 0 ↔ Φ * A = cgDirectDrift A Φ * Φ := by
  obtain ⟨_, _, hΦΨ₀, hpart⟩ := isOrthogonalComplementRows_iff.mp hΦΨ
  refine ⟨fun hα ↦ ?_, fun hdec ↦ by rw [cgCoupling_def, hdec, Matrix.mul_assoc, hΦΨ₀,
    Matrix.mul_zero]⟩
  calc Φ * A = (Φ * A) * (Φᵀ * Φ + Ψᵀ * Ψ) := by rw [hpart, Matrix.mul_one]
    _ = cgDirectDrift A Φ * Φ + cgCoupling A Φ Ψ * Ψ := by
        rw [cgDirectDrift_def, cgCoupling_def, Matrix.mul_add]; simp only [Matrix.mul_assoc]
    _ = cgDirectDrift A Φ * Φ := by rw [hα, Matrix.zero_mul, add_zero]
/-- Equivalence `Φ * A = cgDirectDrift A Φ * Φ ↔ RowsSpanEigenvectors A Φ`. -/
theorem mul_eq_cgDirectDrift_mul_iff_rowsSpanEigenvectors {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.IsSymm) (hΦ : Φ * Φᵀ = 1) :
    Φ * A = cgDirectDrift A Φ * Φ ↔ RowsSpanEigenvectors A Φ := by
  classical
  obtain ⟨Ψ, hΦΨ⟩ := exists_orthogonalComplementRows_fintype hΦ
  exact (cgCoupling_eq_zero_iff_mul_eq_cgDirectDrift_mul hΦΨ).symm.trans
    (cgCoupling_eq_zero_iff_rowsSpanEigenvectors hA hΦΨ)

section TFAEAndCollapse
variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
/-- Equivalence `(cgDirectDrift A Φ)⁻¹ = (cgEffectiveDrift A Φ)⁻¹ ↔ cgDirectDrift A Φ =
cgEffectiveDrift A Φ`. -/
theorem inv_cgDirectDrift_eq_inv_cgEffectiveDrift_iff {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) :
    (cgDirectDrift A Φ)⁻¹ = (cgEffectiveDrift A Φ)⁻¹ ↔
      cgDirectDrift A Φ = cgEffectiveDrift A Φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hinv := congrArg Inv.inv h
  rwa [Matrix.nonsing_inv_nonsing_inv _ (posDef_isUnit_det (posDef_cgDirectDrift hA hΦ)),
    Matrix.nonsing_inv_nonsing_inv _ (posDef_isUnit_det (posDef_cgEffectiveDrift hA hΦ))] at hinv
/-- Schur-complement equivalence `cgDirectDrift A Φ = cgEffectiveDrift A Φ ↔ cgCoupling A Φ Ψ = 0`.
-/
theorem cgDirectDrift_eq_cgEffectiveDrift_iff_cgCoupling_eq_zero [Fintype μ] [DecidableEq μ]
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} {Ψ : Matrix μ ι ℝ}
    (hA : A.PosDef) (hΦΨ : IsOrthogonalComplementRows Φ Ψ) :
    cgDirectDrift A Φ = cgEffectiveDrift A Φ ↔ cgCoupling A Φ Ψ = 0 := by
  rw [cgEffectiveDrift_eq_schur hA hΦΨ]
  have hA₁inv : (cgOrthDrift A Ψ)⁻¹.PosDef :=
    (posDef_cgOrthDrift hA (isOrthogonalComplementRows_iff.mp hΦΨ).2.1).inv
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.zero_mul, Matrix.zero_mul, sub_zero]⟩
  have h0 : cgCoupling A Φ Ψ * (cgOrthDrift A Ψ)⁻¹ * (cgCoupling A Φ Ψ)ᵀ = 0 := by
    simpa using sub_eq_zero.mpr h.symm
  ext k m
  have hsq : ((cgCoupling A Φ Ψ)ᵀ *ᵥ Pi.single k 1) ⬝ᵥ
      ((cgOrthDrift A Ψ)⁻¹ *ᵥ ((cgCoupling A Φ Ψ)ᵀ *ᵥ Pi.single k 1)) = 0 := by
    calc ((cgCoupling A Φ Ψ)ᵀ *ᵥ Pi.single k 1) ⬝ᵥ
            ((cgOrthDrift A Ψ)⁻¹ *ᵥ ((cgCoupling A Φ Ψ)ᵀ *ᵥ Pi.single k 1))
        = (Pi.single k 1) ⬝ᵥ (cgCoupling A Φ Ψ *ᵥ ((cgOrthDrift A Ψ)⁻¹ *ᵥ
            ((cgCoupling A Φ Ψ)ᵀ *ᵥ Pi.single k 1))) := by
          conv_lhs => arg 1; rw [Matrix.mulVec_transpose]
          exact (Matrix.dotProduct_mulVec (Pi.single k 1) (cgCoupling A Φ Ψ) _).symm
      _ = (Pi.single k 1) ⬝ᵥ ((cgCoupling A Φ Ψ * (cgOrthDrift A Ψ)⁻¹ * (cgCoupling A Φ Ψ)ᵀ) *ᵥ
            Pi.single k 1) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.zero_mulVec, dotProduct_zero]
  have hiff := hA₁inv.posSemidef.dotProduct_mulVec_zero_iff
    (x := (cgCoupling A Φ Ψ)ᵀ *ᵥ Pi.single k 1)
  rw [star_trivial, hsq] at hiff
  have hvec : (cgCoupling A Φ Ψ)ᵀ *ᵥ Pi.single k 1 = 0 :=
    hA₁inv.mulVec_injective (by simpa only [Matrix.mulVec_zero] using hiff.mp rfl)
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.transpose_apply] using congrFun hvec m
/-- Six-way equivalence of exact coarse-graining conditions in the presence of `Ψ`. -/
theorem cgEquivalence_tfae [Fintype μ] [DecidableEq μ] {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    {Ψ : Matrix μ ι ℝ} (hA : A.PosDef) (hΦΨ : IsOrthogonalComplementRows Φ Ψ) :
    List.TFAE
      [ (cgDirectDrift A Φ)⁻¹ = (cgEffectiveDrift A Φ)⁻¹
      , cgDirectDrift A Φ = cgEffectiveDrift A Φ
      , cgCoupling A Φ Ψ = 0
      , RowsSpanEigenvectors A Φ
      , Φ * A = cgDirectDrift A Φ * Φ
      , A * Φᵀ = Φᵀ * cgDirectDrift A Φ ] := by
  have hΦ := (isOrthogonalComplementRows_iff.mp hΦΨ).1
  tfae_have 1 ↔ 2 := inv_cgDirectDrift_eq_inv_cgEffectiveDrift_iff hA hΦ
  tfae_have 2 ↔ 3 := cgDirectDrift_eq_cgEffectiveDrift_iff_cgCoupling_eq_zero hA hΦΨ
  tfae_have 3 ↔ 4 := cgCoupling_eq_zero_iff_rowsSpanEigenvectors (posDef_isSymm hA) hΦΨ
  tfae_have 3 ↔ 5 := cgCoupling_eq_zero_iff_mul_eq_cgDirectDrift_mul hΦΨ
  tfae_have 5 ↔ 6 := mul_eq_cgDirectDrift_mul_iff_mul_transpose_eq (posDef_isSymm hA)
  tfae_finish
/-- Three-item equivalence `(cgDirectDrift A Φ)⁻¹ = (cgEffectiveDrift A Φ)⁻¹ ↔
cgCoupling A Φ Ψ = 0 ↔ RowsSpanEigenvectors A Φ`. -/
theorem thm_equivalenceLemma [Fintype μ] [DecidableEq μ] {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    {Ψ : Matrix μ ι ℝ} (hA : A.PosDef) (hΦΨ : IsOrthogonalComplementRows Φ Ψ) :
    ((cgDirectDrift A Φ)⁻¹ = (cgEffectiveDrift A Φ)⁻¹ ↔ cgCoupling A Φ Ψ = 0) ∧
      (cgCoupling A Φ Ψ = 0 ↔ RowsSpanEigenvectors A Φ) :=
  ⟨(cgEquivalence_tfae hA hΦΨ).out 1 3, (cgEquivalence_tfae hA hΦΨ).out 3 4⟩
/-- Intrinsic `Ψ`-free five-way equivalence of exact coarse-graining conditions. -/
theorem cgEquivalence_intrinsic_tfae {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) :
    List.TFAE
      [ (cgDirectDrift A Φ)⁻¹ = (cgEffectiveDrift A Φ)⁻¹
      , cgDirectDrift A Φ = cgEffectiveDrift A Φ
      , RowsSpanEigenvectors A Φ
      , Φ * A = cgDirectDrift A Φ * Φ
      , A * Φᵀ = Φᵀ * cgDirectDrift A Φ ] := by
  obtain ⟨Ψ, hΦΨ⟩ := exists_orthogonalComplementRows_fintype hΦ
  tfae_have 1 ↔ 2 := inv_cgDirectDrift_eq_inv_cgEffectiveDrift_iff hA hΦ
  tfae_have 2 ↔ 4 := (cgDirectDrift_eq_cgEffectiveDrift_iff_cgCoupling_eq_zero hA hΦΨ).trans
    (cgCoupling_eq_zero_iff_mul_eq_cgDirectDrift_mul hΦΨ)
  tfae_have 4 ↔ 3 := mul_eq_cgDirectDrift_mul_iff_rowsSpanEigenvectors (posDef_isSymm hA) hΦ
  tfae_have 4 ↔ 5 := mul_eq_cgDirectDrift_mul_iff_mul_transpose_eq (posDef_isSymm hA)
  tfae_finish
/-- Under `RowsSpanEigenvectors A Φ`, the rescaling matrix `cgRescaling A Φ` collapses to `1`. -/
theorem cgRescaling_eq_one_of_rowsSpanEigenvectors {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (h : RowsSpanEigenvectors A Φ) :
    cgRescaling A Φ = 1 := by
  obtain ⟨Ψ, hΦΨ⟩ := exists_orthogonalComplementRows_fintype hΦ
  have hα : cgCoupling A Φ Ψ = 0 := ((cgEquivalence_tfae hA hΦΨ).out 3 4).mpr h
  rw [cgRescaling_eq_block hA hΦΨ, hα, Matrix.zero_mul, Matrix.zero_mul, add_zero, inv_one]
/-- Exact semigroup intertwining `Φ * exp(t • A) = exp(t • cgDirectDrift A Φ) * Φ`. -/
theorem mul_exp_smul_eq_exp_smul_cgDirectDrift_mul {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hdec : Φ * A = cgDirectDrift A Φ * Φ) (t : ℝ) :
    Φ * NormedSpace.exp (t • A) = NormedSpace.exp (t • cgDirectDrift A Φ) * Φ :=
  exp_mul_eq_mul_exp_of_mul_eq (by rw [Matrix.mul_smul, Matrix.smul_mul, hdec])
/-- Under `RowsSpanEigenvectors A Φ`, `cgAutocovApp1 β A Φ` equals the exact `cgAutocovFull β A Φ`.
-/
theorem cgAutocovApp1_eq_cgAutocovFull_of_rowsSpanEigenvectors (β : ℝ) {A : Matrix ι ι ℝ}
    {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (h : RowsSpanEigenvectors A Φ) :
    cgAutocovApp1 β A Φ = cgAutocovFull β A Φ := by
  have hB : cgDirectDrift A Φ = cgEffectiveDrift A Φ :=
    ((cgEquivalence_intrinsic_tfae hA hΦ).out 2 3).mpr h
  have hdec : Φ * A = cgDirectDrift A Φ * Φ :=
    ((cgEquivalence_intrinsic_tfae hA hΦ).out 4 3).mpr h
  have hinv_inter : Φ * A⁻¹ = (cgDirectDrift A Φ)⁻¹ * Φ := by
    calc Φ * A⁻¹ = ((cgDirectDrift A Φ)⁻¹ * cgDirectDrift A Φ) * (Φ * A⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ (posDef_isUnit_det (posDef_cgDirectDrift hA hΦ)),
            Matrix.one_mul]
      _ = (cgDirectDrift A Φ)⁻¹ * (cgDirectDrift A Φ * Φ) * A⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (cgDirectDrift A Φ)⁻¹ * Φ := by
          rw [← hdec, Matrix.mul_assoc, Matrix.mul_assoc Φ A A⁻¹,
            Matrix.mul_nonsing_inv A (posDef_isUnit_det hA), Matrix.mul_one]
  funext τ
  rw [cgAutocovApp1_apply, cgAutocovFull_apply, ← hB, hinv_inter, ← neg_smul, ← neg_smul,
    Matrix.mul_assoc (cgDirectDrift A Φ)⁻¹ Φ _,
    mul_exp_smul_eq_exp_smul_cgDirectDrift_mul hdec (-τ)]
  congr 1; simp only [Matrix.mul_assoc, hΦ, Matrix.mul_one]
/-- Under `RowsSpanEigenvectors A Φ`, `cgAutocovApp2 β A Φ` equals the exact `cgAutocovFull β A Φ`.
-/
theorem cgAutocovApp2_eq_cgAutocovFull_of_rowsSpanEigenvectors (β : ℝ) {A : Matrix ι ι ℝ}
    {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (h : RowsSpanEigenvectors A Φ) :
    cgAutocovApp2 β A Φ = cgAutocovFull β A Φ := by
  have h21 : cgAutocovApp2 β A Φ = cgAutocovApp1 β A Φ := by
    funext τ; rw [cgAutocovApp2_apply, cgAutocovApp1_apply,
      cgRescaling_eq_one_of_rowsSpanEigenvectors hA hΦ h, Matrix.mul_one]
  exact h21.trans (cgAutocovApp1_eq_cgAutocovFull_of_rowsSpanEigenvectors β hA hΦ h)
end TFAEAndCollapse
end EquivalenceLemma

/-! ### 4. Equilibrium Gaussian Laws, Lyapunov Uniqueness, and Ergodicity -/

section EquilibriumStatistics
/-- Full Boltzmann–Gibbs Gaussian equilibrium measure `N(0, β⁻¹ • A⁻¹)` on `EuclideanSpace ℝ ι`. -/
def fullEquilibriumMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ℝ) (A : Matrix ι ι ℝ) :
    Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 (β⁻¹ • A⁻¹)
/-- Definitional expansion of `fullEquilibriumMeasure`. -/
theorem fullEquilibriumMeasure_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ℝ) (A : Matrix ι ι ℝ) :
    fullEquilibriumMeasure β A = multivariateGaussian 0 (β⁻¹ • A⁻¹) := by rfl
/-- Gaussianity instance for `fullEquilibriumMeasure`. -/
scoped instance isGaussian_fullEquilibriumMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ℝ) (A : Matrix ι ι ℝ) : IsGaussian (fullEquilibriumMeasure β A) := by
  rw [fullEquilibriumMeasure_def]; infer_instance
/-- Uncorrected projected Gaussian equilibrium measure `N(0, β⁻¹ • (cgDirectDrift A Φ)⁻¹)`. -/
def app0EquilibriumMeasure {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) : Measure (EuclideanSpace ℝ κ) :=
  multivariateGaussian 0 (β⁻¹ • (cgDirectDrift A Φ)⁻¹)
/-- Definitional expansion of `app0EquilibriumMeasure`. -/
theorem app0EquilibriumMeasure_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) :
    app0EquilibriumMeasure β A Φ = multivariateGaussian 0 (β⁻¹ • (cgDirectDrift A Φ)⁻¹) := by rfl
/-- Gaussianity instance for `app0EquilibriumMeasure`. -/
scoped instance isGaussian_app0EquilibriumMeasure {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) :
    IsGaussian (app0EquilibriumMeasure β A Φ) := by rw [app0EquilibriumMeasure_def]; infer_instance
/-- First-order Markovian Gaussian equilibrium measure `N(0, β⁻¹ • (cgEffectiveDrift A Φ)⁻¹)`. -/
def app1EquilibriumMeasure {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) : Measure (EuclideanSpace ℝ κ) :=
  multivariateGaussian 0 (β⁻¹ • (cgEffectiveDrift A Φ)⁻¹)
/-- Definitional expansion of `app1EquilibriumMeasure`. -/
theorem app1EquilibriumMeasure_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) :
    app1EquilibriumMeasure β A Φ =
      multivariateGaussian 0 (β⁻¹ • (cgEffectiveDrift A Φ)⁻¹) := by rfl
/-- Gaussianity instance for `app1EquilibriumMeasure`. -/
scoped instance isGaussian_app1EquilibriumMeasure {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) :
    IsGaussian (app1EquilibriumMeasure β A Φ) := by rw [app1EquilibriumMeasure_def]; infer_instance
/-- Rescaled Markovian Gaussian equilibrium measure `N(0, β⁻¹ • (cgEffectiveDrift A Φ)⁻¹)`. -/
def app2EquilibriumMeasure {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) : Measure (EuclideanSpace ℝ κ) :=
  multivariateGaussian 0 (β⁻¹ • (cgEffectiveDrift A Φ)⁻¹)
/-- Definitional expansion of `app2EquilibriumMeasure`. -/
theorem app2EquilibriumMeasure_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) :
    app2EquilibriumMeasure β A Φ =
      multivariateGaussian 0 (β⁻¹ • (cgEffectiveDrift A Φ)⁻¹) := by rfl
/-- Gaussianity instance for `app2EquilibriumMeasure`. -/
scoped instance isGaussian_app2EquilibriumMeasure {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) :
    IsGaussian (app2EquilibriumMeasure β A Φ) := by rw [app2EquilibriumMeasure_def]; infer_instance

private lemma infiniteControllabilityGramian_neg_posDef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {β : ℝ} (hβ : 0 < β) {D : Matrix κ κ ℝ} (hD : D.PosDef) :
    Matrix.infiniteControllabilityGramian (-D) (Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ)) =
      β⁻¹ • D⁻¹ := by
  have hDdet : IsUnit D.det := posDef_isUnit_det hD
  refine ((posDef_isHurwitzStable_neg
    hD).eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq ?_).symm
  rw [Matrix.neg_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv D hDdet, Matrix.transpose_neg,
    (posDef_isSymm hD).eq, Matrix.mul_neg, Matrix.smul_mul, Matrix.nonsing_inv_mul D hDdet,
    ← neg_add, ← two_smul ℝ, smul_smul, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, Real.mul_self_sqrt (by positivity)]
/-- Infinite controllability Gramian of the uncorrected projected drift `-cgDirectDrift A Φ`. -/
theorem infiniteControllabilityGramian_app0 {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef)
    (hΦ : Φ * Φᵀ = 1) :
    Matrix.infiniteControllabilityGramian (-cgDirectDrift A Φ)
      (Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ)) = β⁻¹ • (cgDirectDrift A Φ)⁻¹ :=
  infiniteControllabilityGramian_neg_posDef hβ (posDef_cgDirectDrift hA hΦ)
/-- Unique stationary Lyapunov covariance characterization for the uncorrected projected SDE. -/
theorem lyapunov_stationary_app0_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef)
    (hΦ : Φ * Φᵀ = 1) (X : Matrix κ κ ℝ) :
    (-cgDirectDrift A Φ) * X + X * (-cgDirectDrift A Φ)ᵀ =
        -((Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ)) *
          (Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ))ᵀ) ↔
      X = β⁻¹ • (cgDirectDrift A Φ)⁻¹ := by
  have hH := isHurwitzStable_neg_cgDirectDrift hA hΦ
  rw [← infiniteControllabilityGramian_app0 hβ hA hΦ]
  exact ⟨fun h ↦ hH.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq h,
    fun h ↦ h ▸ hH.mul_infiniteControllabilityGramian_add_mul_transpose _⟩

section StationaryAndErgodic
variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
/-- Infinite controllability Gramian of the first-order effective drift `-cgEffectiveDrift A Φ`. -/
theorem infiniteControllabilityGramian_app1 {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) :
    Matrix.infiniteControllabilityGramian (-cgEffectiveDrift A Φ)
      (Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ)) = β⁻¹ • (cgEffectiveDrift A Φ)⁻¹ :=
  infiniteControllabilityGramian_neg_posDef hβ (posDef_cgEffectiveDrift hA hΦ)
/-- Unique stationary Lyapunov covariance characterization for the first-order Markovian SDE. -/
theorem lyapunov_stationary_app1_iff {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (X : Matrix κ κ ℝ) :
    (-cgEffectiveDrift A Φ) * X + X * (-cgEffectiveDrift A Φ)ᵀ =
        -((Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ)) *
          (Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ))ᵀ) ↔
      X = β⁻¹ • (cgEffectiveDrift A Φ)⁻¹ := by
  have hH := isHurwitzStable_neg_cgEffectiveDrift hA hΦ
  rw [← infiniteControllabilityGramian_app1 hβ hA hΦ]
  exact ⟨fun h ↦ hH.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq h,
    fun h ↦ h ▸ hH.mul_infiniteControllabilityGramian_add_mul_transpose _⟩
/-- Infinite controllability Gramian of the rescaled effective drift `-(C * B)`. -/
theorem infiniteControllabilityGramian_app2 {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) :
    Matrix.infiniteControllabilityGramian (-(cgRescaling A Φ * cgEffectiveDrift A Φ))
      (Real.sqrt (2 * β⁻¹) • CFC.sqrt (cgRescaling A Φ)) = β⁻¹ • (cgEffectiveDrift A Φ)⁻¹ := by
  refine ((isHurwitzStable_neg_cgRescaling_mul_cgEffectiveDrift hA
    hΦ).eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq ?_).symm
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
    lyapunov_neg_cgRescaling_mul_cgEffectiveDrift hA hΦ, smul_neg, smul_smul, mul_comm β⁻¹ 2,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt (by positivity),
    (posDef_cgRescaling hA hΦ).posSemidef.sqrt_mul_transpose_sqrt]
/-- Unique stationary Lyapunov covariance characterization for the rescaled Markovian SDE. -/
theorem lyapunov_stationary_app2_iff {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (X : Matrix κ κ ℝ) :
    (-(cgRescaling A Φ * cgEffectiveDrift A Φ)) * X +
        X * (-(cgRescaling A Φ * cgEffectiveDrift A Φ))ᵀ =
        -((Real.sqrt (2 * β⁻¹) • CFC.sqrt (cgRescaling A Φ)) *
          (Real.sqrt (2 * β⁻¹) • CFC.sqrt (cgRescaling A Φ))ᵀ) ↔
      X = β⁻¹ • (cgEffectiveDrift A Φ)⁻¹ := by
  have hH := isHurwitzStable_neg_cgRescaling_mul_cgEffectiveDrift hA hΦ
  rw [← infiniteControllabilityGramian_app2 hβ hA hΦ]
  exact ⟨fun h ↦ hH.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq h,
    fun h ↦ h ▸ hH.mul_infiniteControllabilityGramian_add_mul_transpose _⟩
/-- Duhamel memory-drift vector induced by an initial orthogonal coordinate `ζ₀`. -/
def cgMemoryDrift [Fintype μ] [DecidableEq μ] (D : Matrix κ κ ℝ) (α_eff : Matrix κ μ ℝ)
    (A₁ : Matrix μ μ ℝ) (ζ₀ : μ → ℝ) (t : ℝ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (∫ s in (0 : ℝ)..t,
    (NormedSpace.exp ((t - s) • (-D)) * α_eff * NormedSpace.exp ((-s) • A₁)) *ᵥ ζ₀)
/-- Function-level definitional expansion of `cgMemoryDrift`. -/
theorem cgMemoryDrift_def [Fintype μ] [DecidableEq μ] (D : Matrix κ κ ℝ) (α_eff : Matrix κ μ ℝ)
    (A₁ : Matrix μ μ ℝ) (ζ₀ : μ → ℝ) :
    cgMemoryDrift D α_eff A₁ ζ₀ = fun t ↦ WithLp.toLp 2 (∫ s in (0 : ℝ)..t,
      (NormedSpace.exp ((t - s) • (-D)) * α_eff * NormedSpace.exp ((-s) • A₁)) *ᵥ ζ₀) := by rfl
/-- Time-`t` evaluation of `cgMemoryDrift`. -/
@[simp] theorem cgMemoryDrift_apply [Fintype μ] [DecidableEq μ] (D : Matrix κ κ ℝ)
    (α_eff : Matrix κ μ ℝ) (A₁ : Matrix μ μ ℝ) (ζ₀ : μ → ℝ) (t : ℝ) :
    cgMemoryDrift D α_eff A₁ ζ₀ t = WithLp.toLp 2 (∫ s in (0 : ℝ)..t,
      (NormedSpace.exp ((t - s) • (-D)) * α_eff * NormedSpace.exp ((-s) • A₁)) *ᵥ ζ₀) := by rfl
/-- Exponential decay `cgMemoryDrift D α_eff A₁ ζ₀ t → 0` as `t → +∞`. -/
theorem tendsto_cgMemoryDrift_atTop_zero [Fintype μ] [DecidableEq μ] {D : Matrix κ κ ℝ}
    (hD : (-D).IsHurwitzStable) (α_eff : Matrix κ μ ℝ) {A₁ : Matrix μ μ ℝ} (hA₁ : A₁.PosDef)
    (ζ₀ : μ → ℝ) : Tendsto (cgMemoryDrift D α_eff A₁ ζ₀) atTop (𝓝 0) := by
  obtain ⟨K₁, γ₁, hK₁, hγ₁, hdec₁⟩ := hD.exists_l2_opNorm_exp_smul_le
  obtain ⟨K₂, γ₂, hK₂, hγ₂, hdec₂⟩ := (posDef_isHurwitzStable_neg hA₁).exists_l2_opNorm_exp_smul_le
  let γ := min γ₁ γ₂; have hγ : 0 < γ := lt_min hγ₁ hγ₂
  let C₀ := K₁ * ‖α_eff‖ * K₂ * ‖(WithLp.toLp 2 ζ₀ : EuclideanSpace ℝ μ)‖
  have hraw : Tendsto (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t,
      (NormedSpace.exp ((t - s) • (-D)) * α_eff * NormedSpace.exp ((-s) • A₁)) *ᵥ ζ₀)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ (2 * C₀ / γ) * Real.exp (-(γ / 2) * t)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hint_bound : ∀ s ∈ Set.uIoc (0 : ℝ) t,
          ‖(NormedSpace.exp ((t - s) • (-D)) * α_eff * NormedSpace.exp ((-s) • A₁)) *ᵥ ζ₀‖ ≤
            C₀ * Real.exp (-γ * t) := fun s hs ↦ by
        rw [Set.uIoc_of_le ht] at hs
        have hs0 : 0 ≤ s := hs.1.le; have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
        let M_s := NormedSpace.exp ((t - s) • (-D)) * α_eff * NormedSpace.exp ((-s) • A₁)
        have hM_norm : ‖M_s‖ ≤ (K₁ * Real.exp (-γ₁ * (t - s))) * ‖α_eff‖ *
            (K₂ * Real.exp (-γ₂ * s)) := by
          dsimp [M_s]; rw [neg_smul, ← smul_neg]
          exact ((Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))).trans
            (mul_le_mul (mul_le_mul_of_nonneg_right (hdec₁ (t - s) hts) (norm_nonneg _))
              (hdec₂ s hs0) (norm_nonneg _) (by positivity))
        have hexp_le : Real.exp (-γ₁ * (t - s)) * Real.exp (-γ₂ * s) ≤ Real.exp (-γ * t) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          linarith [mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left γ₁ γ₂)) hts,
            mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right γ₁ γ₂)) hs0]
        have hv_norm : ‖M_s *ᵥ ζ₀‖ ≤ ‖M_s‖ * ‖(WithLp.toLp 2 ζ₀ : EuclideanSpace ℝ μ)‖ :=
          ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
            PiLp.norm_apply_le (WithLp.toLp 2 (M_s *ᵥ ζ₀)) i).trans
            (Matrix.l2_opNorm_mulVec M_s (WithLp.toLp 2 ζ₀))
        calc ‖M_s *ᵥ ζ₀‖ ≤ ((K₁ * Real.exp (-γ₁ * (t - s))) * ‖α_eff‖ * (K₂ * Real.exp (-γ₂ * s))) *
                ‖(WithLp.toLp 2 ζ₀ : EuclideanSpace ℝ μ)‖ :=
              hv_norm.trans (mul_le_mul_of_nonneg_right hM_norm (norm_nonneg _))
          _ = C₀ * (Real.exp (-γ₁ * (t - s)) * Real.exp (-γ₂ * s)) := by dsimp [C₀]; ring
          _ ≤ C₀ * Real.exp (-γ * t) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      have hconst := intervalIntegral.norm_integral_le_of_norm_le_const hint_bound
      rw [sub_zero, abs_of_nonneg ht] at hconst
      calc ‖∫ s in (0 : ℝ)..t,
              (NormedSpace.exp ((t - s) • (-D)) * α_eff * NormedSpace.exp ((-s) • A₁)) *ᵥ ζ₀‖
          ≤ (C₀ * Real.exp (-γ * t)) * ((2 / γ) * Real.exp ((γ / 2) * t)) :=
            hconst.trans (mul_le_mul_of_nonneg_left (le_two_div_mul_exp_half hγ) (by positivity))
        _ = (2 * C₀ / γ) * Real.exp (-(γ / 2) * t) := by
            rw [show (C₀ * Real.exp (-γ * t)) * ((2 / γ) * Real.exp ((γ / 2) * t)) =
              (2 * C₀ / γ) * (Real.exp (-γ * t) * Real.exp ((γ / 2) * t)) by ring, ← Real.exp_add]
            congr 2; ring
    · have harg : Tendsto (fun t : ℝ ↦ -(γ / 2) * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul (2 * C₀ / γ)
  have hcont_lp : Continuous (fun v : κ → ℝ ↦ (WithLp.toLp 2 v : EuclideanSpace ℝ κ)) :=
    PiLp.continuous_toLp 2 (fun _ : κ ↦ ℝ)
  exact ((hcont_lp.continuousAt.tendsto).comp hraw).congr fun _ ↦ rfl
/-- Weak convergence of Hurwitz Ornstein–Uhlenbeck laws perturbed by any decaying memory drift. -/
theorem tendsto_multivariateGaussian_ouCovariance_add_drift {ν : Type*} [Fintype ν]
    {M : Matrix κ κ ℝ} (hM : M.IsHurwitzStable) (G : Matrix κ ν ℝ) {S₀ : Matrix κ κ ℝ}
    (hS₀ : S₀.PosSemidef) (m₀ : EuclideanSpace ℝ κ) {m_mem : ℝ → EuclideanSpace ℝ κ}
    (hm_mem : Tendsto m_mem atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦
      (multivariateGaussian ((NormedSpace.exp (t • M)).toEuclideanLin m₀ + m_mem t)
        (Matrix.ouCovariance M G S₀ t)).toProbabilityMeasure) atTop
      (𝓝 (multivariateGaussian 0
        (Matrix.infiniteControllabilityGramian M G)).toProbabilityMeasure) := by
  classical
  have hmean0 : Tendsto (fun t : ℝ ↦ (NormedSpace.exp (t • M)).toEuclideanLin m₀) atTop (𝓝 0) := by
    have hcont : Continuous fun Q : Matrix κ κ ℝ ↦ Q.toEuclideanLin m₀ :=
      ((PiLp.continuous_toLp 2 (fun _ : κ ↦ ℝ)).comp
        ((continuous_id : Continuous fun Q : Matrix κ κ ℝ ↦ Q).matrix_mulVec
          continuous_const)).congr fun _ ↦ rfl
    simpa only [Function.comp_def, map_zero, LinearMap.zero_apply] using
      hcont.continuousAt.tendsto.comp hM.tendsto_exp_smul_atTop_zero
  have hmean :
      Tendsto (fun t : ℝ ↦ (NormedSpace.exp (t • M)).toEuclideanLin m₀ + m_mem t) atTop (𝓝 0) := by
    simpa only [add_zero] using hmean0.add hm_mem
  let S_inf := Matrix.infiniteControllabilityGramian M G
  have hS_inf_psd : S_inf.PosSemidef := Matrix.posSemidef_infiniteControllabilityGramian M G
  have hS_psd : ∀ᶠ t in atTop, (Matrix.ouCovariance M G S₀ t).PosSemidef :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ Matrix.posSemidef_ouCovariance M G hS₀ ht
  let S_sub : ℝ → {Q : Matrix κ κ ℝ // Q.PosSemidef} := fun t ↦
    if ht : (Matrix.ouCovariance M G S₀ t).PosSemidef then ⟨Matrix.ouCovariance M G S₀ t, ht⟩
    else ⟨S_inf, hS_inf_psd⟩
  have hcov : Tendsto S_sub atTop (𝓝 ⟨S_inf, hS_inf_psd⟩) :=
    tendsto_subtype_rng.mpr <| (hM.tendsto_ouCovariance G S₀).congr' <| by
      filter_upwards [hS_psd] with t ht; dsimp only [S_sub]; split_ifs; rfl
  have hcont_gauss : Continuous fun p : EuclideanSpace ℝ κ × {Q : Matrix κ κ ℝ // Q.PosSemidef} ↦
      (multivariateGaussian p.1 p.2.1).toProbabilityMeasure :=
    Continuous.multivariateGaussian continuous_fst (continuous_subtype_val.comp continuous_snd)
      (fun p ↦ p.2.2)
  refine ((hcont_gauss.tendsto (0, ⟨S_inf, hS_inf_psd⟩)).comp (hmean.prodMk_nhds hcov)).congr' ?_
  filter_upwards [hS_psd] with t ht; dsimp only [Function.comp_def, S_sub]; split_ifs; rfl
/-- Ergodicity of the uncorrected projected SDE: weak convergence to `app0EquilibriumMeasure`. -/
theorem tendsto_app0_equilibrium [Fintype μ] [DecidableEq μ] {β : ℝ} (hβ : 0 < β)
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} {Ψ : Matrix μ ι ℝ} (hA : A.PosDef)
    (hΦΨ : IsOrthogonalComplementRows Φ Ψ) (m₀ : EuclideanSpace ℝ κ) {S₀ : Matrix κ κ ℝ}
    (hS₀ : S₀.PosSemidef) (ζ₀ : μ → ℝ) :
    Tendsto (fun t : ℝ ↦
      (multivariateGaussian
        ((NormedSpace.exp (t • (-cgDirectDrift A Φ))).toEuclideanLin m₀ +
          cgMemoryDrift (cgDirectDrift A Φ) (cgCoupling A Φ Ψ) (cgOrthDrift A Ψ) ζ₀ t)
        (Matrix.ouCovariance (-cgDirectDrift A Φ)
          (Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ)) S₀ t)).toProbabilityMeasure)
      atTop (𝓝 (app0EquilibriumMeasure β A Φ).toProbabilityMeasure) := by
  obtain ⟨hΦ, hΨ, _, _⟩ := isOrthogonalComplementRows_iff.mp hΦΨ
  have hH := isHurwitzStable_neg_cgDirectDrift hA hΦ
  have hlim := tendsto_multivariateGaussian_ouCovariance_add_drift hH
    (Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ)) hS₀ m₀
    (tendsto_cgMemoryDrift_atTop_zero hH (cgCoupling A Φ Ψ) (posDef_cgOrthDrift hA hΨ) ζ₀)
  have heq : (multivariateGaussian 0 (Matrix.infiniteControllabilityGramian (-cgDirectDrift A Φ)
      (Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ)))).toProbabilityMeasure =
      (app0EquilibriumMeasure β A Φ).toProbabilityMeasure := by
    ext s; simp only [Measure.coe_toProbabilityMeasure,
      infiniteControllabilityGramian_app0 hβ hA hΦ, app0EquilibriumMeasure_def]
  rwa [heq] at hlim
/-- Ergodicity of the first-order Markovian SDE: weak convergence to `app1EquilibriumMeasure`. -/
theorem tendsto_app1_equilibrium [Fintype μ] [DecidableEq μ] {β : ℝ} (hβ : 0 < β)
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} {Ψ : Matrix μ ι ℝ} (hA : A.PosDef)
    (hΦΨ : IsOrthogonalComplementRows Φ Ψ) (m₀ : EuclideanSpace ℝ κ) {S₀ : Matrix κ κ ℝ}
    (hS₀ : S₀.PosSemidef) (ζ₀ : μ → ℝ) :
    Tendsto (fun t : ℝ ↦
      (multivariateGaussian
        ((NormedSpace.exp (t • (-cgEffectiveDrift A Φ))).toEuclideanLin m₀ +
          cgMemoryDrift (cgEffectiveDrift A Φ) (cgCoupling A Φ Ψ) (cgOrthDrift A Ψ) ζ₀ t)
        (Matrix.ouCovariance (-cgEffectiveDrift A Φ)
          (Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ)) S₀ t)).toProbabilityMeasure)
      atTop (𝓝 (app1EquilibriumMeasure β A Φ).toProbabilityMeasure) := by
  obtain ⟨hΦ, hΨ, _, _⟩ := isOrthogonalComplementRows_iff.mp hΦΨ
  have hH := isHurwitzStable_neg_cgEffectiveDrift hA hΦ
  have hlim := tendsto_multivariateGaussian_ouCovariance_add_drift hH
    (Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ)) hS₀ m₀
    (tendsto_cgMemoryDrift_atTop_zero hH (cgCoupling A Φ Ψ) (posDef_cgOrthDrift hA hΨ) ζ₀)
  have heq : (multivariateGaussian 0 (Matrix.infiniteControllabilityGramian (-cgEffectiveDrift A Φ)
      (Real.sqrt (2 * β⁻¹) • (1 : Matrix κ κ ℝ)))).toProbabilityMeasure =
      (app1EquilibriumMeasure β A Φ).toProbabilityMeasure := by
    ext s; simp only [Measure.coe_toProbabilityMeasure,
      infiniteControllabilityGramian_app1 hβ hA hΦ, app1EquilibriumMeasure_def]
  rwa [heq] at hlim
/-- Ergodicity of the rescaled Markovian SDE: weak convergence to `app2EquilibriumMeasure`. -/
theorem tendsto_app2_equilibrium [Fintype μ] [DecidableEq μ] {β : ℝ} (hβ : 0 < β)
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} {Ψ : Matrix μ ι ℝ} (hA : A.PosDef)
    (hΦΨ : IsOrthogonalComplementRows Φ Ψ) (m₀ : EuclideanSpace ℝ κ) {S₀ : Matrix κ κ ℝ}
    (hS₀ : S₀.PosSemidef) (ζ₀ : μ → ℝ) :
    Tendsto (fun t : ℝ ↦
      (multivariateGaussian
        ((NormedSpace.exp (t • (-(cgRescaling A Φ * cgEffectiveDrift A Φ)))).toEuclideanLin m₀ +
          cgMemoryDrift (cgRescaling A Φ * cgEffectiveDrift A Φ)
            (cgRescaling A Φ * cgCoupling A Φ Ψ) (cgOrthDrift A Ψ) ζ₀ t)
        (Matrix.ouCovariance (-(cgRescaling A Φ * cgEffectiveDrift A Φ))
          (Real.sqrt (2 * β⁻¹) • CFC.sqrt (cgRescaling A Φ)) S₀ t)).toProbabilityMeasure)
      atTop (𝓝 (app2EquilibriumMeasure β A Φ).toProbabilityMeasure) := by
  obtain ⟨hΦ, hΨ, _, _⟩ := isOrthogonalComplementRows_iff.mp hΦΨ
  have hH := isHurwitzStable_neg_cgRescaling_mul_cgEffectiveDrift hA hΦ
  have hlim := tendsto_multivariateGaussian_ouCovariance_add_drift hH
    (Real.sqrt (2 * β⁻¹) • CFC.sqrt (cgRescaling A Φ)) hS₀ m₀
    (tendsto_cgMemoryDrift_atTop_zero hH (cgRescaling A Φ * cgCoupling A Φ Ψ)
      (posDef_cgOrthDrift hA hΨ) ζ₀)
  have heq : (multivariateGaussian 0
      (Matrix.infiniteControllabilityGramian (-(cgRescaling A Φ * cgEffectiveDrift A Φ))
        (Real.sqrt (2 * β⁻¹) • CFC.sqrt (cgRescaling A Φ)))).toProbabilityMeasure =
      (app2EquilibriumMeasure β A Φ).toProbabilityMeasure := by
    ext s; simp only [Measure.coe_toProbabilityMeasure,
      infiniteControllabilityGramian_app2 hβ hA hΦ, app2EquilibriumMeasure_def]
  rwa [heq] at hlim
private lemma map_toEuclideanLin_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (Φ : Matrix κ ι ℝ) :
    (multivariateGaussian 0 S).map (Matrix.toEuclideanLin Φ) =
      multivariateGaussian 0 (Φ * S * Φᵀ) := by
  simpa only [add_zero, map_zero] using TauCeti.Probability.map_affine_multivariateGaussian 0 hS Φ 0
/-- Coarse-grained pushforward of `fullEquilibriumMeasure β A` under `Matrix.toEuclideanLin Φ`. -/
theorem map_toEuclideanLin_fullEquilibriumMeasure {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (Φ : Matrix κ ι ℝ) :
    (fullEquilibriumMeasure β A).map (Matrix.toEuclideanLin Φ) =
      multivariateGaussian 0 (β⁻¹ • (Φ * A⁻¹ * Φᵀ)) := by
  rw [fullEquilibriumMeasure_def, map_toEuclideanLin_multivariateGaussian
    (hA.inv.posSemidef.smul (inv_nonneg.mpr hβ.le)) Φ, Matrix.mul_smul, Matrix.smul_mul]
/-- Exact equality `app1EquilibriumMeasure β A Φ = app2EquilibriumMeasure β A Φ`. -/
theorem app1EquilibriumMeasure_eq_app2EquilibriumMeasure (β : ℝ) (A : Matrix ι ι ℝ)
    (Φ : Matrix κ ι ℝ) : app1EquilibriumMeasure β A Φ = app2EquilibriumMeasure β A Φ := by rfl
/-- Exact agreement of `app1EquilibriumMeasure` with the coarse-grained full equilibrium law. -/
theorem app1EquilibriumMeasure_eq_map_fullEquilibriumMeasure {β : ℝ} (hβ : 0 < β)
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) :
    app1EquilibriumMeasure β A Φ = (fullEquilibriumMeasure β A).map (Matrix.toEuclideanLin Φ) := by
  rw [app1EquilibriumMeasure_def, map_toEuclideanLin_fullEquilibriumMeasure hβ hA Φ,
    inv_cgEffectiveDrift hA hΦ]
/-- Exact agreement of `app2EquilibriumMeasure` with the coarse-grained full equilibrium law. -/
theorem app2EquilibriumMeasure_eq_map_fullEquilibriumMeasure {β : ℝ} (hβ : 0 < β)
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) :
    app2EquilibriumMeasure β A Φ = (fullEquilibriumMeasure β A).map (Matrix.toEuclideanLin Φ) :=
  app1EquilibriumMeasure_eq_map_fullEquilibriumMeasure hβ hA hΦ
/-- `app0EquilibriumMeasure β A Φ` agrees with the coarse-grained full equilibrium measure iff
`RowsSpanEigenvectors A Φ`. -/
theorem app0EquilibriumMeasure_eq_map_fullEquilibriumMeasure_iff {β : ℝ} (hβ : 0 < β)
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) :
    app0EquilibriumMeasure β A Φ = (fullEquilibriumMeasure β A).map (Matrix.toEuclideanLin Φ) ↔
      RowsSpanEigenvectors A Φ := by
  have htfae : (cgDirectDrift A Φ)⁻¹ = (cgEffectiveDrift A Φ)⁻¹ ↔ RowsSpanEigenvectors A Φ :=
    (cgEquivalence_intrinsic_tfae hA hΦ).out 1 3
  rw [← app1EquilibriumMeasure_eq_map_fullEquilibriumMeasure hβ hA hΦ, app0EquilibriumMeasure_def,
    app1EquilibriumMeasure_def, ← htfae]
  refine ⟨fun hmeas ↦ ?_, fun hinv ↦ by rw [hinv]⟩
  have hS₀ : (β⁻¹ • (cgDirectDrift A Φ)⁻¹).PosSemidef :=
    (posDef_cgDirectDrift hA hΦ).inv.posSemidef.smul (inv_nonneg.mpr hβ.le)
  have hS₁ : (β⁻¹ • (cgEffectiveDrift A Φ)⁻¹).PosSemidef :=
    (posDef_cgEffectiveDrift hA hΦ).inv.posSemidef.smul (inv_nonneg.mpr hβ.le)
  have hmat : β⁻¹ • (cgDirectDrift A Φ)⁻¹ = β⁻¹ • (cgEffectiveDrift A Φ)⁻¹ := by
    ext i j
    rw [← covariance_eval_multivariateGaussian (μ := 0) hS₀ i j, hmeas,
      covariance_eval_multivariateGaussian (μ := 0) hS₁ i j]
  exact smul_right_injective _ (inv_ne_zero hβ.ne') hmat
end StationaryAndErgodic
end EquilibriumStatistics

end Papers.arxiv_2302_06535
