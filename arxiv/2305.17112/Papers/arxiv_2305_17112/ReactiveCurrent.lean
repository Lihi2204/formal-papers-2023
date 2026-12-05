module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Yuan, Amar Shah, Channing Bentz,
   Maria Cameron, "Optimal control for sampling the transition path process and estimating
   rates", arXiv:2305.17112v1, https://arxiv.org/abs/2305.17112v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2305_17112.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Reactive Current, Divergence-Free Identity, and Doob Transform (`arXiv:2305.17112v1`)

Formalization of Section 2.2 (`sec:TPP`), Appendix B (`sec:appA`), and the counterexample to the
literal time-reversed generator formula (`main_arXiv.tex:413`, Eq. 20) from Yuan, Shah, Bentz, and
Cameron, *Optimal control for sampling the transition path process and estimating rates*
(`arXiv:2305.17112v1`), proved entirely under standard Lean axioms.

## Main declarations

* Matrix-vector divergence calculus: `spatialDiv_matrix_mulVec`, `colDivMatrix_smul`,
  `trace_mul_outerProd`, `trace_symm_mul_outerProd`, `trace_symm_mul_outerProd_comm`,
  `trace_symm_mul_outerProd_sub`.
* Transition path process current identity: `gradient_mul`, `gradient_log_eq_inv_smul_gradient`,
  `stationaryCurrent_tppDrift_reactiveDensity`, `tppAdjointGenerator_reactiveDensity_eq_neg_div`.
* Main divergence identity and invariance of `μ_AB`: `spatialDiv_reactiveCurrent`,
  `neg_spatialDiv_reactiveCurrent_eq_zero`, `tppAdjointGenerator_reactiveDensity_eq_zero`.
* Doob `h`-transform identity: `itoGenerator_mul`, `tppGenerator_eq_doob_transform`.
* Boundary reactive current and Gauss–Green flux conservation: `reactiveCurrent_on_boundaryA`,
  `reactiveCurrent_on_boundaryB`, `boundary_flux_conservation`,
  `boundary_flux_conservation_of_bvp`.
* Counterexample to the literal time-reversed generator without `· ∇f`:
  `literalTimeReversedOp1D`, `ouDrift`, `ouDiff`, `ouDensity`, `ou_stationaryCurrent_eq_zero`,
  `ou_adjointGenerator_eq_zero`, `ou_timeReversedDrift_eq_drift`,
  `ou_timeReversedGenerator_eq_itoGenerator`, `ou_timeReversedGenerator_const_one`,
  `erratum_eq20_literal_eval`, `erratum_eq20_literal_ne_zero_on_const_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_17112

open Filter InnerProductSpace MeasureTheory ProbabilityTheory TauCeti
open PaperLib.Analysis.PDE PaperLib.Geometry.MeasureTheory
open scoped ENNReal Gradient Matrix RealInnerProductSpace Topology

variable {d r : ℕ}

/-! ### Coordinate and calculus helpers -/

private lemma toEuclideanLin_apply_coord (A : Matrix (Fin d) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin r)) (i : Fin d) :
    A.toEuclideanLin v i = ∑ j : Fin r, A i j * v j := by
  change (A.mulVec v.ofLp) i = ∑ j : Fin r, A i j * v j
  simp [Matrix.mulVec, dotProduct]

private lemma differentiableAt_euclideanSpace_iff
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    DifferentiableAt ℝ u x ↔ ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ u y i) x := by
  constructor
  · intro hu i
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu
  · intro hu
    have hpi : DifferentiableAt ℝ (fun y ↦ (EuclideanSpace.equiv (Fin d) ℝ) (u y)) x :=
      differentiableAt_pi.mpr hu
    have hcomp : DifferentiableAt ℝ
        (fun y ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm
          ((EuclideanSpace.equiv (Fin d) ℝ) (u y))) x :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm.differentiableAt.comp x hpi
    simpa using hcomp

private lemma gradient_apply_eq_partialDeriv (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gradient f x i = partialDeriv i f x := by
  rw [← spatialGrad_eq_gradient, spatialGrad_apply]

private lemma spatialDiv_add {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    spatialDiv (fun y ↦ u y + v y) x = spatialDiv u x + spatialDiv v x := by
  rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hui : DifferentiableAt ℝ (fun y ↦ u y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu
  have hvi : DifferentiableAt ℝ (fun y ↦ v y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hv
  simpa using partialDeriv_add i hui hvi

private lemma spatialDiv_congr_nhds {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (h : u =ᶠ[𝓝 x] v) :
    spatialDiv u x = spatialDiv v x := by
  rw [spatialDiv_apply, spatialDiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ partialDeriv_congr_nhds i ?_
  filter_upwards [h] with y hy
  rw [hy]

private lemma colDivMatrix_const_smul (c : ℝ)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x) :
    colDivMatrix (fun y ↦ c • A y) x = c • colDivMatrix A x := by
  ext i
  simp only [colDivMatrix_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa only [smul_eq_mul] using partialDeriv_const_smul j c (hA j i)

private lemma differentiableAt_diffTensor_entry
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hσ : ∀ i j, DifferentiableAt ℝ (fun y ↦ σ y i j) x) (i j : Fin d) :
    DifferentiableAt ℝ (fun y ↦ diffTensor σ y i j) x := by
  have hfn : (fun y ↦ diffTensor σ y i j) = fun y ↦ ∑ k : Fin r, σ y i k * σ y j k := by
    funext y
    simp [diffTensor_apply, Matrix.mul_apply]
  rw [hfn]
  exact DifferentiableAt.fun_sum fun k _ ↦ (hσ i k).mul (hσ j k)

private lemma contDiffAt_diffTensor_entry {n : WithTop ℕ∞}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hσ : ∀ i j, ContDiffAt ℝ n (fun y ↦ σ y i j) x) (i j : Fin d) :
    ContDiffAt ℝ n (fun y ↦ diffTensor σ y i j) x := by
  have hfn : (fun y ↦ diffTensor σ y i j) = fun y ↦ ∑ k : Fin r, σ y i k * σ y j k := by
    funext y
    simp [diffTensor_apply, Matrix.mul_apply]
  rw [hfn]
  exact ContDiffAt.sum fun k _ ↦ (hσ i k).mul (hσ j k)

private lemma differentiableAt_colDivMatrix_smul_diffTensor
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hμ : ContDiffAt ℝ 2 μ x) (hσ : ∀ i j, ContDiffAt ℝ 2 (fun y ↦ σ y i j) x) :
    DifferentiableAt ℝ (colDivMatrix (fun y ↦ μ y • diffTensor σ y)) x := by
  rw [differentiableAt_euclideanSpace_iff]
  intro i
  have hfn : (fun y ↦ colDivMatrix (fun z ↦ μ z • diffTensor σ z) y i) =
      fun y ↦ ∑ j : Fin d, partialDeriv j (fun z ↦ μ z * diffTensor σ z j i) y := by
    funext y
    simp [colDivMatrix_apply]
  rw [hfn]
  refine DifferentiableAt.fun_sum fun j _ ↦ ?_
  have hcd : ContDiffAt ℝ 2 (fun z ↦ μ z * diffTensor σ z j i) x :=
    hμ.mul (contDiffAt_diffTensor_entry hσ j i)
  exact (hcd.partialDeriv (m := 1) (by norm_num) j).differentiableAt one_ne_zero

private lemma differentiableAt_matrix_mulVec
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x)
    (hv : DifferentiableAt ℝ v x) :
    DifferentiableAt ℝ (fun y ↦ (A y).toEuclideanLin (v y)) x := by
  rw [differentiableAt_euclideanSpace_iff]
  intro i
  have hfn : (fun y ↦ (A y).toEuclideanLin (v y) i) = fun y ↦ ∑ j : Fin d, A y i j * v y j :=
    funext fun y ↦ toEuclideanLin_apply_coord (A y) (v y) i
  rw [hfn]
  refine DifferentiableAt.fun_sum fun j _ ↦ (hA i j).mul ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hv

private lemma gradMatrix_sub {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    gradMatrix (fun y ↦ u y - v y) x = gradMatrix u x - gradMatrix v x := by
  ext i j
  rw [gradMatrix_apply, Matrix.sub_apply, gradMatrix_apply, gradMatrix_apply]
  have hui : DifferentiableAt ℝ (fun y ↦ u y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu
  have hvi : DifferentiableAt ℝ (fun y ↦ v y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hv
  simpa using partialDeriv_sub j hui hvi

private lemma gradMatrix_smul_gradient {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x)
    (hψ : ContDiffAt ℝ 2 ψ x) :
    gradMatrix (fun y ↦ φ y • gradient ψ y) x =
      (Matrix.of fun i j ↦ gradient ψ x i * gradient φ x j) + φ x • hessianMatrix ψ x := by
  ext i j
  rw [gradMatrix_apply, Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    hessianMatrix_eq_coordHessianMatrix hψ, coordHessianMatrix_apply]
  have hfn : (fun y ↦ (φ y • gradient ψ y) i) = fun y ↦ φ y * partialDeriv i ψ y := by
    funext y
    simp [gradient_apply_eq_partialDeriv]
  have hψ_i : DifferentiableAt ℝ (partialDeriv i ψ) x :=
    (hψ.partialDeriv (m := 1) (by norm_num) i).differentiableAt one_ne_zero
  rw [hfn, partialDeriv_fun_mul j hφ hψ_i, partialDeriv_comm hψ j i,
    gradient_apply_eq_partialDeriv, gradient_apply_eq_partialDeriv]
  ring

private lemma hessianMatrix_mul {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    hessianMatrix (fun y ↦ f y * g y) x =
      g x • hessianMatrix f x + f x • hessianMatrix g x +
        (Matrix.of fun i j ↦ gradient g x i * gradient f x j) +
        (Matrix.of fun i j ↦ gradient f x i * gradient g x j) := by
  ext i j
  rw [hessianMatrix_eq_coordHessianMatrix (hf.mul hg), coordHessianMatrix_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  rw [hessianMatrix_eq_coordHessianMatrix hf, hessianMatrix_eq_coordHessianMatrix hg,
    coordHessianMatrix_apply, coordHessianMatrix_apply]
  have hfev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hgev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hev : partialDeriv j (fun y ↦ f y * g y) =ᶠ[𝓝 x]
      fun y ↦ partialDeriv j f y * g y + f y * partialDeriv j g y := by
    filter_upwards [hfev, hgev] with y hfy hgy
    exact partialDeriv_fun_mul j hfy hgy
  have hfj : DifferentiableAt ℝ (partialDeriv j f) x :=
    (hf.partialDeriv (m := 1) (by norm_num) j).differentiableAt one_ne_zero
  have hgj : DifferentiableAt ℝ (partialDeriv j g) x :=
    (hg.partialDeriv (m := 1) (by norm_num) j).differentiableAt one_ne_zero
  have hf1 : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  rw [partialDeriv_congr_nhds i hev, partialDeriv_add i (hfj.fun_mul hg1) (hf1.fun_mul hgj),
    partialDeriv_fun_mul i hfj hg1, partialDeriv_fun_mul i hf1 hgj,
    gradient_apply_eq_partialDeriv, gradient_apply_eq_partialDeriv,
    gradient_apply_eq_partialDeriv, gradient_apply_eq_partialDeriv]
  ring

/-! ### 1. Matrix-vector divergence product rule -/

/-- Matrix-vector divergence product rule (`aux1`):
`∇ · (A v) = ⟪colDivMatrix A, v⟫ + tr(A ∇v)`. -/
theorem spatialDiv_matrix_mulVec {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x)
    (hv : DifferentiableAt ℝ v x) :
    spatialDiv (fun y ↦ (A y).toEuclideanLin (v y)) x =
      ⟪colDivMatrix A x, v x⟫_ℝ + Matrix.trace (A x * gradMatrix v x) := by
  have hvi : ∀ j : Fin d, DifferentiableAt ℝ (fun y ↦ v y j) x :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hv
  rw [spatialDiv_apply]
  have hcoord : ∀ i : Fin d, partialDeriv i (fun y ↦ (A y).toEuclideanLin (v y) i) x =
      ∑ j : Fin d, (partialDeriv i (fun y ↦ A y i j) x * v x j +
        A x i j * partialDeriv i (fun y ↦ v y j) x) := by
    intro i
    have hfn : (fun y ↦ (A y).toEuclideanLin (v y) i) =
        fun y ↦ ∑ j : Fin d, A y i j * v y j :=
      funext fun y ↦ toEuclideanLin_apply_coord (A y) (v y) i
    rw [hfn, partialDeriv_sum Finset.univ i fun j _ ↦ (hA i j).fun_mul (hvi j)]
    exact Finset.sum_congr rfl fun j _ ↦ partialDeriv_fun_mul i (hA i j) (hvi j)
  simp_rw [hcoord, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [colDivMatrix_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Product rule for the column-wise matrix divergence `colDivMatrix (φ • A)`. -/
theorem colDivMatrix_smul {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x)
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x) :
    colDivMatrix (fun y ↦ φ y • A y) x =
      φ x • colDivMatrix A x + (A x)ᵀ.toEuclideanLin (gradient φ x) := by
  ext i
  rw [colDivMatrix_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, colDivMatrix_apply,
    toEuclideanLin_apply_coord, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfn : (fun y ↦ (φ y • A y) j i) = fun y ↦ φ y * A y j i := by
    funext y
    simp
  rw [hfn, partialDeriv_fun_mul j hφ (hA j i), Matrix.transpose_apply,
    gradient_apply_eq_partialDeriv]
  ring

/-- Trace of a matrix times a rank-one outer product:
`tr(S · (u ⊗ w)) = ⟪w, S u⟫`. -/
theorem trace_mul_outerProd (S : Matrix (Fin d) (Fin d) ℝ)
    (u w : EuclideanSpace ℝ (Fin d)) :
    Matrix.trace (S * Matrix.of fun i j ↦ u i * w j) = ⟪w, S.toEuclideanLin u⟫_ℝ := by
  rw [Matrix.trace, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, RCLike.inner_apply, conj_trivial,
    toEuclideanLin_apply_coord, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.of_apply]
  ring

/-- For a symmetric matrix `S`, `tr(S · (u ⊗ w)) = ⟪u, S w⟫`. -/
theorem trace_symm_mul_outerProd {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (u w : EuclideanSpace ℝ (Fin d)) :
    Matrix.trace (S * Matrix.of fun i j ↦ u i * w j) = ⟪u, S.toEuclideanLin w⟫_ℝ := by
  rw [trace_mul_outerProd, PiLp.inner_apply, PiLp.inner_apply]
  simp_rw [RCLike.inner_apply, conj_trivial, toEuclideanLin_apply_coord, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hji : S i j = S j i := by
    rw [← Matrix.transpose_apply S j i, hS]
  rw [hji]
  ring

/-- Symmetry of the trace against rank-one outer products for symmetric `S`:
`tr(S · (u ⊗ w)) = tr(S · (w ⊗ u))`. -/
theorem trace_symm_mul_outerProd_comm {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (u w : EuclideanSpace ℝ (Fin d)) :
    Matrix.trace (S * Matrix.of fun i j ↦ u i * w j) =
      Matrix.trace (S * Matrix.of fun i j ↦ w i * u j) := by
  rw [trace_symm_mul_outerProd hS, trace_mul_outerProd]

/-- For symmetric `S`, the trace against an antisymmetrized outer product vanishes. -/
theorem trace_symm_mul_outerProd_sub {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (u w : EuclideanSpace ℝ (Fin d)) :
    Matrix.trace (S * Matrix.of fun i j ↦ u i * w j) -
      Matrix.trace (S * Matrix.of fun i j ↦ w i * u j) = 0 :=
  sub_eq_zero.mpr (trace_symm_mul_outerProd_comm hS u w)

/-! ### 2. Reactive current equals stationary current of the transition path process -/

/-- Product rule for the Euclidean gradient of two differentiable scalar fields. -/
theorem gradient_mul {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y * g y) x = g x • gradient f x + f x • gradient g x := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gradient_apply_eq_partialDeriv]
  rw [partialDeriv_fun_mul i hf hg]
  ring

/-- Logarithmic gradient identity `∇(log q)(x) = q(x)⁻¹ • ∇q(x)` wherever `q` is differentiable
and nonvanishing. -/
theorem gradient_log_eq_inv_smul_gradient {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hq : DifferentiableAt ℝ q x) (hq0 : q x ≠ 0) :
    gradient (fun y ↦ Real.log (q y)) x = (q x)⁻¹ • gradient q x :=
  ((Real.hasDerivAt_log hq0).comp_hasGradientAt hq.hasGradientAt).gradient

/-- Stationary probability current of the transition path process (`JAB`): for `q⁺(x) > 0`, the
stationary current of `tppDrift b σ q⁺` at density `μ_AB = μ q⁺ q⁻` equals `reactiveCurrent`. -/
theorem stationaryCurrent_tppDrift_reactiveDensity
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {μ qPlus qMinus : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hqPlus_pos : 0 < qPlus x) (hμ : DifferentiableAt ℝ μ x)
    (hqPlus : DifferentiableAt ℝ qPlus x) (hqMinus : DifferentiableAt ℝ qMinus x)
    (hσ : ∀ i j, DifferentiableAt ℝ (fun y ↦ σ y i j) x) :
    stationaryCurrent (tppDrift b σ qPlus) σ (reactiveDensity μ qPlus qMinus) x =
      reactiveCurrent b σ μ qPlus qMinus x := by
  have hq0 : qPlus x ≠ 0 := hqPlus_pos.ne'
  have hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ (μ y • diffTensor σ y) i j) x :=
    fun i j ↦ hμ.mul (differentiableAt_diffTensor_entry hσ i j)
  have hmat_eq : (fun y ↦ reactiveDensity μ qPlus qMinus y • diffTensor σ y) =
      fun y ↦ (qPlus y * qMinus y) • (μ y • diffTensor σ y) := by
    funext y
    rw [reactiveDensity_apply, smul_smul]
    congr 1
    ring
  have hcol : colDivMatrix (fun y ↦ reactiveDensity μ qPlus qMinus y • diffTensor σ y) x =
      (qPlus x * qMinus x) • colDivMatrix (fun y ↦ μ y • diffTensor σ y) x +
        μ x • (diffTensor σ x).toEuclideanLin
          (qMinus x • gradient qPlus x + qPlus x • gradient qMinus x) := by
    rw [hmat_eq, colDivMatrix_smul (hqPlus.fun_mul hqMinus) hA, gradient_mul hqPlus hqMinus,
      Matrix.transpose_smul, diffTensor_transpose, map_smul, LinearMap.smul_apply]
  rw [stationaryCurrent_apply, reactiveCurrent_apply, stationaryCurrent_apply,
    tppDrift_apply, optimalControl_apply, gradient_log_eq_inv_smul_gradient hqPlus hq0,
    reactiveDensity_apply, hcol]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    map_add, map_sub, map_smul]
  field_simp [hq0]
  ring

/-- Local identification of the forward Kolmogorov operator of the transition path process with the
negative divergence of the reactive current: `ℒ*_AB μ_AB = -∇ · J_AB`. -/
theorem tppAdjointGenerator_reactiveDensity_eq_neg_div
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {μ qPlus qMinus : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hqPlus_pos : ∀ᶠ y in 𝓝 x, 0 < qPlus y)
    (hμ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ μ y)
    (hqPlus : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ qPlus y)
    (hqMinus : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ qMinus y)
    (hσ : ∀ i j, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ σ z i j) y) :
    tppAdjointGenerator b σ qPlus (reactiveDensity μ qPlus qMinus) x =
      -spatialDiv (reactiveCurrent b σ μ qPlus qMinus) x := by
  have hσ_all : ∀ᶠ y in 𝓝 x, ∀ i j, DifferentiableAt ℝ (fun z ↦ σ z i j) y := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    exact fun j ↦ hσ i j
  have hev : stationaryCurrent (tppDrift b σ qPlus) σ (reactiveDensity μ qPlus qMinus) =ᶠ[𝓝 x]
      reactiveCurrent b σ μ qPlus qMinus := by
    filter_upwards [hqPlus_pos, hμ, hqPlus, hqMinus, hσ_all] with y hpos hμy hqy hqmy hσy
    exact stationaryCurrent_tppDrift_reactiveDensity hpos hμy hqy hqmy hσy
  rw [tppAdjointGenerator_apply, adjointGenerator_apply, spatialDiv_congr_nhds hev]

/-! ### 3. Main Appendix B divergence identity -/

/-- Exact pointwise divergence identity for the reactive current:
`∇ · J_AB = q⁺ q⁻ (∇ · J) + μ q⁻ ℒ q⁺ - μ q⁺ ℒ† q⁻`. -/
theorem spatialDiv_reactiveCurrent
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {μ qPlus qMinus : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hμ0 : μ x ≠ 0) (hb : DifferentiableAt ℝ b x)
    (hμ : ContDiffAt ℝ 2 μ x) (hσ : ∀ i j, ContDiffAt ℝ 2 (fun y ↦ σ y i j) x)
    (hqPlus : ContDiffAt ℝ 2 qPlus x) (hqMinus : ContDiffAt ℝ 2 qMinus x) :
    spatialDiv (reactiveCurrent b σ μ qPlus qMinus) x =
      qPlus x * qMinus x * spatialDiv (stationaryCurrent b σ μ) x +
        μ x * qMinus x * itoGenerator b σ qPlus x -
        μ x * qPlus x * timeReversedGenerator b σ μ qMinus x := by
  have hμ1 : DifferentiableAt ℝ μ x := hμ.differentiableAt (by norm_num)
  have hqP1 : DifferentiableAt ℝ qPlus x := hqPlus.differentiableAt (by norm_num)
  have hqM1 : DifferentiableAt ℝ qMinus x := hqMinus.differentiableAt (by norm_num)
  have hσ1 : ∀ i j, DifferentiableAt ℝ (fun y ↦ σ y i j) x :=
    fun i j ↦ (hσ i j).differentiableAt (by norm_num)
  have hgradP1 : DifferentiableAt ℝ (gradient qPlus) x :=
    (hqPlus.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hgradM1 : DifferentiableAt ℝ (gradient qMinus) x :=
    (hqMinus.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcol_diff : DifferentiableAt ℝ (colDivMatrix (fun y ↦ μ y • diffTensor σ y)) x :=
    differentiableAt_colDivMatrix_smul_diffTensor hμ hσ
  have hJ_diff : DifferentiableAt ℝ (stationaryCurrent b σ μ) x := by
    rw [stationaryCurrent_def]
    exact (hμ1.smul hb).sub (hcol_diff.const_smul (1 / 2 : ℝ))
  let A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun y ↦ ((1 / 2 : ℝ) * μ y) • diffTensor σ y
  let v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ qMinus y • gradient qPlus y - qPlus y • gradient qMinus y
  have hA_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x := by
    intro i j
    have hfn : (fun y ↦ A y i j) = fun y ↦ ((1 / 2 : ℝ) * μ y) * diffTensor σ y i j := by
      funext y
      simp [A]
    rw [hfn]
    exact (hμ1.const_mul (1 / 2 : ℝ)).mul (differentiableAt_diffTensor_entry hσ1 i j)
  have hv_diff : DifferentiableAt ℝ v x :=
    (hqM1.smul hgradP1).sub (hqP1.smul hgradM1)
  have hterm1_diff : DifferentiableAt ℝ
      (fun y ↦ (qPlus y * qMinus y) • stationaryCurrent b σ μ y) x :=
    (hqP1.mul hqM1).smul hJ_diff
  have hterm2_diff : DifferentiableAt ℝ (fun y ↦ (A y).toEuclideanLin (v y)) x :=
    differentiableAt_matrix_mulVec hA_diff hv_diff
  have hdecomp : reactiveCurrent b σ μ qPlus qMinus =
      fun y ↦ (qPlus y * qMinus y) • stationaryCurrent b σ μ y + (A y).toEuclideanLin (v y) := by
    funext y
    rw [reactiveCurrent_apply]
    simp [A, v]
  rw [hdecomp, spatialDiv_add hterm1_diff hterm2_diff,
    spatialDiv_smul (hqP1.fun_mul hqM1) hJ_diff, spatialDiv_matrix_mulVec hA_diff hv_diff]
  -- Simplify the `colDivMatrix A` term.
  have hμA_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ (μ y • diffTensor σ y) i j) x :=
    fun i j ↦ hμ1.mul (differentiableAt_diffTensor_entry hσ1 i j)
  have hcolA : colDivMatrix A x = (1 / 2 : ℝ) • colDivMatrix (fun y ↦ μ y • diffTensor σ y) x := by
    have hA_eq : A = fun y ↦ (1 / 2 : ℝ) • (μ y • diffTensor σ y) := by
      funext y
      simp [A, smul_smul]
    rw [hA_eq, colDivMatrix_const_smul (1 / 2 : ℝ) hμA_diff]
  -- Simplify the trace term `tr(A x * gradMatrix v x)`.
  have hgrad_v : gradMatrix v x =
      ((Matrix.of fun i j ↦ gradient qPlus x i * gradient qMinus x j) +
        qMinus x • hessianMatrix qPlus x) -
      ((Matrix.of fun i j ↦ gradient qMinus x i * gradient qPlus x j) +
        qPlus x • hessianMatrix qMinus x) := by
    rw [gradMatrix_sub (hqM1.fun_smul hgradP1) (hqP1.fun_smul hgradM1),
      gradMatrix_smul_gradient hqM1 hqPlus, gradMatrix_smul_gradient hqP1 hqMinus]
  have htr : Matrix.trace (A x * gradMatrix v x) =
      ((1 / 2 : ℝ) * μ x) * (qMinus x * Matrix.trace (diffTensor σ x * hessianMatrix qPlus x) -
        qPlus x * Matrix.trace (diffTensor σ x * hessianMatrix qMinus x)) := by
    rw [hgrad_v]
    simp only [A, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, mul_sub, mul_add,
      Matrix.trace_sub, Matrix.trace_add, Matrix.mul_smul]
    rw [trace_symm_mul_outerProd_comm (diffTensor_isSymm σ x) (gradient qPlus x)
      (gradient qMinus x)]
    ring
  -- Combine all terms and match `itoGenerator` and `timeReversedGenerator`.
  rw [spatialGrad_eq_gradient, gradient_mul hqP1 hqM1, hcolA, htr,
    stationaryCurrent_apply, itoGenerator_apply, timeReversedGenerator_apply]
  simp only [v, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_neg_left, conj_trivial]
  rw [real_inner_comm (gradient qPlus x) (b x), real_inner_comm (gradient qMinus x) (b x),
    real_inner_comm (gradient qPlus x) (colDivMatrix (fun y ↦ μ y • diffTensor σ y) x),
    real_inner_comm (gradient qMinus x) (colDivMatrix (fun y ↦ μ y • diffTensor σ y) x)]
  field_simp [hμ0]
  ring

/-- Pointwise divergence-free reactive current: if `ℒ* μ = 0`, `ℒ q⁺ = 0`, and `ℒ† q⁻ = 0` at `x`,
then `-∇ · J_AB(x) = 0`. -/
theorem neg_spatialDiv_reactiveCurrent_eq_zero
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {μ qPlus qMinus : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hμ0 : μ x ≠ 0) (hb : DifferentiableAt ℝ b x)
    (hμ : ContDiffAt ℝ 2 μ x) (hσ : ∀ i j, ContDiffAt ℝ 2 (fun y ↦ σ y i j) x)
    (hqPlus : ContDiffAt ℝ 2 qPlus x) (hqMinus : ContDiffAt ℝ 2 qMinus x)
    (hadj : adjointGenerator b σ μ x = 0)
    (hfwd : itoGenerator b σ qPlus x = 0)
    (hbwd : timeReversedGenerator b σ μ qMinus x = 0) :
    -spatialDiv (reactiveCurrent b σ μ qPlus qMinus) x = 0 := by
  have hdivJ : spatialDiv (stationaryCurrent b σ μ) x = 0 := by
    rw [adjointGenerator_apply, neg_eq_zero] at hadj
    exact hadj
  rw [spatialDiv_reactiveCurrent hμ0 hb hμ hσ hqPlus hqMinus, hdivJ, hfwd, hbwd]
  ring

/-- Invariance of the reactive trajectory density under the transition path process:
`ℒ*_AB μ_AB = 0` wherever `q⁺ > 0`, `μ ≠ 0`, `ℒ* μ = 0`, `ℒ q⁺ = 0`, and `ℒ† q⁻ = 0`. -/
theorem tppAdjointGenerator_reactiveDensity_eq_zero
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {μ qPlus qMinus : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hqPlus_pos : 0 < qPlus x) (hμ0 : μ x ≠ 0) (hb : DifferentiableAt ℝ b x)
    (hμ : ContDiffAt ℝ 2 μ x) (hσ : ∀ i j, ContDiffAt ℝ 2 (fun y ↦ σ y i j) x)
    (hqPlus : ContDiffAt ℝ 2 qPlus x) (hqMinus : ContDiffAt ℝ 2 qMinus x)
    (hadj : adjointGenerator b σ μ x = 0)
    (hfwd : itoGenerator b σ qPlus x = 0)
    (hbwd : timeReversedGenerator b σ μ qMinus x = 0) :
    tppAdjointGenerator b σ qPlus (reactiveDensity μ qPlus qMinus) x = 0 := by
  have hpos_ev : ∀ᶠ y in 𝓝 x, 0 < qPlus y :=
    hqPlus.continuousAt.eventually (lt_mem_nhds hqPlus_pos)
  have hμ_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ μ y :=
    (hμ.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hqP_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ qPlus y :=
    (hqPlus.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hqM_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ qMinus y :=
    (hqMinus.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hσ_ev : ∀ i j, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ σ z i j) y :=
    fun i j ↦ ((hσ i j).eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  rw [tppAdjointGenerator_reactiveDensity_eq_neg_div hpos_ev hμ_ev hqP_ev hqM_ev hσ_ev]
  exact neg_spatialDiv_reactiveCurrent_eq_zero hμ0 hb hμ hσ hqPlus hqMinus hadj hfwd hbwd

/-! ### 4. Doob `h`-transform identity -/

/-- Carré du champ / product rule for the Itô infinitesimal generator:
`ℒ(f g) = f ℒg + g ℒf + ⟪σ σᵀ ∇f, ∇g⟫`. -/
theorem itoGenerator_mul {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    itoGenerator b σ (fun y ↦ f y * g y) x =
      f x * itoGenerator b σ g x + g x * itoGenerator b σ f x +
        ⟪(diffTensor σ x).toEuclideanLin (gradient f x), gradient g x⟫_ℝ := by
  have hf1 : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  rw [itoGenerator_apply, itoGenerator_apply, itoGenerator_apply,
    gradient_mul hf1 hg1, hessianMatrix_mul hf hg]
  simp only [inner_add_right, inner_smul_right, mul_add, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  rw [trace_symm_mul_outerProd (diffTensor_isSymm σ x) (gradient g x) (gradient f x),
    trace_mul_outerProd (diffTensor σ x) (gradient f x) (gradient g x),
    real_inner_comm (gradient g x) ((diffTensor σ x).toEuclideanLin (gradient f x))]
  ring

/-- Doob `h`-transform identity for the transition path process generator (`sdeB1c`, `genAB`):
wherever `q⁺ > 0` and `ℒ q⁺ = 0`, `ℒ_AB f = (q⁺)⁻¹ ℒ(q⁺ f)`. -/
theorem tppGenerator_eq_doob_transform
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {qPlus f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hqPlus_pos : 0 < qPlus x) (hqPlus : ContDiffAt ℝ 2 qPlus x)
    (hf : ContDiffAt ℝ 2 f x) (hL : itoGenerator b σ qPlus x = 0) :
    tppGenerator b σ qPlus f x = (qPlus x)⁻¹ * itoGenerator b σ (fun y ↦ qPlus y * f y) x := by
  have hq0 : qPlus x ≠ 0 := hqPlus_pos.ne'
  have hq1 : DifferentiableAt ℝ qPlus x := hqPlus.differentiableAt (by norm_num)
  rw [tppGenerator_apply, itoGenerator_apply, tppDrift_apply, optimalControl_apply,
    gradient_log_eq_inv_smul_gradient hq1 hq0, map_smul, inner_add_left, inner_smul_left,
    conj_trivial, itoGenerator_mul hqPlus hf, itoGenerator_apply, hL]
  field_simp [hq0]
  ring

/-! ### 5. Boundary reactive current and Gauss–Green flux conservation -/

/-- Reactive current evaluated on the reactant boundary `∂A` where `q⁺ = 0` and `q⁻ = 1`
(`JABbdry`). -/
theorem reactiveCurrent_on_boundaryA
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {μ qPlus qMinus : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hqPlus : qPlus x = 0) (hqMinus : qMinus x = 1) :
    reactiveCurrent b σ μ qPlus qMinus x =
      ((1 / 2 : ℝ) * μ x) • (diffTensor σ x).toEuclideanLin (gradient qPlus x) := by
  simp [reactiveCurrent_apply, hqPlus, hqMinus]

/-- Reactive current evaluated on the product boundary `∂B` where `q⁺ = 1` and `q⁻ = 0`
(`JABbdry`). -/
theorem reactiveCurrent_on_boundaryB
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {μ qPlus qMinus : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hqPlus : qPlus x = 1) (hqMinus : qMinus x = 0) :
    reactiveCurrent b σ μ qPlus qMinus x =
      -(((1 / 2 : ℝ) * μ x) • (diffTensor σ x).toEuclideanLin (gradient qMinus x)) := by
  simp [reactiveCurrent_apply, hqPlus, hqMinus]

/-- Gauss–Green boundary flux conservation for a divergence-free reactive current on a bounded set
of locally finite perimeter `s`: the total outward boundary flux over `∂* s` vanishes. -/
theorem boundary_flux_conservation
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {μ qPlus qMinus : EuclideanSpace ℝ (Fin d) → ℝ}
    {s U : Set (EuclideanSpace ℝ (Fin d))}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) (hs_bdd : Bornology.IsBounded s)
    (hU : IsOpen U) (hsub : closure s ⊆ U)
    (hJ : ContDiffOn ℝ 1 (reactiveCurrent b σ μ qPlus qMinus) U)
    (hdiv : ∀ x ∈ s, spatialDiv (reactiveCurrent b σ μ qPlus qMinus) x = 0) :
    ∫ y in reducedBoundary volume ⊤ s,
      ⟪reactiveCurrent b σ μ qPlus qMinus y, outerNormal volume ⊤ s y⟫_ℝ ∂μHE[d - 1] = 0 := by
  rw [← integral_spatialDiv_eq_integral_inner_outerNormal hs hs_bdd hU hsub hJ]
  exact setIntegral_eq_zero_of_forall_eq_zero hdiv

/-- Boundary flux conservation derived directly from the pointwise stationarity and committor PDEs
`ℒ* μ = 0`, `ℒ q⁺ = 0`, `ℒ† q⁻ = 0` on `s`. -/
theorem boundary_flux_conservation_of_bvp
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {μ qPlus qMinus : EuclideanSpace ℝ (Fin d) → ℝ}
    {s U : Set (EuclideanSpace ℝ (Fin d))}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) (hs_bdd : Bornology.IsBounded s)
    (hU : IsOpen U) (hsub : closure s ⊆ U)
    (hJ : ContDiffOn ℝ 1 (reactiveCurrent b σ μ qPlus qMinus) U)
    (hμ0 : ∀ x ∈ s, μ x ≠ 0) (hb : ∀ x ∈ s, DifferentiableAt ℝ b x)
    (hμ : ∀ x ∈ s, ContDiffAt ℝ 2 μ x)
    (hσ : ∀ x ∈ s, ∀ i j, ContDiffAt ℝ 2 (fun y ↦ σ y i j) x)
    (hqPlus : ∀ x ∈ s, ContDiffAt ℝ 2 qPlus x)
    (hqMinus : ∀ x ∈ s, ContDiffAt ℝ 2 qMinus x)
    (hadj : ∀ x ∈ s, adjointGenerator b σ μ x = 0)
    (hfwd : ∀ x ∈ s, itoGenerator b σ qPlus x = 0)
    (hbwd : ∀ x ∈ s, timeReversedGenerator b σ μ qMinus x = 0) :
    ∫ y in reducedBoundary volume ⊤ s,
      ⟪reactiveCurrent b σ μ qPlus qMinus y, outerNormal volume ⊤ s y⟫_ℝ ∂μHE[d - 1] = 0 := by
  refine boundary_flux_conservation hs hs_bdd hU hsub hJ fun x hx ↦ ?_
  have hneg := neg_spatialDiv_reactiveCurrent_eq_zero (hμ0 x hx) (hb x hx) (hμ x hx) (hσ x hx)
    (hqPlus x hx) (hqMinus x hx) (hadj x hx) (hfwd x hx) (hbwd x hx)
  exact neg_eq_zero.mp hneg

/-! ### 6. Counterexample to the literal time-reversed generator formula -/

/-- Exact one-dimensional specialization of the literal time-reversed operator without the missing
`· ∇f` factor on the `(1/μ) div(σ σᵀ μ)` term. -/
def literalTimeReversedOp1D (b σ μ f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -(b x) * partialDeriv 0 f x +
    (μ x)⁻¹ * partialDeriv 0 (fun y ↦ (σ y) ^ 2 * μ y) x +
    (1 / 2 : ℝ) * (σ x) ^ 2 * partialDeriv 0 (partialDeriv 0 f) x

theorem literalTimeReversedOp1D_def (b σ μ f : EuclideanSpace ℝ (Fin 1) → ℝ) :
    literalTimeReversedOp1D b σ μ f = fun x ↦
      -(b x) * partialDeriv 0 f x +
        (μ x)⁻¹ * partialDeriv 0 (fun y ↦ (σ y) ^ 2 * μ y) x +
        (1 / 2 : ℝ) * (σ x) ^ 2 * partialDeriv 0 (partialDeriv 0 f) x := by
  ext x
  rw [literalTimeReversedOp1D]

@[simp, grind =]
theorem literalTimeReversedOp1D_apply (b σ μ f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    literalTimeReversedOp1D b σ μ f x =
      -(b x) * partialDeriv 0 f x +
        (μ x)⁻¹ * partialDeriv 0 (fun y ↦ (σ y) ^ 2 * μ y) x +
        (1 / 2 : ℝ) * (σ x) ^ 2 * partialDeriv 0 (partialDeriv 0 f) x := by
  rw [literalTimeReversedOp1D]

/-- Drift field `b(x) = -x` of the one-dimensional reversible Ornstein–Uhlenbeck process. -/
def ouDrift (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  -x

theorem ouDrift_def : ouDrift = fun x ↦ -x := by
  ext x i
  rw [ouDrift]

@[simp, grind =]
theorem ouDrift_apply (x : EuclideanSpace ℝ (Fin 1)) : ouDrift x = -x := by
  rw [ouDrift]

/-- Constant diffusion matrix `σ(x) = [√2]` of the one-dimensional reversible Ornstein–Uhlenbeck
process (`σ σᵀ = [2]`). -/
def ouDiff (_ : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ Real.sqrt 2

theorem ouDiff_def : ouDiff = fun _ ↦ Matrix.of fun _ _ ↦ Real.sqrt 2 := by
  ext x i j
  rw [ouDiff]

@[simp, grind =]
theorem ouDiff_apply (x : EuclideanSpace ℝ (Fin 1)) :
    ouDiff x = Matrix.of fun _ _ ↦ Real.sqrt 2 := by
  rw [ouDiff]

/-- Unnormalized Gaussian invariant density `μ(x) = exp(-x₀² / 2)` of the one-dimensional
reversible Ornstein–Uhlenbeck process. -/
def ouDensity (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.exp (-(x 0) ^ 2 / 2)

theorem ouDensity_def : ouDensity = fun x ↦ Real.exp (-(x 0) ^ 2 / 2) := by
  ext x
  rw [ouDensity]

@[simp, grind =]
theorem ouDensity_apply (x : EuclideanSpace ℝ (Fin 1)) :
    ouDensity x = Real.exp (-(x 0) ^ 2 / 2) := by
  rw [ouDensity]

private lemma hasFDerivAt_ouDensity (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt ouDensity
      ((-(x 0) * ouDensity x) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hquad : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x 0) (p0 x) := by
    have h := ((hasDerivAt_pow 2 (p0 x)).neg).div_const (2 : ℝ)
    convert h using 1
    simp [p0]
    ring
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2))
      (-(x 0) * ouDensity x) (p0 x) := by
    have h := hquad.exp
    convert h using 1
    simp only [p0, ouDensity_apply]
    change -(x 0) * Real.exp (-(x 0) ^ 2 / 2) = Real.exp (-(x 0) ^ 2 / 2) * -(x 0)
    ring
  exact hexp.comp_hasFDerivAt x p0.hasFDerivAt

private lemma partialDeriv_ouDensity (x : EuclideanSpace ℝ (Fin 1)) :
    partialDeriv 0 ouDensity x = -(x 0) * ouDensity x := by
  rw [partialDeriv_apply, (hasFDerivAt_ouDensity x).fderiv]
  change (-(x 0) * ouDensity x) * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = _
  simp

private lemma diffTensor_ouDiff_apply (x : EuclideanSpace ℝ (Fin 1)) (i j : Fin 1) :
    diffTensor ouDiff x i j = 2 := by
  rw [diffTensor_apply, Matrix.mul_apply, Fin.sum_univ_one]
  simp [ouDiff_apply, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma colDivMatrix_ouDensity (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    colDivMatrix (fun y ↦ ouDensity y • diffTensor ouDiff y) x i =
      -2 * (x 0) * ouDensity x := by
  rw [colDivMatrix_apply, Fin.sum_univ_one]
  have hfn : (fun y ↦ (ouDensity y • diffTensor ouDiff y) 0 i) =
      fun y ↦ (2 : ℝ) • ouDensity y := by
    funext y
    rw [Matrix.smul_apply, smul_eq_mul, smul_eq_mul, diffTensor_ouDiff_apply, mul_comm]
  rw [hfn, partialDeriv_const_smul 0 (2 : ℝ) (hasFDerivAt_ouDensity x).differentiableAt,
    partialDeriv_ouDensity]
  simp only [smul_eq_mul]
  ring

/-- The one-dimensional Ornstein–Uhlenbeck process is time-reversible with identically vanishing
stationary probability current. -/
theorem ou_stationaryCurrent_eq_zero (x : EuclideanSpace ℝ (Fin 1)) :
    stationaryCurrent ouDrift ouDiff ouDensity x = 0 := by
  ext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  rw [stationaryCurrent_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul, ouDrift_apply, PiLp.neg_apply, colDivMatrix_ouDensity, PiLp.zero_apply]
  ring

/-- The Gaussian density `ouDensity` is a stationary solution of the Fokker–Planck equation
`ℒ* μ = 0`. -/
theorem ou_adjointGenerator_eq_zero (x : EuclideanSpace ℝ (Fin 1)) :
    adjointGenerator ouDrift ouDiff ouDensity x = 0 := by
  have hcur : stationaryCurrent ouDrift ouDiff ouDensity = fun _ ↦ 0 :=
    funext ou_stationaryCurrent_eq_zero
  rw [adjointGenerator_apply, hcur, spatialDiv_apply, Fin.sum_univ_one]
  simp

/-- Time-reversibility of the one-dimensional Ornstein–Uhlenbeck process: `b† = b` everywhere. -/
theorem ou_timeReversedDrift_eq_drift (x : EuclideanSpace ℝ (Fin 1)) :
    timeReversedDrift ouDrift ouDiff ouDensity x = ouDrift x := by
  ext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have hμ_ne : ouDensity x ≠ 0 := by
    rw [ouDensity_apply]
    exact Real.exp_ne_zero _
  rw [timeReversedDrift_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    ouDrift_apply, PiLp.neg_apply, colDivMatrix_ouDensity]
  field_simp [hμ_ne]
  ring

/-- For the reversible Ornstein–Uhlenbeck process, the repaired time-reversed generator equals
the forward Itô generator on every test function `f`. -/
theorem ou_timeReversedGenerator_eq_itoGenerator (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    timeReversedGenerator ouDrift ouDiff ouDensity f x = itoGenerator ouDrift ouDiff f x := by
  have hdrift : timeReversedDrift ouDrift ouDiff ouDensity = ouDrift :=
    funext ou_timeReversedDrift_eq_drift
  rw [timeReversedGenerator_def, hdrift]

/-- The repaired time-reversed generator annihilates the constant function `1`. -/
theorem ou_timeReversedGenerator_const_one (x : EuclideanSpace ℝ (Fin 1)) :
    timeReversedGenerator ouDrift ouDiff ouDensity (fun _ ↦ 1) x = 0 := by
  rw [ou_timeReversedGenerator_eq_itoGenerator, itoGenerator_const]

/-- Exact evaluation of the literal time-reversed operator without `· ∇f` on the constant function
`1` for the reversible Ornstein–Uhlenbeck process at `x = (1)`: it evaluates to `-2`. -/
theorem erratum_eq20_literal_eval :
    literalTimeReversedOp1D (fun y ↦ -y 0) (fun _ ↦ Real.sqrt 2)
      (fun y ↦ Real.exp (-(y 0) ^ 2 / 2)) (fun _ ↦ 1) (EuclideanSpace.single 0 1) = -2 := by
  rw [literalTimeReversedOp1D_apply]
  have h0 : partialDeriv (0 : Fin 1) (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ))
      (EuclideanSpace.single 0 1) = 0 := partialDeriv_const 0 1 _
  have h00 : partialDeriv (0 : Fin 1)
      (partialDeriv (0 : Fin 1) (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)))
      (EuclideanSpace.single 0 1) = 0 := by
    have hfun : partialDeriv (0 : Fin 1) (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) =
        fun _ ↦ (0 : ℝ) := funext fun y ↦ partialDeriv_const 0 1 y
    rw [hfun]
    exact partialDeriv_const 0 0 _
  have hfn : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      Real.sqrt 2 ^ 2 * Real.exp (-(y 0) ^ 2 / 2)) = fun y ↦ (2 : ℝ) • ouDensity y := by
    funext y
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ouDensity_apply, smul_eq_mul]
  rw [h0, h00, hfn,
    partialDeriv_const_smul 0 (2 : ℝ) (hasFDerivAt_ouDensity _).differentiableAt,
    partialDeriv_ouDensity]
  have hexp_ne : Real.exp (-((EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) ^ 2 / 2) ≠ 0 :=
    Real.exp_ne_zero _
  rw [ouDensity_apply, smul_eq_mul]
  have hsingle : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
  rw [hsingle] at hexp_ne ⊢
  field_simp [hexp_ne]
  ring

/-- Counterexample showing that the literal time-reversed operator without `· ∇f` fails to
annihilate constants on the genuine reversible Ornstein–Uhlenbeck process: at `x = (1)` on `f ≡ 1`,
it evaluates to `-2 ≠ 0`, whereas `timeReversedGenerator` evaluates to `0`. -/
theorem erratum_eq20_literal_ne_zero_on_const_one :
    literalTimeReversedOp1D (fun y ↦ -y 0) (fun _ ↦ Real.sqrt 2)
      (fun y ↦ Real.exp (-(y 0) ^ 2 / 2)) (fun _ ↦ 1) (EuclideanSpace.single 0 1) ≠ 0 := by
  rw [erratum_eq20_literal_eval]
  norm_num

end Papers.arxiv_2305_17112

end
end
