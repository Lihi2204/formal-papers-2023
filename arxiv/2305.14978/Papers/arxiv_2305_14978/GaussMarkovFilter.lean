module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathanael Bosch, Philipp Hennig, Filip
   Tronarp, "Probabilistic Exponential Integrators", arXiv:2305.14978,
   https://arxiv.org/abs/2305.14978v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.AugmentedMatrix
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Composition.MeasureComp

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.Matrix.Normed

/-!
# Numerical ODE Solutions as Bayesian Gauss–Markov State Estimation

Complete formalization in Lean with standard axioms of the Bayesian ODE filtering and smoothing
background in Bosch, Hennig, and Tronarp (*Probabilistic Exponential Integrators*,
`arXiv:2305.14978v2`): block selection matrices on derivative-jet state spaces, the $q$-times
integrated Wiener process prior and its exact matrix exponential, linear time-invariant SDE
discretization with genuine multivariate Gaussian transition laws and Markov kernels, the ODE
information operator and its two-way exact solution characterization on jet curves, extended Kalman
filter prediction, linearization (`EK0`, `EK1`, `DiagonalEK1`), noiseless Dirac-likelihood
correction, Rauch–Tung–Striebel backward smoothing, and rectangular covariance square-roots.

## Main declarations

- `Papers.arxiv_2305_14978.selectMatrix`, `Papers.arxiv_2305_14978.selectMatrix_mulVec`,
  `Papers.arxiv_2305_14978.selectMatrix_mul_transpose`,
  `Papers.arxiv_2305_14978.sum_transpose_mul_selectMatrix`: derivative-block selection matrices
  $E_r \in \mathbb{R}^{d \times d(q+1)}$ and orthogonality / resolution-of-identity identities.
- `Papers.arxiv_2305_14978.iwpDrift`, `Papers.arxiv_2305_14978.iwpDiffusion`,
  `Papers.arxiv_2305_14978.iwpDrift_pow_succ_eq_zero`,
  `Papers.arxiv_2305_14978.extractBlock_exp_smul_iwpDrift`: $q$-times integrated Wiener process
  system matrices, nilpotency of order $q + 1$, and closed-form Taylor block exponential.
- `Papers.arxiv_2305_14978.ltiTransition`, `Papers.arxiv_2305_14978.ltiNoiseCov`,
  `Papers.arxiv_2305_14978.ltiNoiseCov_eq_integral_tau`,
  `Papers.arxiv_2305_14978.isSymm_ltiNoiseCov`,
  `Papers.arxiv_2305_14978.posSemidef_ltiNoiseCov`,
  `Papers.arxiv_2305_14978.ltiTransitionLaw`, `Papers.arxiv_2305_14978.ltiTransitionKernel`,
  `Papers.arxiv_2305_14978.multivariateGaussian_bind_ltiTransitionKernel`: LTI SDE transition
  matrices, entrywise process noise covariance, Gaussian Markov transition kernel, and exact
  measure-theoretic Gaussian marginalization.
- `Papers.arxiv_2305_14978.infoOperatorState`, `Papers.arxiv_2305_14978.infoOperator`,
  `Papers.arxiv_2305_14978.jetCurve`,
  `Papers.arxiv_2305_14978.infoOperator_jetCurve_eq_zero_iff`: ODE information operator
  $\mathcal{I}[Y](t) = E_1 Y(t) - f(E_0 Y(t), t)$ and exact ODE solution equivalence.
- `Papers.arxiv_2305_14978.ekfPredictMean`, `Papers.arxiv_2305_14978.ekfPredictCov`,
  `Papers.arxiv_2305_14978.ekfObsMatrix`, `Papers.arxiv_2305_14978.ekfObsOffset`,
  `Papers.arxiv_2305_14978.ek0Jacobian`, `Papers.arxiv_2305_14978.ek1Jacobian`,
  `Papers.arxiv_2305_14978.diagEk1Jacobian`,
  `Papers.arxiv_2305_14978.hasFDerivAt_ek1Linearization_eq_infoOperatorState`: EKF prediction
  moments, affine information-operator linearization, and exact first-order Fréchet match of `EK1`.
- `Papers.arxiv_2305_14978.ekfInnovCov`, `Papers.arxiv_2305_14978.ekfGain`,
  `Papers.arxiv_2305_14978.ekfCorrectMean`, `Papers.arxiv_2305_14978.ekfCorrectCov`,
  `Papers.arxiv_2305_14978.obs_mul_ekfCorrectCov_eq_zero`,
  `Papers.arxiv_2305_14978.ekfCorrectCov_eq_sub_quad`,
  `Papers.arxiv_2305_14978.ekfCorrectCov_eq_joseph`,
  `Papers.arxiv_2305_14978.posSemidef_ekfCorrectCov`: noiseless EKF update, observation-subspace
  annihilation, symmetric quadratic and Joseph covariance identities, and PSD preservation.
- `Papers.arxiv_2305_14978.ekfStep`, `Papers.arxiv_2305_14978.ekfFilterRun`,
  `Papers.arxiv_2305_14978.rtsGain`, `Papers.arxiv_2305_14978.rtsSmoothMean`,
  `Papers.arxiv_2305_14978.rtsSmoothCov`, `Papers.arxiv_2305_14978.rtsSmoothRun`,
  `Papers.arxiv_2305_14978.IsCovSqrt`: multi-step EKF filtering, RTS backward smoothing with
  exact prediction fixed-point preservation, and rectangular covariance square-roots.

## Source correspondence

- `paper.tex` (`arXiv:2305.14978v2`):
  - `\label{sec:background}`,
    `\label{eq:data-model}`: `selectMatrix`, `infoOperatorState`, `infoOperator`, `jetCurve`,
    `infoOperator_jetCurve_eq_zero_iff`.
  - `\label{sec:gauss-markov-prior}`, `\label{eq:transition-matrices}`:
    `iwpDrift`, `iwpDiffusion`, `extractBlock_exp_smul_iwpDrift`, `ltiTransition`, `ltiNoiseCov`,
    `ltiNoiseCov_eq_integral_tau`, `isSymm_ltiNoiseCov`, `posSemidef_ltiNoiseCov`,
    `ltiTransitionLaw`, `ltiTransitionKernel`.
  - `\label{sec:approximate-gaussian-inference}`,
    `\label{eq:linearization}`: `multivariateGaussian_bind_ltiTransitionKernel`, `ekfPredictMean`,
    `ekfPredictCov`, `ekfObsMatrix`, `ekfObsOffset`, `ek0Jacobian`, `ek1Jacobian`,
    `diagEk1Jacobian`, `ekfInnovCov`, `ekfGain`, `ekfCorrectMean`, `ekfCorrectCov`,
    `obs_mul_ekfCorrectCov_eq_zero`, `ekfCorrectCov_eq_sub_quad`, `ekfCorrectCov_eq_joseph`,
    `ekfStep`, `ekfFilterRun`, `rtsGain`, `rtsSmoothMean`, `rtsSmoothCov`, `rtsSmoothRun`,
    `IsCovSqrt`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory NormedSpace Complex
open scoped Matrix Topology RealInnerProductSpace

namespace Papers.arxiv_2305_14978

/-! ### 1. Block Selection Matrices on Derivative-Jet State Spaces -/

section SelectionMatrixDefs

variable {ι : Type*} [DecidableEq ι]

/-- Selection matrix $E_r \in \mathbb{R}^{\iota \times (\mathrm{Fin}(q+1) \times \iota)}$ extracting
the $r$-th derivative subvector $Y^{(r)} \in \mathbb{R}^\iota$ from a jet state
$Y = [Y^{(0)}, \dots, Y^{(q)}]$. -/
def selectMatrix (q : ℕ) (r : Fin (q + 1)) : Matrix ι (Fin (q + 1) × ι) ℝ :=
  Matrix.of fun i x ↦ if x.1 = r ∧ i = x.2 then 1 else 0

/-- Definitional unfolding of `selectMatrix`. -/
theorem selectMatrix_def (q : ℕ) (r : Fin (q + 1)) :
    selectMatrix (ι := ι) q r = Matrix.of fun i x ↦ if x.1 = r ∧ i = x.2 then 1 else 0 := rfl

@[simp, grind =]
theorem selectMatrix_apply (q : ℕ) (r : Fin (q + 1)) (i : ι) (x : Fin (q + 1) × ι) :
    selectMatrix q r i x = if x.1 = r ∧ i = x.2 then 1 else 0 := rfl

end SelectionMatrixDefs

section SelectionMatrixAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multiplying a jet vector `Y` by `selectMatrix q r` extracts its `r`-th spatial block
`NumericalAnalysis.extractBlockVec Y r`. -/
@[simp, grind =]
theorem selectMatrix_mulVec (q : ℕ) (r : Fin (q + 1)) (Y : Fin (q + 1) × ι → ℝ) :
    selectMatrix q r *ᵥ Y = NumericalAnalysis.extractBlockVec Y r := by
  ext i
  simp only [Matrix.mulVec, dotProduct, selectMatrix_apply, Fintype.sum_prod_type,
    NumericalAnalysis.extractBlockVec_apply]
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hs; simp [hs]
  · intro hr; exact (hr (Finset.mem_univ r)).elim

/-- Multiplying a spatial vector `v` by `(selectMatrix q r)ᵀ` embeds `v` into block `r` and sets
all other derivative blocks to zero. -/
theorem transpose_selectMatrix_mulVec (q : ℕ) (r : Fin (q + 1)) (v : ι → ℝ)
    (x : Fin (q + 1) × ι) :
    ((selectMatrix q r)ᵀ *ᵥ v) x = if x.1 = r then v x.2 else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, selectMatrix_apply]
  by_cases hx : x.1 = r <;> simp [hx]

/-- Block-extraction form of `transpose_selectMatrix_mulVec`. -/
@[simp, grind =]
theorem extractBlockVec_transpose_selectMatrix_mulVec (q : ℕ) (r s : Fin (q + 1)) (v : ι → ℝ) :
    NumericalAnalysis.extractBlockVec ((selectMatrix q r)ᵀ *ᵥ v) s = if s = r then v else 0 := by
  ext i
  rw [NumericalAnalysis.extractBlockVec_apply, transpose_selectMatrix_mulVec]
  by_cases hsr : s = r <;> simp [hsr]

/-- Row-block orthogonality $E_r E_s^\top = \delta_{r, s} I_\iota$ of selection matrices. -/
@[simp]
theorem selectMatrix_mul_transpose (q : ℕ) (r s : Fin (q + 1)) :
    selectMatrix (ι := ι) q r * (selectMatrix (ι := ι) q s)ᵀ =
      if r = s then (1 : Matrix ι ι ℝ) else 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, selectMatrix_apply, Fintype.sum_prod_type]
  by_cases hrs : r = s
  · subst hrs
    rw [ite_eq_left rfl, Finset.sum_eq_single r]
    · simp [Matrix.one_apply]
    · intro m _ hm; simp [hm]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  · rw [ite_eq_right hrs]
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hmr : m = r
    · subst hmr; simp [hrs]
    · simp [hmr]

/-- Partition-of-unity identity $\sum_{r=0}^q E_r^\top E_r = I$ on the full jet state space. -/
theorem sum_transpose_mul_selectMatrix (q : ℕ) :
    ∑ r : Fin (q + 1), (selectMatrix (ι := ι) q r)ᵀ * selectMatrix q r = 1 := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, selectMatrix_apply,
    Matrix.one_apply, Prod.ext_iff]
  rw [Finset.sum_eq_single x.1]
  · rw [Finset.sum_eq_single x.2]
    · by_cases hxy : x.1 = y.1 ∧ x.2 = y.2
      · rcases hxy with ⟨h1, h2⟩; simp [h1, h2]
      · simp only [hxy, ↓reduceIte]
        by_cases h1 : y.1 = x.1
        · have h2 : x.2 ≠ y.2 := fun h ↦ hxy ⟨h1.symm, h⟩
          simp [h1, h2]
        · simp [h1]
    · intro k _ hk; simp [hk]
    · intro hx2; exact (hx2 (Finset.mem_univ x.2)).elim
  · intro r _ hr; exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hr]
  · intro hx1; exact (hx1 (Finset.mem_univ x.1)).elim

/-- Sandwiching a block matrix `M` between `selectMatrix q r` and `(selectMatrix q c)ᵀ` extracts
its `(r, c)` block `NumericalAnalysis.extractBlock M r c`. -/
theorem selectMatrix_mul_mul_transpose (q : ℕ)
    (M : Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) (r c : Fin (q + 1)) :
    selectMatrix q r * M * (selectMatrix q c)ᵀ = NumericalAnalysis.extractBlock M r c := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, selectMatrix_apply, Fintype.sum_prod_type,
    NumericalAnalysis.extractBlock_apply]
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single j]
    · simp only [true_and, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single r]
      · simp
      · intro a _ ha; simp [ha]
      · intro hr; exact (hr (Finset.mem_univ r)).elim
    · intro b _ hb; simp [Ne.symm hb]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
  · intro hc; exact (hc (Finset.mem_univ c)).elim

end SelectionMatrixAlgebra

/-! ### 2. $q$-Times Integrated Wiener Process Prior -/

section IWPDefs

variable {ι : Type*} [DecidableEq ι]

/-- Drift matrix $A_{\mathrm{IWP}(d, q)}$ of the $q$-times integrated Wiener process on
`Fin (q + 1) × ι`, with identity blocks on the first block superdiagonal and zeros elsewhere. -/
def iwpDrift (q : ℕ) : Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ :=
  Matrix.of fun x y ↦ if (x.1 : ℕ) + 1 = (y.1 : ℕ) ∧ x.2 = y.2 then 1 else 0

/-- Definitional unfolding of `iwpDrift`. -/
theorem iwpDrift_def (q : ℕ) :
    iwpDrift (ι := ι) q =
      Matrix.of fun x y ↦ if (x.1 : ℕ) + 1 = (y.1 : ℕ) ∧ x.2 = y.2 then 1 else 0 := rfl

@[simp, grind =]
theorem iwpDrift_apply (q : ℕ) (x y : Fin (q + 1) × ι) :
    iwpDrift (ι := ι) q x y = if (x.1 : ℕ) + 1 = (y.1 : ℕ) ∧ x.2 = y.2 then 1 else 0 := rfl

/-- Diffusion matrix $B_{\mathrm{IWP}(d, q)} = E_q^\top$ injecting Wiener noise into the highest
derivative block `Fin.last q`. -/
def iwpDiffusion (q : ℕ) : Matrix (Fin (q + 1) × ι) ι ℝ :=
  (selectMatrix q (Fin.last q))ᵀ

/-- Definitional unfolding of `iwpDiffusion`. -/
theorem iwpDiffusion_def (q : ℕ) : iwpDiffusion (ι := ι) q = (selectMatrix q (Fin.last q))ᵀ := rfl

@[simp, grind =]
theorem iwpDiffusion_apply (q : ℕ) (x : Fin (q + 1) × ι) (i : ι) :
    iwpDiffusion q x i = if x.1 = Fin.last q ∧ i = x.2 then 1 else 0 := rfl

/-- Block structure of `iwpDrift q`: block `(r, c)` equals `1` when `r + 1 = c` and `0`
otherwise. -/
theorem extractBlock_iwpDrift (q : ℕ) (r c : Fin (q + 1)) :
    NumericalAnalysis.extractBlock (iwpDrift (ι := ι) q) r c =
      if (r : ℕ) + 1 = (c : ℕ) then 1 else 0 := by
  ext i j; by_cases hrc : (r : ℕ) + 1 = (c : ℕ) <;> simp [hrc, Matrix.one_apply]

end IWPDefs

section IWPExponential

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Block powers of `iwpDrift q`: block `(r, c)` of `(iwpDrift q) ^ k` equals `1` if `r + k = c`
and `0` otherwise. -/
theorem extractBlock_iwpDrift_pow (q : ℕ) (r c : Fin (q + 1)) (k : ℕ) :
    NumericalAnalysis.extractBlock ((iwpDrift (ι := ι) q) ^ k) r c =
      if (r : ℕ) + k = (c : ℕ) then 1 else 0 := by
  induction k generalizing r with
  | zero =>
    rw [pow_zero, NumericalAnalysis.extractBlock_one, add_zero]
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc, Fin.val_inj.ne.mpr hrc]
  | succ k ih =>
    rw [pow_succ', NumericalAnalysis.extractBlock_mul]
    by_cases hlt : (r : ℕ) + 1 < q + 1
    · let m₀ : Fin (q + 1) := ⟨(r : ℕ) + 1, hlt⟩
      rw [Finset.sum_eq_single m₀]
      · rw [extractBlock_iwpDrift, ite_eq_left (rfl : (r : ℕ) + 1 = (m₀ : ℕ)), one_mul, ih m₀]
        simp [m₀, add_assoc, add_comm 1 k]
      · intro m _ hm
        rw [extractBlock_iwpDrift]
        have hne : ¬ (r : ℕ) + 1 = (m : ℕ) := fun heq ↦ hm (Fin.ext heq.symm)
        simp [hne]
      · intro hm₀; exact (hm₀ (Finset.mem_univ m₀)).elim
    · rw [Finset.sum_eq_zero fun m _ ↦ by
          rw [extractBlock_iwpDrift, ite_eq_right (by omega)]; exact zero_mul _,
        ite_eq_right (by omega)]

/-- Nilpotency of the integrated Wiener process drift matrix: `(iwpDrift q) ^ (q + 1) = 0`. -/
@[simp]
theorem iwpDrift_pow_succ_eq_zero (q : ℕ) : (iwpDrift (ι := ι) q) ^ (q + 1) = 0 := by
  ext ⟨r, i⟩ ⟨c, j⟩
  change NumericalAnalysis.extractBlock ((iwpDrift (ι := ι) q) ^ (q + 1)) r c i j = 0
  rw [extractBlock_iwpDrift_pow, ite_eq_right (by omega), Matrix.zero_apply]

/-- Closed-form Taylor block structure of the $q$-times integrated Wiener process transition matrix
$\exp(h A_{\mathrm{IWP}(d, q)})$: block `(r, c)` equals $\frac{h^{c - r}}{(c - r)!} I_\iota$ for
$r \le c$ and $0$ for $c < r$. -/
theorem extractBlock_exp_smul_iwpDrift (q : ℕ) (h : ℝ) (r c : Fin (q + 1)) :
    NumericalAnalysis.extractBlock (NormedSpace.exp (h • iwpDrift (ι := ι) q)) r c =
      if (r : ℕ) ≤ (c : ℕ) then
        (h ^ ((c : ℕ) - (r : ℕ)) / (((c : ℕ) - (r : ℕ)).factorial : ℝ)) • (1 : Matrix ι ι ℝ)
      else 0 := by
  let proj : Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ →+ Matrix ι ι ℝ :=
    { toFun := fun M ↦ NumericalAnalysis.extractBlock M r c
      map_zero' := NumericalAnalysis.extractBlock_zero r c
      map_add' := fun M₁ M₂ ↦ NumericalAnalysis.extractBlock_add M₁ M₂ r c }
  have hproj : Continuous proj := continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_id.matrix_elem (r, i) (c, j)
  have hexp : HasSum
      (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) •
        NumericalAnalysis.extractBlock ((h • iwpDrift (ι := ι) q) ^ k) r c)
      (NumericalAnalysis.extractBlock (NormedSpace.exp (h • iwpDrift (ι := ι) q)) r c) := by
    have h0 : HasSum
        (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (h • iwpDrift (ι := ι) q) ^ k)
        (NormedSpace.exp (h • iwpDrift (ι := ι) q)) := by
      open scoped Matrix.Norms.Operator in
      exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (h • iwpDrift (ι := ι) q)
    simpa only [Function.comp_def, proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      NumericalAnalysis.extractBlock_smul] using h0.map proj hproj
  by_cases hrc : (r : ℕ) ≤ (c : ℕ)
  · rw [ite_eq_left hrc]
    have hsingle : HasSum
        (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) •
          NumericalAnalysis.extractBlock ((h • iwpDrift (ι := ι) q) ^ k) r c)
        ((h ^ ((c : ℕ) - (r : ℕ)) / (((c : ℕ) - (r : ℕ)).factorial : ℝ)) •
          (1 : Matrix ι ι ℝ)) := by
      convert hasSum_single ((c : ℕ) - (r : ℕ)) fun k hk ↦ ?_ using 1
      · rw [smul_pow, NumericalAnalysis.extractBlock_smul, extractBlock_iwpDrift_pow,
          ite_eq_left (by omega), smul_smul, div_eq_inv_mul]
      · rw [smul_pow, NumericalAnalysis.extractBlock_smul, extractBlock_iwpDrift_pow,
          ite_eq_right (by omega), smul_zero, smul_zero]
    exact hexp.unique hsingle
  · rw [ite_eq_right hrc]
    have hzero : (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) •
        NumericalAnalysis.extractBlock ((h • iwpDrift (ι := ι) q) ^ k) r c) = 0 := by
      funext k
      rw [Pi.zero_apply, smul_pow, NumericalAnalysis.extractBlock_smul, extractBlock_iwpDrift_pow,
        ite_eq_right (by omega), smul_zero, smul_zero]
    rw [hzero] at hexp
    exact hexp.unique hasSum_zero

end IWPExponential

/-! ### 3. LTI SDE Discretization and Genuine Gaussian Transition Kernel -/

section LTIDiscretization

variable {σ ν : Type*} [Fintype σ] [DecidableEq σ]

/-- Discrete-time state transition matrix $\Phi(h) = \exp(h A)$ of a linear time-invariant SDE. -/
noncomputable def ltiTransition (A : Matrix σ σ ℝ) (h : ℝ) : Matrix σ σ ℝ :=
  NormedSpace.exp (h • A)

/-- Definitional unfolding of `ltiTransition`. -/
theorem ltiTransition_def (A : Matrix σ σ ℝ) (h : ℝ) :
    ltiTransition A h = NormedSpace.exp (h • A) := rfl

/-- At zero step size, `ltiTransition A 0` is the identity matrix. -/
@[simp, grind =]
theorem ltiTransition_zero (A : Matrix σ σ ℝ) : ltiTransition A 0 = 1 := by simp [ltiTransition]

/-- Semigroup flow property $\Phi(h_1 + h_2) = \Phi(h_1) \Phi(h_2)$ of `ltiTransition`. -/
theorem ltiTransition_add (A : Matrix σ σ ℝ) (h₁ h₂ : ℝ) :
    ltiTransition A (h₁ + h₂) = ltiTransition A h₁ * ltiTransition A h₂ := by
  rw [ltiTransition, ltiTransition, ltiTransition, add_smul,
    Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left h₁).smul_right h₂)]

/-- Transpose compatibility $\Phi(h)^\top = \exp(h A^\top)$ of `ltiTransition`. -/
theorem transpose_ltiTransition (A : Matrix σ σ ℝ) (h : ℝ) :
    (ltiTransition A h)ᵀ = ltiTransition Aᵀ h := by
  rw [ltiTransition, ltiTransition, ← Matrix.exp_transpose, Matrix.transpose_smul]

/-- Every transition matrix `ltiTransition A h` is invertible. -/
theorem isUnit_ltiTransition (A : Matrix σ σ ℝ) (h : ℝ) : IsUnit (ltiTransition A h) :=
  Matrix.isUnit_exp (h • A)

/-- Continuity of `h ↦ ltiTransition A h` in the entrywise product topology. -/
theorem continuous_ltiTransition (A : Matrix σ σ ℝ) : Continuous (ltiTransition A) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

section NoiseCov

variable [Fintype ν]

/-- Unit-diffusion LTI SDE process noise covariance
$Q(h) = \int_0^h \Phi(h - \tau) B B^\top \Phi(h - \tau)^\top \, d\tau$, defined entrywise so that
no non-canonical matrix norm instance is required in public signatures. -/
noncomputable def ltiNoiseCov (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ) (h : ℝ) : Matrix σ σ ℝ :=
  Matrix.of fun i j ↦
    ∫ τ in (0 : ℝ)..h, (ltiTransition A (h - τ) * B * Bᵀ * (ltiTransition A (h - τ))ᵀ) i j

/-- Definitional unfolding of `ltiNoiseCov`. -/
theorem ltiNoiseCov_def (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ) (h : ℝ) :
    ltiNoiseCov A B h = Matrix.of fun i j ↦
      ∫ τ in (0 : ℝ)..h, (ltiTransition A (h - τ) * B * Bᵀ * (ltiTransition A (h - τ))ᵀ) i j :=
  rfl

@[simp, grind =]
theorem ltiNoiseCov_apply (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ) (h : ℝ) (i j : σ) :
    ltiNoiseCov A B h i j =
      ∫ τ in (0 : ℝ)..h, (ltiTransition A (h - τ) * B * Bᵀ * (ltiTransition A (h - τ))ᵀ) i j :=
  rfl

/-- At zero step size, the process noise covariance vanishes. -/
@[simp, grind =]
theorem ltiNoiseCov_zero (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ) : ltiNoiseCov A B 0 = 0 := by
  ext i j; simp [ltiNoiseCov_apply]

private theorem continuous_ltiNoiseIntegrand (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ) :
    Continuous fun τ : ℝ ↦ ltiTransition A τ * B * Bᵀ * (ltiTransition A τ)ᵀ :=
  (((continuous_ltiTransition A).matrix_mul continuous_const).matrix_mul
    continuous_const).matrix_mul (continuous_ltiTransition A).matrix_transpose

/-- Change-of-variables identity
$Q(h)_{i, j} = \int_0^h (\Phi(\tau) B B^\top \Phi(\tau)^\top)_{i, j}\, d\tau$ valid for all
$h \in \mathbb{R}$. -/
theorem ltiNoiseCov_eq_integral_tau (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ) (h : ℝ) (i j : σ) :
    ltiNoiseCov A B h i j =
      ∫ τ in (0 : ℝ)..h, (ltiTransition A τ * B * Bᵀ * (ltiTransition A τ)ᵀ) i j := by
  rw [ltiNoiseCov_apply]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun τ : ℝ ↦ (ltiTransition A τ * B * Bᵀ * (ltiTransition A τ)ᵀ) i j) h
    (a := (0 : ℝ)) (b := h)
  simpa only [sub_self, sub_zero] using hsub

/-- Left constant-matrix multiplication commutes with the entrywise integral defining
`ltiNoiseCov`. -/
theorem mul_ltiNoiseCov {σ' : Type*} (M : Matrix σ' σ ℝ) (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ)
    (h : ℝ) :
    M * ltiNoiseCov A B h = Matrix.of fun i j ↦
      ∫ τ in (0 : ℝ)..h,
        (M * (ltiTransition A (h - τ) * B * Bᵀ * (ltiTransition A (h - τ))ᵀ)) i j := by
  let G : ℝ → Matrix σ σ ℝ := fun τ ↦
    ltiTransition A (h - τ) * B * Bᵀ * (ltiTransition A (h - τ))ᵀ
  have hG : Continuous G :=
    (continuous_ltiNoiseIntegrand A B).comp (continuous_const.sub continuous_id)
  ext i j
  change ∑ k : σ, M i k * (∫ τ in (0 : ℝ)..h, G τ k j) = ∫ τ in (0 : ℝ)..h, ∑ k : σ, M i k * G τ k j
  simp_rw [← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_finsetSum fun k _ ↦
    (continuous_const.mul (hG.matrix_elem k j)).intervalIntegrable 0 h).symm

/-- Right constant-matrix multiplication commutes with the entrywise integral defining
`ltiNoiseCov`. -/
theorem ltiNoiseCov_mul {σ' : Type*} (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ) (h : ℝ)
    (N : Matrix σ σ' ℝ) :
    ltiNoiseCov A B h * N = Matrix.of fun i j ↦
      ∫ τ in (0 : ℝ)..h,
        ((ltiTransition A (h - τ) * B * Bᵀ * (ltiTransition A (h - τ))ᵀ) * N) i j := by
  let G : ℝ → Matrix σ σ ℝ := fun τ ↦
    ltiTransition A (h - τ) * B * Bᵀ * (ltiTransition A (h - τ))ᵀ
  have hG : Continuous G :=
    (continuous_ltiNoiseIntegrand A B).comp (continuous_const.sub continuous_id)
  ext i j
  change ∑ k : σ, (∫ τ in (0 : ℝ)..h, G τ i k) * N k j = ∫ τ in (0 : ℝ)..h, ∑ k : σ, G τ i k * N k j
  simp_rw [← intervalIntegral.integral_mul_const]
  exact (intervalIntegral.integral_finsetSum fun k _ ↦
    ((hG.matrix_elem i k).mul continuous_const).intervalIntegrable 0 h).symm

/-- Left constant-matrix multiplication with `ltiNoiseCov` expressed in the forward $\tau$
integration variable. -/
theorem mul_ltiNoiseCov_eq_integral_tau {σ' : Type*} (M : Matrix σ' σ ℝ) (A : Matrix σ σ ℝ)
    (B : Matrix σ ν ℝ) (h : ℝ) (i : σ') (j : σ) :
    (M * ltiNoiseCov A B h) i j =
      ∫ τ in (0 : ℝ)..h, (M * (ltiTransition A τ * B * Bᵀ * (ltiTransition A τ)ᵀ)) i j := by
  rw [mul_ltiNoiseCov, Matrix.of_apply]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun τ : ℝ ↦ (M * (ltiTransition A τ * B * Bᵀ * (ltiTransition A τ)ᵀ)) i j) h
    (a := (0 : ℝ)) (b := h)
  simpa only [sub_self, sub_zero] using hsub

/-- Right constant-matrix multiplication with `ltiNoiseCov` expressed in the forward $\tau$
integration variable. -/
theorem ltiNoiseCov_mul_eq_integral_tau {σ' : Type*} (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ)
    (h : ℝ) (N : Matrix σ σ' ℝ) (i : σ) (j : σ') :
    (ltiNoiseCov A B h * N) i j =
      ∫ τ in (0 : ℝ)..h, ((ltiTransition A τ * B * Bᵀ * (ltiTransition A τ)ᵀ) * N) i j := by
  rw [ltiNoiseCov_mul, Matrix.of_apply]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun τ : ℝ ↦ ((ltiTransition A τ * B * Bᵀ * (ltiTransition A τ)ᵀ) * N) i j) h
    (a := (0 : ℝ)) (b := h)
  simpa only [sub_self, sub_zero] using hsub

/-- Symmetry of the process noise covariance `ltiNoiseCov A B h` for all `h : ℝ`. -/
theorem isSymm_ltiNoiseCov (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ) (h : ℝ) :
    (ltiNoiseCov A B h).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, ltiNoiseCov_apply, ltiNoiseCov_apply]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hsymm : (ltiTransition A (h - τ) * B * Bᵀ * (ltiTransition A (h - τ))ᵀ)ᵀ =
      ltiTransition A (h - τ) * B * Bᵀ * (ltiTransition A (h - τ))ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  exact congr_fun (congr_fun hsymm i) j

/-- Positive semidefiniteness of `ltiNoiseCov A B h` for every nonnegative step size `0 ≤ h`. -/
theorem posSemidef_ltiNoiseCov (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ) {h : ℝ} (hh : 0 ≤ h) :
    (ltiNoiseCov A B h).PosSemidef := by
  let G : ℝ → Matrix σ σ ℝ := fun τ ↦
    ltiTransition A (h - τ) * B * Bᵀ * (ltiTransition A (h - τ))ᵀ
  have hG : Continuous G :=
    (continuous_ltiNoiseIntegrand A B).comp (continuous_const.sub continuous_id)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_ltiNoiseCov A B h)) fun x ↦ ?_
  have hint : ∀ i j : σ,
      IntervalIntegrable (fun τ : ℝ ↦ x i * (G τ i j * x j)) volume 0 h := fun i j ↦
    (continuous_const.mul ((hG.matrix_elem i j).mul continuous_const)).intervalIntegrable 0 h
  have hquad : star x ⬝ᵥ (ltiNoiseCov A B h *ᵥ x) =
      ∫ τ in (0 : ℝ)..h, star x ⬝ᵥ (G τ *ᵥ x) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    calc ∑ i : σ, ∑ j : σ, x i * (ltiNoiseCov A B h i j * x j)
        = ∑ i : σ, ∑ j : σ, ∫ τ in (0 : ℝ)..h, x i * (G τ i j * x j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [ltiNoiseCov_apply, ← intervalIntegral.integral_mul_const,
            ← intervalIntegral.integral_const_mul]
      _ = ∑ i : σ, ∫ τ in (0 : ℝ)..h, ∑ j : σ, x i * (G τ i j * x j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (intervalIntegral.integral_finsetSum fun j _ ↦ hint i j).symm
      _ = ∫ τ in (0 : ℝ)..h, ∑ i : σ, ∑ j : σ, x i * (G τ i j * x j) := by
          have hint_row : ∀ i : σ, IntervalIntegrable
              (fun τ : ℝ ↦ ∑ j : σ, x i * (G τ i j * x j)) volume 0 h := fun i ↦
            (continuous_finsetSum _ fun j _ ↦
              continuous_const.mul ((hG.matrix_elem i j).mul continuous_const)).intervalIntegrable
              0 h
          exact (intervalIntegral.integral_finsetSum fun i _ ↦ hint_row i).symm
  rw [hquad]
  refine intervalIntegral.integral_nonneg hh fun τ _ ↦ ?_
  let F : Matrix σ ν ℝ := ltiTransition A (h - τ) * B
  have hF : G τ = F * Fᴴ := by
    simp only [G, F, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.mul_assoc]
  rw [hF]
  exact (Matrix.posSemidef_self_mul_conjTranspose F).dotProduct_mulVec_nonneg x

/-- Conditional Gaussian transition measure $\mathcal{N}(\Phi(h) y, \kappa^2 Q(h))$ on
`EuclideanSpace ℝ σ` induced by the LTI SDE over step size `h`. -/
noncomputable def ltiTransitionLaw (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ) (κ h : ℝ)
    (y : EuclideanSpace ℝ σ) : Measure (EuclideanSpace ℝ σ) :=
  ProbabilityTheory.multivariateGaussian
    (WithLp.toLp 2 (ltiTransition A h *ᵥ y.ofLp)) (κ ^ 2 • ltiNoiseCov A B h)

/-- Definitional unfolding of `ltiTransitionLaw`. -/
theorem ltiTransitionLaw_def (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ) (κ h : ℝ)
    (y : EuclideanSpace ℝ σ) :
    ltiTransitionLaw A B κ h y =
      ProbabilityTheory.multivariateGaussian
        (WithLp.toLp 2 (ltiTransition A h *ᵥ y.ofLp)) (κ ^ 2 • ltiNoiseCov A B h) := rfl

/-- Genuine Markov transition kernel $y \mapsto \mathcal{N}(\Phi(h) y, \kappa^2 Q(h))$ on
`EuclideanSpace ℝ σ` for the discretized LTI SDE. -/
noncomputable def ltiTransitionKernel (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ) (κ h : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ σ) (EuclideanSpace ℝ σ) where
  toFun := ltiTransitionLaw A B κ h
  measurable' := by
    have hmean : Measurable fun y : EuclideanSpace ℝ σ ↦
        WithLp.toLp 2 (ltiTransition A h *ᵥ y.ofLp) :=
      ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
          continuous_const.mul ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)))).measurable
    exact ProbabilityTheory.measurable_multivariateGaussian.comp (hmean.prodMk measurable_const)

@[simp, grind =]
theorem ltiTransitionKernel_apply (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ) (κ h : ℝ)
    (y : EuclideanSpace ℝ σ) :
    ltiTransitionKernel A B κ h y = ltiTransitionLaw A B κ h y := rfl

/-- `ltiTransitionKernel` is a Markov kernel on `EuclideanSpace ℝ σ`. -/
instance instIsMarkovKernelLtiTransitionKernel (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ) (κ h : ℝ) :
    ProbabilityTheory.IsMarkovKernel (ltiTransitionKernel A B κ h) where
  isProbabilityMeasure y := by rw [ltiTransitionKernel_apply, ltiTransitionLaw_def]; infer_instance

/-- **Exact Gaussian Prediction Marginalization**: pushing a prior Gaussian state law
$\mathcal{N}(\mu_0, P_0)$ with $P_0 \succeq 0$ forward through the LTI Markov transition kernel
over step size $h \ge 0$ yields the exact marginal Gaussian distribution
$\mathcal{N}(\Phi(h) \mu_0, \Phi(h) P_0 \Phi(h)^\top + \kappa^2 Q(h))$. -/
theorem multivariateGaussian_bind_ltiTransitionKernel (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ)
    (κ : ℝ) {h : ℝ} (hh : 0 ≤ h) (μ₀ : EuclideanSpace ℝ σ) {P₀ : Matrix σ σ ℝ}
    (hP₀ : P₀.PosSemidef) :
    (ProbabilityTheory.multivariateGaussian μ₀ P₀).bind (ltiTransitionKernel A B κ h) =
      ProbabilityTheory.multivariateGaussian
        (WithLp.toLp 2 (ltiTransition A h *ᵥ μ₀.ofLp))
        (ltiTransition A h * P₀ * (ltiTransition A h)ᵀ + κ ^ 2 • ltiNoiseCov A B h) := by
  set Φ := ltiTransition A h
  set Q := κ ^ 2 • ltiNoiseCov A B h
  have hQ : Q.PosSemidef := (posSemidef_ltiNoiseCov A B hh).smul (sq_nonneg κ)
  have hP₁ : (Φ * P₀ * Φᵀ + Q).PosSemidef := (hP₀.mul_mul_conjTranspose_same Φ).add hQ
  apply Measure.ext_of_charFun
  ext t
  have hbind : charFun
      ((ProbabilityTheory.multivariateGaussian μ₀ P₀).bind (ltiTransitionKernel A B κ h)) t =
      ∫ y, charFun (ltiTransitionKernel A B κ h y) t
        ∂(ProbabilityTheory.multivariateGaussian μ₀ P₀) := by
    simp only [charFun_eq_integral_innerProbChar]
    rw [Measure.comp_eq_comp_const_apply,
      ProbabilityTheory.Kernel.integral_comp
        ((BoundedContinuousFunction.innerProbChar t).integrable _),
      ProbabilityTheory.Kernel.const_apply]
  rw [hbind]
  let t' : EuclideanSpace ℝ σ := WithLp.toLp 2 (Φᵀ *ᵥ t.ofLp)
  have hinner (v : σ → ℝ) : ⟪t, WithLp.toLp 2 (Φ *ᵥ v)⟫ = ⟪WithLp.toLp 2 v, t'⟫ := by
    simp only [t', PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hintegrand (y : EuclideanSpace ℝ σ) :
      charFun (ltiTransitionKernel A B κ h y) t =
        Complex.exp (⟪y, t'⟫ * I) * Complex.exp (-(↑(t.ofLp ⬝ᵥ Q *ᵥ t.ofLp) / 2)) := by
    rw [ltiTransitionKernel_apply, ltiTransitionLaw_def,
      ProbabilityTheory.charFun_multivariateGaussian hQ t, hinner y.ofLp, WithLp.toLp_ofLp,
      sub_eq_add_neg, Complex.exp_add]
  simp_rw [hintegrand]
  rw [integral_mul_const, ← charFun_apply, ProbabilityTheory.charFun_multivariateGaussian hP₀ t',
    ← Complex.exp_add, ProbabilityTheory.charFun_multivariateGaussian hP₁ t]
  congr 1
  have hm : ⟪t', μ₀⟫ = ⟪t, WithLp.toLp 2 (Φ *ᵥ μ₀.ofLp)⟫ := by
    rw [hinner μ₀.ofLp, WithLp.toLp_ofLp, real_inner_comm]
  have hqform : t'.ofLp ⬝ᵥ (P₀ *ᵥ t'.ofLp) = t.ofLp ⬝ᵥ ((Φ * P₀ * Φᵀ) *ᵥ t.ofLp) := by
    change (Φᵀ *ᵥ t.ofLp) ⬝ᵥ (P₀ *ᵥ (Φᵀ *ᵥ t.ofLp)) = t.ofLp ⬝ᵥ ((Φ * P₀ * Φᵀ) *ᵥ t.ofLp)
    rw [Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, dotProduct_comm]
  rw [hm, hqform, Matrix.add_mulVec, dotProduct_add]
  push_cast
  ring

end NoiseCov

end LTIDiscretization

/-! ### 4. ODE Information Operator and Exact Jet-Curve Characterization -/

section JetCurve

variable {ι : Type*}

/-- Canonical $q$-jet lift $t \mapsto [y(t), \dot{y}(t), \dots, y^{(q)}(t)]$ of a curve
$y : \mathbb{R} \to \iota \to \mathbb{R}$ via coordinatewise `iteratedDeriv`. -/
noncomputable def jetCurve (q : ℕ) (y : ℝ → ι → ℝ) (t : ℝ) : Fin (q + 1) × ι → ℝ :=
  fun x ↦ iteratedDeriv (x.1 : ℕ) (fun s ↦ y s x.2) t

/-- Definitional unfolding of `jetCurve`. -/
theorem jetCurve_def (q : ℕ) (y : ℝ → ι → ℝ) (t : ℝ) :
    jetCurve q y t = fun x ↦ iteratedDeriv (x.1 : ℕ) (fun s ↦ y s x.2) t := rfl

@[simp, grind =]
theorem jetCurve_apply (q : ℕ) (y : ℝ → ι → ℝ) (t : ℝ) (x : Fin (q + 1) × ι) :
    jetCurve q y t x = iteratedDeriv (x.1 : ℕ) (fun s ↦ y s x.2) t := rfl

@[simp]
theorem extractBlockVec_jetCurve_zero (q : ℕ) (y : ℝ → ι → ℝ) (t : ℝ) :
    NumericalAnalysis.extractBlockVec (jetCurve q y t) 0 = y t := by
  ext i; simp [jetCurve]

end JetCurve

section InformationOperator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pointwise ODE residual operator $\mathcal{I}(Y, t) = E_1 Y - f(E_0 Y, t)$ evaluated on a single
jet state vector $Y \in \mathbb{R}^{\mathrm{Fin}(q+1) \times \iota}$ for $q \ge 1$. -/
def infoOperatorState {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (Y : Fin (q + 1) × ι → ℝ) (t : ℝ) : ι → ℝ :=
  selectMatrix q ⟨1, Nat.lt_succ_of_le hq⟩ *ᵥ Y - f (selectMatrix q 0 *ᵥ Y) t

/-- Definitional unfolding of `infoOperatorState`. -/
theorem infoOperatorState_def {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (Y : Fin (q + 1) × ι → ℝ) (t : ℝ) :
    infoOperatorState hq f Y t =
      selectMatrix q ⟨1, Nat.lt_succ_of_le hq⟩ *ᵥ Y - f (selectMatrix q 0 *ᵥ Y) t := rfl

@[simp, grind =]
theorem infoOperatorState_apply {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (Y : Fin (q + 1) × ι → ℝ) (t : ℝ) (i : ι) :
    infoOperatorState hq f Y t i =
      Y (⟨1, Nat.lt_succ_of_le hq⟩, i) - f (NumericalAnalysis.extractBlockVec Y 0) t i := by
  simp [infoOperatorState]

/-- Trajectory-level ODE information operator $\mathcal{I}[Y](t) = E_1 Y(t) - f(E_0 Y(t), t)$
mapping a state trajectory $Y : \mathbb{R} \to \mathbb{R}^{\mathrm{Fin}(q+1) \times \iota}$ to its
ODE residual curve. -/
def infoOperator {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (Y : ℝ → Fin (q + 1) × ι → ℝ) (t : ℝ) : ι → ℝ :=
  infoOperatorState hq f (Y t) t

/-- Definitional unfolding of `infoOperator`. -/
theorem infoOperator_def {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (Y : ℝ → Fin (q + 1) × ι → ℝ) (t : ℝ) :
    infoOperator hq f Y t = infoOperatorState hq f (Y t) t := rfl

@[simp, grind =]
theorem infoOperator_apply {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (Y : ℝ → Fin (q + 1) × ι → ℝ) (t : ℝ) :
    infoOperator hq f Y t = infoOperatorState hq f (Y t) t := rfl

/-- **Exact ODE Solution Characterization of the Information Operator**: for any curve
$y : \mathbb{R} \to \iota \to \mathbb{R}$ differentiable at every $t \in [0, T]$ and any smoothness
order $q \ge 1$, the information operator vanishes on `jetCurve q y` throughout $[0, T]$ if and only
if $y$ satisfies $\dot{y}(t) = f(y(t), t)$ on $[0, T]$. -/
theorem infoOperator_jetCurve_eq_zero_iff {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    {y : ℝ → ι → ℝ} {T : ℝ} (hdiff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ y t) :
    (∀ t ∈ Set.Icc 0 T, infoOperator hq f (jetCurve q y) t = 0) ↔
      (∀ t ∈ Set.Icc 0 T, HasDerivAt y (f (y t) t) t) := by
  refine ⟨fun hzero t ht ↦ ?_, fun hode t ht ↦ ?_⟩
  · rw [hasDerivAt_pi]
    intro i
    have hyi : DifferentiableAt ℝ (fun s ↦ y s i) t := (differentiableAt_pi.mp (hdiff t ht)) i
    have hi := congr_fun (hzero t ht) i
    simp only [infoOperator_apply, infoOperatorState_apply, jetCurve_apply, iteratedDeriv_one,
      extractBlockVec_jetCurve_zero, Pi.zero_apply, sub_eq_zero] at hi
    exact hi ▸ hyi.hasDerivAt
  · ext i
    have hi : HasDerivAt (fun s ↦ y s i) (f (y t) t i) t := (hasDerivAt_pi.mp (hode t ht)) i
    simp only [infoOperator_apply, infoOperatorState_apply, jetCurve_apply, iteratedDeriv_one,
      extractBlockVec_jetCurve_zero, Pi.zero_apply, sub_eq_zero]
    exact hi.deriv

end InformationOperator

/-! ### 5. Extended Kalman Filter Prediction and Linearization -/

section EKFPrediction

variable {σ : Type*} [Fintype σ]

/-- Extended Kalman filter predicted mean $\mu_n^- = \Phi \mu_{n-1}$. -/
def ekfPredictMean (Φ : Matrix σ σ ℝ) (μ : σ → ℝ) : σ → ℝ := Φ *ᵥ μ

/-- Definitional unfolding of `ekfPredictMean`. -/
theorem ekfPredictMean_def (Φ : Matrix σ σ ℝ) (μ : σ → ℝ) : ekfPredictMean Φ μ = Φ *ᵥ μ := rfl

@[simp, grind =]
theorem ekfPredictMean_apply (Φ : Matrix σ σ ℝ) (μ : σ → ℝ) (i : σ) :
    ekfPredictMean Φ μ i = (Φ *ᵥ μ) i := rfl

/-- Extended Kalman filter predicted covariance
$P_{\mathrm{pred}} = \Phi P_{\mathrm{filt}} \Phi^\top + \kappa^2 Q$. -/
def ekfPredictCov (Φ Q : Matrix σ σ ℝ) (κ : ℝ) (Pfilt : Matrix σ σ ℝ) : Matrix σ σ ℝ :=
  Φ * Pfilt * Φᵀ + κ ^ 2 • Q

/-- Definitional unfolding of `ekfPredictCov`. -/
theorem ekfPredictCov_def (Φ Q : Matrix σ σ ℝ) (κ : ℝ) (Pfilt : Matrix σ σ ℝ) :
    ekfPredictCov Φ Q κ Pfilt = Φ * Pfilt * Φᵀ + κ ^ 2 • Q := rfl

@[simp, grind =]
theorem ekfPredictCov_apply (Φ Q : Matrix σ σ ℝ) (κ : ℝ) (Pfilt : Matrix σ σ ℝ) (i j : σ) :
    ekfPredictCov Φ Q κ Pfilt i j = (Φ * Pfilt * Φᵀ + κ ^ 2 • Q) i j := rfl

/-- Symmetry preservation of `ekfPredictCov`. -/
theorem isSymm_ekfPredictCov (Φ : Matrix σ σ ℝ) {Q Pfilt : Matrix σ σ ℝ} (κ : ℝ)
    (hQ : Q.IsSymm) (hP : Pfilt.IsSymm) : (ekfPredictCov Φ Q κ Pfilt).IsSymm := by
  rw [ekfPredictCov_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq, hQ.eq,
    Matrix.mul_assoc]

/-- Positive semidefiniteness preservation of `ekfPredictCov`. -/
theorem posSemidef_ekfPredictCov (Φ : Matrix σ σ ℝ) {Q Pfilt : Matrix σ σ ℝ} (κ : ℝ)
    (hQ : Q.PosSemidef) (hP : Pfilt.PosSemidef) : (ekfPredictCov Φ Q κ Pfilt).PosSemidef :=
  (hP.mul_mul_conjTranspose_same Φ).add (hQ.smul (sq_nonneg κ))

end EKFPrediction

section EKFLinearization

variable {ι : Type*}

/-- Zeroth-order Jacobian approximation $F_y = 0$ defining the explicit `EK0` ODE filter. -/
def ek0Jacobian : Matrix ι ι ℝ := 0

/-- Definitional unfolding of `ek0Jacobian`. -/
theorem ek0Jacobian_def : ek0Jacobian (ι := ι) = 0 := rfl

@[simp, grind =]
theorem ek0Jacobian_apply (i j : ι) : ek0Jacobian i j = 0 := rfl

section DecidableLinearization

variable [DecidableEq ι]

/-- Exact spatial Jacobian matrix $F_y = \partial_y f(y, t)$ defining the semi-implicit `EK1` ODE
filter. -/
noncomputable def ek1Jacobian (f : (ι → ℝ) → ℝ → (ι → ℝ)) (y : ι → ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun x ↦ f x t i) y (Pi.single j 1)

/-- Definitional unfolding of `ek1Jacobian`. -/
theorem ek1Jacobian_def (f : (ι → ℝ) → ℝ → (ι → ℝ)) (y : ι → ℝ) (t : ℝ) :
    ek1Jacobian f y t = Matrix.of fun i j ↦ fderiv ℝ (fun x ↦ f x t i) y (Pi.single j 1) := rfl

@[simp, grind =]
theorem ek1Jacobian_apply (f : (ι → ℝ) → ℝ → (ι → ℝ)) (y : ι → ℝ) (t : ℝ) (i j : ι) :
    ek1Jacobian f y t i j = fderiv ℝ (fun x ↦ f x t i) y (Pi.single j 1) := rfl

/-- Diagonal Jacobian approximation $\mathrm{diag}(\partial_y f(y, t))$ defining the `DiagonalEK1`
ODE filter. -/
noncomputable def diagEk1Jacobian (f : (ι → ℝ) → ℝ → (ι → ℝ)) (y : ι → ℝ) (t : ℝ) :
    Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ ek1Jacobian f y t i i

/-- Definitional unfolding of `diagEk1Jacobian`. -/
theorem diagEk1Jacobian_def (f : (ι → ℝ) → ℝ → (ι → ℝ)) (y : ι → ℝ) (t : ℝ) :
    diagEk1Jacobian f y t = Matrix.diagonal fun i ↦ ek1Jacobian f y t i i := rfl

@[simp, grind =]
theorem diagEk1Jacobian_apply (f : (ι → ℝ) → ℝ → (ι → ℝ)) (y : ι → ℝ) (t : ℝ) (i j : ι) :
    diagEk1Jacobian f y t i j = if i = j then ek1Jacobian f y t i i else 0 := by
  simp [diagEk1Jacobian, Matrix.diagonal_apply]

end DecidableLinearization

section FintypeLinearization

variable [Fintype ι] [DecidableEq ι]

/-- Linearized EKF observation matrix $H_n = E_1 - F_y E_0$ associated with approximate Jacobian
`Fy`. -/
def ekfObsMatrix {q : ℕ} (hq : 1 ≤ q) (Fy : Matrix ι ι ℝ) : Matrix ι (Fin (q + 1) × ι) ℝ :=
  selectMatrix q ⟨1, Nat.lt_succ_of_le hq⟩ - Fy * selectMatrix q 0

/-- Definitional unfolding of `ekfObsMatrix`. -/
theorem ekfObsMatrix_def {q : ℕ} (hq : 1 ≤ q) (Fy : Matrix ι ι ℝ) :
    ekfObsMatrix hq Fy = selectMatrix q ⟨1, Nat.lt_succ_of_le hq⟩ - Fy * selectMatrix q 0 := rfl

@[simp, grind =]
theorem ekfObsMatrix_mulVec {q : ℕ} (hq : 1 ≤ q) (Fy : Matrix ι ι ℝ) (Y : Fin (q + 1) × ι → ℝ) :
    ekfObsMatrix hq Fy *ᵥ Y =
      NumericalAnalysis.extractBlockVec Y ⟨1, Nat.lt_succ_of_le hq⟩ -
        Fy *ᵥ NumericalAnalysis.extractBlockVec Y 0 := by
  rw [ekfObsMatrix_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, selectMatrix_mulVec,
    selectMatrix_mulVec]

/-- Linearized EKF observation offset $b_n = F_y E_0 \mu_n^- - f(E_0 \mu_n^-, t_n)$. -/
def ekfObsOffset {q : ℕ} (f : (ι → ℝ) → ℝ → (ι → ℝ)) (Fy : Matrix ι ι ℝ)
    (μPred : Fin (q + 1) × ι → ℝ) (t : ℝ) : ι → ℝ :=
  Fy *ᵥ (selectMatrix q 0 *ᵥ μPred) - f (selectMatrix q 0 *ᵥ μPred) t

/-- Definitional unfolding of `ekfObsOffset`. -/
theorem ekfObsOffset_def {q : ℕ} (f : (ι → ℝ) → ℝ → (ι → ℝ)) (Fy : Matrix ι ι ℝ)
    (μPred : Fin (q + 1) × ι → ℝ) (t : ℝ) :
    ekfObsOffset f Fy μPred t =
      Fy *ᵥ (selectMatrix q 0 *ᵥ μPred) - f (selectMatrix q 0 *ᵥ μPred) t := rfl

@[simp, grind =]
theorem ekfObsOffset_apply {q : ℕ} (f : (ι → ℝ) → ℝ → (ι → ℝ)) (Fy : Matrix ι ι ℝ)
    (μPred : Fin (q + 1) × ι → ℝ) (t : ℝ) (i : ι) :
    ekfObsOffset f Fy μPred t i =
      (Fy *ᵥ NumericalAnalysis.extractBlockVec μPred 0) i -
        f (NumericalAnalysis.extractBlockVec μPred 0) t i := by
  simp [ekfObsOffset]

/-- For every approximate Jacobian `Fy`, the affine observation model $H_n Y + b_n$ agrees
identically with the exact nonlinear information operator $\mathcal{I}(Y, t)$ at the expansion
point $Y = \mu_{\mathrm{pred}}$. -/
theorem ekfObsMatrix_mulVec_add_ekfObsOffset {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (Fy : Matrix ι ι ℝ) (μPred : Fin (q + 1) × ι → ℝ) (t : ℝ) :
    ekfObsMatrix hq Fy *ᵥ μPred + ekfObsOffset f Fy μPred t =
      infoOperatorState hq f μPred t := by
  ext i
  simp only [Pi.add_apply, ekfObsMatrix_mulVec, Pi.sub_apply, ekfObsOffset_apply,
    infoOperatorState_apply, NumericalAnalysis.extractBlockVec_apply]
  ring

/-- Action of the `EK0` observation matrix $E_1 - 0 \cdot E_0 = E_1$. -/
@[simp]
theorem ekfObsMatrix_ek0Jacobian {q : ℕ} (hq : 1 ≤ q) :
    ekfObsMatrix hq (ek0Jacobian (ι := ι)) = selectMatrix q ⟨1, Nat.lt_succ_of_le hq⟩ := by
  simp [ekfObsMatrix_def, ek0Jacobian_def]

/-- Action of `ek1Jacobian f y t` on a perturbation vector `v : ι → ℝ` equals the Fréchet
derivative `fderiv ℝ (fun x ↦ f x t) y v` whenever `x ↦ f x t` is differentiable at `y`. -/
theorem ek1Jacobian_mulVec {f : (ι → ℝ) → ℝ → (ι → ℝ)} {y : ι → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun x ↦ f x t) y) (v : ι → ℝ) :
    ek1Jacobian f y t *ᵥ v = fderiv ℝ (fun x ↦ f x t) y v := by
  have hpi : fderiv ℝ (fun x ↦ f x t) y =
      ContinuousLinearMap.pi fun i ↦ fderiv ℝ (fun x ↦ f x t i) y :=
    fderiv_pi fun i ↦ (differentiableAt_pi.mp hf) i
  ext i
  rw [hpi, ContinuousLinearMap.pi_apply]
  let L : (ι → ℝ) →L[ℝ] ℝ := fderiv ℝ (fun x ↦ f x t i) y
  have hv : v = ∑ j : ι, v j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
  calc (ek1Jacobian f y t *ᵥ v) i
      = ∑ j : ι, L (Pi.single j 1) * v j := by
        simp [Matrix.mulVec, dotProduct, ek1Jacobian_apply, L]
    _ = L (∑ j : ι, v j • Pi.single j (1 : ℝ)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [L.map_smul, smul_eq_mul, mul_comm]
    _ = L v := by rw [← hv]

/-- **Exact First-Order Taylor Match of `EK1`**: when $x \mapsto f(x, t)$ is differentiable at
$E_0 \mu_{\mathrm{pred}}$, both the `EK1` affine model
$Y \mapsto H_{\mathrm{EK1}} Y + b_{\mathrm{EK1}}$ and the nonlinear information operator
$Y \mapsto \mathcal{I}(Y, t)$ share the exact same value and Fréchet derivative at
$\mu_{\mathrm{pred}}$. -/
theorem hasFDerivAt_ek1Linearization_eq_infoOperatorState {q : ℕ} (hq : 1 ≤ q)
    {f : (ι → ℝ) → ℝ → (ι → ℝ)} {μPred : Fin (q + 1) × ι → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun x ↦ f x t) (selectMatrix q 0 *ᵥ μPred)) :
    let J := ek1Jacobian f (selectMatrix q 0 *ᵥ μPred) t
    let L := (Matrix.mulVecLin (ekfObsMatrix hq J)).toContinuousLinearMap
    (ekfObsMatrix hq J *ᵥ μPred + ekfObsOffset f J μPred t = infoOperatorState hq f μPred t) ∧
      HasFDerivAt (fun Y ↦ ekfObsMatrix hq J *ᵥ Y + ekfObsOffset f J μPred t) L μPred ∧
      HasFDerivAt (fun Y ↦ infoOperatorState hq f Y t) L μPred := by
  intro J L
  refine ⟨ekfObsMatrix_mulVec_add_ekfObsOffset hq f J μPred t,
    (L.hasFDerivAt (x := μPred)).add_const (ekfObsOffset f J μPred t), ?_⟩
  let E₁ :=
    (Matrix.mulVecLin (selectMatrix (ι := ι) q ⟨1, Nat.lt_succ_of_le hq⟩)).toContinuousLinearMap
  let E₀ := (Matrix.mulVecLin (selectMatrix (ι := ι) q 0)).toContinuousLinearMap
  have hcomp : HasFDerivAt (fun Y ↦ f (selectMatrix q 0 *ᵥ Y) t)
      ((fderiv ℝ (fun x ↦ f x t) (selectMatrix q 0 *ᵥ μPred)).comp E₀) μPred :=
    hf.hasFDerivAt.comp μPred E₀.hasFDerivAt
  have hsub : HasFDerivAt (fun Y ↦ infoOperatorState hq f Y t)
      (E₁ - (fderiv ℝ (fun x ↦ f x t) (selectMatrix q 0 *ᵥ μPred)).comp E₀) μPred :=
    (E₁.hasFDerivAt (x := μPred)).sub hcomp
  refine hsub.congr_fderiv ?_
  ext dY i
  change (selectMatrix q ⟨1, Nat.lt_succ_of_le hq⟩ *ᵥ dY -
      fderiv ℝ (fun x ↦ f x t) (selectMatrix q 0 *ᵥ μPred) (selectMatrix q 0 *ᵥ dY)) i =
    (ekfObsMatrix hq J *ᵥ dY) i
  rw [← ek1Jacobian_mulVec hf, ekfObsMatrix_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]

/-- Equality of `fderiv` between the `EK1` affine linearization and `infoOperatorState` at
`μPred`. -/
theorem fderiv_ek1Linearization_eq_infoOperatorState {q : ℕ} (hq : 1 ≤ q)
    {f : (ι → ℝ) → ℝ → (ι → ℝ)} {μPred : Fin (q + 1) × ι → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun x ↦ f x t) (selectMatrix q 0 *ᵥ μPred)) :
    let J := ek1Jacobian f (selectMatrix q 0 *ᵥ μPred) t
    fderiv ℝ (fun Y ↦ ekfObsMatrix hq J *ᵥ Y + ekfObsOffset f J μPred t) μPred =
      fderiv ℝ (fun Y ↦ infoOperatorState hq f Y t) μPred := by
  obtain ⟨_, h₁, h₂⟩ := hasFDerivAt_ek1Linearization_eq_infoOperatorState hq hf
  exact h₁.fderiv.trans h₂.fderiv.symm

end FintypeLinearization

end EKFLinearization

/-! ### 6. Noiseless EKF Correction Step and Covariance Algebra -/

section EKFCorrection

variable {σ ι : Type*} [Fintype σ]

/-- Noiseless EKF innovation covariance $S_n = H_n P_{\mathrm{pred}} H_n^\top$. -/
def ekfInnovCov (H : Matrix ι σ ℝ) (Ppred : Matrix σ σ ℝ) : Matrix ι ι ℝ := H * Ppred * Hᵀ

/-- Definitional unfolding of `ekfInnovCov`. -/
theorem ekfInnovCov_def (H : Matrix ι σ ℝ) (Ppred : Matrix σ σ ℝ) :
    ekfInnovCov H Ppred = H * Ppred * Hᵀ := rfl

@[simp, grind =]
theorem ekfInnovCov_apply (H : Matrix ι σ ℝ) (Ppred : Matrix σ σ ℝ) (i j : ι) :
    ekfInnovCov H Ppred i j = (H * Ppred * Hᵀ) i j := rfl

/-- Bridge from `ekfInnovCov` to `ProbabilityTheory.kalmanInnovCov` with zero measurement noise. -/
theorem ekfInnovCov_eq_kalmanInnovCov (H : Matrix ι σ ℝ) (Ppred : Matrix σ σ ℝ) :
    ekfInnovCov H Ppred = ProbabilityTheory.kalmanInnovCov H 0 Ppred := by
  rw [ekfInnovCov_def, ProbabilityTheory.kalmanInnovCov_def, add_zero]

section Gain

variable [Fintype ι] [DecidableEq ι]

/-- Noiseless EKF Kalman gain $K_n = P_{\mathrm{pred}} H_n^\top S_n^{-1}$. -/
noncomputable def ekfGain (H : Matrix ι σ ℝ) (Ppred : Matrix σ σ ℝ) : Matrix σ ι ℝ :=
  Ppred * Hᵀ * (ekfInnovCov H Ppred)⁻¹

/-- Definitional unfolding of `ekfGain`. -/
theorem ekfGain_def (H : Matrix ι σ ℝ) (Ppred : Matrix σ σ ℝ) :
    ekfGain H Ppred = Ppred * Hᵀ * (ekfInnovCov H Ppred)⁻¹ := rfl

@[simp, grind =]
theorem ekfGain_apply (H : Matrix ι σ ℝ) (Ppred : Matrix σ σ ℝ) (x : σ) (j : ι) :
    ekfGain H Ppred x j = (Ppred * Hᵀ * (ekfInnovCov H Ppred)⁻¹) x j := rfl

/-- Bridge from `ekfGain` to `ProbabilityTheory.kalmanFilterGain` with zero measurement noise. -/
theorem ekfGain_eq_kalmanFilterGain (H : Matrix ι σ ℝ) (Ppred : Matrix σ σ ℝ) :
    ekfGain H Ppred = ProbabilityTheory.kalmanFilterGain H 0 Ppred := by
  rw [ekfGain_def, ProbabilityTheory.kalmanFilterGain_eq_mul_inv_kalmanInnovCov,
    ekfInnovCov_eq_kalmanInnovCov]

/-- Noiseless EKF posterior mean update
$\mu_n = \mu_n^- - K_n (E_1 \mu_n^- - f(E_0 \mu_n^-, t_n))$ on jet state vectors. -/
noncomputable def ekfCorrectMean {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (H : Matrix ι (Fin (q + 1) × ι) ℝ) (μPred : Fin (q + 1) × ι → ℝ)
    (Ppred : Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) (t : ℝ) : Fin (q + 1) × ι → ℝ :=
  μPred - ekfGain H Ppred *ᵥ infoOperatorState hq f μPred t

/-- Definitional unfolding of `ekfCorrectMean`. -/
theorem ekfCorrectMean_def {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (H : Matrix ι (Fin (q + 1) × ι) ℝ) (μPred : Fin (q + 1) × ι → ℝ)
    (Ppred : Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) (t : ℝ) :
    ekfCorrectMean hq f H μPred Ppred t =
      μPred - ekfGain H Ppred *ᵥ infoOperatorState hq f μPred t := rfl

@[simp, grind =]
theorem ekfCorrectMean_apply {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (H : Matrix ι (Fin (q + 1) × ι) ℝ) (μPred : Fin (q + 1) × ι → ℝ)
    (Ppred : Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) (t : ℝ) (x : Fin (q + 1) × ι) :
    ekfCorrectMean hq f H μPred Ppred t x =
      μPred x - (ekfGain H Ppred *ᵥ infoOperatorState hq f μPred t) x := rfl

section CorrectCov

variable [DecidableEq σ]

/-- Noiseless EKF posterior covariance $P = (I - K_n H_n) P_{\mathrm{pred}}$. -/
noncomputable def ekfCorrectCov (H : Matrix ι σ ℝ) (Ppred : Matrix σ σ ℝ) : Matrix σ σ ℝ :=
  (1 - ekfGain H Ppred * H) * Ppred

/-- Definitional unfolding of `ekfCorrectCov`. -/
theorem ekfCorrectCov_def (H : Matrix ι σ ℝ) (Ppred : Matrix σ σ ℝ) :
    ekfCorrectCov H Ppred = (1 - ekfGain H Ppred * H) * Ppred := rfl

@[simp, grind =]
theorem ekfCorrectCov_apply (H : Matrix ι σ ℝ) (Ppred : Matrix σ σ ℝ) (x y : σ) :
    ekfCorrectCov H Ppred x y = (((1 : Matrix σ σ ℝ) - ekfGain H Ppred * H) * Ppred) x y := rfl

/-- Bridge from `ekfCorrectCov` to `ProbabilityTheory.kalmanMeasUpdateCov` with zero measurement
noise. -/
theorem ekfCorrectCov_eq_kalmanMeasUpdateCov (H : Matrix ι σ ℝ) (Ppred : Matrix σ σ ℝ) :
    ekfCorrectCov H Ppred = ProbabilityTheory.kalmanMeasUpdateCov H 0 Ppred := by
  rw [ekfCorrectCov_def, ProbabilityTheory.kalmanMeasUpdateCov_def, ekfGain_eq_kalmanFilterGain]

/-- **Noiseless Observation Annihilation**: whenever the innovation covariance
`ekfInnovCov H Ppred` is invertible, the updated covariance lies in the kernel of `H`:
$H P = 0$. -/
theorem obs_mul_ekfCorrectCov_eq_zero {H : Matrix ι σ ℝ} {Ppred : Matrix σ σ ℝ}
    (hS : IsUnit (ekfInnovCov H Ppred)) :
    H * ekfCorrectCov H Ppred = 0 := by
  have hinv : ekfInnovCov H Ppred * (ekfInnovCov H Ppred)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((ekfInnovCov H Ppred).isUnit_iff_isUnit_det.mp hS)
  calc H * ekfCorrectCov H Ppred
      = H * Ppred - (ekfInnovCov H Ppred * (ekfInnovCov H Ppred)⁻¹) * (H * Ppred) := by
        simp only [ekfCorrectCov_def, ekfGain_def, ekfInnovCov_def, Matrix.sub_mul, Matrix.one_mul,
          Matrix.mul_sub, Matrix.mul_assoc]
    _ = 0 := by rw [hinv, Matrix.one_mul, sub_self]

/-- Symmetric quadratic form $P = P_{\mathrm{pred}} - K_n S_n K_n^\top$ of the EKF covariance
update when $P_{\mathrm{pred}}$ is symmetric and $S_n$ is invertible. -/
theorem ekfCorrectCov_eq_sub_quad {H : Matrix ι σ ℝ} {Ppred : Matrix σ σ ℝ}
    (hSymm : Ppred.IsSymm) (hS : IsUnit (ekfInnovCov H Ppred)) :
    ekfCorrectCov H Ppred =
      Ppred - ekfGain H Ppred * ekfInnovCov H Ppred * (ekfGain H Ppred)ᵀ := by
  have hS' : IsUnit (ProbabilityTheory.kalmanInnovCov H 0 Ppred) :=
    ekfInnovCov_eq_kalmanInnovCov H Ppred ▸ hS
  have hSKT := ProbabilityTheory.kalmanInnovCov_mul_transpose_kalmanFilterGain H hSymm
    Matrix.isSymm_zero hS'
  rw [ekfCorrectCov_eq_kalmanMeasUpdateCov, ProbabilityTheory.kalmanMeasUpdateCov_eq_sub,
    ekfGain_eq_kalmanFilterGain, ekfInnovCov_eq_kalmanInnovCov,
    Matrix.mul_assoc (ProbabilityTheory.kalmanFilterGain H 0 Ppred) H Ppred, ← hSKT,
    Matrix.mul_assoc]

/-- Stabilized Joseph form $P = (I - K_n H_n) P_{\mathrm{pred}} (I - K_n H_n)^\top$ of the
noiseless EKF covariance update when $P_{\mathrm{pred}}$ is symmetric and $S_n$ is invertible. -/
theorem ekfCorrectCov_eq_joseph {H : Matrix ι σ ℝ} {Ppred : Matrix σ σ ℝ}
    (hSymm : Ppred.IsSymm) (hS : IsUnit (ekfInnovCov H Ppred)) :
    ekfCorrectCov H Ppred =
      (1 - ekfGain H Ppred * H) * Ppred * (1 - ekfGain H Ppred * H)ᵀ := by
  have hS' : IsUnit (ProbabilityTheory.kalmanInnovCov H 0 Ppred) :=
    ekfInnovCov_eq_kalmanInnovCov H Ppred ▸ hS
  have hj := ProbabilityTheory.joseph_completion_of_squares_of_isUnit H hSymm Matrix.isSymm_zero
    hS' (ProbabilityTheory.kalmanFilterGain H 0 Ppred)
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, sub_self] at hj
  rw [ekfCorrectCov_eq_kalmanMeasUpdateCov, ekfGain_eq_kalmanFilterGain, ← hj]

/-- Symmetry preservation of `ekfCorrectCov` under symmetry of `Ppred` and invertibility of
`ekfInnovCov H Ppred`. -/
theorem isSymm_ekfCorrectCov {H : Matrix ι σ ℝ} {Ppred : Matrix σ σ ℝ}
    (hSymm : Ppred.IsSymm) (hS : IsUnit (ekfInnovCov H Ppred)) :
    (ekfCorrectCov H Ppred).IsSymm := by
  rw [ekfCorrectCov_eq_joseph hSymm hS, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hSymm.eq, Matrix.mul_assoc]

/-- Right-annihilation $P H^\top = 0$ when $P_{\mathrm{pred}}$ is symmetric and $S_n$ is
invertible. -/
theorem ekfCorrectCov_mul_transpose_obs_eq_zero {H : Matrix ι σ ℝ} {Ppred : Matrix σ σ ℝ}
    (hSymm : Ppred.IsSymm) (hS : IsUnit (ekfInnovCov H Ppred)) :
    ekfCorrectCov H Ppred * Hᵀ = 0 := by
  simpa only [Matrix.transpose_mul, (isSymm_ekfCorrectCov hSymm hS).eq, Matrix.transpose_zero]
    using congr_arg Matrix.transpose (obs_mul_ekfCorrectCov_eq_zero hS)

/-- Positive semidefiniteness preservation of `ekfCorrectCov` when $P_{\mathrm{pred}} \succeq 0$ and
$S_n$ is invertible. -/
theorem posSemidef_ekfCorrectCov {H : Matrix ι σ ℝ} {Ppred : Matrix σ σ ℝ}
    (hPSD : Ppred.PosSemidef) (hS : IsUnit (ekfInnovCov H Ppred)) :
    (ekfCorrectCov H Ppred).PosSemidef := by
  rw [ekfCorrectCov_eq_joseph hPSD.isHermitian.isSymm hS]
  exact hPSD.mul_mul_conjTranspose_same (1 - ekfGain H Ppred * H)

end CorrectCov

end Gain

end EKFCorrection

/-! ### 7. Multi-Step EKF Recursion and Rauch–Tung–Striebel Backward Smoother -/

section MultiStepAndSmoother

section EKFRecursion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Combined single-step EKF transition (predict, linearize via `jac`, and correct) advancing the
Gaussian state moments $(\mu_n, P_n)$ to time `tNext`. -/
noncomputable def ekfStep {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (Φ Q : Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) (κ : ℝ)
    (jac : (ι → ℝ) → ℝ → Matrix ι ι ℝ) (tNext : ℝ)
    (state : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ :=
  let μPred := ekfPredictMean Φ state.1
  let Ppred := ekfPredictCov Φ Q κ state.2
  let H := ekfObsMatrix hq (jac (selectMatrix q 0 *ᵥ μPred) tNext)
  (ekfCorrectMean hq f H μPred Ppred tNext, ekfCorrectCov H Ppred)

/-- Definitional unfolding of `ekfStep`. -/
theorem ekfStep_def {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (Φ Q : Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) (κ : ℝ)
    (jac : (ι → ℝ) → ℝ → Matrix ι ι ℝ) (tNext : ℝ)
    (state : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    ekfStep hq f Φ Q κ jac tNext state =
      let μPred := ekfPredictMean Φ state.1
      let Ppred := ekfPredictCov Φ Q κ state.2
      let H := ekfObsMatrix hq (jac (selectMatrix q 0 *ᵥ μPred) tNext)
      (ekfCorrectMean hq f H μPred Ppred tNext, ekfCorrectCov H Ppred) := rfl

/-- Sequential forward EKF pass over a discrete time grid `t : ℕ → ℝ` starting from initial state
estimate `init = (μ₀, P₀)` with step transition matrices `ΦSeq` and `QSeq`. -/
noncomputable def ekfFilterRun {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (ΦSeq QSeq : ℕ → Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) (κ : ℝ)
    (jac : (ι → ℝ) → ℝ → Matrix ι ι ℝ) (t : ℕ → ℝ)
    (init : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    ℕ → (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ
  | 0 => init
  | n + 1 =>
      ekfStep hq f (ΦSeq n) (QSeq n) κ jac (t (n + 1))
        (ekfFilterRun hq f ΦSeq QSeq κ jac t init n)

/-- Recursor characterization of `ekfFilterRun`. -/
theorem ekfFilterRun_def {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (ΦSeq QSeq : ℕ → Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) (κ : ℝ)
    (jac : (ι → ℝ) → ℝ → Matrix ι ι ℝ) (t : ℕ → ℝ)
    (init : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    ekfFilterRun hq f ΦSeq QSeq κ jac t init =
      Nat.rec init fun n st ↦ ekfStep hq f (ΦSeq n) (QSeq n) κ jac (t (n + 1)) st := by
  funext n; induction n with
  | zero => rfl
  | succ n ih => simp [ekfFilterRun, ih]

@[simp, grind =]
theorem ekfFilterRun_zero {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (ΦSeq QSeq : ℕ → Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) (κ : ℝ)
    (jac : (ι → ℝ) → ℝ → Matrix ι ι ℝ) (t : ℕ → ℝ)
    (init : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    ekfFilterRun hq f ΦSeq QSeq κ jac t init 0 = init := rfl

@[simp, grind =]
theorem ekfFilterRun_succ {q : ℕ} (hq : 1 ≤ q) (f : (ι → ℝ) → ℝ → (ι → ℝ))
    (ΦSeq QSeq : ℕ → Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) (κ : ℝ)
    (jac : (ι → ℝ) → ℝ → Matrix ι ι ℝ) (t : ℕ → ℝ)
    (init : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) (n : ℕ) :
    ekfFilterRun hq f ΦSeq QSeq κ jac t init (n + 1) =
      ekfStep hq f (ΦSeq n) (QSeq n) κ jac (t (n + 1))
        (ekfFilterRun hq f ΦSeq QSeq κ jac t init n) := rfl

end EKFRecursion

section RTSStepOperators

variable {σ : Type*} [Fintype σ]

/-- Rauch–Tung–Striebel smoothed mean update
$\mu_n^S = \mu_n + G_n (\mu_{n+1}^S - \mu_{n+1}^-)$. -/
def rtsSmoothMean (μFilt : σ → ℝ) (G : Matrix σ σ ℝ) (μNextPred μNextSmooth : σ → ℝ) : σ → ℝ :=
  μFilt + G *ᵥ (μNextSmooth - μNextPred)

/-- Definitional unfolding of `rtsSmoothMean`. -/
theorem rtsSmoothMean_def (μFilt : σ → ℝ) (G : Matrix σ σ ℝ) (μNextPred μNextSmooth : σ → ℝ) :
    rtsSmoothMean μFilt G μNextPred μNextSmooth = μFilt + G *ᵥ (μNextSmooth - μNextPred) := rfl

@[simp, grind =]
theorem rtsSmoothMean_apply (μFilt : σ → ℝ) (G : Matrix σ σ ℝ) (μNextPred μNextSmooth : σ → ℝ)
    (i : σ) :
    rtsSmoothMean μFilt G μNextPred μNextSmooth i =
      μFilt i + (G *ᵥ (μNextSmooth - μNextPred)) i := rfl

/-- **RTS Mean Fixed-Point Lemma**: whenever the smoothed mean at step $n + 1$ coincides with the
predicted mean $\mu_{n+1}^-$, the RTS backward update leaves the filtered mean $\mu_n$ unchanged. -/
theorem rtsSmoothMean_eq_of_eq {μFilt : σ → ℝ} {G : Matrix σ σ ℝ} {μNextPred μNextSmooth : σ → ℝ}
    (h : μNextSmooth = μNextPred) :
    rtsSmoothMean μFilt G μNextPred μNextSmooth = μFilt := by
  rw [rtsSmoothMean_def, h, sub_self, Matrix.mulVec_zero, add_zero]

@[simp]
theorem rtsSmoothMean_self (μFilt : σ → ℝ) (G : Matrix σ σ ℝ) (μNextPred : σ → ℝ) :
    rtsSmoothMean μFilt G μNextPred μNextPred = μFilt :=
  rtsSmoothMean_eq_of_eq rfl

/-- Rauch–Tung–Striebel smoothed covariance update
$P_n^S = P_n + G_n (P_{n+1}^S - P_{n+1}^-) G_n^\top$. -/
def rtsSmoothCov (Pfilt G PnextPred PnextSmooth : Matrix σ σ ℝ) : Matrix σ σ ℝ :=
  Pfilt + G * (PnextSmooth - PnextPred) * Gᵀ

/-- Definitional unfolding of `rtsSmoothCov`. -/
theorem rtsSmoothCov_def (Pfilt G PnextPred PnextSmooth : Matrix σ σ ℝ) :
    rtsSmoothCov Pfilt G PnextPred PnextSmooth = Pfilt + G * (PnextSmooth - PnextPred) * Gᵀ := rfl

@[simp, grind =]
theorem rtsSmoothCov_apply (Pfilt G PnextPred PnextSmooth : Matrix σ σ ℝ) (i j : σ) :
    rtsSmoothCov Pfilt G PnextPred PnextSmooth i j =
      (Pfilt + G * (PnextSmooth - PnextPred) * Gᵀ) i j := rfl

/-- Symmetry preservation of `rtsSmoothCov` when `Pfilt`, `PnextPred`, and `PnextSmooth` are
symmetric. -/
theorem isSymm_rtsSmoothCov {Pfilt : Matrix σ σ ℝ} (G : Matrix σ σ ℝ)
    {PnextPred PnextSmooth : Matrix σ σ ℝ} (hFilt : Pfilt.IsSymm) (hPred : PnextPred.IsSymm)
    (hSmooth : PnextSmooth.IsSymm) :
    (rtsSmoothCov Pfilt G PnextPred PnextSmooth).IsSymm := by
  rw [rtsSmoothCov_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sub, hFilt.eq, hSmooth.eq,
    hPred.eq, Matrix.mul_assoc]

@[simp]
theorem rtsSmoothCov_self (Pfilt G PnextPred : Matrix σ σ ℝ) :
    rtsSmoothCov Pfilt G PnextPred PnextPred = Pfilt := by
  rw [rtsSmoothCov_def, sub_self, Matrix.mul_zero, Matrix.zero_mul, add_zero]

section RTSGainAndRun

variable [DecidableEq σ]

/-- Rauch–Tung–Striebel backward smoothing gain
$G_n = P_n \Phi_n^\top (P_{n+1}^-)^{-1}$. -/
noncomputable def rtsGain (Φ Pfilt PpredNext : Matrix σ σ ℝ) : Matrix σ σ ℝ :=
  Pfilt * Φᵀ * PpredNext⁻¹

/-- Definitional unfolding of `rtsGain`. -/
theorem rtsGain_def (Φ Pfilt PpredNext : Matrix σ σ ℝ) :
    rtsGain Φ Pfilt PpredNext = Pfilt * Φᵀ * PpredNext⁻¹ := rfl

@[simp, grind =]
theorem rtsGain_apply (Φ Pfilt PpredNext : Matrix σ σ ℝ) (i j : σ) :
    rtsGain Φ Pfilt PpredNext i j = (Pfilt * Φᵀ * PpredNext⁻¹) i j := rfl

/-- Finite-horizon Rauch–Tung–Striebel backward smoothing recursion over steps $0 \le n \le N$,
initialized at $(\mu_N^S, P_N^S) = (\mu_N, P_N)$ and recursing backwards to $n = 0$. -/
noncomputable def rtsSmoothRun (ΦSeq QSeq : ℕ → Matrix σ σ ℝ) (κ : ℝ)
    (filt : ℕ → (σ → ℝ) × Matrix σ σ ℝ) (N n : ℕ) : (σ → ℝ) × Matrix σ σ ℝ :=
  if n ≤ N then
    Nat.rec (filt N)
      (fun k nextSmooth ↦
        let m := N - (k + 1)
        let μPredNext := ekfPredictMean (ΦSeq m) (filt m).1
        let PpredNext := ekfPredictCov (ΦSeq m) (QSeq m) κ (filt m).2
        let G := rtsGain (ΦSeq m) (filt m).2 PpredNext
        (rtsSmoothMean (filt m).1 G μPredNext nextSmooth.1,
         rtsSmoothCov (filt m).2 G PpredNext nextSmooth.2))
      (N - n)
  else filt n

/-- Terminal condition $(\mu_N^S, P_N^S) = (\mu_N, P_N)$ of `rtsSmoothRun`. -/
@[simp, grind =]
theorem rtsSmoothRun_terminal (ΦSeq QSeq : ℕ → Matrix σ σ ℝ) (κ : ℝ)
    (filt : ℕ → (σ → ℝ) × Matrix σ σ ℝ) (N : ℕ) :
    rtsSmoothRun ΦSeq QSeq κ filt N N = filt N := by simp [rtsSmoothRun]

/-- Backward one-step recursion equation of `rtsSmoothRun` for every $n < N$. -/
theorem rtsSmoothRun_of_lt (ΦSeq QSeq : ℕ → Matrix σ σ ℝ) (κ : ℝ)
    (filt : ℕ → (σ → ℝ) × Matrix σ σ ℝ) {N n : ℕ} (hn : n < N) :
    rtsSmoothRun ΦSeq QSeq κ filt N n =
      let nextSmooth := rtsSmoothRun ΦSeq QSeq κ filt N (n + 1)
      let μPredNext := ekfPredictMean (ΦSeq n) (filt n).1
      let PpredNext := ekfPredictCov (ΦSeq n) (QSeq n) κ (filt n).2
      let G := rtsGain (ΦSeq n) (filt n).2 PpredNext
      (rtsSmoothMean (filt n).1 G μPredNext nextSmooth.1,
       rtsSmoothCov (filt n).2 G PpredNext nextSmooth.2) := by
  have hle : n ≤ N := hn.le
  have hle1 : n + 1 ≤ N := hn
  have hsub : N - n = (N - (n + 1)) + 1 := by omega
  have hidx : N - ((N - (n + 1)) + 1) = n := by omega
  simp only [rtsSmoothRun, ite_eq_left hle, ite_eq_left hle1, hsub, hidx]

/-- **Multi-Step RTS Mean Invariance**: if at every step $k < N$ the filtered mean
`(filt (k + 1)).1` already equals `ekfPredictMean (ΦSeq k) (filt k).1` (zero EKF innovation), then
for all $n \le N$ the RTS smoothed mean equals the filtered mean `(filt n).1`. -/
theorem rtsSmoothRun_fst_eq_of_predict_eq (ΦSeq QSeq : ℕ → Matrix σ σ ℝ) (κ : ℝ)
    (filt : ℕ → (σ → ℝ) × Matrix σ σ ℝ) {N : ℕ}
    (hpred : ∀ k < N, (filt (k + 1)).1 = ekfPredictMean (ΦSeq k) (filt k).1)
    {n : ℕ} (hn : n ≤ N) :
    (rtsSmoothRun ΦSeq QSeq κ filt N n).1 = (filt n).1 := by
  suffices hstep : ∀ k ≤ N, (rtsSmoothRun ΦSeq QSeq κ filt N (N - k)).1 = (filt (N - k)).1 by
    simpa only [Nat.sub_sub_self hn] using hstep (N - n) (Nat.sub_le N n)
  intro k hk
  induction k with
  | zero => simp [rtsSmoothRun]
  | succ k ih =>
    have hlt : N - (k + 1) < N := by omega
    have hnext : N - (k + 1) + 1 = N - k := by omega
    have hpred' : (filt (N - k)).1 = ekfPredictMean (ΦSeq (N - (k + 1))) (filt (N - (k + 1))).1 :=
      hnext ▸ hpred (N - (k + 1)) hlt
    rw [rtsSmoothRun_of_lt ΦSeq QSeq κ filt hlt]
    dsimp only
    rw [hnext, ih (by omega)]
    exact rtsSmoothMean_eq_of_eq hpred'

/-- Symmetry preservation of the RTS smoothed covariance trajectory across the entire horizon
$0 \le n \le N$. -/
theorem isSymm_rtsSmoothRun_snd (ΦSeq QSeq : ℕ → Matrix σ σ ℝ) (κ : ℝ)
    (filt : ℕ → (σ → ℝ) × Matrix σ σ ℝ) {N : ℕ}
    (hQ : ∀ k < N, (QSeq k).IsSymm) (hFilt : ∀ k ≤ N, ((filt k).2).IsSymm)
    {n : ℕ} (hn : n ≤ N) :
    ((rtsSmoothRun ΦSeq QSeq κ filt N n).2).IsSymm := by
  suffices hstep : ∀ k ≤ N, ((rtsSmoothRun ΦSeq QSeq κ filt N (N - k)).2).IsSymm by
    simpa only [Nat.sub_sub_self hn] using hstep (N - n) (Nat.sub_le N n)
  intro k hk
  induction k with
  | zero => simpa [rtsSmoothRun] using hFilt N le_rfl
  | succ k ih =>
    have hlt : N - (k + 1) < N := by omega
    rw [rtsSmoothRun_of_lt ΦSeq QSeq κ filt hlt]
    exact isSymm_rtsSmoothCov _ (hFilt _ hlt.le)
      (isSymm_ekfPredictCov _ _ (hQ _ hlt) (hFilt _ hlt.le))
      (by simpa only [show N - (k + 1) + 1 = N - k by omega] using ih (by omega))

end RTSGainAndRun

end RTSStepOperators

end MultiStepAndSmoother

/-! ### 8. Rectangular Covariance Square-Roots -/

section CovarianceSquareRoots

/-- Matrix $S \in \mathbb{R}^{m \times n}$ is a covariance square-root of
$M \in \mathbb{R}^{m \times m}$ when $S S^\top = M$ (without requiring $S$ to be triangular or
square). -/
def IsCovSqrt {m n : Type*} [Fintype n] (M : Matrix m m ℝ) (S : Matrix m n ℝ) : Prop :=
  S * Sᵀ = M

/-- Definitional unfolding of `IsCovSqrt`. -/
theorem isCovSqrt_def {m n : Type*} [Fintype n] (M : Matrix m m ℝ) (S : Matrix m n ℝ) :
    IsCovSqrt M S = (S * Sᵀ = M) := rfl

@[simp, grind =]
theorem isCovSqrt_iff {m n : Type*} [Fintype n] (M : Matrix m m ℝ) (S : Matrix m n ℝ) :
    IsCovSqrt M S ↔ S * Sᵀ = M := Iff.rfl

/-- Every matrix admitting a covariance square-root is symmetric. -/
theorem IsCovSqrt.isSymm {m n : Type*} [Fintype n] {M : Matrix m m ℝ} {S : Matrix m n ℝ}
    (h : IsCovSqrt M S) : M.IsSymm := by
  rw [← h, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Every matrix admitting a covariance square-root is positive semidefinite. -/
theorem IsCovSqrt.posSemidef {m n : Type*} [Fintype n] {M : Matrix m m ℝ} {S : Matrix m n ℝ}
    (h : IsCovSqrt M S) : M.PosSemidef := by
  rw [← h]
  have hsymm : (S * Sᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm, fun x ↦ ?_⟩
  have hsq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (S * Sᵀ) i j * xj) =
      ∑ k : n, (∑ i ∈ x.support, x i * S i k) * (∑ j ∈ x.support, x j * S j k) := by
    calc (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (S * Sᵀ) i j * xj)
        = ∑ i ∈ x.support, ∑ j ∈ x.support, ∑ k : n, (x i * S i k) * (x j * S j k) := by
          simp only [Finsupp.sum, star_trivial, Matrix.mul_apply, Matrix.transpose_apply,
            Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ i ∈ x.support, ∑ k : n, ∑ j ∈ x.support, (x i * S i k) * (x j * S j k) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k : n, ∑ i ∈ x.support, ∑ j ∈ x.support, (x i * S i k) * (x j * S j k) :=
          Finset.sum_comm
      _ = ∑ k : n, (∑ i ∈ x.support, x i * S i k) * (∑ j ∈ x.support, x j * S j k) :=
          Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul_sum _ _ _ _).symm
  rw [hsq]
  exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _

/-- Nonnegative scalar scaling of a covariance square-root: if $S S^\top = M$ and $w \ge 0$, then
$\sqrt{w} S$ is a covariance square-root of $w M$. -/
theorem IsCovSqrt.smul {m n : Type*} [Fintype n] {M : Matrix m m ℝ} {S : Matrix m n ℝ}
    (h : IsCovSqrt M S) {w : ℝ} (hw : 0 ≤ w) :
    IsCovSqrt (w • M) (Real.sqrt w • S) := by
  rw [IsCovSqrt, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt hw, h]

/-- QR-factorization square-root propagation: if $X^\top X = I$ and $X R = S^\top$ for a stacked
factor $S$, then $R^\top$ is a covariance square-root of $S S^\top$. -/
theorem isCovSqrt_transpose_of_qr {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (S : Matrix m n ℝ) (X : Matrix n p ℝ) (R : Matrix p m ℝ)
    (hX : Xᵀ * X = 1) (hQR : X * R = Sᵀ) :
    IsCovSqrt (S * Sᵀ) Rᵀ := by
  calc Rᵀ * (Rᵀ)ᵀ
      = Rᵀ * (1 : Matrix p p ℝ) * R := by rw [Matrix.transpose_transpose, Matrix.mul_one]
    _ = (X * R)ᵀ * (X * R) := by rw [← hX, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = S * Sᵀ := by rw [hQR, Matrix.transpose_transpose]

/-- Non-degenerate intended-domain witness on `Fin 2 × Fin 2`: for the once-integrated Wiener
process ($q = 1$, $d = 2$) with positive step $h = 1$, the discretized transition matrix is
invertible, the process noise covariance is positive semidefinite, and the `EK0` innovation
covariance from positive definite prior covariance $I$ is invertible, so the updated EKF covariance
is positive semidefinite and annihilates `E₁`. -/
theorem exists_iwp_ekf_step_witness :
    let A := iwpDrift (ι := Fin 2) 1
    let B := iwpDiffusion (ι := Fin 2) 1
    let Φ := ltiTransition A 1
    let Q := ltiNoiseCov A B 1
    let Ppred := ekfPredictCov Φ Q 1 1
    let H := ekfObsMatrix (ι := Fin 2) le_rfl ek0Jacobian
    IsUnit Φ ∧ Q.PosSemidef ∧ IsUnit (ekfInnovCov H Ppred) ∧
      (ekfCorrectCov H Ppred).PosSemidef ∧ H * ekfCorrectCov H Ppred = 0 := by
  intro A B Φ Q Ppred H
  have hQ : Q.PosSemidef := posSemidef_ltiNoiseCov A B zero_le_one
  have hΦ : IsUnit Φ := isUnit_ltiTransition A 1
  have hPpred_pd : Ppred.PosDef := by
    have hΦ1 : (Φ * (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) * Φᵀ).PosDef := by
      have hdet : IsUnit Φ.det := (Matrix.isUnit_iff_isUnit_det Φ).mp hΦ
      have hHerm : (Φ * (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) * Φᵀ).IsHermitian :=
        Matrix.isHermitian_iff_isSymm.mpr <| by
          rw [Matrix.IsSymm, Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_transpose]
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
      have hne : Φᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
        have hinv := Matrix.nonsing_inv_mul Φᵀ (by simpa using hdet)
        have h1 := congr_arg (Φᵀ⁻¹ *ᵥ ·) h0
        rwa [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      have hpos := Matrix.PosDef.one.dotProduct_mulVec_pos hne
      have heq : star x ⬝ᵥ ((Φ * 1 * Φᵀ) *ᵥ x) =
          star (Φᵀ *ᵥ x) ⬝ᵥ ((1 : Matrix _ _ ℝ) *ᵥ (Φᵀ *ᵥ x)) := by
        simp only [star_trivial, Matrix.mul_one, Matrix.one_mulVec]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      rwa [heq]
    exact hΦ1.add_posSemidef (hQ.smul (by positivity))
  have hH : H = selectMatrix (ι := Fin 2) 1 1 := ekfObsMatrix_ek0Jacobian le_rfl
  have hS : IsUnit (ekfInnovCov H Ppred) := by
    have hHermS : (ekfInnovCov H Ppred).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr <| by
        rw [ekfInnovCov_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, hPpred_pd.isHermitian.isSymm.eq, Matrix.mul_assoc]
    refine (Matrix.PosDef.of_dotProduct_mulVec_pos hHermS fun v hv ↦ ?_).isUnit
    have hv' : Hᵀ *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
      have h1 := congr_arg (selectMatrix (ι := Fin 2) 1 1 *ᵥ ·) h0
      rwa [hH, Matrix.mulVec_mulVec, selectMatrix_mul_transpose, ite_eq_left rfl,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    have hpos := hPpred_pd.dotProduct_mulVec_pos hv'
    have heq : star v ⬝ᵥ (ekfInnovCov H Ppred *ᵥ v) = star (Hᵀ *ᵥ v) ⬝ᵥ (Ppred *ᵥ (Hᵀ *ᵥ v)) := by
      simp only [ekfInnovCov_def, star_trivial, Matrix.mul_assoc]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.mulVec_transpose]
    rwa [heq]
  exact ⟨hΦ, hQ, hS, posSemidef_ekfCorrectCov hPpred_pd.posSemidef hS,
    obs_mul_ekfCorrectCov_eq_zero hS⟩

end CovarianceSquareRoots

end Papers.arxiv_2305_14978
