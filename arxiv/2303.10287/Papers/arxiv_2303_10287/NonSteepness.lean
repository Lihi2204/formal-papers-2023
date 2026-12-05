module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Levine, Donald Richards, Jianxi Su,
   "Non-Steepness and Maximum Likelihood Estimation Properties of the Truncated Multivariate
   Normal Distributions", arXiv:2303.10287 (v3), https://arxiv.org/abs/2303.10287. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10287.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Matrix.PosDef

/-!
# Non-Steepness of the Truncated Multivariate Normal Exponential Family

Formalization of Section 3 and Section 7.2 of Levine, Richards, and Su (`arXiv:2303.10287v3`):
gradient
operators on $\mathbb{R}^d \times \mathcal{S}^{d \times d}$, integral formulas for
$\nabla_{\boldsymbol{\theta}} K_T$ and $\nabla_{\boldsymbol{\Theta}} K_T$ on $\mathcal{D}_d$
(denoted $\Omega_d$ in earlier versions), dominated-convergence limits along
$\boldsymbol{\Theta}_n \to \mathbf{0}$, and non-steepness of $\mathcal{P}_{\mathcal{D}}$ for
all $d \ge 1$.

## Main declarations

- `symBasisMat`, `symEntryPerturb`, `coe_symEntryPerturb`, `symEntryPerturb_eq_smul_symBasisMat`,
  `gradThetaCGF`, `gradMatCGF`, `frobNormSq`, `cgfGradNormSq`: symmetric matrix directional basis,
  entrywise symmetric coordinate perturbation, and CGF gradient norms (`Papers.arxiv_2303_10287`).
- `paramInterior`, `omegaFull_subset_paramInterior`, `IsSteepAt`, `IsSteepExpFamily`:
  parameter interior $\Omega = \mathrm{Int}(\mathcal{D})$ and steepness.
- `gradThetaCGF_apply_of_mem_omegaFull`, `gradMatCGF_apply_of_mem_omegaFull`,
  `gradMatCGF_eq_kronecker_partial`: differentiation under the integral sign on $\mathcal{D}_d$
  (denoted $\Omega_d$ in earlier versions) and the Kronecker-delta symmetric matrix gradient
  identity.
- `tendsto_gradThetaCGF_normSq`, `tendsto_inner_theta_gradThetaCGF`,
  `tendsto_frobNormSq_gradMatCGF`, `tendsto_cgfGradNormSq`,
  `mem_naturalParamSpace_inter_frontier_paramInterior_negOnesVec_zero`,
  `not_isSteepAt_negOnesVec_zero`, `not_isSteepExpFamily`: asymptotic limits as
  $\boldsymbol{\Theta}_n \to \mathbf{0}$, boundary membership
  $(\mathbf{-1}, \mathbf{0}) \in \mathcal{D} \cap \partial\Omega$, pointwise failure of steepness,
  and Theorem `\label{thm_non_steep}`.
- `erratum_diag_gradMatCGF_limit_d1`, `erratum_diag_gradMatCGF_limit_d1_v3`,
  `erratum_offdiag_gradMatCGF_limit_d2_v3`, `erratum_frobNormSq_limit_d1`: $d = 1$ and $d = 2$
  refutations of the matrix-gradient limit display (line 888) and squared Frobenius norm limit
  (`\label{eq_nabla_Theta_KT}`, line 892).

## Source correspondence

`truncated_multivariate_normal_TEST_v6.tex` (`arXiv:2303.10287v3`):

- Section 3 (`\label{eq_steep}`, line 421): `paramInterior`, `IsSteepAt`, `IsSteepExpFamily`.
- Section 3 gradient operator (line 440): `symEntryPerturb`, `gradMatCGF_eq_kronecker_partial`.
- Section 7.2 (`\label{eq_nabla_theta_KT}`, line 866): `tendsto_gradThetaCGF_normSq`.
- Section 7.2 (`\label{eq_nabla_Theta_KT}`, line 892): `tendsto_frobNormSq_gradMatCGF`,
  `erratum_diag_gradMatCGF_limit_d1`, `erratum_diag_gradMatCGF_limit_d1_v3`,
  `erratum_offdiag_gradMatCGF_limit_d2_v3`, `erratum_frobNormSq_limit_d1`.
- Section 3 & Section 7.2 (`\label{thm_non_steep}`, line 453; proof at line 830):
  `mem_naturalParamSpace_inter_frontier_paramInterior_negOnesVec_zero`,
  `not_isSteepAt_negOnesVec_zero`, `not_isSteepExpFamily`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2303_10287

/-! ### Gradient Operators and Frobenius Norm -/

/-- Symmetric matrix basis $\mathbf{E}^{(i,j)} = \frac{1}{2}(\mathbf{E}_{ij} + \mathbf{E}_{ji})$. -/
noncomputable def symBasisMat (d : ℕ) (i j : Fin d) : SymMat d :=
  mkSymMat ((1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1))
    (Matrix.IsSymm.smul
      (show (Matrix.single i j (1 : ℝ) + Matrix.single j i 1).IsSymm by
        ext a b
        simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.single_apply, and_comm]
        ring) _)

theorem coe_symBasisMat (d : ℕ) (i j : Fin d) :
    ((symBasisMat d i j : SymMat d) : Matrix (Fin d) (Fin d) ℝ) =
      (1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1) := by
  rw [symBasisMat, coe_mkSymMat]

theorem symBasisMat_symm_idx (d : ℕ) (i j : Fin d) :
    symBasisMat d j i = symBasisMat d i j := by
  apply Subtype.ext; simp only [coe_symBasisMat]; rw [add_comm]

/-- Symmetric coordinate perturbation matrix for entry $\theta_{i,j}$ (preserving symmetry
$\theta_{j,i} = \theta_{i,j}$): $\mathbf{E}_{ii}$ when $i = j$ and
$\mathbf{E}_{ij} + \mathbf{E}_{ji}$ when $i \ne j$. -/
noncomputable def symEntryPerturb (d : ℕ) (i j : Fin d) : SymMat d :=
  if i = j then
    mkSymMat (Matrix.single i i 1)
      (show (Matrix.single i i (1 : ℝ)).IsSymm by
        ext a b
        simp only [Matrix.transpose_apply, Matrix.single_apply, and_comm])
  else
    mkSymMat (Matrix.single i j 1 + Matrix.single j i 1)
      (show (Matrix.single i j (1 : ℝ) + Matrix.single j i 1).IsSymm by
        ext a b
        simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.single_apply, and_comm]
        ring)

/-- Underlying matrix of `symEntryPerturb d i j`. -/
theorem coe_symEntryPerturb (d : ℕ) (i j : Fin d) :
    ((symEntryPerturb d i j : SymMat d) : Matrix (Fin d) (Fin d) ℝ) =
      if i = j then Matrix.single i i 1 else Matrix.single i j 1 + Matrix.single j i 1 := by
  rw [symEntryPerturb]
  split_ifs <;> rw [coe_mkSymMat]

/-- Relating the symmetric coordinate perturbation to `symBasisMat d i j`. -/
theorem symEntryPerturb_eq_smul_symBasisMat (d : ℕ) (i j : Fin d) :
    symEntryPerturb d i j = (if i = j then (1 : ℝ) else 2) • symBasisMat d i j := by
  apply Subtype.ext
  rw [coe_symEntryPerturb]
  change _ = (if i = j then (1 : ℝ) else 2) •
    ((symBasisMat d i j : SymMat d) : Matrix (Fin d) (Fin d) ℝ)
  rw [coe_symBasisMat]
  split_ifs with hij
  · subst hij
    ext a b
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, smul_eq_mul]
    ring
  · ext a b
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, smul_eq_mul]
    ring

/-- Helper identity expanding `⟪u, A.toEuclideanLin v⟫` as a double coordinate sum. -/
private lemma inner_toEuclideanLin_sum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, A.toEuclideanLin v⟫ = ∑ a, ∑ b, A a b * u a * v b := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Quadratic form evaluation $\mathbf{w}' \mathbf{E}^{(i,j)} \mathbf{w} = w_i w_j$. -/
theorem inner_symBasisMat (d : ℕ) (i j : Fin d) (w : EuclideanSpace ℝ (Fin d)) :
    ⟪w, (symBasisMat d i j : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin w⟫ = w i * w j := by
  rw [inner_toEuclideanLin_sum]
  simp only [coe_symBasisMat, Matrix.smul_apply, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  have hsingle : ∀ a b : Fin d,
      (∑ x : Fin d, ∑ y : Fin d, (if a = x ∧ b = y then w x * w y else 0)) = w a * w b := by
    intro a b
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro y _ hy; simp [hy.symm]
      · intro hb; exact False.elim (hb (Finset.mem_univ b))
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [hx.symm]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  have hsplit : (∑ a : Fin d, ∑ b : Fin d,
      (1 / 2 : ℝ) * ((if i = a ∧ j = b then (1 : ℝ) else 0) +
        (if j = a ∧ i = b then (1 : ℝ) else 0)) * w a * w b) =
      (1 / 2 : ℝ) * (∑ a : Fin d, ∑ b : Fin d, (if i = a ∧ j = b then w a * w b else 0)) +
      (1 / 2 : ℝ) * (∑ a : Fin d, ∑ b : Fin d, (if j = a ∧ i = b then w a * w b else 0)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit, hsingle i j, hsingle j i]; ring

/-- Gradient $\nabla_{\boldsymbol{\theta}} K_T(\boldsymbol{\theta}, \boldsymbol{\Theta}) =
(\partial K_T / \partial \theta_1, \ldots, \partial K_T / \partial \theta_d)'$. -/
noncomputable def gradThetaCGF (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ deriv (fun s ↦ cgf d (WithLp.toLp 2 (Function.update θ.ofLp j s)) M) (θ j)

theorem gradThetaCGF_def (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) :
    gradThetaCGF d θ M =
      WithLp.toLp 2 fun j ↦
        deriv (fun s ↦ cgf d (WithLp.toLp 2 (Function.update θ.ofLp j s)) M) (θ j) := by
  rw [gradThetaCGF]

@[simp]
theorem gradThetaCGF_apply (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) (j : Fin d) :
    gradThetaCGF d θ M j =
      deriv (fun s ↦ cgf d (WithLp.toLp 2 (Function.update θ.ofLp j s)) M) (θ j) := by
  rw [gradThetaCGF_def]

/-- Symmetric matrix gradient
$\nabla_{\boldsymbol{\Theta}} K_T(\boldsymbol{\theta}, \boldsymbol{\Theta}) =
\left(\frac{1}{2}(1 + \delta_{i,j})\frac{\partial K_T}{\partial \theta_{i,j}}\right)$. -/
noncomputable def gradMatCGF (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ deriv (fun s : ℝ ↦ cgf d θ (M + s • symBasisMat d i j)) 0

theorem gradMatCGF_def (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) :
    gradMatCGF d θ M =
      Matrix.of fun i j ↦ deriv (fun s : ℝ ↦ cgf d θ (M + s • symBasisMat d i j)) 0 := by
  rw [gradMatCGF]

@[simp]
theorem gradMatCGF_apply (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) (i j : Fin d) :
    gradMatCGF d θ M i j = deriv (fun s : ℝ ↦ cgf d θ (M + s • symBasisMat d i j)) 0 := by
  rw [gradMatCGF_def, Matrix.of_apply]

/-- `gradMatCGF d θ M` is a symmetric matrix. -/
theorem gradMatCGF_isSymm (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) :
    (gradMatCGF d θ M).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, gradMatCGF_apply, symBasisMat_symm_idx]

/-- Squared Frobenius norm $\|\mathbf{A}\|_F^2 := \mathrm{tr}(\mathbf{A}^2)$. -/
def frobNormSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Matrix.trace (A * A)

theorem frobNormSq_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    frobNormSq A = Matrix.trace (A * A) := by
  rw [frobNormSq]

/-- For a symmetric matrix $\mathbf{A}$, $\|\mathbf{A}\|_F^2 = \sum_{i,j} A_{ij}^2$. -/
theorem frobNormSq_eq_sum_sq_of_isSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    frobNormSq A = ∑ i : Fin d, ∑ j : Fin d, A i j ^ 2 := by
  rw [frobNormSq_def, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : A j i = A i j := congrFun (congrFun hA.eq i) j
  rw [hij, sq]

/-- Total squared gradient norm $\|\nabla_{\boldsymbol{\omega}} K_T\|^2 :=
\|\nabla_{\boldsymbol{\theta}} K_T\|^2 + \|\nabla_{\boldsymbol{\Theta}} K_T\|_F^2$. -/
noncomputable def cgfGradNormSq (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) : ℝ :=
  ‖gradThetaCGF d θ M‖ ^ 2 + frobNormSq (gradMatCGF d θ M)

theorem cgfGradNormSq_def (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) :
    cgfGradNormSq d θ M = ‖gradThetaCGF d θ M‖ ^ 2 + frobNormSq (gradMatCGF d θ M) := by
  rw [cgfGradNormSq]

/-- Coordinate expansion of $\|\nabla_{\boldsymbol{\theta}} K_T\|^2$. -/
theorem norm_gradThetaCGF_sq (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) :
    ‖gradThetaCGF d θ M‖ ^ 2 = ∑ j : Fin d, gradThetaCGF d θ M j ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-! ### Parameter Interior $\Omega = \mathrm{Int}(\mathcal{D})$ and Steepness -/

/-- The interior $\Omega = \mathrm{Int}(\mathcal{D})$ of the natural parameter space. -/
def paramInterior (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) × SymMat d) :=
  interior (naturalParamSpace d)

theorem paramInterior_def (d : ℕ) :
    paramInterior d = interior (naturalParamSpace d) := by
  rw [paramInterior]

@[simp]
theorem mem_paramInterior_iff {d : ℕ} {p : EuclideanSpace ℝ (Fin d) × SymMat d} :
    p ∈ paramInterior d ↔ p ∈ interior (naturalParamSpace d) := Iff.rfl

/-- The full-rank stratum $\mathcal{D}_d$ (denoted $\Omega_d$ in earlier versions) is open in
$\mathbb{R}^d \times \mathcal{S}^{d \times d}$. -/
theorem isOpen_omegaFull (d : ℕ) : IsOpen (omegaFull d) := by
  have heq : omegaFull d =
      Prod.snd ⁻¹' {M : SymMat d | (M : Matrix (Fin d) (Fin d) ℝ).PosDef} := by
    ext p; simp [mem_omegaFull_iff]
  rw [heq]
  exact Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage continuous_snd

/-- $\mathcal{D}_d \subseteq \Omega = \mathrm{Int}(\mathcal{D})$ ($\mathcal{D}_d$ was denoted
$\Omega_d$ in earlier versions). -/
theorem omegaFull_subset_paramInterior (d : ℕ) : omegaFull d ⊆ paramInterior d :=
  interior_maximal (omegaFull_subset_naturalParamSpace d) (isOpen_omegaFull d)

/-- The parameter interior $\Omega = \mathrm{Int}(\mathcal{D})$ is nonempty for every $d$. -/
theorem nonempty_paramInterior (d : ℕ) : (paramInterior d).Nonempty := by
  refine ⟨⟨0, mkSymMat 1 Matrix.isSymm_one⟩, omegaFull_subset_paramInterior d ?_⟩
  rw [mem_omegaFull_iff, coe_mkSymMat]
  exact Matrix.PosDef.one

/-- Steepness at $\boldsymbol{\omega}_0 \in \partial\Omega$ (`\label{eq_steep}`, Section 3,
`truncated_multivariate_normal_TEST_v6.tex:421`). -/
def IsSteepAt (d : ℕ) (p0 : EuclideanSpace ℝ (Fin d) × SymMat d) : Prop :=
  Tendsto (fun p ↦ cgfGradNormSq d p.1 p.2) (nhdsWithin p0 (paramInterior d)) atTop

theorem isSteepAt_def (d : ℕ) (p0 : EuclideanSpace ℝ (Fin d) × SymMat d) :
    IsSteepAt d p0 ↔
      Tendsto (fun p ↦ cgfGradNormSq d p.1 p.2) (nhdsWithin p0 (paramInterior d)) atTop :=
  Iff.rfl

/-- An exponential family is *steep* if it is steep at every point of $\partial\Omega$. -/
def IsSteepExpFamily (d : ℕ) : Prop :=
  ∀ p0 ∈ frontier (paramInterior d), IsSteepAt d p0

theorem isSteepExpFamily_def (d : ℕ) :
    IsSteepExpFamily d ↔ ∀ p0 ∈ frontier (paramInterior d), IsSteepAt d p0 := Iff.rfl

/-- Sequential refutation criterion for steepness along a sequence in $\Omega$. -/
theorem not_isSteepExpFamily_of_seq {d : ℕ}
    {p0 : EuclideanSpace ℝ (Fin d) × SymMat d} (hp0 : p0 ∈ frontier (paramInterior d))
    {p_seq : ℕ → EuclideanSpace ℝ (Fin d) × SymMat d}
    (hp_mem : ∀ n, p_seq n ∈ paramInterior d)
    (hp_lim : Tendsto p_seq atTop (𝓝 p0))
    {L : ℝ} (hgrad_lim : Tendsto (fun n ↦ cgfGradNormSq d (p_seq n).1 (p_seq n).2) atTop (𝓝 L)) :
    ¬ IsSteepExpFamily d := by
  intro hsteep
  have hwithin : Tendsto p_seq atTop (nhdsWithin p0 (paramInterior d)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_lim (Eventually.of_forall hp_mem)
  exact not_tendsto_atTop_of_tendsto_nhds hgrad_lim ((hsteep p0 hp0).comp hwithin)

/-! ### Integral Formulas for $\nabla_{\boldsymbol{\theta}} K_T$ and
$\nabla_{\boldsymbol{\Theta}} K_T$ -/

/-- Perturbing coordinate `j` of `θ` changes `natLinearForm` linearly by `(s - θ j) * w j`. -/
private lemma natLinearForm_update_coord {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d)
    (j : Fin d) (s : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    natLinearForm d (WithLp.toLp 2 (Function.update θ.ofLp j s)) M w =
      natLinearForm d θ M w + (s - θ j) * w j := by
  rw [natLinearForm_eq_sum, natLinearForm_eq_sum]
  have hsum : (∑ i : Fin d, (WithLp.toLp 2 (Function.update θ.ofLp j s)) i * w i) =
      (∑ i : Fin d, θ i * w i) + (s - θ j) * w j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ (fun i ↦ θ.ofLp i * w.ofLp i) (Finset.mem_univ j)]
    simp only [Function.update_self]
    rw [Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]; ring
  rw [hsum]; ring

/-- Perturbing `M` by `s • symBasisMat d i j` changes `natLinearForm` by `-s * (w i * w j)`. -/
private lemma natLinearForm_add_smul_symBasisMat {d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (M : SymMat d) (i j : Fin d) (s : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    natLinearForm d θ (M + s • symBasisMat d i j) w =
      natLinearForm d θ M w - s * (w i * w j) := by
  rw [natLinearForm_def, natLinearForm_def, inner_toEuclideanLin_sum, inner_toEuclideanLin_sum]
  have hsum : (∑ a : Fin d, ∑ b : Fin d,
      ((M + s • symBasisMat d i j : SymMat d) : Matrix (Fin d) (Fin d) ℝ) a b * w a * w b) =
      (∑ a : Fin d, ∑ b : Fin d, (M : Matrix (Fin d) (Fin d) ℝ) a b * w a * w b) +
        s * (∑ a : Fin d, ∑ b : Fin d,
          (symBasisMat d i j : Matrix (Fin d) (Fin d) ℝ) a b * w a * w b) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    change ((M : Matrix (Fin d) (Fin d) ℝ) a b +
        s * (symBasisMat d i j : Matrix (Fin d) (Fin d) ℝ) a b) * w a * w b = _; ring
  have hbasis : (∑ a : Fin d, ∑ b : Fin d,
      (symBasisMat d i j : Matrix (Fin d) (Fin d) ℝ) a b * w a * w b) = w i * w j := by
    rw [← inner_toEuclideanLin_sum, inner_symBasisMat]
  rw [hsum, hbasis, ← inner_toEuclideanLin_sum]; ring

/-- Differentiation of the Laplace transform with respect to $\theta_j$ on $\mathcal{D}_d$. -/
theorem hasDerivAt_laplaceTransform_theta {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)} {M : SymMat d}
    (hp : (θ, M) ∈ omegaFull d) (j : Fin d) :
    HasDerivAt (fun s ↦ laplaceTransform d (WithLp.toLp 2 (Function.update θ.ofLp j s)) M)
      (∫ w, w j * Real.exp (natLinearForm d θ M w) ∂(orthantLebesgue d)) (θ j) := by
  let θ_s : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ WithLp.toLp 2 (Function.update θ.ofLp j s)
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s w ↦ Real.exp (natLinearForm d (θ_s s) M w)
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s w ↦ w j * F s w
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ F (θ j + 2) w
  have h0 : θ_s (θ j) = θ := by ext i; simp [θ_s]
  have hF_int : Integrable (F (θ j)) (orthantLebesgue d) := by
    simpa [F, h0] using mem_naturalParamSpace_iff.mp (omegaFull_subset_naturalParamSpace d hp)
  have hbound_int : Integrable bound (orthantLebesgue d) := by
    have hp' : (θ_s (θ j + 2), M) ∈ omegaFull d :=
      (@mem_omegaFull_iff d (θ_s (θ j + 2), M)).mpr ((@mem_omegaFull_iff d (θ, M)).mp hp)
    exact mem_naturalParamSpace_iff.mp (omegaFull_subset_naturalParamSpace d hp')
  have h_bound : ∀ᵐ w ∂(orthantLebesgue d), ∀ s ∈ Metric.ball (θ j) 1, ‖F' s w‖ ≤ bound w := by
    rw [orthantLebesgue_def, ae_restrict_iff' (measurableSet_posOrthant d)]
    refine Eventually.of_forall fun w hw s hs ↦ ?_
    rw [mem_posOrthant_iff] at hw
    have hwj : 0 < w j := hw j
    have hs_le : s - θ j ≤ 1 := (le_abs_self _).trans (le_of_lt (Metric.mem_ball.mp hs))
    have hexp_wj : w j ≤ Real.exp (w j) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (w j))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hwj.le (Real.exp_nonneg _))]
    dsimp only [F', bound, F]
    rw [natLinearForm_update_coord θ M j s w, natLinearForm_update_coord θ M j (θ j + 2) w]
    calc
      w j * Real.exp (natLinearForm d θ M w + (s - θ j) * w j)
        ≤ Real.exp (w j) * Real.exp (natLinearForm d θ M w + 1 * w j) :=
          mul_le_mul hexp_wj (Real.exp_le_exp.mpr (by nlinarith))
            (Real.exp_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (natLinearForm d θ M w + (θ j + 2 - θ j) * w j) := by
          rw [← Real.exp_add]; congr 1; ring
  have h_diff : ∀ᵐ w ∂(orthantLebesgue d), ∀ s ∈ Metric.ball (θ j) 1,
      HasDerivAt (fun r ↦ F r w) (F' s w) s := by
    refine Eventually.of_forall fun w s _ ↦ ?_
    have hlin : HasDerivAt (fun r ↦ natLinearForm d θ M w + (r - θ j) * w j) (w j) s := by
      simpa using (((hasDerivAt_id s).sub_const (θ j)).mul_const (w j)).const_add
        (natLinearForm d θ M w)
    rw [show (fun r ↦ F r w) = fun r ↦ Real.exp (natLinearForm d θ M w + (r - θ j) * w j) from
      funext fun r ↦ by dsimp only [F]; rw [natLinearForm_update_coord]]
    convert hlin.exp using 1
    dsimp only [F', F]; rw [natLinearForm_update_coord]; ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (θ j) zero_lt_one)
    (Eventually.of_forall fun s ↦
      (Real.continuous_exp.comp (continuous_natLinearForm (θ_s s) M)).aestronglyMeasurable)
    hF_int
    (((PiLp.continuous_apply 2 _ j).mul
      (Real.continuous_exp.comp (continuous_natLinearForm (θ_s (θ j)) M))).aestronglyMeasurable)
    h_bound hbound_int h_diff).2
  rw [show (fun s ↦ laplaceTransform d (θ_s s) M) = fun s ↦ ∫ w, F s w ∂(orthantLebesgue d) from
    funext fun s ↦ laplaceTransform_def d (θ_s s) M]
  simpa [F', F, h0] using hmain

/-- Integral formula for $\nabla_{\boldsymbol{\theta}} K_T$ on $\mathcal{D}_d$
(`truncated_multivariate_normal_TEST_v6.tex:844`). -/
theorem gradThetaCGF_apply_of_mem_omegaFull {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)} {M : SymMat d}
    (hp : (θ, M) ∈ omegaFull d) (j : Fin d) :
    gradThetaCGF d θ M j =
      (∫ t, t j * Real.exp (natLinearForm d θ M t) ∂(orthantLebesgue d)) /
        laplaceTransform d θ M := by
  rw [gradThetaCGF_apply]
  have hL_pos : 0 < laplaceTransform d θ M :=
    laplaceTransform_pos_of_mem (omegaFull_subset_naturalParamSpace d hp)
  have h0 : (WithLp.toLp 2 (Function.update θ.ofLp j (θ j))) = θ := by ext i; simp
  rw [show (fun s ↦ cgf d (WithLp.toLp 2 (Function.update θ.ofLp j s)) M) =
      fun s ↦ Real.log (laplaceTransform d (WithLp.toLp 2 (Function.update θ.ofLp j s)) M) from
    funext fun s ↦ cgf_def d _ M]
  have hlog := (hasDerivAt_laplaceTransform_theta hp j).log (by simpa [h0] using hL_pos.ne')
  simpa [h0] using hlog.deriv

/-- Differentiation of the Laplace transform along $\mathbf{E}^{(i,j)}$ on $\mathcal{D}_d$. -/
theorem hasDerivAt_laplaceTransform_mat {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)} {M : SymMat d}
    (hp : (θ, M) ∈ omegaFull d) (i j : Fin d) :
    HasDerivAt (fun s : ℝ ↦ laplaceTransform d θ (M + s • symBasisMat d i j))
      (-(∫ w, (w i * w j) * Real.exp (natLinearForm d θ M w) ∂(orthantLebesgue d))) 0 := by
  let U : Set (SymMat d) := {A : SymMat d | (A : Matrix (Fin d) (Fin d) ℝ).PosDef}
  have hcont : Continuous (fun r : ℝ ↦ M - r • symBasisMat d i j) :=
    Continuous.subtype_mk (continuous_const.sub (continuous_id.smul continuous_const)) _
  have hnhds : {r : ℝ | M - r • symBasisMat d i j ∈ U} ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds
      (by simpa using Matrix.isOpen_setOfPred_posDef_selfAdjoint.mem_nhds (mem_omegaFull_iff.mp hp))
  obtain ⟨r0, hr0_pos, hr0_ball⟩ := Metric.mem_nhds_iff.mp hnhds
  let r : ℝ := r0 / 2
  have hr_pos : 0 < r := half_pos hr0_pos
  have hr_mem : M - r • symBasisMat d i j ∈ U := hr0_ball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hr_pos.le]; dsimp only [r]; linarith)
  let δ : ℝ := r / 2
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s w ↦ Real.exp (natLinearForm d θ (M + s • symBasisMat d i j) w)
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s w ↦ -(w i * w j) * F s w
  let bound : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun w ↦ (2 / r) * Real.exp (natLinearForm d θ (M - r • symBasisMat d i j) w)
  have hF_int : Integrable (F 0) (orthantLebesgue d) := by
    simpa [F] using mem_naturalParamSpace_iff.mp (omegaFull_subset_naturalParamSpace d hp)
  have hbound_int : Integrable bound (orthantLebesgue d) := by
    have hp_r : (θ, M - r • symBasisMat d i j) ∈ omegaFull d := mem_omegaFull_iff.mpr hr_mem
    exact (mem_naturalParamSpace_iff.mp
      (omegaFull_subset_naturalParamSpace d hp_r)).const_mul (2 / r)
  have h_bound : ∀ᵐ w ∂(orthantLebesgue d), ∀ s ∈ Metric.ball (0 : ℝ) δ, ‖F' s w‖ ≤ bound w := by
    rw [orthantLebesgue_def, ae_restrict_iff' (measurableSet_posOrthant d)]
    refine Eventually.of_forall fun w hw s hs ↦ ?_
    rw [mem_posOrthant_iff] at hw
    have hwij : 0 ≤ w i * w j := mul_nonneg (hw i).le (hw j).le
    have hneg_s : -s ≤ r / 2 := (neg_le_abs s).trans
      (le_of_lt (by simpa [δ] using Metric.mem_ball.mp hs))
    have hexp : (r / 2) * (w i * w j) ≤ Real.exp ((r / 2) * (w i * w j)) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have hlin_exp : w i * w j ≤ (2 / r) * Real.exp ((r / 2) * (w i * w j)) := by
      calc w i * w j = (2 / r) * ((r / 2) * (w i * w j)) := by field_simp [hr_pos.ne']
        _ ≤ (2 / r) * Real.exp ((r / 2) * (w i * w j)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
    dsimp only [F', bound, F]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hwij,
      abs_of_nonneg (Real.exp_nonneg _), natLinearForm_add_smul_symBasisMat,
      show M - r • symBasisMat d i j = M + (-r) • symBasisMat d i j by
        rw [sub_eq_add_neg, neg_smul], natLinearForm_add_smul_symBasisMat]
    calc (w i * w j) * Real.exp (natLinearForm d θ M w - s * (w i * w j))
        ≤ ((2 / r) * Real.exp ((r / 2) * (w i * w j))) *
            Real.exp (natLinearForm d θ M w + (r / 2) * (w i * w j)) :=
          mul_le_mul hlin_exp (Real.exp_le_exp.mpr (by nlinarith))
            (Real.exp_nonneg _) (by positivity)
      _ = (2 / r) * Real.exp (natLinearForm d θ M w - -r * (w i * w j)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have h_diff : ∀ᵐ w ∂(orthantLebesgue d), ∀ s ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun t ↦ F t w) (F' s w) s := by
    refine Eventually.of_forall fun w s _ ↦ ?_
    have hlin : HasDerivAt (fun t ↦ natLinearForm d θ M w - t * (w i * w j)) (-(w i * w j)) s := by
      simpa using ((hasDerivAt_id s).mul_const (w i * w j)).const_sub (natLinearForm d θ M w)
    rw [show (fun t ↦ F t w) = fun t ↦ Real.exp (natLinearForm d θ M w - t * (w i * w j)) from
      funext fun t ↦ by dsimp only [F]; rw [natLinearForm_add_smul_symBasisMat]]
    convert hlin.exp using 1; dsimp only [F', F]; rw [natLinearForm_add_smul_symBasisMat]; ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) (half_pos hr_pos))
    (Eventually.of_forall fun s ↦ (Real.continuous_exp.comp
      (continuous_natLinearForm θ (M + s • symBasisMat d i j))).aestronglyMeasurable)
    hF_int
    ((((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j)).neg.mul
      (Real.continuous_exp.comp
        (continuous_natLinearForm θ (M + (0 : ℝ) • symBasisMat d i j)))).aestronglyMeasurable)
    h_bound hbound_int h_diff).2
  rw [show (fun s : ℝ ↦ laplaceTransform d θ (M + s • symBasisMat d i j)) =
      fun s : ℝ ↦ ∫ w, F s w ∂(orthantLebesgue d) from
    funext fun s ↦ laplaceTransform_def d θ (M + s • symBasisMat d i j)]
  have hF'0 : (∫ w, F' 0 w ∂(orthantLebesgue d)) =
      -(∫ w, (w i * w j) * Real.exp (natLinearForm d θ M w) ∂(orthantLebesgue d)) := by
    simp_rw [show ∀ w, F' 0 w = -((w i * w j) * Real.exp (natLinearForm d θ M w)) from
      fun w ↦ by simp [F', F], integral_neg]
  rwa [hF'0] at hmain

/-- Integral formula for $\nabla_{\boldsymbol{\Theta}} K_T$ on $\mathcal{D}_d$
(`truncated_multivariate_normal_TEST_v6.tex:848`). -/
theorem gradMatCGF_apply_of_mem_omegaFull {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)} {M : SymMat d}
    (hp : (θ, M) ∈ omegaFull d) (i j : Fin d) :
    gradMatCGF d θ M i j =
      -((∫ t, (t i * t j) * Real.exp (natLinearForm d θ M t) ∂(orthantLebesgue d)) /
        laplaceTransform d θ M) := by
  rw [gradMatCGF_apply]
  have hL_pos : 0 < laplaceTransform d θ M :=
    laplaceTransform_pos_of_mem (omegaFull_subset_naturalParamSpace d hp)
  rw [show (fun s : ℝ ↦ cgf d θ (M + s • symBasisMat d i j)) =
      fun s : ℝ ↦ Real.log (laplaceTransform d θ (M + s • symBasisMat d i j)) from
    funext fun s ↦ cgf_def d θ (M + s • symBasisMat d i j)]
  have hderiv := ((hasDerivAt_laplaceTransform_mat hp i j).log (by simpa using hL_pos.ne')).deriv
  simp only [zero_smul, add_zero] at hderiv
  rw [hderiv, neg_div]

/-- Kronecker-delta symmetric matrix gradient identity on $\mathcal{D}_d$
(`truncated_multivariate_normal_TEST_v6.tex:440`):
$(\nabla_{\boldsymbol{\Theta}} K_T)_{i,j} =
\frac{1}{2}(1 + \delta_{i,j}) \frac{\partial K_T}{\partial \theta_{i,j}}$. -/
theorem gradMatCGF_eq_kronecker_partial {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)} {M : SymMat d}
    (hp : (θ, M) ∈ omegaFull d) (i j : Fin d) :
    gradMatCGF d θ M i j =
      (1 / 2 : ℝ) * (1 + if i = j then (1 : ℝ) else 0) *
        deriv (fun s : ℝ ↦ cgf d θ (M + s • symEntryPerturb d i j)) 0 := by
  have hL_pos : 0 < laplaceTransform d θ M :=
    laplaceTransform_pos_of_mem (omegaFull_subset_naturalParamSpace d hp)
  have hlog : HasDerivAt (fun u : ℝ ↦ cgf d θ (M + u • symBasisMat d i j))
      ((-(∫ w, (w i * w j) * Real.exp (natLinearForm d θ M w) ∂(orthantLebesgue d))) /
        laplaceTransform d θ (M + (0 : ℝ) • symBasisMat d i j)) 0 := by
    rw [show (fun u : ℝ ↦ cgf d θ (M + u • symBasisMat d i j)) =
        fun u : ℝ ↦ Real.log (laplaceTransform d θ (M + u • symBasisMat d i j)) from
      funext fun u ↦ cgf_def d θ (M + u • symBasisMat d i j)]
    exact (hasDerivAt_laplaceTransform_mat hp i j).log (by simpa using hL_pos.ne')
  have hcgf : HasDerivAt (fun u : ℝ ↦ cgf d θ (M + u • symBasisMat d i j))
      (gradMatCGF d θ M i j) 0 := by
    rw [gradMatCGF_apply, hlog.deriv]
    exact hlog
  let c : ℝ := if i = j then (1 : ℝ) else 2
  have hmul : HasDerivAt (fun s : ℝ ↦ s * c) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
  have hcgf0 : HasDerivAt (fun u : ℝ ↦ cgf d θ (M + u • symBasisMat d i j))
      (gradMatCGF d θ M i j) ((0 : ℝ) * c) := by
    simpa only [zero_mul] using hcgf
  have hcomp : HasDerivAt (fun s : ℝ ↦ cgf d θ (M + (s * c) • symBasisMat d i j))
      (gradMatCGF d θ M i j * c) 0 := by
    simpa only [Function.comp_def] using hcgf0.comp (0 : ℝ) hmul
  have hfun : (fun s : ℝ ↦ cgf d θ (M + s • symEntryPerturb d i j)) =
      fun s : ℝ ↦ cgf d θ (M + (s * c) • symBasisMat d i j) := by
    funext s
    rw [symEntryPerturb_eq_smul_symBasisMat, smul_smul]
  rw [hfun, hcomp.deriv]
  dsimp only [c]
  split_ifs <;> ring

/-! ### Product Integrals on $\mathbb{R}_+^d$ and Dominated Convergence Limits -/

/-- Finite-sum convergence helper on `ℕ`. -/
private lemma tendsto_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Factorized product integration over the positive orthant $\mathbb{R}_+^d$. -/
private lemma integrable_and_integral_orthantLebesgue_prod {d : ℕ} (f : Fin d → ℝ → ℝ)
    (hf : ∀ k, IntegrableOn (f k) (Ioi (0 : ℝ))) :
    Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ ∏ k : Fin d, f k (t k)) (orthantLebesgue d) ∧
      ∫ t : EuclideanSpace ℝ (Fin d), (∏ k : Fin d, f k (t k)) ∂(orthantLebesgue d) =
        ∏ k : Fin d, ∫ x in Ioi (0 : ℝ), f k x := by
  let g : Fin d → ℝ → ℝ := fun k ↦ (Ioi (0 : ℝ)).indicator (f k)
  have hprod_int : Integrable (fun x : Fin d → ℝ ↦ ∏ k : Fin d, g k (x k)) volume :=
    MeasureTheory.Integrable.fintype_prod fun k ↦
      (integrable_indicator_iff measurableSet_Ioi).mpr (hf k)
  have hind_eq : (posOrthant d).indicator (fun t : EuclideanSpace ℝ (Fin d) ↦
      ∏ k : Fin d, f k (t k)) = fun t : EuclideanSpace ℝ (Fin d) ↦ ∏ k : Fin d, g k (t.ofLp k) := by
    ext t
    by_cases ht : t ∈ posOrthant d
    · rw [indicator_of_mem ht]
      rw [mem_posOrthant_iff] at ht
      exact Finset.prod_congr rfl fun k _ ↦ by dsimp only [g]; rw [indicator_of_mem (ht k)]
    · rw [indicator_of_notMem ht]
      rw [mem_posOrthant_iff, not_forall] at ht
      obtain ⟨k₀, hk₀⟩ := ht
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (indicator_of_notMem hk₀ (f k₀))
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hemp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hint_euclid : Integrable ((posOrthant d).indicator (fun t : EuclideanSpace ℝ (Fin d) ↦
      ∏ k : Fin d, f k (t k))) volume := by
    rw [hind_eq]; exact (hemp.integrable_comp_emb e.measurableEmbedding).mpr hprod_int
  refine ⟨?_, ?_⟩
  · rw [orthantLebesgue_def]
    exact (integrable_indicator_iff (measurableSet_posOrthant d)).mp hint_euclid
  · rw [orthantLebesgue_def, ← integral_indicator (measurableSet_posOrthant d), hind_eq]
    have he_apply : ∀ t : EuclideanSpace ℝ (Fin d), e t = t.ofLp := fun _ ↦ rfl
    simp_rw [← he_apply]
    rw [hemp.integral_comp e.measurableEmbedding (fun x : Fin d → ℝ ↦ ∏ k : Fin d, g k (x k)),
      MeasureTheory.integral_fintype_prod_volume_eq_prod]
    exact Finset.prod_congr rfl fun k _ ↦ integral_indicator measurableSet_Ioi

/-- Product integral of $(\prod_{k=1}^d t_k^{m_k}) \exp(\boldsymbol{\theta}'\mathbf{t})$ on
$\mathbb{R}_+^d$ for exponents $m_k \le 2$ and $\boldsymbol{\theta} < \mathbf{0}$. -/
private lemma integrable_and_integral_pow_mul_exp_inner_orthant {d : ℕ}
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ∀ i, θ i < 0) (m : Fin d → ℕ) (hm : ∀ k, m k ≤ 2) :
    Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ (∏ k : Fin d, t k ^ m k) * Real.exp ⟪θ, t⟫)
        (orthantLebesgue d) ∧
      ∫ t : EuclideanSpace ℝ (Fin d),
          ((∏ k : Fin d, t k ^ m k) * Real.exp ⟪θ, t⟫) ∂(orthantLebesgue d) =
        (∏ k : Fin d, (if m k = 2 then (2 : ℝ) else 1) * (-(θ k))⁻¹ ^ m k) *
          ∏ k : Fin d, (-(θ k))⁻¹ := by
  let f : Fin d → ℝ → ℝ := fun k x ↦ x ^ m k * Real.exp (θ k * x)
  have hf_int : ∀ k, IntegrableOn (f k) (Ioi (0 : ℝ)) := fun k ↦ by
    have hmk := hm k
    interval_cases h : m k
    · simpa [f, h] using integrableOn_Ioi_exp_mul (hθ k)
    · simpa [f, h] using integrableOn_Ioi_mul_exp_mul (hθ k)
    · simpa [f, h] using integrableOn_Ioi_sq_mul_exp_mul (hθ k)
  rw [show (fun t : EuclideanSpace ℝ (Fin d) ↦ (∏ k : Fin d, t k ^ m k) * Real.exp ⟪θ, t⟫) =
      fun t : EuclideanSpace ℝ (Fin d) ↦ ∏ k : Fin d, f k (t k) by
    ext t; rw [PiLp.inner_apply, Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by
      simp only [f, RCLike.inner_apply, conj_trivial]; ring_nf]
  obtain ⟨hint, heval⟩ := integrable_and_integral_orthantLebesgue_prod f hf_int
  refine ⟨hint, heval.trans ?_⟩
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hmk := hm k
  interval_cases h : m k
  · simp [f, h, setIntegral_Ioi_exp_mul (hθ k)]
  · simp [f, h, setIntegral_Ioi_mul_exp_mul (hθ k)]; ring
  · simp [f, h, setIntegral_Ioi_sq_mul_exp_mul (hθ k)]; ring

/-- Pointwise domination `Real.exp (natLinearForm d θ M t) ≤ Real.exp ⟪θ, t⟫` when `M.PosDef`. -/
private lemma exp_natLinearForm_le_exp_inner {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)} {M : SymMat d}
    (hp : (θ, M) ∈ omegaFull d) (t : EuclideanSpace ℝ (Fin d)) :
    Real.exp (natLinearForm d θ M t) ≤ Real.exp ⟪θ, t⟫ := by
  have hpd : (M : Matrix (Fin d) (Fin d) ℝ).PosDef := mem_omegaFull_iff.mp hp
  have hquad_nonneg : 0 ≤ ⟪t, (M : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin t⟫ := by
    by_cases ht0 : t.ofLp = 0
    · simp [WithLp.ofLp_injective _ ht0]
    · have h0 := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 ht0
      simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, dotProduct, mul_comm] using h0.le
  rw [Real.exp_le_exp, natLinearForm_def]; linarith

/-- Pointwise convergence `natLinearForm d θ (M_seq n) t → ⟪θ, t⟫` as `M_seq n → 0`. -/
private lemma tendsto_natLinearForm_zero {d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    {M_seq : ℕ → SymMat d} (hM_lim : Tendsto M_seq atTop (𝓝 0))
    (t : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ natLinearForm d θ (M_seq n) t) atTop (𝓝 ⟪θ, t⟫) := by
  have hmat_lim : Tendsto (fun n ↦ (M_seq n : Matrix (Fin d) (Fin d) ℝ)) atTop (𝓝 0) :=
    (continuous_subtype_val.tendsto 0).comp hM_lim
  have hsum_lim :
      Tendsto (fun n ↦ ∑ i, ∑ j, (M_seq n : Matrix (Fin d) (Fin d) ℝ) i j * t i * t j)
        atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ i : Fin d, ∑ j : Fin d, (0 : Matrix (Fin d) (Fin d) ℝ) i j * t i * t j
      by simp]
    exact tendsto_finset_sum Finset.univ fun i _ ↦ tendsto_finset_sum Finset.univ fun j _ ↦
      ((((continuous_apply j).comp (continuous_apply i)).tendsto 0).comp hmat_lim
        |>.mul_const (t i) |>.mul_const (t j))
  rw [show (fun n ↦ natLinearForm d θ (M_seq n) t) =
      fun n ↦ ⟪θ, t⟫ - ∑ i, ∑ j, (M_seq n : Matrix (Fin d) (Fin d) ℝ) i j * t i * t j from
    funext fun n ↦ by rw [natLinearForm_def, inner_toEuclideanLin_sum]]
  simpa using tendsto_const_nhds.sub hsum_lim

/-- Dominated convergence for polynomial-exponential moments on $\mathbb{R}_+^d$. -/
private lemma tendsto_integral_pow_mul_exp_natLinearForm {d : ℕ}
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ∀ i, θ i < 0) {M_seq : ℕ → SymMat d}
    (hM_mem : ∀ n, (θ, M_seq n) ∈ omegaFull d) (hM_lim : Tendsto M_seq atTop (𝓝 0))
    (m : Fin d → ℕ) (hm : ∀ k, m k ≤ 2) :
    Tendsto (fun n ↦ ∫ t : EuclideanSpace ℝ (Fin d),
        ((∏ k : Fin d, t k ^ m k) * Real.exp (natLinearForm d θ (M_seq n) t))
          ∂(orthantLebesgue d))
      atTop
      (𝓝 ((∏ k : Fin d, (if m k = 2 then (2 : ℝ) else 1) * (-(θ k))⁻¹ ^ m k) *
        ∏ k : Fin d, (-(θ k))⁻¹)) := by
  obtain ⟨hbound_int, heval⟩ := integrable_and_integral_pow_mul_exp_inner_orthant hθ m hm
  rw [← heval]
  refine tendsto_integral_of_dominated_convergence
    (fun t : EuclideanSpace ℝ (Fin d) ↦ (∏ k : Fin d, t k ^ m k) * Real.exp ⟪θ, t⟫)
    (fun n ↦ ((by fun_prop : Continuous fun t : EuclideanSpace ℝ (Fin d) ↦
        ∏ k : Fin d, t k ^ m k).mul
      (Real.continuous_exp.comp (continuous_natLinearForm θ (M_seq n)))).aestronglyMeasurable)
    hbound_int
    (fun n ↦ by
      rw [orthantLebesgue_def, ae_restrict_iff' (measurableSet_posOrthant d)]
      refine Eventually.of_forall fun t ht ↦ ?_
      rw [mem_posOrthant_iff] at ht
      have hw : 0 ≤ ∏ k : Fin d, t k ^ m k := Finset.prod_nonneg fun k _ ↦ pow_nonneg (ht k).le _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left (exp_natLinearForm_le_exp_inner (hM_mem n) t) hw)
    (Eventually.of_forall fun t ↦ tendsto_const_nhds.mul
      (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_natLinearForm_zero θ hM_lim t)))

/-- Singleton-exponent product evaluation `∏ k, x k ^ (if k = j then 1 else 0) = x j`. -/
private lemma prod_pow_ite_one {d : ℕ} (x : Fin d → ℝ) (j : Fin d) :
    (∏ k : Fin d, x k ^ (if k = j then 1 else 0)) = x j := by
  rw [Finset.prod_eq_single j] <;> simp +contextual

/-- Denominator limit $L_T(\boldsymbol{\theta}, \boldsymbol{\Theta}_n) \to
\prod_{k=1}^d (-\theta_k)^{-1}$ as $\boldsymbol{\Theta}_n \to \mathbf{0}$ in $\mathcal{D}_d$. -/
theorem tendsto_laplaceTransform_of_tendsto_zero {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : ∀ i, θ i < 0) {M_seq : ℕ → SymMat d}
    (hM_mem : ∀ n, (θ, M_seq n) ∈ omegaFull d) (hM_lim : Tendsto M_seq atTop (𝓝 0)) :
    Tendsto (fun n ↦ laplaceTransform d θ (M_seq n)) atTop (𝓝 (∏ k : Fin d, (-(θ k))⁻¹)) := by
  simpa [laplaceTransform_def] using
    tendsto_integral_pow_mul_exp_natLinearForm hθ hM_mem hM_lim 0 (fun _ ↦ by norm_num)

/-- Coordinate gradient limit
$(\nabla_{\boldsymbol{\theta}} K_T(\boldsymbol{\theta}, \boldsymbol{\Theta}_n))_j \to
-\theta_j^{-1}$ (`truncated_multivariate_normal_TEST_v6.tex:862`). -/
theorem tendsto_gradThetaCGF_apply {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : ∀ i, θ i < 0) {M_seq : ℕ → SymMat d}
    (hM_mem : ∀ n, (θ, M_seq n) ∈ omegaFull d) (hM_lim : Tendsto M_seq atTop (𝓝 0))
    (j : Fin d) :
    Tendsto (fun n ↦ gradThetaCGF d θ (M_seq n) j) atTop (𝓝 (-(θ j)⁻¹)) := by
  let m : Fin d → ℕ := fun k ↦ if k = j then 1 else 0
  have hm : ∀ k, m k ≤ 2 := fun k ↦ by dsimp only [m]; split_ifs <;> norm_num
  have hprod2 : (∏ k : Fin d, (if m k = 2 then (2 : ℝ) else 1) * (-(θ k))⁻¹ ^ m k) =
      (-(θ j))⁻¹ := by
    rw [Finset.prod_eq_single j] <;> simp +contextual [m]
  have hnum_lim : Tendsto
      (fun n ↦ ∫ t, t j * Real.exp (natLinearForm d θ (M_seq n) t) ∂(orthantLebesgue d))
      atTop (𝓝 ((-(θ j))⁻¹ * ∏ k : Fin d, (-(θ k))⁻¹)) := by
    have hlim := tendsto_integral_pow_mul_exp_natLinearForm hθ hM_mem hM_lim m hm
    simp_rw [show ∀ t : EuclideanSpace ℝ (Fin d), (∏ k : Fin d, t k ^ m k) = t j from
      fun t ↦ prod_pow_ite_one t j] at hlim
    rwa [hprod2] at hlim
  have hden_ne : (∏ k : Fin d, (-(θ k))⁻¹) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ inv_ne_zero (neg_pos.mpr (hθ k)).ne'
  rw [show (fun n ↦ gradThetaCGF d θ (M_seq n) j) =
      fun n ↦ (∫ t, t j * Real.exp (natLinearForm d θ (M_seq n) t) ∂(orthantLebesgue d)) /
        laplaceTransform d θ (M_seq n) from
    funext fun n ↦ gradThetaCGF_apply_of_mem_omegaFull (hM_mem n) j]
  have hdiv := hnum_lim.div (tendsto_laplaceTransform_of_tendsto_zero hθ hM_mem hM_lim) hden_ne
  rwa [mul_div_cancel_right₀ _ hden_ne, inv_neg] at hdiv

/-- Squared Euclidean norm limit (`\label{eq_nabla_theta_KT}`,
`truncated_multivariate_normal_TEST_v6.tex:866`):
$\|\nabla_{\boldsymbol{\theta}} K_T(\boldsymbol{\theta}, \boldsymbol{\Theta}_n)\|^2 \to
\sum_{j=1}^d \theta_j^{-2}$. -/
theorem tendsto_gradThetaCGF_normSq {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : ∀ i, θ i < 0) {M_seq : ℕ → SymMat d}
    (hM_mem : ∀ n, (θ, M_seq n) ∈ omegaFull d) (hM_lim : Tendsto M_seq atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖gradThetaCGF d θ (M_seq n)‖ ^ 2) atTop
      (𝓝 (∑ j : Fin d, (θ j)⁻¹ ^ 2)) := by
  simp_rw [norm_gradThetaCGF_sq]
  refine tendsto_finset_sum Finset.univ fun j _ ↦ ?_
  simpa [neg_sq] using (tendsto_gradThetaCGF_apply hθ hM_mem hM_lim j).pow 2

/-- Inner-product limit $\boldsymbol{\theta}' \nabla_{\boldsymbol{\theta}}
K_T(\boldsymbol{\theta}, \boldsymbol{\Theta}_n) \to -d$
(`truncated_multivariate_normal_TEST_v6.tex:871`). -/
theorem tendsto_inner_theta_gradThetaCGF {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : ∀ i, θ i < 0) {M_seq : ℕ → SymMat d}
    (hM_mem : ∀ n, (θ, M_seq n) ∈ omegaFull d) (hM_lim : Tendsto M_seq atTop (𝓝 0)) :
    Tendsto (fun n ↦ ⟪θ, gradThetaCGF d θ (M_seq n)⟫) atTop (𝓝 (-(d : ℝ))) := by
  rw [show (fun n ↦ ⟪θ, gradThetaCGF d θ (M_seq n)⟫) =
      fun n ↦ ∑ j : Fin d, θ j * gradThetaCGF d θ (M_seq n) j by
    ext n; rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring]
  have hsum := tendsto_finset_sum Finset.univ
    (f := fun j n ↦ θ j * gradThetaCGF d θ (M_seq n) j) (a := fun j ↦ θ j * -(θ j)⁻¹)
    fun j _ ↦ tendsto_const_nhds.mul (tendsto_gradThetaCGF_apply hθ hM_mem hM_lim j)
  have heval : (∑ j : Fin d, θ j * -(θ j)⁻¹) = -(d : ℝ) := by
    simp [fun j : Fin d ↦ show θ j * -(θ j)⁻¹ = -1 by rw [mul_neg, mul_inv_cancel₀ (hθ j).ne]]
  rwa [heval] at hsum

/-- Matrix gradient entrywise limit
$(\nabla_{\boldsymbol{\Theta}} K_T(\boldsymbol{\theta}, \boldsymbol{\Theta}_n))_{i,j} \to
-(1 + \delta_{i,j})\theta_i^{-1}\theta_j^{-1}$
(`truncated_multivariate_normal_TEST_v6.tex:886-888`). -/
theorem tendsto_gradMatCGF_apply {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : ∀ i, θ i < 0) {M_seq : ℕ → SymMat d}
    (hM_mem : ∀ n, (θ, M_seq n) ∈ omegaFull d) (hM_lim : Tendsto M_seq atTop (𝓝 0))
    (i j : Fin d) :
    Tendsto (fun n ↦ gradMatCGF d θ (M_seq n) i j) atTop
      (𝓝 (-((if i = j then (2 : ℝ) else 1) * (θ i)⁻¹ * (θ j)⁻¹))) := by
  let m : Fin d → ℕ := fun k ↦ (if k = i then 1 else 0) + (if k = j then 1 else 0)
  have hm : ∀ k, m k ≤ 2 := fun k ↦ by dsimp only [m]; split_ifs <;> norm_num
  have hprod1 : ∀ t : EuclideanSpace ℝ (Fin d), (∏ k : Fin d, t k ^ m k) = t i * t j := fun t ↦ by
    simp only [m, pow_add, Finset.prod_mul_distrib, prod_pow_ite_one]
  have hprod2 : (∏ k : Fin d, (if m k = 2 then (2 : ℝ) else 1) * (-(θ k))⁻¹ ^ m k) =
      (if i = j then (2 : ℝ) else 1) * (-(θ i))⁻¹ * (-(θ j))⁻¹ := by
    by_cases hij : i = j
    · subst hij; rw [Finset.prod_eq_single i] <;> simp +contextual [m, sq, mul_assoc]
    · have hj_mem : j ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
      have hrest : (∏ k ∈ (Finset.univ.erase i).erase j,
          (if m k = 2 then (2 : ℝ) else 1) * (-(θ k))⁻¹ ^ m k) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by
          simp [m, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk), Finset.ne_of_mem_erase hk]
      rw [hrest]; simp [m, hij, Ne.symm hij]
  have hnum_lim : Tendsto
      (fun n ↦ ∫ t, (t i * t j) * Real.exp (natLinearForm d θ (M_seq n) t) ∂(orthantLebesgue d))
      atTop (𝓝 (((if i = j then (2 : ℝ) else 1) * (-(θ i))⁻¹ * (-(θ j))⁻¹) *
        ∏ k : Fin d, (-(θ k))⁻¹)) := by
    have hlim := tendsto_integral_pow_mul_exp_natLinearForm hθ hM_mem hM_lim m hm
    simp_rw [hprod1] at hlim; rwa [hprod2] at hlim
  have hden_ne : (∏ k : Fin d, (-(θ k))⁻¹) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ inv_ne_zero (neg_pos.mpr (hθ k)).ne'
  rw [show (fun n ↦ gradMatCGF d θ (M_seq n) i j) =
      fun n ↦
        -((∫ t, (t i * t j) * Real.exp (natLinearForm d θ (M_seq n) t) ∂(orthantLebesgue d)) /
          laplaceTransform d θ (M_seq n)) from
    funext fun n ↦ gradMatCGF_apply_of_mem_omegaFull (hM_mem n) i j]
  have hden_lim := tendsto_laplaceTransform_of_tendsto_zero hθ hM_mem hM_lim
  have hdiv := (hnum_lim.div hden_lim hden_ne).neg
  convert hdiv using 2; rw [mul_div_cancel_right₀ _ hden_ne]; ring

/-- Squared Frobenius norm limit (`\label{eq_nabla_Theta_KT}`,
`truncated_multivariate_normal_TEST_v6.tex:892`):
$\|\nabla_{\boldsymbol{\Theta}} K_T(\boldsymbol{\theta}, \boldsymbol{\Theta}_n)\|_F^2 \to
\left(\sum_{j=1}^d \theta_j^{-2}\right)^2 + 3 \sum_{j=1}^d \theta_j^{-4}$. -/
theorem tendsto_frobNormSq_gradMatCGF {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : ∀ i, θ i < 0) {M_seq : ℕ → SymMat d}
    (hM_mem : ∀ n, (θ, M_seq n) ∈ omegaFull d) (hM_lim : Tendsto M_seq atTop (𝓝 0)) :
    Tendsto (fun n ↦ frobNormSq (gradMatCGF d θ (M_seq n))) atTop
      (𝓝 ((∑ j : Fin d, (θ j)⁻¹ ^ 2) ^ 2 + 3 * ∑ j : Fin d, (θ j)⁻¹ ^ 4)) := by
  rw [show (fun n ↦ frobNormSq (gradMatCGF d θ (M_seq n))) =
      fun n ↦ ∑ i : Fin d, ∑ j : Fin d, gradMatCGF d θ (M_seq n) i j ^ 2 from
    funext fun n ↦ frobNormSq_eq_sum_sq_of_isSymm (gradMatCGF_isSymm d θ (M_seq n))]
  have hsum := tendsto_finset_sum Finset.univ fun i _ ↦
    tendsto_finset_sum Finset.univ fun j _ ↦
      (tendsto_gradMatCGF_apply hθ hM_mem hM_lim i j).pow 2
  have heval : (∑ i : Fin d, ∑ j : Fin d,
      (-((if i = j then (2 : ℝ) else 1) * (θ i)⁻¹ * (θ j)⁻¹)) ^ 2) =
      (∑ j : Fin d, (θ j)⁻¹ ^ 2) ^ 2 + 3 * ∑ j : Fin d, (θ j)⁻¹ ^ 4 := by
    have hterm : ∀ i j : Fin d,
        (-((if i = j then (2 : ℝ) else 1) * (θ i)⁻¹ * (θ j)⁻¹)) ^ 2 =
          (θ i)⁻¹ ^ 2 * (θ j)⁻¹ ^ 2 + if i = j then 3 * (θ i)⁻¹ ^ 4 else 0 := by
      intro i j; split_ifs with hij <;> [subst hij; skip] <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ← Finset.mul_sum, ← Finset.sum_mul, sq]
    simp only [↓reduceIte, Finset.mul_sum]
  rwa [heval] at hsum

/-- Full gradient norm squared limit (`truncated_multivariate_normal_TEST_v6.tex:897`). -/
theorem tendsto_cgfGradNormSq {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : ∀ i, θ i < 0) {M_seq : ℕ → SymMat d}
    (hM_mem : ∀ n, (θ, M_seq n) ∈ omegaFull d) (hM_lim : Tendsto M_seq atTop (𝓝 0)) :
    Tendsto (fun n ↦ cgfGradNormSq d θ (M_seq n)) atTop
      (𝓝 ((∑ j : Fin d, (θ j)⁻¹ ^ 2) + (∑ j : Fin d, (θ j)⁻¹ ^ 2) ^ 2 +
        3 * ∑ j : Fin d, (θ j)⁻¹ ^ 4)) := by
  simp_rw [cgfGradNormSq_def]
  simpa [add_assoc] using (tendsto_gradThetaCGF_normSq hθ hM_mem hM_lim).add
    (tendsto_frobNormSq_gradMatCGF hθ hM_mem hM_lim)

/-! ### Non-Steepness Theorem -/

/-- The all-`(-1)` vector in $\mathbb{R}^d$. -/
noncomputable def negOnesVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun _ ↦ (-1 : ℝ)

@[simp] theorem negOnesVec_apply (d : ℕ) (i : Fin d) : negOnesVec d i = -1 := by rw [negOnesVec]

/-- Positive definite sequence $\boldsymbol{\Theta}_n = \frac{1}{n + 1} \mathbf{I}_d$. -/
noncomputable def invNatIdMat (d n : ℕ) : SymMat d :=
  mkSymMat (((1 : ℝ) / ((n : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (Matrix.isSymm_one.smul _)

theorem coe_invNatIdMat (d n : ℕ) :
    ((invNatIdMat d n : SymMat d) : Matrix (Fin d) (Fin d) ℝ) =
      ((1 : ℝ) / ((n : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [invNatIdMat, coe_mkSymMat]

/-- Each `(negOnesVec d, invNatIdMat d n)` lies in $\mathcal{D}_d$ (denoted $\Omega_d$ in earlier
versions). -/
theorem mem_omegaFull_negOnesVec_invNatIdMat (d n : ℕ) :
    (negOnesVec d, invNatIdMat d n) ∈ omegaFull d := by
  rw [mem_omegaFull_iff, coe_invNatIdMat]; exact Matrix.PosDef.one.smul (by positivity)

/-- $\boldsymbol{\Theta}_n = \frac{1}{n + 1} \mathbf{I}_d \to \mathbf{0}$ as $n \to \infty$. -/
theorem tendsto_invNatIdMat_zero (d : ℕ) : Tendsto (invNatIdMat d) atTop (𝓝 0) := by
  rw [tendsto_subtype_rng, ZeroMemClass.coe_zero]; simp_rw [coe_invNatIdMat]
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const
    (1 : Matrix (Fin d) (Fin d) ℝ)

/-- For $d \ge 1$ and every $n$,
$(\mathbf{-1}, -\frac{1}{n + 1}\mathbf{I}_d) \notin \mathcal{D}$. -/
theorem not_mem_naturalParamSpace_neg_invNatIdMat {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (negOnesVec d, -(invNatIdMat d n)) ∉ naturalParamSpace d := by
  rw [mem_naturalParamSpace_iff]; intro hint
  let i0 : Fin d := ⟨0, hd⟩; let c : ℝ := (n : ℝ) + 1
  have hc_pos : 0 < c := by positivity
  let R : ℝ := c * (1 + 2 * (d : ℝ))
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  let box : Fin d → Set ℝ := fun k ↦ if k = i0 then Ioi R else Ioo 1 2
  let S : Set (EuclideanSpace ℝ (Fin d)) := e ⁻¹' (Set.univ.pi box)
  have he_app : ∀ (t : EuclideanSpace ℝ (Fin d)) (k : Fin d), e t k = t.ofLp k := fun _ _ ↦ rfl
  have hS_sub : S ⊆ posOrthant d := fun t ht ↦ mem_posOrthant_iff.mpr fun k ↦ by
    have hk := mem_univ_pi.mp ht k; rw [he_app] at hk; dsimp only [box] at hk
    split_ifs at hk with hki
    · exact (mul_pos hc_pos (by positivity)).trans hk
    · exact zero_lt_one.trans hk.1
  have hbox_meas : MeasurableSet (Set.univ.pi box) :=
    MeasurableSet.univ_pi fun k ↦ by dsimp only [box]; split_ifs <;> measurability
  have hS_meas : MeasurableSet S := hbox_meas.preimage e.measurable
  have hS_sub_level : S ⊆ {t | (1 : ℝ) ≤ ‖Real.exp (natLinearForm d (negOnesVec d)
      (-(invNatIdMat d n)) t)‖} := by
    intro t ht
    change (1 : ℝ) ≤ ‖Real.exp (natLinearForm d (negOnesVec d) (-(invNatIdMat d n)) t)‖
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    refine Real.one_le_exp ?_
    rw [natLinearForm_eq_sum]
    have hdiag : (∑ i : Fin d, ∑ j : Fin d,
        ((-(invNatIdMat d n) : SymMat d) : Matrix (Fin d) (Fin d) ℝ) i j * t i * t j) =
        -(c⁻¹ * ∑ i : Fin d, t i ^ 2) := by
      rw [show ((-(invNatIdMat d n) : SymMat d) : Matrix (Fin d) (Fin d) ℝ) =
          -((1 / c) • (1 : Matrix (Fin d) (Fin d) ℝ)) by
        change -((invNatIdMat d n : SymMat d) : Matrix (Fin d) (Fin d) ℝ) = _; rw [coe_invNatIdMat]]
      simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, neg_mul,
        Finset.sum_neg_distrib, Finset.mul_sum]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [Finset.sum_eq_single i]
      · simp [sq]; ring
      · intro j _ hj; simp [hj.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hdiag, sub_neg_eq_add,
      show (∑ i : Fin d, negOnesVec d i * t i) = ∑ i : Fin d, -t i from
        Finset.sum_congr rfl fun i _ ↦ by simp,
      Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have hi0_bound : 2 * (d : ℝ) ≤ -t i0 + c⁻¹ * t i0 ^ 2 := by
      have hti0 : R < t.ofLp i0 := by
        have h0 := mem_univ_pi.mp ht i0; rw [he_app] at h0; simpa [box] using h0
      dsimp only [R] at hti0
      have hc_ge1 : (1 : ℝ) ≤ c := by dsimp only [c]; linarith
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have ht_ge1 : (1 : ℝ) ≤ t.ofLp i0 := by nlinarith
      have hstep : 1 + 2 * (d : ℝ) ≤ c⁻¹ * t.ofLp i0 := by rw [le_inv_mul_iff₀ hc_pos]; linarith
      have h2 : 2 * (d : ℝ) ≤ (c⁻¹ * t.ofLp i0 - 1) * t.ofLp i0 := by nlinarith
      linarith [show (c⁻¹ * t.ofLp i0 - 1) * t.ofLp i0 = -t.ofLp i0 + c⁻¹ * t.ofLp i0 ^ 2 by ring]
    have hrest_bound : -(2 * (d : ℝ)) ≤ ∑ k ∈ Finset.univ.erase i0, (-t k + c⁻¹ * t k ^ 2) := by
      calc -(2 * (d : ℝ)) ≤ ∑ _k ∈ Finset.univ.erase i0, (-2 : ℝ) := by
            simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd]; linarith
        _ ≤ ∑ k ∈ Finset.univ.erase i0, (-t k + c⁻¹ * t k ^ 2) :=
            Finset.sum_le_sum fun k hk ↦ by
              have htk : t.ofLp k ∈ Ioo (1 : ℝ) 2 := by
                have h0 := mem_univ_pi.mp ht k; rw [he_app] at h0
                simpa [box, Finset.ne_of_mem_erase hk] using h0
              linarith [htk.2, mul_nonneg (inv_nonneg.mpr hc_pos.le) (sq_nonneg (t.ofLp k))]
    linarith
  have hS_inf : orthantLebesgue d S = ⊤ := by
    rw [orthantLebesgue_def, Measure.restrict_apply hS_meas, inter_eq_left.mpr hS_sub,
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
        hbox_meas.nullMeasurableSet, volume_pi_pi,
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ volume (box k)) (Finset.mem_univ i0)]
    simp only [box, ↓reduceIte, Real.volume_Ioi, ENNReal.top_mul']
    have hprod_ne : (∏ k ∈ Finset.univ.erase i0,
        volume (if k = i0 then Ioi R else Ioo (1 : ℝ) 2)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k hk ↦ by
        rw [ite_eq_right fun h ↦ False.elim (Finset.ne_of_mem_erase hk h), Real.volume_Ioo]
        norm_num
    simp [hprod_ne]
  exact (hS_inf ▸ measure_mono hS_sub_level).not_gt (by simpa using hint.measure_ge_lt_top one_pos)

/-- For $d \ge 1$, $(\mathbf{-1}, \mathbf{0}) \in \partial\Omega$. -/
theorem mem_frontier_paramInterior_negOnesVec_zero {d : ℕ} (hd : 1 ≤ d) :
    (negOnesVec d, (0 : SymMat d)) ∈ frontier (paramInterior d) := by
  rw [frontier, Set.mem_sdiff]
  refine ⟨mem_closure_of_tendsto
      (by rw [nhds_prod_eq]; exact tendsto_const_nhds.prodMk (tendsto_invNatIdMat_zero d))
      (Eventually.of_forall fun n ↦
        omegaFull_subset_paramInterior d (mem_omegaFull_negOnesVec_invNatIdMat d n)),
    fun hint_mem ↦ ?_⟩
  have hmem_int : (negOnesVec d, (0 : SymMat d)) ∈ paramInterior d := interior_subset hint_mem
  rw [mem_paramInterior_iff, mem_interior_iff_mem_nhds] at hmem_int
  have hlim_neg : Tendsto (fun n ↦ (negOnesVec d, -(invNatIdMat d n))) atTop
      (𝓝 (negOnesVec d, (0 : SymMat d))) := by
    rw [show (0 : SymMat d) = -(0 : SymMat d) from neg_zero.symm, nhds_prod_eq]
    exact tendsto_const_nhds.prodMk (tendsto_invNatIdMat_zero d).neg
  obtain ⟨n, hn⟩ := (hlim_neg.eventually hmem_int).exists
  exact not_mem_naturalParamSpace_neg_invNatIdMat hd n hn

/-- For $d \ge 1$, $(\mathbf{-1}, \mathbf{0}) \in \mathcal{D} \cap \partial\Omega$. -/
theorem mem_naturalParamSpace_inter_frontier_paramInterior_negOnesVec_zero
    {d : ℕ} (hd : 1 ≤ d) :
    (negOnesVec d, (0 : SymMat d)) ∈ naturalParamSpace d ∩ frontier (paramInterior d) := by
  refine ⟨?_, mem_frontier_paramInterior_negOnesVec_zero hd⟩
  rw [mem_naturalParamSpace_iff]
  have hint := (integrable_and_integral_pow_mul_exp_inner_orthant
    (θ := negOnesVec d) (fun _ ↦ by simp) 0 (fun _ ↦ by norm_num)).1
  have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (natLinearForm d (negOnesVec d) (0 : SymMat d) w)) =
      fun w : EuclideanSpace ℝ (Fin d) ↦
        (∏ k : Fin d, w k ^ (0 : Fin d → ℕ) k) * Real.exp ⟪negOnesVec d, w⟫ := by
    funext w
    simp only [natLinearForm_def, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply,
      inner_zero_right, sub_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]
  rw [heq]
  exact hint

/-- Sequential refutation helper for pointwise steepness at `p0`. -/
private lemma not_isSteepAt_of_seq {d : ℕ}
    {p0 : EuclideanSpace ℝ (Fin d) × SymMat d}
    {p_seq : ℕ → EuclideanSpace ℝ (Fin d) × SymMat d}
    (hp_mem : ∀ n, p_seq n ∈ paramInterior d)
    (hp_lim : Tendsto p_seq atTop (𝓝 p0))
    {L : ℝ} (hgrad_lim : Tendsto (fun n ↦ cgfGradNormSq d (p_seq n).1 (p_seq n).2) atTop (𝓝 L)) :
    ¬ IsSteepAt d p0 := by
  intro hsteep
  have hwithin : Tendsto p_seq atTop (nhdsWithin p0 (paramInterior d)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_lim (Eventually.of_forall hp_mem)
  exact not_tendsto_atTop_of_tendsto_nhds hgrad_lim (hsteep.comp hwithin)

/-- Failure of steepness directly at the boundary point $(\mathbf{-1}, \mathbf{0})$. -/
theorem not_isSteepAt_negOnesVec_zero (d : ℕ) :
    ¬ IsSteepAt d (negOnesVec d, (0 : SymMat d)) :=
  not_isSteepAt_of_seq
    (fun n ↦ omegaFull_subset_paramInterior d (mem_omegaFull_negOnesVec_invNatIdMat d n))
    (by rw [nhds_prod_eq]; exact tendsto_const_nhds.prodMk (tendsto_invNatIdMat_zero d))
    (tendsto_cgfGradNormSq (θ := negOnesVec d) (fun _ ↦ by simp)
      (mem_omegaFull_negOnesVec_invNatIdMat d) (tendsto_invNatIdMat_zero d))

/-- **Theorem (`\label{thm_non_steep}`, Section 3 & Section 7.2)**: $\mathcal{P}_{\mathcal{D}}$ is
not steep ($d \ge 1$). -/
theorem not_isSteepExpFamily {d : ℕ} (hd : 1 ≤ d) : ¬ IsSteepExpFamily d := by
  refine not_isSteepExpFamily_of_seq (mem_frontier_paramInterior_negOnesVec_zero hd)
    (fun n ↦ omegaFull_subset_paramInterior d (mem_omegaFull_negOnesVec_invNatIdMat d n))
    (by rw [nhds_prod_eq]; exact tendsto_const_nhds.prodMk (tendsto_invNatIdMat_zero d))
    (tendsto_cgfGradNormSq (θ := negOnesVec d) (fun _ ↦ by simp)
      (mem_omegaFull_negOnesVec_invNatIdMat d) (tendsto_invNatIdMat_zero d))

/-- Erratum witness (`truncated_multivariate_normal_TEST_v6.tex:888`, earlier `v1` display $-1$):
for $d = 1$ and $\boldsymbol{\theta}_0 = (-1)$, diagonal entry $(0,0)$ tends to $-2 \ne -1$. -/
theorem erratum_diag_gradMatCGF_limit_d1 :
    Tendsto (fun n ↦ gradMatCGF 1 (negOnesVec 1) (invNatIdMat 1 n) 0 0) atTop (𝓝 (-2)) ∧
      (-2 : ℝ) ≠ -1 := by
  refine ⟨?_, by norm_num⟩
  simpa using tendsto_gradMatCGF_apply (θ := negOnesVec 1) (fun _ ↦ by simp)
    (mem_omegaFull_negOnesVec_invNatIdMat 1) (tendsto_invNatIdMat_zero 1) 0 0

/-- Erratum witness for `arXiv:2303.10287v3` (`truncated_multivariate_normal_TEST_v6.tex:888`):
for $d = 1$ and $\boldsymbol{\theta}_0 = (-1)$, diagonal entry $(0,0)$ tends to $-2$, refuting
both the `v1` display $-\theta_{0,i}^{-1}\theta_{0,j}^{-1} = -1$ and the `v3` display
$m_{i,j} = \theta_{0,i}^{-1}\theta_{0,j}^{-1} = 1$. -/
theorem erratum_diag_gradMatCGF_limit_d1_v3 :
    Tendsto (fun n ↦ gradMatCGF 1 (negOnesVec 1) (invNatIdMat 1 n) 0 0) atTop (𝓝 (-2)) ∧
      (-2 : ℝ) ≠ -1 ∧ (-2 : ℝ) ≠ 1 :=
  ⟨erratum_diag_gradMatCGF_limit_d1.1, by norm_num, by norm_num⟩

/-- Off-diagonal erratum witness for `arXiv:2303.10287v3`
(`truncated_multivariate_normal_TEST_v6.tex:888`): for $d = 2$ and $\boldsymbol{\theta}_0 =
(-1, -1)$, off-diagonal entry $(0,1)$ tends to $-1$, refuting the `v3` display
$m_{i,j} = \theta_{0,i}^{-1}\theta_{0,j}^{-1} = 1$ (which dropped the minus sign). -/
theorem erratum_offdiag_gradMatCGF_limit_d2_v3 :
    Tendsto (fun n ↦ gradMatCGF 2 (negOnesVec 2) (invNatIdMat 2 n) 0 1) atTop (𝓝 (-1)) ∧
      (-1 : ℝ) ≠ 1 := by
  refine ⟨?_, by norm_num⟩
  simpa using tendsto_gradMatCGF_apply (θ := negOnesVec 2) (fun _ ↦ by simp)
    (mem_omegaFull_negOnesVec_invNatIdMat 2) (tendsto_invNatIdMat_zero 2) 0 1

/-- Erratum witness (`\label{eq_nabla_Theta_KT}`,
`truncated_multivariate_normal_TEST_v6.tex:893, 897`): for $d = 1$ and
$\boldsymbol{\theta}_0 = (-1)$,
$\|\nabla_{\boldsymbol{\Theta}} K_T(\boldsymbol{\theta}, \boldsymbol{\Theta}_n)\|_F^2 \to
4 \ne 1$ and $\|\nabla_{\boldsymbol{\omega}} K_T\|^2 \to 5 \ne 2$. -/
theorem erratum_frobNormSq_limit_d1 :
    (Tendsto (fun n ↦ frobNormSq (gradMatCGF 1 (negOnesVec 1) (invNatIdMat 1 n))) atTop (𝓝 4) ∧
      (4 : ℝ) ≠ 1) ∧
    (Tendsto (fun n ↦ cgfGradNormSq 1 (negOnesVec 1) (invNatIdMat 1 n)) atTop (𝓝 5) ∧
      (5 : ℝ) ≠ 2) := by
  have hfrob := tendsto_frobNormSq_gradMatCGF (θ := negOnesVec 1) (fun _ ↦ by simp)
    (mem_omegaFull_negOnesVec_invNatIdMat 1) (tendsto_invNatIdMat_zero 1)
  have hfull := tendsto_cgfGradNormSq (θ := negOnesVec 1) (fun _ ↦ by simp)
    (mem_omegaFull_negOnesVec_invNatIdMat 1) (tendsto_invNatIdMat_zero 1)
  norm_num at hfrob hfull
  exact ⟨⟨hfrob, by norm_num⟩, ⟨hfull, by norm_num⟩⟩

end Papers.arxiv_2303_10287
