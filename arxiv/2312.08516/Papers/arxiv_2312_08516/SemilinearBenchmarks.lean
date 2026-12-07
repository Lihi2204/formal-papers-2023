module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Brugnano, Gianmarco Gurioli, Felice
   Iavernaro, "A shooting-Newton procedure for solving fractional terminal value problems",
   arXiv:2312.08516v5, https://arxiv.org/abs/2312.08516, DOI:
   https://doi.org/10.1016/j.amc.2024.129164. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2312_08516.DiscretizationDefs
public import Papers.arxiv_2312_08516.ShootingConvergence
public import Papers.arxiv_2312_08516.VariationalPerturbation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2312_08516.CaputoVolterra
import Papers.arxiv_2312_08516.MittagLefflerSemilinear
import Papers.arxiv_2312_08516.PiecewiseDecomposition
import Papers.arxiv_2312_08516.QuasiPolynomialFHBVM

/-!
# Parametric Semilinear Vector Benchmarks and Joint Multi-Dimensional Non-Vacuity

Formalizes the $2\nu$-dimensional coupled semilinear fractional benchmark family and proves
global well-posedness on $[0, 5]$ together with simultaneous multi-dimensional joint
satisfiability of the continuous and discretized shooting-Newton theory for `arXiv:2312.08516v5`
under standard Lean axioms:

- Block skew-symmetric linear coupling matrix `example6LinearMat`, inverse-index diagonal scaling
  `example6DiagInv`, componentwise cosine nonlinearity `example6Nonlinear`, coupled semilinear
  vector field `example6Field`, and reference initial state `example6Init` on
  `EuclideanSpace ℝ (Fin (2 * ν))`.
- Skew-symmetry, complex-structure square identity $L_\nu^2 = -I_{2\nu}$, Euclidean isometry,
  $C^\infty$ smoothness, Fréchet derivative operator-norm bounds, global Lipschitz continuity,
  genuine non-affinity for $1 \le \nu$ and $\kappa \neq 0$, and global Volterra/Caputo state,
  variational, and smooth initial-value well-posedness on $[0, 5]$ at $\alpha = 7 / 10$ and
  $\kappa = 1 / 20$.
- Simultaneous intended-domain non-vacuity across all non-degenerate dimensions $2\nu \ge 2$
  verifying Caputo TVP and variational satisfaction, terminal root well-posedness, local
  exponential and quadratic convergence of the full shooting-Newton iteration, local exponential
  convergence of both exact and degree-$2$ truncated Mittag-Leffler simplified shooting-Newton
  iterations, `FHBVM(22, 20)` stage contraction well-posedness, and nodal stopping error bounds.

## Main declarations

- `Papers.«arxiv-2312.08516».example6LinearMat`, `Papers.«arxiv-2312.08516».example6DiagInv`,
  `Papers.«arxiv-2312.08516».example6Nonlinear`, `Papers.«arxiv-2312.08516».example6Field`,
  `Papers.«arxiv-2312.08516».example6Init`.
- `Papers.«arxiv-2312.08516».example6LinearMat_transpose`,
  `Papers.«arxiv-2312.08516».example6LinearMat_sq`,
  `Papers.«arxiv-2312.08516».norm_toEuclideanCLM_example6LinearMat_apply`,
  `Papers.«arxiv-2312.08516».contDiff_example6Field`,
  `Papers.«arxiv-2312.08516».norm_fderiv_example6Nonlinear_le`,
  `Papers.«arxiv-2312.08516».lipschitzWith_example6Field`,
  `Papers.«arxiv-2312.08516».example6Field_not_affine`.
- `Papers.«arxiv-2312.08516».example6_global_wellPosed_on_five`,
  `Papers.«arxiv-2312.08516».example6_joint_nonvacuity`.

## Source correspondence

- `ShootingNewton5.tex` (`arXiv:2312.08516v5`):
  - Section 4.6, Example 6 (`\label{ex6}`, `\label{ex6y0}`, lines 869–896):
    `example6LinearMat`, `example6DiagInv`, `example6Nonlinear`, `example6Nonlinear_eq_diagInv`,
    `example6Field`, `example6Init`, `contDiff_example6Field`, `lipschitzWith_example6Field`,
    `example6Field_not_affine`, `example6_global_wellPosed_on_five`.
  - Simultaneous intended-domain non-vacuity for Sections 2–3 (`\label{wellposed}`,
    `\label{perron}`, `\label{quadratic}`, `\label{perron1}`, `\label{semilin}`, `\label{hPhi}`,
    `\label{fhbvm}`, `\label{erro}`): `example6_joint_nonvacuity`.
-/

public section

namespace Papers.arxiv_2312_08516

open Filter Finset MeasureTheory Metric Set
open scoped ContDiff Matrix NNReal Topology

/-! ### Coupled Semilinear Vector Family and Algebraic Identities -/

/-- Block skew-symmetric coupling matrix $L_\nu = \begin{pmatrix} 0 & I_\nu \\ -I_\nu & 0
\end{pmatrix} \in \mathbb{R}^{2\nu \times 2\nu}$. -/
noncomputable def example6LinearMat (ν : ℕ) : Matrix (Fin (2 * ν)) (Fin (2 * ν)) ℝ :=
  Matrix.of fun i j ↦ if i.1 + ν = j.1 then 1 else if j.1 + ν = i.1 then -1 else 0

/-- Definitional unfolding of `example6LinearMat`. -/
lemma example6LinearMat_def (ν : ℕ) : example6LinearMat ν =
    Matrix.of fun i j ↦ if i.1 + ν = j.1 then 1 else if j.1 + ν = i.1 then -1 else 0 := by rfl

/-- Entrywise evaluation of `example6LinearMat`. -/
@[simp, grind =] theorem example6LinearMat_apply (ν : ℕ) (i j : Fin (2 * ν)) :
    example6LinearMat ν i j =
      if i.1 + ν = j.1 then 1 else if j.1 + ν = i.1 then -1 else 0 := by rfl

/-- Skew-symmetry $L_\nu^\top = -L_\nu$ of `example6LinearMat`. -/
@[simp] theorem example6LinearMat_transpose (ν : ℕ) :
    (example6LinearMat ν)ᵀ = -example6LinearMat ν := by
  ext i j; have := i.2; have := j.2
  simp only [Matrix.transpose_apply, Matrix.neg_apply, example6LinearMat_apply]
  split_ifs <;> (try omega) <;> ring

/-- Complex-structure identity $L_\nu^2 = -I_{2\nu}$ for `example6LinearMat`. -/
@[simp] theorem example6LinearMat_sq (ν : ℕ) :
    example6LinearMat ν ^ 2 = -(1 : Matrix (Fin (2 * ν)) (Fin (2 * ν)) ℝ) := by
  rw [sq]; ext i j; have := i.2; have := j.2; rw [Matrix.mul_apply, Matrix.neg_apply]
  by_cases hi : i.1 < ν
  · let k₀ : Fin (2 * ν) := ⟨i.1 + ν, by omega⟩
    rw [Finset.sum_eq_single k₀]
    · have h1 : example6LinearMat ν i k₀ = 1 := by simp [k₀]
      have h2 : example6LinearMat ν k₀ j = if i = j then -1 else 0 := by
        rw [example6LinearMat_apply]; by_cases hij : i = j
        · subst hij; split_ifs <;> dsimp [k₀] at * <;> omega
        · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
          split_ifs <;> dsimp [k₀] at * <;> omega
      rw [h1, h2, one_mul]; by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Matrix.one_apply_ne hij]
    · intro k _ hk
      simp [example6LinearMat_apply, show i.1 + ν ≠ k.1 from fun h ↦ hk (Fin.ext h.symm),
        show k.1 + ν ≠ i.1 by omega]
    · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
  · let k₀ : Fin (2 * ν) := ⟨i.1 - ν, by omega⟩
    rw [Finset.sum_eq_single k₀]
    · have h1 : example6LinearMat ν i k₀ = -1 := by
        rw [example6LinearMat_apply]; split_ifs <;> dsimp [k₀] at * <;> omega
      have h2 : example6LinearMat ν k₀ j = if i = j then 1 else 0 := by
        rw [example6LinearMat_apply]; by_cases hij : i = j
        · subst hij; split_ifs <;> dsimp [k₀] at * <;> omega
        · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
          split_ifs <;> dsimp [k₀] at * <;> omega
      rw [h1, h2]; by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Matrix.one_apply_ne hij]
    · intro k _ hk
      simp [example6LinearMat_apply, show i.1 + ν ≠ k.1 by omega,
        show k.1 + ν ≠ i.1 from fun h ↦ hk (Fin.ext (by dsimp [k₀]; omega))]
    · intro hmem; exact absurd (Finset.mem_univ k₀) hmem

private lemma example6LinearMat_mem_unitaryGroup (ν : ℕ) :
    example6LinearMat ν ∈ Matrix.unitaryGroup (Fin (2 * ν)) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : star (example6LinearMat ν) = -example6LinearMat ν := by
    change (example6LinearMat ν)ᴴ = -example6LinearMat ν
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, example6LinearMat_transpose]
  rw [hstar, mul_neg, ← sq, example6LinearMat_sq, neg_neg]

/-- `example6LinearMat ν` acts as a Euclidean norm isometry on
`EuclideanSpace ℝ (Fin (2 * ν))`. -/
theorem norm_toEuclideanCLM_example6LinearMat_apply (ν : ℕ)
    (v : EuclideanSpace ℝ (Fin (2 * ν))) :
    ‖Matrix.toEuclideanCLM (n := Fin (2 * ν)) (𝕜 := ℝ) (example6LinearMat ν) v‖ = ‖v‖ := by
  let U : Matrix.unitaryGroup (Fin (2 * ν)) ℝ :=
    ⟨example6LinearMat ν, example6LinearMat_mem_unitaryGroup ν⟩
  have heq : Matrix.toEuclideanCLM (n := Fin (2 * ν)) (𝕜 := ℝ) (example6LinearMat ν) v =
      Matrix.UnitaryGroup.toLinearIsometryEquiv U v := by
    apply WithLp.ofLp_injective
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  rw [heq]; exact (Matrix.UnitaryGroup.toLinearIsometryEquiv U).norm_map v

/-- Operator-norm bound `‖Matrix.toEuclideanCLM (example6LinearMat ν)‖ ≤ 1` across all `ν : ℕ`. -/
theorem norm_toEuclideanCLM_example6LinearMat_le_one (ν : ℕ) :
    ‖Matrix.toEuclideanCLM (n := Fin (2 * ν)) (𝕜 := ℝ) (example6LinearMat ν)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [norm_toEuclideanCLM_example6LinearMat_apply, one_mul]

/-- Exact unit operator norm `‖Matrix.toEuclideanCLM (example6LinearMat ν)‖ = 1` when `1 ≤ ν`. -/
theorem norm_toEuclideanCLM_example6LinearMat_eq_one {ν : ℕ} (hν : 1 ≤ ν) :
    ‖Matrix.toEuclideanCLM (n := Fin (2 * ν)) (𝕜 := ℝ) (example6LinearMat ν)‖ = 1 := by
  refine le_antisymm (norm_toEuclideanCLM_example6LinearMat_le_one ν) ?_
  let e₀ : EuclideanSpace ℝ (Fin (2 * ν)) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hle := ContinuousLinearMap.le_opNorm
    (Matrix.toEuclideanCLM (n := Fin (2 * ν)) (𝕜 := ℝ) (example6LinearMat ν)) e₀
  rwa [norm_toEuclideanCLM_example6LinearMat_apply, he₀, mul_one] at hle

/-- Inverse-index diagonal scaling matrix $D_\nu = \mathrm{diag}(1, 2, \dots, 2\nu)^{-1}$. -/
noncomputable def example6DiagInv (ν : ℕ) : Matrix (Fin (2 * ν)) (Fin (2 * ν)) ℝ :=
  Matrix.diagonal fun i : Fin (2 * ν) ↦ (((i : ℕ) : ℝ) + 1)⁻¹

/-- Definitional unfolding of `example6DiagInv`. -/
lemma example6DiagInv_def (ν : ℕ) :
    example6DiagInv ν = Matrix.diagonal fun i : Fin (2 * ν) ↦ (((i : ℕ) : ℝ) + 1)⁻¹ := by rfl

/-- Entrywise evaluation of `example6DiagInv`. -/
@[simp, grind =] theorem example6DiagInv_apply (ν : ℕ) (i j : Fin (2 * ν)) :
    example6DiagInv ν i j = if i = j then (((i : ℕ) : ℝ) + 1)⁻¹ else 0 := by
  rw [example6DiagInv_def, Matrix.diagonal_apply]

/-- Componentwise cosine nonlinearity $y \mapsto \kappa \cos(D_\nu y)$ on
`EuclideanSpace ℝ (Fin (2 * ν))`. -/
noncomputable def example6Nonlinear (ν : ℕ) (κ : ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * ν))) : EuclideanSpace ℝ (Fin (2 * ν)) :=
  WithLp.toLp 2 fun i : Fin (2 * ν) ↦ κ * Real.cos ((((i : ℕ) : ℝ) + 1)⁻¹ * y.ofLp i)

/-- Definitional unfolding of `example6Nonlinear`. -/
lemma example6Nonlinear_def (ν : ℕ) (κ : ℝ) : example6Nonlinear ν κ = fun y ↦
    WithLp.toLp 2 fun i : Fin (2 * ν) ↦ κ * Real.cos ((((i : ℕ) : ℝ) + 1)⁻¹ * y.ofLp i) := by rfl

/-- Coordinatewise evaluation of `example6Nonlinear`. -/
@[simp, grind =] theorem example6Nonlinear_ofLp (ν : ℕ) (κ : ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * ν))) (i : Fin (2 * ν)) :
    (example6Nonlinear ν κ y).ofLp i = κ * Real.cos ((((i : ℕ) : ℝ) + 1)⁻¹ * y.ofLp i) := by rfl

/-- Equivalence of `example6Nonlinear` with componentwise cosine applied to
`(example6DiagInv ν).mulVec y.ofLp`. -/
theorem example6Nonlinear_eq_diagInv (ν : ℕ) (κ : ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * ν))) (i : Fin (2 * ν)) :
    (example6Nonlinear ν κ y).ofLp i = κ * Real.cos (((example6DiagInv ν).mulVec y.ofLp) i) := by
  rw [example6Nonlinear_ofLp, example6DiagInv_def, Matrix.mulVec_diagonal]

/-- Coupled $2\nu$-dimensional semilinear vector field
$f_{\nu, \kappa}(y) = L_\nu y + \kappa \cos(D_\nu y)$. -/
noncomputable def example6Field (ν : ℕ) (κ : ℝ) :
    EuclideanSpace ℝ (Fin (2 * ν)) → EuclideanSpace ℝ (Fin (2 * ν)) :=
  semilinearField (example6LinearMat ν) (example6Nonlinear ν κ)

/-- Definitional unfolding of `example6Field`. -/
lemma example6Field_def (ν : ℕ) (κ : ℝ) :
    example6Field ν κ = semilinearField (example6LinearMat ν) (example6Nonlinear ν κ) := by rfl

/-- Pointwise evaluation of `example6Field`. -/
@[simp, grind =] theorem example6Field_apply (ν : ℕ) (κ : ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * ν))) :
    example6Field ν κ y =
      Matrix.toEuclideanCLM (n := Fin (2 * ν)) (𝕜 := ℝ) (example6LinearMat ν) y +
        example6Nonlinear ν κ y := by
  rw [example6Field_def, semilinearField_apply]

/-- Reference initial state $(y_0)_i = \frac{1}{i + 1} \cos\left(\frac{i \pi}{\nu}\right)$ for
$0$-based coordinates $i \in \{0, \dots, 2\nu - 1\}$. -/
noncomputable def example6Init (ν : ℕ) : EuclideanSpace ℝ (Fin (2 * ν)) :=
  WithLp.toLp 2 fun i : Fin (2 * ν) ↦
    (((i : ℕ) : ℝ) + 1)⁻¹ * Real.cos (((i : ℕ) : ℝ) * Real.pi / (ν : ℝ))

/-- Definitional unfolding of `example6Init`. -/
lemma example6Init_def (ν : ℕ) : example6Init ν = WithLp.toLp 2 fun i : Fin (2 * ν) ↦
    (((i : ℕ) : ℝ) + 1)⁻¹ * Real.cos (((i : ℕ) : ℝ) * Real.pi / (ν : ℝ)) := by rfl

/-- Coordinatewise evaluation of `example6Init`. -/
@[simp, grind =] theorem example6Init_ofLp (ν : ℕ) (i : Fin (2 * ν)) :
    (example6Init ν).ofLp i =
      (((i : ℕ) : ℝ) + 1)⁻¹ * Real.cos (((i : ℕ) : ℝ) * Real.pi / (ν : ℝ)) := by rfl

/-! ### Smoothness, Lipschitz Bounds, Non-Affinity, and Well-Posedness on `[0, 5]` -/

private lemma euclidean_eq_sum_single {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    v = ∑ i : Fin m, (v.ofLp i) • EuclideanSpace.single i (1 : ℝ) := by
  apply WithLp.ofLp_injective; ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · symm; change (v.ofLp j • Pi.single j (1 : ℝ)) j = v.ofLp j; simp
  · intro i _ hij; change (v.ofLp i • Pi.single i (1 : ℝ)) j = 0
    simp [Pi.single_eq_of_ne hij.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma example6Nonlinear_eq_sum (ν : ℕ) (κ : ℝ) (y : EuclideanSpace ℝ (Fin (2 * ν))) :
    example6Nonlinear ν κ y = ∑ i : Fin (2 * ν),
      (κ * Real.cos ((((i : ℕ) : ℝ) + 1)⁻¹ * EuclideanSpace.proj (𝕜 := ℝ) i y)) •
        EuclideanSpace.single i (1 : ℝ) :=
  euclidean_eq_sum_single (example6Nonlinear ν κ y)

/-- Smoothness ($C^\infty$) of `example6Nonlinear ν κ` on `EuclideanSpace ℝ (Fin (2 * ν))`. -/
theorem contDiff_example6Nonlinear (ν : ℕ) (κ : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (example6Nonlinear ν κ) := by
  rw [funext (example6Nonlinear_eq_sum ν κ)]
  refine ContDiff.sum fun i _ ↦ ?_
  have harg : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω)
      (fun y : EuclideanSpace ℝ (Fin (2 * ν)) ↦
        (((i : ℕ) : ℝ) + 1)⁻¹ * EuclideanSpace.proj (𝕜 := ℝ) i y) :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (contDiff_const.mul (Real.contDiff_cos.comp harg)).smul contDiff_const

/-- Smoothness ($C^\infty$) of `example6Field ν κ` on `EuclideanSpace ℝ (Fin (2 * ν))`. -/
theorem contDiff_example6Field (ν : ℕ) (κ : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (example6Field ν κ) := by
  rw [example6Field_def, semilinearField_def]
  exact (Matrix.toEuclideanCLM (n := Fin (2 * ν)) (𝕜 := ℝ)
    (example6LinearMat ν)).contDiff.add (contDiff_example6Nonlinear ν κ)

/-- Uniform Fréchet derivative norm bound `‖fderiv ℝ (example6Nonlinear ν κ) y‖ ≤ |κ|`. -/
theorem norm_fderiv_example6Nonlinear_le (ν : ℕ) (κ : ℝ) (y : EuclideanSpace ℝ (Fin (2 * ν))) :
    ‖fderiv ℝ (example6Nonlinear ν κ) y‖ ≤ |κ| := by
  let L := fderiv ℝ (example6Nonlinear ν κ) y
  have hg := ((contDiff_example6Nonlinear ν κ).differentiable (by simp) y).hasFDerivAt
  refine ContinuousLinearMap.opNorm_le_bound L (abs_nonneg κ) fun v ↦ ?_
  have hcoord : ∀ i : Fin (2 * ν), ‖(L v).ofLp i‖ ≤ |κ| * ‖v.ofLp i‖ := fun i ↦ by
    let πi : EuclideanSpace ℝ (Fin (2 * ν)) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    let c : ℝ := (((i : ℕ) : ℝ) + 1)⁻¹
    have h1 : HasFDerivAt (fun z ↦ πi (example6Nonlinear ν κ z)) (πi.comp L) y :=
      πi.hasFDerivAt.comp y hg
    have hlin : HasFDerivAt (fun z ↦ c * πi z) (c • πi) y :=
      (πi.hasFDerivAt.const_mul c).congr_fderiv (by ext; simp [smul_eq_mul])
    have hcos : HasDerivAt (fun t : ℝ ↦ κ * Real.cos t) (-(κ * Real.sin (c * πi y))) (c * πi y) :=
      by simpa [mul_neg] using (Real.hasDerivAt_cos (c * πi y)).const_mul κ
    have h2 : HasFDerivAt (fun z ↦ πi (example6Nonlinear ν κ z))
        ((-(κ * Real.sin (c * πi y)) * c) • πi) y := by
      refine ((hcos.comp_hasFDerivAt y hlin).congr_fderiv (smul_smul _ _ _)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ ?_)
      simp [πi, c]
    have heval : (L v).ofLp i = -(κ * Real.sin (c * y.ofLp i)) * c * v.ofLp i := by
      simpa [πi, smul_eq_mul, mul_assoc] using DFunLike.congr_fun (h1.unique h2) v
    rw [heval, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_mul]
    have hinv_le : |c| ≤ 1 := by
      dsimp [c]; rw [abs_of_pos (inv_pos.mpr (by positivity))]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)])
    have hprod_le : |κ| * |Real.sin (c * y.ofLp i)| * |c| ≤ |κ| :=
      (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg κ))
        hinv_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _)
  have hsq : ‖L v‖ ^ 2 ≤ (|κ| * ‖v‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      (pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2).trans_eq (mul_pow _ _ 2)
  exact le_of_sq_le_sq hsq (by positivity)

/-- Uniform Fréchet derivative norm bound `‖fderiv ℝ (example6Field ν κ) y‖ ≤ 1 + |κ|`. -/
theorem norm_fderiv_example6Field_le (ν : ℕ) (κ : ℝ) (y : EuclideanSpace ℝ (Fin (2 * ν))) :
    ‖fderiv ℝ (example6Field ν κ) y‖ ≤ 1 + |κ| := by
  let eL := Matrix.toEuclideanCLM (n := Fin (2 * ν)) (𝕜 := ℝ) (example6LinearMat ν)
  have hdf : HasFDerivAt (example6Field ν κ) (eL + fderiv ℝ (example6Nonlinear ν κ) y) y :=
    (eL.hasFDerivAt.add
      (((contDiff_example6Nonlinear ν κ).differentiable (by simp) y).hasFDerivAt))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall (example6Field_apply ν κ))
  rw [hdf.fderiv]
  exact (norm_add_le _ _).trans (add_le_add (norm_toEuclideanCLM_example6LinearMat_le_one ν)
    (norm_fderiv_example6Nonlinear_le ν κ y))

/-- Global Lipschitz continuity of `example6Field ν κ` with constant `1 + |κ|`. -/
theorem lipschitzWith_example6Field (ν : ℕ) (κ : ℝ) :
    LipschitzWith ⟨1 + |κ|, by positivity⟩ (example6Field ν κ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  change dist (example6Field ν κ x) (example6Field ν κ y) ≤ (1 + |κ|) * dist x y
  rw [dist_eq_norm, dist_eq_norm]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (contDiff_example6Field ν κ).differentiable (by simp) z)
    (fun z _ ↦ norm_fderiv_example6Field_le ν κ z) (mem_univ y) (mem_univ x)

/-- Genuine non-affinity of `example6Field ν κ` whenever `1 ≤ ν` and `κ ≠ 0`: no matrix `A` and
shift vector `b` represent `example6Field ν κ` as an affine map. -/
theorem example6Field_not_affine {ν : ℕ} {κ : ℝ} (hν : 1 ≤ ν) (hκ : κ ≠ 0) :
    ¬ ∃ (A : Matrix (Fin (2 * ν)) (Fin (2 * ν)) ℝ) (b : EuclideanSpace ℝ (Fin (2 * ν))),
      ∀ y, example6Field ν κ y =
        Matrix.toEuclideanCLM (n := Fin (2 * ν)) (𝕜 := ℝ) A y + b := by
  rintro ⟨A, b, haff⟩
  let i₀ : Fin (2 * ν) := ⟨0, by omega⟩
  let y : EuclideanSpace ℝ (Fin (2 * ν)) := Real.pi • EuclideanSpace.single i₀ 1
  let eA := Matrix.toEuclideanCLM (n := Fin (2 * ν)) (𝕜 := ℝ) A
  let eL := Matrix.toEuclideanCLM (n := Fin (2 * ν)) (𝕜 := ℝ) (example6LinearMat ν)
  have hcomb_aff :
      example6Field ν κ y + example6Field ν κ (-y) - (2 : ℝ) • example6Field ν κ 0 = 0 := by
    rw [haff y, haff (-y), haff 0, map_neg eA, map_zero eA, two_smul]; abel
  have hcoord0 :
      (example6Field ν κ y + example6Field ν κ (-y) - (2 : ℝ) • example6Field ν κ 0).ofLp i₀ =
        -4 * κ := by
    have hy0 : y.ofLp i₀ = Real.pi := by
      dsimp [y]; change (Real.pi • Pi.single i₀ (1 : ℝ)) i₀ = Real.pi; simp
    have hlin0 : eL y + eL (-y) - (2 : ℝ) • eL 0 = 0 := by
      rw [map_neg, map_zero, smul_zero, add_neg_cancel, sub_zero]
    have hrew : example6Field ν κ y + example6Field ν κ (-y) - (2 : ℝ) • example6Field ν κ 0 =
        (eL y + eL (-y) - (2 : ℝ) • eL 0) + (example6Nonlinear ν κ y +
          example6Nonlinear ν κ (-y) - (2 : ℝ) • example6Nonlinear ν κ 0) := by
      simp only [example6Field_apply, smul_add]; abel
    rw [hrew, hlin0, zero_add]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, example6Nonlinear_ofLp, i₀, Nat.cast_zero, zero_add, inv_one,
      one_mul]
    have hneg_y : (-y).ofLp ⟨0, by omega⟩ = -Real.pi := by simpa [i₀] using congr_arg Neg.neg hy0
    have hzero_y : (0 : EuclideanSpace ℝ (Fin (2 * ν))).ofLp ⟨0, by omega⟩ = 0 := rfl
    rw [show y.ofLp ⟨0, by omega⟩ = Real.pi from hy0, hneg_y, hzero_y, Real.cos_neg, Real.cos_pi,
      Real.cos_zero]
    ring
  rw [hcomb_aff, show (0 : EuclideanSpace ℝ (Fin (2 * ν))).ofLp i₀ = 0 from rfl] at hcoord0
  exact hκ (by linarith)

private lemma global_flow_and_variational_smooth {m : ℕ} {α T : ℝ} {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (hf_smooth : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) f) (hf_lip : LipschitzWith K f) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun ρ ↦ ivpFlow α T f ρ T) univ ∧
      ContDiffOn ℝ 1
        (fun ρ ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (variationalMatrix α T f ρ T)) univ ∧
      ∀ ρ₀ : EuclideanSpace ℝ (Fin m),
        IsVolterraIVPSolution α T f ρ₀ (ivpFlow α T f ρ₀) ∧
        IsVolterraVariationalSolution α T f (ivpFlow α T f ρ₀) (variationalMatrix α T f ρ₀) ∧
        ∀ t ∈ Icc 0 T, HasFDerivAt (fun ρ ↦ ivpFlow α T f ρ t)
          (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (variationalMatrix α T f ρ₀ t)) ρ₀ := by
  have hloc : ∀ ρ₀ : EuclideanSpace ℝ (Fin m),
      ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun ρ ↦ ivpFlow α T f ρ T) ρ₀ ∧
      ContDiffAt ℝ 1
        (fun ρ ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (variationalMatrix α T f ρ T)) ρ₀ ∧
      IsVolterraIVPSolution α T f ρ₀ (ivpFlow α T f ρ₀) ∧
      IsVolterraVariationalSolution α T f (ivpFlow α T f ρ₀) (variationalMatrix α T f ρ₀) ∧
      ∀ t ∈ Icc 0 T, HasFDerivAt (fun ρ ↦ ivpFlow α T f ρ t)
        (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (variationalMatrix α T f ρ₀ t)) ρ₀ :=
    fun ρ₀ ↦ by
      have hsol := (existsUnique_volterraIVPSolution_of_lipschitz ρ₀ hα0 hT.le hf_lip).1
      obtain ⟨V, hV_open, hρ₀V, -, hFlowT_smooth, -, hΦT_c1, hV_all⟩ :=
        exists_nhds_volterraFlow_and_hasFDerivAt (n := ⊤) hα0 hα1 hT le_top hsol isOpen_univ
          (subset_univ _) hf_smooth.contDiffOn
      obtain ⟨-, _, hvar, hfderiv⟩ := hV_all ρ₀ hρ₀V
      exact ⟨hFlowT_smooth.contDiffAt (hV_open.mem_nhds hρ₀V),
        (hΦT_c1 le_top).contDiffAt (hV_open.mem_nhds hρ₀V), hsol, hvar, hfderiv⟩
  exact ⟨fun ρ₀ _ ↦ (hloc ρ₀).1.contDiffWithinAt, fun ρ₀ _ ↦ (hloc ρ₀).2.1.contDiffWithinAt,
    fun ρ₀ ↦ (hloc ρ₀).2.2⟩

/-- Global Volterra and Caputo well-posedness, trajectory uniqueness, variational regularity, and
smooth initial-value dependence on `[0, 5]` for the $2\nu$-dimensional coupled semilinear cosine
system at fractional order `α = 7 / 10`, horizon `T = 5`, coupling `κ = 1 / 20`, and initial value
`example6Init ν`. -/
theorem example6_global_wellPosed_on_five (ν : ℕ) :
    let f := example6Field ν (1 / 20)
    let ρStar := example6Init ν
    let yStar := ivpFlow (7 / 10) 5 f ρStar
    let ΦStar := variationalMatrix (7 / 10) 5 f ρStar
    (IsVolterraIVPSolution (7 / 10) 5 f ρStar yStar ∧
      ∀ y, IsVolterraIVPSolution (7 / 10) 5 f ρStar y → EqOn y yStar (Icc 0 5)) ∧
    (IsCaputoIVPSolution (7 / 10) 5 f ρStar yStar ∧
      IsCaputoTVPSolution (7 / 10) 5 f (yStar 5) yStar) ∧
    (IsVolterraVariationalSolution (7 / 10) 5 f yStar ΦStar ∧
      IsCaputoVariationalSolution (7 / 10) 5 f yStar ΦStar) ∧
    (ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun ρ ↦ ivpFlow (7 / 10) 5 f ρ 5) univ ∧
      ∀ t ∈ Icc (0 : ℝ) 5, HasFDerivAt (fun ρ ↦ ivpFlow (7 / 10) 5 f ρ t)
        (Matrix.toEuclideanCLM (n := Fin (2 * ν)) (𝕜 := ℝ) (ΦStar t)) ρStar) := by
  dsimp only
  let f := example6Field ν (1 / 20); let ρStar := example6Init ν
  have hα0 : (0 : ℝ) < 7 / 10 := by norm_num
  have hα1 : (7 / 10 : ℝ) < 1 := by norm_num
  have hT : (0 : ℝ) < 5 := by norm_num
  have hf_smooth := contDiff_example6Field ν (1 / 20)
  have hf_lip := lipschitzWith_example6Field ν (1 / 20)
  obtain ⟨hsol, huniq⟩ := existsUnique_volterraIVPSolution_of_lipschitz ρStar hα0 hT.le hf_lip
  obtain ⟨hFlow_smooth, -, hpt⟩ := global_flow_and_variational_smooth hα0 hα1 hT hf_smooth hf_lip
  obtain ⟨-, hvar_vol, hfderiv⟩ := hpt ρStar
  have hcap_ivp := (isCaputoIVPSolution_of_isVolterraIVPSolution_contDiffOn hα0 hα1 hT.le hsol
    isOpen_univ (subset_univ _) (hf_smooth.contDiffOn.of_le (by simp))).2.2.2
  rcases isCaputoIVPSolution_iff.mp hcap_ivp with ⟨hc, hd, -⟩
  have hvar_cap := isCaputoVariationalSolution_variationalMatrix_of_contDiffOn hα0 hα1 hT.le hsol
    isOpen_univ (subset_univ _) (hf_smooth.contDiffOn.of_le (by simp))
  exact ⟨⟨hsol, huniq⟩, ⟨hcap_ivp, isCaputoTVPSolution_iff.mpr ⟨hc, hd, rfl⟩⟩,
    ⟨hvar_vol, hvar_cap⟩, ⟨hFlow_smooth, hfderiv⟩⟩

/-! ### Quantitative Gamma, Inverse-Norm, and Spectral-Radius Helpers -/

private lemma one_le_gamma_of_two_le {s : ℝ} (hs : 2 ≤ s) : 1 ≤ Real.Gamma s := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · simp
  · let a : ℝ := (s - 2) / (s - 1); let b : ℝ := 1 / (s - 1)
    have hs1 : 0 < s - 1 := by linarith
    have ha : 0 ≤ a := div_nonneg (by linarith) hs1.le
    have hb : 0 < b := div_pos one_pos hs1
    have hab : a + b = 1 := by dsimp [a, b]; field_simp [hs1.ne']; ring
    have hcomb : a • (1 : ℝ) + b • s = 2 := by
      dsimp [a, b, smul_eq_mul]; field_simp [hs1.ne']; ring
    have hconv := Real.convexOn_Gamma.2 (mem_Ioi.mpr zero_lt_one)
      (mem_Ioi.mpr (by linarith : 0 < s)) ha hb.le hab
    rw [hcomb, Real.Gamma_two, Real.Gamma_one] at hconv
    dsimp only [smul_eq_mul] at hconv
    exact (le_mul_iff_one_le_right hb).mp (by linarith)

private lemma half_le_gamma_of_one_le {s : ℝ} (hs : 1 ≤ s) : (1 / 2 : ℝ) ≤ Real.Gamma s := by
  rcases le_or_gt 2 s with h2 | hlt2
  · linarith [one_le_gamma_of_two_le h2]
  · have h1 : 1 ≤ Real.Gamma (s + 1) := one_le_gamma_of_two_le (by linarith)
    rw [Real.Gamma_add_one (by linarith : s ≠ 0)] at h1
    nlinarith [(Real.Gamma_pos_of_pos (by linarith : 0 < s)).le]

private lemma norm_clm_pow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (k : ℕ) : ‖L ^ k‖ ≤ ‖L‖ ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

private lemma det_ne_zero_and_norm_inv_le_of_norm_sub_one_le {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} {r : ℝ}
    (hr_le : ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M - 1‖ ≤ r) (hr_lt : r < 1) :
    M.det ≠ 0 ∧ ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M⁻¹‖ ≤ (1 - r)⁻¹ := by
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have hR_le : ‖(1 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) -
      Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M‖ ≤ r := by rwa [norm_sub_rev]
  have hbound : ∀ v : EuclideanSpace ℝ (Fin m),
      (1 - r) * ‖v‖ ≤ ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M v‖ := fun v ↦ by
    have happ : ((1 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) -
        Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M) v =
        v - Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M v := by
      rw [sub_apply, one_apply_eq_self]
    have hsub : ‖v - Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M v‖ ≤ r * ‖v‖ := by
      rw [← happ]
      exact (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right hR_le (norm_nonneg v))
    linarith [norm_sub_norm_le v (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M v)]
  have hdet : M.det ≠ 0 := fun hdet0 ↦ by
    obtain ⟨x, hx_ne, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 x
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ hx_ne (congr_arg WithLp.ofLp hv0)
    have hMv : Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M v = 0 := by
      apply WithLp.ofLp_injective
      rw [Matrix.ofLp_toEuclideanCLM]; exact hMx
    have hle := hbound v; rw [hMv, norm_zero] at hle; nlinarith
  refine ⟨hdet, ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr h1r_pos.le) fun w ↦ ?_⟩
  let v := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M⁻¹ w
  have hle : (1 - r) * ‖v‖ ≤ ‖w‖ := by
    rw [← Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hdet w]; exact hbound v
  calc ‖v‖ = (1 - r)⁻¹ * ((1 - r) * ‖v‖) := by field_simp [h1r_pos.ne']
    _ ≤ (1 - r)⁻¹ * ‖w‖ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h1r_pos.le)

private lemma spectralRadius_lt_one_of_opNorm_le {m : ℕ} [Nonempty (Fin m)]
    {J : Matrix (Fin m) (Fin m) ℝ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hJ : ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) J‖ ≤ γ) :
    spectralRadius ℂ (J.map Complex.ofRealHom) < 1 := by
  have hschur : J.IsSchurStable := by
    rw [Matrix.isSchurStable_iff_exists_mulVec_norm_bound]
    refine ⟨1, zero_lt_one, γ, ⟨hγ0, hγ1⟩, fun k x ↦ ?_⟩
    have hv : (WithLp.toLp 2 ((J ^ k) *ᵥ x) : EuclideanSpace ℝ (Fin m)) =
        ((Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) J) ^ k) (WithLp.toLp 2 x) := by
      rw [← map_pow]
      exact WithLp.ofLp_injective 2 (Matrix.ofLp_toEuclideanCLM (J ^ k) (WithLp.toLp 2 x)).symm
    change ‖(WithLp.toLp 2 ((J ^ k) *ᵥ x) : EuclideanSpace ℝ (Fin m))‖ ≤
      1 * γ ^ k * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m))‖
    rw [hv, one_mul]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_clm_pow_le _ k).trans (pow_le_pow_left₀ (norm_nonneg _) hJ k)) (norm_nonneg _))
  exact (Matrix.isSchurStable_iff_spectralRadius_lt_one (n := Fin m)).mp hschur

private lemma simplified_perron_of_norm_sub_one_le {m : ℕ} [Nonempty (Fin m)]
    {ΦHat ΦStarT : Matrix (Fin m) (Fin m) ℝ}
    {yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {η ρStar : EuclideanSpace ℝ (Fin m)}
    (hyT : yT ρStar = η)
    (hy_deriv : HasFDerivAt yT (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) ΦStarT) ρStar)
    (hHat_norm : ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) ΦHat - 1‖ ≤ 1 / 6)
    (hΦ_norm : ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) ΦStarT - 1‖ ≤ 1 / 5) :
    ΦHat.det ≠ 0 ∧ spectralRadius ℂ ((1 - ΦHat⁻¹ * ΦStarT).map Complex.ofRealHom) < 1 ∧
      ∃ δ > 0, ∃ C > 0, ∃ γ ∈ Ioo (0 : ℝ) 1, ∀ ρ₀ : EuclideanSpace ℝ (Fin m), ‖ρ₀ - ρStar‖ ≤ δ →
        (∀ ℓ : ℕ, ‖simplifiedShootingNewtonSeq yT (fun _ ↦ ΦHat) η ρ₀ ℓ - ρStar‖ ≤
          C * γ ^ ℓ * ‖ρ₀ - ρStar‖) ∧
        Tendsto (simplifiedShootingNewtonSeq yT (fun _ ↦ ΦHat) η ρ₀) atTop (𝓝 ρStar) := by
  obtain ⟨hHat_det, hHat_inv_le⟩ :=
    det_ne_zero_and_norm_inv_le_of_norm_sub_one_le hHat_norm (by norm_num)
  have hHat_inv_bound : ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) ΦHat⁻¹‖ ≤ 6 / 5 :=
    hHat_inv_le.trans_eq (by norm_num)
  have hJ_eq : (1 : Matrix (Fin m) (Fin m) ℝ) - ΦHat⁻¹ * ΦStarT = ΦHat⁻¹ * (ΦHat - ΦStarT) := by
    rw [mul_sub, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hHat_det)]
  have hdiff_le :
      ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦHat - ΦStarT)‖ ≤ 1 / 6 + 1 / 5 := by
    rw [map_sub, show Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) ΦHat -
        Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) ΦStarT =
      (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) ΦHat - 1) -
        (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) ΦStarT - 1) by abel]
    exact (norm_sub_le _ _).trans (add_le_add hHat_norm hΦ_norm)
  have hJ_norm :
      ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (1 - ΦHat⁻¹ * ΦStarT)‖ ≤ 11 / 25 := by
    rw [hJ_eq, map_mul]
    exact (norm_mul_le _ _).trans
      ((mul_le_mul hHat_inv_bound hdiff_le (norm_nonneg _) (by positivity)).trans_eq
        (by norm_num))
  have hspec : spectralRadius ℂ ((1 - ΦHat⁻¹ * ΦStarT).map Complex.ofRealHom) < 1 :=
    spectralRadius_lt_one_of_opNorm_le (by norm_num) (by norm_num) hJ_norm
  obtain ⟨-, -, δ, hδ, C, hC, γ, hγ, hconv⟩ :=
    simplifiedShootingNewtonSeq_converges_of_perron (ΦT := fun _ ↦ ΦStarT)
      (ΦHatT := fun _ ↦ ΦHat) hyT hy_deriv continuousAt_const hHat_det hspec
  exact ⟨hHat_det, hspec, δ, hδ, C, hC, γ, hγ, hconv⟩

private lemma norm_variationalMatrix_sub_one_le {m : ℕ} {α T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {yStar : ℝ → EuclideanSpace ℝ (Fin m)} {ΦStar : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {ρStar : EuclideanSpace ℝ (Fin m)}
    (hα0 : 0 < α) (hT : 0 < T) (hTα : T ^ α ≤ 1 / 16)
    (hf_smooth : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) f) (hf_fderiv : ∀ y, ‖fderiv ℝ f y‖ ≤ 21 / 20)
    (hy_vol : IsVolterraIVPSolution α T f ρStar yStar)
    (hΦ_vol : IsVolterraVariationalSolution α T f yStar ΦStar) :
    ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦStar T) - 1‖ ≤ 1 / 5 := by
  let E := EuclideanSpace ℝ (Fin m); let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  rcases isVolterraIVPSolution_iff.mp hy_vol with ⟨hy_cont, -⟩
  rcases isVolterraVariationalSolution_iff.mp hΦ_vol with ⟨hΦ_cont, hΦ_eq⟩
  have hJ_cont : ContinuousOn (fun x ↦ jacobianMatrix f (yStar x)) (Icc 0 T) :=
    ((Matrix.continuous_toEuclideanCLM_symm.comp (hf_smooth.continuous_fderiv (by simp)))
      |>.continuousOn.comp hy_cont (mapsTo_image _ _)).congr fun x _ ↦ jacobianMatrix_def f _
  have heΦ_sub : ∀ t ∈ Icc 0 T, e (ΦStar t) - 1 =
      riemannLiouvilleIntegral α 0 (fun x ↦ fderiv ℝ f (yStar x) ∘L e (ΦStar x)) t :=
    fun t ht ↦ by
    have hG_cont : ContinuousOn (fun x ↦ jacobianMatrix f (yStar x) * ΦStar x) (Icc 0 t) :=
      (hJ_cont.mono (Icc_subset_Icc_right ht.2)).mul (hΦ_cont.mono (Icc_subset_Icc_right ht.2))
    have hG_int : ∀ i j : Fin m,
        RiemannLiouvilleIntegrable α 0 (fun x ↦ (jacobianMatrix f (yStar x) * ΦStar x) i j) t :=
      fun i j ↦ ContinuousOn.riemannLiouvilleIntegrable hα0 <|
        (show Continuous fun M : Matrix (Fin m) (Fin m) ℝ ↦ M i j from
          (continuous_apply j).comp (continuous_apply i)).continuousOn.comp hG_cont
          (mapsTo_image _ _)
    have hs_eq := congr_arg e (hΦ_eq t ht)
    rw [map_add, map_one, toEuclideanCLM_matrixRLIntegral hG_int] at hs_eq
    rw [hs_eq, add_sub_cancel_left]
    exact riemannLiouvilleIntegral_congr fun x _ ↦ by
      rw [map_mul, toEuclideanCLM_jacobianMatrix, ContinuousLinearMap.mul_def]
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le)
    (Matrix.continuous_toEuclideanCLM.continuousOn.comp hΦ_cont (mapsTo_image _ _)).norm
  let M₀ : ℝ := ‖e (ΦStar t₀)‖
  have hM₀_nn : 0 ≤ M₀ := norm_nonneg _
  have hG1 : (1 / 2 : ℝ) ≤ Real.Gamma (α + 1) := half_le_gamma_of_one_le (by linarith)
  have hsub_le : ∀ t ∈ Icc 0 T, ‖e (ΦStar t) - 1‖ ≤ (21 / 160) * M₀ := fun t ht ↦ by
    rw [heΦ_sub t ht]
    have hrl := norm_riemannLiouvilleIntegral_le (a := 0) (x := t) (M := (21 / 20) * M₀)
      (f := fun x ↦ fderiv ℝ f (yStar x) ∘L e (ΦStar x)) hα0 ht.1 fun x hx ↦
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hf_fderiv (yStar x))
        (ht₀_max ⟨hx.1.le, hx.2.le.trans ht.2⟩) (norm_nonneg _) (by positivity))
    rw [sub_zero] at hrl
    have ht_pow : t ^ α ≤ 1 / 16 := (Real.rpow_le_rpow ht.1 ht.2 hα0.le).trans hTα
    exact hrl.trans ((div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left ht_pow (by positivity)) (by norm_num) hG1).trans_eq (by ring))
  have h1 : M₀ ≤ ‖(1 : E →L[ℝ] E)‖ + ‖e (ΦStar t₀) - 1‖ := by
    dsimp [M₀]; simpa using norm_add_le (1 : E →L[ℝ] E) (e (ΦStar t₀) - 1)
  have h2 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := by
    rw [ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le
  linarith [hsub_le t₀ ht₀_mem, hsub_le T ⟨hT.le, le_rfl⟩]

/-! ### Simultaneous Multi-Dimensional Intended-Domain Non-Vacuity -/

/-- Simultaneous intended-domain joint satisfiability across all non-degenerate dimensions
`2 * ν ≥ 2` (`1 ≤ ν`) on the coupled nonlinear cosine system `f = example6Field ν (1 / 20)` at
`α = 7 / 10`, `T = 1 / 256`, `ρStar = example6Init ν`, and `η = ivpFlow α T f ρStar T`, verifying
all hypotheses and conclusions of the continuous and discretized shooting-Newton theory on a
single genuine multi-dimensional nonlinear vector system. -/
theorem example6_joint_nonvacuity {ν : ℕ} (hν : 1 ≤ ν) :
    let α : ℝ := 7 / 10
    let T : ℝ := 1 / 256
    let f := example6Field ν (1 / 20)
    let ρStar := example6Init ν
    let yStar := ivpFlow α T f ρStar
    let ΦStar := variationalMatrix α T f ρStar
    let η := yStar T
    let yT := fun ξ ↦ ivpFlow α T f ξ T
    let ΦT := fun ξ ↦ variationalMatrix α T f ξ T
    let Z := T ^ α • example6LinearMat ν
    (2 ≤ 2 * ν ∧
      ¬ ∃ (A : Matrix (Fin (2 * ν)) (Fin (2 * ν)) ℝ) (b : EuclideanSpace ℝ (Fin (2 * ν))),
        ∀ y, f y = Matrix.toEuclideanCLM (n := Fin (2 * ν)) (𝕜 := ℝ) A y + b) ∧
    (IsCaputoTVPSolution α T f η yStar ∧ IsCaputoVariationalSolution α T f yStar ΦStar) ∧
    (IsWellPosedTVPRoot yT ΦT η ρStar ∧ DifferentiableAt ℝ (fun ξ ↦ (ΦT ξ)⁻¹) ρStar ∧
      ∃ δ > 0, ∃ C > 0, ∃ γ ∈ Ioo (0 : ℝ) 1,
        ∀ ρ₀ : EuclideanSpace ℝ (Fin (2 * ν)), ‖ρ₀ - ρStar‖ ≤ δ →
          (∀ ℓ : ℕ, ‖shootingNewtonSeq yT ΦT η ρ₀ ℓ - ρStar‖ ≤ C * γ ^ ℓ * ‖ρ₀ - ρStar‖) ∧
          Tendsto (shootingNewtonSeq yT ΦT η ρ₀) atTop (𝓝 ρStar)) ∧
    (ContDiffOn ℝ 1 (fun ξ ↦ Matrix.toEuclideanCLM (n := Fin (2 * ν)) (𝕜 := ℝ) (ΦT ξ)) univ ∧
      ∃ δ > 0, ∀ ρ₀ : EuclideanSpace ℝ (Fin (2 * ν)), ‖ρ₀ - ρStar‖ ≤ δ →
        Filter.limsup (fun ℓ : ℕ ↦ ((‖ρStar - shootingNewtonSeq yT ΦT η ρ₀ (ℓ + 1)‖ /
          ‖ρStar - shootingNewtonSeq yT ΦT η ρ₀ ℓ‖ ^ 2 : ℝ) : EReal)) atTop ≤
          (((1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (n := Fin (2 * ν)) (𝕜 := ℝ) (ΦT ρStar)⁻¹‖ *
            ‖sliceDerivPhi ΦT (fun _ ↦ ρStar)‖ : ℝ) : EReal)) ∧
    ((matrixMittagLefflerOne α Z).det ≠ 0 ∧
      spectralRadius ℂ
        ((1 - (matrixMittagLefflerOne α Z)⁻¹ * ΦStar T).map Complex.ofRealHom) < 1 ∧
      ∃ δ > 0, ∃ C > 0, ∃ γ ∈ Ioo (0 : ℝ) 1,
        ∀ ρ₀ : EuclideanSpace ℝ (Fin (2 * ν)), ‖ρ₀ - ρStar‖ ≤ δ →
          (∀ ℓ : ℕ,
            ‖simplifiedShootingNewtonSeq yT (fun _ ↦ matrixMittagLefflerOne α Z) η ρ₀ ℓ -
              ρStar‖ ≤ C * γ ^ ℓ * ‖ρ₀ - ρStar‖) ∧
          Tendsto (simplifiedShootingNewtonSeq yT (fun _ ↦ matrixMittagLefflerOne α Z) η ρ₀)
            atTop (𝓝 ρStar)) ∧
    (‖(Matrix.toEuclideanCLM (n := Fin (2 * ν)) (𝕜 := ℝ) Z) ^ 2‖ /
        Real.Gamma (α * (2 : ℝ) + 1) ≤ 1 / 100 ∧
      (matrixMittagLefflerPartial α Z 2).det ≠ 0 ∧
      spectralRadius ℂ
        ((1 - (matrixMittagLefflerPartial α Z 2)⁻¹ * ΦStar T).map Complex.ofRealHom) < 1 ∧
      ∃ δ > 0, ∃ C > 0, ∃ γ ∈ Ioo (0 : ℝ) 1,
        ∀ ρ₀ : EuclideanSpace ℝ (Fin (2 * ν)), ‖ρ₀ - ρStar‖ ≤ δ →
          (∀ ℓ : ℕ,
            ‖simplifiedShootingNewtonSeq yT (fun _ ↦ matrixMittagLefflerPartial α Z 2) η ρ₀ ℓ -
              ρStar‖ ≤ C * γ ^ ℓ * ‖ρ₀ - ρStar‖) ∧
          Tendsto (simplifiedShootingNewtonSeq yT (fun _ ↦ matrixMittagLefflerPartial α Z 2) η ρ₀)
            atTop (𝓝 ρStar)) ∧
    (∃ hMax > 0, ∀ hStep ∈ Ioo (0 : ℝ) hMax, ∀ φ : Fin 22 → EuclideanSpace ℝ (Fin (2 * ν)),
      ∃! γ : Fin 20 → EuclideanSpace ℝ (Fin (2 * ν)),
        IsFHBVMStageSolution α 22 20 hStep f φ γ) ∧
    (∃ Mn > 0, ∀ (ρ : ℕ → EuclideanSpace ℝ (Fin (2 * ν))) (ℓ : ℕ) (tol : ℝ),
      MeetsStoppingCriterion ρ tol ℓ → ‖ρ (ℓ + 1) - ρStar‖ ≤ tol → ‖ρ ℓ - ρStar‖ ≤ 1 →
      ‖yT ρStar - yT (ρ ℓ)‖ ≤ 2 * tol * Mn) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin (2 * ν))
  let e := Matrix.toEuclideanCLM (n := Fin (2 * ν)) (𝕜 := ℝ)
  let α : ℝ := 7 / 10; let T : ℝ := 1 / 256
  let f := example6Field ν (1 / 20); let ρStar := example6Init ν
  let yStar := ivpFlow α T f ρStar; let ΦStar := variationalMatrix α T f ρStar
  let η := yStar T; let yT : E → E := fun ξ ↦ ivpFlow α T f ξ T
  let ΦT : E → Matrix (Fin (2 * ν)) (Fin (2 * ν)) ℝ := fun ξ ↦ variationalMatrix α T f ξ T
  let Z : Matrix (Fin (2 * ν)) (Fin (2 * ν)) ℝ := T ^ α • example6LinearMat ν
  have hα0 : 0 < α := by norm_num [α]
  have hα1 : α < 1 := by norm_num [α]
  have hT : 0 < T := by norm_num [T]
  have hf_smooth := contDiff_example6Field ν (1 / 20)
  have hf_lip := lipschitzWith_example6Field ν (1 / 20)
  obtain ⟨_, hΦT_c1, hpt⟩ := global_flow_and_variational_smooth hα0 hα1 hT hf_smooth hf_lip
  obtain ⟨hyStar_vol, hΦStar_vol, _⟩ := hpt ρStar
  have hyT_fderiv : ∀ ξ : E, HasFDerivAt yT (e (ΦT ξ)) ξ := fun ξ ↦ (hpt ξ).2.2 T ⟨hT.le, le_rfl⟩
  have hcap_ivp := (isCaputoIVPSolution_of_isVolterraIVPSolution_contDiffOn hα0 hα1 hT.le
    hyStar_vol isOpen_univ (subset_univ _) (hf_smooth.contDiffOn.of_le (by simp))).2.2.2
  rcases isCaputoIVPSolution_iff.mp hcap_ivp with ⟨hc_y, hd_y, -⟩
  have hcap_tvp : IsCaputoTVPSolution α T f η yStar :=
    isCaputoTVPSolution_iff.mpr ⟨hc_y, hd_y, rfl⟩
  have hvar_cap := isCaputoVariationalSolution_variationalMatrix_of_contDiffOn hα0 hα1 hT.le
    hyStar_vol isOpen_univ (subset_univ _) (hf_smooth.contDiffOn.of_le (by simp))
  have hTα_lt : T ^ α < 1 / 16 := lt_of_pow_lt_pow_left₀ 10 (by positivity) <| by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le,
      show α * (10 : ℕ) = (7 : ℕ) by norm_num [α], Real.rpow_natCast]
    norm_num [T]
  have hZ_norm : ‖e Z‖ ≤ 1 / 16 := by
    dsimp only [Z]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hT α)]
    exact (mul_le_mul hTα_lt.le (norm_toEuclideanCLM_example6LinearMat_le_one ν)
      (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hML1_norm : ‖e (matrixMittagLefflerOne α Z) - 1‖ ≤ 1 / 6 := by
    have hrem := norm_matrixMittagLefflerOne_sub_partial_le hα0 Z 0
    simp only [matrixMittagLefflerPartial_zero, map_sub, map_one, Nat.cast_zero, zero_add,
      mul_one, pow_one] at hrem
    have hml_sum := Real.hasSum_mittagLeffler hα0 (α + 1) ‖e Z‖
    have hgeom : Summable fun k : ℕ ↦ (2 : ℝ) * (1 / 16 : ℝ) ^ k :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
    have hml_le : Real.mittagLeffler α (α + 1) ‖e Z‖ ≤ 32 / 15 := by
      rw [← hml_sum.tsum_eq]
      refine (Summable.tsum_le_tsum (fun k ↦ ?_) hml_sum.summable hgeom).trans_eq ?_
      · have hGk_ge : (1 / 2 : ℝ) ≤ Real.Gamma (α * (k : ℝ) + (α + 1)) :=
          half_le_gamma_of_one_le (by linarith [show (0 : ℝ) ≤ α * (k : ℝ) by positivity])
        exact (div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hZ_norm k)
          (by norm_num) hGk_ge).trans_eq (by ring)
      · rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    have hml_nn := (Real.mittagLeffler_pos hα0 (by positivity : 0 < α + 1) (norm_nonneg (e Z))).le
    exact hrem.trans ((mul_le_mul hZ_norm hml_le hml_nn (by positivity)).trans (by norm_num))
  have hZ2_pose : ‖(e Z) ^ 2‖ ≤ 1 / 256 := (norm_clm_pow_le (e Z) 2).trans
    ((pow_le_pow_left₀ (norm_nonneg _) hZ_norm 2).trans_eq (by norm_num))
  have hG2 : 1 ≤ Real.Gamma (α * (2 : ℝ) + 1) := one_le_gamma_of_two_le (by norm_num [α])
  have hZ2_gamma : ‖(e Z) ^ 2‖ / Real.Gamma (α * (2 : ℝ) + 1) ≤ 1 / 100 :=
    (div_le_div₀ (by positivity) hZ2_pose zero_lt_one hG2).trans (by norm_num)
  have hML2_norm : ‖e (matrixMittagLefflerPartial α Z 2) - 1‖ ≤ 1 / 6 := by
    rw [toEuclideanCLM_matrixMittagLefflerPartial, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, Real.Gamma_one, inv_one, pow_zero,
      one_smul, pow_one, show (1 : E →L[ℝ] E) + (Real.Gamma (α * (1 : ℕ) + 1))⁻¹ • e Z +
        (Real.Gamma (α * (2 : ℕ) + 1))⁻¹ • (e Z) ^ 2 - 1 =
        (Real.Gamma (α + 1))⁻¹ • e Z + (Real.Gamma (α * 2 + 1))⁻¹ • (e Z) ^ 2 by
        push_cast; rw [mul_one]; abel]
    have hG1 : (1 / 2 : ℝ) ≤ Real.Gamma (α + 1) := half_le_gamma_of_one_le (by norm_num [α])
    have ht1 : ‖(Real.Gamma (α + 1))⁻¹ • e Z‖ ≤ 2 * (1 / 16) := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (Real.Gamma_pos_of_pos (by positivity))]
      exact (mul_le_mul (inv_anti₀ (by norm_num) hG1) hZ_norm
        (norm_nonneg _) (by positivity)).trans_eq (by norm_num)
    have ht2 : ‖(Real.Gamma (α * 2 + 1))⁻¹ • (e Z) ^ 2‖ ≤ 1 / 256 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (Real.Gamma_pos_of_pos (by positivity)), inv_mul_eq_div]
      exact (div_le_div₀ (by positivity) hZ2_pose zero_lt_one hG2).trans_eq (div_one _)
    exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans (by norm_num))
  have hΦStarT_norm : ‖e (ΦStar T) - 1‖ ≤ 1 / 5 :=
    norm_variationalMatrix_sub_one_le hα0 hT hTα_lt.le hf_smooth
      (fun y ↦ (norm_fderiv_example6Field_le ν (1 / 20) y).trans_eq (by norm_num))
      hyStar_vol hΦStar_vol
  have hΦStarT_det : (ΦStar T).det ≠ 0 :=
    (det_ne_zero_and_norm_inv_le_of_norm_sub_one_le hΦStarT_norm (by norm_num)).1
  have hroot : IsWellPosedTVPRoot yT ΦT η ρStar := isWellPosedTVPRoot_iff.mpr ⟨rfl, hΦStarT_det⟩
  have hΦT_diff : DifferentiableAt ℝ ΦT ρStar := by
    let symmCLM : (E →L[ℝ] E) →L[ℝ] Matrix (Fin (2 * ν)) (Fin (2 * ν)) ℝ :=
      { toFun := e.symm, map_add' := map_add e.symm, map_smul' := map_smul e.symm,
        cont := Matrix.continuous_toEuclideanCLM_symm }
    exact (symmCLM.differentiableAt.comp ρStar
      ((hΦT_c1.contDiffAt univ_mem).differentiableAt one_ne_zero)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ (e.symm_apply_apply (ΦT ξ)).symm)
  have hΦT_inv_diff := differentiableAt_inv_of_differentiableAt hΦT_diff hΦStarT_det
  obtain ⟨δ₁, hδ₁, C₁, hC₁, γ₁, hγ₁, hconv₁⟩ :=
    shootingNewtonSeq_converges_of_perron hroot (hyT_fderiv ρStar) hΦT_inv_diff
  have hquad : ∀ ρ₀ : E, ‖ρ₀ - ρStar‖ ≤ δ₁ →
      Filter.limsup (fun ℓ : ℕ ↦ ((‖ρStar - shootingNewtonSeq yT ΦT η ρ₀ (ℓ + 1)‖ /
        ‖ρStar - shootingNewtonSeq yT ΦT η ρ₀ ℓ‖ ^ 2 : ℝ) : EReal)) atTop ≤
        (((1 / 2 : ℝ) * ‖e (ΦT ρStar)⁻¹‖ *
          ‖sliceDerivPhi ΦT (fun _ ↦ ρStar)‖ : ℝ) : EReal) := by
    intro ρ₀ hρ₀
    rcases shootingNewtonSeq_quadratic_convergence hroot isOpen_univ (mem_univ ρStar)
      (fun ξ _ ↦ hyT_fderiv ξ) hΦT_c1 (hconv₁ ρ₀ hρ₀).2 with ⟨-, _, -, -, -, -, hlimsup⟩
    exact hlimsup
  have : Nonempty (Fin (2 * ν)) := ⟨⟨0, by omega⟩⟩
  have hsimp_exact :=
    simplified_perron_of_norm_sub_one_le rfl (hyT_fderiv ρStar) hML1_norm hΦStarT_norm
  obtain ⟨hML2_det, hML2_spec, hML2_conv⟩ :=
    simplified_perron_of_norm_sub_one_le rfl (hyT_fderiv ρStar) hML2_norm hΦStarT_norm
  have hstage : ∃ hMax > 0, ∀ hStep ∈ Ioo (0 : ℝ) hMax, ∀ φ : Fin 22 → E,
      ∃! γ : Fin 20 → E, IsFHBVMStageSolution α 22 20 hStep f φ γ := by
    obtain ⟨hMax, hhMax, hcontr⟩ :=
      exists_pos_step_contracting_fhbvmStageRHS hα0 22 20 ⟨1 + |1 / 20|, by positivity⟩
    exact ⟨hMax, hhMax, fun hStep hh φ ↦
      existsUnique_isFHBVMStageSolution 22 20 hh.1.le hf_lip φ (hcontr hStep hh)⟩
  have hstop_err : ∃ Mn > 0, ∀ (ρ : ℕ → E) (ℓ : ℕ) (tol : ℝ),
      MeetsStoppingCriterion ρ tol ℓ → ‖ρ (ℓ + 1) - ρStar‖ ≤ tol → ‖ρ ℓ - ρStar‖ ≤ 1 →
      ‖yT ρStar - yT (ρ ℓ)‖ ≤ 2 * tol * Mn := by
    obtain ⟨ξ₀, _, hξ₀_max⟩ := (isCompact_closedBall ρStar 1).exists_isMaxOn
      (nonempty_closedBall.mpr zero_le_one)
      (((hΦT_c1.continuousOn.mono (subset_univ _)).norm).add continuousOn_const)
    refine ⟨‖e (ΦT ξ₀)‖ + 1, by positivity, fun ρ ℓ tol hstop hrem hball ↦ ?_⟩
    have hsub : convexHull ℝ ({ρ ℓ, ρStar} : Set E) ⊆ closedBall ρStar 1 := by
      rw [(convex_closedBall ρStar 1).convexHull_subset_iff]
      rintro ξ (rfl | rfl)
      · rwa [mem_closedBall, dist_eq_norm]
      · exact mem_closedBall_self zero_le_one
    exact stopping_nodal_error_bound hstop hrem (fun ξ _ ↦ hyT_fderiv ξ) fun ξ hξ ↦
      (le_add_of_nonneg_right zero_le_one).trans (hξ₀_max (hsub hξ))
  exact ⟨⟨by omega, example6Field_not_affine hν (by norm_num)⟩, ⟨hcap_tvp, hvar_cap⟩,
    ⟨hroot, hΦT_inv_diff, δ₁, hδ₁, C₁, hC₁, γ₁, hγ₁, hconv₁⟩, ⟨hΦT_c1, δ₁, hδ₁, hquad⟩,
    hsimp_exact, ⟨hZ2_gamma, hML2_det, hML2_spec, hML2_conv⟩, hstage, hstop_err⟩

end Papers.arxiv_2312_08516
