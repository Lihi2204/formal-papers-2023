module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakshi Arya, Bharath K. Sriperumbudur,
   "Kernel $ε$-Greedy for Multi-Armed Bandits with Covariates", arXiv:2306.17329,
   https://arxiv.org/abs/2306.17329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import TauCeti.Analysis.InnerProductSpace.Positive.Basic
public import PaperLib.Analysis.OperatorDilation.MonotoneLimit

/-!
# RKHS Infrastructure, Positive Resolvent Calculus, and Perturbation Scale Bounds

This module develops the reproducing kernel Hilbert space (RKHS) feature and kernel API, positive
Tikhonov resolvent and operator square-root calculus, minimum-eigenvalue lower bounds, and
Neumann-type relative perturbation bounds for the whitened covariance deviation operator from
Sections 2.1, 2.2, 4, 7.1, and 7.2 of Arya and Sriperumbudur, *Kernel $\epsilon$-Greedy for
Multi-Armed Bandits with Covariates*.

All declarations are proved in Lean under standard Lean axioms on Mathlib's canonical
`[RKHS ℝ H X ℝ]`, `InnerProductSpace.rankOne`, and Hilbert-space continuous linear map carriers.

## Main declarations

* `Papers.arxiv_2306_17329.rkhsFeature`, `Papers.arxiv_2306_17329.rkhsScalarKernel`,
  `Papers.arxiv_2306_17329.IsBoundedRKHS`, `Papers.arxiv_2306_17329.instRKHSEuclideanSpace`:
  canonical RKHS feature vector $k(\cdot, x) \in \mathcal{H}$, scalar reproducing kernel
  $k(x, y) = \langle k(\cdot, x), k(\cdot, y) \rangle_{\mathcal{H}}$, uniform diagonal bound
  $\sup_{x \in \mathcal{X}} k(x, x) \le \kappa$, continuity equivalence between $x \mapsto
  k(\cdot, x)$ and $(x, y) \mapsto k(x, y)$, and linear RKHS instance on
  `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2306_17329.isSelfAdjoint_rankOne_self`,
  `Papers.arxiv_2306_17329.isPositive_rankOne_self`,
  `Papers.arxiv_2306_17329.IsBoundedRKHS.norm_rankOne_rkhsFeature_le`: self-adjointness,
  positivity, and RKHS norm bounds for Mathlib's canonical `InnerProductSpace.rankOne ℝ u u`.
* `Papers.arxiv_2306_17329.regOp`, `Papers.arxiv_2306_17329.resolventOp`,
  `Papers.arxiv_2306_17329.regSqrt`, `Papers.arxiv_2306_17329.resolventSqrt`,
  `Papers.arxiv_2306_17329.HasMinEigenvalue`: Tikhonov regularized operator $T + \lambda I$,
  its resolvent $(T + \lambda I)^{-1}$, positive square roots $(T + \lambda I)^{\pm 1/2}$, and
  minimum-eigenvalue assumption $(\mathcal{A}_5)$ ($\eta I \preceq \Sigma$, $\eta > 0$).
* `Papers.arxiv_2306_17329.estScaleFactor`, `Papers.arxiv_2306_17329.estResidualNorm`,
  `Papers.arxiv_2306_17329.covDeviationOp`,
  `Papers.arxiv_2306_17329.estScaleFactor_sq_le_inv_one_sub`,
  `Papers.arxiv_2306_17329.estScaleFactor_le_sqrt_two_of_norm_le_half`,
  `Papers.arxiv_2306_17329.estScaleFactor_sq_le_two_of_norm_le_half`: shared perturbation
  scale factor $\mathcal{S}_1$, whitened residual norm $\mathcal{S}_2$, whitened covariance
  deviation $B_t$, and coercivity bounds under $\|B_t\| \le 1/2$.

## Source correspondence

* Section 2.1 and Section 2.2: `rkhsFeature`,
  `rkhsScalarKernel`, `IsBoundedRKHS`, `isPositive_rankOne_self`.
* Section 4, Assumption 5: `HasMinEigenvalue`.
* Section 7.1 and Section 7.2:
  `regOp`, `resolventOp`, `regSqrt`, `resolventSqrt`, `estScaleFactor`, `estResidualNorm`,
  `covDeviationOp`, `estScaleFactor_sq_le_inv_one_sub`,
  `estScaleFactor_le_sqrt_two_of_norm_le_half`, `estScaleFactor_sq_le_two_of_norm_le_half`.
-/

public section

open Filter Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace RealInnerProductSpace InnerProduct

namespace Papers.arxiv_2306_17329

/-! ### 1. Reproducing kernel Hilbert space infrastructure and rank-one operators -/

section RKHSInfrastructure

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {X : Type*} [RKHS ℝ H X ℝ]

/-- The canonical RKHS feature element $k(\cdot, x) \in \mathcal{H}$ at a covariate $x \in X$. -/
noncomputable def rkhsFeature (x : X) : H := RKHS.kerFun H x 1

theorem rkhsFeature_def (x : X) : rkhsFeature H x = RKHS.kerFun H x 1 := by rfl

/-- The scalar reproducing kernel $k(x, y) = \langle k(\cdot, x), k(\cdot, y) \rangle_{\mathcal{H}}$
of a real-valued RKHS. -/
noncomputable def rkhsScalarKernel (x y : X) : ℝ := ⟪rkhsFeature H x, rkhsFeature H y⟫_ℝ

theorem rkhsScalarKernel_def (x y : X) :
    rkhsScalarKernel H x y = ⟪rkhsFeature H x, rkhsFeature H y⟫_ℝ := by rfl

variable {H}

/-- Reproducing property on the right: $\langle f, k(\cdot, x) \rangle_{\mathcal{H}} = f(x)$. -/
@[simp, grind =]
theorem inner_rkhsFeature (f : H) (x : X) : ⟪f, rkhsFeature H x⟫_ℝ = f x := by simp [rkhsFeature]

/-- Reproducing property on the left: $\langle k(\cdot, x), f \rangle_{\mathcal{H}} = f(x)$. -/
@[simp, grind =]
theorem rkhsFeature_inner (x : X) (f : H) : ⟪rkhsFeature H x, f⟫_ℝ = f x := by
  rw [real_inner_comm, inner_rkhsFeature]

/-- Evaluating the feature function $k(\cdot, x)$ at $y$ yields the scalar kernel $k(x, y)$. -/
@[simp, grind =]
theorem rkhsFeature_apply (x y : X) : rkhsFeature H x y = rkhsScalarKernel H x y := by
  rw [rkhsScalarKernel_def, inner_rkhsFeature]

variable (H)

/-- Symmetry of the scalar reproducing kernel: $k(x, y) = k(y, x)$. -/
theorem rkhsScalarKernel_symm (x y : X) : rkhsScalarKernel H x y = rkhsScalarKernel H y x :=
  real_inner_comm (rkhsFeature H y) (rkhsFeature H x)

/-- Diagonal kernel identity: $k(x, x) = \|k(\cdot, x)\|_{\mathcal{H}}^2$. -/
theorem rkhsScalarKernel_self_eq_norm_sq (x : X) :
    rkhsScalarKernel H x x = ‖rkhsFeature H x‖ ^ 2 :=
  real_inner_self_eq_norm_sq (rkhsFeature H x)

/-- Nonnegativity of the diagonal kernel value: $0 \le k(x, x)$. -/
theorem rkhsScalarKernel_self_nonneg (x : X) : 0 ≤ rkhsScalarKernel H x x := by
  rw [rkhsScalarKernel_self_eq_norm_sq]; exact sq_nonneg _

/-- Squared distance between RKHS features in terms of the scalar reproducing kernel:
$\|k(\cdot, x) - k(\cdot, y)\|_{\mathcal{H}}^2 = k(x, x) - 2 k(x, y) + k(y, y)$. -/
theorem norm_rkhsFeature_sub_sq (x y : X) :
    ‖rkhsFeature H x - rkhsFeature H y‖ ^ 2 =
      rkhsScalarKernel H x x - 2 * rkhsScalarKernel H x y + rkhsScalarKernel H y y := by
  have hcomm : ⟪rkhsFeature H y, rkhsFeature H x⟫_ℝ = ⟪rkhsFeature H x, rkhsFeature H y⟫_ℝ :=
    real_inner_comm _ _
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [rkhsScalarKernel_def]; linarith

/-- Continuity of the RKHS feature map $x \mapsto k(\cdot, x)$ is equivalent to continuity of the
scalar reproducing kernel $(x, y) \mapsto k(x, y)$ on $X \times X$. -/
theorem continuous_rkhsFeature_iff [TopologicalSpace X] :
    Continuous (rkhsFeature H (X := X)) ↔
      Continuous (fun p : X × X ↦ rkhsScalarKernel H p.1 p.2) := by
  constructor
  · intro hcont
    exact continuous_inner.comp ((hcont.comp continuous_fst).prodMk (hcont.comp continuous_snd))
  · intro hcont
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hsq_cont : Continuous fun x : X ↦ ‖rkhsFeature H x - rkhsFeature H x₀‖ ^ 2 := by
      simp_rw [norm_rkhsFeature_sub_sq]
      have hdiag : Continuous fun x : X ↦ rkhsScalarKernel H x x :=
        hcont.comp (continuous_id.prodMk continuous_id)
      have hslice : Continuous fun x : X ↦ rkhsScalarKernel H x x₀ :=
        hcont.comp (continuous_id.prodMk continuous_const)
      exact (hdiag.sub (continuous_const.mul hslice)).add continuous_const
    have h0 : ‖rkhsFeature H x₀ - rkhsFeature H x₀‖ ^ 2 < ε ^ 2 := by
      simpa using sq_pos_of_pos hε
    filter_upwards [hsq_cont.continuousAt.eventually (gt_mem_nhds h0)] with x hx
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hx

/-- The RKHS norm of $k(\cdot, x)$ is $\sqrt{k(x, x)}$. -/
theorem norm_rkhsFeature_eq_sqrt (x : X) :
    ‖rkhsFeature H x‖ = Real.sqrt (rkhsScalarKernel H x x) := by
  rw [rkhsScalarKernel_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Cauchy–Schwarz bound for the scalar kernel: $|k(x, y)| \le \sqrt{k(x, x)} \sqrt{k(y, y)}$. -/
theorem abs_rkhsScalarKernel_le (x y : X) :
    |rkhsScalarKernel H x y| ≤
      Real.sqrt (rkhsScalarKernel H x x) * Real.sqrt (rkhsScalarKernel H y y) := by
  rw [rkhsScalarKernel_def, ← norm_rkhsFeature_eq_sqrt, ← norm_rkhsFeature_eq_sqrt]
  exact abs_real_inner_le_norm (rkhsFeature H x) (rkhsFeature H y)

variable {H}

/-- Pointwise evaluation bound in an RKHS: $|f(x)| \le \|f\|_{\mathcal{H}} \sqrt{k(x, x)}$. -/
theorem abs_apply_le_norm_mul_sqrt_kernel (f : H) (x : X) :
    |f x| ≤ ‖f‖ * Real.sqrt (rkhsScalarKernel H x x) := by
  rw [← inner_rkhsFeature f x, ← norm_rkhsFeature_eq_sqrt]
  exact abs_real_inner_le_norm f (rkhsFeature H x)

variable (H)

/-- Uniform diagonal boundedness of an RKHS kernel: $\kappa > 0$ and
$\forall x, k(x, x) \le \kappa$. -/
def IsBoundedRKHS (κ : ℝ) : Prop := 0 < κ ∧ ∀ x : X, rkhsScalarKernel H x x ≤ κ

@[simp]
theorem isBoundedRKHS_iff (κ : ℝ) :
    IsBoundedRKHS H κ ↔ 0 < κ ∧ ∀ x : X, rkhsScalarKernel H x x ≤ κ := by rfl

theorem isBoundedRKHS_def (κ : ℝ) :
    IsBoundedRKHS H κ = (0 < κ ∧ ∀ x : X, rkhsScalarKernel H x x ≤ κ) := by rfl

variable {H}

theorem IsBoundedRKHS.kappa_pos {κ : ℝ} (hκ : IsBoundedRKHS H κ) : 0 < κ := hκ.1

theorem IsBoundedRKHS.kappa_nonneg {κ : ℝ} (hκ : IsBoundedRKHS H κ) : 0 ≤ κ := hκ.1.le

theorem IsBoundedRKHS.kernel_self_le {κ : ℝ} (hκ : IsBoundedRKHS H κ) (x : X) :
    rkhsScalarKernel H x x ≤ κ := hκ.2 x

theorem IsBoundedRKHS.norm_rkhsFeature_sq_le {κ : ℝ} (hκ : IsBoundedRKHS H κ) (x : X) :
    ‖rkhsFeature H x‖ ^ 2 ≤ κ := by rw [← rkhsScalarKernel_self_eq_norm_sq]; exact hκ.2 x

theorem IsBoundedRKHS.norm_rkhsFeature_le_sqrt {κ : ℝ} (hκ : IsBoundedRKHS H κ) (x : X) :
    ‖rkhsFeature H x‖ ≤ Real.sqrt κ := by
  rw [norm_rkhsFeature_eq_sqrt]; exact Real.sqrt_le_sqrt (hκ.2 x)

theorem IsBoundedRKHS.abs_rkhsScalarKernel_le {κ : ℝ} (hκ : IsBoundedRKHS H κ) (x y : X) :
    |rkhsScalarKernel H x y| ≤ κ := by
  calc |rkhsScalarKernel H x y|
      ≤ Real.sqrt (rkhsScalarKernel H x x) * Real.sqrt (rkhsScalarKernel H y y) :=
        Papers.arxiv_2306_17329.abs_rkhsScalarKernel_le H x y
    _ ≤ Real.sqrt κ * Real.sqrt κ :=
        mul_le_mul (Real.sqrt_le_sqrt (hκ.2 x)) (Real.sqrt_le_sqrt (hκ.2 y))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = κ := Real.mul_self_sqrt hκ.kappa_nonneg

theorem IsBoundedRKHS.abs_apply_le_sqrt_mul_norm {κ : ℝ} (hκ : IsBoundedRKHS H κ)
    (f : H) (x : X) : |f x| ≤ Real.sqrt κ * ‖f‖ := by
  calc |f x| ≤ ‖f‖ * Real.sqrt (rkhsScalarKernel H x x) := abs_apply_le_norm_mul_sqrt_kernel f x
    _ ≤ ‖f‖ * Real.sqrt κ :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hκ.2 x)) (norm_nonneg f)
    _ = Real.sqrt κ * ‖f‖ := mul_comm _ _

theorem IsBoundedRKHS.abs_apply_le_mul_norm_of_one_le {κ : ℝ} (hκ : IsBoundedRKHS H κ)
    (h1 : 1 ≤ κ) (f : H) (x : X) : |f x| ≤ κ * ‖f‖ := by
  have hsqrt : Real.sqrt κ ≤ κ := by
    have hsq : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ.kappa_nonneg
    have hge1 : 1 ≤ Real.sqrt κ := by simpa using Real.sqrt_le_sqrt h1
    nlinarith
  exact (hκ.abs_apply_le_sqrt_mul_norm f x).trans
    (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg f))

/-- Concrete linear RKHS structure on `EuclideanSpace ℝ (Fin d)` via
$f(x) = \langle f, x \rangle$. -/
noncomputable scoped instance instRKHSEuclideanSpace (d : ℕ) :
    RKHS ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ℝ where
  coeCLM := ContinuousLinearMap.pi fun x : EuclideanSpace ℝ (Fin d) ↦ innerSL ℝ x
  coeCLM_injective _ _ hfg := ext_inner_left ℝ fun x ↦ congr_fun hfg x

@[scoped simp]
theorem euclideanSpace_rkhs_apply {d : ℕ} (f x : EuclideanSpace ℝ (Fin d)) :
    (f : EuclideanSpace ℝ (Fin d) → ℝ) x = ⟪x, f⟫_ℝ := by rfl

open scoped Papers.arxiv_2306_17329

@[scoped simp]
theorem rkhsFeature_euclideanSpace {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    rkhsFeature (EuclideanSpace ℝ (Fin d)) x = x := by
  refine ext_inner_left ℝ fun f ↦ ?_
  rw [inner_rkhsFeature, euclideanSpace_rkhs_apply, real_inner_comm]

@[scoped simp]
theorem rkhsScalarKernel_euclideanSpace {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    rkhsScalarKernel (EuclideanSpace ℝ (Fin d)) x y = ⟪x, y⟫_ℝ := by simp [rkhsScalarKernel_def]

end RKHSInfrastructure

section RankOnePositivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The symmetric rank-one operator `rankOne ℝ u u` is self-adjoint. -/
theorem isSelfAdjoint_rankOne_self (u : H) : IsSelfAdjoint (rankOne ℝ u u) := by
  rw [isSelfAdjoint_iff', adjoint_rankOne]

/-- The symmetric rank-one operator `rankOne ℝ u u` is positive semidefinite. -/
theorem isPositive_rankOne_self (u : H) : (rankOne ℝ u u).IsPositive := by
  refine isPositive_def'.mpr ⟨isSelfAdjoint_rankOne_self u, fun x ↦ ?_⟩
  change 0 ≤ ⟪rankOne ℝ u u x, x⟫_ℝ
  rw [rankOne_apply, inner_smul_left, RCLike.conj_to_real, ← sq]
  exact sq_nonneg _

theorem rankOne_self_nonneg (u : H) : 0 ≤ rankOne ℝ u u :=
  nonneg_iff_isPositive.mpr (isPositive_rankOne_self u)

theorem IsBoundedRKHS.norm_rankOne_rkhsFeature_le {X : Type*} [RKHS ℝ H X ℝ] {κ : ℝ}
    (hκ : IsBoundedRKHS H κ) (x : X) :
    ‖rankOne ℝ (rkhsFeature H x) (rkhsFeature H x)‖ ≤ κ := by
  rw [norm_rankOne, ← sq]; exact hκ.norm_rkhsFeature_sq_le x

end RankOnePositivity

/-! ### 2. Positive resolvent, operator square roots, and minimum-eigenvalue lower bounds -/

section ResolventAndSqrt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Minimum-eigenvalue lower-bound condition $(\mathcal{A}_5)$: $\eta > 0$ and
$\eta I \preceq \Sigma$ on the population covariance operator $\Sigma$. -/
def HasMinEigenvalue (SigmaCov : H →L[ℝ] H) (η : ℝ) : Prop :=
  0 < η ∧ η • (1 : H →L[ℝ] H) ≤ SigmaCov

@[simp]
theorem hasMinEigenvalue_iff (SigmaCov : H →L[ℝ] H) (η : ℝ) :
    HasMinEigenvalue SigmaCov η ↔ 0 < η ∧ η • (1 : H →L[ℝ] H) ≤ SigmaCov := by rfl

theorem hasMinEigenvalue_def (SigmaCov : H →L[ℝ] H) (η : ℝ) :
    HasMinEigenvalue SigmaCov η = (0 < η ∧ η • (1 : H →L[ℝ] H) ≤ SigmaCov) := by rfl

theorem HasMinEigenvalue.eta_pos {SigmaCov : H →L[ℝ] H} {η : ℝ}
    (h : HasMinEigenvalue SigmaCov η) : 0 < η := h.1

theorem HasMinEigenvalue.eta_nonneg {SigmaCov : H →L[ℝ] H} {η : ℝ}
    (h : HasMinEigenvalue SigmaCov η) : 0 ≤ η := h.1.le

theorem HasMinEigenvalue.smul_one_le {SigmaCov : H →L[ℝ] H} {η : ℝ}
    (h : HasMinEigenvalue SigmaCov η) : η • (1 : H →L[ℝ] H) ≤ SigmaCov := h.2

/-- A covariance operator satisfying a positive minimum-eigenvalue lower bound is positive
semidefinite ($0 \preceq \Sigma$). -/
theorem HasMinEigenvalue.SigmaCov_nonneg {SigmaCov : H →L[ℝ] H} {η : ℝ}
    (h : HasMinEigenvalue SigmaCov η) : 0 ≤ SigmaCov :=
  (nonneg_iff_isPositive.mpr (isPositive_one.smul_of_nonneg h.eta_nonneg)).trans h.2

/-- If $c I \preceq A$, then $c \|x\|^2 \le \langle A x, x \rangle_{\mathcal{H}}$ for all $x$. -/
theorem inner_ge_of_smul_one_le {A : H →L[ℝ] H} {c : ℝ}
    (hA : c • (1 : H →L[ℝ] H) ≤ A) (x : H) : c * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ := by
  have hpos : 0 ≤ ⟪(A - c • (1 : H →L[ℝ] H)) x, x⟫_ℝ := hA.re_inner_nonneg_left x
  simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hpos
  linarith

private theorem nonneg_of_smul_one_le {A : H →L[ℝ] H} {c : ℝ} (hc : 0 ≤ c)
    (hA : c • (1 : H →L[ℝ] H) ≤ A) : 0 ≤ A :=
  (nonneg_iff_isPositive.mpr (isPositive_one.smul_of_nonneg hc)).trans hA

/-- The Tikhonov regularized operator $T + \lambda I$. -/
noncomputable def regOp (T : H →L[ℝ] H) (lam : ℝ) : H →L[ℝ] H := T + lam • 1

theorem regOp_def (T : H →L[ℝ] H) (lam : ℝ) : regOp T lam = T + lam • 1 := by rfl

@[simp, grind =]
theorem regOp_apply (T : H →L[ℝ] H) (lam : ℝ) (x : H) : regOp T lam x = T x + lam • x := by rfl

/-- The positive resolvent operator $(T + \lambda I)^{-1}$, defined via `Ring.inverse`. -/
noncomputable def resolventOp (T : H →L[ℝ] H) (lam : ℝ) : H →L[ℝ] H :=
  Ring.inverse (regOp T lam)

theorem resolventOp_def (T : H →L[ℝ] H) (lam : ℝ) :
    resolventOp T lam = Ring.inverse (regOp T lam) := by rfl

theorem smul_one_le_regOp {T : H →L[ℝ] H} (hT : 0 ≤ T) (lam : ℝ) :
    lam • (1 : H →L[ℝ] H) ≤ regOp T lam := by rw [regOp_def]; exact le_add_of_nonneg_left hT

theorem smul_one_le_regOp_of_lowerBound {T : H →L[ℝ] H} {η : ℝ}
    (hT : η • (1 : H →L[ℝ] H) ≤ T) {lam : ℝ} (hlam : 0 ≤ lam) :
    η • (1 : H →L[ℝ] H) ≤ regOp T lam := by
  have hlam1 : (0 : H →L[ℝ] H) ≤ lam • 1 :=
    nonneg_iff_isPositive.mpr (isPositive_one.smul_of_nonneg hlam)
  calc η • (1 : H →L[ℝ] H) = η • 1 + 0 := (add_zero _).symm
    _ ≤ T + lam • 1 := add_le_add hT hlam1

theorem regOp_nonneg {T : H →L[ℝ] H} (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ regOp T lam := nonneg_of_smul_one_le hlam (smul_one_le_regOp hT lam)

theorem inner_regOp_ge {T : H →L[ℝ] H} (hT : 0 ≤ T) (lam : ℝ) (x : H) :
    lam * ‖x‖ ^ 2 ≤ ⟪regOp T lam x, x⟫_ℝ :=
  inner_ge_of_smul_one_le (smul_one_le_regOp hT lam) x

variable [CompleteSpace H]

/-- Every operator $A$ satisfying $c I \preceq A$ with $c > 0$ is invertible in `H →L[ℝ] H`. -/
theorem isUnit_of_smul_one_le {A : H →L[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hA : c • (1 : H →L[ℝ] H) ≤ A) : IsUnit A := by
  refine isUnit_of_forall_le_norm_inner_map A (c := ⟨c, hc.le⟩) hc fun x ↦ ?_
  calc ‖x‖ ^ 2 * (⟨c, hc.le⟩ : NNReal) = c * ‖x‖ ^ 2 := by change ‖x‖ ^ 2 * c = c * ‖x‖ ^ 2; ring
    _ ≤ ⟪A x, x⟫_ℝ := inner_ge_of_smul_one_le hA x
    _ ≤ |⟪A x, x⟫_ℝ| := le_abs_self _
    _ = ‖⟪A x, x⟫_ℝ‖ := (Real.norm_eq_abs _).symm

private theorem comp_inverse_of_smul_one_le {A : H →L[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hA : c • (1 : H →L[ℝ] H) ≤ A) : A ∘L Ring.inverse A = 1 :=
  Ring.mul_inverse_cancel A (isUnit_of_smul_one_le hc hA)

private theorem inverse_comp_of_smul_one_le {A : H →L[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hA : c • (1 : H →L[ℝ] H) ≤ A) : Ring.inverse A ∘L A = 1 :=
  Ring.inverse_mul_cancel A (isUnit_of_smul_one_le hc hA)

theorem isSelfAdjoint_inverse_of_smul_one_le {A : H →L[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hA : c • (1 : H →L[ℝ] H) ≤ A) : IsSelfAdjoint (Ring.inverse A) := by
  have hAsa : A† = A :=
    isSelfAdjoint_iff'.mp (nonneg_iff_isPositive.mp (nonneg_of_smul_one_le hc.le hA)).isSelfAdjoint
  rw [isSelfAdjoint_iff']
  have h1 : (Ring.inverse A)† ∘L A = 1 := by
    have h := congr_arg ContinuousLinearMap.adjoint (comp_inverse_of_smul_one_le hc hA)
    simpa [adjoint_comp, adjoint_one, hAsa] using h
  have hr1 : ∀ T : H →L[ℝ] H, T ∘L (1 : H →L[ℝ] H) = T := fun T ↦ by ext x; simp
  have hl1 : ∀ T : H →L[ℝ] H, (1 : H →L[ℝ] H) ∘L T = T := fun T ↦ by ext x; simp
  calc (Ring.inverse A)† = ((Ring.inverse A)† ∘L A) ∘L Ring.inverse A := by
        rw [comp_assoc, comp_inverse_of_smul_one_le hc hA, hr1]
    _ = Ring.inverse A := by rw [h1, hl1]

theorem inverse_nonneg_of_smul_one_le {A : H →L[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hA : c • (1 : H →L[ℝ] H) ≤ A) : 0 ≤ Ring.inverse A := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨isSelfAdjoint_inverse_of_smul_one_le hc hA, fun x ↦ ?_⟩
  change 0 ≤ ⟪Ring.inverse A x, x⟫_ℝ
  set y : H := Ring.inverse A x
  have hx : A y = x := congr($(comp_inverse_of_smul_one_le hc hA) x)
  rw [← hx, real_inner_comm]
  exact (nonneg_iff_isPositive.mp (nonneg_of_smul_one_le hc.le hA)).re_inner_nonneg_left y

/-- Operator-norm bound $\|A^{-1}\| \le 1 / c$ whenever $c I \preceq A$ with $c > 0$. -/
theorem norm_inverse_le_of_smul_one_le {A : H →L[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hA : c • (1 : H →L[ℝ] H) ≤ A) : ‖Ring.inverse A‖ ≤ 1 / c := by
  refine (Ring.inverse A).opNorm_le_bound (by positivity) fun x ↦ ?_
  set y : H := Ring.inverse A x
  have hAy : A y = x := congr($(comp_inverse_of_smul_one_le hc hA) x)
  have hquad : c * ‖y‖ ^ 2 ≤ ‖x‖ * ‖y‖ := by
    calc c * ‖y‖ ^ 2 ≤ ⟪A y, y⟫_ℝ := inner_ge_of_smul_one_le hA y
      _ = ⟪x, y⟫_ℝ := by rw [hAy]
      _ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  by_cases hy : ‖y‖ = 0
  · rw [hy]; positivity
  · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
    have hcy : c * ‖y‖ ≤ ‖x‖ :=
      le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hquad) hy_pos
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc, mul_comm]; exact hcy

/-- For $c I \preceq A$ with $c > 0$, $(A^{-1})^{1/2} = A^{1/2} A^{-1}$. -/
theorem posSqrt_inverse_eq_posSqrt_comp_inverse {A : H →L[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hA : c • (1 : H →L[ℝ] H) ≤ A) :
    (Ring.inverse A).posSqrt = A.posSqrt ∘L Ring.inverse A := by
  have hA0 : 0 ≤ A := nonneg_of_smul_one_le hc.le hA
  have hR0 : 0 ≤ Ring.inverse A := inverse_nonneg_of_smul_one_le hc hA
  have hAR : A ∘L Ring.inverse A = 1 := comp_inverse_of_smul_one_le hc hA
  have hRA : Ring.inverse A ∘L A = 1 := inverse_comp_of_smul_one_le hc hA
  have hr1 : ∀ T : H →L[ℝ] H, T ∘L (1 : H →L[ℝ] H) = T := fun T ↦ by ext x; simp
  have hl1 : ∀ T : H →L[ℝ] H, (1 : H →L[ℝ] H) ∘L T = T := fun T ↦ by ext x; simp
  set B : H →L[ℝ] H := A.posSqrt
  set R : H →L[ℝ] H := Ring.inverse A
  have hBB : B ∘L B = A := posSqrt_comp_posSqrt hA0
  set l : H →L[ℝ] H := R ∘L B
  set r : H →L[ℝ] H := B ∘L R
  have hlB : l ∘L B = 1 := by rw [comp_assoc, hBB, hRA]
  have hBr : B ∘L r = 1 := by rw [← comp_assoc, hBB, hAR]
  have hlr : l = r := by
    calc l = l ∘L (B ∘L r) := by rw [hBr, hr1]
      _ = (l ∘L B) ∘L r := by rw [← comp_assoc]
      _ = r := by rw [hlB, hl1]
  have hrr : r ∘L r = R := by
    calc r ∘L r = (r ∘L B) ∘L R := by rw [← comp_assoc]
      _ = (l ∘L B) ∘L R := by rw [hlr]
      _ = R := by rw [hlB, hl1]
  have hr_sa : IsSelfAdjoint r := by
    rw [isSelfAdjoint_iff']
    have hRsa : R† = R := isSelfAdjoint_iff'.mp (isSelfAdjoint_inverse_of_smul_one_le hc hA)
    have hBsa : B† = B := adjoint_posSqrt A
    calc r† = R† ∘L B† := adjoint_comp B R
      _ = l := by rw [hRsa, hBsa]
      _ = r := hlr
  have hr_pos : 0 ≤ r := by
    rw [nonneg_iff_isPositive, isPositive_def']
    refine ⟨hr_sa, fun x ↦ ?_⟩
    change 0 ≤ ⟪r x, x⟫_ℝ
    set y : H := r x
    have hBy : B y = x := congr($hBr x)
    rw [← hBy, real_inner_comm]; exact (isPositive_posSqrt A).re_inner_nonneg_left y
  exact ((eq_posSqrt_iff hR0).mpr ⟨hr_pos, hrr⟩).symm

theorem posSqrt_comp_posSqrt_inverse_of_smul_one_le {A : H →L[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hA : c • (1 : H →L[ℝ] H) ≤ A) : A.posSqrt ∘L (Ring.inverse A).posSqrt = 1 := by
  rw [posSqrt_inverse_eq_posSqrt_comp_inverse hc hA, ← comp_assoc,
    posSqrt_comp_posSqrt (nonneg_of_smul_one_le hc.le hA), comp_inverse_of_smul_one_le hc hA]

theorem posSqrt_inverse_comp_posSqrt_of_smul_one_le {A : H →L[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hA : c • (1 : H →L[ℝ] H) ≤ A) : (Ring.inverse A).posSqrt ∘L A.posSqrt = 1 := by
  have h := congr_arg ContinuousLinearMap.adjoint
    (posSqrt_comp_posSqrt_inverse_of_smul_one_le hc hA)
  simpa only [adjoint_comp, adjoint_posSqrt, adjoint_one] using h

/-- Operator-norm bound $\|(A^{-1})^{1/2}\| \le 1 / \sqrt{c}$ whenever $c I \preceq A$ ($c > 0$). -/
theorem norm_posSqrt_inverse_le_of_smul_one_le {A : H →L[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hA : c • (1 : H →L[ℝ] H) ≤ A) : ‖(Ring.inverse A).posSqrt‖ ≤ 1 / Real.sqrt c := by
  have hR0 : 0 ≤ Ring.inverse A := inverse_nonneg_of_smul_one_le hc hA
  have hRnorm : ‖Ring.inverse A‖ ≤ 1 / c := norm_inverse_le_of_smul_one_le hc hA
  refine (Ring.inverse A).posSqrt.opNorm_le_bound (by positivity) fun x ↦ ?_
  have hsq : ‖(Ring.inverse A).posSqrt x‖ ^ 2 ≤ (1 / Real.sqrt c * ‖x‖) ^ 2 := by
    calc ‖(Ring.inverse A).posSqrt x‖ ^ 2
        = ⟪Ring.inverse A x, x⟫_ℝ := norm_posSqrt_apply_sq hR0 x
      _ ≤ ‖Ring.inverse A x‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ (‖Ring.inverse A‖ * ‖x‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right ((Ring.inverse A).le_opNorm x) (norm_nonneg x)
      _ ≤ ((1 / c) * ‖x‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hRnorm (norm_nonneg x)) (norm_nonneg x)
      _ = (1 / Real.sqrt c) ^ 2 * ‖x‖ ^ 2 := by rw [div_pow, one_pow, Real.sq_sqrt hc.le]; ring
      _ = (1 / Real.sqrt c * ‖x‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- The positive square root $(T + \lambda I)^{1/2}$. -/
noncomputable def regSqrt (T : H →L[ℝ] H) (lam : ℝ) : H →L[ℝ] H := (regOp T lam).posSqrt
theorem regSqrt_def (T : H →L[ℝ] H) (lam : ℝ) : regSqrt T lam = (regOp T lam).posSqrt := by rfl

/-- The inverse positive square root $(T + \lambda I)^{-1/2}$. -/
noncomputable def resolventSqrt (T : H →L[ℝ] H) (lam : ℝ) : H →L[ℝ] H :=
  (resolventOp T lam).posSqrt
theorem resolventSqrt_def (T : H →L[ℝ] H) (lam : ℝ) :
    resolventSqrt T lam = (resolventOp T lam).posSqrt := by rfl

theorem isSelfAdjoint_regOp {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) (lam : ℝ) :
    IsSelfAdjoint (regOp T lam) := by
  rw [isSelfAdjoint_iff'] at hT ⊢; simp [regOp_def, hT, adjoint_one]
theorem isSelfAdjoint_regSqrt (T : H →L[ℝ] H) (lam : ℝ) :
    IsSelfAdjoint (regSqrt T lam) := by rw [isSelfAdjoint_iff', regSqrt_def, adjoint_posSqrt]
theorem isSelfAdjoint_resolventSqrt (T : H →L[ℝ] H) (lam : ℝ) :
    IsSelfAdjoint (resolventSqrt T lam) := by
  rw [isSelfAdjoint_iff', resolventSqrt_def, adjoint_posSqrt]
theorem isUnit_regOp {T : H →L[ℝ] H} (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (regOp T lam) := isUnit_of_smul_one_le hlam (smul_one_le_regOp hT lam)

@[simp] theorem regOp_comp_resolventOp {T : H →L[ℝ] H} (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 < lam) :
    regOp T lam ∘L resolventOp T lam = 1 :=
  comp_inverse_of_smul_one_le hlam (smul_one_le_regOp hT lam)
@[simp] theorem resolventOp_comp_regOp {T : H →L[ℝ] H} (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 < lam) :
    resolventOp T lam ∘L regOp T lam = 1 :=
  inverse_comp_of_smul_one_le hlam (smul_one_le_regOp hT lam)
theorem regOp_resolventOp_apply {T : H →L[ℝ] H} (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 < lam) (x : H) :
    regOp T lam (resolventOp T lam x) = x := congr($(regOp_comp_resolventOp hT hlam) x)
theorem resolventOp_regOp_apply {T : H →L[ℝ] H} (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 < lam) (x : H) :
    resolventOp T lam (regOp T lam x) = x := congr($(resolventOp_comp_regOp hT hlam) x)
theorem isSelfAdjoint_resolventOp {T : H →L[ℝ] H} (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 < lam) :
    IsSelfAdjoint (resolventOp T lam) :=
  isSelfAdjoint_inverse_of_smul_one_le hlam (smul_one_le_regOp hT lam)
theorem resolventOp_nonneg {T : H →L[ℝ] H} (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ resolventOp T lam := inverse_nonneg_of_smul_one_le hlam (smul_one_le_regOp hT lam)
theorem norm_resolventOp_le {T : H →L[ℝ] H} (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 < lam) :
    ‖resolventOp T lam‖ ≤ 1 / lam := norm_inverse_le_of_smul_one_le hlam (smul_one_le_regOp hT lam)

@[simp] theorem regSqrt_comp_regSqrt {T : H →L[ℝ] H} (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 ≤ lam) :
    regSqrt T lam ∘L regSqrt T lam = regOp T lam := posSqrt_comp_posSqrt (regOp_nonneg hT hlam)
@[simp] theorem resolventSqrt_comp_resolventSqrt {T : H →L[ℝ] H} (hT : 0 ≤ T) {lam : ℝ}
    (hlam : 0 < lam) : resolventSqrt T lam ∘L resolventSqrt T lam = resolventOp T lam :=
  posSqrt_comp_posSqrt (resolventOp_nonneg hT hlam)
@[simp] theorem regSqrt_comp_resolventSqrt {T : H →L[ℝ] H} (hT : 0 ≤ T) {lam : ℝ}
    (hlam : 0 < lam) : regSqrt T lam ∘L resolventSqrt T lam = 1 :=
  posSqrt_comp_posSqrt_inverse_of_smul_one_le hlam (smul_one_le_regOp hT lam)
@[simp] theorem resolventSqrt_comp_regSqrt {T : H →L[ℝ] H} (hT : 0 ≤ T) {lam : ℝ}
    (hlam : 0 < lam) : resolventSqrt T lam ∘L regSqrt T lam = 1 :=
  posSqrt_inverse_comp_posSqrt_of_smul_one_le hlam (smul_one_le_regOp hT lam)
theorem norm_resolventSqrt_le {T : H →L[ℝ] H} (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 < lam) :
    ‖resolventSqrt T lam‖ ≤ 1 / Real.sqrt lam :=
  norm_posSqrt_inverse_le_of_smul_one_le hlam (smul_one_le_regOp hT lam)

theorem HasMinEigenvalue.norm_resolventOp_le {SigmaCov : H →L[ℝ] H} {η : ℝ}
    (h : HasMinEigenvalue SigmaCov η) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖resolventOp SigmaCov lam‖ ≤ 1 / η :=
  norm_inverse_le_of_smul_one_le h.1 (smul_one_le_regOp_of_lowerBound h.2 hlam)
theorem HasMinEigenvalue.norm_resolventSqrt_le {SigmaCov : H →L[ℝ] H} {η : ℝ}
    (h : HasMinEigenvalue SigmaCov η) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖resolventSqrt SigmaCov lam‖ ≤ 1 / Real.sqrt η :=
  norm_posSqrt_inverse_le_of_smul_one_le h.1 (smul_one_le_regOp_of_lowerBound h.2 hlam)
theorem HasMinEigenvalue.lam_mul_norm_resolventSqrt_apply_le {SigmaCov : H →L[ℝ] H} {η : ℝ}
    (h : HasMinEigenvalue SigmaCov η) {lam : ℝ} (hlam : 0 ≤ lam) (f : H) :
    lam * ‖resolventSqrt SigmaCov lam f‖ ≤ (lam / Real.sqrt η) * ‖f‖ := by
  calc lam * ‖resolventSqrt SigmaCov lam f‖
      ≤ lam * (‖resolventSqrt SigmaCov lam‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left ((resolventSqrt SigmaCov lam).le_opNorm f) hlam
    _ ≤ lam * ((1 / Real.sqrt η) * ‖f‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (h.norm_resolventSqrt_le hlam) (norm_nonneg f)) hlam
    _ = (lam / Real.sqrt η) * ‖f‖ := by ring

end ResolventAndSqrt

/-! ### 3. Perturbation scale factors, whitened covariance deviation, and Neumann bounds -/

section PerturbationScaleBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The operator scale factor
$\mathcal{S}_1 = \|(\hat{\Sigma} + \lambda I)^{-1/2} (\Sigma + \lambda I)^{1/2}\|$. -/
noncomputable def estScaleFactor (SigmaHat SigmaCov : H →L[ℝ] H) (lam : ℝ) : ℝ :=
  ‖resolventSqrt SigmaHat lam ∘L regSqrt SigmaCov lam‖
theorem estScaleFactor_def (SigmaHat SigmaCov : H →L[ℝ] H) (lam : ℝ) :
    estScaleFactor SigmaHat SigmaCov lam =
      ‖resolventSqrt SigmaHat lam ∘L regSqrt SigmaCov lam‖ := by rfl
theorem estScaleFactor_nonneg (SigmaHat SigmaCov : H →L[ℝ] H) (lam : ℝ) :
    0 ≤ estScaleFactor SigmaHat SigmaCov lam := norm_nonneg _

/-- The whitened residual norm
$\mathcal{S}_2 = \|(\Sigma + \lambda I)^{-1/2} (-\lambda f + \text{noise})\|_{\mathcal{H}}$. -/
noncomputable def estResidualNorm (SigmaCov : H →L[ℝ] H) (lam : ℝ) (f noise : H) : ℝ :=
  ‖resolventSqrt SigmaCov lam (-(lam • f) + noise)‖
theorem estResidualNorm_def (SigmaCov : H →L[ℝ] H) (lam : ℝ) (f noise : H) :
    estResidualNorm SigmaCov lam f noise =
      ‖resolventSqrt SigmaCov lam (-(lam • f) + noise)‖ := by rfl
theorem estResidualNorm_nonneg (SigmaCov : H →L[ℝ] H) (lam : ℝ) (f noise : H) :
    0 ≤ estResidualNorm SigmaCov lam f noise := norm_nonneg _

/-- Triangle-inequality decomposition of $\mathcal{S}_2$ into noise and bias components. -/
theorem estResidualNorm_le_add {SigmaCov : H →L[ℝ] H} {lam : ℝ} (hlam : 0 ≤ lam) (f noise : H) :
    estResidualNorm SigmaCov lam f noise ≤
      ‖resolventSqrt SigmaCov lam noise‖ + lam * ‖resolventSqrt SigmaCov lam f‖ := by
  rw [estResidualNorm_def, map_add, map_neg, map_smul, add_comm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam]

/-- Under $\eta I \preceq \Sigma$ ($\eta > 0$) and $\lambda \ge 0$,
$\mathcal{S}_2 \le \|(\Sigma + \lambda I)^{-1/2} \text{noise}\|_{\mathcal{H}} +
\frac{\lambda}{\sqrt{\eta}} \|f\|_{\mathcal{H}}$. -/
theorem HasMinEigenvalue.estResidualNorm_le {SigmaCov : H →L[ℝ] H} {η : ℝ}
    (hSigma : HasMinEigenvalue SigmaCov η) {lam : ℝ} (hlam : 0 ≤ lam) (f noise : H) :
    estResidualNorm SigmaCov lam f noise ≤
      ‖resolventSqrt SigmaCov lam noise‖ + (lam / Real.sqrt η) * ‖f‖ :=
  (estResidualNorm_le_add hlam f noise).trans
    (add_le_add le_rfl (hSigma.lam_mul_norm_resolventSqrt_apply_le hlam f))

/-- The whitened covariance deviation operator
$B_t = (\Sigma + \lambda I)^{-1/2} (\Sigma - \hat{\Sigma}) (\Sigma + \lambda I)^{-1/2}$. -/
noncomputable def covDeviationOp (SigmaHat SigmaCov : H →L[ℝ] H) (lam : ℝ) : H →L[ℝ] H :=
  resolventSqrt SigmaCov lam ∘L (SigmaCov - SigmaHat) ∘L resolventSqrt SigmaCov lam

theorem covDeviationOp_def (SigmaHat SigmaCov : H →L[ℝ] H) (lam : ℝ) :
    covDeviationOp SigmaHat SigmaCov lam =
      resolventSqrt SigmaCov lam ∘L (SigmaCov - SigmaHat) ∘L resolventSqrt SigmaCov lam := by rfl

theorem isSelfAdjoint_covDeviationOp {SigmaHat SigmaCov : H →L[ℝ] H}
    (hHat : IsSelfAdjoint SigmaHat) (hSigma : IsSelfAdjoint SigmaCov) (lam : ℝ) :
    IsSelfAdjoint (covDeviationOp SigmaHat SigmaCov lam) := by
  rw [isSelfAdjoint_iff'] at hHat hSigma ⊢
  simp [covDeviationOp_def, resolventSqrt_def, ← comp_assoc, adjoint_posSqrt, hHat, hSigma]

/-- Operator factorization of the resolvent through $(\Sigma + \lambda I)^{\pm 1/2}$. -/
theorem resolventOp_eq_factorized {SigmaHat SigmaCov : H →L[ℝ] H} (hHat : 0 ≤ SigmaHat)
    (hSigma : 0 ≤ SigmaCov) {lam : ℝ} (hlam : 0 < lam) (v : H) :
    resolventOp SigmaHat lam v = resolventSqrt SigmaHat lam
        ((resolventSqrt SigmaHat lam ∘L regSqrt SigmaCov lam) (resolventSqrt SigmaCov lam v)) := by
  have h1 : regSqrt SigmaCov lam (resolventSqrt SigmaCov lam v) = v :=
    congr($(regSqrt_comp_resolventSqrt hSigma hlam) v)
  have h2 :
      resolventSqrt SigmaHat lam (resolventSqrt SigmaHat lam v) = resolventOp SigmaHat lam v :=
    congr($(resolventSqrt_comp_resolventSqrt hHat hlam) v)
  rw [comp_apply, h1, h2]

/-- Factorization $(\hat{\Sigma} + \lambda I)^{-1/2} =
((\hat{\Sigma} + \lambda I)^{-1/2} (\Sigma + \lambda I)^{1/2}) (\Sigma + \lambda I)^{-1/2}$. -/
theorem resolventSqrt_eq_comp_regSqrt_comp_resolventSqrt {SigmaHat SigmaCov : H →L[ℝ] H}
    (hSigma : 0 ≤ SigmaCov) {lam : ℝ} (hlam : 0 < lam) :
    resolventSqrt SigmaHat lam =
      (resolventSqrt SigmaHat lam ∘L regSqrt SigmaCov lam) ∘L resolventSqrt SigmaCov lam := by
  rw [comp_assoc, regSqrt_comp_resolventSqrt hSigma hlam]; ext x; simp

/-- Under $\eta I \preceq \Sigma$ ($\eta > 0$) and $\lambda > 0$,
$\|(\hat{\Sigma} + \lambda I)^{-1/2}\| \le \mathcal{S}_1 / \sqrt{\eta}$. -/
theorem norm_resolventSqrt_le_estScaleFactor_div_sqrt_eta {SigmaHat SigmaCov : H →L[ℝ] H}
    {η : ℝ} (hSigma : HasMinEigenvalue SigmaCov η) {lam : ℝ} (hlam : 0 < lam) :
    ‖resolventSqrt SigmaHat lam‖ ≤ estScaleFactor SigmaHat SigmaCov lam / Real.sqrt η := by
  rw [resolventSqrt_eq_comp_regSqrt_comp_resolventSqrt hSigma.SigmaCov_nonneg hlam]
  calc ‖(resolventSqrt SigmaHat lam ∘L regSqrt SigmaCov lam) ∘L resolventSqrt SigmaCov lam‖
      ≤ ‖resolventSqrt SigmaHat lam ∘L regSqrt SigmaCov lam‖ * ‖resolventSqrt SigmaCov lam‖ :=
        opNorm_comp_le _ _
    _ ≤ estScaleFactor SigmaHat SigmaCov lam * (1 / Real.sqrt η) :=
        mul_le_mul_of_nonneg_left (hSigma.norm_resolventSqrt_le hlam.le)
          (estScaleFactor_nonneg SigmaHat SigmaCov lam)
    _ = estScaleFactor SigmaHat SigmaCov lam / Real.sqrt η := by ring

/-- Congruence identity connecting $1 - B_t$ and $\hat{\Sigma} + \lambda I$. -/
theorem regSqrt_comp_one_sub_covDeviationOp {SigmaCov : H →L[ℝ] H} (hSigma : 0 ≤ SigmaCov)
    {lam : ℝ} (hlam : 0 < lam) (SigmaHat : H →L[ℝ] H) :
    regSqrt SigmaCov lam ∘L (1 - covDeviationOp SigmaHat SigmaCov lam) ∘L regSqrt SigmaCov lam =
      regOp SigmaHat lam := by
  have h1 := regSqrt_comp_regSqrt hSigma hlam.le
  have h2 := regSqrt_comp_resolventSqrt hSigma hlam
  have h3 := resolventSqrt_comp_regSqrt hSigma hlam
  have hsub :
      regSqrt SigmaCov lam ∘L covDeviationOp SigmaHat SigmaCov lam ∘L regSqrt SigmaCov lam =
        SigmaCov - SigmaHat := by
    calc regSqrt SigmaCov lam ∘L covDeviationOp SigmaHat SigmaCov lam ∘L regSqrt SigmaCov lam
        = (regSqrt SigmaCov lam ∘L resolventSqrt SigmaCov lam) ∘L (SigmaCov - SigmaHat) ∘L
            (resolventSqrt SigmaCov lam ∘L regSqrt SigmaCov lam) := by
          simp only [covDeviationOp_def, comp_assoc]
      _ = SigmaCov - SigmaHat := by rw [h2, h3]; ext x; simp
  calc regSqrt SigmaCov lam ∘L (1 - covDeviationOp SigmaHat SigmaCov lam) ∘L regSqrt SigmaCov lam
      = regSqrt SigmaCov lam ∘L regSqrt SigmaCov lam -
          regSqrt SigmaCov lam ∘L covDeviationOp SigmaHat SigmaCov lam ∘L regSqrt SigmaCov lam := by
        ext x; simp
    _ = regOp SigmaCov lam - (SigmaCov - SigmaHat) := by rw [h1, hsub]
    _ = regOp SigmaHat lam := by ext x; simp only [sub_apply, regOp_apply]; abel

/-- **Neumann bound on the squared operator scale factor $\mathcal{S}_1^2$.** When
$\hat{\Sigma} \succeq 0$, $\Sigma \succeq 0$, $\lambda > 0$, and $\|B_t\| < 1$,
$\mathcal{S}_1^2 \le (1 - \|B_t\|)^{-1}$. -/
theorem estScaleFactor_sq_le_inv_one_sub {SigmaHat SigmaCov : H →L[ℝ] H}
    (hHat : 0 ≤ SigmaHat) (hSigma : 0 ≤ SigmaCov) {lam : ℝ} (hlam : 0 < lam)
    (hB : ‖covDeviationOp SigmaHat SigmaCov lam‖ < 1) :
    (estScaleFactor SigmaHat SigmaCov lam) ^ 2 ≤
      (1 - ‖covDeviationOp SigmaHat SigmaCov lam‖)⁻¹ := by
  set T : H →L[ℝ] H := resolventSqrt SigmaHat lam ∘L regSqrt SigmaCov lam
  set B : H →L[ℝ] H := covDeviationOp SigmaHat SigmaCov lam
  have h1B_pos : 0 < 1 - ‖B‖ := sub_pos.mpr hB
  have hT_le : ‖T‖ ≤ Real.sqrt ((1 - ‖B‖)⁻¹) := by
    refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ ?_
    set u : H := resolventOp SigmaHat lam (regSqrt SigmaCov lam x)
    set w : H := regSqrt SigmaCov lam u
    have hAdj : (regSqrt SigmaCov lam)† = regSqrt SigmaCov lam := by
      rw [regSqrt_def, adjoint_posSqrt]
    have hTx_sq : ‖T x‖ ^ 2 = ⟪u, regSqrt SigmaCov lam x⟫_ℝ := by
      have hTx : T x = (resolventOp SigmaHat lam).posSqrt (regSqrt SigmaCov lam x) := by
        rw [← resolventSqrt_def]; rfl
      rw [hTx, norm_posSqrt_apply_sq (resolventOp_nonneg hHat hlam)]; rfl
    have hTx_le_wx : ‖T x‖ ^ 2 ≤ ‖w‖ * ‖x‖ := by
      rw [hTx_sq, ← adjoint_inner_left (regSqrt SigmaCov lam), hAdj]
      exact real_inner_le_norm w x
    have hReg_u : regOp SigmaHat lam u = regSqrt SigmaCov lam x :=
      regOp_resolventOp_apply hHat hlam (regSqrt SigmaCov lam x)
    have hTx_eq_1B : ‖T x‖ ^ 2 = ⟪(1 - B) w, w⟫_ℝ := by
      have hcong : regOp SigmaHat lam u = regSqrt SigmaCov lam ((1 - B) w) := by
        have h := congr($(regSqrt_comp_one_sub_covDeviationOp hSigma hlam SigmaHat) u)
        simpa only [comp_apply] using h.symm
      rw [hTx_sq, ← hReg_u, hcong, ← adjoint_inner_left (regSqrt SigmaCov lam), hAdj,
        real_inner_comm]
    have h1B_lower : (1 - ‖B‖) * ‖w‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
      rw [hTx_eq_1B]
      have hBw : ⟪B w, w⟫_ℝ ≤ ‖B‖ * ‖w‖ ^ 2 := by
        calc ⟪B w, w⟫_ℝ ≤ ‖B w‖ * ‖w‖ := real_inner_le_norm (B w) w
          _ ≤ (‖B‖ * ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right (B.le_opNorm w) (norm_nonneg w)
          _ = ‖B‖ * ‖w‖ ^ 2 := by ring
      have hsub : ⟪(1 - B) w, w⟫_ℝ = ‖w‖ ^ 2 - ⟪B w, w⟫_ℝ := by
        simp only [sub_apply, one_apply_eq_self, inner_sub_left, real_inner_self_eq_norm_sq]
      linarith
    have hsq_bound : ‖T x‖ ^ 2 ≤ (Real.sqrt ((1 - ‖B‖)⁻¹) * ‖x‖) ^ 2 := by
      by_cases hw0 : ‖w‖ = 0
      · exact (by simpa [hw0] using hTx_le_wx : ‖T x‖ ^ 2 ≤ 0).trans (sq_nonneg _)
      · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
        have h1Bw_le_x : (1 - ‖B‖) * ‖w‖ ≤ ‖x‖ := le_of_mul_le_mul_right
            (by simpa [sq, mul_assoc, mul_comm ‖w‖ ‖x‖] using h1B_lower.trans hTx_le_wx) hw_pos
        have hw_le : ‖w‖ ≤ (1 - ‖B‖)⁻¹ * ‖x‖ := by
          rw [inv_mul_eq_div, le_div_iff₀ h1B_pos, mul_comm]; exact h1Bw_le_x
        calc ‖T x‖ ^ 2 ≤ ‖w‖ * ‖x‖ := hTx_le_wx
          _ ≤ ((1 - ‖B‖)⁻¹ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right hw_le (norm_nonneg x)
          _ = (Real.sqrt ((1 - ‖B‖)⁻¹) * ‖x‖) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr h1B_pos.le)]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_bound
  rw [estScaleFactor_def]
  calc ‖T‖ ^ 2 ≤ (Real.sqrt ((1 - ‖B‖)⁻¹)) ^ 2 := pow_le_pow_left₀ (norm_nonneg T) hT_le 2
    _ = (1 - ‖B‖)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr h1B_pos.le)

/-- **Coercivity perturbation bound on $\mathcal{S}_1^2$ when $\|B_t\| \le 1 / 2$.** -/
theorem estScaleFactor_sq_le_two_of_norm_le_half {SigmaHat SigmaCov : H →L[ℝ] H}
    (hHat : 0 ≤ SigmaHat) (hSigma : 0 ≤ SigmaCov) {lam : ℝ} (hlam : 0 < lam)
    (hB : ‖covDeviationOp SigmaHat SigmaCov lam‖ ≤ 1 / 2) :
    (estScaleFactor SigmaHat SigmaCov lam) ^ 2 ≤ 2 := by
  calc (estScaleFactor SigmaHat SigmaCov lam) ^ 2
      ≤ (1 - ‖covDeviationOp SigmaHat SigmaCov lam‖)⁻¹ :=
        estScaleFactor_sq_le_inv_one_sub hHat hSigma hlam (by linarith)
    _ ≤ ((1 : ℝ) / 2)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    _ = 2 := by norm_num

/-- **Uniform $\sqrt{2}$ bound on $\mathcal{S}_1$ when $\|B_t\| \le 1 / 2$.** -/
theorem estScaleFactor_le_sqrt_two_of_norm_le_half {SigmaHat SigmaCov : H →L[ℝ] H}
    (hHat : 0 ≤ SigmaHat) (hSigma : 0 ≤ SigmaCov) {lam : ℝ} (hlam : 0 < lam)
    (hB : ‖covDeviationOp SigmaHat SigmaCov lam‖ ≤ 1 / 2) :
    estScaleFactor SigmaHat SigmaCov lam ≤ Real.sqrt 2 := by
  have hsq : (estScaleFactor SigmaHat SigmaCov lam) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    exact estScaleFactor_sq_le_two_of_norm_le_half hHat hSigma hlam hB
  exact (sq_le_sq₀ (estScaleFactor_nonneg _ _ _) (Real.sqrt_nonneg 2)).mp hsq

end PerturbationScaleBounds

end Papers.arxiv_2306_17329
