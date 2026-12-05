module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent P. Grande, Michael T. Schaub,
   "Non-isotropic Persistent Homology: Leveraging the Metric Dependency of PH",
   arXiv:2310.16437v1, https://arxiv.org/abs/2310.16437v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Directional Scaling Operators, Anisotropic Metrics, and Outlier Distances

This module formalizes the metric families introduced in Section 3 of
*Non-isotropic Persistent Homology: Leveraging the Metric Dependency of PH* (`arXiv:2310.16437v1`):
- the planar axis-weighted Euclidean metric $d_{\alpha,\beta}$ on $\mathbb{R}^2$,
- the directional scaling linear map
  $S_{\mathbf{u},\alpha}(x) = x + (\alpha - 1)\langle \mathbf{u}, x\rangle \mathbf{u}$ on
  $\mathbb{R}^n$, its independence of the choice of orthonormal basis with first vector
  $\mathbf{u}$, the induced metric $d_{\mathbf{u},\alpha}$, and the isometry between
  $(X, d_{\mathbf{u},\alpha})$ and $(X_{\mathbf{u},\alpha}, d_{\mathrm{Eucl}})$,
- the density-reweighted outlier distance $d_\mu(x,y) = 2 d(x,y)/(\mu(x)+\mu(y))$ and Gaussian
  kernel density weights $\mu_\delta$.

## Main declarations

- `Papers.arxiv_2310_16437.anisotropicDist2D`: planar weighted metric $d_{\alpha,\beta}$.
- `Papers.arxiv_2310_16437.dirScale`: directional scaling operator $S_{\mathbf{u},\alpha}$.
- `Papers.arxiv_2310_16437.dirScale_eq_basis_diag`: basis-independence identity showing
  $U^{-1} \mathrm{diag}(\alpha, 1, \dots, 1) U x = S_{\mathbf{u},\alpha}(x)$ for every
  orthonormal basis $U$ with first vector $\mathbf{u}$.
- `Papers.arxiv_2310_16437.real_inner_dirScale_left`: self-adjointness of $S_{\mathbf{u},\alpha}$.
- `Papers.arxiv_2310_16437.dirDist`: directional scaled distance $d_{\mathbf{u},\alpha}$.
- `Papers.arxiv_2310_16437.scaledPointCloud`,
  `Papers.arxiv_2310_16437.isometryEquiv_dirScale_scaledPointCloud`: scaled point cloud
  $X_{\mathbf{u},\alpha}$ and isometric bijection
  $(X, d_{\mathbf{u},\alpha}) \simeqᵢ (X_{\mathbf{u},\alpha}, d_{\mathrm{Eucl}})$.
- `Papers.arxiv_2310_16437.outlierDist`, `Papers.arxiv_2310_16437.outlierKernelWeight`:
  density-reweighted outlier distance $d_\mu$ and kernel density weights $\mu_\delta$.

## Source correspondence

- : `anisotropicDist2D`, `anisotropicDist2DMetricSpace`,
  `anisotropicDist2D_one_one`.
- Section 3.2 (`S_{\mathbf{u},\alpha}`, `d_{\mathbf{u},\alpha}`, `X_{\mathbf{u},\alpha}`):
  `dirScale`, `dirScale_eq_basis_diag`, `real_inner_dirScale_left`, `dirDist`,
  `dirDistMetricSpace`, `dirDist_zero_self_eq_zero`, `dirDist_finTwo_eq_anisotropicDist2D`,
  `scaledPointCloud`, `isometry_dirScale_scaledPointCloud`,
  `isometryEquiv_dirScale_scaledPointCloud`.
- Section 3.3: `outlierDist`,
  `outlierDist_not_triangle`, `outlierDist_kernelWeight_not_triangle`, `outlierKernelRaw`,
  `outlierKernelWeight`, `mean_outlierKernelWeight_eq_one`, `tendsto_outlierKernelWeight_atTop`,
  `tendsto_outlierKernelWeight_threePoints_zero`.

## Formalization Notes

See `README.md#formalization-notes`: Definition 3.6 calls $d_\mu$ a metric, whereas it fails
the triangle inequality in general (even for the paper's Gaussian kernel weight $\mu_\delta$ on
$\{0, 1, 2\} \subset \mathbb{R}$ for every $\delta > 0$, see
`outlierDist_kernelWeight_not_triangle`), and the remark following Definition 3.6 states that
$\delta \to 0$ recovers the original metric, whereas $\mu_\delta \to 1$ holds as
$\delta \to +\infty$ (`tendsto_outlierKernelWeight_atTop`) and fails as $\delta \to 0^+$
(`tendsto_outlierKernelWeight_threePoints_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2310_16437

open scoped InnerProductSpace RealInnerProductSpace

/-! ### Section 3.1: Planar Axis-Weighted Metrics $d_{\alpha,\beta}$ -/

section Anisotropic2D

/-- Planar axis-weighted distance
$d_{\alpha,\beta}(p, q) = \sqrt{\alpha (p_0 - q_0)^2 + \beta (p_1 - q_1)^2}$ on $\mathbb{R}^2$. -/
noncomputable def anisotropicDist2D (α β : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (α * (p 0 - q 0) ^ 2 + β * (p 1 - q 1) ^ 2)

/-- Definitional formula for `anisotropicDist2D`. -/
theorem anisotropicDist2D_def (α β : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    anisotropicDist2D α β p q = Real.sqrt (α * (p 0 - q 0) ^ 2 + β * (p 1 - q 1) ^ 2) := rfl

/-- Diagonal rescaling map $(x_0, x_1) \mapsto (\sqrt{\alpha} x_0, \sqrt{\beta} x_1)$ on
$\mathbb{R}^2$. -/
noncomputable def axisScale2D (α β : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.sqrt α * p 0, Real.sqrt β * p 1]

/-- Definitional formula for `axisScale2D`. -/
theorem axisScale2D_def (α β : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    axisScale2D α β p = !₂[Real.sqrt α * p 0, Real.sqrt β * p 1] := rfl

/-- Coordinate evaluation of `axisScale2D` at index `0`. -/
@[simp, grind =]
lemma axisScale2D_zero (α β : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    axisScale2D α β p 0 = Real.sqrt α * p 0 := rfl

/-- Coordinate evaluation of `axisScale2D` at index `1`. -/
@[simp, grind =]
lemma axisScale2D_one (α β : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    axisScale2D α β p 1 = Real.sqrt β * p 1 := rfl

/-- For $\alpha, \beta \ge 0$, $d_{\alpha,\beta}(p, q)$ equals the Euclidean distance between
`axisScale2D α β p` and `axisScale2D α β q`. -/
theorem anisotropicDist2D_eq_dist_axisScale2D {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    anisotropicDist2D α β p q = dist (axisScale2D α β p) (axisScale2D α β q) := by
  rw [anisotropicDist2D_def, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [axisScale2D_zero, axisScale2D_one, Real.dist_eq]
  congr 1
  have h0 : |Real.sqrt α * p 0 - Real.sqrt α * q 0| ^ 2 = α * (p 0 - q 0) ^ 2 := by
    rw [sq_abs, ← mul_sub, mul_pow, Real.sq_sqrt hα]
  have h1 : |Real.sqrt β * p 1 - Real.sqrt β * q 1| ^ 2 = β * (p 1 - q 1) ^ 2 := by
    rw [sq_abs, ← mul_sub, mul_pow, Real.sq_sqrt hβ]
  rw [h0, h1]

/-- For $\alpha, \beta > 0$, `axisScale2D α β` is injective. -/
theorem axisScale2D_injective {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Function.Injective (axisScale2D α β) := by
  intro p q hpq
  ext i
  fin_cases i
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpq
    simp only [axisScale2D_zero] at h0
    exact mul_left_cancel₀ (Real.sqrt_pos.mpr hα).ne' h0
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hpq
    simp only [axisScale2D_one] at h1
    exact mul_left_cancel₀ (Real.sqrt_pos.mpr hβ).ne' h1

/-- For $\alpha, \beta > 0$, `anisotropicDist2D α β` induces a `MetricSpace` structure on
$\mathbb{R}^2$. -/
@[instance_reducible]
noncomputable def anisotropicDist2DMetricSpace {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    MetricSpace (EuclideanSpace ℝ (Fin 2)) :=
  (MetricSpace.induced (axisScale2D α β) (axisScale2D_injective hα hβ) inferInstance).replaceDist
    (anisotropicDist2D α β)
    (funext fun p ↦ funext fun q ↦ anisotropicDist2D_eq_dist_axisScale2D hα.le hβ.le p q)

/-- At $\alpha = \beta = 1$, $d_{1,1}$ coincides with the standard Euclidean distance. -/
@[simp, grind =]
theorem anisotropicDist2D_one_one (p q : EuclideanSpace ℝ (Fin 2)) :
    anisotropicDist2D 1 1 p q = dist p q := by
  rw [anisotropicDist2D_eq_dist_axisScale2D zero_le_one zero_le_one]
  have h1 : ∀ x : EuclideanSpace ℝ (Fin 2), axisScale2D 1 1 x = x := fun x ↦ by
    ext i; fin_cases i <;> simp
  rw [h1, h1]

end Anisotropic2D

/-! ### Section 3.2: Directional Scaling $S_{\mathbf{u},\alpha}$ and Metric $d_{\mathbf{u},\alpha}$
-/

section DirectionalScaling

variable {n : ℕ}

/-- Directional scaling linear operator
$S_{\mathbf{u},\alpha}(x) = x + (\alpha - 1) \langle \mathbf{u}, x \rangle \mathbf{u}$
on $\mathbb{R}^n$. -/
noncomputable def dirScale (u : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := x + ((α - 1) * ⟪u, x⟫_ℝ) • u
  map_add' x y := by
    rw [inner_add_right, mul_add, add_smul]
    abel
  map_smul' c x := by
    simp only [RingHom.id_apply, inner_smul_right, smul_add, smul_smul]
    ring_nf

/-- Definitional formula for `dirScale`. -/
theorem dirScale_def (u : EuclideanSpace ℝ (Fin n)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    dirScale u α x = x + ((α - 1) * ⟪u, x⟫_ℝ) • u := rfl

/-- Pointwise evaluation of `dirScale`. -/
@[simp, grind =]
lemma dirScale_apply (u : EuclideanSpace ℝ (Fin n)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    dirScale u α x = x + ((α - 1) * ⟪u, x⟫_ℝ) • u := rfl

/-- Along the unit direction $\mathbf{u}$,
$S_{\mathbf{u},\alpha}(\mathbf{u}) = \alpha \mathbf{u}$. -/
lemma dirScale_self {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (α : ℝ) :
    dirScale u α u = α • u := by
  rw [dirScale_apply, real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_smul, one_smul,
    add_sub_cancel]

/-- Orthogonal to $\mathbf{u}$, $S_{\mathbf{u},\alpha}(v) = v$. -/
lemma dirScale_of_inner_eq_zero {u v : EuclideanSpace ℝ (Fin n)} (huv : ⟪u, v⟫_ℝ = 0) (α : ℝ) :
    dirScale u α v = v := by
  simp [dirScale_apply, huv]

/-- Composition law
$S_{\mathbf{u},\alpha} \circ S_{\mathbf{u},\beta} = S_{\mathbf{u},\alpha\beta}$
for unit $\mathbf{u}$. -/
theorem dirScale_comp_dirScale {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (α β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    dirScale u α (dirScale u β x) = dirScale u (α * β) x := by
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  simp only [dirScale_apply, inner_add_right, inner_smul_right, huu, mul_one, add_assoc, ← add_smul]
  congr 2
  ring

/-- For $\alpha \ne 0$ and unit $\mathbf{u}$, $S_{\mathbf{u},\alpha}$ is invertible with inverse
$S_{\mathbf{u},\alpha^{-1}}$. -/
theorem dirScale_leftInverse {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {α : ℝ} (hα : α ≠ 0) :
    Function.LeftInverse (dirScale u α⁻¹) (dirScale u α) := fun x ↦ by
  rw [dirScale_comp_dirScale hu, inv_mul_cancel₀ hα]
  simp [dirScale_apply]

/-- For $\alpha \ne 0$ and unit $\mathbf{u}$, $S_{\mathbf{u},\alpha}$ is injective. -/
theorem dirScale_injective {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {α : ℝ} (hα : α ≠ 0) :
    Function.Injective (dirScale u α) :=
  (dirScale_leftInverse hu hα).injective

/-- Basis-independence of $S_{\mathbf{u},\alpha}$: for any orthonormal basis `b` of $\mathbb{R}^n$
with first basis vector `b 0 = u`, transforming coordinates by $U$, scaling the first coordinate by
$\alpha$, and transforming back by $U^{-1}$ agrees with `dirScale u α x`. -/
theorem dirScale_eq_basis_diag [NeZero n]
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    b.repr.symm (WithLp.toLp 2 fun i : Fin n ↦ (if i = 0 then α else 1) * b.repr x i) =
      dirScale (b 0) α x := by
  apply b.repr.injective
  ext i
  simp only [LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp, dirScale_apply, map_add,
    map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, OrthonormalBasis.repr_apply_apply]
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte, real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow, mul_one]
    ring
  · simp only [hi, ↓reduceIte, one_mul, b.orthonormal.2 hi, mul_zero, add_zero]

/-- Exact squared-norm identity
$\|S_{\mathbf{u},\alpha}(x)\|^2 = \|x\|^2 + (\alpha^2 - 1)\langle \mathbf{u}, x\rangle^2$
for unit $\mathbf{u}$. -/
theorem norm_dirScale_sq {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖dirScale u α x‖ ^ 2 = ‖x‖ ^ 2 + (α ^ 2 - 1) * ⟪u, x⟫_ℝ ^ 2 := by
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, dirScale_apply]
  rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, huu]
  simp only [conj_trivial]
  have hsymm : ⟪x, u⟫_ℝ = ⟪u, x⟫_ℝ := real_inner_comm u x
  rw [hsymm]
  ring

/-- For $1 \le \alpha$ and unit $\mathbf{u}$, directional scaling never contracts norms:
$\|x\| \le \|S_{\mathbf{u},\alpha}(x)\|$. -/
theorem norm_le_norm_dirScale {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {α : ℝ}
    (hα : 1 ≤ α) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ ‖dirScale u α x‖ := by
  have hsq : ‖x‖ ^ 2 ≤ ‖dirScale u α x‖ ^ 2 := by
    rw [norm_dirScale_sq hu]
    have hα2 : 0 ≤ α ^ 2 - 1 := by nlinarith
    have hinner : 0 ≤ ⟪u, x⟫_ℝ ^ 2 := sq_nonneg _
    linarith [mul_nonneg hα2 hinner]
  nlinarith [norm_nonneg x, norm_nonneg (dirScale u α x)]

/-- For $1 \le \alpha$ and unit $\mathbf{u}$, directional scaling expands norms by at most $\alpha$:
$\|S_{\mathbf{u},\alpha}(x)\| \le \alpha \|x\|$. -/
theorem norm_dirScale_le {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {α : ℝ}
    (hα : 1 ≤ α) (x : EuclideanSpace ℝ (Fin n)) :
    ‖dirScale u α x‖ ≤ α * ‖x‖ := by
  have hsq : ‖dirScale u α x‖ ^ 2 ≤ (α * ‖x‖) ^ 2 := by
    rw [norm_dirScale_sq hu, mul_pow]
    have hα2 : 0 ≤ α ^ 2 - 1 := by nlinarith
    have hcs : ⟪u, x⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
      have h := abs_real_inner_le_norm u x
      rw [hu, one_mul] at h
      nlinarith [abs_nonneg ⟪u, x⟫_ℝ, norm_nonneg x, sq_abs ⟪u, x⟫_ℝ]
    nlinarith
  have h0 : 0 ≤ α * ‖x‖ := mul_nonneg (by linarith) (norm_nonneg x)
  nlinarith [norm_nonneg (dirScale u α x)]

/-- Directionally scaled distance
$d_{\mathbf{u},\alpha}(x_1, x_2) = \|S_{\mathbf{u},\alpha}(x_1) - S_{\mathbf{u},\alpha}(x_2)\|_2$
on $\mathbb{R}^n$. -/
noncomputable def dirDist (u : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dist (dirScale u α x) (dirScale u α y)

/-- Definitional formula for `dirDist`. -/
theorem dirDist_def (u : EuclideanSpace ℝ (Fin n)) (α : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    dirDist u α x y = dist (dirScale u α x) (dirScale u α y) := rfl

/-- Norm formula $d_{\mathbf{u},\alpha}(x, y) = \|S_{\mathbf{u},\alpha}(x - y)\|$. -/
theorem dirDist_eq_norm_sub (u : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    dirDist u α x y = ‖dirScale u α (x - y)‖ := by
  rw [dirDist_def, dist_eq_norm, map_sub]

/-- For unit $\mathbf{u}$ and $\alpha \ne 0$, `dirDist u α` induces a `MetricSpace` structure on
$\mathbb{R}^n$. -/
@[instance_reducible]
noncomputable def dirDistMetricSpace {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {α : ℝ}
    (hα : α ≠ 0) : MetricSpace (EuclideanSpace ℝ (Fin n)) :=
  (MetricSpace.induced (dirScale u α) (dirScale_injective hu hα) inferInstance).replaceDist
    (dirDist u α) rfl

/-- At $\alpha = 0$ (projection onto $\mathbf{u}^\perp$), $d_{\mathbf{u},0}(0, \mathbf{u}) = 0$
despite $\mathbf{u} \ne 0$, explaining why $\alpha = 0$ is excluded from `MetricSpace`. -/
theorem dirDist_zero_self_eq_zero {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    dirDist u 0 0 u = 0 := by
  rw [dirDist_def, map_zero, dirScale_self hu 0, zero_smul, dist_self]

/-- On $\mathbb{R}^2$, scaling along the first coordinate basis vector $e_0$ by $\alpha$ agrees
with `anisotropicDist2D (α ^ 2) 1`. -/
theorem dirDist_finTwo_eq_anisotropicDist2D (α : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    dirDist (EuclideanSpace.single 0 1) α x y = anisotropicDist2D (α ^ 2) 1 x y := by
  have he0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  rw [dirDist_eq_norm_sub, anisotropicDist2D_def]
  have hsq : ‖dirScale (EuclideanSpace.single 0 1) α (x - y)‖ ^ 2 =
      α ^ 2 * (x 0 - y 0) ^ 2 + 1 * (x 1 - y 1) ^ 2 := by
    rw [norm_dirScale_sq he0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, EuclideanSpace.inner_single_left, conj_trivial,
      one_mul, PiLp.sub_apply]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Directionally scaled point cloud
$X_{\mathbf{u},\alpha} = \{S_{\mathbf{u},\alpha}(x) \mid x \in X\}$. -/
noncomputable def scaledPointCloud (u : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  dirScale u α '' X

/-- Definitional formula for `scaledPointCloud`. -/
theorem scaledPointCloud_def (u : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) :
    scaledPointCloud u α X = dirScale u α '' X := rfl

/-- Membership characterization for `scaledPointCloud`. -/
@[simp, grind =]
lemma mem_scaledPointCloud_iff {u : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ scaledPointCloud u α X ↔ ∃ x ∈ X, dirScale u α x = y := Iff.rfl

/-- Restriction of $S_{\mathbf{u},\alpha}$ to $X \to X_{\mathbf{u},\alpha}$. -/
noncomputable def dirScaleRestrict (u : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (x : X) : scaledPointCloud u α X :=
  ⟨dirScale u α x.1, x.1, x.2, rfl⟩

/-- Self-adjointness of the directional scaling operator:
$\langle S_{\mathbf{u},\alpha}(x), y \rangle = \langle x, S_{\mathbf{u},\alpha}(y) \rangle$. -/
theorem real_inner_dirScale_left (u : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪dirScale u α x, y⟫_ℝ = ⟪x, dirScale u α y⟫_ℝ := by
  simp only [dirScale_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial]
  rw [real_inner_comm x u]
  ring

/-- **Isometry of scaled point clouds**: $(X, d_{\mathbf{u},\alpha})$ is isometric
to $(X_{\mathbf{u},\alpha}, d_{\mathrm{Eucl}})$ via $S_{\mathbf{u},\alpha}$. -/
theorem isometry_dirScale_scaledPointCloud {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    {α : ℝ} (hα : α ≠ 0) (X : Set (EuclideanSpace ℝ (Fin n))) :
    @Isometry X (scaledPointCloud u α X)
      (@Subtype.pseudoMetricSpace _
        (dirDistMetricSpace hu hα).toPseudoMetricSpace _).toPseudoEMetricSpace
      inferInstance (dirScaleRestrict u α X) :=
  @Isometry.of_dist_eq _ _
    (@Subtype.pseudoMetricSpace _ (dirDistMetricSpace hu hα).toPseudoMetricSpace _)
    inferInstance _ fun _ _ ↦ rfl

/-- Surjectivity of `dirScaleRestrict u α X` onto `scaledPointCloud u α X`. -/
theorem dirScaleRestrict_surjective (u : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) :
    Function.Surjective (dirScaleRestrict u α X) := by
  rintro ⟨y, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

/-- Isometric bijection
$(X, d_{\mathbf{u},\alpha}) \simeqᵢ (X_{\mathbf{u},\alpha}, d_{\mathrm{Eucl}})$
realizing the metric equivalence of the scaled point cloud. -/
noncomputable def isometryEquiv_dirScale_scaledPointCloud {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) {α : ℝ} (hα : α ≠ 0) (X : Set (EuclideanSpace ℝ (Fin n))) :
    @IsometryEquiv X (scaledPointCloud u α X)
      (@Subtype.pseudoMetricSpace _
        (dirDistMetricSpace hu hα).toPseudoMetricSpace _).toPseudoEMetricSpace
      inferInstance :=
  @IsometryEquiv.mk X (scaledPointCloud u α X)
    (@Subtype.pseudoMetricSpace _
      (dirDistMetricSpace hu hα).toPseudoMetricSpace _).toPseudoEMetricSpace
    inferInstance
    (Equiv.ofBijective (dirScaleRestrict u α X)
      ⟨fun _ _ hab ↦ Subtype.ext (dirScale_injective hu hα (congrArg Subtype.val hab)),
        dirScaleRestrict_surjective u α X⟩)
    (isometry_dirScale_scaledPointCloud hu hα X)

end DirectionalScaling

/-! ### Section 3.3: Density-Reweighted Outlier Distances $d_\mu$ and Weights $\mu_\delta$ -/

section OutlierMetric

variable {X : Type*}

/-- Density-reweighted distance function $d_\mu(x, y) = 2 d(x, y) / (\mu(x) + \mu(y))$. -/
noncomputable def outlierDist (d : X → X → ℝ) (μ : X → ℝ) (x y : X) : ℝ :=
  2 * d x y / (μ x + μ y)

/-- Definitional formula for `outlierDist`. -/
theorem outlierDist_def (d : X → X → ℝ) (μ : X → ℝ) (x y : X) :
    outlierDist d μ x y = 2 * d x y / (μ x + μ y) := rfl

/-- `outlierDist` is symmetric whenever `d` is symmetric. -/
theorem outlierDist_symm {d : X → X → ℝ} (hd : ∀ x y, d x y = d y x) (μ : X → ℝ) (x y : X) :
    outlierDist d μ x y = outlierDist d μ y x := by
  rw [outlierDist_def, outlierDist_def, hd x y, add_comm (μ x)]

/-- `outlierDist` is non-negative whenever `d ≥ 0` and `μ > 0`. -/
theorem outlierDist_nonneg {d : X → X → ℝ} (hd : ∀ x y, 0 ≤ d x y) {μ : X → ℝ}
    (hμ : ∀ x, 0 < μ x) (x y : X) :
    0 ≤ outlierDist d μ x y := by
  rw [outlierDist_def]
  exact div_nonneg (mul_nonneg zero_le_two (hd x y)) (add_pos (hμ x) (hμ y)).le

/-- `outlierDist d μ x y = 0` iff `x = y` when `d` is definite and `μ > 0`. -/
theorem outlierDist_eq_zero_iff {d : X → X → ℝ} (hd : ∀ x y, d x y = 0 ↔ x = y)
    {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) (x y : X) :
    outlierDist d μ x y = 0 ↔ x = y := by
  rw [outlierDist_def, div_eq_zero_iff]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, hd]
  exact or_iff_left (add_pos (hμ x) (hμ y)).ne'

/-- At uniform density $\mu \equiv 1$, $d_1 = d$. -/
@[simp, grind =]
theorem outlierDist_one (d : X → X → ℝ) (x y : X) :
    outlierDist d (fun _ ↦ 1) x y = d x y := by
  rw [outlierDist_def]
  norm_num

/-- Counterexample showing $d_\mu$ does not satisfy the triangle inequality in general: on
$\{0, 1, 2\} \subset \mathbb{R}$ with $\mu(0) = \mu(2) = 1$ and $\mu(1) = 100$,
$d_\mu(0, 1) + d_\mu(1, 2) = 4/101 < 2 = d_\mu(0, 2)$. -/
theorem outlierDist_not_triangle :
    let μ : ℝ → ℝ := fun x ↦ if x = 1 then 100 else 1
    outlierDist dist μ 0 1 + outlierDist dist μ 1 2 < outlierDist dist μ 0 2 := by
  dsimp only [outlierDist]
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
  norm_num

/-- Unnormalized Gaussian kernel density $f_\delta(x) = \sum_{y \ne x} \exp(-d(x,y)^2 / \delta)$
on a finite point cloud. -/
noncomputable def outlierKernelRaw [Fintype X] (d : X → X → ℝ) (δ : ℝ) (x : X) : ℝ := by
  classical exact ∑ y ∈ Finset.univ.erase x, Real.exp (-(d x y) ^ 2 / δ)

/-- Definitional formula for `outlierKernelRaw`. -/
theorem outlierKernelRaw_def [Fintype X] (d : X → X → ℝ) (δ : ℝ) (x : X) :
    outlierKernelRaw d δ x =
      @Finset.sum X ℝ _ (@Finset.erase X (Classical.decEq X) Finset.univ x)
        (fun y ↦ Real.exp (-(d x y) ^ 2 / δ)) := rfl

/-- Normalized kernel density weight
$\mu_\delta(x) = f_\delta(x) \cdot |X| / \sum_{y \in X} f_\delta(y)$. -/
noncomputable def outlierKernelWeight [Fintype X] (d : X → X → ℝ) (δ : ℝ) (x : X) : ℝ :=
  outlierKernelRaw d δ x * (Fintype.card X : ℝ) / ∑ y : X, outlierKernelRaw d δ y

/-- When $|X| \ge 2$, $f_\delta(x) > 0$ for every $x \in X$. -/
theorem outlierKernelRaw_pos [Fintype X] (hcard : 2 ≤ Fintype.card X)
    (d : X → X → ℝ) (δ : ℝ) (x : X) :
    0 < outlierKernelRaw d δ x := by
  classical
  change 0 < ∑ y ∈ Finset.univ.erase x, Real.exp (-(d x y) ^ 2 / δ)
  have hne : (Finset.univ.erase x).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    omega
  exact Finset.sum_pos (fun y _ ↦ Real.exp_pos _) hne

/-- When $|X| \ge 2$, $\mu_\delta(x) > 0$ for every $x \in X$. -/
theorem outlierKernelWeight_pos [Fintype X] (hcard : 2 ≤ Fintype.card X)
    (d : X → X → ℝ) (δ : ℝ) (x : X) :
    0 < outlierKernelWeight d δ x := by
  have _ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  rw [outlierKernelWeight]
  apply div_pos
  · exact mul_pos (outlierKernelRaw_pos hcard d δ x)
      (by exact_mod_cast (by omega : 0 < Fintype.card X))
  · exact Finset.sum_pos (fun y _ ↦ outlierKernelRaw_pos hcard d δ y) Finset.univ_nonempty

/-- When $|X| \ge 2$, the average of $\mu_\delta(x)$ over $x \in X$ equals $1$. -/
theorem mean_outlierKernelWeight_eq_one [Fintype X] (hcard : 2 ≤ Fintype.card X)
    (d : X → X → ℝ) (δ : ℝ) :
    (∑ x : X, outlierKernelWeight d δ x) / (Fintype.card X : ℝ) = 1 := by
  have _ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hsum_pos : 0 < ∑ y : X, outlierKernelRaw d δ y :=
    Finset.sum_pos (fun y _ ↦ outlierKernelRaw_pos hcard d δ y) Finset.univ_nonempty
  have hcard_pos : (0 : ℝ) < Fintype.card X := by exact_mod_cast (by omega : 0 < Fintype.card X)
  simp only [outlierKernelWeight, ← Finset.sum_div, ← Finset.sum_mul]
  field_simp

/-- Three collinear points $\{0, 1, 2\} \subset \mathbb{R}$ indexed by `Fin 3`. -/
def threeCollinearDist (i j : Fin 3) : ℝ :=
  dist (i.1 : ℝ) (j.1 : ℝ)

private lemma threeCollinearDist_eval :
    threeCollinearDist 0 1 = 1 ∧ threeCollinearDist 1 0 = 1 ∧
    threeCollinearDist 1 2 = 1 ∧ threeCollinearDist 2 1 = 1 ∧
    threeCollinearDist 0 2 = 2 ∧ threeCollinearDist 2 0 = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [threeCollinearDist, Real.dist_eq] <;> norm_num

private lemma threeCollinear_raw (δ : ℝ) :
    outlierKernelRaw threeCollinearDist δ 0 = Real.exp (-1 / δ) + Real.exp (-4 / δ) ∧
    outlierKernelRaw threeCollinearDist δ 1 = 2 * Real.exp (-1 / δ) ∧
    outlierKernelRaw threeCollinearDist δ 2 = Real.exp (-1 / δ) + Real.exp (-4 / δ) := by
  obtain ⟨hd01, hd10, hd12, hd21, hd02, hd20⟩ := threeCollinearDist_eval
  refine ⟨?_, ?_, ?_⟩
  · change ∑ y ∈ (@Finset.erase (Fin 3) (Classical.decEq _) Finset.univ 0),
        Real.exp (-(threeCollinearDist 0 y) ^ 2 / δ) = _
    have hset : (@Finset.erase (Fin 3) (Classical.decEq _) Finset.univ 0) = {1, 2} := by
      ext y; fin_cases y <;> simp
    rw [hset, Finset.sum_pair (by decide), hd01, hd02]; norm_num
  · change ∑ y ∈ (@Finset.erase (Fin 3) (Classical.decEq _) Finset.univ 1),
        Real.exp (-(threeCollinearDist 1 y) ^ 2 / δ) = _
    have hset : (@Finset.erase (Fin 3) (Classical.decEq _) Finset.univ 1) = {0, 2} := by
      ext y; fin_cases y <;> simp
    rw [hset, Finset.sum_pair (by decide), hd10, hd12]; ring_nf
  · change ∑ y ∈ (@Finset.erase (Fin 3) (Classical.decEq _) Finset.univ 2),
        Real.exp (-(threeCollinearDist 2 y) ^ 2 / δ) = _
    have hset : (@Finset.erase (Fin 3) (Classical.decEq _) Finset.univ 2) = {0, 1} := by
      ext y; fin_cases y <;> simp
    rw [hset, Finset.sum_pair (by decide), hd20, hd21]; ring_nf

/-- Even for the Gaussian kernel weight $\mu_\delta$, the outlier distance $d_{\mu_\delta}$ fails
the triangle inequality on the three-point cloud $\{0, 1, 2\} \subset \mathbb{R}$ for every
$\delta > 0$. -/
theorem outlierDist_kernelWeight_not_triangle {δ : ℝ} (hδ : 0 < δ) :
    let μ := outlierKernelWeight threeCollinearDist δ
    outlierDist threeCollinearDist μ 0 1 + outlierDist threeCollinearDist μ 1 2 <
      outlierDist threeCollinearDist μ 0 2 := by
  intro μ
  obtain ⟨hd01, _, hd12, _, hd02, _⟩ := threeCollinearDist_eval
  obtain ⟨hraw0, hraw1, hraw2⟩ := threeCollinear_raw δ
  have hexp_lt : Real.exp (-4 / δ) < Real.exp (-1 / δ) :=
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by norm_num) hδ)
  have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
  have hsum_pos : 0 < ∑ y : Fin 3, outlierKernelRaw threeCollinearDist δ y :=
    Finset.sum_pos
      (fun y _ ↦ outlierKernelRaw_pos hcard threeCollinearDist δ y) Finset.univ_nonempty
  have hμ02 : μ 0 = μ 2 := by
    dsimp only [μ, outlierKernelWeight]
    rw [hraw0, hraw2]
  have hμ0_lt_μ1 : μ 0 < μ 1 := by
    dsimp only [μ, outlierKernelWeight]
    apply div_lt_div_of_pos_right _ hsum_pos
    apply mul_lt_mul_of_pos_right _ (by norm_num : (0 : ℝ) < (Fintype.card (Fin 3) : ℝ))
    linarith [hraw0, hraw1, hexp_lt]
  have hμ0_pos : 0 < μ 0 := outlierKernelWeight_pos hcard threeCollinearDist δ 0
  have hμ1_pos : 0 < μ 1 := outlierKernelWeight_pos hcard threeCollinearDist δ 1
  simp only [outlierDist_def, hd01, hd12, hd02, ← hμ02]
  have h1 : 2 * 1 / (μ 0 + μ 1) + 2 * 1 / (μ 1 + μ 0) = 4 / (μ 0 + μ 1) := by
    rw [add_comm (μ 1) (μ 0)]; ring
  have h2 : 2 * 2 / (μ 0 + μ 0) = 4 / (μ 0 + μ 0) := by ring
  rw [h1, h2]
  exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)

private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a : ι → ℝ} {l : Filter ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert b s hbs ih =>
    simp only [Finset.sum_insert hbs]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- As $\delta \to +\infty$, the normalized Gaussian kernel weights $\mu_\delta(x)$ converge to
$1$ for every $x \in X$ (recovering the unweighted distance $d$), provided $|X| \ge 2$. -/
theorem tendsto_outlierKernelWeight_atTop [Fintype X]
    (hcard : 2 ≤ Fintype.card X) (d : X → X → ℝ) (x : X) :
    Filter.Tendsto (fun δ : ℝ ↦ outlierKernelWeight d δ x) Filter.atTop (nhds 1) := by
  classical
  have hraw : ∀ z : X, Filter.Tendsto (fun δ : ℝ ↦ outlierKernelRaw d δ z) Filter.atTop
      (nhds ((Fintype.card X - 1 : ℕ) : ℝ)) := fun z ↦ by
    change Filter.Tendsto
        (fun δ : ℝ ↦ ∑ y ∈ (@Finset.erase X (Classical.decEq X) Finset.univ z),
          Real.exp (-(d z y) ^ 2 / δ))
        Filter.atTop (nhds ((Fintype.card X - 1 : ℕ) : ℝ))
    have hcard_er : (@Finset.erase X (Classical.decEq X) Finset.univ z).card =
        Fintype.card X - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
    have hsum1 : ∑ _y ∈ (@Finset.erase X (Classical.decEq X) Finset.univ z), (1 : ℝ) =
        ((Fintype.card X - 1 : ℕ) : ℝ) := by
      rw [Finset.sum_const, hcard_er, nsmul_eq_mul, mul_one]
    rw [← hsum1]
    refine tendsto_finset_sum' _ fun y _ ↦ ?_
    have hdiv : Filter.Tendsto (fun δ : ℝ ↦ -(d z y) ^ 2 / δ) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := -(d z y) ^ 2)).mul tendsto_inv_atTop_zero
    have hcomp := (Real.continuous_exp.tendsto 0).comp hdiv
    rw [Real.exp_zero] at hcomp
    exact hcomp
  have hsum_raw : Filter.Tendsto (fun δ : ℝ ↦ ∑ y : X, outlierKernelRaw d δ y) Filter.atTop
      (nhds ((Fintype.card X : ℝ) * ((Fintype.card X - 1 : ℕ) : ℝ))) := by
    have hconst : ∑ _y : X, ((Fintype.card X - 1 : ℕ) : ℝ) =
        (Fintype.card X : ℝ) * ((Fintype.card X - 1 : ℕ) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hconst]
    exact tendsto_finset_sum' _ fun y _ ↦ hraw y
  have hnum : Filter.Tendsto (fun δ : ℝ ↦ outlierKernelRaw d δ x * (Fintype.card X : ℝ))
      Filter.atTop (nhds (((Fintype.card X - 1 : ℕ) : ℝ) * (Fintype.card X : ℝ))) :=
    (hraw x).mul tendsto_const_nhds
  have hden_ne : (Fintype.card X : ℝ) * ((Fintype.card X - 1 : ℕ) : ℝ) ≠ 0 := by
    have h1 : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card X)
    have h2 : (0 : ℝ) < ((Fintype.card X - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < Fintype.card X - 1)
    exact (mul_pos h1 h2).ne'
  have hdiv := hnum.div hsum_raw hden_ne
  have hEq : (((Fintype.card X - 1 : ℕ) : ℝ) * (Fintype.card X : ℝ)) /
      ((Fintype.card X : ℝ) * ((Fintype.card X - 1 : ℕ) : ℝ)) = 1 := by
    rw [mul_comm ((Fintype.card X - 1 : ℕ) : ℝ)]
    exact div_self hden_ne
  rw [hEq] at hdiv
  exact hdiv

/-- On the three-point cloud $\{0, 1, 2\} \subset \mathbb{R}$, as $\delta \to 0^+$, the central
kernel weight $\mu_\delta(1)$ converges to $3/2 \ne 1$, showing that $\delta \to 0^+$ does not
recover the unweighted metric $d$. -/
theorem tendsto_outlierKernelWeight_threePoints_zero :
    Filter.Tendsto (fun δ : ℝ ↦ outlierKernelWeight threeCollinearDist δ 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 / 2 : ℝ)) := by
  have hev : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      outlierKernelWeight threeCollinearDist δ 1 = 3 / (2 + Real.exp (-3 / δ)) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    obtain ⟨hraw0, hraw1, hraw2⟩ := threeCollinear_raw δ
    have hsum : ∑ y : Fin 3, outlierKernelRaw threeCollinearDist δ y =
        4 * Real.exp (-1 / δ) + 2 * Real.exp (-4 / δ) := by
      rw [Fin.sum_univ_three, hraw0, hraw1, hraw2]; ring
    have hexp_split : Real.exp (-4 / δ) = Real.exp (-1 / δ) * Real.exp (-3 / δ) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hδ.ne']
      ring
    have he1 : Real.exp (-1 / δ) ≠ 0 := (Real.exp_pos _).ne'
    have hden_pos : 0 < 2 + Real.exp (-3 / δ) := by linarith [Real.exp_pos (-3 / δ)]
    rw [outlierKernelWeight, hraw1, hsum, hexp_split]
    have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
    rw [hcard]
    field_simp [he1, hden_pos.ne']
    ring
  rw [Filter.tendsto_congr' hev]
  have hinv : Filter.Tendsto (fun δ : ℝ ↦ δ⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero
  have hneg : Filter.Tendsto (fun δ : ℝ ↦ (-3 : ℝ) / δ)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
    have hmul := Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-3 : ℝ) < 0) hinv
    simpa [div_eq_mul_inv] using hmul
  have hexp0 : Filter.Tendsto (fun δ : ℝ ↦ Real.exp (-3 / δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hden : Filter.Tendsto (fun δ : ℝ ↦ (2 : ℝ) + Real.exp (-3 / δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).add hexp0
  exact (tendsto_const_nhds (x := (3 : ℝ))).div hden (by norm_num)

end OutlierMetric

end Papers.arxiv_2310_16437
