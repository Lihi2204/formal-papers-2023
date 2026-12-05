module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-Feng Lo, Yen-Chi Lee, Min-Hsiu Hsieh,
   "Capacity Bounds for Vertically-Drifted First Arrival Position Channels under a Covariance
   Constraint", arXiv:2305.02706 (v1), https://arxiv.org/abs/2305.02706v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
public import PaperLib.MeasureTheory.Integral.SphereSlice

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# System Model and Vertically-Drifted First Arrival Position (VDFAP) Densities

Formalization of Sections 1 and 2 (and the 3D radial decomposition of Appendix B) of:
Yun-Feng Lo, Yen-Chi Lee, and Min-Hsiu Hsieh, *"Capacity Bounds for Vertically-Drifted First
Arrival Position Channels under a Covariance Constraint"*, `arXiv:2305.02706v1`.

## Main declarations

- `Papers.arxiv_2305_02706.additivePositionChannel`: one-shot additive vector position channel
  $\boldsymbol{X}_{\mathrm{out}} = \boldsymbol{X}_{\mathrm{in}} + \boldsymbol{X}_{\mathrm{n}}$ on
  `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2305_02706.diffusionCoeff`, `Papers.arxiv_2305_02706.normalizedDrift`,
  `Papers.arxiv_2305_02706.normalizedDrift_eq_inv_two_mul_diffusionCoeff`,
  `Papers.arxiv_2305_02706.parallelDrift`, `Papers.arxiv_2305_02706.verticalDrift`: Einstein
  diffusion relation $D = \sigma^2 / 2$, normalized drift
  $\mathbf{u} = \mathbf{v} / \sigma^2 = (2 D)^{-1} \mathbf{v}$, and orthogonal splitting
  $\mathbf{u} = (\boldsymbol{u}_{\mathrm{par}}, u_{\mathrm{D}})$.
- `Papers.arxiv_2305_02706.fapDensity`: general $d$-dimensional First Arrival Position (FAP)
  probability density function.
- `Papers.arxiv_2305_02706.vdfapDensity`, `Papers.arxiv_2305_02706.fapDensity_eq_vdfapDensity`,
  `Papers.arxiv_2305_02706.fapDensity_normalizedDrift_eq_vdfapDensity`:
  $d$-dimensional Vertically-Drifted First Arrival Position (VDFAP) probability density function
  and its exact specialization from `fapDensity` when
  $\boldsymbol{u}_{\mathrm{par}} = \boldsymbol{0}$ and $u_{\mathrm{D}} < 0$ (or from
  $\boldsymbol{v}_{\mathrm{par}} = \boldsymbol{0}$, $v_{\mathrm{D}} < 0$, and $\sigma \ne 0$).
- `Papers.arxiv_2305_02706.vdfap3DConst`, `Papers.arxiv_2305_02706.vdfap3DRadial`,
  `Papers.arxiv_2305_02706.vdfapDensity_two_eq_mul`,
  `Papers.arxiv_2305_02706.vdfap3DRadial_eq_exp`: 3D ($d = 2$) radial decomposition
  $f^{(2)}_{\boldsymbol{N}}(\boldsymbol{n}) = c \cdot f(\|\boldsymbol{n}\|)$ and explicit closed
  form via $K_{3/2}$.
- `Papers.arxiv_2305_02706.vdfapDensity_pos`, `Papers.arxiv_2305_02706.continuous_vdfapDensity`,
  `Papers.arxiv_2305_02706.vdfapDensity_le_const_mul_exp`,
  `Papers.arxiv_2305_02706.integrable_norm_pow_mul_vdfapDensity`,
  `Papers.arxiv_2305_02706.integrable_vdfapDensity`,
  `Papers.arxiv_2305_02706.vdfapMeasure`: radial symmetry, strict positivity, continuity,
  exponential decay, moment and $L^1$ integrability, and induced Borel measure
  $\mathrm{VDFAP}^{(d)}(u, \lambda)$ on `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2305_02706.integrable_radial_fin_two_iff`,
  `Papers.arxiv_2305_02706.integral_radial_fin_two`: polar-coordinate integration on
  `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2305_02706

/-! ### Section 1 & Section 2: Additive position channel and normalized drift -/

/-- One-shot additive first arrival position (FAP) channel model:
$\boldsymbol{X}_{\mathrm{out}}(\omega) = \boldsymbol{X}_{\mathrm{in}}(\omega) +
\boldsymbol{X}_{\mathrm{n}}(\omega)$ in $\mathbb{R}^d$, where $d = \mathrm{D} - 1$. -/
def additivePositionChannel {Ω : Type*} {d : ℕ}
    (X_in X_n : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  X_in ω + X_n ω

/-- Definitional unfolding of `additivePositionChannel`. -/
theorem additivePositionChannel_def {Ω : Type*} {d : ℕ}
    (X_in X_n : Ω → EuclideanSpace ℝ (Fin d)) :
    additivePositionChannel X_in X_n = fun ω ↦ X_in ω + X_n ω := by
  rfl

/-- Pointwise evaluation of `additivePositionChannel`. -/
@[simp, grind =]
theorem additivePositionChannel_apply {Ω : Type*} {d : ℕ}
    (X_in X_n : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    additivePositionChannel X_in X_n ω = X_in ω + X_n ω := by
  rfl

/-- Diffusion coefficient $D = \sigma^2 / 2$ from Section 2. -/
def diffusionCoeff (σ : ℝ) : ℝ :=
  σ ^ 2 / 2

/-- Definitional unfolding of `diffusionCoeff`. -/
@[simp, grind =]
theorem diffusionCoeff_def (σ : ℝ) :
    diffusionCoeff σ = σ ^ 2 / 2 := by
  rfl

/-- Strict positivity of the diffusion coefficient $D = \sigma^2 / 2$ whenever $\sigma \ne 0$. -/
theorem diffusionCoeff_pos {σ : ℝ} (hσ : σ ≠ 0) : 0 < diffusionCoeff σ := by
  rw [diffusionCoeff_def]
  exact div_pos (sq_pos_of_ne_zero hσ) zero_lt_two

/-- Normalized drift vector $\mathbf{u} := \mathbf{v} / \sigma^2 = (2 D)^{-1} \mathbf{v}$ in
$\mathbb{R}^{d+1}$ from Section 2. -/
def normalizedDrift {d : ℕ} (σ : ℝ)
    (v : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  (σ ^ 2)⁻¹ • v

/-- Definitional unfolding of `normalizedDrift`. -/
theorem normalizedDrift_def {d : ℕ} (σ : ℝ)
    (v : EuclideanSpace ℝ (Fin (d + 1))) :
    normalizedDrift σ v = (σ ^ 2)⁻¹ • v := by
  rfl

/-- Coordinatewise evaluation of `normalizedDrift`. -/
@[simp, grind =]
theorem normalizedDrift_apply {d : ℕ} (σ : ℝ)
    (v : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin (d + 1)) :
    normalizedDrift σ v i = v i / σ ^ 2 := by
  simp [normalizedDrift_def, div_eq_inv_mul]

/-- Einstein relation form of the normalized drift vector:
$\mathbf{u} = \mathbf{v} / \sigma^2 = (2 D)^{-1} \mathbf{v}$ where $D = \sigma^2 / 2$. -/
theorem normalizedDrift_eq_inv_two_mul_diffusionCoeff {d : ℕ} (σ : ℝ)
    (v : EuclideanSpace ℝ (Fin (d + 1))) :
    normalizedDrift σ v = (2 * diffusionCoeff σ)⁻¹ • v := by
  rw [normalizedDrift_def, diffusionCoeff_def]
  congr 2
  ring

/-- The parallel drift component $\boldsymbol{u}_{\mathrm{par}} = (u_1, \dots, u_d)^\intercal \in
\mathbb{R}^d$ of a $(d+1)$-dimensional drift vector $\mathbf{u}$. -/
def parallelDrift (d : ℕ)
    (u : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin d) :=
  (euclideanSpaceSuccEquiv d u).fst

/-- Definitional unfolding of `parallelDrift`. -/
theorem parallelDrift_def (d : ℕ) (u : EuclideanSpace ℝ (Fin (d + 1))) :
    parallelDrift d u = (euclideanSpaceSuccEquiv d u).fst := by
  rfl

/-- Coordinatewise evaluation of `parallelDrift`. -/
@[simp, grind =]
theorem parallelDrift_apply (d : ℕ) (u : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    parallelDrift d u i = u i.castSucc := by
  rfl

/-- The vertical (perpendicular) drift component $u_{\mathrm{D}} = u_{d+1} \in \mathbb{R}$ of a
$(d+1)$-dimensional drift vector $\mathbf{u}$. -/
def verticalDrift (d : ℕ) (u : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  (euclideanSpaceSuccEquiv d u).snd

/-- Definitional unfolding of `verticalDrift`. -/
theorem verticalDrift_def (d : ℕ) (u : EuclideanSpace ℝ (Fin (d + 1))) :
    verticalDrift d u = (euclideanSpaceSuccEquiv d u).snd := by
  rfl

/-- Evaluation of `verticalDrift` at the last coordinate `Fin.last d`. -/
@[simp, grind =]
theorem verticalDrift_eq_last (d : ℕ) (u : EuclideanSpace ℝ (Fin (d + 1))) :
    verticalDrift d u = u (Fin.last d) := by
  rfl

/-- Zero parallel physical drift $\boldsymbol{v}_{\mathrm{par}} = \boldsymbol{0}$ implies zero
parallel normalized drift $\boldsymbol{u}_{\mathrm{par}} = \boldsymbol{0}$. -/
theorem parallelDrift_normalizedDrift_eq_zero {d : ℕ} (σ : ℝ)
    {v : EuclideanSpace ℝ (Fin (d + 1))} (hpar : parallelDrift d v = 0) :
    parallelDrift d (normalizedDrift σ v) = 0 := by
  ext i
  have hi : v i.castSucc = 0 := by
    simpa [parallelDrift_apply] using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) hpar
  simp [hi]

/-- Negative vertical physical drift $v_{\mathrm{D}} < 0$ with $\sigma \ne 0$ implies negative
vertical normalized drift $u_{\mathrm{D}} < 0$. -/
theorem verticalDrift_normalizedDrift_neg {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    {v : EuclideanSpace ℝ (Fin (d + 1))} (hvd : verticalDrift d v < 0) :
    verticalDrift d (normalizedDrift σ v) < 0 := by
  rw [verticalDrift_eq_last, normalizedDrift_apply]
  rw [verticalDrift_eq_last] at hvd
  exact div_neg_of_neg_of_pos hvd (sq_pos_of_ne_zero hσ)

/-- Orthogonal norm decomposition $\|\mathbf{u}\|^2 = \|\boldsymbol{u}_{\mathrm{par}}\|^2 +
u_{\mathrm{D}}^2$. -/
theorem norm_sq_eq_parallelDrift_add_verticalDrift (d : ℕ)
    (u : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖u‖ ^ 2 = ‖parallelDrift d u‖ ^ 2 + verticalDrift d u ^ 2 := by
  have h := (euclideanSpaceSuccEquiv d).norm_map u
  rw [← h, WithLp.prod_norm_sq_eq_of_L2]
  simp [parallelDrift_def]

/-- When the parallel drift vanishes ($\boldsymbol{u}_{\mathrm{par}} = \boldsymbol{0}$), the
Euclidean norm of $\mathbf{u}$ reduces to $|u_{\mathrm{D}}|$. -/
theorem norm_eq_abs_verticalDrift_of_parallelDrift_eq_zero {d : ℕ}
    {u : EuclideanSpace ℝ (Fin (d + 1))} (hpar : parallelDrift d u = 0) :
    ‖u‖ = |verticalDrift d u| := by
  have hsq := norm_sq_eq_parallelDrift_add_verticalDrift d u
  rw [hpar, norm_zero] at hsq
  simpa [Real.sqrt_sq_eq_abs] using congrArg Real.sqrt hsq

/-! ### Section 2: General $d$-dim FAP density and $d$-dim VDFAP density -/

/-- General $d$-dimensional First Arrival Position (FAP) probability density function
$f^{(d)}_{\boldsymbol{N}}(\boldsymbol{n})$:
$$f^{(d)}_{\boldsymbol{N}}(\boldsymbol{n}) =
2\lambda \left(\frac{\|\mathbf{u}\|}{\sqrt{2\pi}}\right)^{d+1}
e^{\boldsymbol{u}_{\mathrm{par}}^\intercal \boldsymbol{n} - u_{\mathrm{D}}\lambda}
\frac{K_{(d+1)/2}\left(\|\mathbf{u}\|\sqrt{\|\boldsymbol{n}\|^2 + \lambda^2}\right)}
{\left(\|\mathbf{u}\|\sqrt{\|\boldsymbol{n}\|^2 + \lambda^2}\right)^{(d+1)/2}}.$$ -/
def fapDensity (d : ℕ) (u : EuclideanSpace ℝ (Fin (d + 1))) (lam : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * lam * (‖u‖ / Real.sqrt (2 * Real.pi)) ^ (d + 1) *
    Real.exp (⟪parallelDrift d u, n⟫ - verticalDrift d u * lam) *
    (Real.besselK (((d : ℝ) + 1) / 2) (‖u‖ * Real.sqrt (‖n‖ ^ 2 + lam ^ 2)) /
      (‖u‖ * Real.sqrt (‖n‖ ^ 2 + lam ^ 2)) ^ (((d : ℝ) + 1) / 2))

/-- Definitional unfolding of `fapDensity`. -/
theorem fapDensity_def (d : ℕ) (u : EuclideanSpace ℝ (Fin (d + 1))) (lam : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) :
    fapDensity d u lam n =
      2 * lam * (‖u‖ / Real.sqrt (2 * Real.pi)) ^ (d + 1) *
        Real.exp (⟪parallelDrift d u, n⟫ - verticalDrift d u * lam) *
        (Real.besselK (((d : ℝ) + 1) / 2) (‖u‖ * Real.sqrt (‖n‖ ^ 2 + lam ^ 2)) /
          (‖u‖ * Real.sqrt (‖n‖ ^ 2 + lam ^ 2)) ^ (((d : ℝ) + 1) / 2)) := by
  rfl

/-- Vertically-Drifted First Arrival Position (VDFAP) probability density function
$f^{(d)}_{\boldsymbol{N}}(\boldsymbol{n})$:
$$f^{(d)}_{\boldsymbol{N}}(\boldsymbol{n}) =
2\lambda \left(\frac{|u|}{\sqrt{2\pi}}\right)^{d+1} e^{\lambda |u|}
\frac{K_{(d+1)/2}\left(|u|\sqrt{\|\boldsymbol{n}\|^2 + \lambda^2}\right)}
{\left(|u|\sqrt{\|\boldsymbol{n}\|^2 + \lambda^2}\right)^{(d+1)/2}}.$$ -/
def vdfapDensity (d : ℕ) (u lam : ℝ) (n : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * lam * (|u| / Real.sqrt (2 * Real.pi)) ^ (d + 1) * Real.exp (lam * |u|) *
    (Real.besselK (((d : ℝ) + 1) / 2) (|u| * Real.sqrt (‖n‖ ^ 2 + lam ^ 2)) /
      (|u| * Real.sqrt (‖n‖ ^ 2 + lam ^ 2)) ^ (((d : ℝ) + 1) / 2))

/-- Definitional unfolding of `vdfapDensity`. -/
theorem vdfapDensity_def (d : ℕ) (u lam : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    vdfapDensity d u lam n =
      2 * lam * (|u| / Real.sqrt (2 * Real.pi)) ^ (d + 1) * Real.exp (lam * |u|) *
        (Real.besselK (((d : ℝ) + 1) / 2) (|u| * Real.sqrt (‖n‖ ^ 2 + lam ^ 2)) /
          (|u| * Real.sqrt (‖n‖ ^ 2 + lam ^ 2)) ^ (((d : ℝ) + 1) / 2)) := by
  rfl

/-- When the parallel drift is zero ($\boldsymbol{u}_{\mathrm{par}} = \boldsymbol{0}$) and the
vertical drift points from transmitter to receiver ($u_{\mathrm{D}} < 0$), the general FAP density
`\label{eq:dD-FAP}` specializes identically to the VDFAP density `\label{eq:dD-VDFAP}` with
parameter $u = u_{\mathrm{D}}$. -/
theorem fapDensity_eq_vdfapDensity {d : ℕ} {u : EuclideanSpace ℝ (Fin (d + 1))}
    (hpar : parallelDrift d u = 0) (hvd : verticalDrift d u < 0) (lam : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) :
    fapDensity d u lam n = vdfapDensity d (verticalDrift d u) lam n := by
  rw [fapDensity_def, vdfapDensity_def,
    norm_eq_abs_verticalDrift_of_parallelDrift_eq_zero hpar, hpar, inner_zero_left, zero_sub,
    abs_of_neg hvd]
  congr 2
  congr 1
  ring

/-- Physical drift specialization: when $\sigma \ne 0$, $\boldsymbol{v}_{\mathrm{par}} =
\boldsymbol{0}$, and $v_{\mathrm{D}} < 0$, the general FAP density evaluated at the normalized
drift $\mathbf{u} = \mathbf{v} / \sigma^2$ specializes to the VDFAP density with vertical
parameter $v_{\mathrm{D}} / \sigma^2$. -/
theorem fapDensity_normalizedDrift_eq_vdfapDensity {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    {v : EuclideanSpace ℝ (Fin (d + 1))} (hpar : parallelDrift d v = 0)
    (hvd : verticalDrift d v < 0) (lam : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    fapDensity d (normalizedDrift σ v) lam n =
      vdfapDensity d (verticalDrift d (normalizedDrift σ v)) lam n :=
  fapDensity_eq_vdfapDensity (parallelDrift_normalizedDrift_eq_zero σ hpar)
    (verticalDrift_normalizedDrift_neg hσ hvd) lam n

/-- The VDFAP density depends on the drift parameter $u$ only through $|u|$. -/
@[simp, grind =]
theorem vdfapDensity_abs_left (d : ℕ) (u lam : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    vdfapDensity d |u| lam n = vdfapDensity d u lam n := by
  simp [vdfapDensity_def]

/-- Sign invariance of `vdfapDensity` in the drift parameter $u$. -/
@[simp, grind =]
theorem vdfapDensity_neg_left (d : ℕ) (u lam : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    vdfapDensity d (-u) lam n = vdfapDensity d u lam n := by
  simp [vdfapDensity_def]

/-- Radial symmetry (isotropy) of the VDFAP density: vectors with equal Euclidean norm have equal
VDFAP density. -/
theorem vdfapDensity_eq_of_norm_eq (d : ℕ) (u lam : ℝ)
    {n₁ n₂ : EuclideanSpace ℝ (Fin d)} (h : ‖n₁‖ = ‖n₂‖) :
    vdfapDensity d u lam n₁ = vdfapDensity d u lam n₂ := by
  simp [vdfapDensity_def, h]

/-- Evenness of the VDFAP density: $f^{(d)}_{\boldsymbol{N}}(-\boldsymbol{n}) =
f^{(d)}_{\boldsymbol{N}}(\boldsymbol{n})$. -/
@[simp, grind =]
theorem vdfapDensity_neg (d : ℕ) (u lam : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    vdfapDensity d u lam (-n) = vdfapDensity d u lam n :=
  vdfapDensity_eq_of_norm_eq d u lam (norm_neg n)

/-- Strict positivity of the VDFAP Bessel argument $|u|\sqrt{\|\boldsymbol{n}\|^2 + \lambda^2}$
whenever $u \ne 0$ and $\lambda > 0$. -/
theorem vdfapArg_pos {d : ℕ} {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (n : EuclideanSpace ℝ (Fin d)) :
    0 < |u| * Real.sqrt (‖n‖ ^ 2 + lam ^ 2) :=
  mul_pos (abs_pos.mpr hu) (Real.sqrt_pos.mpr (by positivity))

/-- Lower bound $|u|\lambda \le |u|\sqrt{\|\boldsymbol{n}\|^2 + \lambda^2}$ for $\lambda > 0$. -/
theorem mul_le_vdfapArg {d : ℕ} (u : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (n : EuclideanSpace ℝ (Fin d)) :
    |u| * lam ≤ |u| * Real.sqrt (‖n‖ ^ 2 + lam ^ 2) := by
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg u)
  conv_lhs => rw [← Real.sqrt_sq hlam.le]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖n‖])

/-- Lower bound $|u|\|\boldsymbol{n}\| \le |u|\sqrt{\|\boldsymbol{n}\|^2 + \lambda^2}$. -/
theorem mul_norm_le_vdfapArg {d : ℕ} (u lam : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    |u| * ‖n‖ ≤ |u| * Real.sqrt (‖n‖ ^ 2 + lam ^ 2) := by
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg u)
  conv_lhs => rw [← Real.sqrt_sq (norm_nonneg n)]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg lam])

/-- Strict positivity of the $d$-dimensional VDFAP density for $u \ne 0$ and $\lambda > 0$. -/
theorem vdfapDensity_pos (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (n : EuclideanSpace ℝ (Fin d)) :
    0 < vdfapDensity d u lam n := by
  rw [vdfapDensity_def]
  have harg : 0 < |u| * Real.sqrt (‖n‖ ^ 2 + lam ^ 2) := vdfapArg_pos hu hlam n
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have hK : 0 < Real.besselK (((d : ℝ) + 1) / 2) (|u| * Real.sqrt (‖n‖ ^ 2 + lam ^ 2)) :=
    Real.besselK_pos _ harg
  positivity

/-- Nonnegativity of the $d$-dimensional VDFAP density for $u \ne 0$ and $\lambda > 0$. -/
theorem vdfapDensity_nonneg (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (n : EuclideanSpace ℝ (Fin d)) :
    0 ≤ vdfapDensity d u lam n :=
  (vdfapDensity_pos d hu hlam n).le

/-- Continuity of the $d$-dimensional VDFAP density on `EuclideanSpace ℝ (Fin d)` for $u \ne 0$
and $\lambda > 0$. -/
@[fun_prop]
theorem continuous_vdfapDensity (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    Continuous (vdfapDensity d u lam) := by
  have harg_cont : Continuous (fun n : EuclideanSpace ℝ (Fin d) ↦
      |u| * Real.sqrt (‖n‖ ^ 2 + lam ^ 2)) :=
    continuous_const.mul (Real.continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const))
  have hK_cont : Continuous (fun n : EuclideanSpace ℝ (Fin d) ↦
      Real.besselK (((d : ℝ) + 1) / 2) (|u| * Real.sqrt (‖n‖ ^ 2 + lam ^ 2))) := by
    rw [continuous_iff_continuousAt]
    intro n
    exact ContinuousAt.comp
      ((Real.contDiffOn_besselK_Ioi (((d : ℝ) + 1) / 2)).continuousOn.continuousAt
        (Ioi_mem_nhds (vdfapArg_pos hu hlam n)))
      harg_cont.continuousAt
  have hrpow_cont : Continuous (fun n : EuclideanSpace ℝ (Fin d) ↦
      (|u| * Real.sqrt (‖n‖ ^ 2 + lam ^ 2)) ^ (((d : ℝ) + 1) / 2)) :=
    harg_cont.rpow_const fun n ↦ Or.inl (vdfapArg_pos hu hlam n).ne'
  exact continuous_const.mul (hK_cont.div hrpow_cont fun n ↦
    (Real.rpow_pos_of_pos (vdfapArg_pos hu hlam n) _).ne')

/-- Borel measurability of the $d$-dimensional VDFAP density for $u \ne 0$ and $\lambda > 0$. -/
@[fun_prop]
theorem measurable_vdfapDensity (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    Measurable (vdfapDensity d u lam) :=
  (continuous_vdfapDensity d hu hlam).measurable

/-! ### Appendix B: 3D ($d = 2$) radial decomposition -/

/-- The 3D ($d = 2$) VDFAP normalizing constant $c := \frac{\lambda}{\sqrt{2\pi^3}} |u|^3
e^{\lambda |u|}$ from Appendix B. -/
def vdfap3DConst (u lam : ℝ) : ℝ :=
  (lam / Real.sqrt (2 * Real.pi ^ 3)) * |u| ^ 3 * Real.exp (lam * |u|)

/-- Definitional unfolding of `vdfap3DConst`. -/
theorem vdfap3DConst_def (u lam : ℝ) :
    vdfap3DConst u lam = (lam / Real.sqrt (2 * Real.pi ^ 3)) * |u| ^ 3 * Real.exp (lam * |u|) := by
  rfl

/-- Strict positivity of `vdfap3DConst u lam` for $u \ne 0$ and $\lambda > 0$. -/
theorem vdfap3DConst_pos {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    0 < vdfap3DConst u lam := by
  rw [vdfap3DConst_def]
  have : 0 < |u| := abs_pos.mpr hu
  have : 0 < Real.pi := Real.pi_pos
  positivity

/-- The 3D ($d = 2$) radial profile $f(r) := \frac{K_{3/2}(|u|\sqrt{r^2 + \lambda^2})}
{(|u|\sqrt{r^2 + \lambda^2})^{3/2}}$ from Appendix B. -/
def vdfap3DRadial (u lam r : ℝ) : ℝ :=
  Real.besselK (3 / 2) (|u| * Real.sqrt (r ^ 2 + lam ^ 2)) /
    (|u| * Real.sqrt (r ^ 2 + lam ^ 2)) ^ (3 / 2 : ℝ)

/-- Definitional unfolding of `vdfap3DRadial`. -/
theorem vdfap3DRadial_def (u lam r : ℝ) :
    vdfap3DRadial u lam r =
      Real.besselK (3 / 2) (|u| * Real.sqrt (r ^ 2 + lam ^ 2)) /
        (|u| * Real.sqrt (r ^ 2 + lam ^ 2)) ^ (3 / 2 : ℝ) := by
  rfl

/-- Strict positivity of `vdfap3DRadial u lam r` for $u \ne 0$ and $\lambda > 0$. -/
theorem vdfap3DRadial_pos {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) (r : ℝ) :
    0 < vdfap3DRadial u lam r := by
  rw [vdfap3DRadial_def]
  have harg : 0 < |u| * Real.sqrt (r ^ 2 + lam ^ 2) :=
    mul_pos (abs_pos.mpr hu) (Real.sqrt_pos.mpr (by positivity))
  exact div_pos (Real.besselK_pos _ harg) (Real.rpow_pos_of_pos harg _)

/-- Appendix B radial decomposition: for $d = 2$,
$f^{(2)}_{\boldsymbol{N}}(\boldsymbol{n}) = c \cdot f(\|\boldsymbol{n}\|)$. -/
theorem vdfapDensity_two_eq_mul (u lam : ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    vdfapDensity 2 u lam n = vdfap3DConst u lam * vdfap3DRadial u lam ‖n‖ := by
  rw [vdfapDensity_def, vdfap3DConst_def, vdfap3DRadial_def]
  have horder : (((2 : ℕ) : ℝ) + 1) / 2 = (3 / 2 : ℝ) := by norm_num
  have hsqrt : Real.sqrt (2 * Real.pi) ^ (2 + 1) = 2 * Real.sqrt (2 * Real.pi ^ 3) := by
    have h2pi : 0 ≤ 2 * Real.pi := by positivity
    calc
      Real.sqrt (2 * Real.pi) ^ 3
          = Real.sqrt (2 * Real.pi) ^ 2 * Real.sqrt (2 * Real.pi) := by ring
      _ = (2 * Real.pi) * Real.sqrt (2 * Real.pi) := by rw [Real.sq_sqrt h2pi]
      _ = 2 * (Real.sqrt (Real.pi ^ 2) * Real.sqrt (2 * Real.pi)) := by
            rw [Real.sqrt_sq Real.pi_pos.le]; ring
      _ = 2 * Real.sqrt (2 * Real.pi ^ 3) := by
            rw [← Real.sqrt_mul (by positivity)]
            congr 2
            ring
  rw [horder, div_pow, hsqrt]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi ^ 3)).ne']

/-- Explicit elementary closed form of the Bessel ratio $K_{3/2}(\rho) / \rho^{3/2}$ for $\rho > 0$:
$$\frac{K_{3/2}(\rho)}{\rho^{3/2}} =
\sqrt{\frac{\pi}{2}}\,e^{-\rho}\,\frac{1 + \rho}{\rho^3}.$$ -/
theorem besselK_three_halves_div_rpow {ρ : ℝ} (hρ : 0 < ρ) :
    Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ) =
      Real.sqrt (Real.pi / 2) * Real.exp (-ρ) * (1 + ρ) / ρ ^ 3 := by
  rw [Real.besselK_three_halves hρ]
  have h32 : ρ ^ (3 / 2 : ℝ) = ρ * Real.sqrt ρ := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hρ, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hsqrt : Real.sqrt (Real.pi / (2 * ρ)) = Real.sqrt (Real.pi / 2) / Real.sqrt ρ := by
    rw [show Real.pi / (2 * ρ) = (Real.pi / 2) / ρ by ring, Real.sqrt_div (by positivity)]
  rw [h32, hsqrt]
  have hsq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ.le
  have hsqrt_ne : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
  field_simp [hρ.ne', hsqrt_ne]
  rw [hsq]
  ring

/-- Explicit elementary closed form of `vdfap3DRadial u lam r` for $u \ne 0$ and $\lambda > 0$. -/
theorem vdfap3DRadial_eq_exp {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) (r : ℝ) :
    vdfap3DRadial u lam r =
      Real.sqrt (Real.pi / 2) * Real.exp (-(|u| * Real.sqrt (r ^ 2 + lam ^ 2))) *
        (1 + |u| * Real.sqrt (r ^ 2 + lam ^ 2)) /
        (|u| * Real.sqrt (r ^ 2 + lam ^ 2)) ^ 3 :=
  besselK_three_halves_div_rpow (mul_pos (abs_pos.mpr hu) (Real.sqrt_pos.mpr (by positivity)))

/-! ### Exponential decay, polar coordinates, moment integrability, and `vdfapMeasure` -/

/-- Explicit exponential upper bound on `vdfapDensity d u lam n` for $u \ne 0$ and $\lambda > 0$:
since $\rho = |u|\sqrt{\|\boldsymbol{n}\|^2 + \lambda^2} \ge |u|\lambda > 0$ and
$\rho \ge |u|\|\boldsymbol{n}\|$, the Gaussian upper bound on $K_{(d+1)/2}(\rho)$ yields uniform
exponential decay $f^{(d)}_{\boldsymbol{N}}(\boldsymbol{n}) \le C e^{-|u|\|\boldsymbol{n}\|}$. -/
theorem vdfapDensity_le_const_mul_exp (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (n : EuclideanSpace ℝ (Fin d)) :
    vdfapDensity d u lam n ≤
      (2 * lam * (|u| / Real.sqrt (2 * Real.pi)) ^ (d + 1) * Real.exp (lam * |u|) *
        (Real.sqrt (2 * Real.pi / (|u| * lam)) *
          Real.exp ((((d : ℝ) + 1) / 2) ^ 2 / (2 * (|u| * lam))) /
          (|u| * lam) ^ (((d : ℝ) + 1) / 2))) *
        Real.exp (-|u| * ‖n‖) := by
  set ν : ℝ := ((d : ℝ) + 1) / 2
  have hν : 0 < ν := by dsimp [ν]; positivity
  set ρ : ℝ := |u| * Real.sqrt (‖n‖ ^ 2 + lam ^ 2)
  set a : ℝ := |u| * lam
  have ha : 0 < a := mul_pos (abs_pos.mpr hu) hlam
  have ha_le : a ≤ ρ := mul_le_vdfapArg u hlam n
  have hnorm_le : |u| * ‖n‖ ≤ ρ := mul_norm_le_vdfapArg u lam n
  have hρ : 0 < ρ := ha.trans_le ha_le
  have hK := Real.besselK_le_sqrt_two_mul_pi_div_mul_exp ν hρ
  have hsqrt_le : Real.sqrt (2 * Real.pi / ρ) ≤ Real.sqrt (2 * Real.pi / a) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) ha ha_le)
  have hexp_le : Real.exp (-ρ + ν ^ 2 / (2 * ρ)) ≤
      Real.exp (ν ^ 2 / (2 * a)) * Real.exp (-|u| * ‖n‖) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hdiv : ν ^ 2 / (2 * ρ) ≤ ν ^ 2 / (2 * a) :=
      div_le_div_of_nonneg_left (sq_nonneg ν) (by positivity) (by linarith)
    linarith
  have hrpow_le : a ^ ν ≤ ρ ^ ν := Real.rpow_le_rpow ha.le ha_le hν.le
  have hratio : Real.besselK ν ρ / ρ ^ ν ≤
      (Real.sqrt (2 * Real.pi / a) * Real.exp (ν ^ 2 / (2 * a)) / a ^ ν) *
        Real.exp (-|u| * ‖n‖) := by
    calc
      Real.besselK ν ρ / ρ ^ ν
          ≤ (Real.sqrt (2 * Real.pi / ρ) * Real.exp (-ρ + ν ^ 2 / (2 * ρ))) / a ^ ν :=
            div_le_div₀ (by positivity) hK (Real.rpow_pos_of_pos ha ν) hrpow_le
      _ ≤ (Real.sqrt (2 * Real.pi / a) *
            (Real.exp (ν ^ 2 / (2 * a)) * Real.exp (-|u| * ‖n‖))) / a ^ ν :=
            div_le_div_of_nonneg_right
              (mul_le_mul hsqrt_le hexp_le (Real.exp_pos _).le (by positivity))
              (Real.rpow_pos_of_pos ha ν).le
      _ = (Real.sqrt (2 * Real.pi / a) * Real.exp (ν ^ 2 / (2 * a)) / a ^ ν) *
            Real.exp (-|u| * ‖n‖) := by ring
  rw [vdfapDensity_def]
  have hpref : 0 ≤ 2 * lam * (|u| / Real.sqrt (2 * Real.pi)) ^ (d + 1) * Real.exp (lam * |u|) := by
    have : 0 < |u| := abs_pos.mpr hu
    positivity
  calc
    2 * lam * (|u| / Real.sqrt (2 * Real.pi)) ^ (d + 1) * Real.exp (lam * |u|) *
        (Real.besselK ν ρ / ρ ^ ν)
        ≤ 2 * lam * (|u| / Real.sqrt (2 * Real.pi)) ^ (d + 1) * Real.exp (lam * |u|) *
            ((Real.sqrt (2 * Real.pi / a) * Real.exp (ν ^ 2 / (2 * a)) / a ^ ν) *
              Real.exp (-|u| * ‖n‖)) :=
          mul_le_mul_of_nonneg_left hratio hpref
    _ = _ := by ring

/-- For any dimension $d$, $k : \mathbb{N}$, and $a > 0$, the radial exponential-polynomial
function $n \mapsto \|\boldsymbol{n}\|^k e^{-a\|\boldsymbol{n}\|}$ is Lebesgue integrable on
`EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_norm_pow_mul_exp_neg (d k : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun n : EuclideanSpace ℝ (Fin d) ↦ ‖n‖ ^ k * Real.exp (-a * ‖n‖)) volume := by
  rcases eq_zero_or_pos d with rfl | hd
  · exact Integrable.of_finite
  · have : NeZero d := ⟨hd.ne'⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by infer_instance
    let f : ℝ → ℝ := fun r ↦ r ^ k * Real.exp (-a * r)
    change Integrable (fun n : EuclideanSpace ℝ (Fin d) ↦ f ‖n‖) volume
    rw [integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d))) (f := f)]
    have hpow : -1 < ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 + k : ℕ) : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 + k)]
    have hgamma : IntegrableOn
        (fun r : ℝ ↦ r ^ (((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 + k : ℕ) : ℝ)) *
          Real.exp (-a * r ^ (1 : ℝ))) (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow hpow one_pos ha
    refine hgamma.congr_fun (fun r (_ : 0 < r) ↦ ?_) measurableSet_Ioi
    dsimp only [f]
    rw [smul_eq_mul, Real.rpow_one, Real.rpow_natCast, pow_add, mul_assoc]

/-- Every polynomial moment $n \mapsto \|\boldsymbol{n}\|^k
f^{(d)}_{\boldsymbol{N}}(\boldsymbol{n})$ of the $d$-dimensional VDFAP density is Lebesgue
integrable on `EuclideanSpace ℝ (Fin d)` for $u \ne 0$ and $\lambda > 0$. -/
theorem integrable_norm_pow_mul_vdfapDensity (d k : ℕ) {u lam : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) :
    Integrable (fun n : EuclideanSpace ℝ (Fin d) ↦ ‖n‖ ^ k * vdfapDensity d u lam n) volume := by
  set C : ℝ := 2 * lam * (|u| / Real.sqrt (2 * Real.pi)) ^ (d + 1) * Real.exp (lam * |u|) *
    (Real.sqrt (2 * Real.pi / (|u| * lam)) *
      Real.exp ((((d : ℝ) + 1) / 2) ^ 2 / (2 * (|u| * lam))) /
      (|u| * lam) ^ (((d : ℝ) + 1) / 2))
  refine ((integrable_norm_pow_mul_exp_neg d k (abs_pos.mpr hu)).const_mul C).mono'
    ((continuous_norm.pow k).mul (continuous_vdfapDensity d hu hlam)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun n ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg n) k)
    (vdfapDensity_nonneg d hu hlam n))]
  calc
    ‖n‖ ^ k * vdfapDensity d u lam n
        ≤ ‖n‖ ^ k * (C * Real.exp (-|u| * ‖n‖)) :=
          mul_le_mul_of_nonneg_left (vdfapDensity_le_const_mul_exp d hu hlam n)
            (pow_nonneg (norm_nonneg n) k)
    _ = C * (‖n‖ ^ k * Real.exp (-|u| * ‖n‖)) := by ring

/-- The $d$-dimensional VDFAP density is Lebesgue integrable on `EuclideanSpace ℝ (Fin d)` for
$u \ne 0$ and $\lambda > 0$. -/
theorem integrable_vdfapDensity (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    Integrable (vdfapDensity d u lam) volume := by
  simpa using integrable_norm_pow_mul_vdfapDensity d 0 hu hlam

/-- The $d$-dimensional VDFAP Borel measure $\mathrm{VDFAP}^{(d)}(u, \lambda)$ on
`EuclideanSpace ℝ (Fin d)`, defined with Lebesgue density `vdfapDensity d u lam`. -/
def vdfapMeasure (d : ℕ) (u lam : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (fun n ↦ ENNReal.ofReal (vdfapDensity d u lam n))

/-- Definitional unfolding of `vdfapMeasure`. -/
theorem vdfapMeasure_def (d : ℕ) (u lam : ℝ) :
    vdfapMeasure d u lam =
      volume.withDensity (fun n ↦ ENNReal.ofReal (vdfapDensity d u lam n)) := by
  rfl

/-- `vdfapMeasure d u lam` is absolutely continuous with respect to Lebesgue measure. -/
theorem absolutelyContinuous_vdfapMeasure (d : ℕ) (u lam : ℝ) :
    vdfapMeasure d u lam ≪ volume :=
  withDensity_absolutelyContinuous volume _

/-- Radon–Nikodym derivative of `vdfapMeasure d u lam` with respect to Lebesgue measure. -/
theorem rnDeriv_vdfapMeasure (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    (vdfapMeasure d u lam).rnDeriv volume =ᵐ[volume]
      fun n ↦ ENNReal.ofReal (vdfapDensity d u lam n) :=
  Measure.rnDeriv_withDensity volume ((measurable_vdfapDensity d hu hlam).ennreal_ofReal)

/-- Pointwise `.toReal` Radon–Nikodym derivative of `vdfapMeasure d u lam` for $u \ne 0$ and
$\lambda > 0$. -/
theorem toReal_rnDeriv_vdfapMeasure (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    (fun n ↦ ((vdfapMeasure d u lam).rnDeriv volume n).toReal) =ᵐ[volume] vdfapDensity d u lam := by
  filter_upwards [rnDeriv_vdfapMeasure d hu hlam] with n hn
  rw [hn, ENNReal.toReal_ofReal (vdfapDensity_nonneg d hu hlam n)]

/-- Bochner integration against `vdfapMeasure d u lam` for $u \ne 0$ and $\lambda > 0$. -/
theorem integral_vdfapMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) (g : EuclideanSpace ℝ (Fin d) → E) :
    ∫ n, g n ∂vdfapMeasure d u lam = ∫ n, vdfapDensity d u lam n • g n := by
  rw [vdfapMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_vdfapDensity d hu hlam).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun n ↦ by
    dsimp only
    rw [ENNReal.toReal_ofReal (vdfapDensity_nonneg d hu hlam n)])

/-! ### Polar-coordinate integration on `EuclideanSpace ℝ (Fin 2)` -/

/-- Polar-coordinate integrability equivalence for radially symmetric functions on
`EuclideanSpace ℝ (Fin 2)`: $n \mapsto g(\|\boldsymbol{n}\|)$ is integrable on $\mathbb{R}^2$ if
and only if $r \mapsto r \cdot g(r)$ is integrable on $(0, \infty)$. -/
theorem integrable_radial_fin_two_iff {g : ℝ → ℝ} :
    Integrable (fun n : EuclideanSpace ℝ (Fin 2) ↦ g ‖n‖) volume ↔
      IntegrableOn (fun r : ℝ ↦ r * g r) (Ioi 0) := by
  rw [integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2))) (f := g),
    finrank_euclideanSpace_fin]
  simp [smul_eq_mul]

/-- Polar-coordinate integration formula for radially symmetric functions on
`EuclideanSpace ℝ (Fin 2)`:
$$\int_{\mathbb{R}^2} g(\|\boldsymbol{n}\|)\,\mathrm{d}\boldsymbol{n} =
2\pi \int_0^\infty r\,g(r)\,\mathrm{d}r.$$ -/
theorem integral_radial_fin_two (g : ℝ → ℝ) :
    ∫ n : EuclideanSpace ℝ (Fin 2), g ‖n‖ =
      2 * Real.pi * ∫ r in Ioi (0 : ℝ), r * g r := by
  have h := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2))) g
  have hsph := (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere_real_apply_univ
  rw [toSphere_real_univ_fin_two, finrank_euclideanSpace_fin] at hsph
  rw [h, finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, ← hsph]
  simp [smul_eq_mul]

end Papers.arxiv_2305_02706

end
