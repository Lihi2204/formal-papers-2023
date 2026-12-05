module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Cavoretto, Alessandra De Rossi,
   Sandro Lancellotti, "Bayesian Approach for Radial Kernel Parameter Tuning", arXiv:2311.04311,
   https://arxiv.org/abs/2311.04311. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Radial Basis Function Interpolation and Least Squares Approximation

Formalization under standard Lean axioms of Section 2 (RBF Interpolation and Least Squares RBF
Approximation) of Roberto Cavoretto, Alessandra De Rossi, and Sandro Lancellotti, *"Bayesian
Approach for Radial Kernel Parameter Tuning"* (`arXiv:2311.04311`).

## Main declarations

* `Papers.arxiv_2311_04311.radialKernel`: shape-parameterized radial kernel
  $\kappa_\varepsilon(x, z) = \varphi(\varepsilon \|x - z\|)$, with symmetry, diagonal evaluation,
  isometric embedding transfer (including $\mathbb{R}^d \hookrightarrow \mathbb{R}^3$ for
  $d \le 3$), and Gaussian, Matérn-$C^2$, and Wendland-$C^2$ parameterizations.
* `Papers.arxiv_2311_04311.rbfCollocationMatrix`,
  `Papers.arxiv_2311_04311.rbfInterpCoeffs`, `Papers.arxiv_2311_04311.rbfInterpolant`:
  square collocation Gram matrix $\mathsf{K}_\varepsilon$, nodal coefficient vector
  $\boldsymbol{c} = \mathsf{K}_\varepsilon^{-1} \boldsymbol{f}$, and radial kernel interpolant
  $P_f$, with positive definiteness, unique solvability of the linear system, exact nodal
  interpolation, and uniqueness in the nodal kernel span.
* `Papers.arxiv_2311_04311.rbfInterpolant_eq_kolmogorovInterpolant`,
  `Papers.arxiv_2311_04311.norm_kolmogorovInterpolant_sq`,
  `Papers.arxiv_2311_04311.norm_le_of_interpolates_native`,
  `Papers.arxiv_2311_04311.abs_sub_rbfInterpolant_le_powerFunction_mul_norm`: native-space
  identification with the Kolmogorov RKHS, exact native-space norm identity, minimal-norm
  optimality, and pointwise power-function error bound.
* `Papers.arxiv_2311_04311.rbfRectCollocationMatrix`,
  `Papers.arxiv_2311_04311.rbfApproxCoeffs`, `Papers.arxiv_2311_04311.rbfApproximant`:
  rectangular collocation matrix $\tilde{\mathsf{K}}_\varepsilon$, Moore--Penrose least-squares
  coefficient vector $\tilde{\boldsymbol{c}}$, and least-squares RBF approximant $\tilde{P}_f$,
  together with the full-column-rank theorem for $\tilde{X} \subseteq X$, normal equations,
  uniqueness of the Euclidean least-squares solution, and reduction to interpolation when
  $\tilde{X} = X$.

## Source correspondence

`revised_jcam_paper_clean_version.tex`, Section 2:
* Subsection 2.1: `radialKernel`, `rbfCollocationMatrix`, `rbfInterpCoeffs`,
  `rbfInterpolant`, equations `\eqref{ker_interp}` and `\eqref{linsys}`, unique solvability,
  native-space completion bridge, minimal-norm optimality, and power-function error bound.
* Subsection 2.2: `rbfRectCollocationMatrix`, `rbfApproxCoeffs`,
  `rbfApproximant`, equations `\eqref{ker_approx}` and `\eqref{linsys_hat}`, full-rank theorem
  for $\tilde{X} \subseteq X$, normal-equation characterization, unique Euclidean least-squares
  solvability, and recovery of interpolation when $m = n$ and $\tilde{X} = X$.
* Section 5: `radialKernel_gaussian_eq`, `radialKernel_maternC2_eq`, and
  `radialKernel_wendlandPhi31_eq`.

## Formalization Notes

None.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2311_04311

/-! ### 1. Radial Kernels and Isometric Embedding Transfer -/

section RadialKernel

variable {V : Type*} [SeminormedAddCommGroup V]

/-- Shape-parameterized radial kernel $\kappa_\varepsilon(x, z) = \varphi(\varepsilon \|x - z\|)$
on a real seminormed additive commutative group. -/
def radialKernel (φ : ℝ → ℝ) (ε : ℝ) (x z : V) : ℝ :=
  φ (ε * ‖x - z‖)

/-- Definitional unfolding of `radialKernel`. -/
theorem radialKernel_def (φ : ℝ → ℝ) (ε : ℝ) :
    radialKernel (V := V) φ ε = fun x z ↦ φ (ε * ‖x - z‖) := by
  rfl

/-- Pointwise evaluation of `radialKernel`. -/
@[simp, grind =]
theorem radialKernel_apply (φ : ℝ → ℝ) (ε : ℝ) (x z : V) :
    radialKernel φ ε x z = φ (ε * ‖x - z‖) := by
  rfl

/-- Every radial kernel is symmetric in its two spatial arguments. -/
theorem radialKernel_symm (φ : ℝ → ℝ) (ε : ℝ) (x z : V) :
    radialKernel φ ε x z = radialKernel φ ε z x := by
  rw [radialKernel_apply, radialKernel_apply, norm_sub_rev]

/-- Evaluating a radial kernel on the diagonal $(x, x)$ yields $\varphi(0)$. -/
theorem radialKernel_self (φ : ℝ → ℝ) (ε : ℝ) (x : V) :
    radialKernel φ ε x x = φ 0 := by
  simp [radialKernel_apply]

end RadialKernel

section IsometryTransfer

/-- Radial kernels are invariant under pullback along any isometry. -/
theorem radialKernel_comp_isometry {V W : Type*}
    [SeminormedAddCommGroup V] [SeminormedAddCommGroup W]
    {f : V → W} (hf : Isometry f) (φ : ℝ → ℝ) (ε : ℝ) (x z : V) :
    radialKernel φ ε (f x) (f z) = radialKernel φ ε x z := by
  rw [radialKernel_apply, radialKernel_apply, ← dist_eq_norm, ← dist_eq_norm, hf.dist_eq]

/-- Pulling back a positive-semidefinite radial kernel along an isometry preserves
`Matrix.PosSemidef`. -/
theorem posSemidef_radialKernel_of_isometry {V W : Type*}
    [SeminormedAddCommGroup V] [SeminormedAddCommGroup W]
    {f : V → W} (hf : Isometry f) {φ : ℝ → ℝ} {ε : ℝ}
    (hκ : Matrix.PosSemidef (radialKernel (V := W) φ ε)) :
    Matrix.PosSemidef (radialKernel (V := V) φ ε) := by
  have heq : radialKernel (V := V) φ ε = fun x z ↦ radialKernel (V := W) φ ε (f x) (f z) :=
    funext fun x ↦ funext fun z ↦ (radialKernel_comp_isometry hf φ ε x z).symm
  rw [heq]
  exact hκ.submatrix f

/-- Pulling back a strictly positive-definite radial kernel along an isometry between normed
additive commutative groups preserves `Matrix.IsStrictlyPosDefKernel`. -/
theorem isStrictlyPosDefKernel_radialKernel_of_isometry {V W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W]
    {f : V → W} (hf : Isometry f) {φ : ℝ → ℝ} {ε : ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel (radialKernel (V := W) φ ε)) :
    Matrix.IsStrictlyPosDefKernel (radialKernel (V := V) φ ε) := by
  have heq : radialKernel (V := V) φ ε = fun x z ↦ radialKernel (V := W) φ ε (f x) (f z) :=
    funext fun x ↦ funext fun z ↦ (radialKernel_comp_isometry hf φ ε x z).symm
  rw [heq]
  exact hκ.comp_injective hf.injective

private noncomputable def euclideanSpaceEmbedLE {d m : ℕ} (h : d ≤ m) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun v := WithLp.toLp 2 fun j : Fin m ↦
    Sum.elim v.ofLp (0 : Fin (m - d) → ℝ)
      (finSumFinEquiv.symm ((finCongr (Nat.add_sub_cancel' h)).symm j))
  map_add' u v := by
    ext j
    simp only [PiLp.add_apply]
    match finSumFinEquiv.symm ((finCongr (Nat.add_sub_cancel' h)).symm j) with
    | Sum.inl i => simp
    | Sum.inr k => simp
  map_smul' c v := by
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul]
    match finSumFinEquiv.symm ((finCongr (Nat.add_sub_cancel' h)).symm j) with
    | Sum.inl i => simp
    | Sum.inr k => simp
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    trans ∑ j : Fin m,
        ‖Sum.elim v.ofLp (0 : Fin (m - d) → ℝ)
          (finSumFinEquiv.symm ((finCongr (Nat.add_sub_cancel' h)).symm j))‖ ^ 2
    · rfl
    · rw [Fintype.sum_equiv
        ((finCongr (Nat.add_sub_cancel' h)).symm.trans finSumFinEquiv.symm)
        (fun j ↦ ‖Sum.elim v.ofLp (0 : Fin (m - d) → ℝ)
          (finSumFinEquiv.symm ((finCongr (Nat.add_sub_cancel' h)).symm j))‖ ^ 2)
        (fun z ↦ ‖Sum.elim v.ofLp (0 : Fin (m - d) → ℝ) z‖ ^ 2)
        (fun _j ↦ rfl),
        Fintype.sum_sum_type]
      simp

/-- Pulling back a positive-semidefinite kernel along any map preserves `Matrix.PosSemidef`. -/
theorem posSemidef_comp {V W : Type*} {κ : W → W → ℝ} (hκ : Matrix.PosSemidef κ) (f : V → W) :
    Matrix.PosSemidef (fun x z ↦ κ (f x) (f z)) :=
  hκ.submatrix f

/-- Pulling back a strictly positive-definite kernel along an isometry between metric spaces
preserves `Matrix.IsStrictlyPosDefKernel`. -/
theorem isStrictlyPosDefKernel_comp_isometry {V W : Type*} [MetricSpace V] [MetricSpace W]
    {κ : W → W → ℝ} (hκ : Matrix.IsStrictlyPosDefKernel κ) {f : V → W} (hf : Isometry f) :
    Matrix.IsStrictlyPosDefKernel (fun x z ↦ κ (f x) (f z)) :=
  hκ.comp_injective hf.injective

/-- For $d \le m$, any positive-semidefinite radial kernel on $\mathbb{R}^m$ restricts to a
positive-semidefinite radial kernel on $\mathbb{R}^d$. -/
theorem posSemidef_radialKernel_of_le {d m : ℕ} (h : d ≤ m) {φ : ℝ → ℝ} {ε : ℝ}
    (hκ : Matrix.PosSemidef (radialKernel (V := EuclideanSpace ℝ (Fin m)) φ ε)) :
    Matrix.PosSemidef (radialKernel (V := EuclideanSpace ℝ (Fin d)) φ ε) :=
  posSemidef_radialKernel_of_isometry (euclideanSpaceEmbedLE h).isometry hκ

/-- For $d \le m$, any strictly positive-definite radial kernel on $\mathbb{R}^m$ restricts to a
strictly positive-definite radial kernel on $\mathbb{R}^d$. -/
theorem isStrictlyPosDefKernel_radialKernel_of_le {d m : ℕ} (h : d ≤ m) {φ : ℝ → ℝ} {ε : ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel (radialKernel (V := EuclideanSpace ℝ (Fin m)) φ ε)) :
    Matrix.IsStrictlyPosDefKernel (radialKernel (V := EuclideanSpace ℝ (Fin d)) φ ε) :=
  isStrictlyPosDefKernel_radialKernel_of_isometry (euclideanSpaceEmbedLE h).isometry hκ

/-- For $d \le 3$, any strictly positive-definite radial kernel on $\mathbb{R}^3$ restricts to a
strictly positive-definite radial kernel on $\mathbb{R}^d$. -/
theorem isStrictlyPosDefKernel_radialKernel_of_le_three {d : ℕ} (hd : d ≤ 3) {φ : ℝ → ℝ} {ε : ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel (radialKernel (V := EuclideanSpace ℝ (Fin 3)) φ ε)) :
    Matrix.IsStrictlyPosDefKernel (radialKernel (V := EuclideanSpace ℝ (Fin d)) φ ε) :=
  isStrictlyPosDefKernel_radialKernel_of_le hd hκ

/-- Identification of the Gaussian radial kernel $\varphi(r) = e^{-r^2}$ at shape parameter
$\varepsilon$ with `RadialBasis.gaussianKernel (ε ^ 2)`. -/
theorem radialKernel_gaussian_eq {V : Type*} [SeminormedAddCommGroup V] (ε : ℝ) (x z : V) :
    radialKernel (fun r ↦ Real.exp (-r ^ 2)) ε x z =
      RadialBasis.gaussianKernel (ε ^ 2) x z := by
  rw [radialKernel_apply, RadialBasis.gaussianKernel_def]
  congr 1
  ring

/-- The Gaussian radial kernel $\varphi(r) = e^{-r^2}$ is strictly positive definite for every
nonzero shape parameter $\varepsilon \ne 0$. -/
theorem isStrictlyPosDefKernel_radialKernel_gaussian {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ε : ℝ} (hε : ε ≠ 0) :
    Matrix.IsStrictlyPosDefKernel (radialKernel (V := V) (fun r ↦ Real.exp (-r ^ 2)) ε) := by
  have heq : radialKernel (V := V) (fun r ↦ Real.exp (-r ^ 2)) ε =
      RadialBasis.gaussianKernel (ε ^ 2) :=
    funext fun x ↦ funext fun z ↦ radialKernel_gaussian_eq ε x z
  rw [heq]
  exact RadialBasis.isStrictlyPosDefKernel_gaussianKernel (sq_pos_of_ne_zero hε)

/-- Identification of the Matérn-$C^2$ radial kernel $\varphi(r) = (1 + r) e^{-r}$ at shape
parameter $\varepsilon$ with `RadialBasis.maternC2Kernel ε`. -/
theorem radialKernel_maternC2_eq {V : Type*} [SeminormedAddCommGroup V] (ε : ℝ) (x z : V) :
    radialKernel (RadialBasis.maternC2Profile 1) ε x z = RadialBasis.maternC2Kernel ε x z := by
  rw [radialKernel_apply, RadialBasis.maternC2Kernel_def, RadialBasis.maternC2Profile_def,
    RadialBasis.maternC2Profile_def]
  simp only [one_mul]

/-- The Matérn-$C^2$ radial kernel is strictly positive definite for every $\varepsilon > 0$. -/
theorem isStrictlyPosDefKernel_radialKernel_maternC2 {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ε : ℝ} (hε : 0 < ε) :
    Matrix.IsStrictlyPosDefKernel (radialKernel (V := V) (RadialBasis.maternC2Profile 1) ε) := by
  have heq : radialKernel (V := V) (RadialBasis.maternC2Profile 1) ε =
      RadialBasis.maternC2Kernel ε :=
    funext fun x ↦ funext fun z ↦ radialKernel_maternC2_eq ε x z
  rw [heq]
  exact RadialBasis.isStrictlyPosDefKernel_maternC2Kernel hε

/-- Closed-form polynomial evaluation of the scaled Wendland-$C^2$ radial kernel
`radialKernel Wendland.wendlandPhi31 ε`. -/
theorem radialKernel_wendlandPhi31_eq {V : Type*} [SeminormedAddCommGroup V]
    (ε : ℝ) (x z : V) :
    radialKernel Wendland.wendlandPhi31 ε x z =
      (1 / 20 : ℝ) * max (1 - ε * ‖x - z‖) 0 ^ 4 * (4 * (ε * ‖x - z‖) + 1) := by
  rw [radialKernel_apply, Wendland.wendlandPhi31_eq]

end IsometryTransfer

/-! ### 2. RBF Collocation Matrix and Scattered-Data Interpolation -/

section RBFInterpolation

variable {V : Type*} {n : ℕ}

/-- Square collocation Gram matrix $(\mathsf{K}_\varepsilon)_{ij} = \kappa(x_i, x_j)$ for nodes
$x_0, \dots, x_{n-1}$. -/
def rbfCollocationMatrix (κ : V → V → ℝ) (x : Fin n → V) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ κ (x i) (x j)

/-- Definitional unfolding of `rbfCollocationMatrix`. -/
theorem rbfCollocationMatrix_def (κ : V → V → ℝ) (x : Fin n → V) :
    rbfCollocationMatrix κ x = Matrix.of fun i j ↦ κ (x i) (x j) := by
  rfl

/-- Entrywise evaluation of `rbfCollocationMatrix`. -/
@[simp, grind =]
theorem rbfCollocationMatrix_apply (κ : V → V → ℝ) (x : Fin n → V) (i j : Fin n) :
    rbfCollocationMatrix κ x i j = κ (x i) (x j) := by
  rfl

/-- Symmetry of the collocation matrix for any symmetric kernel. -/
theorem isSymm_rbfCollocationMatrix {κ : V → V → ℝ} (hκ : ∀ a b, κ a b = κ b a)
    (x : Fin n → V) :
    (rbfCollocationMatrix κ x).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ hκ (x j) (x i)

/-- Positive semidefiniteness of the collocation matrix for any positive-semidefinite kernel. -/
theorem posSemidef_rbfCollocationMatrix {κ : V → V → ℝ} (hκ : Matrix.PosSemidef κ)
    (x : Fin n → V) :
    (rbfCollocationMatrix κ x).PosSemidef :=
  hκ.submatrix x

/-- Positive definiteness of the collocation matrix for a strictly positive-definite kernel at
pairwise distinct nodes. -/
theorem posDef_rbfCollocationMatrix {κ : V → V → ℝ} (hκ : Matrix.IsStrictlyPosDefKernel κ)
    {x : Fin n → V} (hx : Function.Injective x) :
    (rbfCollocationMatrix κ x).PosDef :=
  hκ.posDef_of_injective hx

/-- Interpolation coefficient vector $\boldsymbol{c} = \mathsf{K}_\varepsilon^{-1} \boldsymbol{f}$
for scattered data $(x, f)$. -/
noncomputable def rbfInterpCoeffs (κ : V → V → ℝ) (x : Fin n → V) (f : Fin n → ℝ) :
    Fin n → ℝ :=
  (rbfCollocationMatrix κ x)⁻¹ *ᵥ f

/-- Definitional unfolding of `rbfInterpCoeffs`. -/
theorem rbfInterpCoeffs_def (κ : V → V → ℝ) (x : Fin n → V) (f : Fin n → ℝ) :
    rbfInterpCoeffs κ x f = (rbfCollocationMatrix κ x)⁻¹ *ᵥ f := by
  rfl

/-- Coordinate evaluation of `rbfInterpCoeffs`. -/
@[simp, grind =]
theorem rbfInterpCoeffs_apply (κ : V → V → ℝ) (x : Fin n → V) (f : Fin n → ℝ) (k : Fin n) :
    rbfInterpCoeffs κ x f k = ((rbfCollocationMatrix κ x)⁻¹ *ᵥ f) k := by
  rfl

/-- Kernel-based interpolant $P_f(z) = \sum_{k=0}^{n-1} c_k \kappa(z, x_k)$ associated with
data $(x, f)$. -/
noncomputable def rbfInterpolant (κ : V → V → ℝ) (x : Fin n → V) (f : Fin n → ℝ) (z : V) : ℝ :=
  ∑ k, rbfInterpCoeffs κ x f k * κ z (x k)

/-- Definitional unfolding of `rbfInterpolant`. -/
theorem rbfInterpolant_def (κ : V → V → ℝ) (x : Fin n → V) (f : Fin n → ℝ) :
    rbfInterpolant κ x f = fun z ↦ ∑ k, rbfInterpCoeffs κ x f k * κ z (x k) := by
  rfl

/-- Pointwise evaluation of `rbfInterpolant`. -/
@[simp, grind =]
theorem rbfInterpolant_apply (κ : V → V → ℝ) (x : Fin n → V) (f : Fin n → ℝ) (z : V) :
    rbfInterpolant κ x f z = ∑ k, rbfInterpCoeffs κ x f k * κ z (x k) := by
  rfl

/-- The coefficient vector `rbfInterpCoeffs κ x f` solves the collocation linear system
$\mathsf{K}_\varepsilon \boldsymbol{c} = \boldsymbol{f}$. -/
theorem rbfCollocationMatrix_mulVec_rbfInterpCoeffs {κ : V → V → ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel κ) {x : Fin n → V} (hx : Function.Injective x)
    (f : Fin n → ℝ) :
    rbfCollocationMatrix κ x *ᵥ rbfInterpCoeffs κ x f = f := by
  have hK : (rbfCollocationMatrix κ x).PosDef := posDef_rbfCollocationMatrix hκ hx
  rw [rbfInterpCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit), Matrix.one_mulVec]

/-- Characterization of solutions to the collocation system
$\mathsf{K}_\varepsilon \boldsymbol{c} = \boldsymbol{f}$. -/
theorem rbfCollocationMatrix_mulVec_eq_iff {κ : V → V → ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel κ) {x : Fin n → V} (hx : Function.Injective x)
    (c f : Fin n → ℝ) :
    rbfCollocationMatrix κ x *ᵥ c = f ↔ c = rbfInterpCoeffs κ x f := by
  have hK : (rbfCollocationMatrix κ x).PosDef := posDef_rbfCollocationMatrix hκ hx
  refine ⟨fun hc ↦ ?_, fun hc ↦ hc ▸ rbfCollocationMatrix_mulVec_rbfInterpCoeffs hκ hx f⟩
  rw [rbfInterpCoeffs_def, ← hc, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit), Matrix.one_mulVec]

/-- Existence and uniqueness of the solution $\boldsymbol{c}$ to the collocation linear system
$\mathsf{K}_\varepsilon \boldsymbol{c} = \boldsymbol{f}$. -/
theorem existsUnique_rbfInterpCoeffs {κ : V → V → ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel κ) {x : Fin n → V} (hx : Function.Injective x)
    (f : Fin n → ℝ) :
    ∃! c : Fin n → ℝ, rbfCollocationMatrix κ x *ᵥ c = f :=
  ⟨rbfInterpCoeffs κ x f, rbfCollocationMatrix_mulVec_rbfInterpCoeffs hκ hx f,
    fun c hc ↦ (rbfCollocationMatrix_mulVec_eq_iff hκ hx c f).mp hc⟩

/-- Exact interpolation property $P_f(x_i) = f_i$ at every data node $x_i$. -/
theorem rbfInterpolant_apply_node {κ : V → V → ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel κ) {x : Fin n → V} (hx : Function.Injective x)
    (f : Fin n → ℝ) (i : Fin n) :
    rbfInterpolant κ x f (x i) = f i := by
  rw [rbfInterpolant_apply]
  have hrow := congrFun (rbfCollocationMatrix_mulVec_rbfInterpCoeffs hκ hx f) i
  simpa only [Matrix.mulVec, dotProduct, rbfCollocationMatrix_apply, mul_comm] using hrow

/-- Every kernel interpolant `rbfInterpolant κ x f` lies in the span of the nodal kernel
sections $z \mapsto \kappa(z, x_k)$. -/
theorem rbfInterpolant_mem_span (κ : V → V → ℝ) (x : Fin n → V) (f : Fin n → ℝ) :
    rbfInterpolant κ x f ∈ Submodule.span ℝ (Set.range fun k ↦ fun z ↦ κ z (x k)) := by
  rw [rbfInterpolant_def, show (fun z ↦ ∑ k, rbfInterpCoeffs κ x f k * κ z (x k)) =
      ∑ k, rbfInterpCoeffs κ x f k • (fun z ↦ κ z (x k)) from by
    ext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
  exact Submodule.sum_mem _ fun k _kmem ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Existence and uniqueness of the kernel interpolant $P_f$ in
$\mathrm{span}\{\kappa(\cdot, x_k) : k \in \mathrm{Fin}\,n\}$ matching $f_i$ at every node
$x_i$. -/
theorem existsUnique_rbfInterpolant {κ : V → V → ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel κ) {x : Fin n → V} (hx : Function.Injective x)
    (f : Fin n → ℝ) :
    ∃! s : V → ℝ,
      s ∈ Submodule.span ℝ (Set.range fun k ↦ fun z ↦ κ z (x k)) ∧
        ∀ i, s (x i) = f i := by
  refine ⟨rbfInterpolant κ x f,
    ⟨rbfInterpolant_mem_span κ x f, rbfInterpolant_apply_node hκ hx f⟩, ?_⟩
  rintro s ⟨hs, hinterp⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hs
  obtain ⟨c, hc⟩ := hs
  subst hc
  have hmul : rbfCollocationMatrix κ x *ᵥ c = f := by
    ext i
    simpa only [Matrix.mulVec, dotProduct, rbfCollocationMatrix_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm] using hinterp i
  rw [(rbfCollocationMatrix_mulVec_eq_iff hκ hx c f).mp hmul, rbfInterpolant_def]
  ext z
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

end RBFInterpolation

/-! ### 3. Native Space Completion Bridge, Minimal-Norm Optimality, and Power Function -/

section NativeSpaceBridge

variable {V : Type*} {n : ℕ}

/-- Identification of `RKHS.collocationMatrix hk.KolmogorovSpace x` with
`rbfCollocationMatrix κ x`. -/
theorem collocationMatrix_kolmogorovSpace_eq {κ : V → V → ℝ} (hk : Matrix.PosSemidef κ)
    (x : Fin n → V) :
    let : RKHS ℝ hk.KolmogorovSpace V ℝ := hk.rkhs
    RKHS.collocationMatrix hk.KolmogorovSpace x = rbfCollocationMatrix κ x := by
  intro instRKHS
  ext i j
  simp [hk.rkhs_kernel_one]

/-- Identification of `RKHS.interpCoeffs hk.KolmogorovSpace x f` with `rbfInterpCoeffs κ x f`. -/
theorem interpCoeffs_kolmogorovSpace_eq {κ : V → V → ℝ} (hk : Matrix.PosSemidef κ)
    (x : Fin n → V) (f : Fin n → ℝ) :
    let : RKHS ℝ hk.KolmogorovSpace V ℝ := hk.rkhs
    RKHS.interpCoeffs hk.KolmogorovSpace x f = rbfInterpCoeffs κ x f := by
  intro instRKHS
  rw [RKHS.interpCoeffs_def, rbfInterpCoeffs_def, collocationMatrix_kolmogorovSpace_eq hk x]

/-- Pointwise identification of `rbfInterpolant κ x f` with the evaluation of
`RKHS.kernelInterpolant hk.KolmogorovSpace x f` in the Kolmogorov native space. -/
theorem rbfInterpolant_eq_kolmogorovInterpolant {κ : V → V → ℝ} (hk : Matrix.PosSemidef κ)
    (x : Fin n → V) (f : Fin n → ℝ) (z : V) :
    let : RKHS ℝ hk.KolmogorovSpace V ℝ := hk.rkhs
    rbfInterpolant κ x f z = (RKHS.kernelInterpolant hk.KolmogorovSpace x f) z := by
  intro instRKHS
  rw [RKHS.kernelInterpolant_apply_eq_dotProduct, collocationMatrix_kolmogorovSpace_eq hk x,
    rbfInterpolant_apply]
  simp [dotProduct, hk.rkhs_kernel_one, mul_comm]

/-- Exact native-space squared-norm identity
$\|s\|_{\mathcal{N}_\kappa}^2 = \boldsymbol{f}^\top \mathsf{K}_\varepsilon^{-1} \boldsymbol{f}$
for the Kolmogorov native-space kernel interpolant. -/
theorem norm_kolmogorovInterpolant_sq {κ : V → V → ℝ} (hk : Matrix.PosSemidef κ)
    {x : Fin n → V} (hK : (rbfCollocationMatrix κ x).PosDef) (f : Fin n → ℝ) :
    let : RKHS ℝ hk.KolmogorovSpace V ℝ := hk.rkhs
    ‖RKHS.kernelInterpolant hk.KolmogorovSpace x f‖ ^ 2 =
      dotProduct f ((rbfCollocationMatrix κ x)⁻¹ *ᵥ f) := by
  intro instRKHS
  have hK' : (RKHS.collocationMatrix hk.KolmogorovSpace x).PosDef := by
    rwa [collocationMatrix_kolmogorovSpace_eq hk x]
  rw [RKHS.norm_kernelInterpolant_sq hK' f, collocationMatrix_kolmogorovSpace_eq hk x]

/-- Exact native-space squared-norm identity for a strictly positive-definite kernel at pairwise
distinct nodes. -/
theorem norm_kolmogorovInterpolant_sq_of_spd {κ : V → V → ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel κ) {x : Fin n → V} (hx : Function.Injective x)
    (f : Fin n → ℝ) :
    let : RKHS ℝ hκ.posSemidef.KolmogorovSpace V ℝ := hκ.posSemidef.rkhs
    ‖RKHS.kernelInterpolant hκ.posSemidef.KolmogorovSpace x f‖ ^ 2 =
      dotProduct f ((rbfCollocationMatrix κ x)⁻¹ *ᵥ f) :=
  norm_kolmogorovInterpolant_sq hκ.posSemidef (posDef_rbfCollocationMatrix hκ hx) f

/-- Minimal-norm optimality in the Kolmogorov native space: among all functions
$g \in \mathcal{N}_\kappa$ interpolating $(x_i, f_i)$, the kernel interpolant achieves the
smallest native-space norm. -/
theorem norm_le_of_interpolates_native {κ : V → V → ℝ} (hk : Matrix.PosSemidef κ)
    {x : Fin n → V} (hK : (rbfCollocationMatrix κ x).PosDef)
    (f : Fin n → ℝ) (g : hk.KolmogorovSpace) :
    let : RKHS ℝ hk.KolmogorovSpace V ℝ := hk.rkhs
    (∀ i, g (x i) = f i) → ‖RKHS.kernelInterpolant hk.KolmogorovSpace x f‖ ≤ ‖g‖ := by
  intro instRKHS hg
  have hK' : (RKHS.collocationMatrix hk.KolmogorovSpace x).PosDef := by
    rwa [collocationMatrix_kolmogorovSpace_eq hk x]
  exact RKHS.norm_le_of_interpolates
    (RKHS.kernelInterpolant_mem_nodalSubspace hk.KolmogorovSpace x f)
    (fun i ↦ (RKHS.kernelInterpolant_apply_node hK' f i).trans (hg i).symm)
    (fun _x ↦ rfl)

/-- Minimal-norm optimality in the Kolmogorov native space for a strictly positive-definite kernel
at pairwise distinct nodes. -/
theorem norm_le_of_interpolates_native_of_spd {κ : V → V → ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel κ) {x : Fin n → V} (hx : Function.Injective x)
    (f : Fin n → ℝ) (g : hκ.posSemidef.KolmogorovSpace) :
    let : RKHS ℝ hκ.posSemidef.KolmogorovSpace V ℝ := hκ.posSemidef.rkhs
    (∀ i, g (x i) = f i) → ‖RKHS.kernelInterpolant hκ.posSemidef.KolmogorovSpace x f‖ ≤ ‖g‖ :=
  norm_le_of_interpolates_native hκ.posSemidef (posDef_rbfCollocationMatrix hκ hx) f g

/-- Pointwise power-function error bound
$|g(z) - P_{g|_X}(z)| \le P_{\kappa, X}(z) \|g\|_{\mathcal{N}_\kappa}$ for every element
$g$ of the Kolmogorov native space. -/
theorem abs_sub_rbfInterpolant_le_powerFunction_mul_norm {κ : V → V → ℝ}
    (hk : Matrix.PosSemidef κ) {x : Fin n → V} (hK : (rbfCollocationMatrix κ x).PosDef)
    (g : hk.KolmogorovSpace) (z : V) :
    let : RKHS ℝ hk.KolmogorovSpace V ℝ := hk.rkhs
    |g z - rbfInterpolant κ x (fun i ↦ g (x i)) z| ≤
      RKHS.powerFunction hk.KolmogorovSpace x z * ‖g‖ := by
  intro instRKHS
  have hK' : (RKHS.collocationMatrix hk.KolmogorovSpace x).PosDef := by
    rwa [collocationMatrix_kolmogorovSpace_eq hk x]
  rw [rbfInterpolant_eq_kolmogorovInterpolant hk x (fun i ↦ g (x i)) z]
  exact RKHS.abs_sub_apply_le_powerFunction_mul_norm
    (RKHS.kernelInterpolant_mem_nodalSubspace hk.KolmogorovSpace x (fun i ↦ g (x i)))
    (RKHS.kernelInterpolant_apply_node hK' (fun i ↦ g (x i))) z

/-- Pointwise power-function error bound for a strictly positive-definite kernel at pairwise
distinct nodes. -/
theorem abs_sub_rbfInterpolant_le_powerFunction_mul_norm_of_spd {κ : V → V → ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel κ) {x : Fin n → V} (hx : Function.Injective x)
    (g : hκ.posSemidef.KolmogorovSpace) (z : V) :
    let : RKHS ℝ hκ.posSemidef.KolmogorovSpace V ℝ := hκ.posSemidef.rkhs
    |g z - rbfInterpolant κ x (fun i ↦ g (x i)) z| ≤
      RKHS.powerFunction hκ.posSemidef.KolmogorovSpace x z * ‖g‖ :=
  abs_sub_rbfInterpolant_le_powerFunction_mul_norm hκ.posSemidef
    (posDef_rbfCollocationMatrix hκ hx) g z

/-- Every native-space kernel interpolant `RKHS.kernelInterpolant hk.KolmogorovSpace x f`
belongs to the dense pre-Hilbert feature span
$H_\kappa = \mathrm{span}\{\Phi_z : z \in V\} \subseteq \mathcal{N}_\kappa$. -/
theorem kernelInterpolant_mem_span_kolmogorovFeature {κ : V → V → ℝ} (hk : Matrix.PosSemidef κ)
    (x : Fin n → V) (f : Fin n → ℝ) :
    let : RKHS ℝ hk.KolmogorovSpace V ℝ := hk.rkhs
    RKHS.kernelInterpolant hk.KolmogorovSpace x f ∈
      Submodule.span ℝ (Set.range hk.kolmogorovFeature) := by
  intro instRKHS
  rw [RKHS.kernelInterpolant_def]
  exact Submodule.sum_mem _ fun k _kmem ↦
    Submodule.smul_mem _ _ (by rw [hk.rkhs_kerFun_one]; exact Submodule.subset_span ⟨x k, rfl⟩)

end NativeSpaceBridge

/-! ### 4. Least Squares RBF Approximation and Full-Rank Theorem -/

section LeastSquaresApproximation

variable {V : Type*} {n m : ℕ}

/-- Rectangular $n \times m$ collocation matrix
$(\tilde{\mathsf{K}}_\varepsilon)_{ik} = \kappa(x_i, \tilde{x}_k)$ between data locations
$x_0, \dots, x_{n-1}$ and centers $\tilde{x}_0, \dots, \tilde{x}_{m-1}$. -/
def rbfRectCollocationMatrix (κ : V → V → ℝ) (x : Fin n → V) (xTilde : Fin m → V) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i k ↦ κ (x i) (xTilde k)

/-- Definitional unfolding of `rbfRectCollocationMatrix`. -/
theorem rbfRectCollocationMatrix_def (κ : V → V → ℝ) (x : Fin n → V) (xTilde : Fin m → V) :
    rbfRectCollocationMatrix κ x xTilde = Matrix.of fun i k ↦ κ (x i) (xTilde k) := by
  rfl

/-- Entrywise evaluation of `rbfRectCollocationMatrix`. -/
@[simp, grind =]
theorem rbfRectCollocationMatrix_apply (κ : V → V → ℝ) (x : Fin n → V) (xTilde : Fin m → V)
    (i : Fin n) (k : Fin m) :
    rbfRectCollocationMatrix κ x xTilde i k = κ (x i) (xTilde k) := by
  rfl

/-- When the center tuple equals the data node tuple, `rbfRectCollocationMatrix` reduces to
`rbfCollocationMatrix`. -/
theorem rbfRectCollocationMatrix_self (κ : V → V → ℝ) (x : Fin n → V) :
    rbfRectCollocationMatrix κ x x = rbfCollocationMatrix κ x := by
  rfl

/-- Minimum-norm Euclidean least-squares coefficient vector
$\tilde{\boldsymbol{c}} = \tilde{\mathsf{K}}_\varepsilon^+ \boldsymbol{f}$ for RBF
approximation. -/
noncomputable def rbfApproxCoeffs (κ : V → V → ℝ) (x : Fin n → V) (xTilde : Fin m → V)
    (f : Fin n → ℝ) : Fin m → ℝ :=
  ((rbfRectCollocationMatrix κ x xTilde).pinv.toEuclideanLin (WithLp.toLp 2 f)).ofLp

/-- Definitional unfolding of `rbfApproxCoeffs`. -/
theorem rbfApproxCoeffs_def (κ : V → V → ℝ) (x : Fin n → V) (xTilde : Fin m → V)
    (f : Fin n → ℝ) :
    rbfApproxCoeffs κ x xTilde f =
      ((rbfRectCollocationMatrix κ x xTilde).pinv.toEuclideanLin (WithLp.toLp 2 f)).ofLp := by
  rfl

/-- Coordinate evaluation of `rbfApproxCoeffs`. -/
@[simp, grind =]
theorem rbfApproxCoeffs_apply (κ : V → V → ℝ) (x : Fin n → V) (xTilde : Fin m → V)
    (f : Fin n → ℝ) (k : Fin m) :
    rbfApproxCoeffs κ x xTilde f k = ((rbfRectCollocationMatrix κ x xTilde).pinv *ᵥ f) k := by
  rfl

/-- Coordinate-vector formula `rbfApproxCoeffs κ x xTilde f = Ktilde.pinv *ᵥ f`. -/
theorem rbfApproxCoeffs_eq_pinv_mulVec (κ : V → V → ℝ) (x : Fin n → V) (xTilde : Fin m → V)
    (f : Fin n → ℝ) :
    rbfApproxCoeffs κ x xTilde f = (rbfRectCollocationMatrix κ x xTilde).pinv *ᵥ f := by
  rfl

/-- Embedding `rbfApproxCoeffs κ x xTilde f` into `EuclideanSpace ℝ (Fin m)` recovers
`Ktilde.pinv.toEuclideanLin (WithLp.toLp 2 f)`. -/
theorem toLp_rbfApproxCoeffs (κ : V → V → ℝ) (x : Fin n → V) (xTilde : Fin m → V)
    (f : Fin n → ℝ) :
    WithLp.toLp 2 (rbfApproxCoeffs κ x xTilde f) =
      (rbfRectCollocationMatrix κ x xTilde).pinv.toEuclideanLin (WithLp.toLp 2 f) := by
  rw [rbfApproxCoeffs_def, WithLp.toLp_ofLp]

/-- Least-squares RBF approximant
$\tilde{P}_f(z) = \sum_{k=0}^{m-1} \tilde{c}_k \kappa(z, \tilde{x}_k)$. -/
noncomputable def rbfApproximant (κ : V → V → ℝ) (x : Fin n → V) (xTilde : Fin m → V)
    (f : Fin n → ℝ) (z : V) : ℝ :=
  ∑ k, rbfApproxCoeffs κ x xTilde f k * κ z (xTilde k)

/-- Definitional unfolding of `rbfApproximant`. -/
theorem rbfApproximant_def (κ : V → V → ℝ) (x : Fin n → V) (xTilde : Fin m → V)
    (f : Fin n → ℝ) :
    rbfApproximant κ x xTilde f =
      fun z ↦ ∑ k, rbfApproxCoeffs κ x xTilde f k * κ z (xTilde k) := by
  rfl

/-- Pointwise evaluation of `rbfApproximant`. -/
@[simp, grind =]
theorem rbfApproximant_apply (κ : V → V → ℝ) (x : Fin n → V) (xTilde : Fin m → V)
    (f : Fin n → ℝ) (z : V) :
    rbfApproximant κ x xTilde f z = ∑ k, rbfApproxCoeffs κ x xTilde f k * κ z (xTilde k) := by
  rfl

/-- Symmetry of the normal-equation Gram matrix $\tilde{\mathsf{K}}_\varepsilon^\top
\tilde{\mathsf{K}}_\varepsilon$. -/
theorem isSymm_transpose_mul_rbfRectCollocationMatrix (κ : V → V → ℝ)
    (x : Fin n → V) (xTilde : Fin m → V) :
    ((rbfRectCollocationMatrix κ x xTilde)ᵀ * rbfRectCollocationMatrix κ x xTilde).IsSymm := by
  simpa using Matrix.isHermitian_conjTranspose_mul_self (rbfRectCollocationMatrix κ x xTilde)

/-- Positive semidefiniteness of the normal-equation Gram matrix
$\tilde{\mathsf{K}}_\varepsilon^\top \tilde{\mathsf{K}}_\varepsilon$. -/
theorem posSemidef_transpose_mul_rbfRectCollocationMatrix (κ : V → V → ℝ)
    (x : Fin n → V) (xTilde : Fin m → V) :
    ((rbfRectCollocationMatrix κ x xTilde)ᵀ * rbfRectCollocationMatrix κ x xTilde).PosSemidef := by
  simpa using Matrix.posSemidef_conjTranspose_mul_self (rbfRectCollocationMatrix κ x xTilde)

/-- **Column-injectivity for explicit index inclusion**: if $\kappa$ is strictly positive
definite, $x$ is injective, and $\tilde{x}_k = x_{\iota(k)}$ for an injective index map $\iota$,
then `(rbfRectCollocationMatrix κ x xTilde).mulVec` is injective. -/
theorem injective_mulVec_rbfRectCollocationMatrix_of_index {κ : V → V → ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel κ) {x : Fin n → V} (hx : Function.Injective x)
    {xTilde : Fin m → V} {ι : Fin m → Fin n} (hι : Function.Injective ι)
    (hcomp : ∀ k, xTilde k = x (ι k)) :
    Function.Injective (rbfRectCollocationMatrix κ x xTilde).mulVec := by
  have hxTilde : Function.Injective xTilde := fun k₁ k₂ h ↦
    hι (hx (by rw [← hcomp k₁, ← hcomp k₂, h]))
  have hKTilde : (rbfCollocationMatrix κ xTilde).PosDef :=
    posDef_rbfCollocationMatrix hκ hxTilde
  refine (injective_iff_map_eq_zero (rbfRectCollocationMatrix κ x xTilde).mulVecLin).mpr
    fun c hc ↦ ?_
  have hsub : rbfCollocationMatrix κ xTilde *ᵥ c = 0 := by
    ext j
    calc (rbfCollocationMatrix κ xTilde *ᵥ c) j
        = ((rbfRectCollocationMatrix κ x xTilde) *ᵥ c) (ι j) := by
          simp [Matrix.mulVec, dotProduct, hcomp j]
      _ = 0 := congrFun hc (ι j)
  exact (Matrix.mulVec_injective_iff_isUnit.mpr hKTilde.isUnit)
    (hsub.trans (Matrix.mulVec_zero _).symm)

/-- **Column-injectivity for $\tilde{X} \subseteq X$**: if $\kappa$ is strictly positive
definite and $x, \tilde{x}$ are injective with $\mathrm{range}\,\tilde{x} \subseteq
\mathrm{range}\,x$, then `(rbfRectCollocationMatrix κ x xTilde).mulVec` is injective. -/
theorem injective_mulVec_rbfRectCollocationMatrix_of_subset {κ : V → V → ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel κ) {x : Fin n → V} (hx : Function.Injective x)
    {xTilde : Fin m → V} (hxTilde : Function.Injective xTilde)
    (hsub : Set.range xTilde ⊆ Set.range x) :
    Function.Injective (rbfRectCollocationMatrix κ x xTilde).mulVec := by
  let e := Equiv.ofInjective x hx
  let ι : Fin m → Fin n := fun k ↦ e.symm ⟨xTilde k, hsub ⟨k, rfl⟩⟩
  have hcomp : ∀ k, xTilde k = x (ι k) := fun k ↦
    (congrArg Subtype.val (e.apply_symm_apply ⟨xTilde k, hsub ⟨k, rfl⟩⟩)).symm
  have hι : Function.Injective ι := fun k₁ k₂ h ↦
    hxTilde (by rw [hcomp k₁, hcomp k₂, h])
  exact injective_mulVec_rbfRectCollocationMatrix_of_index hκ hx hι hcomp

/-- When `(rbfRectCollocationMatrix κ x xTilde).mulVec` is injective, the normal-equation matrix
$\tilde{\mathsf{K}}_\varepsilon^\top \tilde{\mathsf{K}}_\varepsilon$ is `Matrix.PosDef`. -/
theorem posDef_transpose_mul_rbfRectCollocationMatrix_of_injective (κ : V → V → ℝ)
    (x : Fin n → V) (xTilde : Fin m → V)
    (hinj : Function.Injective (rbfRectCollocationMatrix κ x xTilde).mulVec) :
    ((rbfRectCollocationMatrix κ x xTilde)ᵀ * rbfRectCollocationMatrix κ x xTilde).PosDef := by
  let Ktilde := rbfRectCollocationMatrix κ x xTilde
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isSymm_transpose_mul_rbfRectCollocationMatrix κ x xTilde, fun {c} hc ↦ ?_⟩
  have hKc : Ktilde *ᵥ c ≠ 0 := fun h0 ↦
    hc (hinj (h0.trans (Matrix.mulVec_zero Ktilde).symm))
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hKc
  have hquad : star c ⬝ᵥ ((Ktildeᵀ * Ktilde) *ᵥ c) =
      ∑ i : Fin n, (Ktilde *ᵥ c) i * (Ktilde *ᵥ c) i := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose]
    rfl
  rw [hquad]
  exact Finset.sum_pos' (fun i _hi ↦ mul_self_nonneg ((Ktilde *ᵥ c) i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩

/-- Positive definiteness of $\tilde{\mathsf{K}}_\varepsilon^\top \tilde{\mathsf{K}}_\varepsilon$
for an explicit index injection $\tilde{x}_k = x_{\iota(k)}$. -/
theorem posDef_transpose_mul_rbfRectCollocationMatrix_of_index {κ : V → V → ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel κ) {x : Fin n → V} (hx : Function.Injective x)
    {xTilde : Fin m → V} {ι : Fin m → Fin n} (hι : Function.Injective ι)
    (hcomp : ∀ k, xTilde k = x (ι k)) :
    ((rbfRectCollocationMatrix κ x xTilde)ᵀ * rbfRectCollocationMatrix κ x xTilde).PosDef :=
  posDef_transpose_mul_rbfRectCollocationMatrix_of_injective κ x xTilde
    (injective_mulVec_rbfRectCollocationMatrix_of_index hκ hx hι hcomp)

/-- **Positive definiteness of normal-equation Gram matrix for $\tilde{X} \subseteq X$**: when
$\kappa$ is strictly positive definite and $x, \tilde{x}$ are injective with
$\mathrm{range}\,\tilde{x} \subseteq \mathrm{range}\,x$,
$\tilde{\mathsf{K}}_\varepsilon^\top \tilde{\mathsf{K}}_\varepsilon$ is `Matrix.PosDef`. -/
theorem posDef_transpose_mul_rbfRectCollocationMatrix_of_subset {κ : V → V → ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel κ) {x : Fin n → V} (hx : Function.Injective x)
    {xTilde : Fin m → V} (hxTilde : Function.Injective xTilde)
    (hsub : Set.range xTilde ⊆ Set.range x) :
    ((rbfRectCollocationMatrix κ x xTilde)ᵀ * rbfRectCollocationMatrix κ x xTilde).PosDef :=
  posDef_transpose_mul_rbfRectCollocationMatrix_of_injective κ x xTilde
    (injective_mulVec_rbfRectCollocationMatrix_of_subset hκ hx hxTilde hsub)

/-- Full column rank `(rbfRectCollocationMatrix κ x xTilde).rank = m` for an explicit index
injection $\tilde{x}_k = x_{\iota(k)}$. -/
theorem rank_rbfRectCollocationMatrix_of_index {κ : V → V → ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel κ) {x : Fin n → V} (hx : Function.Injective x)
    {xTilde : Fin m → V} {ι : Fin m → Fin n} (hι : Function.Injective ι)
    (hcomp : ∀ k, xTilde k = x (ι k)) :
    (rbfRectCollocationMatrix κ x xTilde).rank = m := by
  simpa using (Matrix.rank_eq_card_iff_mulVec_injective
    (rbfRectCollocationMatrix κ x xTilde)).mpr
    (injective_mulVec_rbfRectCollocationMatrix_of_index hκ hx hι hcomp)

/-- **Full-rank theorem for $\tilde{X} \subseteq X$**: if $\kappa$ is strictly positive definite
and $x, \tilde{x}$ are injective with $\mathrm{range}\,\tilde{x} \subseteq \mathrm{range}\,x$,
then the $n \times m$ collocation matrix $\tilde{\mathsf{K}}_\varepsilon$ has full column rank
$m$. -/
theorem rank_rbfRectCollocationMatrix_of_subset {κ : V → V → ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel κ) {x : Fin n → V} (hx : Function.Injective x)
    {xTilde : Fin m → V} (hxTilde : Function.Injective xTilde)
    (hsub : Set.range xTilde ⊆ Set.range x) :
    (rbfRectCollocationMatrix κ x xTilde).rank = m := by
  simpa using (Matrix.rank_eq_card_iff_mulVec_injective
    (rbfRectCollocationMatrix κ x xTilde)).mpr
    (injective_mulVec_rbfRectCollocationMatrix_of_subset hκ hx hxTilde hsub)

/-- For every kernel and node/center configuration, `WithLp.toLp 2 (rbfApproxCoeffs κ x xTilde f)`
is a Euclidean least-squares minimizer for `(rbfRectCollocationMatrix κ x xTilde,
WithLp.toLp 2 f)`. -/
theorem isLeastSquaresSol_rbfApproxCoeffs (κ : V → V → ℝ) (x : Fin n → V)
    (xTilde : Fin m → V) (f : Fin n → ℝ) :
    (rbfRectCollocationMatrix κ x xTilde).IsLeastSquaresSol (WithLp.toLp 2 f)
      (WithLp.toLp 2 (rbfApproxCoeffs κ x xTilde f)) := by
  rw [toLp_rbfApproxCoeffs]
  exact Matrix.isLeastSquaresSol_pinv (rbfRectCollocationMatrix κ x xTilde) (WithLp.toLp 2 f)

/-- Normal-equations characterization of Euclidean least-squares solutions for
`rbfRectCollocationMatrix`: $\tilde{\boldsymbol{c}}$ minimizes $\|\tilde{\mathsf{K}}_\varepsilon
\tilde{\boldsymbol{c}} - \boldsymbol{f}\|_2$ if and only if
$(\tilde{\mathsf{K}}_\varepsilon^\top \tilde{\mathsf{K}}_\varepsilon) \tilde{\boldsymbol{c}} =
\tilde{\mathsf{K}}_\varepsilon^\top \boldsymbol{f}$. -/
theorem rbfLeastSquaresSol_iff_normal_mulVec (κ : V → V → ℝ) (x : Fin n → V)
    (xTilde : Fin m → V) (f : Fin n → ℝ) (cTilde : EuclideanSpace ℝ (Fin m)) :
    (rbfRectCollocationMatrix κ x xTilde).IsLeastSquaresSol (WithLp.toLp 2 f) cTilde ↔
      ((rbfRectCollocationMatrix κ x xTilde)ᵀ * rbfRectCollocationMatrix κ x xTilde) *ᵥ
        cTilde.ofLp =
        (rbfRectCollocationMatrix κ x xTilde)ᵀ *ᵥ f := by
  simpa using Matrix.isLeastSquaresSol_iff_normal_mulVec
    (A := rbfRectCollocationMatrix κ x xTilde) (b := WithLp.toLp 2 f) (x := cTilde)

/-- `rbfApproxCoeffs κ x xTilde f` always solves the normal equations
$(\tilde{\mathsf{K}}_\varepsilon^\top \tilde{\mathsf{K}}_\varepsilon) \tilde{\boldsymbol{c}} =
\tilde{\mathsf{K}}_\varepsilon^\top \boldsymbol{f}$. -/
theorem normal_mulVec_rbfApproxCoeffs (κ : V → V → ℝ) (x : Fin n → V)
    (xTilde : Fin m → V) (f : Fin n → ℝ) :
    ((rbfRectCollocationMatrix κ x xTilde)ᵀ * rbfRectCollocationMatrix κ x xTilde) *ᵥ
      rbfApproxCoeffs κ x xTilde f =
      (rbfRectCollocationMatrix κ x xTilde)ᵀ *ᵥ f :=
  (rbfLeastSquaresSol_iff_normal_mulVec κ x xTilde f
    (WithLp.toLp 2 (rbfApproxCoeffs κ x xTilde f))).mp
    (isLeastSquaresSol_rbfApproxCoeffs κ x xTilde f)

/-- Explicit normal-equation inverse formula
$\tilde{\boldsymbol{c}} = (\tilde{\mathsf{K}}_\varepsilon^\top \tilde{\mathsf{K}}_\varepsilon)^{-1}
\tilde{\mathsf{K}}_\varepsilon^\top \boldsymbol{f}$ when
`(rbfRectCollocationMatrix κ x xTilde).mulVec` is injective. -/
theorem rbfApproxCoeffs_eq_of_injective (κ : V → V → ℝ) (x : Fin n → V)
    (xTilde : Fin m → V)
    (hinj : Function.Injective (rbfRectCollocationMatrix κ x xTilde).mulVec)
    (f : Fin n → ℝ) :
    rbfApproxCoeffs κ x xTilde f =
      ((rbfRectCollocationMatrix κ x xTilde)ᵀ * rbfRectCollocationMatrix κ x xTilde)⁻¹ *ᵥ
        ((rbfRectCollocationMatrix κ x xTilde)ᵀ *ᵥ f) := by
  rw [rbfApproxCoeffs_eq_pinv_mulVec, Matrix.pinv_eq_of_mulVec_injective hinj]
  simp [Matrix.mulVec_mulVec]

/-- When `(rbfRectCollocationMatrix κ x xTilde).mulVec` is injective, the unique Euclidean
least-squares minimizer is `WithLp.toLp 2 (rbfApproxCoeffs κ x xTilde f)`. -/
theorem rbfLeastSquaresSol_iff_eq_of_injective (κ : V → V → ℝ) (x : Fin n → V)
    (xTilde : Fin m → V)
    (hinj : Function.Injective (rbfRectCollocationMatrix κ x xTilde).mulVec)
    (f : Fin n → ℝ) (cTilde : EuclideanSpace ℝ (Fin m)) :
    (rbfRectCollocationMatrix κ x xTilde).IsLeastSquaresSol (WithLp.toLp 2 f) cTilde ↔
      cTilde = WithLp.toLp 2 (rbfApproxCoeffs κ x xTilde f) := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ hc ▸ isLeastSquaresSol_rbfApproxCoeffs κ x xTilde f⟩
  have h1 := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hc
  have h2 := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
    (isLeastSquaresSol_rbfApproxCoeffs κ x xTilde f)
  have hmul : (rbfRectCollocationMatrix κ x xTilde) *ᵥ cTilde.ofLp =
      (rbfRectCollocationMatrix κ x xTilde) *ᵥ (rbfApproxCoeffs κ x xTilde f) := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      congrArg WithLp.ofLp (h1.trans h2.symm)
  exact (WithLp.ofLp_injective 2) (hinj hmul)

/-- Existence and uniqueness of the Euclidean least-squares minimizer whenever
`(rbfRectCollocationMatrix κ x xTilde).mulVec` is injective. -/
theorem existsUnique_rbfLeastSquaresSol_of_injective (κ : V → V → ℝ) (x : Fin n → V)
    (xTilde : Fin m → V)
    (hinj : Function.Injective (rbfRectCollocationMatrix κ x xTilde).mulVec)
    (f : Fin n → ℝ) :
    ∃! cTilde : EuclideanSpace ℝ (Fin m),
      (rbfRectCollocationMatrix κ x xTilde).IsLeastSquaresSol (WithLp.toLp 2 f) cTilde :=
  ⟨WithLp.toLp 2 (rbfApproxCoeffs κ x xTilde f),
    isLeastSquaresSol_rbfApproxCoeffs κ x xTilde f,
    fun cTilde hc ↦ (rbfLeastSquaresSol_iff_eq_of_injective κ x xTilde hinj f cTilde).mp hc⟩

/-- When $\kappa$ is strictly positive definite and $x, \tilde{x}$ are injective with
$\mathrm{range}\,\tilde{x} \subseteq \mathrm{range}\,x$, `cTilde` is a Euclidean least-squares
minimizer if and only if `cTilde = WithLp.toLp 2 (rbfApproxCoeffs κ x xTilde f)`. -/
theorem rbfLeastSquaresSol_iff_eq_of_subset {κ : V → V → ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel κ) {x : Fin n → V} (hx : Function.Injective x)
    {xTilde : Fin m → V} (hxTilde : Function.Injective xTilde)
    (hsub : Set.range xTilde ⊆ Set.range x) (f : Fin n → ℝ)
    (cTilde : EuclideanSpace ℝ (Fin m)) :
    (rbfRectCollocationMatrix κ x xTilde).IsLeastSquaresSol (WithLp.toLp 2 f) cTilde ↔
      cTilde = WithLp.toLp 2 (rbfApproxCoeffs κ x xTilde f) :=
  rbfLeastSquaresSol_iff_eq_of_injective κ x xTilde
    (injective_mulVec_rbfRectCollocationMatrix_of_subset hκ hx hxTilde hsub) f cTilde

/-- **Existence and uniqueness of the Euclidean least-squares minimizer for
$\tilde{X} \subseteq X$**: when $\kappa$ is strictly positive definite and $x, \tilde{x}$ are
injective with $\mathrm{range}\,\tilde{x} \subseteq \mathrm{range}\,x$, there is a unique
Euclidean least-squares minimizer for
`(rbfRectCollocationMatrix κ x xTilde, WithLp.toLp 2 f)`. -/
theorem existsUnique_rbfLeastSquaresSol_of_subset {κ : V → V → ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel κ) {x : Fin n → V} (hx : Function.Injective x)
    {xTilde : Fin m → V} (hxTilde : Function.Injective xTilde)
    (hsub : Set.range xTilde ⊆ Set.range x) (f : Fin n → ℝ) :
    ∃! cTilde : EuclideanSpace ℝ (Fin m),
      (rbfRectCollocationMatrix κ x xTilde).IsLeastSquaresSol (WithLp.toLp 2 f) cTilde :=
  existsUnique_rbfLeastSquaresSol_of_injective κ x xTilde
    (injective_mulVec_rbfRectCollocationMatrix_of_subset hκ hx hxTilde hsub) f

/-- Reduction of least-squares coefficients to interpolation coefficients when `m = n`,
`xTilde = x`, and `(rbfCollocationMatrix κ x).PosDef`. -/
theorem rbfApproxCoeffs_self_of_posDef {κ : V → V → ℝ} {x : Fin n → V}
    (hK : (rbfCollocationMatrix κ x).PosDef) (f : Fin n → ℝ) :
    rbfApproxCoeffs κ x x f = rbfInterpCoeffs κ x f := by
  rw [rbfApproxCoeffs_eq_pinv_mulVec, rbfRectCollocationMatrix_self,
    Matrix.IsUnit.pinv_eq_inv hK.isUnit, rbfInterpCoeffs_def]

/-- **Reduction of least-squares coefficients to interpolation coefficients**: when $m = n$ and
$\tilde{x} = x$ for a strictly positive-definite kernel $\kappa$ and injective nodes $x$,
`rbfApproxCoeffs κ x x f = rbfInterpCoeffs κ x f`. -/
theorem rbfApproxCoeffs_self {κ : V → V → ℝ} (hκ : Matrix.IsStrictlyPosDefKernel κ)
    {x : Fin n → V} (hx : Function.Injective x) (f : Fin n → ℝ) :
    rbfApproxCoeffs κ x x f = rbfInterpCoeffs κ x f :=
  rbfApproxCoeffs_self_of_posDef (posDef_rbfCollocationMatrix hκ hx) f

/-- **Reduction of the least-squares approximant to the kernel interpolant**: when $m = n$ and
$\tilde{x} = x$ for a strictly positive-definite kernel $\kappa$ and injective nodes $x$,
`rbfApproximant κ x x f = rbfInterpolant κ x f`. -/
theorem rbfApproximant_self {κ : V → V → ℝ} (hκ : Matrix.IsStrictlyPosDefKernel κ)
    {x : Fin n → V} (hx : Function.Injective x) (f : Fin n → ℝ) :
    rbfApproximant κ x x f = rbfInterpolant κ x f := by
  ext z
  simp only [rbfApproximant_apply, rbfInterpolant_apply, rbfApproxCoeffs_self hκ hx f]

end LeastSquaresApproximation

/-! ### 5. Benchmark Non-Vacuity Witnesses on Euclidean Domains -/

section BenchmarkWitnesses

/-- Non-vacuity witness on $\mathbb{R}^2$: for two distinct points $x_0, x_1 \in \mathbb{R}^2$,
one center $\tilde{x}_0 = x_0$, and the Matérn-$C^2$ radial kernel at $\varepsilon = 1$, both the
interpolation collocation matrix and the least-squares normal-equation matrix are strictly positive
definite, the $2 \times 1$ rectangular matrix has full column rank $1$, and unique interpolation and
least-squares solutions exist. -/
theorem exists_planar_maternC2_interpolation_and_leastSquares :
    let V := EuclideanSpace ℝ (Fin 2)
    let κ : V → V → ℝ := radialKernel (RadialBasis.maternC2Profile 1) 1
    let x : Fin 2 → V := ![0, EuclideanSpace.single 0 1]
    let xTilde : Fin 1 → V := ![0]
    (rbfCollocationMatrix κ x).PosDef ∧
      (rbfRectCollocationMatrix κ x xTilde).rank = 1 ∧
      ((rbfRectCollocationMatrix κ x xTilde)ᵀ * rbfRectCollocationMatrix κ x xTilde).PosDef ∧
      (∀ f : Fin 2 → ℝ, ∃! c : Fin 2 → ℝ, rbfCollocationMatrix κ x *ᵥ c = f) ∧
      (∀ f : Fin 2 → ℝ, ∃! cTilde : EuclideanSpace ℝ (Fin 1),
        (rbfRectCollocationMatrix κ x xTilde).IsLeastSquaresSol (WithLp.toLp 2 f) cTilde) := by
  intro V κ x xTilde
  have hκ : Matrix.IsStrictlyPosDefKernel κ :=
    isStrictlyPosDefKernel_radialKernel_maternC2 one_pos
  have hx : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 := congrArg (fun v : V ↦ v 0) hij
      simp [x] at h0
    · have h0 := congrArg (fun v : V ↦ v 0) hij
      simp [x] at h0
    · rfl
  have hxTilde : Function.Injective xTilde := fun i j _hij ↦ Fin.ext (by omega)
  have hsub : Set.range xTilde ⊆ Set.range x := by
    rintro _x ⟨k, rfl⟩
    fin_cases k
    exact ⟨0, rfl⟩
  exact ⟨posDef_rbfCollocationMatrix hκ hx,
    rank_rbfRectCollocationMatrix_of_subset hκ hx hxTilde hsub,
    posDef_transpose_mul_rbfRectCollocationMatrix_of_subset hκ hx hxTilde hsub,
    existsUnique_rbfInterpCoeffs hκ hx,
    existsUnique_rbfLeastSquaresSol_of_subset hκ hx hxTilde hsub⟩

end BenchmarkWitnesses

end Papers.arxiv_2311_04311
