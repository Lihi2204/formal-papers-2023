module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Len Bos, Alvise Sommariva, Marco Vianello,
   "A note on polynomial-free unisolvence of polyharmonic splines at random points",
   arXiv:2312.13710, https://arxiv.org/abs/2312.13710. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.RadialBasis.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Polyharmonic Spline Kernels and Interpolation Matrices

This module defines the family `Papers.arxiv_2312_13710.PolyharmonicSpline` of polyharmonic
spline radial basis functions—comprising thin-plate splines $\phi_k(r) = r^{2k} \log r$ ($k \ge 1$)
and radial powers $\psi_\nu(r) = r^\nu$ ($0 < \nu \notin \mathbb{Z}$)—together with their
interpolation matrices `interpolationMatrix` and bordered one-point extension matrices
`borderedMatrix` and determinants `borderedDet`.

## Main declarations

* `Papers.arxiv_2312_13710.PolyharmonicSpline`: inductive type indexing thin-plate splines and
  non-integer radial power splines, with `PolyharmonicSpline.eval`, `PolyharmonicSpline.order`,
  `PolyharmonicSpline.eval_zero`, `PolyharmonicSpline.continuous_eval`, and
  `PolyharmonicSpline.continuous_norm`.
* `Papers.arxiv_2312_13710.interpolationMatrix`: the $n \times n$ radial interpolation matrix
  $[\phi(\|x_i - x_j\|_2)]_{i,j}$, with `_def`, `_apply`, `_diag`, `_isSymm`, `_submatrix_fin`,
  and `isUnit_interpolationMatrix_radialPower_smul_iff`.
* `Papers.arxiv_2312_13710.borderedMatrix` and `Papers.arxiv_2312_13710.borderedDet`:
  one-point bordered $(n + 1) \times (n + 1)$ matrix and its determinant for inductive unisolvence.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2312_13710

/-- Polyharmonic spline radial basis kernels: thin-plate splines $\phi_k(r) = r^{2k} \log r$ for
$k \ge 1$, and radial powers $\psi_\nu(r) = r^\nu$ for positive non-integer $\nu$. -/
inductive PolyharmonicSpline : Type
  | tps (k : ℕ) (hk : 1 ≤ k) : PolyharmonicSpline
  | radialPower (ν : ℝ) (hν_pos : 0 < ν) (hν_not_int : ∀ m : ℤ, ν ≠ m) : PolyharmonicSpline

instance : Inhabited PolyharmonicSpline :=
  ⟨.tps 1 le_rfl⟩

/-- Univariate radial profile $\phi(r)$ of a polyharmonic spline kernel on $[0, \infty)$. -/
noncomputable def PolyharmonicSpline.eval : PolyharmonicSpline → ℝ → ℝ
  | .tps k _ => RadialBasis.tpsKernel k
  | .radialPower ν _ _ => RadialBasis.radialPowerKernel ν

/-- Conditional positive definiteness order $m$ of a polyharmonic spline: $k + 1$ for thin-plate
splines of parameter $k$, and $\lceil \nu / 2 \rceil$ for radial powers of exponent $\nu$. -/
noncomputable def PolyharmonicSpline.order : PolyharmonicSpline → ℕ
  | .tps k _ => k + 1
  | .radialPower ν _ _ => Nat.ceil (ν / 2)

@[simp, grind =]
theorem PolyharmonicSpline.eval_tps (k : ℕ) (hk : 1 ≤ k) (r : ℝ) :
    (PolyharmonicSpline.tps k hk).eval r = RadialBasis.tpsKernel k r :=
  rfl

@[simp, grind =]
theorem PolyharmonicSpline.eval_radialPower (ν : ℝ) (hν_pos : 0 < ν)
    (hν_not_int : ∀ m : ℤ, ν ≠ m) (r : ℝ) :
    (PolyharmonicSpline.radialPower ν hν_pos hν_not_int).eval r =
      RadialBasis.radialPowerKernel ν r :=
  rfl

@[simp]
theorem PolyharmonicSpline.order_tps (k : ℕ) (hk : 1 ≤ k) :
    (PolyharmonicSpline.tps k hk).order = k + 1 :=
  rfl

@[simp]
theorem PolyharmonicSpline.order_radialPower (ν : ℝ) (hν_pos : 0 < ν)
    (hν_not_int : ∀ m : ℤ, ν ≠ m) :
    (PolyharmonicSpline.radialPower ν hν_pos hν_not_int).order = Nat.ceil (ν / 2) :=
  rfl

/-- Every polyharmonic spline vanishes at the origin: $\phi(0) = 0$. -/
@[simp, grind =]
theorem PolyharmonicSpline.eval_zero (φ : PolyharmonicSpline) : φ.eval 0 = 0 := by
  rcases φ with ⟨k, hk⟩ | ⟨ν, hν_pos, _⟩
  · exact RadialBasis.tpsKernel_zero hk
  · exact RadialBasis.radialPowerKernel_zero hν_pos.ne'

/-- Global continuity of the even extension $r \mapsto \phi(|r|)$ on $\mathbb{R}$. -/
theorem PolyharmonicSpline.continuous_eval (φ : PolyharmonicSpline) :
    Continuous (fun r : ℝ ↦ φ.eval |r|) := by
  rcases φ with ⟨k, hk⟩ | ⟨ν, hν_pos, _⟩
  · exact (RadialBasis.continuous_tpsKernel hk).comp continuous_abs
  · exact RadialBasis.continuous_radialPowerKernel_abs hν_pos

/-- Global continuity of the radial translate $x \mapsto \phi(\|x - c\|_2)$ on $\mathbb{R}^d$. -/
theorem PolyharmonicSpline.continuous_norm (φ : PolyharmonicSpline) {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ φ.eval ‖x - c‖) := by
  rcases φ with ⟨k, hk⟩ | ⟨ν, hν_pos, _⟩
  · exact (RadialBasis.continuous_tpsKernel hk).comp
      (_root_.continuous_norm.comp (continuous_sub_right c))
  · exact RadialBasis.continuous_radialPowerKernel_norm hν_pos c

/-- Polyharmonic spline interpolation matrix $[\phi(\|x_i - x_j\|_2)]_{i,j}$ at centers
$x_0, \dots, x_{n-1} \in \mathbb{R}^d$. -/
noncomputable def interpolationMatrix (φ : PolyharmonicSpline) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  RadialBasis.radialMatrix φ.eval x

/-- Definitional unfolding of `interpolationMatrix`. -/
theorem interpolationMatrix_def (φ : PolyharmonicSpline) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    interpolationMatrix φ x = RadialBasis.radialMatrix φ.eval x :=
  rfl

@[simp, grind =]
theorem interpolationMatrix_apply (φ : PolyharmonicSpline) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    interpolationMatrix φ x i j = φ.eval ‖x i - x j‖ :=
  RadialBasis.radialMatrix_apply φ.eval x i j

/-- Every diagonal entry of a polyharmonic spline interpolation matrix is zero. -/
theorem interpolationMatrix_diag (φ : PolyharmonicSpline) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    interpolationMatrix φ x i i = 0 := by
  simp [interpolationMatrix_apply]

/-- Every polyharmonic spline interpolation matrix is symmetric. -/
theorem interpolationMatrix_isSymm (φ : PolyharmonicSpline) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (interpolationMatrix φ x).IsSymm :=
  RadialBasis.radialMatrix_isSymm φ.eval x

/-- Leading principal submatrices of `interpolationMatrix` correspond to prefixes of centers. -/
theorem interpolationMatrix_submatrix_fin (φ : PolyharmonicSpline) {d m n : ℕ} (hmn : m ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (interpolationMatrix φ x).submatrix (Fin.castLE hmn) (Fin.castLE hmn) =
      interpolationMatrix φ (fun i : Fin m ↦ x (Fin.castLE hmn i)) :=
  RadialBasis.radialMatrix_submatrix_fin φ.eval hmn x

/-- Scale invariance of nonsingularity for radial power interpolation matrices under positive
dilation $\varepsilon > 0$. -/
theorem isUnit_interpolationMatrix_radialPower_smul_iff {ν : ℝ} (hν_pos : 0 < ν)
    (hν_not_int : ∀ m : ℤ, ν ≠ m) {ε : ℝ} (hε : 0 < ε) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsUnit (interpolationMatrix (.radialPower ν hν_pos hν_not_int) (fun i ↦ ε • x i)) ↔
      IsUnit (interpolationMatrix (.radialPower ν hν_pos hν_not_int) x) :=
  RadialBasis.isUnit_radialMatrix_radialPower_smul_iff hε x

/-- One-point bordered interpolation matrix obtained by appending center $z \in \mathbb{R}^d$ to
$x_0, \dots, x_{n-1}$. -/
noncomputable def borderedMatrix (φ : PolyharmonicSpline) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  interpolationMatrix φ (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) x z)

/-- Definitional unfolding of `borderedMatrix`. -/
theorem borderedMatrix_def (φ : PolyharmonicSpline) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    borderedMatrix φ x z =
      interpolationMatrix φ (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) x z) :=
  rfl

@[simp, grind =]
theorem borderedMatrix_apply (φ : PolyharmonicSpline) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) (i j : Fin (n + 1)) :
    borderedMatrix φ x z i j =
      φ.eval ‖Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) x z i -
        Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) x z j‖ :=
  RadialBasis.radialMatrix_apply φ.eval _ i j

/-- Top-left $n \times n$ block of `borderedMatrix φ x z`. -/
theorem borderedMatrix_castSucc_castSucc (φ : PolyharmonicSpline) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    borderedMatrix φ x z (Fin.castSucc i) (Fin.castSucc j) = interpolationMatrix φ x i j := by
  simp [borderedMatrix_apply, interpolationMatrix_apply]

/-- Right-column entry $(i, n)$ of `borderedMatrix φ x z`. -/
theorem borderedMatrix_castSucc_last (φ : PolyharmonicSpline) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    borderedMatrix φ x z (Fin.castSucc i) (Fin.last n) = φ.eval ‖x i - z‖ := by
  simp [borderedMatrix_apply]

/-- Bottom-row entry $(n, j)$ of `borderedMatrix φ x z`. -/
theorem borderedMatrix_last_castSucc (φ : PolyharmonicSpline) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    borderedMatrix φ x z (Fin.last n) (Fin.castSucc j) = φ.eval ‖z - x j‖ := by
  simp [borderedMatrix_apply]

/-- Bottom-right diagonal entry $(n, n)$ of `borderedMatrix φ x z`. -/
theorem borderedMatrix_last_last (φ : PolyharmonicSpline) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    borderedMatrix φ x z (Fin.last n) (Fin.last n) = 0 := by
  simp [borderedMatrix_apply]

/-- Appending the last center $y_n$ to the prefix $(y_0, \dots, y_{n-1})$ recovers the full
interpolation matrix on $y_0, \dots, y_n$. -/
theorem borderedMatrix_snoc_last (φ : PolyharmonicSpline) {d n : ℕ}
    (y : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    borderedMatrix φ (Fin.init y) (y ⟨n, Nat.lt_succ_self n⟩) = interpolationMatrix φ y := by
  rw [borderedMatrix_def]
  have hsnoc :
      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) (Fin.init y)
        (y ⟨n, Nat.lt_succ_self n⟩) = y :=
    Fin.snoc_init_self y
  rw [hsnoc]

/-- Determinant $f_n(z) = \det(U_{n+1}(z))$ of the one-point bordered interpolation matrix. -/
noncomputable def borderedDet (φ : PolyharmonicSpline) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (borderedMatrix φ x z).det

/-- Definitional unfolding of `borderedDet`. -/
theorem borderedDet_def (φ : PolyharmonicSpline) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    borderedDet φ x z = (borderedMatrix φ x z).det :=
  rfl

/-- Evaluating `borderedDet` on the prefix $(y_0, \dots, y_{n-1})$ at $y_n$ yields the determinant
of the $(n + 1) \times (n + 1)$ interpolation matrix at $y_0, \dots, y_n$. -/
theorem borderedDet_snoc_last (φ : PolyharmonicSpline) {d n : ℕ}
    (y : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    borderedDet φ (Fin.init y) (y ⟨n, Nat.lt_succ_self n⟩) = (interpolationMatrix φ y).det := by
  rw [borderedDet_def, borderedMatrix_snoc_last]

end Papers.arxiv_2312_13710
