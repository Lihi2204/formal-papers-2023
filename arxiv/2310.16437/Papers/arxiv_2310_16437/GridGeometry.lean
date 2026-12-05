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

public import Papers.arxiv_2310_16437.DirectionalMetrics
public import Papers.arxiv_2310_16437.VietorisRipsZeroPH

/-!
# Orthogonal Grid Geometry and Two-Step $0$-Dimensional VR Death Spectra

This module develops the planar rotated-grid geometry, directional scaling quadratic forms,
universal dual-vector inter-row distance lower bounds, and two-level Vietoris--Rips connectivity
characterizations shared by Theorem 3.7 and Theorem A.1 of *Non-isotropic Persistent Homology:
Leveraging the Metric Dependency
of PH* (`arXiv:2310.16437v1`).

## Main declarations

- `Papers.arxiv_2310_16437.unitDir`, `Papers.arxiv_2310_16437.gridAxis1`,
  `Papers.arxiv_2310_16437.gridAxis2`, `Papers.arxiv_2310_16437.rotatedGrid`:
  planar unit directions and the rotated orthogonal $n_1 \times n_2$ grid with spacings $d_1, d_2$.
- `Papers.arxiv_2310_16437.gridDist`, `Papers.arxiv_2310_16437.scaledGridDist`:
  unscaled and directionally scaled distances on the rotated orthogonal grid.
- `Papers.arxiv_2310_16437.gridShift1`, `Papers.arxiv_2310_16437.gridShift2`:
  directional shift factors $s_1 = \sqrt{(s^2 - 1)\cos^2(\psi - \varphi) + 1}$ and
  $s_2 = \sqrt{(s^2 - 1)\sin^2(\psi - \varphi) + 1}$.
- `Papers.arxiv_2310_16437.scaledGridDist_sq`,
  `Papers.arxiv_2310_16437.norm_dirScale_interRow_ge`: exact scaled edge-length quadratic form
  and the universal dual-vector lower bound on inter-row scaled distances (clean and noisy).
- `Papers.arxiv_2310_16437.twoStepSpectrum`,
  `Papers.arxiv_2310_16437.isZeroDeathSpectrum_twoStep`,
  `Papers.arxiv_2310_16437.isZeroDeathSpectrum_gridDist`,
  `Papers.arxiv_2310_16437.NoDiagonalShortcut`,
  `Papers.arxiv_2310_16437.isZeroDeathSpectrum_scaledGridDist`:
  general two-step VR death spectrum theorem and its clean/scaled grid specializations.

## Source correspondence

- Section 3.4 & Appendix A: `rotatedGrid`,
  `gridShift1`, `gridShift2`, `isZeroDeathSpectrum_gridDist`, `isZeroDeathSpectrum_scaledGridDist`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2310_16437/CleanGridGuarantees.lean` for
the necessity of `NoDiagonalShortcut` and $s \ge 1$ in Theorem 3.7.
-/

public section

namespace Papers.arxiv_2310_16437

open scoped InnerProductSpace RealInnerProductSpace
open SimpleGraph

/-! ### Planar Grid Geometry and Directional Scaling Identities -/

section GridGeometry

/-- Planar unit direction vector $\mathbf{u}(\theta) = (\cos\theta, \sin\theta) \in \mathbb{R}^2$.
-/
@[expose] noncomputable def unitDir (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos θ, Real.sin θ]

/-- First rotated grid basis vector $e_1(\varphi) = (\cos\varphi, \sin\varphi)$. -/
@[expose] noncomputable def gridAxis1 (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos φ, Real.sin φ]

/-- Second rotated grid basis vector $e_2(\varphi) = (-\sin\varphi, \cos\varphi)$. -/
@[expose] noncomputable def gridAxis2 (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-Real.sin φ, Real.cos φ]

/-- Definitional formula for `unitDir`. -/
theorem unitDir_def (θ : ℝ) : unitDir θ = !₂[Real.cos θ, Real.sin θ] := rfl

/-- Definitional formula for `gridAxis1`. -/
theorem gridAxis1_def (φ : ℝ) : gridAxis1 φ = !₂[Real.cos φ, Real.sin φ] := rfl

/-- Definitional formula for `gridAxis2`. -/
theorem gridAxis2_def (φ : ℝ) : gridAxis2 φ = !₂[-Real.sin φ, Real.cos φ] := rfl

/-- Coordinate `0` of `unitDir θ`. -/
@[simp, grind =]
lemma unitDir_zero (θ : ℝ) : unitDir θ 0 = Real.cos θ := rfl

/-- Coordinate `1` of `unitDir θ`. -/
@[simp, grind =]
lemma unitDir_one (θ : ℝ) : unitDir θ 1 = Real.sin θ := rfl

/-- Coordinate `0` of `gridAxis1 φ`. -/
@[simp, grind =]
lemma gridAxis1_zero (φ : ℝ) : gridAxis1 φ 0 = Real.cos φ := rfl

/-- Coordinate `1` of `gridAxis1 φ`. -/
@[simp, grind =]
lemma gridAxis1_one (φ : ℝ) : gridAxis1 φ 1 = Real.sin φ := rfl

/-- Coordinate `0` of `gridAxis2 φ`. -/
@[simp, grind =]
lemma gridAxis2_zero (φ : ℝ) : gridAxis2 φ 0 = -Real.sin φ := rfl

/-- Coordinate `1` of `gridAxis2 φ`. -/
@[simp, grind =]
lemma gridAxis2_one (φ : ℝ) : gridAxis2 φ 1 = Real.cos φ := rfl

/-- `unitDir θ` has unit Euclidean norm. -/
theorem norm_unitDir (θ : ℝ) : ‖unitDir θ‖ = 1 := by
  have hsq : ‖unitDir θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [unitDir_zero, unitDir_one, Real.norm_eq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (unitDir θ)]

/-- `gridAxis1 φ` has unit Euclidean norm. -/
theorem norm_gridAxis1 (φ : ℝ) : ‖gridAxis1 φ‖ = 1 := norm_unitDir φ

/-- `gridAxis2 φ` has unit Euclidean norm. -/
theorem norm_gridAxis2 (φ : ℝ) : ‖gridAxis2 φ‖ = 1 := by
  have hsq : ‖gridAxis2 φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [gridAxis2_zero, gridAxis2_one, Real.norm_eq_abs, sq_abs, neg_sq]
    exact Real.sin_sq_add_cos_sq φ
  nlinarith [norm_nonneg (gridAxis2 φ)]

/-- `gridAxis1 φ` and `gridAxis2 φ` are orthogonal. -/
theorem inner_gridAxis1_gridAxis2 (φ : ℝ) : ⟪gridAxis1 φ, gridAxis2 φ⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [gridAxis1_zero, gridAxis1_one, gridAxis2_zero, gridAxis2_one, RCLike.inner_apply,
    conj_trivial]
  ring

/-- Inner product $\langle \mathbf{u}(\psi), e_1(\varphi) \rangle = \cos(\psi - \varphi)$. -/
theorem inner_unitDir_gridAxis1 (ψ φ : ℝ) :
    ⟪unitDir ψ, gridAxis1 φ⟫_ℝ = Real.cos (ψ - φ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
  simp only [unitDir_zero, unitDir_one, gridAxis1_zero, gridAxis1_one, RCLike.inner_apply,
    conj_trivial]
  ring

/-- Inner product $\langle \mathbf{u}(\psi), e_2(\varphi) \rangle = \sin(\psi - \varphi)$. -/
theorem inner_unitDir_gridAxis2 (ψ φ : ℝ) :
    ⟪unitDir ψ, gridAxis2 φ⟫_ℝ = Real.sin (ψ - φ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Real.sin_sub]
  simp only [unitDir_zero, unitDir_one, gridAxis2_zero, gridAxis2_one, RCLike.inner_apply,
    conj_trivial]
  ring

/-- Orthogonal $n_1 \times n_2$ grid in $\mathbb{R}^2$ rotated by $\varphi$ with spacings $d_1$
along $e_1(\varphi)$ and $d_2$ along $e_2(\varphi)$. -/
@[expose] noncomputable def rotatedGrid (n₁ n₂ : ℕ) (φ d₁ d₂ : ℝ) (p : Fin n₁ × Fin n₂) :
    EuclideanSpace ℝ (Fin 2) :=
  ((p.1.1 : ℝ) * d₁) • gridAxis1 φ + ((p.2.1 : ℝ) * d₂) • gridAxis2 φ

/-- Definitional formula for `rotatedGrid`. -/
theorem rotatedGrid_def (n₁ n₂ : ℕ) (φ d₁ d₂ : ℝ) (p : Fin n₁ × Fin n₂) :
    rotatedGrid n₁ n₂ φ d₁ d₂ p =
      ((p.1.1 : ℝ) * d₁) • gridAxis1 φ + ((p.2.1 : ℝ) * d₂) • gridAxis2 φ := rfl

/-- Difference of two grid points expressed in the rotated orthonormal frame. -/
theorem rotatedGrid_sub (n₁ n₂ : ℕ) (φ d₁ d₂ : ℝ) (p q : Fin n₁ × Fin n₂) :
    rotatedGrid n₁ n₂ φ d₁ d₂ p - rotatedGrid n₁ n₂ φ d₁ d₂ q =
      (((p.1.1 : ℝ) - (q.1.1 : ℝ)) * d₁) • gridAxis1 φ +
        (((p.2.1 : ℝ) - (q.2.1 : ℝ)) * d₂) • gridAxis2 φ := by
  rw [rotatedGrid_def, rotatedGrid_def]
  simp only [sub_mul, sub_smul]
  abel

/-- Unscaled Euclidean distance on the rotated $n_1 \times n_2$ grid. -/
@[expose] noncomputable def gridDist (n₁ n₂ : ℕ) (φ d₁ d₂ : ℝ) (p q : Fin n₁ × Fin n₂) : ℝ :=
  dist (rotatedGrid n₁ n₂ φ d₁ d₂ p) (rotatedGrid n₁ n₂ φ d₁ d₂ q)

/-- Directionally scaled distance $d_{\mathbf{u}(\psi), s}$ on the rotated $n_1 \times n_2$ grid.
-/
@[expose] noncomputable def scaledGridDist (n₁ n₂ : ℕ) (φ d₁ d₂ ψ s : ℝ)
    (p q : Fin n₁ × Fin n₂) : ℝ :=
  dirDist (unitDir ψ) s (rotatedGrid n₁ n₂ φ d₁ d₂ p) (rotatedGrid n₁ n₂ φ d₁ d₂ q)

/-- Definitional formula for `gridDist`. -/
theorem gridDist_def (n₁ n₂ : ℕ) (φ d₁ d₂ : ℝ) (p q : Fin n₁ × Fin n₂) :
    gridDist n₁ n₂ φ d₁ d₂ p q =
      dist (rotatedGrid n₁ n₂ φ d₁ d₂ p) (rotatedGrid n₁ n₂ φ d₁ d₂ q) := rfl

/-- Definitional formula for `scaledGridDist`. -/
theorem scaledGridDist_def (n₁ n₂ : ℕ) (φ d₁ d₂ ψ s : ℝ) (p q : Fin n₁ × Fin n₂) :
    scaledGridDist n₁ n₂ φ d₁ d₂ ψ s p q =
      dirDist (unitDir ψ) s (rotatedGrid n₁ n₂ φ d₁ d₂ p) (rotatedGrid n₁ n₂ φ d₁ d₂ q) := rfl

/-- Symmetry of `gridDist`. -/
theorem gridDist_symm (n₁ n₂ : ℕ) (φ d₁ d₂ : ℝ) (p q : Fin n₁ × Fin n₂) :
    gridDist n₁ n₂ φ d₁ d₂ p q = gridDist n₁ n₂ φ d₁ d₂ q p :=
  dist_comm _ _

/-- Symmetry of `scaledGridDist`. -/
theorem scaledGridDist_symm (n₁ n₂ : ℕ) (φ d₁ d₂ ψ s : ℝ) (p q : Fin n₁ × Fin n₂) :
    scaledGridDist n₁ n₂ φ d₁ d₂ ψ s p q = scaledGridDist n₁ n₂ φ d₁ d₂ ψ s q p :=
  dist_comm _ _

/-- First directional shift factor $s_1 = \sqrt{(s^2 - 1)\cos^2(\psi - \varphi) + 1}$. -/
@[expose] noncomputable def gridShift1 (s ψ φ : ℝ) : ℝ :=
  Real.sqrt ((s ^ 2 - 1) * Real.cos (ψ - φ) ^ 2 + 1)

/-- Second directional shift factor $s_2 = \sqrt{(s^2 - 1)\sin^2(\psi - \varphi) + 1}$. -/
@[expose] noncomputable def gridShift2 (s ψ φ : ℝ) : ℝ :=
  Real.sqrt ((s ^ 2 - 1) * Real.sin (ψ - φ) ^ 2 + 1)

/-- Definitional formula for `gridShift1`. -/
theorem gridShift1_def (s ψ φ : ℝ) :
    gridShift1 s ψ φ = Real.sqrt ((s ^ 2 - 1) * Real.cos (ψ - φ) ^ 2 + 1) := rfl

/-- Definitional formula for `gridShift2`. -/
theorem gridShift2_def (s ψ φ : ℝ) :
    gridShift2 s ψ φ = Real.sqrt ((s ^ 2 - 1) * Real.sin (ψ - φ) ^ 2 + 1) := rfl

private lemma shift_radicand_pos {s c : ℝ} (hs : 0 < s) (hc : c ^ 2 ≤ 1) :
    0 < (s ^ 2 - 1) * c ^ 2 + 1 := by
  have hc0 : 0 ≤ c ^ 2 := sq_nonneg c
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  rcases eq_or_lt_of_le hc0 with h0 | hpos
  · rw [← h0]; norm_num
  · nlinarith [mul_pos hs2 hpos]

/-- Positivity of $s_1$ for $s > 0$. -/
theorem gridShift1_pos {s : ℝ} (hs : 0 < s) (ψ φ : ℝ) : 0 < gridShift1 s ψ φ :=
  Real.sqrt_pos.mpr (shift_radicand_pos hs (Real.cos_sq_le_one _))

/-- Positivity of $s_2$ for $s > 0$. -/
theorem gridShift2_pos {s : ℝ} (hs : 0 < s) (ψ φ : ℝ) : 0 < gridShift2 s ψ φ :=
  Real.sqrt_pos.mpr (shift_radicand_pos hs (Real.sin_sq_le_one _))

/-- Square of $s_1$ for $s > 0$. -/
theorem gridShift1_sq {s : ℝ} (hs : 0 < s) (ψ φ : ℝ) :
    gridShift1 s ψ φ ^ 2 = (s ^ 2 - 1) * Real.cos (ψ - φ) ^ 2 + 1 :=
  Real.sq_sqrt (shift_radicand_pos hs (Real.cos_sq_le_one _)).le

/-- Square of $s_2$ for $s > 0$. -/
theorem gridShift2_sq {s : ℝ} (hs : 0 < s) (ψ φ : ℝ) :
    gridShift2 s ψ φ ^ 2 = (s ^ 2 - 1) * Real.sin (ψ - φ) ^ 2 + 1 :=
  Real.sq_sqrt (shift_radicand_pos hs (Real.sin_sq_le_one _)).le

/-- Bounds $1 \le s_1 \le s$ when $1 \le s$. -/
theorem gridShift1_bounds {s : ℝ} (hs : 1 ≤ s) (ψ φ : ℝ) :
    1 ≤ gridShift1 s ψ φ ∧ gridShift1 s ψ φ ≤ s := by
  have hs0 : 0 < s := by linarith
  have hsq := gridShift1_sq hs0 ψ φ
  have hpos := gridShift1_pos hs0 ψ φ
  have hs2 : 0 ≤ s ^ 2 - 1 := by nlinarith
  have hc0 : 0 ≤ Real.cos (ψ - φ) ^ 2 := sq_nonneg _
  have hc1 : Real.cos (ψ - φ) ^ 2 ≤ 1 := Real.cos_sq_le_one _
  constructor <;> nlinarith

/-- Bounds $1 \le s_2 \le s$ when $1 \le s$. -/
theorem gridShift2_bounds {s : ℝ} (hs : 1 ≤ s) (ψ φ : ℝ) :
    1 ≤ gridShift2 s ψ φ ∧ gridShift2 s ψ φ ≤ s := by
  have hs0 : 0 < s := by linarith
  have hsq := gridShift2_sq hs0 ψ φ
  have hpos := gridShift2_pos hs0 ψ φ
  have hs2 : 0 ≤ s ^ 2 - 1 := by nlinarith
  have hc0 : 0 ≤ Real.sin (ψ - φ) ^ 2 := sq_nonneg _
  have hc1 : Real.sin (ψ - φ) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  constructor <;> nlinarith

/-- At aligned probing ($\psi = \varphi$) with $0 \le s$, $s_1 = s$ and $s_2 = 1$. -/
theorem gridShift_aligned {s : ℝ} (hs : 0 ≤ s) (φ : ℝ) :
    gridShift1 s φ φ = s ∧ gridShift2 s φ φ = 1 := by
  constructor
  · rw [gridShift1_def]; simp [Real.sqrt_sq hs]
  · rw [gridShift2_def]; simp

/-- At orthogonal probing ($\psi = \varphi + \pi/2$) with $0 \le s$, $s_1 = 1$ and $s_2 = s$. -/
theorem gridShift_ortho {s : ℝ} (hs : 0 ≤ s) (φ : ℝ) :
    gridShift1 s (φ + Real.pi / 2) φ = 1 ∧ gridShift2 s (φ + Real.pi / 2) φ = s := by
  have hsub : φ + Real.pi / 2 - φ = Real.pi / 2 := by ring
  constructor
  · rw [gridShift1_def, hsub, Real.cos_pi_div_two]; simp
  · rw [gridShift2_def, hsub, Real.sin_pi_div_two]; simp [Real.sqrt_sq hs]

/-- Exact squared Euclidean distance between two rotated grid points. -/
theorem gridDist_sq (n₁ n₂ : ℕ) (φ d₁ d₂ : ℝ) (p q : Fin n₁ × Fin n₂) :
    gridDist n₁ n₂ φ d₁ d₂ p q ^ 2 =
      ((p.1.1 : ℝ) - (q.1.1 : ℝ)) ^ 2 * d₁ ^ 2 +
        ((p.2.1 : ℝ) - (q.2.1 : ℝ)) ^ 2 * d₂ ^ 2 := by
  rw [gridDist_def, dist_eq_norm, rotatedGrid_sub, ← real_inner_self_eq_norm_sq]
  rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
    inner_smul_right]
  have h11 : ⟪gridAxis1 φ, gridAxis1 φ⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_gridAxis1, one_pow]
  have h22 : ⟪gridAxis2 φ, gridAxis2 φ⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_gridAxis2, one_pow]
  have h12 : ⟪gridAxis1 φ, gridAxis2 φ⟫_ℝ = 0 := inner_gridAxis1_gridAxis2 φ
  have h21 : ⟪gridAxis2 φ, gridAxis1 φ⟫_ℝ = 0 := by rw [real_inner_comm, h12]
  simp only [conj_trivial, h11, h22, h12, h21]
  ring

/-- Exact unscaled distance between horizontal grid neighbors. -/
theorem gridDist_horiz_eq {n₁ n₂ : ℕ} {φ d₁ d₂ : ℝ} (hd₁ : 0 < d₁)
    (i : Fin n₁) (hi : i.1 + 1 < n₁) (j : Fin n₂) :
    gridDist n₁ n₂ φ d₁ d₂ (i, j) (⟨i.1 + 1, hi⟩, j) = d₁ := by
  have hsq := gridDist_sq n₁ n₂ φ d₁ d₂ (i, j) (⟨i.1 + 1, hi⟩, j)
  have hcast : ((i.1 : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) = -1 := by push_cast; ring
  have heq : gridDist n₁ n₂ φ d₁ d₂ (i, j) (⟨i.1 + 1, hi⟩, j) ^ 2 = d₁ ^ 2 := by
    rw [hsq]; dsimp only; rw [hcast]; ring
  have hnn : 0 ≤ gridDist n₁ n₂ φ d₁ d₂ (i, j) (⟨i.1 + 1, hi⟩, j) := dist_nonneg
  nlinarith

/-- Exact unscaled distance between vertical grid neighbors. -/
theorem gridDist_vert_eq {n₁ n₂ : ℕ} {φ d₁ d₂ : ℝ} (hd₂ : 0 < d₂)
    (i : Fin n₁) (j : Fin n₂) (hj : j.1 + 1 < n₂) :
    gridDist n₁ n₂ φ d₁ d₂ (i, j) (i, ⟨j.1 + 1, hj⟩) = d₂ := by
  have hsq := gridDist_sq n₁ n₂ φ d₁ d₂ (i, j) (i, ⟨j.1 + 1, hj⟩)
  have hcast : ((j.1 : ℝ) - ((j.1 + 1 : ℕ) : ℝ)) = -1 := by push_cast; ring
  have heq : gridDist n₁ n₂ φ d₁ d₂ (i, j) (i, ⟨j.1 + 1, hj⟩) ^ 2 = d₂ ^ 2 := by
    rw [hsq]; dsimp only; rw [hcast]; ring
  have hnn : 0 ≤ gridDist n₁ n₂ φ d₁ d₂ (i, j) (i, ⟨j.1 + 1, hj⟩) := dist_nonneg
  nlinarith

/-- Every pair of distinct grid points has unscaled Euclidean distance at least $d_1$
(when $0 < d_1 \le d_2$). -/
theorem gridDist_distinct_ge {n₁ n₂ : ℕ} {φ d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂)
    {p q : Fin n₁ × Fin n₂} (hne : p ≠ q) :
    d₁ ≤ gridDist n₁ n₂ φ d₁ d₂ p q := by
  have hsq := gridDist_sq n₁ n₂ φ d₁ d₂ p q
  have hcases : (1 : ℝ) ≤ ((p.1.1 : ℝ) - (q.1.1 : ℝ)) ^ 2 ∨
      (1 : ℝ) ≤ ((p.2.1 : ℝ) - (q.2.1 : ℝ)) ^ 2 := by
    have h12 : p.1.1 ≠ q.1.1 ∨ p.2.1 ≠ q.2.1 := by
      by_contra hall; push Not at hall
      exact hne (Prod.ext (Fin.ext hall.1) (Fin.ext hall.2))
    rcases h12 with h | h
    · left
      rcases (by omega : p.1.1 + 1 ≤ q.1.1 ∨ q.1.1 + 1 ≤ p.1.1) with h' | h'
      · have : (p.1.1 : ℝ) + 1 ≤ (q.1.1 : ℝ) := by exact_mod_cast h'
        nlinarith
      · have : (q.1.1 : ℝ) + 1 ≤ (p.1.1 : ℝ) := by exact_mod_cast h'
        nlinarith
    · right
      rcases (by omega : p.2.1 + 1 ≤ q.2.1 ∨ q.2.1 + 1 ≤ p.2.1) with h' | h'
      · have : (p.2.1 : ℝ) + 1 ≤ (q.2.1 : ℝ) := by exact_mod_cast h'
        nlinarith
      · have : (q.2.1 : ℝ) + 1 ≤ (p.2.1 : ℝ) := by exact_mod_cast h'
        nlinarith
  have hge_sq : d₁ ^ 2 ≤ gridDist n₁ n₂ φ d₁ d₂ p q ^ 2 := by
    rw [hsq]
    rcases hcases with h1 | h2
    · nlinarith [sq_nonneg (((p.2.1 : ℝ) - (q.2.1 : ℝ)) * d₂), sq_pos_of_pos hd₁]
    · nlinarith [sq_nonneg (((p.1.1 : ℝ) - (q.1.1 : ℝ)) * d₁)]
  have hnn : 0 ≤ gridDist n₁ n₂ φ d₁ d₂ p q := dist_nonneg
  nlinarith

/-- Every pair of grid points in distinct rows has unscaled Euclidean distance at least $d_2$. -/
theorem gridDist_interRow_ge {n₁ n₂ : ℕ} {φ d₁ d₂ : ℝ} (hd₂ : 0 < d₂)
    {p q : Fin n₁ × Fin n₂} (hrow : p.2 ≠ q.2) :
    d₂ ≤ gridDist n₁ n₂ φ d₁ d₂ p q := by
  have hsq := gridDist_sq n₁ n₂ φ d₁ d₂ p q
  have hne : p.2.1 ≠ q.2.1 := fun h ↦ hrow (Fin.ext h)
  have hsq2 : (1 : ℝ) ≤ ((p.2.1 : ℝ) - (q.2.1 : ℝ)) ^ 2 := by
    rcases (by omega : p.2.1 + 1 ≤ q.2.1 ∨ q.2.1 + 1 ≤ p.2.1) with h' | h'
    · have : (p.2.1 : ℝ) + 1 ≤ (q.2.1 : ℝ) := by exact_mod_cast h'
      nlinarith
    · have : (q.2.1 : ℝ) + 1 ≤ (p.2.1 : ℝ) := by exact_mod_cast h'
      nlinarith
  have hge_sq : d₂ ^ 2 ≤ gridDist n₁ n₂ φ d₁ d₂ p q ^ 2 := by
    rw [hsq]
    nlinarith [sq_nonneg (((p.1.1 : ℝ) - (q.1.1 : ℝ)) * d₁)]
  have hnn : 0 ≤ gridDist n₁ n₂ φ d₁ d₂ p q := dist_nonneg
  nlinarith

/-- Exact squared directionally scaled distance between two rotated grid points, expanded as the
quadratic form in $(\Delta i, \Delta j)$. -/
theorem scaledGridDist_sq (n₁ n₂ : ℕ) (φ d₁ d₂ ψ : ℝ) {s : ℝ} (hs : 0 < s)
    (p q : Fin n₁ × Fin n₂) :
    scaledGridDist n₁ n₂ φ d₁ d₂ ψ s p q ^ 2 =
      ((p.1.1 : ℝ) - (q.1.1 : ℝ)) ^ 2 * (gridShift1 s ψ φ * d₁) ^ 2 +
        ((p.2.1 : ℝ) - (q.2.1 : ℝ)) ^ 2 * (gridShift2 s ψ φ * d₂) ^ 2 +
        2 * ((p.1.1 : ℝ) - (q.1.1 : ℝ)) * ((p.2.1 : ℝ) - (q.2.1 : ℝ)) *
          ((s ^ 2 - 1) * d₁ * d₂ * Real.cos (ψ - φ) * Real.sin (ψ - φ)) := by
  rw [scaledGridDist_def, dirDist_eq_norm_sub, norm_dirScale_sq (norm_unitDir ψ)]
  have hnorm : ‖rotatedGrid n₁ n₂ φ d₁ d₂ p - rotatedGrid n₁ n₂ φ d₁ d₂ q‖ ^ 2 =
      ((p.1.1 : ℝ) - (q.1.1 : ℝ)) ^ 2 * d₁ ^ 2 +
        ((p.2.1 : ℝ) - (q.2.1 : ℝ)) ^ 2 * d₂ ^ 2 := by
    rw [← dist_eq_norm]
    exact gridDist_sq n₁ n₂ φ d₁ d₂ p q
  have hinner : ⟪unitDir ψ, rotatedGrid n₁ n₂ φ d₁ d₂ p - rotatedGrid n₁ n₂ φ d₁ d₂ q⟫_ℝ =
      ((p.1.1 : ℝ) - (q.1.1 : ℝ)) * d₁ * Real.cos (ψ - φ) +
        ((p.2.1 : ℝ) - (q.2.1 : ℝ)) * d₂ * Real.sin (ψ - φ) := by
    rw [rotatedGrid_sub, inner_add_right, inner_smul_right, inner_smul_right,
      inner_unitDir_gridAxis1, inner_unitDir_gridAxis2]
  rw [hnorm, hinner, mul_pow, mul_pow, gridShift1_sq hs ψ φ, gridShift2_sq hs ψ φ]
  ring

/-- Exact scaled distance between horizontal grid neighbors: equals $s_1 d_1$. -/
theorem scaledGridDist_horiz_eq {n₁ n₂ : ℕ} {φ d₁ d₂ ψ s : ℝ} (hd₁ : 0 < d₁) (hs : 0 < s)
    (i : Fin n₁) (hi : i.1 + 1 < n₁) (j : Fin n₂) :
    scaledGridDist n₁ n₂ φ d₁ d₂ ψ s (i, j) (⟨i.1 + 1, hi⟩, j) = gridShift1 s ψ φ * d₁ := by
  have hsq := scaledGridDist_sq n₁ n₂ φ d₁ d₂ ψ hs (i, j) (⟨i.1 + 1, hi⟩, j)
  have hcast : ((i.1 : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) = -1 := by push_cast; ring
  have heq : scaledGridDist n₁ n₂ φ d₁ d₂ ψ s (i, j) (⟨i.1 + 1, hi⟩, j) ^ 2 =
      (gridShift1 s ψ φ * d₁) ^ 2 := by
    rw [hsq]; dsimp only; rw [hcast]; ring
  have hnn : 0 ≤ scaledGridDist n₁ n₂ φ d₁ d₂ ψ s (i, j) (⟨i.1 + 1, hi⟩, j) := dist_nonneg
  have hrhs : 0 ≤ gridShift1 s ψ φ * d₁ := mul_nonneg (gridShift1_pos hs ψ φ).le hd₁.le
  nlinarith

/-- Exact scaled distance between vertical grid neighbors: equals $s_2 d_2$. -/
theorem scaledGridDist_vert_eq {n₁ n₂ : ℕ} {φ d₁ d₂ ψ s : ℝ} (hd₂ : 0 < d₂) (hs : 0 < s)
    (i : Fin n₁) (j : Fin n₂) (hj : j.1 + 1 < n₂) :
    scaledGridDist n₁ n₂ φ d₁ d₂ ψ s (i, j) (i, ⟨j.1 + 1, hj⟩) = gridShift2 s ψ φ * d₂ := by
  have hsq := scaledGridDist_sq n₁ n₂ φ d₁ d₂ ψ hs (i, j) (i, ⟨j.1 + 1, hj⟩)
  have hcast : ((j.1 : ℝ) - ((j.1 + 1 : ℕ) : ℝ)) = -1 := by push_cast; ring
  have heq : scaledGridDist n₁ n₂ φ d₁ d₂ ψ s (i, j) (i, ⟨j.1 + 1, hj⟩) ^ 2 =
      (gridShift2 s ψ φ * d₂) ^ 2 := by
    rw [hsq]; dsimp only; rw [hcast]; ring
  have hnn : 0 ≤ scaledGridDist n₁ n₂ φ d₁ d₂ ψ s (i, j) (i, ⟨j.1 + 1, hj⟩) := dist_nonneg
  have hrhs : 0 ≤ gridShift2 s ψ φ * d₂ := mul_nonneg (gridShift2_pos hs ψ φ).le hd₂.le
  nlinarith

/-- Every pair of distinct grid points in the same row has scaled distance at least $s_1 d_1$. -/
theorem scaledGridDist_sameRow_distinct_ge {n₁ n₂ : ℕ} {φ d₁ d₂ ψ s : ℝ}
    (hd₁ : 0 < d₁) (hs : 0 < s) {p q : Fin n₁ × Fin n₂} (hne : p ≠ q) (hrow : p.2 = q.2) :
    gridShift1 s ψ φ * d₁ ≤ scaledGridDist n₁ n₂ φ d₁ d₂ ψ s p q := by
  have hne1 : p.1.1 ≠ q.1.1 := fun h ↦ hne (Prod.ext (Fin.ext h) hrow)
  have hsq1 : (1 : ℝ) ≤ ((p.1.1 : ℝ) - (q.1.1 : ℝ)) ^ 2 := by
    rcases (by omega : p.1.1 + 1 ≤ q.1.1 ∨ q.1.1 + 1 ≤ p.1.1) with h' | h'
    · have : (p.1.1 : ℝ) + 1 ≤ (q.1.1 : ℝ) := by exact_mod_cast h'
      nlinarith
    · have : (q.1.1 : ℝ) + 1 ≤ (p.1.1 : ℝ) := by exact_mod_cast h'
      nlinarith
  have hsq := scaledGridDist_sq n₁ n₂ φ d₁ d₂ ψ hs p q
  rw [hrow, sub_self] at hsq
  have hge_sq : (gridShift1 s ψ φ * d₁) ^ 2 ≤ scaledGridDist n₁ n₂ φ d₁ d₂ ψ s p q ^ 2 := by
    rw [hsq]
    nlinarith [sq_nonneg (gridShift1 s ψ φ * d₁)]
  have hnn : 0 ≤ scaledGridDist n₁ n₂ φ d₁ d₂ ψ s p q := dist_nonneg
  have hlhs : 0 ≤ gridShift1 s ψ φ * d₁ := mul_nonneg (gridShift1_pos hs ψ φ).le hd₁.le
  nlinarith

/-- Norm of the dual normal vector $S_{\mathbf{u}(\psi), s^{-1}}(e_2(\varphi))$: equals
$s_1 / s$ for every $s > 0$. -/
theorem norm_dirScale_inv_gridAxis2 (ψ φ : ℝ) {s : ℝ} (hs : 0 < s) :
    ‖dirScale (unitDir ψ) s⁻¹ (gridAxis2 φ)‖ = gridShift1 s ψ φ / s := by
  have hsq : ‖dirScale (unitDir ψ) s⁻¹ (gridAxis2 φ)‖ ^ 2 = (gridShift1 s ψ φ / s) ^ 2 := by
    rw [norm_dirScale_sq (norm_unitDir ψ), norm_gridAxis2, inner_unitDir_gridAxis2, div_pow,
      gridShift1_sq hs ψ φ]
    have hpyth := Real.sin_sq_add_cos_sq (ψ - φ)
    field_simp [hs.ne']
    nlinarith
  have hrhs : 0 ≤ gridShift1 s ψ φ / s := div_nonneg (gridShift1_pos hs ψ φ).le hs.le
  nlinarith [norm_nonneg (dirScale (unitDir ψ) s⁻¹ (gridAxis2 φ))]

/-- **Universal dual-vector lower bound for inter-row pairs (clean and noisy)**: for any grid points
$p, q$ in distinct rows ($p.2 \ne q.2$), any perturbation vector $w \in \mathbb{R}^2$, and any
$s > 0$,
$$\frac{s}{s_1} (d_2 - \|w\|) \le \|S_{\mathbf{u}(\psi), s}(P(p) - P(q) + w)\|.$$ -/
theorem norm_dirScale_interRow_ge {n₁ n₂ : ℕ} {φ d₁ d₂ ψ s : ℝ} (hd₂ : 0 < d₂) (hs : 0 < s)
    {p q : Fin n₁ × Fin n₂} (hrow : p.2 ≠ q.2) (w : EuclideanSpace ℝ (Fin 2)) :
    (s / gridShift1 s ψ φ) * (d₂ - ‖w‖) ≤
      ‖dirScale (unitDir ψ) s (rotatedGrid n₁ n₂ φ d₁ d₂ p - rotatedGrid n₁ n₂ φ d₁ d₂ q + w)‖ := by
  let v := rotatedGrid n₁ n₂ φ d₁ d₂ p - rotatedGrid n₁ n₂ φ d₁ d₂ q + w
  have hinner_eq :
      ⟪dirScale (unitDir ψ) s v, dirScale (unitDir ψ) s⁻¹ (gridAxis2 φ)⟫_ℝ =
        ⟪v, gridAxis2 φ⟫_ℝ := by
    rw [real_inner_dirScale_left, dirScale_comp_dirScale (norm_unitDir ψ), mul_inv_cancel₀ hs.ne']
    simp [dirScale_apply]
  have hinner_v : ⟪v, gridAxis2 φ⟫_ℝ =
      ((p.2.1 : ℝ) - (q.2.1 : ℝ)) * d₂ + ⟪w, gridAxis2 φ⟫_ℝ := by
    dsimp only [v]
    rw [inner_add_left, rotatedGrid_sub, inner_add_left, inner_smul_left, inner_smul_left,
      inner_gridAxis1_gridAxis2, real_inner_self_eq_norm_sq, norm_gridAxis2]
    simp only [conj_trivial, one_pow, mul_zero, zero_add, mul_one]
  have hdiff_ge_one : (1 : ℝ) ≤ |(p.2.1 : ℝ) - (q.2.1 : ℝ)| := by
    have hne : p.2.1 ≠ q.2.1 := fun h ↦ hrow (Fin.ext h)
    have hcases : p.2.1 + 1 ≤ q.2.1 ∨ q.2.1 + 1 ≤ p.2.1 := by omega
    rcases hcases with h | h
    · have h' : (p.2.1 : ℝ) + 1 ≤ (q.2.1 : ℝ) := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
    · have h' : (q.2.1 : ℝ) + 1 ≤ (p.2.1 : ℝ) := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith
  have hw_le : |⟪w, gridAxis2 φ⟫_ℝ| ≤ ‖w‖ := by
    have h := abs_real_inner_le_norm w (gridAxis2 φ)
    rwa [norm_gridAxis2, mul_one] at h
  have hlower : d₂ - ‖w‖ ≤ |⟪v, gridAxis2 φ⟫_ℝ| := by
    rw [hinner_v]
    have h1 : d₂ ≤ |((p.2.1 : ℝ) - (q.2.1 : ℝ)) * d₂| := by
      rw [abs_mul, abs_of_pos hd₂]
      nlinarith
    have h2 : |((p.2.1 : ℝ) - (q.2.1 : ℝ)) * d₂| - |⟪w, gridAxis2 φ⟫_ℝ| ≤
        |((p.2.1 : ℝ) - (q.2.1 : ℝ)) * d₂ + ⟪w, gridAxis2 φ⟫_ℝ| := by
      have htri := abs_sub_abs_le_abs_sub (((p.2.1 : ℝ) - (q.2.1 : ℝ)) * d₂) (-⟪w, gridAxis2 φ⟫_ℝ)
      simpa [sub_neg_eq_add, abs_neg] using htri
    linarith
  have hcs := abs_real_inner_le_norm (dirScale (unitDir ψ) s v)
    (dirScale (unitDir ψ) s⁻¹ (gridAxis2 φ))
  rw [hinner_eq, norm_dirScale_inv_gridAxis2 ψ φ hs] at hcs
  have hs1_pos : 0 < gridShift1 s ψ φ := gridShift1_pos hs ψ φ
  have hcomb : d₂ - ‖w‖ ≤ ‖dirScale (unitDir ψ) s v‖ * (gridShift1 s ψ φ / s) :=
    hlower.trans hcs
  calc (s / gridShift1 s ψ φ) * (d₂ - ‖w‖)
      ≤ (s / gridShift1 s ψ φ) * (‖dirScale (unitDir ψ) s v‖ * (gridShift1 s ψ φ / s)) :=
        mul_le_mul_of_nonneg_left hcomb (div_nonneg hs.le hs1_pos.le)
    _ = ‖dirScale (unitDir ψ) s v‖ := by field_simp [hs.ne', hs1_pos.ne']

/-- Specializing `norm_dirScale_interRow_ge` to $w = 0$: every inter-row scaled distance in the
clean grid satisfies $(s / s_1) d_2 \le d_{\mathbf{u}(\psi), s}(P(p), P(q))$. -/
theorem scaledGridDist_interRow_ge {n₁ n₂ : ℕ} {φ d₁ d₂ ψ s : ℝ} (hd₂ : 0 < d₂) (hs : 0 < s)
    {p q : Fin n₁ × Fin n₂} (hrow : p.2 ≠ q.2) :
    (s / gridShift1 s ψ φ) * d₂ ≤ scaledGridDist n₁ n₂ φ d₁ d₂ ψ s p q := by
  have h := norm_dirScale_interRow_ge (n₁ := n₁) (n₂ := n₂) (φ := φ) (d₁ := d₁) (ψ := ψ)
    hd₂ hs hrow 0
  simpa [scaledGridDist_def, dirDist_eq_norm_sub] using h

/-- Every pair of distinct grid points has scaled distance at least $s_1 d_1$ when
$0 < d_1 < d_2$ and $1 \le s \le d_2 / d_1$. -/
theorem scaledGridDist_distinct_ge {n₁ n₂ : ℕ} {φ d₁ d₂ ψ s : ℝ}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) (hs1 : 1 ≤ s) (hs : s ≤ d₂ / d₁)
    {p q : Fin n₁ × Fin n₂} (hne : p ≠ q) :
    gridShift1 s ψ φ * d₁ ≤ scaledGridDist n₁ n₂ φ d₁ d₂ ψ s p q := by
  have hs0 : 0 < s := by linarith
  have hd₂ : 0 < d₂ := hd₁.trans hd₁₂
  by_cases hrow : p.2 = q.2
  · exact scaledGridDist_sameRow_distinct_ge hd₁ hs0 hne hrow
  · have hinter := scaledGridDist_interRow_ge (n₁ := n₁) (n₂ := n₂) (φ := φ) (d₁ := d₁)
      (ψ := ψ) hd₂ hs0 hrow
    have h1 := (gridShift1_bounds hs1 ψ φ).2
    have hs1_pos : 0 < gridShift1 s ψ φ := gridShift1_pos hs0 ψ φ
    have hsd : s * d₁ ≤ d₂ := (le_div_iff₀ hd₁).mp hs
    have hge : gridShift1 s ψ φ * d₁ ≤ (s / gridShift1 s ψ φ) * d₂ := by
      have hdiv : 1 ≤ s / gridShift1 s ψ φ := (one_le_div hs1_pos).mpr h1
      calc gridShift1 s ψ φ * d₁ ≤ s * d₁ := mul_le_mul_of_nonneg_right h1 hd₁.le
        _ ≤ d₂ := hsd
        _ = 1 * d₂ := (one_mul d₂).symm
        _ ≤ (s / gridShift1 s ψ φ) * d₂ := mul_le_mul_of_nonneg_right hdiv hd₂.le
    exact hge.trans hinter

end GridGeometry

/-! ### Two-Level Grid Connectivity and $0$-Dimensional VR Death Spectra -/

section GridDeathSpectrum

/-- Index partition identity on an $n_1 \times n_2$ grid:
$(n_1 - 1)n_2 + (n_2 - 1) = |(\mathrm{Fin}\, n_1 \times \mathrm{Fin}\, n_2)| - 1$. -/
theorem grid_index_split {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) :
    (n₁ - 1) * n₂ + (n₂ - 1) = Fintype.card (Fin n₁ × Fin n₂) - 1 := by
  have hcard : Fintype.card (Fin n₁ × Fin n₂) = n₁ * n₂ := by simp
  rw [hcard]
  have hmul : (n₁ - 1) * n₂ + n₂ = n₁ * n₂ := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left n₂ (by omega))]
  omega

/-- Canonical two-step nondecreasing death spectrum on an $n_1 \times n_2$ grid:
$(n_1 - 1)n_2$ entries equal to $a$, followed by $n_2 - 1$ entries equal to $b$. -/
@[expose] def twoStepSpectrum (n₁ n₂ : ℕ) (a b : ℝ) :
    Fin (Fintype.card (Fin n₁ × Fin n₂) - 1) → ℝ :=
  fun i ↦ if i.1 < (n₁ - 1) * n₂ then a else b

/-- Definitional formula for `twoStepSpectrum`. -/
theorem twoStepSpectrum_def (n₁ n₂ : ℕ) (a b : ℝ) (i : Fin (Fintype.card (Fin n₁ × Fin n₂) - 1)) :
    twoStepSpectrum n₁ n₂ a b i = if i.1 < (n₁ - 1) * n₂ then a else b := rfl

/-- `twoStepSpectrum n₁ n₂ a b` is monotone whenever $a \le b$. -/
theorem monotone_twoStepSpectrum (n₁ n₂ : ℕ) {a b : ℝ} (hab : a ≤ b) :
    Monotone (twoStepSpectrum n₁ n₂ a b) := by
  intro i j hij
  rw [twoStepSpectrum_def, twoStepSpectrum_def]
  by_cases hi : i.1 < (n₁ - 1) * n₂ <;> by_cases hj : j.1 < (n₁ - 1) * n₂
  · simp [hi, hj]
  · simp [hi, hj, hab]
  · exfalso; exact hi (lt_of_le_of_lt hij hj)
  · simp [hi, hj]

/-- Horizontal step connectivity: if every horizontal neighbor has distance $\le r$, then any two
points in the same row are reachable in `vrThresholdGraph d r`. -/
theorem vrThresholdGraph_sameRow_reachable {n₁ n₂ : ℕ}
    {d : (Fin n₁ × Fin n₂) → (Fin n₁ × Fin n₂) → ℝ} (hd_symm : ∀ p q, d p q = d q p) {r : ℝ}
    (hhoriz : ∀ (i : Fin n₁) (hi : i.1 + 1 < n₁) (j : Fin n₂),
      d (i, j) (⟨i.1 + 1, hi⟩, j) ≤ r)
    {p q : Fin n₁ × Fin n₂} (hrow : p.2 = q.2) :
    (vrThresholdGraph d r).Reachable p q := by
  rcases p with ⟨⟨i₁, hi₁⟩, j₁⟩
  rcases q with ⟨⟨i₂, hi₂⟩, j₂⟩
  dsimp only at hrow
  subst hrow
  have hstep : ∀ (a b : ℕ) (ha : a < n₁) (hb : b < n₁), a ≤ b →
      (vrThresholdGraph d r).Reachable (⟨a, ha⟩, j₁) (⟨b, hb⟩, j₁) := by
    intro a b ha hb hab
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · have ih' := ih (by omega) (by omega)
        have hlt_n : b + 1 < n₁ := hb
        have hle := hhoriz ⟨b, by omega⟩ hlt_n j₁
        have hadj : (vrThresholdGraph d r).Adj (⟨b, by omega⟩, j₁) (⟨b + 1, hb⟩, j₁) := by
          refine ⟨?_, hle, hd_symm _ _ ▸ hle⟩
          intro h
          have := congrArg (fun x : Fin n₁ × Fin n₂ ↦ x.1.1) h
          dsimp only at this
          omega
        exact ih'.trans hadj.reachable
  rcases le_total i₁ i₂ with h | h
  · exact hstep i₁ i₂ hi₁ hi₂ h
  · exact (hstep i₂ i₁ hi₂ hi₁ h).symm

/-- If every horizontal neighbor has distance $\le r$ and no inter-row pair has distance $\le r$,
then $\beta_0(\mathrm{VR}_r) = n_2$. -/
theorem vrBettiZero_eq_rows {n₁ n₂ : ℕ} (hn₁ : 0 < n₁)
    {d : (Fin n₁ × Fin n₂) → (Fin n₁ × Fin n₂) → ℝ} (hd_symm : ∀ p q, d p q = d q p) {r : ℝ}
    (hhoriz : ∀ (i : Fin n₁) (hi : i.1 + 1 < n₁) (j : Fin n₂),
      d (i, j) (⟨i.1 + 1, hi⟩, j) ≤ r)
    (hinter : ∀ p q : Fin n₁ × Fin n₂, p.2 ≠ q.2 → r < d p q) :
    vrBettiZero d r = n₂ := by
  have hreach : ∀ p q : Fin n₁ × Fin n₂, (vrThresholdGraph d r).Reachable p q ↔ p.2 = q.2 := by
    intro p q
    constructor
    · rintro ⟨w⟩
      induction w with
      | nil => rfl
      | @cons u v _ huv _ ih =>
        have huv_row : u.2 = v.2 := by
          by_contra hne
          linarith [hinter u v hne, huv.2.1]
        exact huv_row.trans ih
    · exact vrThresholdGraph_sameRow_reachable hd_symm hhoriz
  rw [vrBettiZero_def]
  let f : Fin n₂ → (vrThresholdGraph d r).ConnectedComponent :=
    fun j ↦ (vrThresholdGraph d r).connectedComponentMk (⟨0, hn₁⟩, j)
  have hbij : Function.Bijective f := by
    constructor
    · intro j₁ j₂ hj
      exact (hreach _ _).mp (ConnectedComponent.eq.mp hj)
    · intro c
      obtain ⟨p, rfl⟩ := c.exists_rep
      exact ⟨p.2, ConnectedComponent.eq.mpr ((hreach _ _).mpr rfl)⟩
  calc Nat.card (vrThresholdGraph d r).ConnectedComponent
      = Nat.card (Fin n₂) := Nat.card_congr (Equiv.ofBijective f hbij).symm
    _ = n₂ := by simp

/-- If every horizontal neighbor has distance $\le r$ and adjacent rows are joined by an edge of
distance $\le r$, then $\beta_0(\mathrm{VR}_r) = 1$ (provided $n_1, n_2 > 0$). -/
theorem vrBettiZero_eq_one_of_grid_adj {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {d : (Fin n₁ × Fin n₂) → (Fin n₁ × Fin n₂) → ℝ} (hd_symm : ∀ p q, d p q = d q p) {r : ℝ}
    (hhoriz : ∀ (i : Fin n₁) (hi : i.1 + 1 < n₁) (j : Fin n₂),
      d (i, j) (⟨i.1 + 1, hi⟩, j) ≤ r)
    (hvert : ∀ (j : Fin n₂) (hj : j.1 + 1 < n₂),
      ∃ i₁ i₂ : Fin n₁, d (i₁, j) (i₂, ⟨j.1 + 1, hj⟩) ≤ r) :
    vrBettiZero d r = 1 := by
  have hall : ∀ p q : Fin n₁ × Fin n₂, (vrThresholdGraph d r).Reachable p q := by
    have hrow_step : ∀ (a b : ℕ) (ha : a < n₂) (hb : b < n₂), a ≤ b →
        (vrThresholdGraph d r).Reachable (⟨0, hn₁⟩, ⟨a, ha⟩) (⟨0, hn₁⟩, ⟨b, hb⟩) := by
      intro a b ha hb hab
      induction b with
      | zero =>
        have : a = 0 := by omega
        subst this; rfl
      | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · rfl
        · have ih' := ih (by omega) (by omega)
          obtain ⟨i₁, i₂, hle⟩ := hvert ⟨b, by omega⟩ hb
          have h1 := vrThresholdGraph_sameRow_reachable hd_symm hhoriz
            (p := (⟨0, hn₁⟩, ⟨b, by omega⟩)) (q := (i₁, ⟨b, by omega⟩)) rfl
          have hadj : (vrThresholdGraph d r).Adj (i₁, ⟨b, by omega⟩) (i₂, ⟨b + 1, hb⟩) := by
            refine ⟨?_, hle, hd_symm _ _ ▸ hle⟩
            intro h
            have := congrArg (fun x : Fin n₁ × Fin n₂ ↦ x.2.1) h
            dsimp only at this
            omega
          have h2 := vrThresholdGraph_sameRow_reachable hd_symm hhoriz
            (p := (i₂, ⟨b + 1, hb⟩)) (q := (⟨0, hn₁⟩, ⟨b + 1, hb⟩)) rfl
          exact ((ih'.trans h1).trans hadj.reachable).trans h2
    intro p q
    have hp := vrThresholdGraph_sameRow_reachable hd_symm hhoriz
      (p := p) (q := (⟨0, hn₁⟩, p.2)) rfl
    have hq := vrThresholdGraph_sameRow_reachable hd_symm hhoriz
      (p := (⟨0, hn₁⟩, q.2)) (q := q) rfl
    rcases le_total p.2.1 q.2.1 with h | h
    · exact (hp.trans (hrow_step p.2.1 q.2.1 p.2.2 q.2.2 h)).trans hq
    · exact (hp.trans (hrow_step q.2.1 p.2.1 q.2.2 p.2.2 h).symm).trans hq
  rw [vrBettiZero_def]
  let p0 : Fin n₁ × Fin n₂ := (⟨0, hn₁⟩, ⟨0, hn₂⟩)
  let f : Unit → (vrThresholdGraph d r).ConnectedComponent :=
    fun _ ↦ (vrThresholdGraph d r).connectedComponentMk p0
  have hbij : Function.Bijective f :=
    ⟨fun _ _ _ ↦ rfl, fun c ↦ by
      obtain ⟨p, rfl⟩ := c.exists_rep
      exact ⟨(), ConnectedComponent.eq.mpr (hall p0 p)⟩⟩
  calc Nat.card (vrThresholdGraph d r).ConnectedComponent
      = Nat.card Unit := Nat.card_congr (Equiv.ofBijective f hbij).symm
    _ = 1 := by simp

/-- General two-step VR death spectrum characterization on an $n_1 \times n_2$ grid:
if every distinct pair has distance $\ge a$, every horizontal neighbor has distance $\le a$,
every inter-row pair has distance $\ge b \ge a$, and adjacent rows are joined by an edge of
distance $\le b$, then `twoStepSpectrum n₁ n₂ a b` is the $0$-dimensional VR death spectrum. -/
theorem isZeroDeathSpectrum_twoStep {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    {d : (Fin n₁ × Fin n₂) → (Fin n₁ × Fin n₂) → ℝ} (hd_symm : ∀ p q, d p q = d q p)
    {a b : ℝ} (ha_nn : 0 ≤ a) (hab : a ≤ b)
    (hmin : ∀ p q : Fin n₁ × Fin n₂, p ≠ q → a ≤ d p q)
    (hhoriz : ∀ (i : Fin n₁) (hi : i.1 + 1 < n₁) (j : Fin n₂),
      d (i, j) (⟨i.1 + 1, hi⟩, j) ≤ a)
    (hinter : ∀ p q : Fin n₁ × Fin n₂, p.2 ≠ q.2 → b ≤ d p q)
    (hvert : ∀ (j : Fin n₂) (hj : j.1 + 1 < n₂),
      ∃ i₁ i₂ : Fin n₁, d (i₁, j) (i₂, ⟨j.1 + 1, hj⟩) ≤ b) :
    IsZeroDeathSpectrum d (twoStepSpectrum n₁ n₂ a b) := by
  classical
  have hcard_prod : Fintype.card (Fin n₁ × Fin n₂) = n₁ * n₂ := by simp
  have hsplit_nat := grid_index_split hn₁ hn₂
  refine ⟨fun i ↦ by rw [twoStepSpectrum_def]; split_ifs <;> linarith,
    monotone_twoStepSpectrum n₁ n₂ hab, fun r _ ↦ ?_⟩
  by_cases hra : r < a
  · have hbot : vrThresholdGraph d r = ⊥ := by
      ext p q
      simp only [vrThresholdGraph_adj_iff, bot_adj, iff_false, not_and]
      intro hne hle _
      linarith [hmin p q hne]
    have hbetti : vrBettiZero d r = Fintype.card (Fin n₁ × Fin n₂) := by
      rw [vrBettiZero_def, hbot, ← Nat.card_eq_fintype_card]
      let f : (Fin n₁ × Fin n₂) → (⊥ : SimpleGraph (Fin n₁ × Fin n₂)).ConnectedComponent :=
        fun x ↦ (⊥ : SimpleGraph (Fin n₁ × Fin n₂)).connectedComponentMk x
      have hbij : Function.Bijective f :=
        ⟨fun _ _ h ↦ reachable_bot.mp (ConnectedComponent.eq.mp h), fun c ↦ c.exists_rep⟩
      exact Nat.card_congr (Equiv.ofBijective f hbij).symm
    have hall : (Finset.univ.filter fun i : Fin (Fintype.card (Fin n₁ × Fin n₂) - 1) ↦
        r < twoStepSpectrum n₁ n₂ a b i) = Finset.univ :=
      Finset.filter_eq_self.mpr fun i _ ↦ by
        rw [twoStepSpectrum_def]; split_ifs <;> linarith
    rw [hbetti, hall, Finset.card_univ, Fintype.card_fin]
    have hpos_card : 1 ≤ Fintype.card (Fin n₁ × Fin n₂) := by rw [hcard_prod]; nlinarith
    omega
  · push Not at hra
    by_cases hrb : r < b
    · have hbetti : vrBettiZero d r = n₂ :=
        vrBettiZero_eq_rows (by omega) hd_symm
          (fun i hi j ↦ (hhoriz i hi j).trans hra)
          (fun p q hne ↦ lt_of_lt_of_le hrb (hinter p q hne))
      have hfilt : (Finset.univ.filter fun i : Fin (Fintype.card (Fin n₁ × Fin n₂) - 1) ↦
          r < twoStepSpectrum n₁ n₂ a b i) =
          (Finset.univ.filter fun i : Fin (Fintype.card (Fin n₁ × Fin n₂) - 1) ↦
            (n₁ - 1) * n₂ ≤ i.1) := by
        refine Finset.filter_congr fun i _ ↦ ?_
        rw [twoStepSpectrum_def]
        by_cases hi : i.1 < (n₁ - 1) * n₂
        · simp only [hi, ↓reduceIte]; constructor <;> intro h <;> linarith
        · simp only [hi, ↓reduceIte]; constructor
          · intro _; omega
          · intro _; exact hrb
      have hcard_ge : (Finset.univ.filter fun i : Fin (Fintype.card (Fin n₁ × Fin n₂) - 1) ↦
          (n₁ - 1) * n₂ ≤ i.1).card = n₂ - 1 := by
        have hbij : (Finset.univ.filter fun i : Fin (Fintype.card (Fin n₁ × Fin n₂) - 1) ↦
            (n₁ - 1) * n₂ ≤ i.1).card = (Finset.univ : Finset (Fin (n₂ - 1))).card := by
          refine Finset.card_bij
            (fun i hi ↦ ⟨i.1 - (n₁ - 1) * n₂, by
              have hlt := i.2
              have hge := (Finset.mem_filter.mp hi).2
              omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun i₁ hi₁ i₂ hi₂ heq ↦ by
              have h1 := (Finset.mem_filter.mp hi₁).2
              have h2 := (Finset.mem_filter.mp hi₂).2
              have hval := congrArg Fin.val heq
              dsimp only at hval
              exact Fin.ext (by omega))
            (fun j _ ↦ ⟨⟨(n₁ - 1) * n₂ + j.1, by have := j.2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩,
              Fin.ext (by dsimp only; omega)⟩)
        simpa using hbij
      rw [hbetti, hfilt, hcard_ge]
      omega
    · push Not at hrb
      have hbetti : vrBettiZero d r = 1 :=
        vrBettiZero_eq_one_of_grid_adj (by omega) (by omega) hd_symm
          (fun i hi j ↦ (hhoriz i hi j).trans hra)
          (fun j hj ↦ by
            obtain ⟨i₁, i₂, hle⟩ := hvert j hj
            exact ⟨i₁, i₂, hle.trans hrb⟩)
      have hempty : (Finset.univ.filter fun i : Fin (Fintype.card (Fin n₁ × Fin n₂) - 1) ↦
          r < twoStepSpectrum n₁ n₂ a b i) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ ↦ by
          rw [twoStepSpectrum_def]; split_ifs <;> linarith
      rw [hbetti, hempty, Finset.card_empty]

/-- Unscaled $0$-dimensional VR death spectrum of the clean $n_1 \times n_2$ orthogonal grid:
$(n_1 - 1)n_2$ death times at $d_1$ and $n_2 - 1$ death times at $d_2$. -/
theorem isZeroDeathSpectrum_gridDist {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (φ : ℝ) {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) :
    IsZeroDeathSpectrum (gridDist n₁ n₂ φ d₁ d₂) (twoStepSpectrum n₁ n₂ d₁ d₂) := by
  have hd₂ : 0 < d₂ := hd₁.trans hd₁₂
  exact isZeroDeathSpectrum_twoStep hn₁ hn₂ (gridDist_symm n₁ n₂ φ d₁ d₂) hd₁.le hd₁₂.le
    (fun _ _ hne ↦ gridDist_distinct_ge hd₁ hd₁₂.le hne)
    (fun i hi j ↦ (gridDist_horiz_eq hd₁ i hi j).le)
    (fun _ _ hrow ↦ gridDist_interRow_ge hd₂ hrow)
    (fun j hj ↦ ⟨⟨0, by omega⟩, ⟨0, by omega⟩, (gridDist_vert_eq hd₂ ⟨0, by omega⟩ j hj).le⟩)

/-- Sharp no-diagonal-shortcut condition for the scaled grid:
$2 |s^2 - 1| d_2 |\cos(\psi - \varphi)\sin(\psi - \varphi)| \le s_1^2 d_1$.
Equivalently, the diagonal inter-row edges $(\pm 1, 1)$ are at least as long as the vertical
inter-row edge $(0, 1)$ in the scaled metric $d_{\mathbf{u}(\psi), s}$. -/
@[expose] def NoDiagonalShortcut (d₁ d₂ φ ψ s : ℝ) : Prop :=
  2 * |s ^ 2 - 1| * d₂ * |Real.cos (ψ - φ) * Real.sin (ψ - φ)| ≤ gridShift1 s ψ φ ^ 2 * d₁

/-- Definitional unfolding of `NoDiagonalShortcut`. -/
theorem noDiagonalShortcut_iff (d₁ d₂ φ ψ s : ℝ) :
    NoDiagonalShortcut d₁ d₂ φ ψ s ↔
      2 * |s ^ 2 - 1| * d₂ * |Real.cos (ψ - φ) * Real.sin (ψ - φ)| ≤
        gridShift1 s ψ φ ^ 2 * d₁ := Iff.rfl

/-- `NoDiagonalShortcut` holds automatically for aligned probing ($\psi = \varphi$). -/
theorem noDiagonalShortcut_aligned {d₁ : ℝ} (hd₁ : 0 < d₁) (d₂ φ s : ℝ) :
    NoDiagonalShortcut d₁ d₂ φ φ s := by
  rw [noDiagonalShortcut_iff]
  simp only [sub_self, Real.sin_zero, mul_zero, abs_zero]
  exact mul_nonneg (sq_nonneg _) hd₁.le

/-- `NoDiagonalShortcut` holds automatically for orthogonal probing ($\psi = \varphi + \pi/2$). -/
theorem noDiagonalShortcut_ortho {d₁ : ℝ} (hd₁ : 0 < d₁) (d₂ φ s : ℝ) :
    NoDiagonalShortcut d₁ d₂ φ (φ + Real.pi / 2) s := by
  rw [noDiagonalShortcut_iff]
  have hsub : φ + Real.pi / 2 - φ = Real.pi / 2 := by ring
  rw [hsub, Real.cos_pi_div_two]
  simp only [zero_mul, abs_zero, mul_zero]
  exact mul_nonneg (sq_nonneg _) hd₁.le

private lemma quadForm_interRow_ge {A B C : ℝ} {ki mj : ℤ} (hA : 0 < A) (hAB : A ≤ B)
    (h2C : 2 * |C| ≤ A) (hmj : mj ≠ 0) :
    B ≤ A * (ki : ℝ) ^ 2 + B * (mj : ℝ) ^ 2 + 2 * (ki : ℝ) * (mj : ℝ) * C := by
  have hki_abs_nn : 0 ≤ |ki| := abs_nonneg ki
  have hmj_abs_nn : 0 ≤ |mj| := abs_nonneg mj
  have hmj_abs_ne : |mj| ≠ 0 := abs_ne_zero.mpr hmj
  by_cases hm1 : |mj| = 1
  · have hmj_abs : |(mj : ℝ)| = 1 := by
      have : (|mj| : ℝ) = 1 := by exact_mod_cast hm1
      simpa using this
    have hmj_sq : (mj : ℝ) ^ 2 = 1 := by nlinarith [sq_abs (mj : ℝ)]
    have hki_ge : |(ki : ℝ)| ≤ (ki : ℝ) ^ 2 := by
      have h0 : 0 ≤ |ki| * (|ki| - 1) := by
        rcases (by omega : |ki| = 0 ∨ 1 ≤ |ki|) with h0 | h1
        · simp [h0]
        · exact mul_nonneg (by omega) (by omega)
      have h0' : (0 : ℝ) ≤ (|ki| : ℝ) * ((|ki| : ℝ) - 1) := by exact_mod_cast h0
      have habs : (|ki| : ℝ) = |(ki : ℝ)| := by simp
      rw [habs] at h0'
      nlinarith [sq_abs (ki : ℝ)]
    have hcross : -(A * |(ki : ℝ)|) ≤ 2 * (ki : ℝ) * (mj : ℝ) * C := by
      have h1 : |2 * (ki : ℝ) * (mj : ℝ) * C| = (2 * |C|) * |(ki : ℝ)| := by
        rw [abs_mul, abs_mul, abs_mul, hmj_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
      have h2 : |2 * (ki : ℝ) * (mj : ℝ) * C| ≤ A * |(ki : ℝ)| := by
        rw [h1]
        exact mul_le_mul_of_nonneg_right h2C (abs_nonneg _)
      linarith [neg_abs_le (2 * (ki : ℝ) * (mj : ℝ) * C)]
    nlinarith [mul_le_mul_of_nonneg_left hki_ge hA.le]
  · have hm2 : 2 ≤ |mj| := by omega
    have hm2' : (2 : ℝ) ≤ |(mj : ℝ)| := by
      have : (2 : ℝ) ≤ (|mj| : ℝ) := by exact_mod_cast hm2
      simpa using this
    have hmj_sq : (4 : ℝ) ≤ (mj : ℝ) ^ 2 := by nlinarith [sq_abs (mj : ℝ)]
    have h4C2 : 4 * C ^ 2 ≤ A ^ 2 := by nlinarith [sq_abs C, abs_nonneg C]
    have hquad : 0 ≤ (2 * A * (ki : ℝ) + 2 * C * (mj : ℝ)) ^ 2 := sq_nonneg _
    have hB_pos : 0 < B := hA.trans_le hAB
    have hdet : 3 * A * B ≤ 4 * A * B - 4 * C ^ 2 := by nlinarith
    have hid : 4 * A * (A * (ki : ℝ) ^ 2 + B * (mj : ℝ) ^ 2 + 2 * (ki : ℝ) * (mj : ℝ) * C) =
        (2 * A * (ki : ℝ) + 2 * C * (mj : ℝ)) ^ 2 + (4 * A * B - 4 * C ^ 2) * (mj : ℝ) ^ 2 := by
      ring
    have hscaled : 4 * A * B ≤
        4 * A * (A * (ki : ℝ) ^ 2 + B * (mj : ℝ) ^ 2 + 2 * (ki : ℝ) * (mj : ℝ) * C) := by
      rw [hid]; nlinarith
    nlinarith

/-- Exact $0$-dimensional VR death spectrum of the scaled grid under `NoDiagonalShortcut`:
$(n_1 - 1)n_2$ death times at $s_1 d_1$ and $n_2 - 1$ death times at $s_2 d_2$. -/
theorem isZeroDeathSpectrum_scaledGridDist {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (φ ψ : ℝ) {d₁ d₂ s : ℝ} (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂)
    (hs1 : 1 ≤ s) (hs : s ≤ d₂ / d₁) (hnd : NoDiagonalShortcut d₁ d₂ φ ψ s) :
    IsZeroDeathSpectrum (scaledGridDist n₁ n₂ φ d₁ d₂ ψ s)
      (twoStepSpectrum n₁ n₂ (gridShift1 s ψ φ * d₁) (gridShift2 s ψ φ * d₂)) := by
  have hs0 : 0 < s := by linarith
  have hd₂ : 0 < d₂ := hd₁.trans hd₁₂
  have ha_pos : 0 < gridShift1 s ψ φ * d₁ := mul_pos (gridShift1_pos hs0 ψ φ) hd₁
  have hb_pos : 0 < gridShift2 s ψ φ * d₂ := mul_pos (gridShift2_pos hs0 ψ φ) hd₂
  have hab : gridShift1 s ψ φ * d₁ ≤ gridShift2 s ψ φ * d₂ := by
    have hsd : s * d₁ ≤ d₂ := (le_div_iff₀ hd₁).mp hs
    calc gridShift1 s ψ φ * d₁ ≤ s * d₁ :=
          mul_le_mul_of_nonneg_right (gridShift1_bounds hs1 ψ φ).2 hd₁.le
      _ ≤ d₂ := hsd
      _ = 1 * d₂ := (one_mul d₂).symm
      _ ≤ gridShift2 s ψ φ * d₂ :=
          mul_le_mul_of_nonneg_right (gridShift2_bounds hs1 ψ φ).1 hd₂.le
  refine isZeroDeathSpectrum_twoStep hn₁ hn₂ (scaledGridDist_symm n₁ n₂ φ d₁ d₂ ψ s)
    ha_pos.le hab (fun p q hne ↦ scaledGridDist_distinct_ge hd₁ hd₁₂ hs1 hs hne)
    (fun i hi j ↦ (scaledGridDist_horiz_eq hd₁ hs0 i hi j).le) ?_ ?_
  · intro p q hrow
    have hsq := scaledGridDist_sq n₁ n₂ φ d₁ d₂ ψ hs0 p q
    have hAB : (gridShift1 s ψ φ * d₁) ^ 2 ≤ (gridShift2 s ψ φ * d₂) ^ 2 := by nlinarith
    have h2C_le_A : 2 * |(s ^ 2 - 1) * d₁ * d₂ * Real.cos (ψ - φ) * Real.sin (ψ - φ)| ≤
        (gridShift1 s ψ φ * d₁) ^ 2 := by
      have hC_abs : |(s ^ 2 - 1) * d₁ * d₂ * Real.cos (ψ - φ) * Real.sin (ψ - φ)| =
          |s ^ 2 - 1| * d₁ * d₂ * |Real.cos (ψ - φ) * Real.sin (ψ - φ)| := by
        rw [show (s ^ 2 - 1) * d₁ * d₂ * Real.cos (ψ - φ) * Real.sin (ψ - φ) =
            (s ^ 2 - 1) * d₁ * d₂ * (Real.cos (ψ - φ) * Real.sin (ψ - φ)) by ring]
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hd₁, abs_of_pos hd₂]
      rw [noDiagonalShortcut_iff] at hnd
      have hA_eq : (gridShift1 s ψ φ * d₁) ^ 2 = (gridShift1 s ψ φ ^ 2 * d₁) * d₁ := by ring
      rw [hC_abs, hA_eq]
      nlinarith
    let ki : ℤ := (p.1.1 : ℤ) - (q.1.1 : ℤ)
    let mj : ℤ := (p.2.1 : ℤ) - (q.2.1 : ℤ)
    have hki : ((p.1.1 : ℝ) - (q.1.1 : ℝ)) = (ki : ℝ) := by simp [ki]
    have hmj : ((p.2.1 : ℝ) - (q.2.1 : ℝ)) = (mj : ℝ) := by simp [mj]
    have hmj_ne : mj ≠ 0 := fun h0 ↦ hrow (Fin.ext (by omega))
    have hQ := quadForm_interRow_ge (ki := ki) (mj := mj) (sq_pos_of_pos ha_pos) hAB
      h2C_le_A hmj_ne
    have hge_sq : (gridShift2 s ψ φ * d₂) ^ 2 ≤ scaledGridDist n₁ n₂ φ d₁ d₂ ψ s p q ^ 2 := by
      rw [hsq, hki, hmj]
      linarith
    have hnn : 0 ≤ scaledGridDist n₁ n₂ φ d₁ d₂ ψ s p q := dist_nonneg
    nlinarith
  · intro j hj
    exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, (scaledGridDist_vert_eq hd₂ hs0 ⟨0, by omega⟩ j hj).le⟩

end GridDeathSpectrum

end Papers.arxiv_2310_16437
