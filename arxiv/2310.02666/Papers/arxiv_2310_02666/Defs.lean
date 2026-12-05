module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biswajit Rath, K. Sanjay Kumar, D. Vamshee
   Krishna, "The sharp bound of the third order Hankel determinant for inverse of Ozaki
   close-to-convex functions", arXiv:2310.02666, https://arxiv.org/abs/2310.02666. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PositiveRealPart
public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Core Definitions: Ozaki Close-to-Convex Class, Hankel Determinants, and Objective $\vartheta$

Defines the class $\mathcal{F}$ of Ozaki close-to-convex functions on `Metric.ball (0 : ℂ) 1`
on top of the canonical shared carriers `Complex.IsNormalizedAnalytic` ($\mathcal{A}$),
`Complex.IsConvexOfOrder`, `Complex.IsNormalizedCaratheodory` ($\mathcal{P}$), and
`Complex.taylorCoeffZero`. Defines the associated Carathéodory transform
$p(z) = \frac{2}{3}\left(1 + \frac{z f''(z)}{f'(z)}\right) + \frac{1}{3}$, Pommerenke's Hankel
determinants $H_{r,n}(f)$ and $H_{3,1}(f)$, the three-variable upper-bound polynomial
$\vartheta(c, x, y)$, and unit-circle rotations $f_u(z) = u^{-1} f(u z)$.

## Main declarations

- `Papers.arxiv_2310_02666.IsOzakiCloseToConvex`: Ozaki close-to-convex class $\mathcal{F}$,
  with `isOzakiCloseToConvex_iff_isConvexOfOrder` and pole-exclusion characterization
  `isOzakiCloseToConvex_iff_of_deriv_ne_zero`.
- `Papers.arxiv_2310_02666.ozakiCaratheodoryTransform`: Carathéodory map associated to
  $f \in \mathcal{F}$, with
  `IsOzakiCloseToConvex.isNormalizedCaratheodory_ozakiCaratheodoryTransform`.
- `Papers.arxiv_2310_02666.hankelMatrix`, `hankelDet`, `thirdHankelDet`: Hankel matrices and
  determinants $H_{r,n}(f)$ and $H_{3,1}(f)$ via `Complex.taylorCoeffZero`.
- `Papers.arxiv_2310_02666.vartheta`: three-variable upper-bound polynomial $\vartheta(c, x, y)$.
- `Papers.arxiv_2310_02666.rotateAnalytic`, `IsOzakiCloseToConvex.rotate`: rotational
  invariance of $\mathcal{F}$ on the unit circle.

## Source correspondence

In `main.tex` (`arXiv:2310.02666`):
- Eq. (1.1), Eq. (1.3), Eq. (1.4): `Complex.IsNormalizedAnalytic`, `Complex.taylorCoeffZero`,
  `hankelMatrix`, `hankelDet`, `thirdHankelDet`, `thirdHankelDet_eq`.
- Eq. (1.5): `IsOzakiCloseToConvex`, `isOzakiCloseToConvex_iff_isConvexOfOrder`,
  `isOzakiCloseToConvex_iff_of_deriv_ne_zero`, `ozakiCaratheodoryTransform`,
  `IsOzakiCloseToConvex.isNormalizedCaratheodory_ozakiCaratheodoryTransform`.
- Eq. (2.11): `vartheta`.

## Formalization Notes

None.
-/

public section

open Filter Function Matrix Metric Set Topology

namespace Papers.arxiv_2310_02666

noncomputable section

/-! ### Ozaki close-to-convex class $\mathcal{F}$ and Carathéodory transform -/

/-- The class $\mathcal{F}$ of Ozaki close-to-convex functions on `Metric.ball (0 : ℂ) 1`:
normalized analytic functions `f ∈ Complex.IsNormalizedAnalytic` with nonvanishing derivative on
`Metric.ball 0 1` satisfying `Re(1 + z f''(z) / f'(z)) > -1/2` for all `z ∈ Metric.ball 0 1`. -/
def IsOzakiCloseToConvex (f : ℂ → ℂ) : Prop :=
  Complex.IsNormalizedAnalytic f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      -(1 / 2 : ℝ) < (1 + z * deriv (deriv f) z / deriv f z).re

/-- Definitional characterization of `IsOzakiCloseToConvex`. -/
@[simp]
theorem isOzakiCloseToConvex_iff {f : ℂ → ℂ} :
    IsOzakiCloseToConvex f ↔
      Complex.IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          -(1 / 2 : ℝ) < (1 + z * deriv (deriv f) z / deriv f z).re := by
  rw [IsOzakiCloseToConvex]

/-- Equivalence between `IsOzakiCloseToConvex` and `Complex.IsConvexOfOrder (-1 / 2)`. -/
theorem isOzakiCloseToConvex_iff_isConvexOfOrder {f : ℂ → ℂ} :
    IsOzakiCloseToConvex f ↔ Complex.IsConvexOfOrder (-1 / 2) f := by
  rw [isOzakiCloseToConvex_iff, Complex.isConvexOfOrder_iff]
  norm_num

/-- Every Ozaki close-to-convex function belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsOzakiCloseToConvex.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex f) :
    Complex.IsNormalizedAnalytic f :=
  (isOzakiCloseToConvex_iff.mp hf).1

/-- Every Ozaki close-to-convex function has nonvanishing derivative on `Metric.ball (0 : ℂ) 1`. -/
theorem IsOzakiCloseToConvex.deriv_ne_zero {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 :=
  (isOzakiCloseToConvex_iff.mp hf).2.1 z hz

/-- Pole-exclusion equivalence: for `f ∈ Complex.IsNormalizedAnalytic`, requiring
`-(1 / 2) < (1 + z f''(z) / f'(z)).re` wherever `deriv f z ≠ 0` on `Metric.ball 0 1`
automatically forces `deriv f z ≠ 0` everywhere on `Metric.ball 0 1`. -/
theorem isOzakiCloseToConvex_iff_of_deriv_ne_zero {f : ℂ → ℂ} :
    IsOzakiCloseToConvex f ↔
      Complex.IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 →
          -(1 / 2 : ℝ) < (1 + z * deriv (deriv f) z / deriv f z).re := by
  refine ⟨fun hf ↦
    ⟨hf.isNormalizedAnalytic, fun z hz _ ↦ (isOzakiCloseToConvex_iff.mp hf).2.2 z hz⟩,
    fun ⟨hfA, hre⟩ ↦ ?_⟩
  rw [isOzakiCloseToConvex_iff_isConvexOfOrder, Complex.isConvexOfOrder_iff_isStarlikeOfOrder]
  refine ⟨hfA, ?_⟩
  let g : ℂ → ℂ := fun z ↦ z * deriv f z
  have hdf : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hfA.differentiableOn.deriv isOpen_ball
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg_at0 : HasDerivAt g (deriv f 0) 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).fun_mul
      ((hdf.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt)
  have hgA : Complex.IsNormalizedAnalytic g := by
    rw [Complex.isNormalizedAnalytic_iff]
    exact ⟨differentiableOn_id.mul hdf, by simp [g], hg_at0.deriv.trans hfA.deriv_zero⟩
  refine hgA.isStarlikeOfOrder_of_re_mul_deriv_div_gt (by norm_num) fun z hz hz0 hgz ↦ ?_
  have hdfz : deriv f z ≠ 0 := fun h0' ↦ hgz (by simp [g, h0'])
  have hd_g : deriv g z = deriv f z + z * deriv (deriv f) z := by
    have hd := ((hasDerivAt_id' z).fun_mul
      ((hdf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt)).deriv
    simpa [g] using hd
  have hquot : z * deriv g z / g z = 1 + z * deriv (deriv f) z / deriv f z := by
    dsimp only [g]
    rw [hd_g]
    field_simp [hz0, hdfz]
  rw [hquot]
  have h1 := hre z hz hdfz
  linarith

/-- The Carathéodory transform `p(z) = (2/3) (1 + z f''(z) / f'(z)) + 1/3` associated to
an Ozaki close-to-convex function `f`. -/
def ozakiCaratheodoryTransform (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 / 3 : ℂ) * (1 + z * deriv (deriv f) z / deriv f z) + 1 / 3

/-- Definitional formula for `ozakiCaratheodoryTransform`. -/
theorem ozakiCaratheodoryTransform_def (f : ℂ → ℂ) :
    ozakiCaratheodoryTransform f =
      fun z ↦ (2 / 3 : ℂ) * (1 + z * deriv (deriv f) z / deriv f z) + 1 / 3 := by
  ext z
  rw [ozakiCaratheodoryTransform]

@[simp]
theorem ozakiCaratheodoryTransform_apply (f : ℂ → ℂ) (z : ℂ) :
    ozakiCaratheodoryTransform f z =
      (2 / 3 : ℂ) * (1 + z * deriv (deriv f) z / deriv f z) + 1 / 3 := by
  rw [ozakiCaratheodoryTransform]

/-- For `f ∈ ℱ`, `ozakiCaratheodoryTransform f` belongs to the normalized Carathéodory class
`Complex.IsNormalizedCaratheodory` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsOzakiCloseToConvex.isNormalizedCaratheodory_ozakiCaratheodoryTransform {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex f) :
    Complex.IsNormalizedCaratheodory (ozakiCaratheodoryTransform f) := by
  obtain ⟨hfA, hf_dne, hf_re⟩ := isOzakiCloseToConvex_iff.mp hf
  have hd1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hfA.differentiableOn.deriv isOpen_ball
  have hd2 : DifferentiableOn ℂ (deriv (deriv f)) (Metric.ball 0 1) :=
    hd1.deriv isOpen_ball
  have hdiff : DifferentiableOn ℂ (ozakiCaratheodoryTransform f) (Metric.ball 0 1) := by
    rw [ozakiCaratheodoryTransform_def]
    refine (((differentiableOn_const (1 : ℂ)).add
      ((differentiableOn_id.mul hd2).div hd1 hf_dne)).const_mul (2 / 3 : ℂ)).add
      (differentiableOn_const (1 / 3 : ℂ))
  rw [Complex.isNormalizedCaratheodory_iff, Complex.isCaratheodoryOnDisc_iff]
  refine ⟨⟨hdiff, fun z hz ↦ ?_⟩, ?_⟩
  · have h1 := hf_re z hz
    simp only [ozakiCaratheodoryTransform_apply, Complex.add_re, Complex.mul_re,
      Complex.div_ofNat, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re] at h1 ⊢
    linarith
  · simp only [ozakiCaratheodoryTransform_apply, zero_mul, zero_div, add_zero, mul_one]
    norm_num

/-- Differential relation `2 z f''(z) = 3 (p(z) - 1) f'(z)` on `Metric.ball (0 : ℂ) 1` for
`f ∈ ℱ` and `p = ozakiCaratheodoryTransform f`. -/
theorem IsOzakiCloseToConvex.two_mul_id_mul_deriv_deriv_eq {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    2 * z * deriv (deriv f) z =
      3 * (ozakiCaratheodoryTransform f z - 1) * deriv f z := by
  have hdne : deriv f z ≠ 0 := hf.deriv_ne_zero hz
  rw [ozakiCaratheodoryTransform_apply]
  field_simp [hdne]
  ring

/-! ### Hankel determinants and the three-variable objective $\vartheta(c, x, y)$ -/

/-- The `r × r` Hankel matrix `[a_{n + i + j}]_{0 ≤ i, j < r}` of Taylor coefficients
`a_k = Complex.taylorCoeffZero f k` of `f : ℂ → ℂ` at the origin. -/
def hankelMatrix (r n : ℕ) (f : ℂ → ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j : Fin r ↦ Complex.taylorCoeffZero f (n + i.val + j.val)

/-- Definitional formula for `hankelMatrix`. -/
theorem hankelMatrix_def (r n : ℕ) (f : ℂ → ℂ) :
    hankelMatrix r n f =
      Matrix.of fun i j : Fin r ↦ Complex.taylorCoeffZero f (n + i.val + j.val) := by
  rw [hankelMatrix]

@[simp]
theorem hankelMatrix_apply (r n : ℕ) (f : ℂ → ℂ) (i j : Fin r) :
    hankelMatrix r n f i j = Complex.taylorCoeffZero f (n + i.val + j.val) := by
  rw [hankelMatrix, Matrix.of_apply]

/-- Pommerenke's `r`-th Hankel determinant of order `n`, `H_{r, n}(f) = det [a_{n + i + j}]`. -/
def hankelDet (r n : ℕ) (f : ℂ → ℂ) : ℂ :=
  (hankelMatrix r n f).det

/-- Definitional formula for `hankelDet`. -/
theorem hankelDet_def (r n : ℕ) (f : ℂ → ℂ) :
    hankelDet r n f = (hankelMatrix r n f).det := by
  rw [hankelDet]

/-- The third-order Hankel determinant `H_{3, 1}(f)`. -/
def thirdHankelDet (f : ℂ → ℂ) : ℂ :=
  hankelDet 3 1 f

/-- Definitional formula for `thirdHankelDet`. -/
theorem thirdHankelDet_def (f : ℂ → ℂ) : thirdHankelDet f = hankelDet 3 1 f := by
  rw [thirdHankelDet]

/-- Explicit expansion of `thirdHankelDet f` in terms of `a_k = Complex.taylorCoeffZero f k`. -/
theorem thirdHankelDet_expand (f : ℂ → ℂ) :
    let a := Complex.taylorCoeffZero f
    thirdHankelDet f =
      2 * a 2 * a 3 * a 4 - a 3 ^ 3 - a 1 * a 4 ^ 2 + a 1 * a 3 * a 5 - a 2 ^ 2 * a 5 := by
  intro a
  dsimp only [a]
  rw [thirdHankelDet_def, hankelDet_def, hankelMatrix_def, Matrix.det_fin_three]
  simp only [Fin.isValue, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

/-- Explicit expansion of `thirdHankelDet f` when `Complex.taylorCoeffZero f 1 = 1`:
`H_{3, 1}(f) = 2 a₂ a₃ a₄ - a₃³ - a₄² + a₃ a₅ - a₂² a₅`. -/
theorem thirdHankelDet_eq {f : ℂ → ℂ} (ha1 : Complex.taylorCoeffZero f 1 = 1) :
    let a := Complex.taylorCoeffZero f
    thirdHankelDet f =
      2 * a 2 * a 3 * a 4 - a 3 ^ 3 - a 4 ^ 2 + a 3 * a 5 - a 2 ^ 2 * a 5 := by
  intro a
  dsimp only [a]
  have hexp := thirdHankelDet_expand f
  dsimp only at hexp
  rw [hexp, ha1]
  ring

/-- Two functions agreeing on a neighborhood of `0` have identical `thirdHankelDet`. -/
theorem thirdHankelDet_congr_nhds {f g : ℂ → ℂ} (heq : f =ᶠ[𝓝 (0 : ℂ)] g) :
    thirdHankelDet f = thirdHankelDet g := by
  have hcoeff : ∀ k : ℕ, Complex.taylorCoeffZero f k = Complex.taylorCoeffZero g k := fun k ↦ by
    rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, heq.iteratedDeriv_eq k]
  rw [thirdHankelDet_expand, thirdHankelDet_expand]
  simp only [hcoeff]

/-- The three-variable real polynomial `\vartheta(c, x, y)` bounding `5120 |H_{3, 1}(f⁻¹)|`
on `[0, 2] × [0, 1] × [0, 1]`. -/
def vartheta (c x y : ℝ) : ℝ :=
  5 / 4 * c ^ 6 + (4 - c ^ 2) *
    (13 / 2 * c ^ 4 * x + 2 * c ^ 4 * x ^ 2 + (37 * c ^ 2 - 37 / 4 * c ^ 4) * x ^ 2 +
      (4 * c ^ 2 - c ^ 4) * x ^ 4 + (236 / 7 + 7 * (-18 / 7 + c ^ 2) ^ 2) * x ^ 3 +
      (1 - x ^ 2) * (2 * c * (4 - c ^ 2) * (1 + 2 * x) * x + 4 * c ^ 3 * (1 + 3 * x)) * y +
      4 * (1 - x ^ 2) * (3 * c ^ 2 * x + (4 - c ^ 2) * (5 + x ^ 2)) * y ^ 2 +
      12 * (c ^ 2 + 2 * (4 - c ^ 2) * x) * (1 - x ^ 2) * (1 - y ^ 2))

/-- Definitional formula for `vartheta`. -/
theorem vartheta_def (c x y : ℝ) :
    vartheta c x y =
      5 / 4 * c ^ 6 + (4 - c ^ 2) *
        (13 / 2 * c ^ 4 * x + 2 * c ^ 4 * x ^ 2 + (37 * c ^ 2 - 37 / 4 * c ^ 4) * x ^ 2 +
          (4 * c ^ 2 - c ^ 4) * x ^ 4 + (236 / 7 + 7 * (-18 / 7 + c ^ 2) ^ 2) * x ^ 3 +
          (1 - x ^ 2) * (2 * c * (4 - c ^ 2) * (1 + 2 * x) * x + 4 * c ^ 3 * (1 + 3 * x)) * y +
          4 * (1 - x ^ 2) * (3 * c ^ 2 * x + (4 - c ^ 2) * (5 + x ^ 2)) * y ^ 2 +
          12 * (c ^ 2 + 2 * (4 - c ^ 2) * x) * (1 - x ^ 2) * (1 - y ^ 2)) := by
  rw [vartheta]

/-! ### Unit-circle rotational invariance of $\mathcal{F}$ -/

/-- Rotated analytic map `f_u(z) = u⁻¹ * f(u * z)` on the complex plane. -/
def rotateAnalytic (u : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  u⁻¹ * f (u * z)

/-- Definitional formula for `rotateAnalytic`. -/
theorem rotateAnalytic_def (u : ℂ) (f : ℂ → ℂ) :
    rotateAnalytic u f = fun z ↦ u⁻¹ * f (u * z) := by
  ext z
  rw [rotateAnalytic]

@[simp]
theorem rotateAnalytic_apply (u : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    rotateAnalytic u f z = u⁻¹ * f (u * z) := by
  rw [rotateAnalytic]

private lemma deriv_rotateAnalytic {u : ℂ} (hu : u ≠ 0) {f : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) {z : ℂ} (hz : u * z ∈ U) :
    deriv (rotateAnalytic u f) z = deriv f (u * z) ∧
      deriv (deriv (rotateAnalytic u f)) z = u * deriv (deriv f) (u * z) := by
  have hev1 : deriv (rotateAnalytic u f) =ᶠ[𝓝 z] fun w ↦ deriv f (u * w) := by
    have hmem : ∀ᶠ w in 𝓝 z, u * w ∈ U :=
      ((continuous_const.mul continuous_id).continuousAt).eventually (hU.mem_nhds hz)
    filter_upwards [hmem] with w hw
    have hd_in : HasDerivAt (fun x ↦ u * x) u w := by
      simpa using (hasDerivAt_id w).const_mul u
    have hd_f : HasDerivAt f (deriv f (u * w)) (u * w) :=
      (hf.differentiableAt (hU.mem_nhds hw)).hasDerivAt
    have hd_comp := ((hd_f.comp w hd_in).const_mul u⁻¹)
    rw [rotateAnalytic_def]
    refine hd_comp.deriv.trans ?_
    field_simp [hu]
  have hd1_diff : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
  have hd2_at : HasDerivAt (fun w ↦ deriv f (u * w)) (deriv (deriv f) (u * z) * u) z :=
    ((hd1_diff.differentiableAt (hU.mem_nhds hz)).hasDerivAt).comp z
      (by simpa using (hasDerivAt_id z).const_mul u)
  exact ⟨hev1.self_of_nhds,
    (hev1.deriv_eq.trans hd2_at.deriv).trans (mul_comm _ _)⟩

/-- Rotational invariance of `IsOzakiCloseToConvex`: for `‖u‖ = 1`, `rotateAnalytic u f ∈ ℱ`
and its Carathéodory transform satisfies
`ozakiCaratheodoryTransform (rotateAnalytic u f) z = ozakiCaratheodoryTransform f (u * z)`
on `Metric.ball 0 1`. -/
theorem IsOzakiCloseToConvex.rotate {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex f) {u : ℂ}
    (hu : ‖u‖ = 1) :
    IsOzakiCloseToConvex (rotateAnalytic u f) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ozakiCaratheodoryTransform (rotateAnalytic u f) z =
          ozakiCaratheodoryTransform f (u * z) := by
  have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have hmaps : MapsTo (fun z : ℂ ↦ u * z) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, hu, one_mul]
    exact mem_ball_zero_iff.mp hz
  obtain ⟨hfA, hf_dne, hf_re⟩ := isOzakiCloseToConvex_iff.mp hf
  have hrot_diff : DifferentiableOn ℂ (rotateAnalytic u f) (Metric.ball 0 1) := by
    rw [rotateAnalytic_def]
    exact (hfA.differentiableOn.comp
      ((differentiableOn_const u).mul differentiableOn_id) hmaps).const_mul u⁻¹
  have hd0 := deriv_rotateAnalytic hu0 hfA.differentiableOn isOpen_ball
    (by simp [mem_ball_self one_pos] : u * (0 : ℂ) ∈ Metric.ball 0 1)
  have hrotA : Complex.IsNormalizedAnalytic (rotateAnalytic u f) := by
    rw [Complex.isNormalizedAnalytic_iff]
    refine ⟨hrot_diff, by simp [hfA.map_zero], ?_⟩
    rw [hd0.1, mul_zero, hfA.deriv_zero]
  have htrans : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv (rotateAnalytic u f)) z / deriv (rotateAnalytic u f) z =
        1 + (u * z) * deriv (deriv f) (u * z) / deriv f (u * z) := fun z hz ↦ by
    obtain ⟨hd1, hd2⟩ := deriv_rotateAnalytic hu0 hfA.differentiableOn isOpen_ball (hmaps hz)
    rw [hd1, hd2]
    ring
  refine ⟨isOzakiCloseToConvex_iff.mpr ⟨hrotA, fun z hz ↦ ?_, fun z hz ↦ ?_⟩, fun z hz ↦ ?_⟩
  · rw [(deriv_rotateAnalytic hu0 hfA.differentiableOn isOpen_ball (hmaps hz)).1]
    exact hf_dne (u * z) (hmaps hz)
  · rw [htrans z hz]
    exact hf_re (u * z) (hmaps hz)
  · simp only [ozakiCaratheodoryTransform_apply, htrans z hz]

end

end Papers.arxiv_2310_02666
