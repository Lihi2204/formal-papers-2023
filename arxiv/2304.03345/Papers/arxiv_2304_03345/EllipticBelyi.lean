module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Ji, "A note on regular polyhedra over
   finite fields", arXiv:2304.03345v1 (2023-04-06), https://arxiv.org/abs/2304.03345v1. Original
   paper copyright (c) 2023 Caleb Ji, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Papers.arxiv_2304_03345.GenusOne

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weierstrass Belyi Functions, Uniformizations, and Complex Torus Actions

Following Section 3.2 of Caleb Ji, *A note on regular polyhedra over finite fields*
(`arXiv:2304.03345v1`), this module formalizes under standard Lean axioms the complex
Weierstrass uniformizations, explicit meromorphic Belyi functions, and faithful complex torus
actions associated to the square-grid ($G_{4, 4}$, $j = 1728$) and triangular-grid ($G_{6, 3}$,
$j = 0$) genus-$1$ regular polyhedra:

1. Period pairs `gaussianPeriodPair` ($\langle 1, i \rangle$) and `triangularPeriodPair`
   ($\langle 1, e^{i\pi/3} \rangle$), rotational equivariance of $\wp$, vanishing invariants
   $g_3(\langle 1, i \rangle) = 0$ and $g_2(\langle 1, e^{i\pi/3} \rangle) = 0$, and nonvanishing
   complementary invariants $g_2(\langle 1, i \rangle) \ne 0$ and
   $g_3(\langle 1, e^{i\pi/3} \rangle) \ne 0$.
2. Exact half-period identities $4 \wp_i(1/2)^2 = g_2$, $\wp_i((1 + i)/2) = 0$, and
   $4 \wp_{e^{i\pi/3}}(1/2)^3 = g_3$, together with explicit affine Weierstrass uniformizations of
   `squareGridEllipticCurve ℂ` ($y^2 = x^3 + x$) and `triangularEllipticCurve ℂ` ($y^2 = x^3 + 1$).
3. Explicit normalized meromorphic Belyi functions $f_{i, k}(z) = c / \wp_i^2(k z)$ on the
   $k \times k$ square grid (taking value $1$ at edge midpoints, zeros of order $4$ at vertices,
   and poles of order $4$ at face centers) and $f_\rho(z) = c / \wp_{e^{i\pi/3}}(z)^3$ on the
   triangular grid (taking value $1$ at $1/2$ and zeros of order $6$ at lattice vertices).
4. Descent of the Belyi maps to the complex tori $\mathbb{C} / \langle 1, i \rangle$ and
   $\mathbb{C} / \langle 1, e^{i\pi/3} \rangle$, the faithful Belyi-invariant action of
   `SquareGridGroup k` on $\mathbb{C} / \langle 1, i \rangle$, and its transport to the modulo-$n$
   polyhedron group `polyhedronGroup (ZMod n) 0 (-1)` for all $n \ge 3$.

## Main declarations

* `Papers.arxiv_2304_03345.gaussianPeriodPair`,
  `Papers.arxiv_2304_03345.triangularPeriodPair`,
  `Papers.arxiv_2304_03345.gaussianPeriodPair_g₃`,
  `Papers.arxiv_2304_03345.gaussianPeriodPair_g₂_ne_zero`,
  `Papers.arxiv_2304_03345.triangularPeriodPair_g₂`,
  `Papers.arxiv_2304_03345.triangularPeriodPair_g₃_ne_zero`: Gaussian and Eisenstein
  `PeriodPair` structures, rotational equivariance of $\wp$, and Weierstrass invariants.
* `Papers.arxiv_2304_03345.weierstrassP_gaussian_center`,
  `Papers.arxiv_2304_03345.weierstrassP_gaussian_half_sq`,
  `Papers.arxiv_2304_03345.weierstrassP_triangular_half_cube`,
  `Papers.arxiv_2304_03345.squareGridEllipticCurve_weierstrass_uniformization`,
  `Papers.arxiv_2304_03345.triangularEllipticCurve_weierstrass_uniformization`: half-period
  evaluations and affine Weierstrass uniformizations of $y^2 = x^3 + x$ and $y^2 = x^3 + 1$.
* `Papers.arxiv_2304_03345.squareGridBelyiConst`,
  `Papers.arxiv_2304_03345.squareGridBelyi`,
  `Papers.arxiv_2304_03345.meromorphicOrderAt_squareGridBelyi_vertex`,
  `Papers.arxiv_2304_03345.meromorphicOrderAt_squareGridBelyi_faceCenter`,
  `Papers.arxiv_2304_03345.triangularBelyiConst`,
  `Papers.arxiv_2304_03345.triangularBelyi`,
  `Papers.arxiv_2304_03345.meromorphicOrderAt_triangularBelyi_lattice`: normalized meromorphic
  Weierstrass Belyi functions, midpoint normalizations, and ramification orders.
* `Papers.arxiv_2304_03345.GaussianComplexTorus`,
  `Papers.arxiv_2304_03345.TriangularComplexTorus`,
  `Papers.arxiv_2304_03345.squareGridTorusBelyi`,
  `Papers.arxiv_2304_03345.triangularTorusBelyi`,
  `Papers.arxiv_2304_03345.squareGridTorusAction_faithful`,
  `Papers.arxiv_2304_03345.squareGridTorusBelyi_smul`,
  `Papers.arxiv_2304_03345.g44ZModTorusSmul`,
  `Papers.arxiv_2304_03345.g44ZModTorusSmul_faithful`,
  `Papers.arxiv_2304_03345.squareGridTorusBelyi_g44ZModTorusSmul`: complex tori, descended Belyi
  maps, and faithful Belyi-preserving torus actions of `SquareGridGroup k` and
  `polyhedronGroup (ZMod n) 0 (-1)` ($n \ge 3$).

## Source correspondence

* Section 3.2, Proposition 3.2, elliptic curve $y^2 = x^3 + x$ with lattice $\langle 1, i \rangle$
  and Belyi function $f(z) = c / \wp_i^2(k z)$ (lines 454–456, 510–511): `gaussianPeriodPair`,
  `gaussianPeriodPair_lattice`, `weierstrassP_gaussian_mul_I`, `weierstrassP_gaussian_mul_I_sq`,
  `gaussianPeriodPair_g₃`, `gaussianPeriodPair_g₂_ne_zero`, `weierstrassP_gaussian_center`,
  `weierstrassP_gaussian_half_sq`, `weierstrassP_gaussian_half_ne_zero`,
  `squareGridEllipticCurve_weierstrass_uniformization`, `exists_squareGridEllipticCurve_scale`,
  `squareGridBelyiConst`, `squareGridBelyi`, `meromorphic_squareGridBelyi`,
  `squareGridBelyi_add_subgrid`, `squareGridBelyi_add_lattice`, `squareGridBelyi_mul_I`,
  `squareGridBelyi_edgeMidpoint_horiz`, `squareGridBelyi_edgeMidpoint_vert`,
  `meromorphicOrderAt_squareGridBelyi_vertex`, `meromorphicOrderAt_squareGridBelyi_faceCenter`,
  `GaussianComplexTorus`, `squareGridTorusBelyi`, `squareGridTorusAction_faithful`,
  `squareGridTorusBelyi_smul`, `g44ZModTorusSmul`, `g44ZModTorusSmul_faithful`,
  `squareGridTorusBelyi_g44ZModTorusSmul`.
* Section 3.2, triangular-grid elliptic curve $y^2 = x^3 + 1$ with lattice
  $\langle 1, e^{i\pi/3} \rangle$ and Belyi function $f(z) = c / \wp_{e^{i\pi/3}}(z)^3$ (line 519):
  `triangularPeriodPair`, `triangularPeriodPair_lattice`, `weierstrassP_triangular_mul_exp_cube`,
  `triangularPeriodPair_g₂`, `triangularPeriodPair_g₃_ne_zero`, `weierstrassP_triangular_half_cube`,
  `weierstrassP_triangular_half_ne_zero`, `triangularEllipticCurve_weierstrass_uniformization`,
  `exists_triangularEllipticCurve_scale`, `triangularBelyiConst`, `triangularBelyi`,
  `meromorphic_triangularBelyi`, `triangularBelyi_add_lattice`, `triangularBelyi_mul_exp`,
  `triangularBelyi_half`, `meromorphicOrderAt_triangularBelyi_lattice`, `TriangularComplexTorus`,
  `triangularTorusBelyi`.

## Formalization Notes

* In Section 3.2, Proposition 3.2 (`arXiv:2304.03345v1`, lines 454–456), the modulo-$n$ square-grid
  reduction requires $n \ge 3$ rather than $n \ge 2$ (`Papers.arxiv_2304_03345.Errata`); the
  modulo-$n$ complex torus action `g44ZModTorusSmul` is accordingly stated for all $n \ge 3$, while
  the $k \times k$ analytic Belyi function `squareGridBelyi k` and `SquareGridGroup k` torus action
  apply to every $k \ge 1$ (including the $1 \times 1$ square $k = 1$, realized at $n = 4$).
-/

public section

open Filter Set
open scoped PeriodPair Topology

namespace Papers.arxiv_2304_03345

/-! ### 1. Period Pairs, Rotational Equivariance, and Weierstrass Invariants -/

section PeriodPairsAndInvariants

/-- The Gaussian period pair $(\omega_1, \omega_2) = (1, i)$ spanning `gaussianPeriodLattice`. -/
noncomputable def gaussianPeriodPair : PeriodPair where
  ω₁ := 1
  ω₂ := Complex.I
  indep := by
    rw [LinearIndependent.pair_iff]
    exact fun s t h ↦ ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩

/-- First period of `gaussianPeriodPair` is `1`. -/
@[simp, grind =] theorem gaussianPeriodPair_ω₁ : gaussianPeriodPair.ω₁ = 1 := (rfl)
/-- Second period of `gaussianPeriodPair` is `Complex.I`. -/
@[simp, grind =] theorem gaussianPeriodPair_ω₂ : gaussianPeriodPair.ω₂ = Complex.I := (rfl)

/-- The period lattice of `gaussianPeriodPair` is `gaussianPeriodLattice` ($\langle 1, i \rangle$).
-/
@[simp, grind =] theorem gaussianPeriodPair_lattice :
    gaussianPeriodPair.lattice = gaussianPeriodLattice := by
  rw [gaussianPeriodLattice_def]; rfl

/-- The triangular (Eisenstein) period pair $(\omega_1, \omega_2) = (1, e^{i\pi/3})$ spanning
`triangularPeriodLattice`. -/
noncomputable def triangularPeriodPair : PeriodPair where
  ω₁ := 1
  ω₂ := Complex.exp (Complex.I * Real.pi / 3)
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have him_pos : 0 < (Complex.exp (Complex.I * Real.pi / 3)).im := by
      rw [← triangularModuliPoint_coe]; exact triangularModuliPoint.im_pos
    have him : t * (Complex.exp (Complex.I * Real.pi / 3)).im = 0 := by
      simpa using congrArg Complex.im h
    obtain rfl : t = 0 := (mul_eq_zero.mp him).resolve_right him_pos.ne'
    exact ⟨by simpa using congrArg Complex.re h, rfl⟩

/-- First period of `triangularPeriodPair` is `1`. -/
@[simp, grind =] theorem triangularPeriodPair_ω₁ : triangularPeriodPair.ω₁ = 1 := (rfl)

/-- Second period of `triangularPeriodPair` is `Complex.exp (Complex.I * Real.pi / 3)`. -/
@[simp, grind =] theorem triangularPeriodPair_ω₂ :
    triangularPeriodPair.ω₂ = Complex.exp (Complex.I * Real.pi / 3) := (rfl)

/-- The period lattice of `triangularPeriodPair` is `triangularPeriodLattice`
($\langle 1, e^{i\pi/3} \rangle$). -/
@[simp, grind =] theorem triangularPeriodPair_lattice :
    triangularPeriodPair.lattice = triangularPeriodLattice := by
  rw [triangularPeriodLattice_def]; rfl

private noncomputable def latticeMulEquiv (L : PeriodPair) {u : ℂ} (hu : u ≠ 0)
    (hmem : ∀ w : ℂ, w ∈ L.lattice ↔ u * w ∈ L.lattice) : L.lattice ≃ L.lattice where
  toFun l := ⟨u * l.1, (hmem l.1).mp l.2⟩
  invFun l := ⟨u⁻¹ * l.1, (hmem (u⁻¹ * l.1)).mpr (by rw [mul_inv_cancel_left₀ hu]; exact l.2)⟩
  left_inv l := Subtype.ext (inv_mul_cancel_left₀ hu l.1)
  right_inv l := Subtype.ext (mul_inv_cancel_left₀ hu l.1)

private theorem weierstrassP_mul_of_stabilizer (L : PeriodPair) {u : ℂ} (hu : u ≠ 0)
    (hmem : ∀ w : ℂ, w ∈ L.lattice ↔ u * w ∈ L.lattice) (z : ℂ) :
    ℘[L] (u * z) = (u ^ 2)⁻¹ * ℘[L] z := by
  let e := latticeMulEquiv L hu hmem
  change (∑' l : L.lattice, (1 / (u * z - l.1) ^ 2 - 1 / l.1 ^ 2)) =
    (u ^ 2)⁻¹ * ∑' l : L.lattice, (1 / (z - l.1) ^ 2 - 1 / l.1 ^ 2)
  conv_lhs => rw [← e.tsum_eq]
  rw [← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  have hsub : (u * z - (e l).1) ^ 2 = u ^ 2 * (z - l.1) ^ 2 := by
    change (u * z - u * l.1) ^ 2 = u ^ 2 * (z - l.1) ^ 2; ring
  have hl : (e l).1 ^ 2 = u ^ 2 * l.1 ^ 2 := by
    change (u * l.1) ^ 2 = u ^ 2 * l.1 ^ 2; ring
  rw [hsub, hl]
  simp only [one_div, mul_inv, mul_sub]

private theorem eisensteinG_mul_of_stabilizer (L : PeriodPair) {u : ℂ} (hu : u ≠ 0)
    (hmem : ∀ w : ℂ, w ∈ L.lattice ↔ u * w ∈ L.lattice) (n : ℕ) :
    L.G n = (u ^ n)⁻¹ * L.G n := by
  let e := latticeMulEquiv L hu hmem
  change (∑' l : L.lattice, (l.1 ^ n)⁻¹) = (u ^ n)⁻¹ * ∑' l : L.lattice, (l.1 ^ n)⁻¹
  conv_lhs => rw [← e.tsum_eq]
  rw [← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  change ((u * l.1) ^ n)⁻¹ = (u ^ n)⁻¹ * (l.1 ^ n)⁻¹
  rw [mul_pow, mul_inv]

private theorem gaussianPeriodPair_stabilizer_I (w : ℂ) :
    w ∈ gaussianPeriodPair.lattice ↔ Complex.I * w ∈ gaussianPeriodPair.lattice := by
  rw [gaussianPeriodPair_lattice]
  refine ⟨gaussianPeriodLattice_mul_I_mem, fun hw ↦ ?_⟩
  have h4 := gaussianPeriodLattice_mul_I_mem
    (gaussianPeriodLattice_mul_I_mem (gaussianPeriodLattice_mul_I_mem hw))
  have hid : Complex.I * (Complex.I * (Complex.I * (Complex.I * w))) = w := by
    calc Complex.I * (Complex.I * (Complex.I * (Complex.I * w)))
        = (Complex.I ^ 2) ^ 2 * w := by ring
      _ = w := by rw [Complex.I_sq]; ring
  rwa [hid] at h4

/-- Four-fold rotational equivariance $\wp_i(i z) = -\wp_i(z)$ on the Gaussian period lattice. -/
@[simp, grind =] theorem weierstrassP_gaussian_mul_I (z : ℂ) :
    ℘[gaussianPeriodPair] (Complex.I * z) = -℘[gaussianPeriodPair] z := by
  rw [weierstrassP_mul_of_stabilizer gaussianPeriodPair Complex.I_ne_zero
    gaussianPeriodPair_stabilizer_I, Complex.I_sq]
  ring

/-- The square $\wp_i(z)^2$ is invariant under the four-fold rotation $z \mapsto i z$. -/
theorem weierstrassP_gaussian_mul_I_sq (z : ℂ) :
    ℘[gaussianPeriodPair] (Complex.I * z) ^ 2 = ℘[gaussianPeriodPair] z ^ 2 := by
  rw [weierstrassP_gaussian_mul_I, neg_sq]

/-- For the Gaussian period lattice $\langle 1, i \rangle$, the Weierstrass invariant $g_3$
vanishes. -/
@[simp, grind =] theorem gaussianPeriodPair_g₃ : gaussianPeriodPair.g₃ = 0 := by
  have hG6 := eisensteinG_mul_of_stabilizer gaussianPeriodPair Complex.I_ne_zero
    gaussianPeriodPair_stabilizer_I 6
  have hI6 : Complex.I ^ 6 = -1 := by
    calc Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
      _ = -1 := by rw [Complex.I_sq]; norm_num
  rw [hI6] at hG6
  have hG6_zero : gaussianPeriodPair.G 6 = 0 := by linear_combination hG6 / 2
  change 140 * gaussianPeriodPair.G 6 = 0
  rw [hG6_zero, mul_zero]

private theorem exp_pi_div_three_cube :
    Complex.exp (Complex.I * Real.pi / 3) ^ 3 = -1 := by
  rw [← Complex.exp_nat_mul]
  have hang : (3 : ℕ) * (Complex.I * Real.pi / 3) = Real.pi * Complex.I := by push_cast; ring
  rw [hang, Complex.exp_pi_mul_I]

private theorem exp_pi_div_three_pow_six :
    Complex.exp (Complex.I * Real.pi / 3) ^ 6 = 1 := by
  calc Complex.exp (Complex.I * Real.pi / 3) ^ 6
      = (Complex.exp (Complex.I * Real.pi / 3) ^ 3) ^ 2 := by ring
    _ = 1 := by rw [exp_pi_div_three_cube]; norm_num

private theorem triangularPeriodPair_stabilizer_exp (w : ℂ) :
    w ∈ triangularPeriodPair.lattice ↔
      Complex.exp (Complex.I * Real.pi / 3) * w ∈ triangularPeriodPair.lattice := by
  rw [triangularPeriodPair_lattice]
  let ζ := Complex.exp (Complex.I * Real.pi / 3)
  refine ⟨triangularPeriodLattice_mul_exp_mem, fun hw ↦ ?_⟩
  have h6 := triangularPeriodLattice_mul_exp_mem (triangularPeriodLattice_mul_exp_mem
    (triangularPeriodLattice_mul_exp_mem (triangularPeriodLattice_mul_exp_mem
      (triangularPeriodLattice_mul_exp_mem hw))))
  have hid : ζ * (ζ * (ζ * (ζ * (ζ * (ζ * w))))) = w := by
    calc ζ * (ζ * (ζ * (ζ * (ζ * (ζ * w))))) = ζ ^ 6 * w := by ring
      _ = w := by rw [exp_pi_div_three_pow_six, one_mul]
  rwa [hid] at h6

/-- Six-fold rotational invariance $\wp_{e^{i\pi/3}}(e^{i\pi/3} z)^3 = \wp_{e^{i\pi/3}}(z)^3$ on
the Eisenstein period lattice. -/
@[simp, grind =] theorem weierstrassP_triangular_mul_exp_cube (z : ℂ) :
    ℘[triangularPeriodPair] (Complex.exp (Complex.I * Real.pi / 3) * z) ^ 3 =
      ℘[triangularPeriodPair] z ^ 3 := by
  rw [weierstrassP_mul_of_stabilizer triangularPeriodPair (Complex.exp_ne_zero _)
    triangularPeriodPair_stabilizer_exp, mul_pow, inv_pow, ← pow_mul,
    exp_pi_div_three_pow_six, inv_one, one_mul]

/-- For the Eisenstein period lattice $\langle 1, e^{i\pi/3} \rangle$, the Weierstrass invariant
$g_2$ vanishes. -/
@[simp, grind =] theorem triangularPeriodPair_g₂ : triangularPeriodPair.g₂ = 0 := by
  let ζ := Complex.exp (Complex.I * Real.pi / 3)
  have hG4 := eisensteinG_mul_of_stabilizer triangularPeriodPair (Complex.exp_ne_zero _)
    triangularPeriodPair_stabilizer_exp 4
  have hζ4 : ζ ^ 4 = -ζ := by
    calc ζ ^ 4 = ζ ^ 3 * ζ := by ring
      _ = -ζ := by rw [exp_pi_div_three_cube, neg_one_mul]
  have hζ_ne_neg_one : ζ ≠ -1 := fun h ↦ by
    have him : ζ.im = (-1 : ℂ).im := congrArg Complex.im h
    have him_pos : 0 < ζ.im := by
      dsimp [ζ]; rw [← triangularModuliPoint_coe]; exact triangularModuliPoint.im_pos
    simp only [Complex.neg_im, Complex.one_im, neg_zero] at him
    linarith
  have hmul : (ζ ^ 4 - 1) * triangularPeriodPair.G 4 = 0 := by
    have hpow_ne : ζ ^ 4 ≠ 0 := pow_ne_zero 4 (Complex.exp_ne_zero _)
    have h1 : ζ ^ 4 * triangularPeriodPair.G 4 = triangularPeriodPair.G 4 := by
      conv_lhs => rw [hG4]
      exact mul_inv_cancel_left₀ hpow_ne _
    linear_combination h1
  have hne : ζ ^ 4 - 1 ≠ 0 := fun h0 ↦ hζ_ne_neg_one (by rw [hζ4] at h0; linear_combination -h0)
  have hG4_zero : triangularPeriodPair.G 4 = 0 := (mul_eq_zero.mp hmul).resolve_left hne
  change 60 * triangularPeriodPair.G 4 = 0
  rw [hG4_zero, mul_zero]

private theorem derivWeierstrassP_eq_zero_of_two_mul_mem (L : PeriodPair) {w : ℂ}
    (hw : 2 * w ∈ L.lattice) : ℘'[L] w = 0 := by
  have hshift : -w + (⟨2 * w, hw⟩ : L.lattice) = w := by dsimp; ring
  have hper := L.derivWeierstrassP_add_coe (-w) ⟨2 * w, hw⟩
  rw [hshift, L.derivWeierstrassP_neg] at hper
  linear_combination hper / 2

private theorem meromorphicOrderAt_weierstrassP_ne_top (L : PeriodPair) (z : ℂ) :
    meromorphicOrderAt ℘[L] z ≠ ⊤ := by
  refine L.meromorphic_weierstrassP.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ (0 : ℂ)) (mem_univ z) ?_
  rw [L.order_weierstrassP 0 (zero_mem _)]
  exact WithTop.coe_ne_top

private theorem periodPair_not_g₂_and_g₃_eq_zero (L : PeriodPair) :
    ¬ (L.g₂ = 0 ∧ L.g₃ = 0) := by
  rintro ⟨hg₂, hg₃⟩
  let u₀ : ℂ := L.ω₁ / 2
  have hu₀ : u₀ ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have h2u₀ : 2 * u₀ ∈ L.lattice := by
    have heq : 2 * u₀ = L.ω₁ := by dsimp [u₀]; ring
    rw [heq]; exact L.ω₁_mem_lattice
  have hP'0 : ℘'[L] u₀ = 0 := derivWeierstrassP_eq_zero_of_two_mul_mem L h2u₀
  have hsq0 := L.derivWeierstrassP_sq u₀ hu₀
  rw [hP'0, hg₂, hg₃] at hsq0
  have hcube : ℘[L] u₀ ^ 3 = 0 := by linear_combination -hsq0 / 4
  have hP0 : ℘[L] u₀ = 0 := (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp hcube
  have hP_an : AnalyticAt ℂ ℘[L] u₀ := L.analyticOnNhd_weierstrassP u₀ hu₀
  have hpos : 0 < meromorphicOrderAt ℘[L] u₀ := by
    rw [← tendsto_zero_iff_meromorphicOrderAt_pos (L.meromorphic_weierstrassP u₀), ← hP0]
    exact hP_an.continuousAt.continuousWithinAt.tendsto
  lift meromorphicOrderAt ℘[L] u₀ to ℤ using meromorphicOrderAt_weierstrassP_ne_top L u₀ with m hm
  have hm_pos : 0 < m := by simpa [← hm] using hpos
  have hm_cast_ne : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm_pos.ne'
  have hord_P' : meromorphicOrderAt ℘'[L] u₀ = ((m - 1 : ℤ) : WithTop ℤ) := by
    rw [← L.deriv_weierstrassP]
    exact meromorphicOrderAt_deriv_eq_sub_one hm_cast_ne hm.symm
  have hev : (℘'[L] ^ 2 : ℂ → ℂ) =ᶠ[𝓝[≠] u₀] ((4 : ℂ) • (℘[L] ^ 3 : ℂ → ℂ)) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hu₀)]
      with z hz
    simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
    have hrel := L.derivWeierstrassP_sq z hz
    rw [hg₂, hg₃] at hrel
    linear_combination hrel
  have hord_eq := meromorphicOrderAt_congr hev
  rw [meromorphicOrderAt_pow (L.meromorphic_derivWeierstrassP u₀), hord_P',
    meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (by norm_num : (4 : ℂ) ≠ 0),
    meromorphicOrderAt_pow (L.meromorphic_weierstrassP u₀), ← hm] at hord_eq
  have hint : 2 * (m - 1) = 3 * m := by
    change (((2 : ℤ) : WithTop ℤ) * ((m - 1 : ℤ) : WithTop ℤ)) =
      (((3 : ℤ) : WithTop ℤ) * (m : WithTop ℤ)) at hord_eq
    rwa [← WithTop.coe_mul, ← WithTop.coe_mul, WithTop.coe_inj] at hord_eq
  omega

/-- The Weierstrass invariant $g_2$ of `gaussianPeriodPair` is nonzero. -/
theorem gaussianPeriodPair_g₂_ne_zero : gaussianPeriodPair.g₂ ≠ 0 := fun hg₂ ↦
  periodPair_not_g₂_and_g₃_eq_zero gaussianPeriodPair ⟨hg₂, gaussianPeriodPair_g₃⟩

/-- The Weierstrass invariant $g_3$ of `triangularPeriodPair` is nonzero. -/
theorem triangularPeriodPair_g₃_ne_zero : triangularPeriodPair.g₃ ≠ 0 := fun hg₃ ↦
  periodPair_not_g₂_and_g₃_eq_zero triangularPeriodPair ⟨triangularPeriodPair_g₂, hg₃⟩

end PeriodPairsAndInvariants

/-! ### 2. Half-Period Values and Affine Weierstrass Uniformizations -/

section HalfPeriodsAndUniformization

/-- At the half-period $1/2$ of `triangularPeriodPair`, $4 \wp_{e^{i\pi/3}}(1/2)^3 = g_3$. -/
theorem weierstrassP_triangular_half_cube :
    4 * ℘[triangularPeriodPair] (1 / 2) ^ 3 = triangularPeriodPair.g₃ := by
  have hnot : (1 / 2 : ℂ) ∉ triangularPeriodPair.lattice := by
    simpa only [triangularPeriodPair_ω₁] using triangularPeriodPair.ω₁_div_two_notMem_lattice
  have h2 : 2 * (1 / 2 : ℂ) ∈ triangularPeriodPair.lattice := by
    have heq : 2 * (1 / 2 : ℂ) = triangularPeriodPair.ω₁ := by norm_num
    rw [heq]; exact triangularPeriodPair.ω₁_mem_lattice
  have hP'0 := derivWeierstrassP_eq_zero_of_two_mul_mem triangularPeriodPair h2
  have hsq := triangularPeriodPair.derivWeierstrassP_sq (1 / 2) hnot
  rw [hP'0, triangularPeriodPair_g₂] at hsq
  linear_combination -hsq

/-- The half-period value $\wp_{e^{i\pi/3}}(1/2)$ is nonzero. -/
theorem weierstrassP_triangular_half_ne_zero : ℘[triangularPeriodPair] (1 / 2) ≠ 0 := fun h0 ↦
  triangularPeriodPair_g₃_ne_zero (by rw [← weierstrassP_triangular_half_cube, h0]; norm_num)

private theorem gaussian_center_notMem_lattice :
    (1 + Complex.I) / 2 ∉ gaussianPeriodPair.lattice := by
  have heq : ((1 + Complex.I) / 2 : ℂ) =
      ((1 / 2 : ℚ) : ℂ) * gaussianPeriodPair.ω₁ + ((1 / 2 : ℚ) : ℂ) * gaussianPeriodPair.ω₂ := by
    simp only [gaussianPeriodPair_ω₁, gaussianPeriodPair_ω₂]; push_cast; ring
  rw [heq]
  exact (gaussianPeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).not.mpr
    (by simp)

/-- At the square center $(1 + i)/2$, the Gaussian Weierstrass function vanishes:
$\wp_i((1 + i)/2) = 0$. -/
theorem weierstrassP_gaussian_center : ℘[gaussianPeriodPair] ((1 + Complex.I) / 2) = 0 := by
  have hrot : Complex.I * ((1 + Complex.I) / 2) =
      (1 + Complex.I) / 2 - (⟨1, gaussianPeriodPair.ω₁_mem_lattice⟩ : gaussianPeriodPair.lattice) :=
    by
    change Complex.I * ((1 + Complex.I) / 2) = (1 + Complex.I) / 2 - 1
    calc Complex.I * ((1 + Complex.I) / 2) = (Complex.I + Complex.I ^ 2) / 2 := by ring
      _ = (1 + Complex.I) / 2 - 1 := by rw [Complex.I_sq]; ring
  have h1 := weierstrassP_gaussian_mul_I ((1 + Complex.I) / 2)
  rw [hrot, gaussianPeriodPair.weierstrassP_sub_coe] at h1
  linear_combination h1 / 2

/-- At the vertical half-period $i/2$, $\wp_i(i/2) = -\wp_i(1/2)$. -/
theorem weierstrassP_gaussian_half_I :
    ℘[gaussianPeriodPair] (Complex.I / 2) = -℘[gaussianPeriodPair] (1 / 2) := by
  have heq : (Complex.I / 2 : ℂ) = Complex.I * (1 / 2) := by ring
  rw [heq, weierstrassP_gaussian_mul_I]

private theorem deriv_derivWeierstrassP_of_notMem (L : PeriodPair) {u₀ : ℂ}
    (hu₀ : u₀ ∉ L.lattice) :
    deriv ℘'[L] u₀ = 6 * ℘[L] u₀ ^ 2 - L.g₂ / 2 := by
  have hP'_ne_top : meromorphicOrderAt ℘'[L] u₀ ≠ ⊤ := by
    refine L.meromorphic_derivWeierstrassP.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (mem_univ (0 : ℂ)) (mem_univ u₀) ?_
    rw [← L.deriv_weierstrassP,
      meromorphicOrderAt_deriv_eq_sub_one (by norm_num : ((-2 : ℤ) : ℂ) ≠ 0)
        (L.order_weierstrassP 0 (zero_mem _))]
    exact WithTop.coe_ne_top
  have hP'_ev_ne : ∀ᶠ z in 𝓝[≠] u₀, ℘'[L] z ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
      (L.meromorphic_derivWeierstrassP u₀)).mp hP'_ne_top
  have hderiv_eq : ∀ᶠ z in 𝓝[≠] u₀, deriv ℘'[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := by
    filter_upwards [hP'_ev_ne,
      mem_nhdsWithin_of_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hu₀)]
      with z hz_ne hz_not
    have hdP : HasDerivAt ℘[L] (℘'[L] z) z := by
      rw [← L.deriv_weierstrassP]
      exact (L.analyticOnNhd_weierstrassP z hz_not).differentiableAt.hasDerivAt
    have hd_l : HasDerivAt (fun w ↦ ℘'[L] w ^ 2) (2 * ℘'[L] z * deriv ℘'[L] z) z := by
      convert (L.analyticOnNhd_derivWeierstrassP z hz_not).differentiableAt.hasDerivAt.pow 2
        using 1
      ring
    have hd_r : HasDerivAt (fun w ↦ 4 * ℘[L] w ^ 3 - L.g₂ * ℘[L] w - L.g₃)
        ((12 * ℘[L] z ^ 2 - L.g₂) * ℘'[L] z) z := by
      convert (((hdP.pow 3).const_mul 4).sub (hdP.const_mul L.g₂)).sub_const L.g₃ using 1
      ring
    have hev : (fun w ↦ ℘'[L] w ^ 2) =ᶠ[𝓝 z]
        (fun w ↦ 4 * ℘[L] w ^ 3 - L.g₂ * ℘[L] w - L.g₃) :=
      Filter.mem_of_superset (L.isClosed_lattice.isOpen_compl.mem_nhds hz_not)
        fun w hw ↦ L.derivWeierstrassP_sq w hw
    have hmul : ℘'[L] z * (2 * deriv ℘'[L] z - (12 * ℘[L] z ^ 2 - L.g₂)) = 0 := by
      linear_combination (hd_l.congr_of_eventuallyEq hev.symm).unique hd_r
    linear_combination (mul_eq_zero.mp hmul).resolve_left hz_ne / 2
  have hP'_an : AnalyticAt ℂ ℘'[L] u₀ := L.analyticOnNhd_derivWeierstrassP u₀ hu₀
  have hP_an : AnalyticAt ℂ ℘[L] u₀ := L.analyticOnNhd_weierstrassP u₀ hu₀
  have hc : ContinuousAt (fun z ↦ 6 * ℘[L] z ^ 2 - L.g₂ / 2) u₀ := by
    have := hP_an.continuousAt; fun_prop
  exact tendsto_nhds_unique
    ((hP'_an.deriv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {u₀}ᶜ))).congr'
      hderiv_eq)
    (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {u₀}ᶜ)))

private noncomputable def gaussianDuplRel (z : ℂ) : ℂ :=
  @ite ℂ (2 * z ∈ gaussianPeriodPair.lattice) (Classical.propDecidable _) 0
    (℘[gaussianPeriodPair] z + ℘[gaussianPeriodPair] (z + 1 / 2) +
      ℘[gaussianPeriodPair] (z + Complex.I / 2) +
      ℘[gaussianPeriodPair] (z + (1 + Complex.I) / 2) -
      4 * ℘[gaussianPeriodPair] (2 * z))

private theorem gaussianDuplRel_add_half_one (z : ℂ) :
    gaussianDuplRel (z + 1 / 2) = gaussianDuplRel z := by
  let l₁ : gaussianPeriodPair.lattice := ⟨1, gaussianPeriodPair.ω₁_mem_lattice⟩
  have hmem : 2 * (z + 1 / 2) ∈ gaussianPeriodPair.lattice ↔
      2 * z ∈ gaussianPeriodPair.lattice := by
    have heq : 2 * (z + 1 / 2) = 2 * z + l₁.1 := by dsimp [l₁]; ring
    rw [heq]; exact gaussianPeriodPair.lattice.toAddSubgroup.add_mem_cancel_right l₁.2
  by_cases h2z : 2 * z ∈ gaussianPeriodPair.lattice
  · have h2z' : 2 * (z + 1 / 2) ∈ gaussianPeriodPair.lattice := hmem.mpr h2z
    simp only [gaussianDuplRel, ite_eq_left h2z, ite_eq_left h2z']
  · have h2z' : 2 * (z + 1 / 2) ∉ gaussianPeriodPair.lattice := mt hmem.mp h2z
    simp only [gaussianDuplRel, ite_eq_right h2z, ite_eq_right h2z']
    have h1 : z + 1 / 2 + 1 / 2 = z + l₁.1 := by dsimp [l₁]; ring
    have h2 : z + 1 / 2 + Complex.I / 2 = z + (1 + Complex.I) / 2 := by ring
    have h3 : z + 1 / 2 + (1 + Complex.I) / 2 = z + Complex.I / 2 + l₁.1 := by dsimp [l₁]; ring
    have h4 : 2 * (z + 1 / 2) = 2 * z + l₁.1 := by dsimp [l₁]; ring
    rw [h1, h2, h3, h4, gaussianPeriodPair.weierstrassP_add_coe,
      gaussianPeriodPair.weierstrassP_add_coe, gaussianPeriodPair.weierstrassP_add_coe]
    ring

private theorem gaussianDuplRel_add_half_I (z : ℂ) :
    gaussianDuplRel (z + Complex.I / 2) = gaussianDuplRel z := by
  let l₂ : gaussianPeriodPair.lattice := ⟨Complex.I, gaussianPeriodPair.ω₂_mem_lattice⟩
  have hmem : 2 * (z + Complex.I / 2) ∈ gaussianPeriodPair.lattice ↔
      2 * z ∈ gaussianPeriodPair.lattice := by
    have heq : 2 * (z + Complex.I / 2) = 2 * z + l₂.1 := by dsimp [l₂]; ring
    rw [heq]; exact gaussianPeriodPair.lattice.toAddSubgroup.add_mem_cancel_right l₂.2
  by_cases h2z : 2 * z ∈ gaussianPeriodPair.lattice
  · have h2z' : 2 * (z + Complex.I / 2) ∈ gaussianPeriodPair.lattice := hmem.mpr h2z
    simp only [gaussianDuplRel, ite_eq_left h2z, ite_eq_left h2z']
  · have h2z' : 2 * (z + Complex.I / 2) ∉ gaussianPeriodPair.lattice := mt hmem.mp h2z
    simp only [gaussianDuplRel, ite_eq_right h2z, ite_eq_right h2z']
    have h1 : z + Complex.I / 2 + 1 / 2 = z + (1 + Complex.I) / 2 := by ring
    have h2 : z + Complex.I / 2 + Complex.I / 2 = z + l₂.1 := by dsimp [l₂]; ring
    have h3 : z + Complex.I / 2 + (1 + Complex.I) / 2 = z + 1 / 2 + l₂.1 := by dsimp [l₂]; ring
    have h4 : 2 * (z + Complex.I / 2) = 2 * z + l₂.1 := by dsimp [l₂]; ring
    rw [h1, h2, h3, h4, gaussianPeriodPair.weierstrassP_add_coe,
      gaussianPeriodPair.weierstrassP_add_coe, gaussianPeriodPair.weierstrassP_add_coe]
    ring

private theorem gaussianDuplRel_add_half_lattice {w : ℂ}
    (hw : 2 * w ∈ gaussianPeriodPair.lattice) (z : ℂ) :
    gaussianDuplRel (z + w) = gaussianDuplRel z := by
  let G : AddSubgroup ℂ :=
    { carrier := { u | ∀ x, gaussianDuplRel (x + u) = gaussianDuplRel x }
      add_mem' := fun {u v} hu hv x ↦ by rw [← add_assoc, hv, hu]
      zero_mem' := fun x ↦ by rw [add_zero]
      neg_mem' := fun {u} hu x ↦ by have h := hu (x - u); rwa [sub_add_cancel, eq_comm] at h }
  rw [gaussianPeriodPair_lattice, gaussianPeriodLattice_mem_iff] at hw
  obtain ⟨a, b, hab⟩ := hw
  have hw_eq : w = a • (1 / 2 : ℂ) + b • (Complex.I / 2 : ℂ) := by
    simp only [zsmul_eq_mul]; linear_combination -hab / 2
  have hwG : w ∈ G := hw_eq ▸ G.add_mem
    (G.zsmul_mem gaussianDuplRel_add_half_one a) (G.zsmul_mem gaussianDuplRel_add_half_I b)
  exact hwG z

private noncomputable def gaussianDuplReg (z : ℂ) : ℂ :=
  gaussianPeriodPair.weierstrassPExcept 0 z -
    4 * gaussianPeriodPair.weierstrassPExcept 0 (2 * z) +
    ℘[gaussianPeriodPair] (z + 1 / 2) + ℘[gaussianPeriodPair] (z + Complex.I / 2) +
    ℘[gaussianPeriodPair] (z + (1 + Complex.I) / 2)

private theorem gaussianDuplRel_eventuallyEq_zero :
    gaussianDuplRel =ᶠ[𝓝 0] gaussianDuplReg := by
  have hU1 := gaussianPeriodPair.compl_lattice_sdiff_singleton_mem_nhds 0
  have hU2 : (fun z : ℂ ↦ 2 * z) ⁻¹' (↑gaussianPeriodPair.lattice \ {(0 : ℂ)})ᶜ ∈ 𝓝 (0 : ℂ) :=
    (show ContinuousAt (fun z : ℂ ↦ 2 * z) 0 by fun_prop).preimage_mem_nhds (by simpa using hU1)
  filter_upwards [hU1, hU2] with z hz1 hz2
  by_cases hz0 : z = 0
  · subst hz0
    have h0mem : 2 * (0 : ℂ) ∈ gaussianPeriodPair.lattice := by simp
    simp only [gaussianDuplRel, ite_eq_left h0mem, gaussianDuplReg, mul_zero, zero_add,
      PeriodPair.weierstrassPExcept_zero, weierstrassP_gaussian_half_I,
      weierstrassP_gaussian_center]
    ring
  · have h2z_not : 2 * z ∉ gaussianPeriodPair.lattice :=
      fun h ↦ hz2 ⟨h, mul_ne_zero two_ne_zero hz0⟩
    have hP1 := gaussianPeriodPair.weierstrassPExcept_add 0 z
    have hP2 := gaussianPeriodPair.weierstrassPExcept_add 0 (2 * z)
    simp only [ZeroMemClass.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero] at hP1 hP2
    simp only [gaussianDuplRel, ite_eq_right h2z_not, gaussianDuplReg, ← hP1, ← hP2]
    field_simp [hz0]
    ring

private theorem analyticAt_shift_weierstrassP (L : PeriodPair) {x c : ℂ}
    (hxc : x + c ∉ L.lattice) : AnalyticAt ℂ (fun z ↦ ℘[L] (z + c)) x :=
  (L.analyticOnNhd_weierstrassP (x + c) hxc).comp_of_eq
    (show AnalyticAt ℂ (fun z : ℂ ↦ z + c) x by fun_prop) rfl

private theorem analyticAt_gaussianDuplReg_zero : AnalyticAt ℂ gaussianDuplReg 0 := by
  have ha0 : AnalyticAt ℂ (gaussianPeriodPair.weierstrassPExcept 0) 0 :=
    gaussianPeriodPair.analyticAt_weierstrassPExcept 0
  have ha2 : AnalyticAt ℂ (fun z ↦ gaussianPeriodPair.weierstrassPExcept 0 (2 * z)) 0 :=
    (show AnalyticAt ℂ (gaussianPeriodPair.weierstrassPExcept 0) (2 * (0 : ℂ)) by
      simpa using ha0).comp (show AnalyticAt ℂ (fun z : ℂ ↦ 2 * z) 0 by fun_prop)
  have ha_h1 := analyticAt_shift_weierstrassP gaussianPeriodPair (x := 0) (c := 1 / 2)
    (by simpa only [zero_add, ← gaussianPeriodPair_ω₁]
      using gaussianPeriodPair.ω₁_div_two_notMem_lattice)
  have ha_hI := analyticAt_shift_weierstrassP gaussianPeriodPair (x := 0) (c := Complex.I / 2)
    (by simpa only [zero_add, ← gaussianPeriodPair_ω₂]
      using gaussianPeriodPair.ω₂_div_two_notMem_lattice)
  have ha_hc := analyticAt_shift_weierstrassP gaussianPeriodPair (x := 0)
    (c := (1 + Complex.I) / 2) (by rw [zero_add]; exact gaussian_center_notMem_lattice)
  unfold gaussianDuplReg
  fun_prop

private theorem analyticAt_gaussianDuplRel (x : ℂ) : AnalyticAt ℂ gaussianDuplRel x := by
  by_cases hx : 2 * x ∈ gaussianPeriodPair.lattice
  · have ha0 : AnalyticAt ℂ gaussianDuplRel (x - x) := by
      rw [sub_self]
      exact analyticAt_gaussianDuplReg_zero.congr gaussianDuplRel_eventuallyEq_zero.symm
    have hcomp : AnalyticAt ℂ (fun z ↦ gaussianDuplRel (z - x)) x :=
      ha0.comp_of_eq (show AnalyticAt ℂ (fun z : ℂ ↦ z - x) x by fun_prop) rfl
    refine hcomp.congr (Eventually.of_forall fun z ↦ ?_)
    have heq := gaussianDuplRel_add_half_lattice hx (z - x)
    rw [sub_add_cancel] at heq
    exact heq.symm
  · have notMem_of_shift : ∀ {c : ℂ}, 2 * c ∈ gaussianPeriodPair.lattice →
        x + c ∉ gaussianPeriodPair.lattice := fun {c} hc hmem ↦ hx <| by
      have h2 : 2 * (x + c) ∈ gaussianPeriodPair.lattice := by
        simpa [two_mul] using add_mem hmem hmem
      have hsub := sub_mem h2 hc
      rwa [show 2 * (x + c) - 2 * c = 2 * x by ring] at hsub
    have hx0 : x ∉ gaussianPeriodPair.lattice := by
      simpa using notMem_of_shift (c := 0) (by simp)
    have hx1 : x + 1 / 2 ∉ gaussianPeriodPair.lattice := notMem_of_shift <| by
      rw [show 2 * (1 / 2 : ℂ) = gaussianPeriodPair.ω₁ by norm_num]
      exact gaussianPeriodPair.ω₁_mem_lattice
    have hxI : x + Complex.I / 2 ∉ gaussianPeriodPair.lattice := notMem_of_shift <| by
      rw [show 2 * (Complex.I / 2 : ℂ) = gaussianPeriodPair.ω₂ by simp; ring]
      exact gaussianPeriodPair.ω₂_mem_lattice
    have hxc : x + (1 + Complex.I) / 2 ∉ gaussianPeriodPair.lattice := notMem_of_shift <| by
      rw [show 2 * ((1 + Complex.I) / 2 : ℂ) = 1 + Complex.I by ring]
      exact add_mem gaussianPeriodPair.ω₁_mem_lattice gaussianPeriodPair.ω₂_mem_lattice
    have ha_sum : AnalyticAt ℂ (fun z ↦
        ℘[gaussianPeriodPair] z + ℘[gaussianPeriodPair] (z + 1 / 2) +
          ℘[gaussianPeriodPair] (z + Complex.I / 2) +
          ℘[gaussianPeriodPair] (z + (1 + Complex.I) / 2) -
          4 * ℘[gaussianPeriodPair] (2 * z)) x := by
      have h0 := gaussianPeriodPair.analyticOnNhd_weierstrassP x hx0
      have h1 := analyticAt_shift_weierstrassP gaussianPeriodPair hx1
      have hI := analyticAt_shift_weierstrassP gaussianPeriodPair hxI
      have hc := analyticAt_shift_weierstrassP gaussianPeriodPair hxc
      have h2 : AnalyticAt ℂ (fun z ↦ ℘[gaussianPeriodPair] (2 * z)) x :=
        (gaussianPeriodPair.analyticOnNhd_weierstrassP (2 * x) hx).comp
          (show AnalyticAt ℂ (fun z : ℂ ↦ 2 * z) x by fun_prop)
      fun_prop
    have hop : IsOpen { z : ℂ | 2 * z ∉ gaussianPeriodPair.lattice } :=
      gaussianPeriodPair.isClosed_lattice.isOpen_compl.preimage (by fun_prop)
    refine ha_sum.congr ?_
    filter_upwards [hop.mem_nhds hx] with z (hz : 2 * z ∉ gaussianPeriodPair.lattice)
    exact (ite_eq_right hz).symm

private theorem gaussianDuplRel_eq_zero (x : ℂ) : gaussianDuplRel x = 0 := by
  have hdiff : Differentiable ℂ gaussianDuplRel := fun z ↦
    (analyticAt_gaussianDuplRel z).differentiableAt
  have hper : ∀ (z w : ℂ), w ∈ gaussianPeriodPair.lattice →
      gaussianDuplRel (z + w) = gaussianDuplRel z := fun z w hw ↦
    gaussianDuplRel_add_half_lattice (by simpa [two_mul] using add_mem hw hw) z
  have hbdd := (IsZLattice.isCompact_range_of_periodic gaussianPeriodPair.lattice _
    hdiff.continuous hper).isBounded
  have h0 : gaussianDuplRel 0 = 0 := ite_eq_left (by simp)
  exact (hdiff.apply_eq_apply_of_bounded hbdd x 0).trans h0

/-- At the horizontal half-period $1/2$ of `gaussianPeriodPair`, $4 \wp_i(1/2)^2 = g_2$. -/
theorem weierstrassP_gaussian_half_sq :
    4 * ℘[gaussianPeriodPair] (1 / 2) ^ 2 = gaussianPeriodPair.g₂ := by
  let L := gaussianPeriodPair
  have hReg_ev0 : gaussianDuplReg =ᶠ[𝓝 0] (0 : ℂ → ℂ) :=
    gaussianDuplRel_eventuallyEq_zero.symm.trans (Eventually.of_forall gaussianDuplRel_eq_zero)
  let G : ℂ → ℂ := fun z ↦
    L.derivWeierstrassPExcept 0 z - 8 * L.derivWeierstrassPExcept 0 (2 * z) +
      ℘'[L] (z + 1 / 2) + ℘'[L] (z + Complex.I / 2) + ℘'[L] (z + (1 + Complex.I) / 2)
  have h1_not : (1 / 2 : ℂ) ∉ L.lattice := by
    simpa only [L, gaussianPeriodPair_ω₁] using L.ω₁_div_two_notMem_lattice
  have hI_not : (Complex.I / 2 : ℂ) ∉ L.lattice := by
    simpa only [L, gaussianPeriodPair_ω₂] using L.ω₂_div_two_notMem_lattice
  have hc_not : ((1 + Complex.I) / 2 : ℂ) ∉ L.lattice := gaussian_center_notMem_lattice
  have hlin2 : ∀ x : ℂ, HasDerivAt (fun w : ℂ ↦ 2 * w) 2 x := fun x ↦ by
    have h := (hasDerivAt_id x).const_mul (2 : ℂ); rwa [mul_one] at h
  have hshift_id : ∀ x c : ℂ, HasDerivAt (fun w : ℂ ↦ w + c) 1 x := fun x c ↦
    (hasDerivAt_id x).add_const c
  have hderiv_Reg : deriv gaussianDuplReg =ᶠ[𝓝 0] G := by
    have hU0 := L.compl_lattice_sdiff_singleton_mem_nhds 0
    have hU2 : (fun z : ℂ ↦ 2 * z) ⁻¹' (↑L.lattice \ {(0 : ℂ)})ᶜ ∈ 𝓝 (0 : ℂ) :=
      (show ContinuousAt (fun z : ℂ ↦ 2 * z) 0 by fun_prop).preimage_mem_nhds (by simpa using hU0)
    have hV1 : (fun z : ℂ ↦ z + 1 / 2) ⁻¹' (↑L.lattice)ᶜ ∈ 𝓝 (0 : ℂ) :=
      (show ContinuousAt (fun z : ℂ ↦ z + 1 / 2) 0 by fun_prop).preimage_mem_nhds
        (L.isClosed_lattice.isOpen_compl.mem_nhds (by simpa using h1_not))
    have hVI : (fun z : ℂ ↦ z + Complex.I / 2) ⁻¹' (↑L.lattice)ᶜ ∈ 𝓝 (0 : ℂ) :=
      (show ContinuousAt (fun z : ℂ ↦ z + Complex.I / 2) 0 by fun_prop).preimage_mem_nhds
        (L.isClosed_lattice.isOpen_compl.mem_nhds (by simpa using hI_not))
    have hVc : (fun z : ℂ ↦ z + (1 + Complex.I) / 2) ⁻¹' (↑L.lattice)ᶜ ∈ 𝓝 (0 : ℂ) :=
      (show ContinuousAt (fun z : ℂ ↦ z + (1 + Complex.I) / 2) 0 by fun_prop).preimage_mem_nhds
        (L.isClosed_lattice.isOpen_compl.mem_nhds (by simpa using hc_not))
    filter_upwards [hU0, hU2, hV1, hVI, hVc] with z hz0 hz2 hz1 hzI hzc
    have hd0 : HasDerivAt (L.weierstrassPExcept 0) (L.derivWeierstrassPExcept 0 z) z := by
      rw [← L.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0 hz0]
      exact (L.analyticOnNhd_weierstrassPExcept 0 z hz0).differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (fun w ↦ L.weierstrassPExcept 0 (2 * w))
        (L.derivWeierstrassPExcept 0 (2 * z) * 2) z := by
      have hd_in : HasDerivAt (L.weierstrassPExcept 0)
          (L.derivWeierstrassPExcept 0 (2 * z)) (2 * z) := by
        rw [← L.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0 hz2]
        exact (L.analyticOnNhd_weierstrassPExcept 0 (2 * z) hz2).differentiableAt.hasDerivAt
      exact hd_in.comp z (hlin2 z)
    have hd_shift : ∀ {c : ℂ}, z + c ∉ L.lattice →
        HasDerivAt (fun w ↦ ℘[L] (w + c)) (℘'[L] (z + c) * 1) z := fun {c} hc ↦ by
      have hd_in : HasDerivAt ℘[L] (℘'[L] (z + c)) (z + c) := by
        rw [← L.deriv_weierstrassP]
        exact (L.analyticOnNhd_weierstrassP (z + c) hc).differentiableAt.hasDerivAt
      exact hd_in.comp z (hshift_id z c)
    have hd_all := (((hd0.sub (hd2.const_mul 4)).add (hd_shift hz1)).add (hd_shift hzI)).add
      (hd_shift hzc)
    have hfun_eq :
        ((((L.weierstrassPExcept 0 - fun y ↦ 4 * L.weierstrassPExcept 0 (2 * y)) +
            fun w ↦ ℘[L] (w + 1 / 2)) + fun w ↦ ℘[L] (w + Complex.I / 2)) +
          fun w ↦ ℘[L] (w + (1 + Complex.I) / 2)) = gaussianDuplReg := by
      ext w; rfl
    rw [hfun_eq] at hd_all
    refine hd_all.deriv.trans ?_
    dsimp only [G]; ring
  have hG_ev0 : G =ᶠ[𝓝 0] (0 : ℂ → ℂ) :=
    hderiv_Reg.symm.trans (hReg_ev0.deriv.trans (Eventually.of_forall fun _ ↦ deriv_const _ 0))
  have hderiv_G0_zero : deriv G 0 = 0 := hG_ev0.deriv_eq.trans (deriv_const 0 (0 : ℂ))
  have hdG0_0 : HasDerivAt (L.derivWeierstrassPExcept 0) (6 * L.G 4) 0 := by
    have hd := (L.analyticAt_derivWeierstrassPExcept 0).differentiableAt.hasDerivAt
    rwa [L.deriv_derivWeierstrassPExcept_self 0, L.sumInvPow_zero] at hd
  have hdG0_2 : HasDerivAt (fun w ↦ L.derivWeierstrassPExcept 0 (2 * w)) (6 * L.G 4 * 2) 0 := by
    have hd_in : HasDerivAt (L.derivWeierstrassPExcept 0) (6 * L.G 4) (2 * (0 : ℂ)) := by
      simpa only [mul_zero] using hdG0_0
    exact hd_in.comp 0 (hlin2 0)
  have hdG_shift : ∀ {c : ℂ}, c ∉ L.lattice →
      HasDerivAt (fun w ↦ ℘'[L] (w + c)) ((6 * ℘[L] c ^ 2 - L.g₂ / 2) * 1) 0 := fun {c} hc ↦ by
    have hd_in : HasDerivAt ℘'[L] (6 * ℘[L] c ^ 2 - L.g₂ / 2) ((0 : ℂ) + c) := by
      rw [zero_add, ← deriv_derivWeierstrassP_of_notMem L hc]
      exact (L.analyticOnNhd_derivWeierstrassP c hc).differentiableAt.hasDerivAt
    exact hd_in.comp_of_eq 0 (hshift_id 0 c) rfl
  have hdG_all := (((hdG0_0.sub (hdG0_2.const_mul 8)).add (hdG_shift h1_not)).add
    (hdG_shift hI_not)).add (hdG_shift hc_not)
  have hG_eq :
      ((((L.derivWeierstrassPExcept 0 - fun y ↦ 8 * L.derivWeierstrassPExcept 0 (2 * y)) +
          fun w ↦ ℘'[L] (w + 1 / 2)) + fun w ↦ ℘'[L] (w + Complex.I / 2)) +
        fun w ↦ ℘'[L] (w + (1 + Complex.I) / 2)) = G := by
    ext w; rfl
  rw [hG_eq] at hdG_all
  have hrel := hdG_all.deriv.symm.trans hderiv_G0_zero
  rw [weierstrassP_gaussian_half_I, weierstrassP_gaussian_center] at hrel
  have hg₂_def : L.g₂ = 60 * L.G 4 := rfl
  change 4 * ℘[L] (1 / 2) ^ 2 = L.g₂
  linear_combination hrel / 3 - hg₂_def / 2

/-- The half-period value $\wp_i(1/2)$ on `gaussianPeriodPair` is nonzero. -/
theorem weierstrassP_gaussian_half_ne_zero : ℘[gaussianPeriodPair] (1 / 2) ≠ 0 := fun h0 ↦
  gaussianPeriodPair_g₂_ne_zero (by rw [← weierstrassP_gaussian_half_sq, h0]; norm_num)

/-- At the square center $(1 + i)/2$, the Gaussian Weierstrass function $\wp_i$ has a zero of exact
order $2$. -/
theorem meromorphicOrderAt_weierstrassP_gaussian_center :
    meromorphicOrderAt ℘[gaussianPeriodPair] ((1 + Complex.I) / 2) = (2 : ℤ) := by
  let w₃ : ℂ := (1 + Complex.I) / 2
  have hw₃ : w₃ ∉ gaussianPeriodPair.lattice := gaussian_center_notMem_lattice
  have hP_an : AnalyticAt ℂ ℘[gaussianPeriodPair] w₃ :=
    gaussianPeriodPair.analyticOnNhd_weierstrassP w₃ hw₃
  have h2w₃ : 2 * w₃ ∈ gaussianPeriodPair.lattice := by
    rw [show 2 * w₃ = 1 + Complex.I by dsimp [w₃]; ring]
    exact add_mem gaussianPeriodPair.ω₁_mem_lattice gaussianPeriodPair.ω₂_mem_lattice
  have hP'0 : ℘'[gaussianPeriodPair] w₃ = 0 :=
    derivWeierstrassP_eq_zero_of_two_mul_mem gaussianPeriodPair h2w₃
  have hP''_ne : deriv ℘'[gaussianPeriodPair] w₃ ≠ 0 := by
    rw [deriv_derivWeierstrassP_of_notMem gaussianPeriodPair hw₃, weierstrassP_gaussian_center]
    exact fun h0 ↦ gaussianPeriodPair_g₂_ne_zero (by linear_combination -2 * h0)
  have hord : analyticOrderAt ℘[gaussianPeriodPair] w₃ = (2 : ℕ) := by
    rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hP_an]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · interval_cases k
      · exact weierstrassP_gaussian_center
      · rw [iteratedDeriv_one, gaussianPeriodPair.deriv_weierstrassP]; exact hP'0
    · rw [iteratedDeriv_succ, iteratedDeriv_one, gaussianPeriodPair.deriv_weierstrassP]
      exact hP''_ne
  rw [hP_an.meromorphicOrderAt_eq, hord]; rfl

/-- Explicit affine Weierstrass uniformization of `squareGridEllipticCurve ℂ` ($y^2 = x^3 + x$) by
`gaussianPeriodPair`: for any $u \in \mathbb{C}^\times$ with $u^4 = -g_2(\langle 1, i \rangle)/4$
and any $z \notin \langle 1, i \rangle$, the point $(\wp_i(z)/u^2, \wp_i'(z)/(2 u^3))$ lies on
$y^2 = x^3 + x$. -/
theorem squareGridEllipticCurve_weierstrass_uniformization {u z : ℂ} (hu : u ≠ 0)
    (hu4 : u ^ 4 = -gaussianPeriodPair.g₂ / 4) (hz : z ∉ gaussianPeriodLattice) :
    (squareGridEllipticCurve ℂ).toAffine.Equation
      (℘[gaussianPeriodPair] z / u ^ 2) (℘'[gaussianPeriodPair] z / (2 * u ^ 3)) := by
  rw [squareGridEllipticCurve_def, squareGridEllipticCurve_equation_iff]
  have hz' : z ∉ gaussianPeriodPair.lattice := by rwa [gaussianPeriodPair_lattice]
  have hsq := gaussianPeriodPair.derivWeierstrassP_sq z hz'
  rw [gaussianPeriodPair_g₃, sub_zero] at hsq
  have hg₂ : gaussianPeriodPair.g₂ = -4 * u ^ 4 := by linear_combination 4 * hu4
  rw [hg₂] at hsq
  field_simp [hu]
  linear_combination hsq

/-- Existence of a nonzero scaling factor $u \in \mathbb{C}^\times$ satisfying
$u^4 = -g_2(\langle 1, i \rangle)/4$ for the Weierstrass uniformization of
`squareGridEllipticCurve ℂ`. -/
theorem exists_squareGridEllipticCurve_scale :
    ∃ u : ℂ, u ≠ 0 ∧ u ^ 4 = -gaussianPeriodPair.g₂ / 4 := by
  obtain ⟨u, hu4⟩ := IsAlgClosed.exists_pow_nat_eq (-gaussianPeriodPair.g₂ / 4) (by decide : 0 < 4)
  refine ⟨u, fun hu0 ↦ gaussianPeriodPair_g₂_ne_zero ?_, hu4⟩
  rw [hu0] at hu4
  linear_combination 4 * hu4

/-- Explicit affine Weierstrass uniformization of `triangularEllipticCurve ℂ` ($y^2 = x^3 + 1$) by
`triangularPeriodPair`: for any $v \in \mathbb{C}^\times$ with
$v^6 = -g_3(\langle 1, e^{i\pi/3} \rangle)/4$ and any $z \notin \langle 1, e^{i\pi/3} \rangle$, the
point $(\wp_{e^{i\pi/3}}(z)/v^2, \wp_{e^{i\pi/3}}'(z)/(2 v^3))$ lies on $y^2 = x^3 + 1$. -/
theorem triangularEllipticCurve_weierstrass_uniformization {v z : ℂ} (hv : v ≠ 0)
    (hv6 : v ^ 6 = -triangularPeriodPair.g₃ / 4) (hz : z ∉ triangularPeriodLattice) :
    (triangularEllipticCurve ℂ).toAffine.Equation
      (℘[triangularPeriodPair] z / v ^ 2) (℘'[triangularPeriodPair] z / (2 * v ^ 3)) := by
  rw [triangularEllipticCurve_equation_iff]
  have hz' : z ∉ triangularPeriodPair.lattice := by rwa [triangularPeriodPair_lattice]
  have hsq := triangularPeriodPair.derivWeierstrassP_sq z hz'
  rw [triangularPeriodPair_g₂, zero_mul, sub_zero] at hsq
  have hg₃ : triangularPeriodPair.g₃ = -4 * v ^ 6 := by linear_combination 4 * hv6
  rw [hg₃] at hsq
  field_simp [hv]
  linear_combination hsq

/-- Existence of a nonzero scaling factor $v \in \mathbb{C}^\times$ satisfying
$v^6 = -g_3(\langle 1, e^{i\pi/3} \rangle)/4$ for the Weierstrass uniformization of
`triangularEllipticCurve ℂ`. -/
theorem exists_triangularEllipticCurve_scale :
    ∃ v : ℂ, v ≠ 0 ∧ v ^ 6 = -triangularPeriodPair.g₃ / 4 := by
  obtain ⟨v, hv6⟩ :=
    IsAlgClosed.exists_pow_nat_eq (-triangularPeriodPair.g₃ / 4) (by decide : 0 < 6)
  refine ⟨v, fun hv0 ↦ triangularPeriodPair_g₃_ne_zero ?_, hv6⟩
  rw [hv0] at hv6
  linear_combination 4 * hv6

end HalfPeriodsAndUniformization

/-! ### 3. Explicit Meromorphic Weierstrass Belyi Functions -/

section MeromorphicBelyiFunctions

/-- Edge-midpoint normalization constant $c = \wp_i(1/2)^2 = g_2(\langle 1, i \rangle)/4$ for the
square-grid Belyi function. -/
noncomputable def squareGridBelyiConst : ℂ := ℘[gaussianPeriodPair] (1 / 2) ^ 2

/-- Defining formula for `squareGridBelyiConst`. -/
theorem squareGridBelyiConst_def :
    squareGridBelyiConst = ℘[gaussianPeriodPair] (1 / 2) ^ 2 := (rfl)

/-- Identification $c = g_2(\langle 1, i \rangle)/4$ for `squareGridBelyiConst`. -/
theorem squareGridBelyiConst_eq_g₂_div_four :
    squareGridBelyiConst = gaussianPeriodPair.g₂ / 4 := by
  rw [squareGridBelyiConst_def]; linear_combination weierstrassP_gaussian_half_sq / 4

/-- The normalization constant `squareGridBelyiConst` is nonzero. -/
theorem squareGridBelyiConst_ne_zero : squareGridBelyiConst ≠ 0 :=
  pow_ne_zero 2 weierstrassP_gaussian_half_ne_zero

/-- Explicit meromorphic Belyi function $f_{i, k}(z) = \wp_i(1/2)^2 / \wp_i(k z)^2$ associated to
the $k \times k$ square grid on $\mathbb{C} / \langle 1, i \rangle$. -/
noncomputable def squareGridBelyi (k : ℕ) (z : ℂ) : ℂ :=
  squareGridBelyiConst / ℘[gaussianPeriodPair] ((k : ℂ) * z) ^ 2

/-- Defining formula for `squareGridBelyi`. -/
theorem squareGridBelyi_def (k : ℕ) (z : ℂ) :
    squareGridBelyi k z = squareGridBelyiConst / ℘[gaussianPeriodPair] ((k : ℂ) * z) ^ 2 := (rfl)

private theorem meromorphic_weierstrassP_gaussian_natMul (k : ℕ) :
    Meromorphic (fun z : ℂ ↦ ℘[gaussianPeriodPair] ((k : ℂ) * z)) := fun z ↦
  (gaussianPeriodPair.meromorphic_weierstrassP ((k : ℂ) * z)).comp_analyticAt (by fun_prop)

/-- For every $k : \mathbb{N}$, `squareGridBelyi k` is meromorphic on $\mathbb{C}$. -/
theorem meromorphic_squareGridBelyi (k : ℕ) : Meromorphic (squareGridBelyi k) :=
  (Meromorphic.const squareGridBelyiConst).div ((meromorphic_weierstrassP_gaussian_natMul k).pow)

/-- For $k > 0$, `squareGridBelyi k` is invariant under translation by every $(1/k)$-subgrid vector
$(a + b i)/k$ ($a, b \in \mathbb{Z}$). -/
theorem squareGridBelyi_add_subgrid {k : ℕ} (hk : 0 < k) (a b : ℤ) (z : ℂ) :
    squareGridBelyi k (z + ((a : ℂ) + (b : ℂ) * Complex.I) / (k : ℂ)) = squareGridBelyi k z := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hl_mem : (a : ℂ) + (b : ℂ) * Complex.I ∈ gaussianPeriodPair.lattice := by
    rw [gaussianPeriodPair_lattice, gaussianPeriodLattice_mem_iff]; exact ⟨a, b, rfl⟩
  let l : gaussianPeriodPair.lattice := ⟨(a : ℂ) + (b : ℂ) * Complex.I, hl_mem⟩
  have hmul : (k : ℂ) * (z + ((a : ℂ) + (b : ℂ) * Complex.I) / (k : ℂ)) = (k : ℂ) * z + l.1 := by
    dsimp [l]; field_simp [hk_ne]
  rw [squareGridBelyi_def, squareGridBelyi_def, hmul, gaussianPeriodPair.weierstrassP_add_coe]

/-- Periodicity of `squareGridBelyi k` with respect to `gaussianPeriodLattice`. -/
theorem squareGridBelyi_add_lattice (k : ℕ) (z : ℂ) {l : ℂ} (hl : l ∈ gaussianPeriodLattice) :
    squareGridBelyi k (z + l) = squareGridBelyi k z := by
  have hkl_mem : (k : ℂ) * l ∈ gaussianPeriodPair.lattice := by
    rw [gaussianPeriodPair_lattice, show (k : ℂ) * l = (k : ℤ) • l by simp [zsmul_eq_mul]]
    exact Submodule.smul_mem _ (k : ℤ) hl
  let kl : gaussianPeriodPair.lattice := ⟨(k : ℂ) * l, hkl_mem⟩
  have hmul : (k : ℂ) * (z + l) = (k : ℂ) * z + kl.1 := by dsimp [kl]; ring
  rw [squareGridBelyi_def, squareGridBelyi_def, hmul, gaussianPeriodPair.weierstrassP_add_coe]

/-- Four-fold rotational invariance $f_{i, k}(i z) = f_{i, k}(z)$ of `squareGridBelyi`. -/
@[simp, grind =] theorem squareGridBelyi_mul_I (k : ℕ) (z : ℂ) :
    squareGridBelyi k (Complex.I * z) = squareGridBelyi k z := by
  rw [squareGridBelyi_def, squareGridBelyi_def,
    show (k : ℂ) * (Complex.I * z) = Complex.I * ((k : ℂ) * z) by ring,
    weierstrassP_gaussian_mul_I_sq]

/-- Horizontal edge-midpoint normalization: for $k > 0$, $f_{i, k}(1/(2k)) = 1$. -/
theorem squareGridBelyi_edgeMidpoint_horiz {k : ℕ} (hk : 0 < k) :
    squareGridBelyi k (1 / (2 * (k : ℂ))) = 1 := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [squareGridBelyi_def, show (k : ℂ) * (1 / (2 * (k : ℂ))) = 1 / 2 by field_simp [hk_ne],
    ← squareGridBelyiConst_def, div_self squareGridBelyiConst_ne_zero]

/-- Vertical edge-midpoint normalization: for $k > 0$, $f_{i, k}(i/(2k)) = 1$. -/
theorem squareGridBelyi_edgeMidpoint_vert {k : ℕ} (hk : 0 < k) :
    squareGridBelyi k (Complex.I / (2 * (k : ℂ))) = 1 := by
  rw [show Complex.I / (2 * (k : ℂ)) = Complex.I * (1 / (2 * (k : ℂ))) by ring,
    squareGridBelyi_mul_I, squareGridBelyi_edgeMidpoint_horiz hk]

private theorem meromorphicOrderAt_weierstrassP_gaussian_natMul {k : ℕ} (hk : 0 < k) (z₀ : ℂ) :
    meromorphicOrderAt (fun z : ℂ ↦ ℘[gaussianPeriodPair] ((k : ℂ) * z)) z₀ =
      meromorphicOrderAt ℘[gaussianPeriodPair] ((k : ℂ) * z₀) := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hderiv : deriv (fun z : ℂ ↦ (k : ℂ) * z) z₀ ≠ 0 := by
    have hd : HasDerivAt (fun z : ℂ ↦ (k : ℂ) * z) (k : ℂ) z₀ := by
      simpa using (hasDerivAt_id z₀).const_mul (k : ℂ)
    rwa [hd.deriv]
  exact meromorphicOrderAt_comp_of_deriv_ne_zero (f := ℘[gaussianPeriodPair])
    (g := fun z : ℂ ↦ (k : ℂ) * z) (by fun_prop) hderiv

/-- At every vertex $(a + b i)/k$ of the $k \times k$ square grid ($k > 0$), `squareGridBelyi k`
has a zero of exact order $4$. -/
theorem meromorphicOrderAt_squareGridBelyi_vertex {k : ℕ} (hk : 0 < k) (a b : ℤ) :
    meromorphicOrderAt (squareGridBelyi k) (((a : ℂ) + (b : ℂ) * Complex.I) / (k : ℂ)) =
      (4 : ℤ) := by
  let z₀ : ℂ := ((a : ℂ) + (b : ℂ) * Complex.I) / (k : ℂ)
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hfun : squareGridBelyi k =
      (fun _ : ℂ ↦ squareGridBelyiConst) /
        (fun z : ℂ ↦ ℘[gaussianPeriodPair] ((k : ℂ) * z)) ^ 2 := by ext z; rfl
  have hm := meromorphic_weierstrassP_gaussian_natMul k z₀
  rw [hfun, meromorphicOrderAt_div (MeromorphicAt.const _ z₀) (hm.pow 2),
    meromorphicOrderAt_const, ite_eq_right squareGridBelyiConst_ne_zero,
    meromorphicOrderAt_pow hm, meromorphicOrderAt_weierstrassP_gaussian_natMul hk z₀,
    show (k : ℂ) * z₀ = (a : ℂ) + (b : ℂ) * Complex.I by dsimp [z₀]; field_simp [hk_ne],
    gaussianPeriodPair.order_weierstrassP _
      (by rw [gaussianPeriodPair_lattice, gaussianPeriodLattice_mem_iff]; exact ⟨a, b, rfl⟩)]
  decide

/-- At the face center $(1 + i)/(2k)$ of the $k \times k$ square grid ($k > 0$),
`squareGridBelyi k` has a pole of exact order $4$ (`meromorphicOrderAt = -4`). -/
theorem meromorphicOrderAt_squareGridBelyi_faceCenter {k : ℕ} (hk : 0 < k) :
    meromorphicOrderAt (squareGridBelyi k) ((1 + Complex.I) / (2 * (k : ℂ))) = (-4 : ℤ) := by
  let z₀ : ℂ := (1 + Complex.I) / (2 * (k : ℂ))
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hfun : squareGridBelyi k =
      (fun _ : ℂ ↦ squareGridBelyiConst) /
        (fun z : ℂ ↦ ℘[gaussianPeriodPair] ((k : ℂ) * z)) ^ 2 := by ext z; rfl
  have hm := meromorphic_weierstrassP_gaussian_natMul k z₀
  rw [hfun, meromorphicOrderAt_div (MeromorphicAt.const _ z₀) (hm.pow 2),
    meromorphicOrderAt_const, ite_eq_right squareGridBelyiConst_ne_zero,
    meromorphicOrderAt_pow hm, meromorphicOrderAt_weierstrassP_gaussian_natMul hk z₀,
    show (k : ℂ) * z₀ = (1 + Complex.I) / 2 by dsimp [z₀]; field_simp [hk_ne],
    meromorphicOrderAt_weierstrassP_gaussian_center]
  decide

/-- Edge-midpoint normalization constant $c = \wp_{e^{i\pi/3}}(1/2)^3 =
g_3(\langle 1, e^{i\pi/3} \rangle)/4$ for the triangular-grid Belyi function. -/
noncomputable def triangularBelyiConst : ℂ := ℘[triangularPeriodPair] (1 / 2) ^ 3

/-- Defining formula for `triangularBelyiConst`. -/
theorem triangularBelyiConst_def :
    triangularBelyiConst = ℘[triangularPeriodPair] (1 / 2) ^ 3 := (rfl)

/-- Identification $c = g_3(\langle 1, e^{i\pi/3} \rangle)/4$ for `triangularBelyiConst`. -/
theorem triangularBelyiConst_eq_g₃_div_four :
    triangularBelyiConst = triangularPeriodPair.g₃ / 4 := by
  rw [triangularBelyiConst_def]; linear_combination weierstrassP_triangular_half_cube / 4

/-- The normalization constant `triangularBelyiConst` is nonzero. -/
theorem triangularBelyiConst_ne_zero : triangularBelyiConst ≠ 0 :=
  pow_ne_zero 3 weierstrassP_triangular_half_ne_zero

/-- Explicit meromorphic Belyi function $f_\rho(z) = \wp_{e^{i\pi/3}}(1/2)^3 /
\wp_{e^{i\pi/3}}(z)^3$ associated to the triangular grid on
$\mathbb{C} / \langle 1, e^{i\pi/3} \rangle$. -/
noncomputable def triangularBelyi (z : ℂ) : ℂ :=
  triangularBelyiConst / ℘[triangularPeriodPair] z ^ 3

/-- Defining formula for `triangularBelyi`. -/
theorem triangularBelyi_def (z : ℂ) :
    triangularBelyi z = triangularBelyiConst / ℘[triangularPeriodPair] z ^ 3 := (rfl)

/-- `triangularBelyi` is meromorphic on $\mathbb{C}$. -/
theorem meromorphic_triangularBelyi : Meromorphic triangularBelyi :=
  (Meromorphic.const triangularBelyiConst).div (triangularPeriodPair.meromorphic_weierstrassP.pow)

/-- Periodicity of `triangularBelyi` with respect to `triangularPeriodLattice`. -/
theorem triangularBelyi_add_lattice (z : ℂ) {l : ℂ} (hl : l ∈ triangularPeriodLattice) :
    triangularBelyi (z + l) = triangularBelyi z := by
  let l' : triangularPeriodPair.lattice := ⟨l, by rwa [triangularPeriodPair_lattice]⟩
  change triangularBelyi (z + l'.1) = triangularBelyi z
  rw [triangularBelyi_def, triangularBelyi_def, triangularPeriodPair.weierstrassP_add_coe]

/-- Six-fold rotational invariance $f_\rho(e^{i\pi/3} z) = f_\rho(z)$ of `triangularBelyi`. -/
theorem triangularBelyi_mul_exp (z : ℂ) :
    triangularBelyi (Complex.exp (Complex.I * Real.pi / 3) * z) = triangularBelyi z := by
  rw [triangularBelyi_def, triangularBelyi_def, weierstrassP_triangular_mul_exp_cube]

/-- Edge-midpoint normalization $f_\rho(1/2) = 1$ of `triangularBelyi`. -/
theorem triangularBelyi_half : triangularBelyi (1 / 2) = 1 := by
  rw [triangularBelyi_def, ← triangularBelyiConst_def, div_self triangularBelyiConst_ne_zero]

/-- At every lattice point $l \in \langle 1, e^{i\pi/3} \rangle$, `triangularBelyi` has a zero of
exact order $6$. -/
theorem meromorphicOrderAt_triangularBelyi_lattice {l : ℂ} (hl : l ∈ triangularPeriodLattice) :
    meromorphicOrderAt triangularBelyi l = (6 : ℤ) := by
  have hl' : l ∈ triangularPeriodPair.lattice := by rwa [triangularPeriodPair_lattice]
  have hfun : triangularBelyi =
      (fun _ : ℂ ↦ triangularBelyiConst) / ℘[triangularPeriodPair] ^ 3 := by ext z; rfl
  have hm := triangularPeriodPair.meromorphic_weierstrassP l
  rw [hfun, meromorphicOrderAt_div (MeromorphicAt.const _ l) (hm.pow 3),
    meromorphicOrderAt_const, ite_eq_right triangularBelyiConst_ne_zero,
    meromorphicOrderAt_pow hm, triangularPeriodPair.order_weierstrassP l hl']
  decide

end MeromorphicBelyiFunctions

/-! ### 4. Complex Tori, Descended Belyi Maps, and Faithful Torus Actions -/

section ComplexTorusActions

/-- The Gaussian complex torus $\mathbb{C} / \langle 1, i \rangle$ uniformizing
`squareGridEllipticCurve ℂ` ($y^2 = x^3 + x$, $j = 1728$). -/
abbrev GaussianComplexTorus : Type := ℂ ⧸ gaussianPeriodLattice

/-- The Eisenstein complex torus $\mathbb{C} / \langle 1, e^{i\pi/3} \rangle$ uniformizing
`triangularEllipticCurve ℂ` ($y^2 = x^3 + 1$, $j = 0$). -/
abbrev TriangularComplexTorus : Type := ℂ ⧸ triangularPeriodLattice

/-- The $k \times k$ square-grid Belyi map descended to `GaussianComplexTorus`
($\mathbb{C} / \langle 1, i \rangle$). -/
noncomputable def squareGridTorusBelyi (k : ℕ) (x : GaussianComplexTorus) : ℂ :=
  Quotient.liftOn' x (squareGridBelyi k) fun z₁ z₂ hrel ↦ by
    have hmem : z₁ - z₂ ∈ gaussianPeriodLattice := (gaussianPeriodLattice.quotientRel_def).mp hrel
    rw [show z₁ = z₂ + (z₁ - z₂) by ring, squareGridBelyi_add_lattice k z₂ hmem]

/-- Defining evaluation of `squareGridTorusBelyi` on quotient classes `[z]`. -/
@[simp, grind =] theorem squareGridTorusBelyi_mk (k : ℕ) (z : ℂ) :
    squareGridTorusBelyi k (Submodule.Quotient.mk z) = squareGridBelyi k z := (rfl)

/-- The triangular-grid Belyi map descended to `TriangularComplexTorus`
($\mathbb{C} / \langle 1, e^{i\pi/3} \rangle$). -/
noncomputable def triangularTorusBelyi (x : TriangularComplexTorus) : ℂ :=
  Quotient.liftOn' x triangularBelyi fun z₁ z₂ hrel ↦ by
    have hmem : z₁ - z₂ ∈ triangularPeriodLattice :=
      (triangularPeriodLattice.quotientRel_def).mp hrel
    rw [show z₁ = z₂ + (z₁ - z₂) by ring, triangularBelyi_add_lattice z₂ hmem]

/-- Defining evaluation of `triangularTorusBelyi` on quotient classes `[z]`. -/
@[simp, grind =] theorem triangularTorusBelyi_mk (z : ℂ) :
    triangularTorusBelyi (Submodule.Quotient.mk z) = triangularBelyi z := (rfl)

private theorem gaussianPeriodLattice_mul_I_pow_mem (n : ℕ) {z : ℂ}
    (hz : z ∈ gaussianPeriodLattice) :
    Complex.I ^ n * z ∈ gaussianPeriodLattice := by
  induction n with
  | zero => simpa using hz
  | succ n ih => rw [pow_succ', mul_assoc]; exact gaussianPeriodLattice_mul_I_mem ih

private theorem complex_I_pow_mod_four (n : ℕ) : Complex.I ^ (n % 4) = Complex.I ^ n := by
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, hI4, one_pow, one_mul]

private noncomputable def torusGridTrans (k : ℕ) (q : ZMod k × ZMod k) : GaussianComplexTorus :=
  Submodule.Quotient.mk (((q.1.val : ℂ) + (q.2.val : ℂ) * Complex.I) / (k : ℂ))

private theorem torusGridTrans_intCast {k : ℕ} (hk : 0 < k) (a b : ℤ) :
    torusGridTrans k ((a : ZMod k), (b : ZMod k)) =
      Submodule.Quotient.mk (((a : ℂ) + (b : ℂ) * Complex.I) / (k : ℂ)) := by
  have : NeZero k := ⟨hk.ne'⟩
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [torusGridTrans, Submodule.Quotient.eq]
  have ha_eq : (((a : ZMod k).val : ℤ) : ZMod k) = (a : ZMod k) := by simp
  have hb_eq : (((b : ZMod k).val : ℤ) : ZMod k) = (b : ZMod k) := by simp
  obtain ⟨u, hu⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a ((a : ZMod k).val : ℤ) k).mp ha_eq.symm
  obtain ⟨v, hv⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub b ((b : ZMod k).val : ℤ) k).mp hb_eq.symm
  rw [gaussianPeriodLattice_mem_iff]
  refine ⟨u, v, ?_⟩
  have huC : (((a : ZMod k).val : ℂ) - (a : ℂ)) = (k : ℂ) * (u : ℂ) := by exact_mod_cast hu
  have hvC : (((b : ZMod k).val : ℂ) - (b : ℂ)) = (k : ℂ) * (v : ℂ) := by exact_mod_cast hv
  field_simp [hk_ne]
  linear_combination -huC - Complex.I * hvC

private theorem torusGridTrans_add {k : ℕ} (hk : 0 < k) (p q : ZMod k × ZMod k) :
    torusGridTrans k (p + q) = torusGridTrans k p + torusGridTrans k q := by
  have : NeZero k := ⟨hk.ne'⟩
  have hp : p = (((p.1.val : ℤ) : ZMod k), ((p.2.val : ℤ) : ZMod k)) := by ext <;> simp
  have hq : q = (((q.1.val : ℤ) : ZMod k), ((q.2.val : ℤ) : ZMod k)) := by ext <;> simp
  have hpq : p + q =
      ((((p.1.val : ℤ) + (q.1.val : ℤ) : ℤ) : ZMod k),
        (((p.2.val : ℤ) + (q.2.val : ℤ) : ℤ) : ZMod k)) := by
    conv_lhs => rw [hp, hq]
    exact Prod.ext (Int.cast_add _ _).symm (Int.cast_add _ _).symm
  rw [hpq, torusGridTrans_intCast hk]
  conv_rhs => rw [hp, hq, torusGridTrans_intCast hk, torusGridTrans_intCast hk]
  rw [← Submodule.Quotient.mk_add]
  congr 1; push_cast; ring

private noncomputable def torusRotI : GaussianComplexTorus →+ GaussianComplexTorus where
  toFun x := Quotient.liftOn' x (fun z ↦ Submodule.Quotient.mk (Complex.I * z)) fun z₁ z₂ hrel ↦ by
    rw [Submodule.Quotient.eq, show Complex.I * z₁ - Complex.I * z₂ = Complex.I * (z₁ - z₂) by ring]
    exact gaussianPeriodLattice_mul_I_mem ((gaussianPeriodLattice.quotientRel_def).mp hrel)
  map_zero' := by change Submodule.Quotient.mk (Complex.I * 0) = 0; simp
  map_add' x y := by
    induction x using Submodule.Quotient.induction_on with | _ z₁ =>
    induction y using Submodule.Quotient.induction_on with | _ z₂ =>
    rw [← Submodule.Quotient.mk_add]
    change Submodule.Quotient.mk (Complex.I * (z₁ + z₂)) =
      Submodule.Quotient.mk (Complex.I * z₁) + Submodule.Quotient.mk (Complex.I * z₂)
    rw [← Submodule.Quotient.mk_add, mul_add]

private theorem torusRotI_iterate_mk (n : ℕ) (z : ℂ) :
    (torusRotI^[n]) (Submodule.Quotient.mk z) = Submodule.Quotient.mk (Complex.I ^ n * z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change Submodule.Quotient.mk (Complex.I * (Complex.I ^ n * z)) = _
    rw [pow_succ', mul_assoc]

private theorem torusRotI_torusGridTrans {k : ℕ} (hk : 0 < k) (q : ZMod k × ZMod k) :
    torusRotI (torusGridTrans k q) =
      torusGridTrans k (TauCeti.TriangleGroup.latticeModRotOfSignature 2 4 k q) := by
  have : NeZero k := ⟨hk.ne'⟩
  have hq : q = (((q.1.val : ℤ) : ZMod k), ((q.2.val : ℤ) : ZMod k)) := by ext <;> simp
  have hrot : TauCeti.TriangleGroup.latticeModRotOfSignature 2 4 k q =
      (((-(q.2.val : ℤ) : ℤ) : ZMod k), ((q.1.val : ℤ) : ZMod k)) := by
    rw [TauCeti.TriangleGroup.latticeModRotOfSignature_two_four_apply]
    conv_lhs => rw [hq]
    exact Prod.ext (Int.cast_neg _).symm rfl
  rw [hrot, torusGridTrans_intCast hk]
  conv_lhs => rw [hq, torusGridTrans_intCast hk]
  change Submodule.Quotient.mk
      (Complex.I * ((((q.1.val : ℤ) : ℂ) + ((q.2.val : ℤ) : ℂ) * Complex.I) / (k : ℂ))) = _
  congr 1; push_cast
  calc Complex.I * (((q.1.val : ℂ) + (q.2.val : ℂ) * Complex.I) / (k : ℂ))
      = ((q.1.val : ℂ) * Complex.I + (q.2.val : ℂ) * Complex.I ^ 2) / (k : ℂ) := by ring
    _ = (-(q.2.val : ℂ) + (q.1.val : ℂ) * Complex.I) / (k : ℂ) := by rw [Complex.I_sq]; ring

private theorem torusRotI_iterate_torusGridTrans {k : ℕ} (hk : 0 < k) (n : ℕ)
    (q : ZMod k × ZMod k) :
    (torusRotI^[n]) (torusGridTrans k q) =
      torusGridTrans k (((n • TauCeti.TriangleGroup.latticeModRotOfSignature 2 4 k) :
        AddAut (ZMod k × ZMod k)) q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, torusRotI_torusGridTrans hk, succ_nsmul',
      AddAut.add_apply]

/-- Explicit action of `SquareGridGroup k` on `GaussianComplexTorus` sending
$((a, b), r)$ and $[z]$ to $[i^r z + (a + b i)/k]$. -/
noncomputable instance instSMulSquareGridGroupTorus (k : ℕ) :
    SMul (SquareGridGroup k) GaussianComplexTorus where
  smul g x :=
    Quotient.liftOn' x
      (fun z ↦
        Submodule.Quotient.mk
          (Complex.I ^ (Multiplicative.toAdd g.right).val * z +
            (((Multiplicative.toAdd g.left).1.val : ℂ) +
              ((Multiplicative.toAdd g.left).2.val : ℂ) * Complex.I) / (k : ℂ)))
      fun z₁ z₂ hrel ↦ by
        rw [Submodule.Quotient.eq]
        have hmem : z₁ - z₂ ∈ gaussianPeriodLattice :=
          (gaussianPeriodLattice.quotientRel_def).mp hrel
        have heq :
            (Complex.I ^ (Multiplicative.toAdd g.right).val * z₁ +
                (((Multiplicative.toAdd g.left).1.val : ℂ) +
                  ((Multiplicative.toAdd g.left).2.val : ℂ) * Complex.I) / (k : ℂ)) -
              (Complex.I ^ (Multiplicative.toAdd g.right).val * z₂ +
                (((Multiplicative.toAdd g.left).1.val : ℂ) +
                  ((Multiplicative.toAdd g.left).2.val : ℂ) * Complex.I) / (k : ℂ)) =
              Complex.I ^ (Multiplicative.toAdd g.right).val * (z₁ - z₂) := by ring
        rw [heq]
        exact gaussianPeriodLattice_mul_I_pow_mem _ hmem

/-- Quotient-representative evaluation of `SquareGridGroup k` acting on
`GaussianComplexTorus`. -/
@[simp, grind =] theorem squareGridTorus_smul_mk (k : ℕ) (g : SquareGridGroup k) (z : ℂ) :
    g • (Submodule.Quotient.mk z : GaussianComplexTorus) =
      Submodule.Quotient.mk
        (Complex.I ^ (Multiplicative.toAdd g.right).val * z +
          (((Multiplicative.toAdd g.left).1.val : ℂ) +
            ((Multiplicative.toAdd g.left).2.val : ℂ) * Complex.I) / (k : ℂ)) := (rfl)

private theorem squareGridTorus_smul_eq_rot_add_trans (k : ℕ) (g : SquareGridGroup k) (z : ℂ) :
    g • (Submodule.Quotient.mk z : GaussianComplexTorus) =
      (torusRotI^[(Multiplicative.toAdd g.right).val]) (Submodule.Quotient.mk z) +
        torusGridTrans k (Multiplicative.toAdd g.left) := by
  rw [squareGridTorus_smul_mk, torusRotI_iterate_mk, torusGridTrans, ← Submodule.Quotient.mk_add]

/-- The identity element of `SquareGridGroup k` acts trivially on `GaussianComplexTorus`. -/
theorem squareGridTorusAction_one_smul (k : ℕ) (x : GaussianComplexTorus) :
    (1 : SquareGridGroup k) • x = x := by
  induction x using Submodule.Quotient.induction_on with | _ z =>
  rw [squareGridTorus_smul_mk]; simp

/-- Group action associativity `(g₁ * g₂) • x = g₁ • (g₂ • x)` for `SquareGridGroup k` acting on
`GaussianComplexTorus` ($k > 0$). -/
theorem squareGridTorusAction_mul_smul {k : ℕ} (hk : 0 < k) (g₁ g₂ : SquareGridGroup k)
    (x : GaussianComplexTorus) : (g₁ * g₂) • x = g₁ • (g₂ • x) := by
  induction x using Submodule.Quotient.induction_on with | _ z =>
  let r₁ : ZMod 4 := Multiplicative.toAdd g₁.right
  let r₂ : ZMod 4 := Multiplicative.toAdd g₂.right
  let p₁ : ZMod k × ZMod k := Multiplicative.toAdd g₁.left
  let p₂ : ZMod k × ZMod k := Multiplicative.toAdd g₂.left
  have hright_val :
      (Multiplicative.toAdd (g₁ * g₂).right).val = (r₁.val + r₂.val) % 4 := by
    change (r₁ + r₂).val = (r₁.val + r₂.val) % 4
    exact ZMod.val_add r₁ r₂
  have hrot_mod : ∀ w : ℂ,
      (torusRotI^[(Multiplicative.toAdd (g₁ * g₂).right).val]) (Submodule.Quotient.mk w) =
        (torusRotI^[r₁.val]) ((torusRotI^[r₂.val]) (Submodule.Quotient.mk w)) := fun w ↦ by
    rw [torusRotI_iterate_mk, torusRotI_iterate_mk, torusRotI_iterate_mk, hright_val,
      complex_I_pow_mod_four, pow_add, mul_assoc]
  have hleft : Multiplicative.toAdd (g₁ * g₂).left =
      p₁ + ((r₁.val • TauCeti.TriangleGroup.latticeModRotOfSignature 2 4 k) :
        AddAut (ZMod k × ZMod k)) p₂ := by
    rw [SemidirectProduct.mul_left, toAdd_mul]
    have hg₂l : g₂.left = Multiplicative.ofAdd p₂ := (ofAdd_toAdd _).symm
    rw [hg₂l, TauCeti.TriangleGroup.wallpaperModActOfEuclidean_apply, toAdd_ofAdd]
    rfl
  have hg₂_mk : g₂ • (Submodule.Quotient.mk z : GaussianComplexTorus) =
      Submodule.Quotient.mk
        (Complex.I ^ r₂.val * z + ((p₂.1.val : ℂ) + (p₂.2.val : ℂ) * Complex.I) / (k : ℂ)) := rfl
  rw [squareGridTorus_smul_eq_rot_add_trans k (g₁ * g₂) z, hrot_mod z, hleft,
    torusGridTrans_add hk, ← torusRotI_iterate_torusGridTrans hk, hg₂_mk,
    squareGridTorus_smul_eq_rot_add_trans k g₁]
  have hmap : ∀ n : ℕ, ∀ a b : GaussianComplexTorus,
      (torusRotI^[n]) (a + b) = (torusRotI^[n]) a + (torusRotI^[n]) b := fun n a b ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih, map_add]
  have hdecomp :
      (Submodule.Quotient.mk
          (Complex.I ^ r₂.val * z +
            ((p₂.1.val : ℂ) + (p₂.2.val : ℂ) * Complex.I) / (k : ℂ)) : GaussianComplexTorus) =
        (torusRotI^[r₂.val]) (Submodule.Quotient.mk z) + torusGridTrans k p₂ := by
    rw [torusRotI_iterate_mk, torusGridTrans, ← Submodule.Quotient.mk_add]
  rw [hdecomp, hmap]
  change (torusRotI^[r₁.val]) ((torusRotI^[r₂.val]) (Submodule.Quotient.mk z)) +
      (torusGridTrans k p₁ + (torusRotI^[r₁.val]) (torusGridTrans k p₂)) =
    (torusRotI^[r₁.val]) ((torusRotI^[r₂.val]) (Submodule.Quotient.mk z)) +
      (torusRotI^[r₁.val]) (torusGridTrans k p₂) + torusGridTrans k p₁
  abel

/-- `MulAction` instance for `SquareGridGroup k` acting on `GaussianComplexTorus` when `NeZero k`.
-/
noncomputable instance instMulActionSquareGridGroupTorus (k : ℕ) [NeZero k] :
    MulAction (SquareGridGroup k) GaussianComplexTorus where
  one_smul := squareGridTorusAction_one_smul k
  mul_smul := squareGridTorusAction_mul_smul (NeZero.pos k)

private theorem complex_re_im_ofReal_add_mul_I (x y : ℝ) :
    ((x : ℂ) + (y : ℂ) * Complex.I).re = x ∧ ((x : ℂ) + (y : ℂ) * Complex.I).im = y :=
  ⟨by simp, by simp⟩

private theorem eq_one_of_forall_smul_eq_squareGridTorus {k : ℕ} (hk : 0 < k)
    {g : SquareGridGroup k} (hg : ∀ x : GaussianComplexTorus, g • x = x) : g = 1 := by
  have : NeZero k := ⟨hk.ne'⟩
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  let p : ZMod k × ZMod k := Multiplicative.toAdd g.left
  have h0 := hg (Submodule.Quotient.mk 0)
  rw [squareGridTorus_smul_mk, mul_zero, zero_add, Submodule.Quotient.mk_zero,
    Submodule.Quotient.mk_eq_zero, gaussianPeriodLattice_mem_iff] at h0
  obtain ⟨a, b, hab⟩ := h0
  have hab_mul : (((k : ℝ) * (a : ℝ) : ℝ) : ℂ) + (((k : ℝ) * (b : ℝ) : ℝ) : ℂ) * Complex.I =
      ((p.1.val : ℝ) : ℂ) + ((p.2.val : ℝ) : ℂ) * Complex.I := by
    have h1 : (k : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) =
        (p.1.val : ℂ) + (p.2.val : ℂ) * Complex.I := by
      dsimp only [p]; rw [hab]; field_simp [hk_ne]
    push_cast; linear_combination h1
  have ha_int : (k : ℤ) * a = (p.1.val : ℤ) := by
    have hre : (k : ℝ) * (a : ℝ) = (p.1.val : ℝ) := by
      have h := congrArg Complex.re hab_mul
      rwa [(complex_re_im_ofReal_add_mul_I _ _).1, (complex_re_im_ofReal_add_mul_I _ _).1] at h
    exact_mod_cast hre
  have hb_int : (k : ℤ) * b = (p.2.val : ℤ) := by
    have him : (k : ℝ) * (b : ℝ) = (p.2.val : ℝ) := by
      have h := congrArg Complex.im hab_mul
      rwa [(complex_re_im_ofReal_add_mul_I _ _).2, (complex_re_im_ofReal_add_mul_I _ _).2] at h
    exact_mod_cast him
  have hp1 : p.1 = 0 := by
    have hcast := congrArg (Int.cast : ℤ → ZMod k) ha_int
    simpa using hcast.symm
  have hp2 : p.2 = 0 := by
    have hcast := congrArg (Int.cast : ℤ → ZMod k) hb_int
    simpa using hcast.symm
  have hg_left : g.left = 1 := Multiplicative.toAdd.injective (Prod.ext hp1 hp2)
  have hthird := hg (Submodule.Quotient.mk (1 / 3 : ℂ))
  rw [squareGridTorus_smul_mk, hg_left] at hthird
  have hl1 : (Multiplicative.toAdd (1 : Multiplicative (ZMod k × ZMod k))).1.val = 0 := by simp
  have hl2 : (Multiplicative.toAdd (1 : Multiplicative (ZMod k × ZMod k))).2.val = 0 := by simp
  rw [hl1, hl2] at hthird
  simp only [Nat.cast_zero, zero_mul, add_zero, zero_div, Submodule.Quotient.eq,
    gaussianPeriodLattice_mem_iff] at hthird
  obtain ⟨u, v, huv⟩ := hthird
  have hlcm : NeZero (Nat.lcm (Nat.lcm 2 4) 4) := ⟨by decide⟩
  have hlt : (Multiplicative.toAdd g.right).val < 4 := by
    change (Multiplicative.toAdd g.right).val < Nat.lcm (Nat.lcm 2 4) 4
    exact ZMod.val_lt _
  have hval0 : (Multiplicative.toAdd g.right).val = 0 := by
    set m : ℕ := (Multiplicative.toAdd g.right).val
    interval_cases m
    · rfl
    · exfalso
      have hre : (u : ℝ) = -(3⁻¹ : ℝ) := by
        simpa [pow_one, Complex.I_re] using congrArg Complex.re huv
      have hu3 : 3 * u = -1 := by exact_mod_cast (show 3 * (u : ℝ) = -1 by linarith)
      omega
    · exfalso
      rw [Complex.I_sq] at huv
      have hre : (u : ℝ) = -(3⁻¹ : ℝ) - (3⁻¹ : ℝ) := by simpa using congrArg Complex.re huv
      have hu3 : 3 * u = -2 := by exact_mod_cast (show 3 * (u : ℝ) = -2 by linarith)
      omega
    · exfalso
      have hI3 : Complex.I ^ 3 = -Complex.I := by
        calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
          _ = -Complex.I := by rw [Complex.I_sq]; ring
      rw [hI3] at huv
      have hre : (u : ℝ) = -(3⁻¹ : ℝ) := by simpa using congrArg Complex.re huv
      have hu3 : 3 * u = -1 := by exact_mod_cast (show 3 * (u : ℝ) = -1 by linarith)
      omega
  have hr0 : Multiplicative.toAdd g.right = 0 := by
    have hcast : ((Multiplicative.toAdd g.right).val : ZMod (Nat.lcm (Nat.lcm 2 4) 4)) =
        Multiplicative.toAdd g.right := ZMod.natCast_zmod_val _
    rw [← hcast, hval0, Nat.cast_zero]
  have hg_right : g.right = 1 := Multiplicative.toAdd.injective hr0
  exact SemidirectProduct.ext hg_left hg_right

/-- For $k > 0$, `SquareGridGroup k` acts faithfully on `GaussianComplexTorus`
($\mathbb{C} / \langle 1, i \rangle$). -/
theorem squareGridTorusAction_faithful {k : ℕ} (hk : 0 < k) {g₁ g₂ : SquareGridGroup k}
    (h : ∀ x : GaussianComplexTorus, g₁ • x = g₂ • x) : g₁ = g₂ := by
  have : NeZero k := ⟨hk.ne'⟩
  have hfix : ∀ x : GaussianComplexTorus, (g₁⁻¹ * g₂) • x = x := fun x ↦ by
    rw [mul_smul, ← h x, inv_smul_smul]
  exact inv_mul_eq_one.mp (eq_one_of_forall_smul_eq_squareGridTorus hk hfix)

/-- `FaithfulSMul` instance for `SquareGridGroup k` acting on `GaussianComplexTorus` when
`NeZero k`. -/
instance instFaithfulSMulSquareGridGroupTorus (k : ℕ) [NeZero k] :
    FaithfulSMul (SquareGridGroup k) GaussianComplexTorus where
  eq_of_smul_eq_smul h := squareGridTorusAction_faithful (NeZero.pos k) h

private theorem squareGridBelyi_mul_I_pow (k n : ℕ) (z : ℂ) :
    squareGridBelyi k (Complex.I ^ n * z) = squareGridBelyi k z := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, squareGridBelyi_mul_I, ih]

/-- For $k > 0$, the descended Belyi map `squareGridTorusBelyi k` on `GaussianComplexTorus` is
invariant under the entire `SquareGridGroup k` action. -/
@[simp, grind =] theorem squareGridTorusBelyi_smul {k : ℕ} (hk : 0 < k) (g : SquareGridGroup k)
    (x : GaussianComplexTorus) :
    squareGridTorusBelyi k (g • x) = squareGridTorusBelyi k x := by
  induction x using Submodule.Quotient.induction_on with | _ z =>
  rw [squareGridTorus_smul_mk, squareGridTorusBelyi_mk, squareGridTorusBelyi_mk]
  have hsub := squareGridBelyi_add_subgrid hk
    ((Multiplicative.toAdd g.left).1.val : ℤ)
    ((Multiplicative.toAdd g.left).2.val : ℤ)
    (Complex.I ^ (Multiplicative.toAdd g.right).val * z)
  simp only [Int.cast_natCast] at hsub
  rw [hsub, squareGridBelyi_mul_I_pow]

/-- Action of the modulo-$n$ regular polyhedron group `polyhedronGroup (ZMod n) 0 (-1)` ($n \ge 3$)
on `GaussianComplexTorus` ($\mathbb{C} / \langle 1, i \rangle$) transported across
`polyhedronGroupG44ZModEquiv hn`. -/
noncomputable def g44ZModTorusSmul {n : ℕ} (hn : 3 ≤ n)
    (g : polyhedronGroup (ZMod n) 0 (-1)) (x : GaussianComplexTorus) : GaussianComplexTorus :=
  polyhedronGroupG44ZModEquiv hn g • x

/-- Defining formula for `g44ZModTorusSmul`. -/
theorem g44ZModTorusSmul_def {n : ℕ} (hn : 3 ≤ n)
    (g : polyhedronGroup (ZMod n) 0 (-1)) (x : GaussianComplexTorus) :
    g44ZModTorusSmul hn g x = polyhedronGroupG44ZModEquiv hn g • x := (rfl)

/-- Identity action law `g44ZModTorusSmul hn 1 x = x` for $n \ge 3$. -/
@[simp, grind =] theorem g44ZModTorusSmul_one {n : ℕ} (hn : 3 ≤ n) (x : GaussianComplexTorus) :
    g44ZModTorusSmul hn 1 x = x := by
  rw [g44ZModTorusSmul_def, map_one, squareGridTorusAction_one_smul]

/-- Multiplicative associativity of `g44ZModTorusSmul` on `GaussianComplexTorus` for all
$n \ge 3$. -/
theorem g44ZModTorusSmul_mul {n : ℕ} (hn : 3 ≤ n)
    (g₁ g₂ : polyhedronGroup (ZMod n) 0 (-1)) (x : GaussianComplexTorus) :
    g44ZModTorusSmul hn (g₁ * g₂) x = g44ZModTorusSmul hn g₁ (g44ZModTorusSmul hn g₂ x) := by
  rw [g44ZModTorusSmul_def, map_mul, squareGridTorusAction_mul_smul (gridSideLength_pos hn),
    ← g44ZModTorusSmul_def, ← g44ZModTorusSmul_def]

/-- Bundled `MulAction` of `polyhedronGroup (ZMod n) 0 (-1)` on `GaussianComplexTorus` for
$n \ge 3$. -/
@[instance_reducible]
noncomputable def g44ZModTorusMulAction {n : ℕ} (hn : 3 ≤ n) :
    MulAction (polyhedronGroup (ZMod n) 0 (-1)) GaussianComplexTorus where
  smul := g44ZModTorusSmul hn
  one_smul := g44ZModTorusSmul_one hn
  mul_smul := g44ZModTorusSmul_mul hn

/-- For every $n \ge 3$, the modulo-$n$ polyhedron group `polyhedronGroup (ZMod n) 0 (-1)` acts
faithfully on the Gaussian complex torus $\mathbb{C} / \langle 1, i \rangle$. -/
theorem g44ZModTorusSmul_faithful {n : ℕ} (hn : 3 ≤ n)
    {g₁ g₂ : polyhedronGroup (ZMod n) 0 (-1)}
    (h : ∀ x : GaussianComplexTorus, g44ZModTorusSmul hn g₁ x = g44ZModTorusSmul hn g₂ x) :
    g₁ = g₂ :=
  (polyhedronGroupG44ZModEquiv hn).injective
    (squareGridTorusAction_faithful (gridSideLength_pos hn) h)

/-- For every $n \ge 3$, the descended Weierstrass Belyi map
`squareGridTorusBelyi (gridSideLength n)` on $\mathbb{C} / \langle 1, i \rangle$ is invariant under
the action of `polyhedronGroup (ZMod n) 0 (-1)`. -/
@[simp, grind =] theorem squareGridTorusBelyi_g44ZModTorusSmul {n : ℕ} (hn : 3 ≤ n)
    (g : polyhedronGroup (ZMod n) 0 (-1)) (x : GaussianComplexTorus) :
    squareGridTorusBelyi (gridSideLength n) (g44ZModTorusSmul hn g x) =
      squareGridTorusBelyi (gridSideLength n) x :=
  squareGridTorusBelyi_smul (gridSideLength_pos hn) (polyhedronGroupG44ZModEquiv hn g) x

/-- Under `g44ZModTorusSmul`, the matrix face-rotation generator `rotF (ZMod n) 0` ($n \ge 3$) acts
on `GaussianComplexTorus` by the $90^\circ$ complex multiplication $[z] \mapsto [i z]$. -/
theorem g44ZModTorusSmul_rotF_mk {n : ℕ} (hn : 3 ≤ n) (z : ℂ) :
    g44ZModTorusSmul hn ⟨rotF (ZMod n) 0, rotF_mem_polyhedronGroup (ZMod n) 0 (-1)⟩
        (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (Complex.I * z) := by
  rw [g44ZModTorusSmul_def, polyhedronGroupG44ZModEquiv_rotF hn, squareGridTorus_smul_mk]
  have hval1 : ((1 : ZMod (Nat.lcm (Nat.lcm 2 4) 4))).val = 1 := by decide
  simp [hval1]

end ComplexTorusActions

end Papers.arxiv_2304_03345

end
