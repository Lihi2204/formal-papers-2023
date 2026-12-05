module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Anghelina, Radu Miculescu, "Covers
   of fractal interpolation surfaces with finite families of octahedrons", arXiv:2311.09512v1,
   https://arxiv.org/abs/2311.09512. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Bilinear Skew-Product Maps, Weighted Metric $\rho$, and Octahedrons

This module provides the bilinear skew-product map algebra, weighted $\ell^1$ metric $\rho$, and
octahedron geometry used in Section 4 (*Fractal interpolation surfaces*) and Appendix Algorithms
2–4 of Bogdan Anghelina and Radu Miculescu, *"Covers of fractal interpolation surfaces with finite
families of octahedrons"* (`arXiv:2311.09512v1`):

1. **Bilinear skew-product maps and Appendix Algorithm 3 (`comp2`)**:
   - `Papers.arxiv_2311_09512.BilinearSkewCoeffs`,
     `Papers.arxiv_2311_09512.evalBilinearSkew`,
     `Papers.arxiv_2311_09512.compBilinearSkew`, and
     `Papers.arxiv_2311_09512.evalBilinearSkew_compBilinearSkew`: the 9-parameter bilinear
     skew-product map $F(x, y, z) = (a x + b, c y + d, e x + f y + g z + \alpha x y + \beta)$ and
     the exact algebraic composition law of Algorithm 3 (`comp2`).
   - `Papers.arxiv_2311_09512.fixedPointBilinearSkew`,
     `Papers.arxiv_2311_09512.evalBilinearSkew_fixedPointBilinearSkew`, and
     `Papers.arxiv_2311_09512.evalBilinearSkew_eq_self_iff`: the explicit fixed point formula
     (Section 4, lines 368–391, and Algorithm 2 `fixPT`).
2. **Weighted metric $\rho$ and octahedrons $O[(x_0, y_0, z_0), r]$**:
   - `Papers.arxiv_2311_09512.rhoDist` and `Papers.arxiv_2311_09512.RhoSpace`: the complete
     metric space $(\mathbb{R}^3, \rho)$ with
     $\rho((x, y, z), (x', y', z')) = |x - x'| + |y - y'| + \theta |z - z'|$ ($\theta > 0$).
   - `Papers.arxiv_2311_09512.octahedron`, `Papers.arxiv_2311_09512.octahedronVertex`,
     `Papers.arxiv_2311_09512.rhoDist_octahedronVertex`,
     `Papers.arxiv_2311_09512.octahedronVertex_mem_octahedron`, and
     `Papers.arxiv_2311_09512.octahedron_eq_convexHull_vertices`: closed $\rho$-balls
     $O[(x_0, y_0, z_0), r]$ identified as the convex hull of their six vertices
     $V_1, \dots, V_6$ (Section 4, lines 393–408, and Algorithm 4 `vertices`).
-/

public section

namespace Papers.arxiv_2311_09512

open Set Filter Metric
open scoped NNReal Topology

/-! ## Bilinear Skew-Product Maps, Fixed Points, and Algorithm 3 (`comp2`) -/

section BilinearSkewMaps

/-- The 9 coefficients $(a, b, c, d, e, f, g, \alpha, \beta)$ of a bilinear skew-product map
$F(x, y, z) = (a x + b, c y + d, e x + f y + g z + \alpha x y + \beta)$ on $\mathbb{R}^3$
(Section 4, line 231, and Appendix Algorithms 1–3). -/
@[ext]
structure BilinearSkewCoeffs where
  /-- Horizontal scaling coefficient $a$ in the $x$-coordinate. -/
  a : ℝ
  /-- Horizontal translation coefficient $b$ in the $x$-coordinate. -/
  b : ℝ
  /-- Horizontal scaling coefficient $c$ in the $y$-coordinate. -/
  c : ℝ
  /-- Horizontal translation coefficient $d$ in the $y$-coordinate. -/
  d : ℝ
  /-- Linear $x$-coefficient $e$ in the vertical coordinate. -/
  e : ℝ
  /-- Linear $y$-coefficient $f$ in the vertical coordinate. -/
  f : ℝ
  /-- Vertical scaling factor $g$ in the $z$-coordinate. -/
  g : ℝ
  /-- Bilinear $x y$-coefficient $\alpha$ in the vertical coordinate. -/
  α : ℝ
  /-- Constant translation term $\beta$ in the vertical coordinate. -/
  β : ℝ

/-- Evaluation of a 9-parameter bilinear skew-product map on $\mathbb{R} \times \mathbb{R} \times
\mathbb{R}$ (Section 4, line 231):
$F(x, y, z) = (a x + b,\; c y + d,\; e x + f y + g z + \alpha x y + \beta)$. -/
@[expose]
def evalBilinearSkew (C : BilinearSkewCoeffs) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (C.a * p.1 + C.b, C.c * p.2.1 + C.d,
    C.e * p.1 + C.f * p.2.1 + C.g * p.2.2 + C.α * p.1 * p.2.1 + C.β)

/-- Pointwise evaluation of `evalBilinearSkew`. -/
@[simp]
lemma evalBilinearSkew_apply (C : BilinearSkewCoeffs) (x y z : ℝ) :
    evalBilinearSkew C (x, y, z) =
      (C.a * x + C.b, C.c * y + C.d,
        C.e * x + C.f * y + C.g * z + C.α * x * y + C.β) := by
  rfl

/-- **Appendix Algorithm 3 (`comp2`, lines 742–763)**: Algebraic composition of two 9-parameter
bilinear skew-product coefficient tuples $C_1$ and $C_2$. -/
@[expose]
def compBilinearSkew (C₁ C₂ : BilinearSkewCoeffs) : BilinearSkewCoeffs where
  a := C₁.a * C₂.a
  b := C₁.a * C₂.b + C₁.b
  c := C₁.c * C₂.c
  d := C₁.c * C₂.d + C₁.d
  e := C₁.e * C₂.a + C₁.g * C₂.e + C₁.α * C₂.a * C₂.d
  f := C₁.f * C₂.c + C₁.g * C₂.f + C₁.α * C₂.b * C₂.c
  g := C₁.g * C₂.g
  α := C₁.α * C₂.a * C₂.c + C₁.g * C₂.α
  β := C₁.e * C₂.b + C₁.f * C₂.d + C₁.α * C₂.b * C₂.d + C₁.g * C₂.β + C₁.β

/-- **Correctness of Appendix Algorithm 3 (`comp2`, lines 743–763)**: Evaluating
`compBilinearSkew C₁ C₂` at any point $p \in \mathbb{R}^3$ equals the composition
`evalBilinearSkew C₁ (evalBilinearSkew C₂ p)`. -/
theorem evalBilinearSkew_compBilinearSkew (C₁ C₂ : BilinearSkewCoeffs) (p : ℝ × ℝ × ℝ) :
    evalBilinearSkew (compBilinearSkew C₁ C₂) p =
      evalBilinearSkew C₁ (evalBilinearSkew C₂ p) := by
  rcases p with ⟨x, y, z⟩
  ext <;> dsimp [evalBilinearSkew, compBilinearSkew] <;> ring

/-- Explicit fixed point formula for a bilinear skew-product map (Section 4, lines 383–390, and
Appendix Algorithm 2 `fixPT`, lines 703–713):
$$\gamma = \left(\frac{b}{1 - a},\; \frac{d}{1 - c},\;
  \frac{1}{1 - g}\left[e\frac{b}{1 - a} + f\frac{d}{1 - c} +
  \alpha\frac{b d}{(1 - a)(1 - c)} + \beta\right]\right).$$ -/
noncomputable def fixedPointBilinearSkew (C : BilinearSkewCoeffs) : ℝ × ℝ × ℝ :=
  let x₀ := C.b / (1 - C.a)
  let y₀ := C.d / (1 - C.c)
  (x₀, y₀,
    (1 / (1 - C.g)) *
      (C.e * x₀ + C.f * y₀ + C.α * (C.b * C.d / ((1 - C.a) * (1 - C.c))) + C.β))

/-- Definitional unfolding of `fixedPointBilinearSkew`. -/
lemma fixedPointBilinearSkew_def (C : BilinearSkewCoeffs) :
    fixedPointBilinearSkew C =
      (C.b / (1 - C.a), C.d / (1 - C.c),
        (1 / (1 - C.g)) *
          (C.e * (C.b / (1 - C.a)) + C.f * (C.d / (1 - C.c)) +
            C.α * (C.b * C.d / ((1 - C.a) * (1 - C.c))) + C.β)) := by
  rfl

/-- **Section 4 fixed-point derivation (lines 371–390)**: When $a \ne 1$, $c \ne 1$, and $g \ne 1$,
`fixedPointBilinearSkew C` is a fixed point of `evalBilinearSkew C`. -/
theorem evalBilinearSkew_fixedPointBilinearSkew {C : BilinearSkewCoeffs}
    (ha : 1 - C.a ≠ 0) (hc : 1 - C.c ≠ 0) (hg : 1 - C.g ≠ 0) :
    evalBilinearSkew C (fixedPointBilinearSkew C) = fixedPointBilinearSkew C := by
  rw [fixedPointBilinearSkew_def, evalBilinearSkew_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · field_simp [ha]; ring
  · field_simp [hc]; ring
  · rw [div_mul_eq_div_div]
    field_simp [ha, hc, hg]
    ring

/-- **Section 4 fixed-point uniqueness (lines 374–390)**: When $a \ne 1$, $c \ne 1$, and $g \ne 1$,
$p \in \mathbb{R}^3$ is a fixed point of `evalBilinearSkew C` if and only if
$p = \text{fixedPointBilinearSkew } C$. -/
theorem evalBilinearSkew_eq_self_iff {C : BilinearSkewCoeffs}
    (ha : 1 - C.a ≠ 0) (hc : 1 - C.c ≠ 0) (hg : 1 - C.g ≠ 0) {p : ℝ × ℝ × ℝ} :
    evalBilinearSkew C p = p ↔ p = fixedPointBilinearSkew C := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ hp ▸ evalBilinearSkew_fixedPointBilinearSkew ha hc hg⟩
  rcases p with ⟨x, y, z⟩
  rw [evalBilinearSkew_apply, Prod.mk.injEq, Prod.mk.injEq] at hp
  rcases hp with ⟨hx, hy, hz⟩
  have hx' : x = C.b / (1 - C.a) := by
    rw [eq_div_iff ha]
    linarith
  have hy' : y = C.d / (1 - C.c) := by
    rw [eq_div_iff hc]
    linarith
  have hz' : z = (1 / (1 - C.g)) *
      (C.e * (C.b / (1 - C.a)) + C.f * (C.d / (1 - C.c)) +
        C.α * (C.b * C.d / ((1 - C.a) * (1 - C.c))) + C.β) := by
    have hz1 : z * (1 - C.g) = C.e * x + C.f * y + C.α * x * y + C.β := by linarith
    rw [hx', hy'] at hz1
    calc z = z * (1 - C.g) / (1 - C.g) := by rw [mul_div_cancel_right₀ z hg]
      _ = (C.e * (C.b / (1 - C.a)) + C.f * (C.d / (1 - C.c)) +
            C.α * (C.b / (1 - C.a)) * (C.d / (1 - C.c)) + C.β) / (1 - C.g) := by rw [hz1]
      _ = (1 / (1 - C.g)) *
            (C.e * (C.b / (1 - C.a)) + C.f * (C.d / (1 - C.c)) +
              C.α * (C.b * C.d / ((1 - C.a) * (1 - C.c))) + C.β) := by
          rw [← div_mul_div_comm]
          ring
  rw [fixedPointBilinearSkew_def]
  exact Prod.ext hx' (Prod.ext hy' hz')

end BilinearSkewMaps

/-! ## Weighted Metric $\rho$ on $\mathbb{R}^3$ and Octahedrons $O[(x_0, y_0, z_0), r]$ -/

section RhoMetricAndOctahedrons

/-- The weighted $\ell^1$ distance $\rho : \mathbb{R}^3 \times \mathbb{R}^3 \to \mathbb{R}$
(Section 4, line 335):
$\rho((x, y, z), (x', y', z')) = |x - x'| + |y - y'| + \theta |z - z'|$. -/
@[expose]
def rhoDist (θ : ℝ) (u v : ℝ × ℝ × ℝ) : ℝ :=
  |u.1 - v.1| + |u.2.1 - v.2.1| + θ * |u.2.2 - v.2.2|

/-- Definitional unfolding of `rhoDist`. -/
lemma rhoDist_def (θ : ℝ) (u v : ℝ × ℝ × ℝ) :
    rhoDist θ u v = |u.1 - v.1| + |u.2.1 - v.2.1| + θ * |u.2.2 - v.2.2| := by
  rfl

/-- Pointwise formula for `rhoDist`. -/
@[simp]
lemma rhoDist_apply (θ : ℝ) (x y z x' y' z' : ℝ) :
    rhoDist θ (x, y, z) (x', y', z') = |x - x'| + |y - y'| + θ * |z - z'| := by
  rfl

/-- `rhoDist θ u u = 0`. -/
@[simp]
lemma rhoDist_self (θ : ℝ) (u : ℝ × ℝ × ℝ) : rhoDist θ u u = 0 := by
  rcases u with ⟨x, y, z⟩
  simp [rhoDist]

/-- Symmetry of `rhoDist`: $\rho(u, v) = \rho(v, u)$. -/
lemma rhoDist_comm (θ : ℝ) (u v : ℝ × ℝ × ℝ) : rhoDist θ u v = rhoDist θ v u := by
  rcases u with ⟨x, y, z⟩
  rcases v with ⟨x', y', z'⟩
  simp only [rhoDist_apply, abs_sub_comm]

/-- Nonnegativity of `rhoDist θ` when $\theta \ge 0$. -/
lemma rhoDist_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (u v : ℝ × ℝ × ℝ) : 0 ≤ rhoDist θ u v := by
  rcases u with ⟨x, y, z⟩
  rcases v with ⟨x', y', z'⟩
  simp only [rhoDist_apply]
  positivity

/-- Triangle inequality for `rhoDist θ` when $\theta \ge 0$. -/
lemma rhoDist_triangle {θ : ℝ} (hθ : 0 ≤ θ) (u v w : ℝ × ℝ × ℝ) :
    rhoDist θ u w ≤ rhoDist θ u v + rhoDist θ v w := by
  rcases u with ⟨x₁, y₁, z₁⟩
  rcases v with ⟨x₂, y₂, z₂⟩
  rcases w with ⟨x₃, y₃, z₃⟩
  simp only [rhoDist_apply]
  have hx : |x₁ - x₃| ≤ |x₁ - x₂| + |x₂ - x₃| := abs_sub_le x₁ x₂ x₃
  have hy : |y₁ - y₃| ≤ |y₁ - y₂| + |y₂ - y₃| := abs_sub_le y₁ y₂ y₃
  have hz : θ * |z₁ - z₃| ≤ θ * (|z₁ - z₂| + |z₂ - z₃|) :=
    mul_le_mul_of_nonneg_left (abs_sub_le z₁ z₂ z₃) hθ
  linarith

/-- Definite separation for `rhoDist θ` when $\theta > 0$: $\rho(u, v) = 0 \iff u = v$. -/
lemma rhoDist_eq_zero_iff {θ : ℝ} (hθ : 0 < θ) {u v : ℝ × ℝ × ℝ} :
    rhoDist θ u v = 0 ↔ u = v := by
  rcases u with ⟨x, y, z⟩
  rcases v with ⟨x', y', z'⟩
  simp only [rhoDist_apply, Prod.mk.injEq]
  constructor
  · intro h
    have hx : |x - x'| = 0 := by
      nlinarith [abs_nonneg (x - x'), abs_nonneg (y - y'), abs_nonneg (z - z')]
    have hy : |y - y'| = 0 := by
      nlinarith [abs_nonneg (x - x'), abs_nonneg (y - y'), abs_nonneg (z - z')]
    have hz : |z - z'| = 0 := by
      nlinarith [abs_nonneg (x - x'), abs_nonneg (y - y'), abs_nonneg (z - z')]
    exact ⟨sub_eq_zero.mp (abs_eq_zero.mp hx),
      sub_eq_zero.mp (abs_eq_zero.mp hy),
      sub_eq_zero.mp (abs_eq_zero.mp hz)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp

/-- Upper comparison between `rhoDist θ` and the standard product metric `dist` on
$\mathbb{R} \times \mathbb{R} \times \mathbb{R}$. -/
lemma rhoDist_le_mul_dist {θ : ℝ} (hθ : 0 ≤ θ) (u v : ℝ × ℝ × ℝ) :
    rhoDist θ u v ≤ (2 + θ) * dist u v := by
  rcases u with ⟨x, y, z⟩
  rcases v with ⟨x', y', z'⟩
  have h1 : |x - x'| ≤ dist (x, y, z) (x', y', z') := by
    rw [← Real.dist_eq]
    exact le_max_left (dist x x') (dist (y, z) (y', z'))
  have h2 : |y - y'| ≤ dist (x, y, z) (x', y', z') := by
    rw [← Real.dist_eq]
    have : dist (y, z) (y', z') ≤ dist (x, y, z) (x', y', z') := le_max_right _ _
    exact (le_max_left (dist y y') (dist z z')).trans this
  have h3 : |z - z'| ≤ dist (x, y, z) (x', y', z') := by
    rw [← Real.dist_eq]
    have : dist (y, z) (y', z') ≤ dist (x, y, z) (x', y', z') := le_max_right _ _
    exact (le_max_right (dist y y') (dist z z')).trans this
  simp only [rhoDist_apply]
  nlinarith

/-- Lower comparison between `dist` on $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ and
`rhoDist θ` when $\theta > 0$. -/
lemma dist_le_mul_rhoDist {θ : ℝ} (hθ : 0 < θ) (u v : ℝ × ℝ × ℝ) :
    dist u v ≤ max 1 θ⁻¹ * rhoDist θ u v := by
  rcases u with ⟨x, y, z⟩
  rcases v with ⟨x', y', z'⟩
  have hmax1 : 1 ≤ max 1 θ⁻¹ := le_max_left 1 θ⁻¹
  have hmax2 : θ⁻¹ ≤ max 1 θ⁻¹ := le_max_right 1 θ⁻¹
  have hmax_pos : 0 ≤ max 1 θ⁻¹ := zero_le_one.trans hmax1
  have hθ_z : |z - z'| ≤ max 1 θ⁻¹ * (θ * |z - z'|) := by
    calc |z - z'| = θ⁻¹ * (θ * |z - z'|) := by
          rw [← mul_assoc, inv_mul_cancel₀ hθ.ne', one_mul]
      _ ≤ max 1 θ⁻¹ * (θ * |z - z'|) :=
          mul_le_mul_of_nonneg_right hmax2 (mul_nonneg hθ.le (abs_nonneg _))
  have hx : dist x x' ≤ max 1 θ⁻¹ * rhoDist θ (x, y, z) (x', y', z') := by
    rw [Real.dist_eq, rhoDist_apply]
    nlinarith [abs_nonneg (x - x'), abs_nonneg (y - y'),
      mul_nonneg hθ.le (abs_nonneg (z - z'))]
  have hy : dist y y' ≤ max 1 θ⁻¹ * rhoDist θ (x, y, z) (x', y', z') := by
    rw [Real.dist_eq, rhoDist_apply]
    nlinarith [abs_nonneg (x - x'), abs_nonneg (y - y'),
      mul_nonneg hθ.le (abs_nonneg (z - z'))]
  have hz : dist z z' ≤ max 1 θ⁻¹ * rhoDist θ (x, y, z) (x', y', z') := by
    rw [Real.dist_eq, rhoDist_apply]
    nlinarith [abs_nonneg (x - x'), abs_nonneg (y - y')]
  exact max_le hx (max_le hy hz)

/-- Type copy of $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ equipped with the weighted
metric $\rho((x, y, z), (x', y', z')) = |x - x'| + |y - y'| + \theta |z - z'|$ of Section 4
(lines 334–335). -/
@[ext]
structure RhoSpace (θ : ℝ) where
  /-- Construct a point of `RhoSpace θ` from a triple in $\mathbb{R}^3$. -/
  ofTriple ::
  /-- Project a point of `RhoSpace θ` to its underlying triple in $\mathbb{R}^3$. -/
  toTriple : ℝ × ℝ × ℝ

@[simp]
lemma RhoSpace.toTriple_ofTriple {θ : ℝ} (p : ℝ × ℝ × ℝ) :
    (RhoSpace.ofTriple p : RhoSpace θ).toTriple = p := by
  rfl

@[simp]
lemma RhoSpace.ofTriple_toTriple {θ : ℝ} (u : RhoSpace θ) :
    RhoSpace.ofTriple u.toTriple = u := by
  rfl

instance RhoSpace.instNonempty (θ : ℝ) : Nonempty (RhoSpace θ) :=
  ⟨RhoSpace.ofTriple (0, 0, 0)⟩

/-- Metric space structure on `RhoSpace θ` for $\theta > 0$ (Section 4, lines 334–335). -/
noncomputable instance RhoSpace.instMetricSpace (θ : ℝ) [Fact (0 < θ)] :
    MetricSpace (RhoSpace θ) where
  dist u v := rhoDist θ u.toTriple v.toTriple
  dist_self u := rhoDist_self θ u.toTriple
  dist_comm u v := rhoDist_comm θ u.toTriple v.toTriple
  dist_triangle u v w :=
    rhoDist_triangle (Fact.out : 0 < θ).le u.toTriple v.toTriple w.toTriple
  eq_of_dist_eq_zero h :=
    RhoSpace.ext ((rhoDist_eq_zero_iff (Fact.out : 0 < θ)).mp h)

@[simp]
lemma RhoSpace.dist_eq (θ : ℝ) [Fact (0 < θ)] (u v : RhoSpace θ) :
    dist u v = rhoDist θ u.toTriple v.toTriple := by
  rfl

lemma RhoSpace.dist_ofTriple (θ : ℝ) [Fact (0 < θ)] (p q : ℝ × ℝ × ℝ) :
    dist (RhoSpace.ofTriple p : RhoSpace θ) (RhoSpace.ofTriple q) = rhoDist θ p q := by
  rfl

/-- `RhoSpace.toTriple` is Lipschitz from `RhoSpace θ` to $\mathbb{R} \times \mathbb{R} \times
\mathbb{R}$. -/
lemma RhoSpace.lipschitzWith_toTriple (θ : ℝ) [Fact (0 < θ)] :
    LipschitzWith ⟨max 1 θ⁻¹, zero_le_one.trans (le_max_left 1 θ⁻¹)⟩
      (RhoSpace.toTriple (θ := θ)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  exact dist_le_mul_rhoDist (Fact.out : 0 < θ) u.toTriple v.toTriple

/-- `RhoSpace.ofTriple` is Lipschitz from $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ to
`RhoSpace θ`. -/
lemma RhoSpace.lipschitzWith_ofTriple (θ : ℝ) [Fact (0 < θ)] :
    LipschitzWith ⟨2 + θ, by linarith [(Fact.out : 0 < θ)]⟩
      (RhoSpace.ofTriple (θ := θ)) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  exact rhoDist_le_mul_dist (Fact.out : 0 < θ).le p q

/-- Homeomorphism between `RhoSpace θ` and $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$. -/
noncomputable def RhoSpace.homeomorphTriple (θ : ℝ) [Fact (0 < θ)] :
    RhoSpace θ ≃ₜ ℝ × ℝ × ℝ where
  toFun := RhoSpace.toTriple
  invFun := RhoSpace.ofTriple
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (RhoSpace.lipschitzWith_toTriple θ).continuous
  continuous_invFun := (RhoSpace.lipschitzWith_ofTriple θ).continuous

/-- `RhoSpace θ` is a complete metric space for $\theta > 0$. -/
instance RhoSpace.instCompleteSpace (θ : ℝ) [Fact (0 < θ)] : CompleteSpace (RhoSpace θ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_triple : CauchySeq (RhoSpace.toTriple ∘ u) :=
    (RhoSpace.lipschitzWith_toTriple θ).uniformContinuous.comp_cauchySeq hu
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hu_triple
  exact ⟨RhoSpace.ofTriple p, ((RhoSpace.lipschitzWith_ofTriple θ).continuous.tendsto p).comp hp⟩

/-- The closed ball $O[(x_0, y_0, z_0), r]$ in $\mathbb{R}^3$ with respect to $\rho$, i.e. the
octahedron $\{(x, y, z) \in \mathbb{R}^3 \mid |x - x_0| + |y - y_0| + \theta |z - z_0| \le r\}$
(Section 4, lines 396–399). -/
def octahedron (θ : ℝ) (p₀ : ℝ × ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p : ℝ × ℝ × ℝ | rhoDist θ p p₀ ≤ r}

/-- Definitional unfolding of `octahedron`. -/
lemma octahedron_def (θ : ℝ) (p₀ : ℝ × ℝ × ℝ) (r : ℝ) :
    octahedron θ p₀ r = {p : ℝ × ℝ × ℝ | rhoDist θ p p₀ ≤ r} := by
  rfl

/-- Membership in `octahedron θ (x₀, y₀, z₀) r` (Section 4, lines 397–399). -/
@[simp]
lemma mem_octahedron_iff {θ : ℝ} {p p₀ : ℝ × ℝ × ℝ} {r : ℝ} :
    p ∈ octahedron θ p₀ r ↔
      |p.1 - p₀.1| + |p.2.1 - p₀.2.1| + θ * |p.2.2 - p₀.2.2| ≤ r :=
  Iff.rfl

/-- Under `RhoSpace.ofTriple`, `octahedron θ p₀ r` corresponds to `Metric.closedBall` in
`RhoSpace θ`. -/
lemma image_toTriple_closedBall (θ : ℝ) [Fact (0 < θ)] (p₀ : ℝ × ℝ × ℝ) (r : ℝ) :
    RhoSpace.toTriple '' (closedBall (RhoSpace.ofTriple p₀ : RhoSpace θ) r) =
      octahedron θ p₀ r := by
  ext p
  simp only [mem_image, mem_closedBall, RhoSpace.dist_eq, mem_octahedron_iff, rhoDist]
  exact ⟨fun ⟨u, hu, hup⟩ ↦ hup ▸ hu, fun hp ↦ ⟨RhoSpace.ofTriple p, hp, rfl⟩⟩

/-- Any two points of `octahedron θ p₀ r` have $\rho$-distance at most $2 r$ when $\theta \ge 0$. -/
lemma rhoDist_le_two_mul_of_mem_octahedron {θ : ℝ} (hθ : 0 ≤ θ) {p₀ p q : ℝ × ℝ × ℝ} {r : ℝ}
    (hp : p ∈ octahedron θ p₀ r) (hq : q ∈ octahedron θ p₀ r) :
    rhoDist θ p q ≤ 2 * r := by
  have h1 : rhoDist θ p p₀ ≤ r := hp
  have h2 : rhoDist θ p₀ q ≤ r := by rwa [rhoDist_comm]
  linarith [rhoDist_triangle hθ p p₀ q]

/-- The six vertices $V_1, \dots, V_6$ of the octahedron $O[(x_0, y_0, z_0), r]$
(Section 4, lines 401–407, and Appendix Algorithm 4 `vertices`, lines 859–873):
$V_1 = (x_0 + r, y_0, z_0)$, $V_2 = (x_0, y_0 + r, z_0)$, $V_3 = (x_0, y_0, z_0 + r/\theta)$,
$V_4 = (x_0 - r, y_0, z_0)$, $V_5 = (x_0, y_0 - r, z_0)$, $V_6 = (x_0, y_0, z_0 - r/\theta)$. -/
noncomputable def octahedronVertex (θ : ℝ) (p₀ : ℝ × ℝ × ℝ) (r : ℝ) :
    Fin 6 → ℝ × ℝ × ℝ
  | 0 => (p₀.1 + r, p₀.2.1, p₀.2.2)
  | 1 => (p₀.1, p₀.2.1 + r, p₀.2.2)
  | 2 => (p₀.1, p₀.2.1, p₀.2.2 + r / θ)
  | 3 => (p₀.1 - r, p₀.2.1, p₀.2.2)
  | 4 => (p₀.1, p₀.2.1 - r, p₀.2.2)
  | 5 => (p₀.1, p₀.2.1, p₀.2.2 - r / θ)

/-- Every vertex $V_i$ ($i \in \{1, \dots, 6\}$) lies at $\rho$-distance exactly $r$ from the
center $p_0$, hence belongs to the boundary of $O[p_0, r]$, whenever $r \ge 0$ and $\theta > 0$. -/
theorem rhoDist_octahedronVertex {θ : ℝ} (hθ : 0 < θ) (p₀ : ℝ × ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r)
    (i : Fin 6) :
    rhoDist θ (octahedronVertex θ p₀ r i) p₀ = r := by
  have hrθ : 0 ≤ r / θ := div_nonneg hr hθ.le
  fin_cases i
  · simp [octahedronVertex, rhoDist, abs_of_nonneg hr]
  · simp [octahedronVertex, rhoDist, abs_of_nonneg hr]
  · simp [octahedronVertex, rhoDist, abs_of_nonneg hrθ, mul_div_cancel₀ _ hθ.ne']
  · simp [octahedronVertex, rhoDist, abs_of_nonneg hr]
  · simp [octahedronVertex, rhoDist, abs_of_nonneg hr]
  · have hsub : p₀.2.2 - r / θ - p₀.2.2 = -(r / θ) := by ring
    simp [octahedronVertex, rhoDist, hsub, abs_of_nonneg hrθ, mul_div_cancel₀ _ hθ.ne']

/-- Every vertex $V_i$ belongs to the octahedron $O[p_0, r]$ when $r \ge 0$ and $\theta > 0$. -/
theorem octahedronVertex_mem_octahedron {θ : ℝ} (hθ : 0 < θ) (p₀ : ℝ × ℝ × ℝ) {r : ℝ}
    (hr : 0 ≤ r) (i : Fin 6) :
    octahedronVertex θ p₀ r i ∈ octahedron θ p₀ r :=
  (rhoDist_octahedronVertex hθ p₀ hr i).le

/-- Convexity of the octahedron $O[p_0, r]$ for $\theta \ge 0$. -/
theorem convex_octahedron {θ : ℝ} (hθ : 0 ≤ θ) (p₀ : ℝ × ℝ × ℝ) (r : ℝ) :
    Convex ℝ (octahedron θ p₀ r) := by
  intro p hp q hq a b ha hb hab
  rw [mem_octahedron_iff] at hp hq ⊢
  have hx : |a * p.1 + b * q.1 - p₀.1| ≤ a * |p.1 - p₀.1| + b * |q.1 - p₀.1| := by
    have heq : a * p.1 + b * q.1 - p₀.1 = a * (p.1 - p₀.1) + b * (q.1 - p₀.1) := by
      calc a * p.1 + b * q.1 - p₀.1
          = a * p.1 + b * q.1 - (a + b) * p₀.1 := by rw [hab, one_mul]
        _ = a * (p.1 - p₀.1) + b * (q.1 - p₀.1) := by ring
    rw [heq]
    calc |a * (p.1 - p₀.1) + b * (q.1 - p₀.1)|
        ≤ |a * (p.1 - p₀.1)| + |b * (q.1 - p₀.1)| := abs_add_le _ _
      _ = a * |p.1 - p₀.1| + b * |q.1 - p₀.1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hy : |a * p.2.1 + b * q.2.1 - p₀.2.1| ≤ a * |p.2.1 - p₀.2.1| + b * |q.2.1 - p₀.2.1| := by
    have heq : a * p.2.1 + b * q.2.1 - p₀.2.1 = a * (p.2.1 - p₀.2.1) + b * (q.2.1 - p₀.2.1) := by
      calc a * p.2.1 + b * q.2.1 - p₀.2.1
          = a * p.2.1 + b * q.2.1 - (a + b) * p₀.2.1 := by rw [hab, one_mul]
        _ = a * (p.2.1 - p₀.2.1) + b * (q.2.1 - p₀.2.1) := by ring
    rw [heq]
    calc |a * (p.2.1 - p₀.2.1) + b * (q.2.1 - p₀.2.1)|
        ≤ |a * (p.2.1 - p₀.2.1)| + |b * (q.2.1 - p₀.2.1)| := abs_add_le _ _
      _ = a * |p.2.1 - p₀.2.1| + b * |q.2.1 - p₀.2.1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hz : |a * p.2.2 + b * q.2.2 - p₀.2.2| ≤ a * |p.2.2 - p₀.2.2| + b * |q.2.2 - p₀.2.2| := by
    have heq : a * p.2.2 + b * q.2.2 - p₀.2.2 = a * (p.2.2 - p₀.2.2) + b * (q.2.2 - p₀.2.2) := by
      calc a * p.2.2 + b * q.2.2 - p₀.2.2
          = a * p.2.2 + b * q.2.2 - (a + b) * p₀.2.2 := by rw [hab, one_mul]
        _ = a * (p.2.2 - p₀.2.2) + b * (q.2.2 - p₀.2.2) := by ring
    rw [heq]
    calc |a * (p.2.2 - p₀.2.2) + b * (q.2.2 - p₀.2.2)|
        ≤ |a * (p.2.2 - p₀.2.2)| + |b * (q.2.2 - p₀.2.2)| := abs_add_le _ _
      _ = a * |p.2.2 - p₀.2.2| + b * |q.2.2 - p₀.2.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hθz := mul_le_mul_of_nonneg_left hz hθ
  have hcomb : a * (|p.1 - p₀.1| + |p.2.1 - p₀.2.1| + θ * |p.2.2 - p₀.2.2|) +
      b * (|q.1 - p₀.1| + |q.2.1 - p₀.2.1| + θ * |q.2.2 - p₀.2.2|) ≤ a * r + b * r :=
    add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
  have hrhs : a * r + b * r = r := by
    calc a * r + b * r = (a + b) * r := by ring
      _ = r := by rw [hab, one_mul]
  change |a * p.1 + b * q.1 - p₀.1| + |a * p.2.1 + b * q.2.1 - p₀.2.1| +
    θ * |a * p.2.2 + b * q.2.2 - p₀.2.2| ≤ r
  linarith

/-- **Section 4 octahedron vertex characterization (lines 396–407)**: For $\theta > 0$ and
$r \ge 0$, the closed $\rho$-ball $O[p_0, r]$ is the convex hull of its six vertices
$V_1, \dots, V_6$. -/
theorem octahedron_eq_convexHull_vertices {θ : ℝ} (hθ : 0 < θ) (p₀ : ℝ × ℝ × ℝ) {r : ℝ}
    (hr : 0 ≤ r) :
    octahedron θ p₀ r = convexHull ℝ (Set.range (octahedronVertex θ p₀ r)) := by
  refine Subset.antisymm ?_ (convexHull_min ?_ (convex_octahedron hθ.le p₀ r))
  · intro p hp
    rw [mem_octahedron_iff] at hp
    rcases hr.eq_or_lt with rfl | hr_pos
    · have hp_eq : p = p₀ := by
        have h0 : rhoDist θ p p₀ = 0 := le_antisymm hp (rhoDist_nonneg hθ.le p p₀)
        exact (rhoDist_eq_zero_iff hθ).mp h0
      subst hp_eq
      refine subset_convexHull ℝ _ ⟨0, ?_⟩
      simp [octahedronVertex]
    · let u : ℝ := (p.1 - p₀.1) / r
      let v : ℝ := (p.2.1 - p₀.2.1) / r
      let w : ℝ := θ * (p.2.2 - p₀.2.2) / r
      have habs : |u| + |v| + |w| ≤ 1 := by
        have h1 : |u| = |p.1 - p₀.1| / r := by rw [abs_div, abs_of_pos hr_pos]
        have h2 : |v| = |p.2.1 - p₀.2.1| / r := by rw [abs_div, abs_of_pos hr_pos]
        have h3 : |w| = θ * |p.2.2 - p₀.2.2| / r := by
          rw [abs_div, abs_mul, abs_of_pos hθ, abs_of_pos hr_pos]
        rw [h1, h2, h3, ← add_div, ← add_div, div_le_one hr_pos]
        exact hp
      let s : ℝ := 1 - (|u| + |v| + |w|)
      have hs : 0 ≤ s := sub_nonneg.mpr habs
      let wt : Fin 6 → ℝ := fun
        | 0 => max u 0 + s / 2
        | 1 => max v 0
        | 2 => max w 0
        | 3 => max (-u) 0 + s / 2
        | 4 => max (-v) 0
        | 5 => max (-w) 0
      have hwt_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 6)), 0 ≤ wt i := by
        intro i _
        fin_cases i <;> dsimp [wt] <;>
          first | exact le_max_right _ _ | exact add_nonneg (le_max_right _ _) (by linarith)
      have hpos_neg (t : ℝ) : max t 0 + max (-t) 0 = |t| := by
        rcases le_total 0 t with ht | ht
        · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), add_zero, abs_of_nonneg ht]
        · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), zero_add, abs_of_nonpos ht]
      have hpos_sub_neg (t : ℝ) : max t 0 - max (-t) 0 = t := by
        rcases le_total 0 t with ht | ht
        · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), sub_zero]
        · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), zero_sub, neg_neg]
      have hwt_sum : ∑ i : Fin 6, wt i = 1 := by
        rw [Fin.sum_univ_six]
        dsimp [wt]
        have hu := hpos_neg u
        have hv := hpos_neg v
        have hw := hpos_neg w
        linarith
      have hcomb_mem :
          ∑ i : Fin 6, wt i • octahedronVertex θ p₀ r i ∈
            convexHull ℝ (Set.range (octahedronVertex θ p₀ r)) :=
        Convex.sum_mem (convex_convexHull ℝ _) hwt_nonneg hwt_sum fun i _ ↦
          subset_convexHull ℝ _ ⟨i, rfl⟩
      have hcomb_eq : ∑ i : Fin 6, wt i • octahedronVertex θ p₀ r i = p := by
        rw [Fin.sum_univ_six]
        have hu1 := hpos_neg u
        have hu2 := hpos_sub_neg u
        have hv1 := hpos_neg v
        have hv2 := hpos_sub_neg v
        have hw1 := hpos_neg w
        have hw2 := hpos_sub_neg w
        have hru : u * r = p.1 - p₀.1 := div_mul_cancel₀ _ hr_pos.ne'
        have hrv : v * r = p.2.1 - p₀.2.1 := div_mul_cancel₀ _ hr_pos.ne'
        have hrw : w * (r / θ) = p.2.2 - p₀.2.2 := by
          dsimp [w]
          field_simp [hr_pos.ne', hθ.ne']
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · change wt 0 * (p₀.1 + r) + wt 1 * p₀.1 + wt 2 * p₀.1 +
            wt 3 * (p₀.1 - r) + wt 4 * p₀.1 + wt 5 * p₀.1 = p.1
          dsimp [wt, s]
          calc (max u 0 + (1 - (|u| + |v| + |w|)) / 2) * (p₀.1 + r) +
              max v 0 * p₀.1 + max w 0 * p₀.1 +
              (max (-u) 0 + (1 - (|u| + |v| + |w|)) / 2) * (p₀.1 - r) +
              max (-v) 0 * p₀.1 + max (-w) 0 * p₀.1
              = ((max u 0 + max (-u) 0) + (max v 0 + max (-v) 0) +
                  (max w 0 + max (-w) 0) + (1 - (|u| + |v| + |w|))) * p₀.1 +
                (max u 0 - max (-u) 0) * r := by ring
            _ = 1 * p₀.1 + u * r := by rw [hu1, hv1, hw1, hu2]; ring
            _ = p.1 := by linarith
        · change wt 0 * p₀.2.1 + wt 1 * (p₀.2.1 + r) + wt 2 * p₀.2.1 +
            wt 3 * p₀.2.1 + wt 4 * (p₀.2.1 - r) + wt 5 * p₀.2.1 = p.2.1
          dsimp [wt, s]
          calc (max u 0 + (1 - (|u| + |v| + |w|)) / 2) * p₀.2.1 +
              max v 0 * (p₀.2.1 + r) + max w 0 * p₀.2.1 +
              (max (-u) 0 + (1 - (|u| + |v| + |w|)) / 2) * p₀.2.1 +
              max (-v) 0 * (p₀.2.1 - r) + max (-w) 0 * p₀.2.1
              = ((max u 0 + max (-u) 0) + (max v 0 + max (-v) 0) +
                  (max w 0 + max (-w) 0) + (1 - (|u| + |v| + |w|))) * p₀.2.1 +
                (max v 0 - max (-v) 0) * r := by ring
            _ = 1 * p₀.2.1 + v * r := by rw [hu1, hv1, hw1, hv2]; ring
            _ = p.2.1 := by linarith
        · change wt 0 * p₀.2.2 + wt 1 * p₀.2.2 + wt 2 * (p₀.2.2 + r / θ) +
            wt 3 * p₀.2.2 + wt 4 * p₀.2.2 + wt 5 * (p₀.2.2 - r / θ) = p.2.2
          dsimp [wt, s]
          calc (max u 0 + (1 - (|u| + |v| + |w|)) / 2) * p₀.2.2 +
              max v 0 * p₀.2.2 + max w 0 * (p₀.2.2 + r / θ) +
              (max (-u) 0 + (1 - (|u| + |v| + |w|)) / 2) * p₀.2.2 +
              max (-v) 0 * p₀.2.2 + max (-w) 0 * (p₀.2.2 - r / θ)
              = ((max u 0 + max (-u) 0) + (max v 0 + max (-v) 0) +
                  (max w 0 + max (-w) 0) + (1 - (|u| + |v| + |w|))) * p₀.2.2 +
                (max w 0 - max (-w) 0) * (r / θ) := by ring
            _ = 1 * p₀.2.2 + w * (r / θ) := by rw [hu1, hv1, hw1, hw2]; ring
            _ = p.2.2 := by linarith
      exact hcomb_eq ▸ hcomb_mem
  · rintro _ ⟨i, rfl⟩
    exact octahedronVertex_mem_octahedron hθ p₀ hr i

/-- When $r > 0$ and $\theta > 0$, none of the six vertices $V_1, \dots, V_6$ lies in the convex
hull of the remaining five vertices, confirming that $V_1, \dots, V_6$ are the exact six vertices
of the octahedron $O[p_0, r]$ (Section 4, lines 401–407). -/
theorem octahedronVertex_not_mem_convexHull_diff {θ : ℝ} (hθ : 0 < θ) (p₀ : ℝ × ℝ × ℝ)
    {r : ℝ} (hr : 0 < r) (i : Fin 6) :
    octahedronVertex θ p₀ r i ∉
      convexHull ℝ (octahedronVertex θ p₀ r '' {j : Fin 6 | j ≠ i}) := by
  intro hmem
  rw [convexHull_eq] at hmem
  rcases hmem with ⟨ι', t, w, z, hw₀, hw₁, hz, hcomb⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁] at hcomb
  have h1_le : ∀ j ∈ t, (i = 0 → (z j).1 ≤ p₀.1) ∧ (i = 3 → p₀.1 ≤ (z j).1) := by
    intro j hj
    rcases hz j hj with ⟨k, hk, hzk⟩
    rw [← hzk]
    have hne : k ≠ i := hk
    fin_cases i <;> fin_cases k <;> simp [octahedronVertex] at hne ⊢ <;> linarith
  have h2_le : ∀ j ∈ t, (i = 1 → (z j).2.1 ≤ p₀.2.1) ∧ (i = 4 → p₀.2.1 ≤ (z j).2.1) := by
    intro j hj
    rcases hz j hj with ⟨k, hk, hzk⟩
    rw [← hzk]
    have hne : k ≠ i := hk
    fin_cases i <;> fin_cases k <;> simp [octahedronVertex] at hne ⊢ <;> linarith
  have h3_le : ∀ j ∈ t, (i = 2 → (z j).2.2 ≤ p₀.2.2) ∧ (i = 5 → p₀.2.2 ≤ (z j).2.2) := by
    intro j hj
    rcases hz j hj with ⟨k, hk, hzk⟩
    rw [← hzk]
    have hne : k ≠ i := hk
    fin_cases i <;> fin_cases k <;> simp [octahedronVertex] at hne ⊢ <;>
      linarith [div_nonneg hr.le hθ.le]
  have hsum1 : (∑ j ∈ t, w j • z j).1 = ∑ j ∈ t, w j * (z j).1 := by
    simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul]
  have hsum2 : (∑ j ∈ t, w j • z j).2.1 = ∑ j ∈ t, w j * (z j).2.1 := by
    simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
  have hsum3 : (∑ j ∈ t, w j • z j).2.2 = ∑ j ∈ t, w j * (z j).2.2 := by
    simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
  have hrθ : 0 < r / θ := div_pos hr hθ
  fin_cases i
  · have hle : (∑ j ∈ t, w j • z j).1 ≤ p₀.1 := by
      rw [hsum1]
      calc ∑ j ∈ t, w j * (z j).1
          ≤ ∑ j ∈ t, w j * p₀.1 := Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left ((h1_le j hj).1 rfl) (hw₀ j hj)
        _ = (∑ j ∈ t, w j) * p₀.1 := (Finset.sum_mul _ _ _).symm
        _ = p₀.1 := by rw [hw₁, one_mul]
    rw [hcomb] at hle
    simp [octahedronVertex] at hle
    linarith
  · have hle : (∑ j ∈ t, w j • z j).2.1 ≤ p₀.2.1 := by
      rw [hsum2]
      calc ∑ j ∈ t, w j * (z j).2.1
          ≤ ∑ j ∈ t, w j * p₀.2.1 := Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left ((h2_le j hj).1 rfl) (hw₀ j hj)
        _ = (∑ j ∈ t, w j) * p₀.2.1 := (Finset.sum_mul _ _ _).symm
        _ = p₀.2.1 := by rw [hw₁, one_mul]
    rw [hcomb] at hle
    simp [octahedronVertex] at hle
    linarith
  · have hle : (∑ j ∈ t, w j • z j).2.2 ≤ p₀.2.2 := by
      rw [hsum3]
      calc ∑ j ∈ t, w j * (z j).2.2
          ≤ ∑ j ∈ t, w j * p₀.2.2 := Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left ((h3_le j hj).1 rfl) (hw₀ j hj)
        _ = (∑ j ∈ t, w j) * p₀.2.2 := (Finset.sum_mul _ _ _).symm
        _ = p₀.2.2 := by rw [hw₁, one_mul]
    rw [hcomb] at hle
    simp [octahedronVertex] at hle
    linarith
  · have hle : p₀.1 ≤ (∑ j ∈ t, w j • z j).1 := by
      rw [hsum1]
      calc p₀.1
          = (∑ j ∈ t, w j) * p₀.1 := (by rw [hw₁, one_mul])
        _ = ∑ j ∈ t, w j * p₀.1 := Finset.sum_mul _ _ _
        _ ≤ ∑ j ∈ t, w j * (z j).1 := Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left ((h1_le j hj).2 rfl) (hw₀ j hj)
    rw [hcomb] at hle
    simp [octahedronVertex] at hle
    linarith
  · have hle : p₀.2.1 ≤ (∑ j ∈ t, w j • z j).2.1 := by
      rw [hsum2]
      calc p₀.2.1
          = (∑ j ∈ t, w j) * p₀.2.1 := (by rw [hw₁, one_mul])
        _ = ∑ j ∈ t, w j * p₀.2.1 := Finset.sum_mul _ _ _
        _ ≤ ∑ j ∈ t, w j * (z j).2.1 := Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left ((h2_le j hj).2 rfl) (hw₀ j hj)
    rw [hcomb] at hle
    simp [octahedronVertex] at hle
    linarith
  · have hle : p₀.2.2 ≤ (∑ j ∈ t, w j • z j).2.2 := by
      rw [hsum3]
      calc p₀.2.2
          = (∑ j ∈ t, w j) * p₀.2.2 := (by rw [hw₁, one_mul])
        _ = ∑ j ∈ t, w j * p₀.2.2 := Finset.sum_mul _ _ _
        _ ≤ ∑ j ∈ t, w j * (z j).2.2 := Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left ((h3_le j hj).2 rfl) (hw₀ j hj)
    rw [hcomb] at hle
    simp [octahedronVertex] at hle
    linarith

end RhoMetricAndOctahedrons

end Papers.arxiv_2311_09512
