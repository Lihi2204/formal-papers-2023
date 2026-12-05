module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Parhizkar, Victor Galitski, "A
   Generic Topological Criterion for Flat Bands in Two Dimensions", arXiv:2301.00824 (v2),
   https://arxiv.org/abs/2301.00824, DOI: https://doi.org/10.1103/PhysRevB.110.L121111. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00824.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Moiré Reciprocal Vectors, Emergent Gauge Fields, and Nodal Structure

Formalizes the geometric and differential properties of the deformed bilayer moiré reciprocal
lattice vectors $\mathbf{q}_{1,2,3}$, the emergent chiral gauge potential $\mathcal{A}_\mu$, and
the emergent spin gauge potential $\mathcal{S}_\mu$.

## Main declarations

- `inner_strainFlow_twistFlow`, `span_strainFlow_twistFlow`: Pointwise orthogonality and
  two-dimensional spanning of infinitesimal radial strain $\boldsymbol{\xi}_\omega$ and
  azimuthal twist $\boldsymbol{\xi}_\theta$.
- `rot120_cube`, `rot120_sum`, `qVec_sum`, `norm_qVec`: Threefold rotational symmetry, zero-sum
  condition $\mathbf{q}_1 + \mathbf{q}_2 + \mathbf{q}_3 = 0$, and equal Euclidean norms.
- `moireWavevectorNorm_pureTwist`, `moireLength_pureTwist`: Pure-twist wavevector norm and
  moiré superlattice constant $L = a / (2\sin(\theta/2))$.
- `inner_unitTwistVec_qVec`: Constant projection $\hat{\mathbf{q}}^\theta_{j+1} \cdot
  \mathbf{q}_{j+1} = 2K_D \sin(\theta/2)$ for all $j \in \{0, 1, 2\}$.
- `gaugeA1_eq_sum`, `gaugeA2_eq_sum`, `gaugeS1_eq_sum`, `gaugeS2_eq_sum`: Real trigonometric
  Fourier expansions of the spatial emergent gauge potentials.
- `moireLatticeVec1`, `moireLatticeVec2`, `norm_moireLatticeVec1`, `norm_moireLatticeVec2`,
  `gaugeA1_periodic_moireLatticeVec1`, `emergentB_periodic_moireLatticeVec1`: Primitive moiré
  lattice translations of length $\sqrt{3}L$ and exact periodicity of potentials and fields.
- `curl_gaugeA_eq_emergentB`, `curl_gaugeS_eq_emergentSpinField`: Exact spatial curls yielding
  the emergent magnetic field $B(\mathbf{r}) = \partial_2\mathcal{A}_1 - \partial_1\mathcal{A}_2$
  and spin field strength $F^{\mathcal{S}}_{12}(\mathbf{r})$.
- `gaugeA0_eq_prop_emergentSpinField`, `gaugeS0_eq_prop_emergentB`: Proportionality between
  scalar gauge potentials $\mathcal{A}_0, \mathcal{S}_0$ and spatial field strengths.
- `div_gaugeA_pureTwist_eq_zero`, `div_gaugeS_pureTwist_eq_zero`: Divergencelessness of
  $\mathcal{A}_a$ and $\mathcal{S}_a$ under uniform twist ($\omega = 0$).
- `emergentB_eq_prod_sin`, `emergentB_pos_of_interior_nodalTriangle`: Triple-sine product
  factorization of $B(\mathbf{r})$ and positivity in the interior of $\triangledown$.
- `gaugeS_edge1_orth`, `gaugeS_edge2_orth`, `gaugeS_edge3_orth`,
  `gaugeS_eq_zero_of_nodal_vertex`, `gaugeS_eq_zero_of_equal_sin`: Orthogonality of
  $\mathcal{S}_a$ along $\partial\triangledown$ and exact vanishing loci.

## Source correspondence

- `main.tex` (`arXiv:2301.00824v2`), lines 140–151, 200–205, 256, 281–299, Eqs. (6)–(7), and
  Figs. 1–3.
-/

public section

namespace Papers.arxiv_2301_00824

open Complex Real

private theorem inner_plane (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private theorem inner_mkPlane (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (mkPlane x₁ y₁) (mkPlane x₂ y₂) = x₁ * x₂ + y₁ * y₂ := by
  simp [inner_plane]

private theorem sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

private theorem cube_sqrt_three : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  calc
    Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
    _ = 3 * Real.sqrt 3 := by rw [sq_sqrt_three]

private theorem sin_two_pi_div_three_val : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h : 2 * Real.pi / 3 = 2 * (Real.pi / 3) := by ring
  rw [h, Real.sin_two_mul, Real.sin_pi_div_three, Real.cos_pi_div_three]; ring

private theorem cos_two_pi_div_three_val : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have h : 2 * Real.pi / 3 = 2 * (Real.pi / 3) := by ring
  rw [h, Real.cos_two_mul, Real.cos_pi_div_three]; ring

private theorem sin_four_pi_div_three_val : Real.sin (2 * Real.pi * 2 / 3) = -Real.sqrt 3 / 2 := by
  have h : 2 * Real.pi * 2 / 3 = 2 * (2 * Real.pi / 3) := by ring
  rw [h, Real.sin_two_mul, sin_two_pi_div_three_val, cos_two_pi_div_three_val]; ring

private theorem cos_four_pi_div_three_val : Real.cos (2 * Real.pi * 2 / 3) = -(1 / 2) := by
  have h : 2 * Real.pi * 2 / 3 = 2 * (2 * Real.pi / 3) := by ring
  rw [h, Real.cos_two_mul, cos_two_pi_div_three_val]; ring

/-! ### 1. Strain and Twist Flow Orthogonality -/

/-- Infinitesimal radial strain and azimuthal twist diffeomorphisms are pointwise orthogonal:
$\boldsymbol{\xi}_\omega(\mathbf{r}) \cdot \boldsymbol{\xi}_\theta(\mathbf{r}) = 0$. -/
theorem inner_strainFlow_twistFlow (ε : ℝ) (ω θ : Plane → ℝ) (r : Plane) :
    inner ℝ (strainFlow ε ω r) (twistFlow ε θ r) = 0 := by
  rw [strainFlow_def, twistFlow_def, inner_smul_left, inner_smul_right, inner_plane]
  simp only [RCLike.conj_to_real, mkPlane_apply_zero, mkPlane_apply_one]; ring

/-- Two-dimensional spanning property: whenever $\epsilon \neq 0$, $\omega(\mathbf{r}) \neq 0$,
$\theta(\mathbf{r}) \neq 0$, and $\mathbf{r} \neq 0$, every vector $\mathbf{v} \in \mathbb{R}^2$
is a unique linear combination of $\boldsymbol{\xi}_\omega(\mathbf{r})$ and
$\boldsymbol{\xi}_\theta(\mathbf{r})$. -/
theorem span_strainFlow_twistFlow {ε : ℝ} {ω θ : Plane → ℝ} {r : Plane}
    (hε : ε ≠ 0) (hω : ω r ≠ 0) (hθ : θ r ≠ 0) (hr : r ≠ 0) (v : Plane) :
    ∃! p : ℝ × ℝ, p.1 • strainFlow ε ω r + p.2 • twistFlow ε θ r = v := by
  have hr2 : r 0 ^ 2 + r 1 ^ 2 ≠ 0 := by
    intro h0
    apply hr
    ext i
    match i with
    | 0 =>
      have : r 0 ^ 2 = 0 := by nlinarith [sq_nonneg (r 1)]
      exact sq_eq_zero_iff.mp this
    | 1 =>
      have : r 1 ^ 2 = 0 := by nlinarith [sq_nonneg (r 0)]
      exact sq_eq_zero_iff.mp this
  let c1 : ℝ := (r 0 * v 0 + r 1 * v 1) / (ε * ω r * (r 0 ^ 2 + r 1 ^ 2))
  let c2 : ℝ := (-r 1 * v 0 + r 0 * v 1) / (ε * θ r * (r 0 ^ 2 + r 1 ^ 2))
  refine ⟨(c1, c2), ?_, ?_⟩
  · ext i
    match i with
    | 0 =>
      simp only [c1, c2, strainFlow_def, twistFlow_def, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, mkPlane_apply_zero]
      field_simp [hε, hω, hθ, hr2]; ring
    | 1 =>
      simp only [c1, c2, strainFlow_def, twistFlow_def, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, mkPlane_apply_one]
      field_simp [hε, hω, hθ, hr2]; ring
  · rintro ⟨a, b⟩ hab
    have h0 := congr_arg (fun w : Plane ↦ w 0) hab
    have h1 := congr_arg (fun w : Plane ↦ w 1) hab
    simp only [strainFlow_def, twistFlow_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      mkPlane_apply_zero, mkPlane_apply_one] at h0 h1
    ext
    · dsimp [c1]
      rw [eq_div_iff (by positivity : ε * ω r * (r 0 ^ 2 + r 1 ^ 2) ≠ 0)]
      calc a * (ε * ω r * (r 0 ^ 2 + r 1 ^ 2)) =
            r 0 * (a * (ε * ω r * r 0) + b * (ε * θ r * -r 1)) +
              r 1 * (a * (ε * ω r * r 1) + b * (ε * θ r * r 0)) := by ring
        _ = r 0 * v 0 + r 1 * v 1 := by rw [h0, h1]
    · dsimp [c2]
      rw [eq_div_iff (by positivity : ε * θ r * (r 0 ^ 2 + r 1 ^ 2) ≠ 0)]
      calc b * (ε * θ r * (r 0 ^ 2 + r 1 ^ 2)) =
            -r 1 * (a * (ε * ω r * r 0) + b * (ε * θ r * -r 1)) +
              r 0 * (a * (ε * ω r * r 1) + b * (ε * θ r * r 0)) := by ring
        _ = -r 1 * v 0 + r 0 * v 1 := by rw [h0, h1]

/-! ### 2. Moiré Reciprocal Lattice Identities -/

/-- First coordinate of $R_{2\pi/3}\mathbf{v}$. -/
theorem rot120_apply_zero (v : Plane) :
    rot120 v 0 = -(1 / 2 : ℝ) * v 0 - (Real.sqrt 3 / 2) * v 1 := by
  rw [rot120_def, mkPlane_apply_zero]

/-- Second coordinate of $R_{2\pi/3}\mathbf{v}$. -/
theorem rot120_apply_one (v : Plane) :
    rot120 v 1 = (Real.sqrt 3 / 2) * v 0 - (1 / 2 : ℝ) * v 1 := by
  rw [rot120_def, mkPlane_apply_one]

/-- The $2\pi/3$ rotation $R_{2\pi/3}$ preserves the Euclidean inner product on $\mathbb{R}^2$. -/
theorem inner_rot120 (u v : Plane) : inner ℝ (rot120 u) (rot120 v) = inner ℝ u v := by
  rw [inner_plane, inner_plane, rot120_apply_zero, rot120_apply_one,
    rot120_apply_zero, rot120_apply_one]
  ring_nf; simp only [sq_sqrt_three]; ring

/-- The $2\pi/3$ rotation $R_{2\pi/3}$ preserves Euclidean norms on $\mathbb{R}^2$. -/
theorem norm_rot120 (v : Plane) : ‖rot120 v‖ = ‖v‖ := by
  have h1 : inner ℝ (rot120 v) (rot120 v) = ‖rot120 v‖ ^ 2 :=
    real_inner_self_eq_norm_sq (rot120 v)
  have h2 : inner ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  have hsq : ‖rot120 v‖ ^ 2 = ‖v‖ ^ 2 := by rw [← h1, ← h2, inner_rot120]
  nlinarith [norm_nonneg (rot120 v), norm_nonneg v]

/-- Applying $R_{2\pi/3}$ three times returns the original vector: $R_{2\pi/3}^3 = I$. -/
theorem rot120_cube (v : Plane) : rot120 (rot120 (rot120 v)) = v := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, rot120_apply_zero, rot120_apply_one]
    ring_nf; simp only [sq_sqrt_three, cube_sqrt_three]; ring
  · simp only [Fin.mk_one, rot120_apply_zero, rot120_apply_one]
    ring_nf; simp only [sq_sqrt_three, cube_sqrt_three]; ring

/-- The three $2\pi/3$-rotated copies of any planar vector sum to zero. -/
theorem rot120_sum (v : Plane) : v + rot120 v + rot120 (rot120 v) = 0 := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.zero_apply, rot120_apply_zero, rot120_apply_one]
    ring_nf; simp only [sq_sqrt_three]; ring
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.zero_apply, rot120_apply_zero, rot120_apply_one]
    ring_nf; simp only [sq_sqrt_three]; ring

/-- Explicit coordinate formula for $\mathbf{q}_2 = R_{2\pi/3}\mathbf{q}_1$. -/
theorem qVec2_eq_mkPlane (K_D ω θ : ℝ) :
    qVec2 K_D ω θ =
      mkPlane (-K_D * Real.sinh (ω / 2) + Real.sqrt 3 * K_D * Real.sin (θ / 2))
        (Real.sqrt 3 * K_D * Real.sinh (ω / 2) + K_D * Real.sin (θ / 2)) := by
  rw [qVec2_def, qVec1_def, rot120_def]; ext i; fin_cases i <;> simp <;> ring

/-- Explicit coordinate formula for $\mathbf{q}_3 = R_{2\pi/3}\mathbf{q}_2$. -/
theorem qVec3_eq_mkPlane (K_D ω θ : ℝ) :
    qVec3 K_D ω θ =
      mkPlane (-K_D * Real.sinh (ω / 2) - Real.sqrt 3 * K_D * Real.sin (θ / 2))
        (-Real.sqrt 3 * K_D * Real.sinh (ω / 2) + K_D * Real.sin (θ / 2)) := by
  rw [qVec3_def, qVec2_eq_mkPlane, rot120_def]; ext i; fin_cases i
  · simp only [Fin.zero_eta, mkPlane_apply_zero, mkPlane_apply_one]
    ring_nf; simp only [sq_sqrt_three]; ring
  · simp only [Fin.mk_one, mkPlane_apply_zero, mkPlane_apply_one]
    ring_nf; simp only [sq_sqrt_three]; ring

/-- Pure-twist coordinate formula $\mathbf{q}_1^\theta = (0, -2K_D\sin(\theta/2))$. -/
theorem qVec1_pureTwist (K_D θ : ℝ) :
    qVec1 K_D 0 θ = mkPlane 0 (-2 * K_D * Real.sin (θ / 2)) := by
  rw [qVec1_def]; simp

/-- Pure-twist coordinate formula
$\mathbf{q}_2^\theta = (\sqrt{3}K_D\sin(\theta/2), K_D\sin(\theta/2))$. -/
theorem qVec2_pureTwist (K_D θ : ℝ) :
    qVec2 K_D 0 θ = mkPlane (Real.sqrt 3 * K_D * Real.sin (θ / 2)) (K_D * Real.sin (θ / 2)) := by
  rw [qVec2_eq_mkPlane]; simp

/-- Pure-twist coordinate formula
$\mathbf{q}_3^\theta = (-\sqrt{3}K_D\sin(\theta/2), K_D\sin(\theta/2))$. -/
theorem qVec3_pureTwist (K_D θ : ℝ) :
    qVec3 K_D 0 θ = mkPlane (-Real.sqrt 3 * K_D * Real.sin (θ / 2)) (K_D * Real.sin (θ / 2)) := by
  rw [qVec3_eq_mkPlane]; simp

/-- The three moiré reciprocal lattice vectors sum to zero:
$\mathbf{q}_1 + \mathbf{q}_2 + \mathbf{q}_3 = 0$. -/
theorem qVec_sum (K_D ω θ : ℝ) :
    qVec1 K_D ω θ + qVec2 K_D ω θ + qVec3 K_D ω θ = 0 := by
  rw [qVec3_def, qVec2_def]; exact rot120_sum (qVec1 K_D ω θ)

/-- The inner products of $\mathbf{q}_{1,2,3}$ with any $\mathbf{r} \in \mathbb{R}^2$
sum to zero. -/
theorem inner_qVec_sum (K_D ω θ : ℝ) (r : Plane) :
    inner ℝ (qVec1 K_D ω θ) r + inner ℝ (qVec2 K_D ω θ) r + inner ℝ (qVec3 K_D ω θ) r = 0 := by
  have h := congrArg (fun v : Plane ↦ inner ℝ v r) (qVec_sum K_D ω θ)
  simpa [inner_add_left] using h

/-- All three moiré reciprocal lattice vectors have equal Euclidean magnitude $|\mathbf{q}|$. -/
theorem norm_qVec (K_D ω θ : ℝ) (j : Fin 3) :
    ‖qVec K_D ω θ j‖ = moireWavevectorNorm K_D ω θ := by
  have h1 : ‖qVec1 K_D ω θ‖ = moireWavevectorNorm K_D ω θ := by
    have hnonneg1 : 0 ≤ ‖qVec1 K_D ω θ‖ := norm_nonneg _
    have hnonneg2 : 0 ≤ moireWavevectorNorm K_D ω θ := by rw [moireWavevectorNorm_def]; positivity
    have hinner : inner ℝ (qVec1 K_D ω θ) (qVec1 K_D ω θ) = ‖qVec1 K_D ω θ‖ ^ 2 :=
      real_inner_self_eq_norm_sq (qVec1 K_D ω θ)
    have hsq : ‖qVec1 K_D ω θ‖ ^ 2 = moireWavevectorNorm K_D ω θ ^ 2 := by
      rw [← hinner, qVec1_def, inner_mkPlane, moireWavevectorNorm_def]
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, sq_abs]; ring
    nlinarith
  fin_cases j
  · simpa using h1
  · simp only [Fin.mk_one, qVec_one, qVec2_def, norm_rot120, h1]
  · simp only [Fin.reduceFinMk, qVec_two, qVec3_def, qVec2_def, norm_rot120, h1]

/-- Under uniform twist ($\omega = 0$) with $K_D = \frac{4\pi}{3a}$ ($a > 0$, $0 < \theta < \pi$),
$|\mathbf{q}| = \frac{8\pi \sin(\theta/2)}{3a}$. -/
theorem moireWavevectorNorm_pureTwist {a θ : ℝ} (ha : 0 < a) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    moireWavevectorNorm (4 * Real.pi / (3 * a)) 0 θ = 8 * Real.pi * Real.sin (θ / 2) / (3 * a) := by
  have hK : 0 < 4 * Real.pi / (3 * a) := by positivity
  have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [moireWavevectorNorm_def, abs_of_pos hK]
  simp only [zero_div, Real.sinh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add, Real.sqrt_sq hsin.le]
  ring

/-- Under uniform twist ($\omega = 0$) with $K_D = \frac{4\pi}{3a}$ ($a > 0$, $0 < \theta < \pi$),
the moiré lattice constant is $L = \frac{a}{2\sin(\theta/2)}$. -/
theorem moireLength_pureTwist {a θ : ℝ} (ha : 0 < a) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    moireLength (4 * Real.pi / (3 * a)) 0 θ = a / (2 * Real.sin (θ / 2)) := by
  have hsin : Real.sin (θ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have ha0 : a ≠ 0 := ha.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [moireLength_def, moireWavevectorNorm_pureTwist ha hθ0 hθπ]; field_simp; ring

/-- For every $j \in \{0, 1, 2\}$, $\hat{\mathbf{q}}^\theta_{j+1} \cdot \mathbf{q}_{j+1} =
2K_D\sin(\theta/2)$. -/
theorem inner_unitTwistVec_qVec (K_D ω θ : ℝ) (j : Fin 3) :
    inner ℝ (unitTwistVec j) (qVec K_D ω θ j) = 2 * K_D * Real.sin (θ / 2) := by
  fin_cases j
  · simp only [Fin.zero_eta, qVec_zero, unitTwistVec_def, qVec1_def, inner_mkPlane,
      Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.sin_zero, Real.cos_zero]; ring
  · simp only [Fin.mk_one, qVec_one, unitTwistVec_def, qVec2_eq_mkPlane, inner_mkPlane,
      Fin.val_one, Nat.cast_one, mul_one, sin_two_pi_div_three_val, cos_two_pi_div_three_val]
    ring_nf; simp only [sq_sqrt_three]; ring
  · simp only [Fin.reduceFinMk, qVec_two, unitTwistVec_def, qVec3_eq_mkPlane, inner_mkPlane,
      Fin.val_two, Nat.cast_ofNat]
    rw [sin_four_pi_div_three_val, cos_four_pi_div_three_val]
    ring_nf; simp only [sq_sqrt_three]; ring

/-! ### 3. Real Trigonometric Expansions of $\mathcal{A}_\mu$ and $\mathcal{S}_\mu$ -/

private theorem exp_neg_I_mul_re (α : ℝ) :
    (Complex.exp (-Complex.I * (α : ℂ))).re = Real.cos α := by
  have h : -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Real.cos_neg]; ring

private theorem exp_neg_I_mul_im (α : ℝ) :
    (Complex.exp (-Complex.I * (α : ℂ))).im = -Real.sin α := by
  have h : -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I]
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Real.sin_neg]; ring

private theorem exp_neg_I_mul_exp_I_re (α φ : ℝ) :
    (Complex.exp (-Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))).re =
      Real.cos α * Real.cos φ + Real.sin α * Real.sin φ := by
  have h1 : -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I := by ring
  rw [h1, h2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Real.cos_neg, Real.sin_neg]
  ring

private theorem exp_neg_I_mul_exp_I_im (α φ : ℝ) :
    (Complex.exp (-Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))).im =
      Real.cos α * Real.sin φ - Real.sin α * Real.cos φ := by
  have h1 : -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I := by ring
  rw [h1, h2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Real.cos_neg, Real.sin_neg]
  ring

private theorem cast_two_pi_div_three (j : Fin 3) :
    (2 * Real.pi * (j : ℝ) / 3 : ℂ) = ((2 * Real.pi * (j : ℝ) / 3 : ℝ) : ℂ) := by
  push_cast; rfl

/-- Real trigonometric expansion of $\mathcal{A}_0(\mathbf{r})$. -/
theorem gaugeA0_eq_sum (v ν K_D ω θ : ℝ) (r : Plane) :
    gaugeA0 v ν K_D ω θ r =
      -(v / ν) * ∑ j : Fin 3, Real.cos (inner ℝ (qVec K_D ω θ j) r) := by
  rw [gaugeA0_def, tunnelingV_def, Complex.re_sum]; simp_rw [exp_neg_I_mul_re]

/-- Real trigonometric expansion of $\mathcal{S}_0(\mathbf{r})$. -/
theorem gaugeS0_eq_sum (v ν K_D ω θ : ℝ) (r : Plane) :
    gaugeS0 v ν K_D ω θ r =
      -(v / ν) * ∑ j : Fin 3, Real.sin (inner ℝ (qVec K_D ω θ j) r) := by
  rw [gaugeS0_def, tunnelingV_def, Complex.im_sum]
  simp_rw [exp_neg_I_mul_im, Finset.sum_neg_distrib]; ring

/-- Real trigonometric expansion of $\mathcal{A}_1(\mathbf{r})$. -/
theorem gaugeA1_eq_sum (u ν K_D ω θ : ℝ) (r : Plane) :
    gaugeA1 u ν K_D ω θ r =
      (u / ν) * ∑ j : Fin 3,
        Real.cos (inner ℝ (qVec K_D ω θ j) r) * Real.cos (2 * Real.pi * (j : ℝ) / 3) := by
  rw [gaugeA1_def, tunnelingU_def, tunnelingU_def, Complex.add_re, Complex.re_sum, Complex.re_sum,
    ← Finset.sum_add_distrib]
  have hterm : ∀ j : Fin 3,
      (Complex.exp (-Complex.I * (inner ℝ (qVec K_D ω θ j) r : ℂ)) *
          Complex.exp (Complex.I * (2 * Real.pi * (j : ℝ) / 3 : ℂ))).re +
        (Complex.exp (-Complex.I * (inner ℝ (qVec K_D ω θ j) (-r) : ℂ)) *
          Complex.exp (Complex.I * (2 * Real.pi * (j : ℝ) / 3 : ℂ))).re =
      2 * (Real.cos (inner ℝ (qVec K_D ω θ j) r) * Real.cos (2 * Real.pi * (j : ℝ) / 3)) := by
    intro j
    rw [inner_neg_right, cast_two_pi_div_three, exp_neg_I_mul_exp_I_re, exp_neg_I_mul_exp_I_re,
      Real.cos_neg, Real.sin_neg]; ring
  simp_rw [hterm, ← Finset.mul_sum]; ring

/-- Real trigonometric expansion of $\mathcal{A}_2(\mathbf{r})$. -/
theorem gaugeA2_eq_sum (u ν K_D ω θ : ℝ) (r : Plane) :
    gaugeA2 u ν K_D ω θ r =
      (u / ν) * ∑ j : Fin 3,
        Real.cos (inner ℝ (qVec K_D ω θ j) r) * Real.sin (2 * Real.pi * (j : ℝ) / 3) := by
  rw [gaugeA2_def, tunnelingU_def, tunnelingU_def, Complex.add_im, Complex.im_sum, Complex.im_sum,
    ← Finset.sum_add_distrib]
  have hterm : ∀ j : Fin 3,
      (Complex.exp (-Complex.I * (inner ℝ (qVec K_D ω θ j) r : ℂ)) *
          Complex.exp (Complex.I * (2 * Real.pi * (j : ℝ) / 3 : ℂ))).im +
        (Complex.exp (-Complex.I * (inner ℝ (qVec K_D ω θ j) (-r) : ℂ)) *
          Complex.exp (Complex.I * (2 * Real.pi * (j : ℝ) / 3 : ℂ))).im =
      2 * (Real.cos (inner ℝ (qVec K_D ω θ j) r) * Real.sin (2 * Real.pi * (j : ℝ) / 3)) := by
    intro j
    rw [inner_neg_right, cast_two_pi_div_three, exp_neg_I_mul_exp_I_im, exp_neg_I_mul_exp_I_im,
      Real.cos_neg, Real.sin_neg]; ring
  simp_rw [hterm, ← Finset.mul_sum]; ring

/-- Real trigonometric expansion of $\mathcal{S}_1(\mathbf{r})$. -/
theorem gaugeS1_eq_sum (u ν K_D ω θ : ℝ) (r : Plane) :
    gaugeS1 u ν K_D ω θ r =
      -(u / ν) * ∑ j : Fin 3,
        Real.sin (inner ℝ (qVec K_D ω θ j) r) * Real.cos (2 * Real.pi * (j : ℝ) / 3) := by
  rw [gaugeS1_def, tunnelingU_def, tunnelingU_def, Complex.sub_im, Complex.im_sum, Complex.im_sum,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin 3,
      (Complex.exp (-Complex.I * (inner ℝ (qVec K_D ω θ j) r : ℂ)) *
          Complex.exp (Complex.I * (2 * Real.pi * (j : ℝ) / 3 : ℂ))).im -
        (Complex.exp (-Complex.I * (inner ℝ (qVec K_D ω θ j) (-r) : ℂ)) *
          Complex.exp (Complex.I * (2 * Real.pi * (j : ℝ) / 3 : ℂ))).im =
      -2 * (Real.sin (inner ℝ (qVec K_D ω θ j) r) * Real.cos (2 * Real.pi * (j : ℝ) / 3)) := by
    intro j
    rw [inner_neg_right, cast_two_pi_div_three, exp_neg_I_mul_exp_I_im, exp_neg_I_mul_exp_I_im,
      Real.cos_neg, Real.sin_neg]; ring
  simp_rw [hterm, ← Finset.mul_sum]; ring

/-- Real trigonometric expansion of $\mathcal{S}_2(\mathbf{r})$. -/
theorem gaugeS2_eq_sum (u ν K_D ω θ : ℝ) (r : Plane) :
    gaugeS2 u ν K_D ω θ r =
      -(u / ν) * ∑ j : Fin 3,
        Real.sin (inner ℝ (qVec K_D ω θ j) r) * Real.sin (2 * Real.pi * (j : ℝ) / 3) := by
  rw [gaugeS2_def, tunnelingU_def, tunnelingU_def, Complex.sub_re, Complex.re_sum, Complex.re_sum,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin 3,
      (Complex.exp (-Complex.I * (inner ℝ (qVec K_D ω θ j) (-r) : ℂ)) *
          Complex.exp (Complex.I * (2 * Real.pi * (j : ℝ) / 3 : ℂ))).re -
        (Complex.exp (-Complex.I * (inner ℝ (qVec K_D ω θ j) r : ℂ)) *
          Complex.exp (Complex.I * (2 * Real.pi * (j : ℝ) / 3 : ℂ))).re =
      -2 * (Real.sin (inner ℝ (qVec K_D ω θ j) r) * Real.sin (2 * Real.pi * (j : ℝ) / 3)) := by
    intro j
    rw [inner_neg_right, cast_two_pi_div_three, exp_neg_I_mul_exp_I_re, exp_neg_I_mul_exp_I_re,
      Real.cos_neg, Real.sin_neg]; ring
  simp_rw [hterm, ← Finset.mul_sum]; ring

/-! ### 4. Spatial Derivatives, Emergent Field Strengths, and Divergencelessness -/

private theorem hasDerivAt_inner_mkPlane_x (q : Plane) (x y : ℝ) :
    HasDerivAt (fun t ↦ inner ℝ q (mkPlane t y)) (q 0) x := by
  have heq : (fun t ↦ inner ℝ q (mkPlane t y)) = (fun t ↦ q 0 * t + q 1 * y) := by
    ext t; simp [inner_plane]
  rw [heq]; simpa using ((hasDerivAt_id x).const_mul (q 0)).add_const (q 1 * y)

private theorem hasDerivAt_inner_mkPlane_y (q : Plane) (x y : ℝ) :
    HasDerivAt (fun t ↦ inner ℝ q (mkPlane x t)) (q 1) y := by
  have heq : (fun t ↦ inner ℝ q (mkPlane x t)) = (fun t ↦ q 0 * x + q 1 * t) := by
    ext t; simp [inner_plane]
  rw [heq]; simpa using (((hasDerivAt_id y).const_mul (q 1)).const_add (q 0 * x))

private theorem hasDerivAt_sum_cos_x (K_D ω θ x y : ℝ) (c : Fin 3 → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∑ j ∈ (Finset.univ : Finset (Fin 3)),
        Real.cos (inner ℝ (qVec K_D ω θ j) (mkPlane t y)) * c j)
      (∑ j ∈ (Finset.univ : Finset (Fin 3)),
        -Real.sin (inner ℝ (qVec K_D ω θ j) (mkPlane x y)) * qVec K_D ω θ j 0 * c j) x := by
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  exact ((Real.hasDerivAt_cos _).comp x (hasDerivAt_inner_mkPlane_x _ x y)).mul_const (c j)

private theorem hasDerivAt_sum_cos_y (K_D ω θ x y : ℝ) (c : Fin 3 → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∑ j ∈ (Finset.univ : Finset (Fin 3)),
        Real.cos (inner ℝ (qVec K_D ω θ j) (mkPlane x t)) * c j)
      (∑ j ∈ (Finset.univ : Finset (Fin 3)),
        -Real.sin (inner ℝ (qVec K_D ω θ j) (mkPlane x y)) * qVec K_D ω θ j 1 * c j) y := by
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  exact ((Real.hasDerivAt_cos _).comp y (hasDerivAt_inner_mkPlane_y _ x y)).mul_const (c j)

private theorem hasDerivAt_sum_sin_x (K_D ω θ x y : ℝ) (c : Fin 3 → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∑ j ∈ (Finset.univ : Finset (Fin 3)),
        Real.sin (inner ℝ (qVec K_D ω θ j) (mkPlane t y)) * c j)
      (∑ j ∈ (Finset.univ : Finset (Fin 3)),
        Real.cos (inner ℝ (qVec K_D ω θ j) (mkPlane x y)) * qVec K_D ω θ j 0 * c j) x := by
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  exact ((Real.hasDerivAt_sin _).comp x (hasDerivAt_inner_mkPlane_x _ x y)).mul_const (c j)

private theorem hasDerivAt_sum_sin_y (K_D ω θ x y : ℝ) (c : Fin 3 → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∑ j ∈ (Finset.univ : Finset (Fin 3)),
        Real.sin (inner ℝ (qVec K_D ω θ j) (mkPlane x t)) * c j)
      (∑ j ∈ (Finset.univ : Finset (Fin 3)),
        Real.cos (inner ℝ (qVec K_D ω θ j) (mkPlane x y)) * qVec K_D ω θ j 1 * c j) y := by
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  exact ((Real.hasDerivAt_sin _).comp y (hasDerivAt_inner_mkPlane_y _ x y)).mul_const (c j)

/-- Exact $x$-derivative $\partial_1\mathcal{A}_1(x, y)$. -/
theorem hasDerivAt_gaugeA1_x (u ν K_D ω θ x y : ℝ) :
    HasDerivAt (fun t ↦ gaugeA1 u ν K_D ω θ (mkPlane t y))
      (-(u / ν) * ∑ j : Fin 3,
        qVec K_D ω θ j 0 * Real.cos (2 * Real.pi * (j : ℝ) / 3) *
          Real.sin (inner ℝ (qVec K_D ω θ j) (mkPlane x y))) x := by
  have heq : (fun t ↦ gaugeA1 u ν K_D ω θ (mkPlane t y)) =
      (fun t ↦ (u / ν) * ∑ j ∈ (Finset.univ : Finset (Fin 3)),
        Real.cos (inner ℝ (qVec K_D ω θ j) (mkPlane t y)) *
          Real.cos (2 * Real.pi * (j : ℝ) / 3)) := funext fun t ↦ gaugeA1_eq_sum _ _ _ _ _ _
  rw [heq]
  convert (hasDerivAt_sum_cos_x K_D ω θ x y _).const_mul (u / ν) using 1
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact $y$-derivative $\partial_2\mathcal{A}_1(x, y)$. -/
theorem hasDerivAt_gaugeA1_y (u ν K_D ω θ x y : ℝ) :
    HasDerivAt (fun t ↦ gaugeA1 u ν K_D ω θ (mkPlane x t))
      (-(u / ν) * ∑ j : Fin 3,
        qVec K_D ω θ j 1 * Real.cos (2 * Real.pi * (j : ℝ) / 3) *
          Real.sin (inner ℝ (qVec K_D ω θ j) (mkPlane x y))) y := by
  have heq : (fun t ↦ gaugeA1 u ν K_D ω θ (mkPlane x t)) =
      (fun t ↦ (u / ν) * ∑ j ∈ (Finset.univ : Finset (Fin 3)),
        Real.cos (inner ℝ (qVec K_D ω θ j) (mkPlane x t)) *
          Real.cos (2 * Real.pi * (j : ℝ) / 3)) := funext fun t ↦ gaugeA1_eq_sum _ _ _ _ _ _
  rw [heq]
  convert (hasDerivAt_sum_cos_y K_D ω θ x y _).const_mul (u / ν) using 1
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact $x$-derivative $\partial_1\mathcal{A}_2(x, y)$. -/
theorem hasDerivAt_gaugeA2_x (u ν K_D ω θ x y : ℝ) :
    HasDerivAt (fun t ↦ gaugeA2 u ν K_D ω θ (mkPlane t y))
      (-(u / ν) * ∑ j : Fin 3,
        qVec K_D ω θ j 0 * Real.sin (2 * Real.pi * (j : ℝ) / 3) *
          Real.sin (inner ℝ (qVec K_D ω θ j) (mkPlane x y))) x := by
  have heq : (fun t ↦ gaugeA2 u ν K_D ω θ (mkPlane t y)) =
      (fun t ↦ (u / ν) * ∑ j ∈ (Finset.univ : Finset (Fin 3)),
        Real.cos (inner ℝ (qVec K_D ω θ j) (mkPlane t y)) *
          Real.sin (2 * Real.pi * (j : ℝ) / 3)) := funext fun t ↦ gaugeA2_eq_sum _ _ _ _ _ _
  rw [heq]
  convert (hasDerivAt_sum_cos_x K_D ω θ x y _).const_mul (u / ν) using 1
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact $y$-derivative $\partial_2\mathcal{A}_2(x, y)$. -/
theorem hasDerivAt_gaugeA2_y (u ν K_D ω θ x y : ℝ) :
    HasDerivAt (fun t ↦ gaugeA2 u ν K_D ω θ (mkPlane x t))
      (-(u / ν) * ∑ j : Fin 3,
        qVec K_D ω θ j 1 * Real.sin (2 * Real.pi * (j : ℝ) / 3) *
          Real.sin (inner ℝ (qVec K_D ω θ j) (mkPlane x y))) y := by
  have heq : (fun t ↦ gaugeA2 u ν K_D ω θ (mkPlane x t)) =
      (fun t ↦ (u / ν) * ∑ j ∈ (Finset.univ : Finset (Fin 3)),
        Real.cos (inner ℝ (qVec K_D ω θ j) (mkPlane x t)) *
          Real.sin (2 * Real.pi * (j : ℝ) / 3)) := funext fun t ↦ gaugeA2_eq_sum _ _ _ _ _ _
  rw [heq]
  convert (hasDerivAt_sum_cos_y K_D ω θ x y _).const_mul (u / ν) using 1
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact $x$-derivative $\partial_1\mathcal{S}_1(x, y)$. -/
theorem hasDerivAt_gaugeS1_x (u ν K_D ω θ x y : ℝ) :
    HasDerivAt (fun t ↦ gaugeS1 u ν K_D ω θ (mkPlane t y))
      (-(u / ν) * ∑ j : Fin 3,
        qVec K_D ω θ j 0 * Real.cos (2 * Real.pi * (j : ℝ) / 3) *
          Real.cos (inner ℝ (qVec K_D ω θ j) (mkPlane x y))) x := by
  have heq : (fun t ↦ gaugeS1 u ν K_D ω θ (mkPlane t y)) =
      (fun t ↦ -(u / ν) * ∑ j ∈ (Finset.univ : Finset (Fin 3)),
        Real.sin (inner ℝ (qVec K_D ω θ j) (mkPlane t y)) *
          Real.cos (2 * Real.pi * (j : ℝ) / 3)) := funext fun t ↦ gaugeS1_eq_sum _ _ _ _ _ _
  rw [heq]
  convert (hasDerivAt_sum_sin_x K_D ω θ x y _).const_mul (-(u / ν)) using 1
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact $y$-derivative $\partial_2\mathcal{S}_1(x, y)$. -/
theorem hasDerivAt_gaugeS1_y (u ν K_D ω θ x y : ℝ) :
    HasDerivAt (fun t ↦ gaugeS1 u ν K_D ω θ (mkPlane x t))
      (-(u / ν) * ∑ j : Fin 3,
        qVec K_D ω θ j 1 * Real.cos (2 * Real.pi * (j : ℝ) / 3) *
          Real.cos (inner ℝ (qVec K_D ω θ j) (mkPlane x y))) y := by
  have heq : (fun t ↦ gaugeS1 u ν K_D ω θ (mkPlane x t)) =
      (fun t ↦ -(u / ν) * ∑ j ∈ (Finset.univ : Finset (Fin 3)),
        Real.sin (inner ℝ (qVec K_D ω θ j) (mkPlane x t)) *
          Real.cos (2 * Real.pi * (j : ℝ) / 3)) := funext fun t ↦ gaugeS1_eq_sum _ _ _ _ _ _
  rw [heq]
  convert (hasDerivAt_sum_sin_y K_D ω θ x y _).const_mul (-(u / ν)) using 1
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact $x$-derivative $\partial_1\mathcal{S}_2(x, y)$. -/
theorem hasDerivAt_gaugeS2_x (u ν K_D ω θ x y : ℝ) :
    HasDerivAt (fun t ↦ gaugeS2 u ν K_D ω θ (mkPlane t y))
      (-(u / ν) * ∑ j : Fin 3,
        qVec K_D ω θ j 0 * Real.sin (2 * Real.pi * (j : ℝ) / 3) *
          Real.cos (inner ℝ (qVec K_D ω θ j) (mkPlane x y))) x := by
  have heq : (fun t ↦ gaugeS2 u ν K_D ω θ (mkPlane t y)) =
      (fun t ↦ -(u / ν) * ∑ j ∈ (Finset.univ : Finset (Fin 3)),
        Real.sin (inner ℝ (qVec K_D ω θ j) (mkPlane t y)) *
          Real.sin (2 * Real.pi * (j : ℝ) / 3)) := funext fun t ↦ gaugeS2_eq_sum _ _ _ _ _ _
  rw [heq]
  convert (hasDerivAt_sum_sin_x K_D ω θ x y _).const_mul (-(u / ν)) using 1
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact $y$-derivative $\partial_2\mathcal{S}_2(x, y)$. -/
theorem hasDerivAt_gaugeS2_y (u ν K_D ω θ x y : ℝ) :
    HasDerivAt (fun t ↦ gaugeS2 u ν K_D ω θ (mkPlane x t))
      (-(u / ν) * ∑ j : Fin 3,
        qVec K_D ω θ j 1 * Real.sin (2 * Real.pi * (j : ℝ) / 3) *
          Real.cos (inner ℝ (qVec K_D ω θ j) (mkPlane x y))) y := by
  have heq : (fun t ↦ gaugeS2 u ν K_D ω θ (mkPlane x t)) =
      (fun t ↦ -(u / ν) * ∑ j ∈ (Finset.univ : Finset (Fin 3)),
        Real.sin (inner ℝ (qVec K_D ω θ j) (mkPlane x t)) *
          Real.sin (2 * Real.pi * (j : ℝ) / 3)) := funext fun t ↦ gaugeS2_eq_sum _ _ _ _ _ _
  rw [heq]
  convert (hasDerivAt_sum_sin_y K_D ω θ x y _).const_mul (-(u / ν)) using 1
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact curl of the spatial emergent chiral gauge potential:
$B(\mathbf{r}) = \partial_2 \mathcal{A}_1 - \partial_1 \mathcal{A}_2 =
\frac{u}{\nu}\sum_{j=0}^2 (\hat{\mathbf{q}}^\theta_{j+1} \cdot \mathbf{q}_{j+1})
\sin(\mathbf{q}_{j+1} \cdot \mathbf{r})$. -/
theorem curl_gaugeA_eq_emergentB (u ν K_D ω θ x y : ℝ) :
    deriv (fun t ↦ gaugeA1 u ν K_D ω θ (mkPlane x t)) y -
      deriv (fun t ↦ gaugeA2 u ν K_D ω θ (mkPlane t y)) x =
        emergentB u ν K_D ω θ (mkPlane x y) := by
  rw [(hasDerivAt_gaugeA1_y u ν K_D ω θ x y).deriv,
    (hasDerivAt_gaugeA2_x u ν K_D ω θ x y).deriv, emergentB_def]
  rw [← mul_sub, ← Finset.sum_sub_distrib (G := ℝ), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [inner_plane, unitTwistVec_def, mkPlane_apply_zero, mkPlane_apply_one]; ring

/-- Exact spin field strength formula:
$F^{\mathcal{S}}_{12}(\mathbf{r}) \equiv \partial_2 \mathcal{S}_1 - \partial_1 \mathcal{S}_2 =
\frac{u}{\nu}\sum_{j=0}^2 (\hat{\mathbf{q}}^\theta_{j+1} \cdot \mathbf{q}_{j+1})
\cos(\mathbf{q}_{j+1} \cdot \mathbf{r})$. -/
theorem curl_gaugeS_eq_emergentSpinField (u ν K_D ω θ x y : ℝ) :
    deriv (fun t ↦ gaugeS1 u ν K_D ω θ (mkPlane x t)) y -
      deriv (fun t ↦ gaugeS2 u ν K_D ω θ (mkPlane t y)) x =
        emergentSpinField u ν K_D ω θ (mkPlane x y) := by
  rw [(hasDerivAt_gaugeS1_y u ν K_D ω θ x y).deriv,
    (hasDerivAt_gaugeS2_x u ν K_D ω θ x y).deriv, emergentSpinField_def]
  rw [← mul_sub, ← Finset.sum_sub_distrib (G := ℝ), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [inner_plane, unitTwistVec_def, mkPlane_apply_zero, mkPlane_apply_one]; ring

/-- Simplified sine-sum form of $B(\mathbf{r})$ obtained by factoring out the $j$-independent
projection $\hat{\mathbf{q}}^\theta_{j+1} \cdot \mathbf{q}_{j+1} = 2K_D\sin(\theta/2)$. -/
theorem emergentB_eq_sum_sin (u ν K_D ω θ : ℝ) (r : Plane) :
    emergentB u ν K_D ω θ r =
      (u / ν) * (2 * K_D * Real.sin (θ / 2)) *
        ∑ j : Fin 3, Real.sin (inner ℝ (qVec K_D ω θ j) r) := by
  rw [emergentB_def]; simp_rw [inner_unitTwistVec_qVec]; rw [← Finset.mul_sum]; ring

/-- Simplified cosine-sum form of $F^{\mathcal{S}}_{12}(\mathbf{r})$. -/
theorem emergentSpinField_eq_sum_cos (u ν K_D ω θ : ℝ) (r : Plane) :
    emergentSpinField u ν K_D ω θ r =
      (u / ν) * (2 * K_D * Real.sin (θ / 2)) *
        ∑ j : Fin 3, Real.cos (inner ℝ (qVec K_D ω θ j) r) := by
  rw [emergentSpinField_def]; simp_rw [inner_unitTwistVec_qVec]; rw [← Finset.mul_sum]; ring

/-- Proportionality between the chiral scalar potential $\mathcal{A}_0$ and the spin field
strength $F^{\mathcal{S}}_{12}$. -/
theorem gaugeA0_eq_prop_emergentSpinField {u K_D θ : ℝ} (v ν ω : ℝ) (r : Plane)
    (hu : u ≠ 0) (hK : K_D ≠ 0) (hθ : Real.sin (θ / 2) ≠ 0) :
    gaugeA0 v ν K_D ω θ r =
      -(v / (u * (2 * K_D * Real.sin (θ / 2)))) * emergentSpinField u ν K_D ω θ r := by
  rw [gaugeA0_eq_sum, emergentSpinField_eq_sum_cos]
  have hc : u * (2 * K_D * Real.sin (θ / 2)) ≠ 0 :=
    mul_ne_zero hu (mul_ne_zero (mul_ne_zero two_ne_zero hK) hθ)
  field_simp

/-- Proportionality between the spin scalar potential $\mathcal{S}_0$ and the emergent magnetic
field $B(\mathbf{r})$. -/
theorem gaugeS0_eq_prop_emergentB {u K_D θ : ℝ} (v ν ω : ℝ) (r : Plane)
    (hu : u ≠ 0) (hK : K_D ≠ 0) (hθ : Real.sin (θ / 2) ≠ 0) :
    gaugeS0 v ν K_D ω θ r =
      -(v / (u * (2 * K_D * Real.sin (θ / 2)))) * emergentB u ν K_D ω θ r := by
  rw [gaugeS0_eq_sum, emergentB_eq_sum_sin]
  have hc : u * (2 * K_D * Real.sin (θ / 2)) ≠ 0 :=
    mul_ne_zero hu (mul_ne_zero (mul_ne_zero two_ne_zero hK) hθ)
  field_simp

private theorem pureTwist_dot_cos_sin_eq_zero (K_D θ : ℝ) (j : Fin 3) :
    qVec K_D 0 θ j 0 * Real.cos (2 * Real.pi * (j : ℝ) / 3) +
      qVec K_D 0 θ j 1 * Real.sin (2 * Real.pi * (j : ℝ) / 3) = 0 := by
  fin_cases j
  · simp [qVec1_pureTwist]
  · simp only [Fin.mk_one, qVec_one, qVec2_pureTwist, mkPlane_apply_zero, mkPlane_apply_one,
      Nat.cast_one, mul_one, cos_two_pi_div_three_val, sin_two_pi_div_three_val]; ring
  · simp only [Fin.reduceFinMk, qVec_two, qVec3_pureTwist, mkPlane_apply_zero, mkPlane_apply_one,
      Nat.cast_ofNat]
    rw [cos_four_pi_div_three_val, sin_four_pi_div_three_val]; ring

/-- Under uniform twist ($\omega = 0$), $\mathcal{A}_a$ is divergenceless:
$\partial_1 \mathcal{A}_1 + \partial_2 \mathcal{A}_2 = 0$. -/
theorem div_gaugeA_pureTwist_eq_zero (u ν K_D θ x y : ℝ) :
    deriv (fun t ↦ gaugeA1 u ν K_D 0 θ (mkPlane t y)) x +
      deriv (fun t ↦ gaugeA2 u ν K_D 0 θ (mkPlane x t)) y = 0 := by
  rw [(hasDerivAt_gaugeA1_x u ν K_D 0 θ x y).deriv,
    (hasDerivAt_gaugeA2_y u ν K_D 0 θ x y).deriv, ← mul_add, ← Finset.sum_add_distrib]
  have hzero : (∑ j : Fin 3,
      (qVec K_D 0 θ j 0 * Real.cos (2 * Real.pi * (j : ℝ) / 3) *
          Real.sin (inner ℝ (qVec K_D 0 θ j) (mkPlane x y)) +
        qVec K_D 0 θ j 1 * Real.sin (2 * Real.pi * (j : ℝ) / 3) *
          Real.sin (inner ℝ (qVec K_D 0 θ j) (mkPlane x y)))) = (0 : ℝ) := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    linear_combination
      pureTwist_dot_cos_sin_eq_zero K_D θ j * Real.sin (inner ℝ (qVec K_D 0 θ j) (mkPlane x y))
  rw [hzero, mul_zero]

/-- Under uniform twist ($\omega = 0$), $\mathcal{S}_a$ is divergenceless:
$\partial_1 \mathcal{S}_1 + \partial_2 \mathcal{S}_2 = 0$. -/
theorem div_gaugeS_pureTwist_eq_zero (u ν K_D θ x y : ℝ) :
    deriv (fun t ↦ gaugeS1 u ν K_D 0 θ (mkPlane t y)) x +
      deriv (fun t ↦ gaugeS2 u ν K_D 0 θ (mkPlane x t)) y = 0 := by
  rw [(hasDerivAt_gaugeS1_x u ν K_D 0 θ x y).deriv,
    (hasDerivAt_gaugeS2_y u ν K_D 0 θ x y).deriv, ← mul_add, ← Finset.sum_add_distrib]
  have hzero : (∑ j : Fin 3,
      (qVec K_D 0 θ j 0 * Real.cos (2 * Real.pi * (j : ℝ) / 3) *
          Real.cos (inner ℝ (qVec K_D 0 θ j) (mkPlane x y)) +
        qVec K_D 0 θ j 1 * Real.sin (2 * Real.pi * (j : ℝ) / 3) *
          Real.cos (inner ℝ (qVec K_D 0 θ j) (mkPlane x y)))) = (0 : ℝ) := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    linear_combination
      pureTwist_dot_cos_sin_eq_zero K_D θ j * Real.cos (inner ℝ (qVec K_D 0 θ j) (mkPlane x y))
  rw [hzero, mul_zero]

/-! ### 5. Nodal Factorization of $B(\mathbf{r})$ and Boundary Properties of $\mathcal{S}_a$ -/

private theorem sin_add_sin_add_sin_of_sum_zero {α₁ α₂ α₃ : ℝ} (h : α₁ + α₂ + α₃ = 0) :
    Real.sin α₁ + Real.sin α₂ + Real.sin α₃ =
      -4 * Real.sin (α₁ / 2) * Real.sin (α₂ / 2) * Real.sin (α₃ / 2) := by
  have h3 : α₃ = -(α₁ + α₂) := by linarith
  have e1 : α₁ = 2 * (α₁ / 2) := by ring
  have e2 : α₂ = 2 * (α₂ / 2) := by ring
  have e12 : 2 * (α₁ / 2) + 2 * (α₂ / 2) = 2 * (α₁ / 2 + α₂ / 2) := by ring
  have e3h : -(α₁ + α₂) / 2 = -(α₁ / 2 + α₂ / 2) := by ring
  rw [h3, e3h, Real.sin_neg, Real.sin_neg]
  conv_lhs => rw [e1, e2, e12, Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul]
  rw [Real.sin_add, Real.cos_add]
  have hsq1 : Real.sin (α₁ / 2) ^ 2 + Real.cos (α₁ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hsq2 : Real.sin (α₂ / 2) ^ 2 + Real.cos (α₂ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  linear_combination
    (-2 * Real.sin (α₁ / 2) * Real.cos (α₁ / 2)) * hsq2 +
      (-2 * Real.sin (α₂ / 2) * Real.cos (α₂ / 2)) * hsq1

/-- Nodal product factorization of the emergent magnetic field:
$B(\mathbf{r}) = -4\frac{u}{\nu}(2K_D\sin\frac{\theta}{2})
\sin\frac{\mathbf{q}_1\cdot\mathbf{r}}{2}
\sin\frac{\mathbf{q}_2\cdot\mathbf{r}}{2}
\sin\frac{\mathbf{q}_3\cdot\mathbf{r}}{2}$. -/
theorem emergentB_eq_prod_sin (u ν K_D ω θ : ℝ) (r : Plane) :
    emergentB u ν K_D ω θ r =
      -4 * (u / ν) * (2 * K_D * Real.sin (θ / 2)) *
        Real.sin (inner ℝ (qVec1 K_D ω θ) r / 2) *
        Real.sin (inner ℝ (qVec2 K_D ω θ) r / 2) *
        Real.sin (inner ℝ (qVec3 K_D ω θ) r / 2) := by
  rw [emergentB_eq_sum_sin, Fin.sum_univ_three]
  simp only [qVec_zero, qVec_one, qVec_two]
  rw [sin_add_sin_add_sin_of_sum_zero (inner_qVec_sum K_D ω θ r)]; ring

/-- Strict positivity of $B(\mathbf{r})$ on the interior of the fundamental nodal triangle
$\triangledown$ when $\frac{u}{\nu} \cdot 2K_D\sin(\theta/2) > 0$. -/
theorem emergentB_pos_of_interior_nodalTriangle {u ν K_D ω θ : ℝ} {r : Plane}
    (hcoeff : 0 < (u / ν) * (2 * K_D * Real.sin (θ / 2)))
    (h1 : 0 < inner ℝ (qVec1 K_D ω θ) r)
    (h2 : 0 < inner ℝ (qVec2 K_D ω θ) r)
    (h3 : inner ℝ (qVec1 K_D ω θ) r + inner ℝ (qVec2 K_D ω θ) r < 2 * Real.pi) :
    0 < emergentB u ν K_D ω θ r := by
  rw [emergentB_eq_prod_sin]
  have hs1 : 0 < Real.sin (inner ℝ (qVec1 K_D ω θ) r / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : 0 < Real.sin (inner ℝ (qVec2 K_D ω θ) r / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsum := inner_qVec_sum K_D ω θ r
  have hq3_neg : inner ℝ (qVec3 K_D ω θ) r / 2 < 0 := by linarith
  have hq3_gt : -Real.pi < inner ℝ (qVec3 K_D ω θ) r / 2 := by linarith
  have hs3_pos : 0 < Real.sin (-(inner ℝ (qVec3 K_D ω θ) r / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs3 : Real.sin (inner ℝ (qVec3 K_D ω θ) r / 2) < 0 := by
    have := Real.sin_neg (inner ℝ (qVec3 K_D ω θ) r / 2); linarith
  have hprod : 0 <
      ((u / ν) * (2 * K_D * Real.sin (θ / 2))) *
        Real.sin (inner ℝ (qVec1 K_D ω θ) r / 2) *
        Real.sin (inner ℝ (qVec2 K_D ω θ) r / 2) *
        (-Real.sin (inner ℝ (qVec3 K_D ω θ) r / 2)) := by
    have : 0 < -Real.sin (inner ℝ (qVec3 K_D ω θ) r / 2) := by linarith
    positivity
  linarith

private theorem gaugeS1_expanded (u ν K_D ω θ : ℝ) (r : Plane) :
    gaugeS1 u ν K_D ω θ r =
      -(u / ν) *
        (Real.sin (inner ℝ (qVec1 K_D ω θ) r) -
          (1 / 2 : ℝ) * Real.sin (inner ℝ (qVec2 K_D ω θ) r) -
          (1 / 2 : ℝ) * Real.sin (inner ℝ (qVec3 K_D ω θ) r)) := by
  rw [gaugeS1_eq_sum, Fin.sum_univ_three]
  simp only [qVec_zero, qVec_one, qVec_two, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div,
    Real.cos_zero, Fin.val_one, Nat.cast_one, mul_one, cos_two_pi_div_three_val, Fin.val_two,
    Nat.cast_ofNat]
  rw [cos_four_pi_div_three_val]; ring

private theorem gaugeS2_expanded (u ν K_D ω θ : ℝ) (r : Plane) :
    gaugeS2 u ν K_D ω θ r =
      -(u / ν) *
        ((Real.sqrt 3 / 2) * Real.sin (inner ℝ (qVec2 K_D ω θ) r) -
          (Real.sqrt 3 / 2) * Real.sin (inner ℝ (qVec3 K_D ω θ) r)) := by
  rw [gaugeS2_eq_sum, Fin.sum_univ_three]
  simp only [qVec_zero, qVec_one, qVec_two, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div,
    Real.sin_zero, Fin.val_one, Nat.cast_one, mul_one, sin_two_pi_div_three_val, Fin.val_two,
    Nat.cast_ofNat]
  rw [sin_four_pi_div_three_val]; ring

/-- Boundary orthogonality of $\mathcal{S} = (\mathcal{S}_1, \mathcal{S}_2)$ on Edge 1
($\mathbf{q}_1 \cdot \mathbf{r} = 0$, tangent $(1, 0)$) of $\triangledown$. -/
theorem gaugeS_edge1_orth (u ν K_D θ : ℝ) {r : Plane}
    (h : inner ℝ (qVec1 K_D 0 θ) r = 0) :
    gaugeS1 u ν K_D 0 θ r = 0 := by
  have hsum := inner_qVec_sum K_D 0 θ r
  have h3 : inner ℝ (qVec3 K_D 0 θ) r = -inner ℝ (qVec2 K_D 0 θ) r := by linarith
  rw [gaugeS1_expanded, h, h3, Real.sin_zero, Real.sin_neg]; ring

/-- Boundary orthogonality of $\mathcal{S} = (\mathcal{S}_1, \mathcal{S}_2)$ on Edge 2
($\mathbf{q}_2 \cdot \mathbf{r} = 0$, tangent $(-1/2, \sqrt{3}/2)$) of $\triangledown$. -/
theorem gaugeS_edge2_orth (u ν K_D θ : ℝ) {r : Plane}
    (h : inner ℝ (qVec2 K_D 0 θ) r = 0) :
    -(1 / 2 : ℝ) * gaugeS1 u ν K_D 0 θ r + (Real.sqrt 3 / 2) * gaugeS2 u ν K_D 0 θ r = 0 := by
  have hsum := inner_qVec_sum K_D 0 θ r
  have h3 : inner ℝ (qVec3 K_D 0 θ) r = -inner ℝ (qVec1 K_D 0 θ) r := by linarith
  rw [gaugeS1_expanded, gaugeS2_expanded, h, h3, Real.sin_zero, Real.sin_neg]
  ring_nf; simp only [sq_sqrt_three]; ring

/-- Boundary orthogonality of $\mathcal{S} = (\mathcal{S}_1, \mathcal{S}_2)$ on Edge 3
($\mathbf{q}_1 \cdot \mathbf{r} + \mathbf{q}_2 \cdot \mathbf{r} = 2\pi$, tangent
$(-1/2, -\sqrt{3}/2)$) of $\triangledown$. -/
theorem gaugeS_edge3_orth (u ν K_D θ : ℝ) {r : Plane}
    (h : inner ℝ (qVec1 K_D 0 θ) r + inner ℝ (qVec2 K_D 0 θ) r = 2 * Real.pi) :
    -(1 / 2 : ℝ) * gaugeS1 u ν K_D 0 θ r - (Real.sqrt 3 / 2) * gaugeS2 u ν K_D 0 θ r = 0 := by
  have hsum := inner_qVec_sum K_D 0 θ r
  have h3 : inner ℝ (qVec3 K_D 0 θ) r = -(2 * Real.pi) := by linarith
  have h2 : inner ℝ (qVec2 K_D 0 θ) r = 2 * Real.pi - inner ℝ (qVec1 K_D 0 θ) r := by linarith
  have hs3 : Real.sin (inner ℝ (qVec3 K_D 0 θ) r) = 0 := by
    rw [h3, Real.sin_neg, Real.sin_two_pi, neg_zero]
  have hs2 : Real.sin (inner ℝ (qVec2 K_D 0 θ) r) = -Real.sin (inner ℝ (qVec1 K_D 0 θ) r) := by
    rw [h2, Real.sin_two_pi_sub]
  rw [gaugeS1_expanded, gaugeS2_expanded, hs2, hs3]
  ring_nf; simp only [sq_sqrt_three]; ring

/-- Vanishing of the spin gauge field $\mathcal{S}_a$ at every point of the nodal vertex and
edge-midpoint lattice where $\mathbf{q}_1 \cdot \mathbf{r} \in \pi\mathbb{Z}$ and
$\mathbf{q}_2 \cdot \mathbf{r} \in \pi\mathbb{Z}$. -/
theorem gaugeS_eq_zero_of_nodal_vertex (u ν K_D ω θ : ℝ) {r : Plane}
    (h : ∃ m n : ℤ, inner ℝ (qVec1 K_D ω θ) r = Real.pi * (m : ℝ) ∧
      inner ℝ (qVec2 K_D ω θ) r = Real.pi * (n : ℝ)) :
    gaugeS1 u ν K_D ω θ r = 0 ∧ gaugeS2 u ν K_D ω θ r = 0 := by
  rcases h with ⟨m, n, h1, h2⟩
  have hsum := inner_qVec_sum K_D ω θ r
  have h3 : inner ℝ (qVec3 K_D ω θ) r = Real.pi * ((-(m + n) : ℤ) : ℝ) := by
    push_cast; linarith
  have hs1 : Real.sin (inner ℝ (qVec1 K_D ω θ) r) = 0 := by
    rw [h1, mul_comm]; exact Real.sin_int_mul_pi m
  have hs2 : Real.sin (inner ℝ (qVec2 K_D ω θ) r) = 0 := by
    rw [h2, mul_comm]; exact Real.sin_int_mul_pi n
  have hs3 : Real.sin (inner ℝ (qVec3 K_D ω θ) r) = 0 := by
    rw [h3, mul_comm]; exact Real.sin_int_mul_pi (-(m + n))
  rw [gaugeS1_expanded, gaugeS2_expanded, hs1, hs2, hs3]
  exact ⟨by ring, by ring⟩

/-- Vanishing of the spin gauge field $\mathcal{S}_a$ whenever
$\sin(\mathbf{q}_1 \cdot \mathbf{r}) = \sin(\mathbf{q}_2 \cdot \mathbf{r}) =
\sin(\mathbf{q}_3 \cdot \mathbf{r})$. -/
theorem gaugeS_eq_zero_of_equal_sin (u ν K_D ω θ : ℝ) {r : Plane}
    (h12 : Real.sin (inner ℝ (qVec1 K_D ω θ) r) = Real.sin (inner ℝ (qVec2 K_D ω θ) r))
    (h23 : Real.sin (inner ℝ (qVec2 K_D ω θ) r) = Real.sin (inner ℝ (qVec3 K_D ω θ) r)) :
    gaugeS1 u ν K_D ω θ r = 0 ∧ gaugeS2 u ν K_D ω θ r = 0 := by
  rw [gaugeS1_expanded, gaugeS2_expanded, h12, h23]
  exact ⟨by ring, by ring⟩

/-! ### 6. Moiré Superlattice Periodicity ($\sqrt{3}L$ Translations) -/

/-- General reciprocal-lattice translation invariance of the tunneling potentials and emergent
gauge fields: whenever $\mathbf{q}_j \cdot \mathbf{R} \in 2\pi\mathbb{Z}$ for $j = 1, 2, 3$,
all potentials and field strengths are invariant under
$\mathbf{r} \mapsto \mathbf{r} + \mathbf{R}$. -/
theorem emergentFields_periodic_of_reciprocal_lattice (v u ν K_D ω θ : ℝ) (r R : Plane)
    (hR : ∀ j : Fin 3, ∃ n : ℤ, inner ℝ (qVec K_D ω θ j) R = 2 * Real.pi * (n : ℝ)) :
    tunnelingV K_D ω θ (r + R) = tunnelingV K_D ω θ r ∧
    tunnelingU K_D ω θ (r + R) = tunnelingU K_D ω θ r ∧
    gaugeA0 v ν K_D ω θ (r + R) = gaugeA0 v ν K_D ω θ r ∧
    gaugeA1 u ν K_D ω θ (r + R) = gaugeA1 u ν K_D ω θ r ∧
    gaugeA2 u ν K_D ω θ (r + R) = gaugeA2 u ν K_D ω θ r ∧
    gaugeS0 v ν K_D ω θ (r + R) = gaugeS0 v ν K_D ω θ r ∧
    gaugeS1 u ν K_D ω θ (r + R) = gaugeS1 u ν K_D ω θ r ∧
    gaugeS2 u ν K_D ω θ (r + R) = gaugeS2 u ν K_D ω θ r ∧
    emergentB u ν K_D ω θ (r + R) = emergentB u ν K_D ω θ r ∧
    emergentSpinField u ν K_D ω θ (r + R) = emergentSpinField u ν K_D ω θ r := by
  have hexp_pos : ∀ j : Fin 3,
      Complex.exp (-Complex.I * (inner ℝ (qVec K_D ω θ j) (r + R) : ℂ)) =
        Complex.exp (-Complex.I * (inner ℝ (qVec K_D ω θ j) r : ℂ)) := by
    intro j
    rcases hR j with ⟨n, hn⟩
    rw [inner_add_right, hn, Complex.ofReal_add, mul_add, Complex.exp_add]
    have h1 : -Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) =
        ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hexp_neg : ∀ j : Fin 3,
      Complex.exp (-Complex.I * (inner ℝ (qVec K_D ω θ j) (-(r + R)) : ℂ)) =
        Complex.exp (-Complex.I * (inner ℝ (qVec K_D ω θ j) (-r) : ℂ)) := by
    intro j
    rcases hR j with ⟨n, hn⟩
    have harg : inner ℝ (qVec K_D ω θ j) (-(r + R)) =
        inner ℝ (qVec K_D ω θ j) (-r) + 2 * Real.pi * ((-n : ℤ) : ℝ) := by
      rw [neg_add, inner_add_right, inner_neg_right, inner_neg_right, hn]
      push_cast; ring
    rw [harg, Complex.ofReal_add, mul_add, Complex.exp_add]
    have h1 : -Complex.I * ((2 * Real.pi * ((-n : ℤ) : ℝ) : ℝ) : ℂ) =
        (n : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hsin : ∀ j : Fin 3,
      Real.sin (inner ℝ (qVec K_D ω θ j) (r + R)) =
        Real.sin (inner ℝ (qVec K_D ω θ j) r) := by
    intro j
    rcases hR j with ⟨n, hn⟩
    rw [inner_add_right, hn, show 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) by ring]
    exact Real.sin_add_int_mul_two_pi _ n
  have hcos : ∀ j : Fin 3,
      Real.cos (inner ℝ (qVec K_D ω θ j) (r + R)) =
        Real.cos (inner ℝ (qVec K_D ω θ j) r) := by
    intro j
    rcases hR j with ⟨n, hn⟩
    rw [inner_add_right, hn, show 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) by ring]
    exact Real.cos_add_int_mul_two_pi _ n
  have hV : tunnelingV K_D ω θ (r + R) = tunnelingV K_D ω θ r := by
    rw [tunnelingV_def, tunnelingV_def]
    exact Finset.sum_congr rfl fun j _ ↦ hexp_pos j
  have hU_pos : tunnelingU K_D ω θ (r + R) = tunnelingU K_D ω θ r := by
    rw [tunnelingU_def, tunnelingU_def]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hexp_pos j]
  have hU_neg : tunnelingU K_D ω θ (-(r + R)) = tunnelingU K_D ω θ (-r) := by
    rw [tunnelingU_def, tunnelingU_def]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hexp_neg j]
  refine ⟨hV, hU_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gaugeA0_def, gaugeA0_def, hV]
  · rw [gaugeA1_def, gaugeA1_def, hU_pos, hU_neg]
  · rw [gaugeA2_def, gaugeA2_def, hU_pos, hU_neg]
  · rw [gaugeS0_def, gaugeS0_def, hV]
  · rw [gaugeS1_def, gaugeS1_def, hU_pos, hU_neg]
  · rw [gaugeS2_def, gaugeS2_def, hU_pos, hU_neg]
  · rw [emergentB_def, emergentB_def]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hsin j]
  · rw [emergentSpinField_def, emergentSpinField_def]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hcos j]

/-- First primitive moiré real-space lattice vector
$\mathbf{a}_1 = \frac{4\pi}{\sqrt{3}|\mathbf{q}|^2}(q_{2,y}, -q_{2,x})$, dual to $\mathbf{q}_1$
and orthogonal to $\mathbf{q}_2$. -/
noncomputable def moireLatticeVec1 (K_D ω θ : ℝ) : Plane :=
  ((4 * Real.pi) / (Real.sqrt 3 * moireWavevectorNorm K_D ω θ ^ 2)) •
    mkPlane (qVec2 K_D ω θ 1) (-qVec2 K_D ω θ 0)

theorem moireLatticeVec1_def (K_D ω θ : ℝ) :
    moireLatticeVec1 K_D ω θ =
      ((4 * Real.pi) / (Real.sqrt 3 * moireWavevectorNorm K_D ω θ ^ 2)) •
        mkPlane (qVec2 K_D ω θ 1) (-qVec2 K_D ω θ 0) := by
  unfold moireLatticeVec1; rfl

/-- Second primitive moiré real-space lattice vector
$\mathbf{a}_2 = \frac{4\pi}{\sqrt{3}|\mathbf{q}|^2}(-q_{1,y}, q_{1,x})$, dual to $\mathbf{q}_2$
and orthogonal to $\mathbf{q}_1$. -/
noncomputable def moireLatticeVec2 (K_D ω θ : ℝ) : Plane :=
  ((4 * Real.pi) / (Real.sqrt 3 * moireWavevectorNorm K_D ω θ ^ 2)) •
    mkPlane (-qVec1 K_D ω θ 1) (qVec1 K_D ω θ 0)

theorem moireLatticeVec2_def (K_D ω θ : ℝ) :
    moireLatticeVec2 K_D ω θ =
      ((4 * Real.pi) / (Real.sqrt 3 * moireWavevectorNorm K_D ω θ ^ 2)) •
        mkPlane (-qVec1 K_D ω θ 1) (qVec1 K_D ω θ 0) := by
  unfold moireLatticeVec2; rfl

/-- The primitive moiré translation vectors have Euclidean length $\sqrt{3}L$. -/
theorem norm_moireLatticeVec {K_D ω θ : ℝ} (hq : moireWavevectorNorm K_D ω θ ≠ 0) :
    ‖moireLatticeVec1 K_D ω θ‖ = Real.sqrt 3 * moireLength K_D ω θ ∧
    ‖moireLatticeVec2 K_D ω θ‖ = Real.sqrt 3 * moireLength K_D ω θ := by
  have hq_pos : 0 < moireWavevectorNorm K_D ω θ := by
    rw [moireWavevectorNorm_def] at hq ⊢
    positivity
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hc_nonneg : 0 ≤ (4 * Real.pi) / (Real.sqrt 3 * moireWavevectorNorm K_D ω θ ^ 2) := by
    positivity
  have hnorm_orth1 : ‖mkPlane (qVec2 K_D ω θ 1) (-qVec2 K_D ω θ 0)‖ =
      moireWavevectorNorm K_D ω θ := by
    have h2 := norm_qVec K_D ω θ 1
    rw [qVec_one] at h2
    rw [← h2, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [mkPlane_apply_zero, mkPlane_apply_one, Real.norm_eq_abs, sq_abs, neg_sq, add_comm]
  have hnorm_orth2 : ‖mkPlane (-qVec1 K_D ω θ 1) (qVec1 K_D ω θ 0)‖ =
      moireWavevectorNorm K_D ω θ := by
    have h1 := norm_qVec K_D ω θ 0
    rw [qVec_zero] at h1
    rw [← h1, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [mkPlane_apply_zero, mkPlane_apply_one, Real.norm_eq_abs, sq_abs, neg_sq, add_comm]
  constructor
  · rw [moireLatticeVec1_def, norm_smul, Real.norm_of_nonneg hc_nonneg, hnorm_orth1,
      moireLength_def]
    field_simp [hsqrt3_ne, hq_pos.ne']
    nlinarith [h3]
  · rw [moireLatticeVec2_def, norm_smul, Real.norm_of_nonneg hc_nonneg, hnorm_orth2,
      moireLength_def]
    field_simp [hsqrt3_ne, hq_pos.ne']
    nlinarith [h3]

/-- Reciprocal-lattice pairing of $\mathbf{a}_1$ and $\mathbf{a}_2$ with $\mathbf{q}_{1,2,3}$,
yielding exact periodicity of $\mathcal{A}_\mu, \mathcal{S}_\mu, B, F^{\mathcal{S}}_{12}$
with spatial period $\sqrt{3}L$. -/
theorem moireLatticeVec_reciprocal_pair {K_D ω θ : ℝ} (hq : moireWavevectorNorm K_D ω θ ≠ 0) :
    (∀ j : Fin 3, ∃ n : ℤ,
      inner ℝ (qVec K_D ω θ j) (moireLatticeVec1 K_D ω θ) = 2 * Real.pi * (n : ℝ)) ∧
    (∀ j : Fin 3, ∃ n : ℤ,
      inner ℝ (qVec K_D ω θ j) (moireLatticeVec2 K_D ω θ) = 2 * Real.pi * (n : ℝ)) := by
  have hq_sq : moireWavevectorNorm K_D ω θ ^ 2 =
      4 * K_D ^ 2 * (Real.sinh (ω / 2) ^ 2 + Real.sin (θ / 2) ^ 2) := by
    rw [moireWavevectorNorm_def, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    ring
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hq2_ne : moireWavevectorNorm K_D ω θ ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hden_ne : K_D * (Real.sinh (ω / 2) ^ 2 + Real.sin (θ / 2) ^ 2) ≠ 0 := by
    intro h0
    apply hq2_ne
    rw [hq_sq]
    linear_combination (4 * K_D) * h0
  have h11 : inner ℝ (qVec1 K_D ω θ) (moireLatticeVec1 K_D ω θ) = 2 * Real.pi := by
    rw [moireLatticeVec1_def, inner_smul_right, inner_plane, qVec2_def, rot120_def,
      qVec1_def, hq_sq]
    simp only [mkPlane_apply_zero, mkPlane_apply_one]
    field_simp [hsqrt3_ne]
    rw [div_eq_iff hden_ne]
    ring
  have h21 : inner ℝ (qVec2 K_D ω θ) (moireLatticeVec1 K_D ω θ) = 0 := by
    rw [moireLatticeVec1_def, inner_smul_right, inner_plane, mkPlane_apply_zero, mkPlane_apply_one]
    ring
  have h12 : inner ℝ (qVec1 K_D ω θ) (moireLatticeVec2 K_D ω θ) = 0 := by
    rw [moireLatticeVec2_def, inner_smul_right, inner_plane, mkPlane_apply_zero, mkPlane_apply_one]
    ring
  have h22 : inner ℝ (qVec2 K_D ω θ) (moireLatticeVec2 K_D ω θ) = 2 * Real.pi := by
    rw [moireLatticeVec2_def, inner_smul_right, inner_plane, qVec2_def, rot120_def,
      qVec1_def, hq_sq]
    simp only [mkPlane_apply_zero, mkPlane_apply_one]
    field_simp [hsqrt3_ne]
    rw [div_eq_iff hden_ne]
    ring
  constructor
  · intro j
    match j with
    | 0 => exact ⟨1, by rw [qVec_zero, h11]; push_cast; ring⟩
    | 1 => exact ⟨0, by rw [qVec_one, h21]; push_cast; ring⟩
    | 2 =>
      refine ⟨-1, ?_⟩
      have hsum := inner_qVec_sum K_D ω θ (moireLatticeVec1 K_D ω θ)
      rw [qVec_two]; push_cast; linarith
  · intro j
    match j with
    | 0 => exact ⟨0, by rw [qVec_zero, h12]; push_cast; ring⟩
    | 1 => exact ⟨1, by rw [qVec_one, h22]; push_cast; ring⟩
    | 2 =>
      refine ⟨-1, ?_⟩
      have hsum := inner_qVec_sum K_D ω θ (moireLatticeVec2 K_D ω θ)
      rw [qVec_two]; push_cast; linarith

end Papers.arxiv_2301_00824
