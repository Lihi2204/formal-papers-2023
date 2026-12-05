module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Antwan D. Clark,
   "Semi-Analytical Solutions of Shallow Water Waves with Idealised Bottom Topographies",
   arXiv:2301.02957 (v1), https://arxiv.org/abs/2301.02957v1, DOI:
   https://doi.org/10.1080/03091929.2023.2169283. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02957.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Adomian Decomposition Polynomial Preservation and Ansatz Connection

Formalizes the polynomial structure of Adomian Decomposition Method (ADM) iterates and the
ansatz connection for the two-dimensional rotating shallow water equations with idealised
parabolic bottom topography, together with the relative integral squared error residual
identities (Sections 2 and 4 of `arXiv:2301.02957v1`).

## Main declarations

- `partialX2_affine`, `partialY2_affine`, `partialXY_affine`, `partialX2_quad`, `partialY2_quad`,
  `partialXY_quad`, `partialX3_quad`, `partialY3_quad`, `partialX2Y_quad`, `partialXY2_quad`:
  higher-order spatial partial derivatives of affine and quadratic functions on `ℝ × ℝ`.
- `tsum_affine_of_summableOn`, `tsum_affine_of_summable`, `tsum_quad_of_summableOn`,
  `tsum_quad_of_summable`: preservation of affine and quadratic spatial structure under pointwise
  convergent infinite series.
- `admSeq_poly_form`: inductive affine/quadratic spatial polynomial representation of the ADM
  iterates `(u_n, v_n, h_n)` with continuous time-dependent coefficients.
- `adm_partial_derivative_coeff`: Lemma 2.1, showing
  vanishing of second spatial derivatives of `u_n, v_n` and third spatial derivatives of `h_n`
  for all `n : ℕ`.
- `adm_ansatz_connection`, `adm_ansatz_connection_global`, `adm_ansatz_connection_nonvacuous`:
  Theorem 2.2, deducing the spatially affine/quadratic
  ansatz structure of convergent ADM solutions `(u, v, h)` on a time domain `T` (and globally),
  together with an unconditional non-degenerate witness over nonzero parabolic bottom topography.
- `convResidualSq_nonneg`, `exactResidualSq_nonneg`, `numADMResidualSq_nonneg`,
  `numExactResidualSq_nonneg`, `convResidualSq_eq_zero_of_isSWESolution`,
  `exactResidualSq_eq_zero`: nonnegativity and exact-convergence vanishing of the Section 4
  squared residuals and relative integral squared error functionals.

## Source correspondence

- Lemma 2.1 (, equations `(8a)`–`(11c)`) and
  Theorem 2.2 (, equations `(12a)`–`(13c)`) in Section 2 of `arXiv:2301.02957v1`
  (`GAFD-2022-0015-main.tex`).
- Relative integral squared error functionals (–
  ) in Section 4 of `arXiv:2301.02957v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2301_02957

/-! ### Higher-Order Partial Derivatives of Affine and Quadratic Functions -/

lemma partialX2_affine (a₀ ax ay x y : ℝ) :
    partialX2 (fun x' y' ↦ a₀ + ax * x' + ay * y') x y = 0 := by
  rw [partialX2_apply, partialX_def]
  simp [partialX_affine]

lemma partialY2_affine (a₀ ax ay x y : ℝ) :
    partialY2 (fun x' y' ↦ a₀ + ax * x' + ay * y') x y = 0 := by
  rw [partialY2_apply, partialY_def]
  simp [partialY_affine]

lemma partialXY_affine (a₀ ax ay x y : ℝ) :
    partialXY (fun x' y' ↦ a₀ + ax * x' + ay * y') x y = 0 := by
  rw [partialXY_apply, partialX_def]
  simp [partialY_affine]

lemma partialX2_quad (c₀ cx cy cxx cyy cxy x y : ℝ) :
    partialX2 (fun x' y' ↦
      c₀ + cx * x' + cy * y' + (1 / 2) * cxx * x' ^ 2 +
        (1 / 2) * cyy * y' ^ 2 + cxy * (x' * y')) x y = cxx := by
  rw [partialX2_apply, partialX_def]
  have heq : (fun x' ↦ partialX (fun a b ↦
      c₀ + cx * a + cy * b + (1 / 2) * cxx * a ^ 2 +
        (1 / 2) * cyy * b ^ 2 + cxy * (a * b)) x' y) =
      fun x' ↦ cx + cxx * x' + cxy * y := by
    ext x'
    exact partialX_quad c₀ cx cy cxx cyy cxy x' y
  rw [heq]
  have hd : HasDerivAt (fun x' ↦ cx + cxx * x' + cxy * y) (0 + cxx * 1 + 0) x := by
    simpa [Pi.add_def] using
      ((hasDerivAt_const x cx).add ((hasDerivAt_id x).const_mul cxx)).add
        (hasDerivAt_const x (cxy * y))
  rw [hd.deriv]
  ring

lemma partialY2_quad (c₀ cx cy cxx cyy cxy x y : ℝ) :
    partialY2 (fun x' y' ↦
      c₀ + cx * x' + cy * y' + (1 / 2) * cxx * x' ^ 2 +
        (1 / 2) * cyy * y' ^ 2 + cxy * (x' * y')) x y = cyy := by
  rw [partialY2_apply, partialY_def]
  have heq : (fun y' ↦ partialY (fun a b ↦
      c₀ + cx * a + cy * b + (1 / 2) * cxx * a ^ 2 +
        (1 / 2) * cyy * b ^ 2 + cxy * (a * b)) x y') =
      fun y' ↦ cy + cyy * y' + cxy * x := by
    ext y'
    exact partialY_quad c₀ cx cy cxx cyy cxy x y'
  rw [heq]
  have hd : HasDerivAt (fun y' ↦ cy + cyy * y' + cxy * x) (0 + cyy * 1 + 0) y := by
    simpa [Pi.add_def] using
      ((hasDerivAt_const y cy).add ((hasDerivAt_id y).const_mul cyy)).add
        (hasDerivAt_const y (cxy * x))
  rw [hd.deriv]
  ring

lemma partialXY_quad (c₀ cx cy cxx cyy cxy x y : ℝ) :
    partialXY (fun x' y' ↦
      c₀ + cx * x' + cy * y' + (1 / 2) * cxx * x' ^ 2 +
        (1 / 2) * cyy * y' ^ 2 + cxy * (x' * y')) x y = cxy := by
  rw [partialXY_apply, partialX_def]
  have heq : (fun x' ↦ partialY (fun a b ↦
      c₀ + cx * a + cy * b + (1 / 2) * cxx * a ^ 2 +
        (1 / 2) * cyy * b ^ 2 + cxy * (a * b)) x' y) =
      fun x' ↦ cy + cyy * y + cxy * x' := by
    ext x'
    exact partialY_quad c₀ cx cy cxx cyy cxy x' y
  rw [heq]
  have hd : HasDerivAt (fun x' ↦ cy + cyy * y + cxy * x') (0 + cxy * 1) x := by
    simpa [Pi.add_def] using
      (hasDerivAt_const x (cy + cyy * y)).add ((hasDerivAt_id x).const_mul cxy)
  rw [hd.deriv]
  ring

lemma partialX3_quad (c₀ cx cy cxx cyy cxy x y : ℝ) :
    partialX3 (fun x' y' ↦
      c₀ + cx * x' + cy * y' + (1 / 2) * cxx * x' ^ 2 +
        (1 / 2) * cyy * y' ^ 2 + cxy * (x' * y')) x y = 0 := by
  rw [partialX3_apply, partialX_def]
  have heq : (fun x' ↦ partialX2 (fun a b ↦
      c₀ + cx * a + cy * b + (1 / 2) * cxx * a ^ 2 +
        (1 / 2) * cyy * b ^ 2 + cxy * (a * b)) x' y) = fun _ ↦ cxx := by
    ext x'
    exact partialX2_quad c₀ cx cy cxx cyy cxy x' y
  rw [heq]
  simp

lemma partialY3_quad (c₀ cx cy cxx cyy cxy x y : ℝ) :
    partialY3 (fun x' y' ↦
      c₀ + cx * x' + cy * y' + (1 / 2) * cxx * x' ^ 2 +
        (1 / 2) * cyy * y' ^ 2 + cxy * (x' * y')) x y = 0 := by
  rw [partialY3_apply, partialY_def]
  have heq : (fun y' ↦ partialY2 (fun a b ↦
      c₀ + cx * a + cy * b + (1 / 2) * cxx * a ^ 2 +
        (1 / 2) * cyy * b ^ 2 + cxy * (a * b)) x y') = fun _ ↦ cyy := by
    ext y'
    exact partialY2_quad c₀ cx cy cxx cyy cxy x y'
  rw [heq]
  simp

lemma partialX2Y_quad (c₀ cx cy cxx cyy cxy x y : ℝ) :
    partialX2Y (fun x' y' ↦
      c₀ + cx * x' + cy * y' + (1 / 2) * cxx * x' ^ 2 +
        (1 / 2) * cyy * y' ^ 2 + cxy * (x' * y')) x y = 0 := by
  rw [partialX2Y_apply, partialX_def]
  have heq : (fun x' ↦ partialXY (fun a b ↦
      c₀ + cx * a + cy * b + (1 / 2) * cxx * a ^ 2 +
        (1 / 2) * cyy * b ^ 2 + cxy * (a * b)) x' y) = fun _ ↦ cxy := by
    ext x'
    exact partialXY_quad c₀ cx cy cxx cyy cxy x' y
  rw [heq]
  simp

lemma partialXY2_quad (c₀ cx cy cxx cyy cxy x y : ℝ) :
    partialXY2 (fun x' y' ↦
      c₀ + cx * x' + cy * y' + (1 / 2) * cxx * x' ^ 2 +
        (1 / 2) * cyy * y' ^ 2 + cxy * (x' * y')) x y = 0 := by
  rw [partialXY2_apply, partialY_def]
  have heq : (fun y' ↦ partialXY (fun a b ↦
      c₀ + cx * a + cy * b + (1 / 2) * cxx * a ^ 2 +
        (1 / 2) * cyy * b ^ 2 + cxy * (a * b)) x y') = fun _ ↦ cxy := by
    ext y'
    exact partialXY_quad c₀ cx cy cxx cyy cxy x y'
  rw [heq]
  simp

/-! ### Finite-Point Polynomial Coefficient Recovery and Infinite Sums -/

/-- Recovers the coefficients of an affine function on `ℝ × ℝ` from its values at `(0, 0)`,
`(1, 0)`, and `(0, 1)`. -/
lemma affine_eq_eval {f : ℝ → ℝ → ℝ}
    (hf : ∃ a₀ ax ay : ℝ, ∀ x y : ℝ, f x y = a₀ + ax * x + ay * y) (x y : ℝ) :
    f x y = f 0 0 + (f 1 0 - f 0 0) * x + (f 0 1 - f 0 0) * y := by
  obtain ⟨a₀, ax, ay, h⟩ := hf
  rw [h x y, h 0 0, h 1 0, h 0 1]
  ring

/-- Recovers the coefficients of a quadratic function on `ℝ × ℝ` from its values at `(0, 0)`,
`(1, 0)`, `(-1, 0)`, `(0, 1)`, `(0, -1)`, and `(1, 1)`. -/
lemma quad_eq_eval {f : ℝ → ℝ → ℝ}
    (hf : ∃ c₀ cx cy cxx cyy cxy : ℝ, ∀ x y : ℝ,
      f x y = c₀ + cx * x + cy * y + (1 / 2) * cxx * x ^ 2 +
        (1 / 2) * cyy * y ^ 2 + cxy * (x * y)) (x y : ℝ) :
    f x y =
      f 0 0 + ((f 1 0 - f (-1) 0) / 2) * x + ((f 0 1 - f 0 (-1)) / 2) * y +
        (1 / 2) * (f 1 0 + f (-1) 0 - 2 * f 0 0) * x ^ 2 +
        (1 / 2) * (f 0 1 + f 0 (-1) - 2 * f 0 0) * y ^ 2 +
        (f 1 1 - f 1 0 - f 0 1 + f 0 0) * (x * y) := by
  obtain ⟨c₀, cx, cy, cxx, cyy, cxy, h⟩ := hf
  rw [h x y, h 0 0, h 1 0, h (-1) 0, h 0 1, h 0 (-1), h 1 1]
  ring

/-- Pointwise convergent series of spatially affine functions on a time domain `T` is spatially
affine on `T`. -/
theorem tsum_affine_of_summableOn {T : Set ℝ} {uSeq : ℕ → ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    (hsum : ∀ x y t : ℝ, t ∈ T → Summable (fun n ↦ uSeq n x y t))
    (hu : ∀ x y t : ℝ, t ∈ T → u x y t = ∑' n, uSeq n x y t)
    (haff : ∀ (n : ℕ) (t : ℝ), t ∈ T →
      ∃ a₀ ax ay : ℝ, ∀ x y : ℝ, uSeq n x y t = a₀ + ax * x + ay * y) :
    ∃ uTilde0 uTildeX uTildeY : ℝ → ℝ, ∀ x y t : ℝ, t ∈ T →
      u x y t = uTilde0 t + uTildeX t * x + uTildeY t * y := by
  refine ⟨fun t ↦ ∑' n, uSeq n 0 0 t,
    fun t ↦ ∑' n, (uSeq n 1 0 t - uSeq n 0 0 t),
    fun t ↦ ∑' n, (uSeq n 0 1 t - uSeq n 0 0 t), fun x y t ht ↦ ?_⟩
  have hs0 := hsum 0 0 t ht
  have hsx := (hsum 1 0 t ht).sub hs0
  have hsy := (hsum 0 1 t ht).sub hs0
  have hterm : (fun n ↦ uSeq n x y t) = fun n ↦
      uSeq n 0 0 t + (uSeq n 1 0 t - uSeq n 0 0 t) * x +
        (uSeq n 0 1 t - uSeq n 0 0 t) * y := by
    ext n
    exact affine_eq_eval (haff n t ht) x y
  rw [hu x y t ht, hterm, (hs0.add (hsx.mul_right x)).tsum_add (hsy.mul_right y),
    hs0.tsum_add (hsx.mul_right x), hsx.tsum_mul_right, hsy.tsum_mul_right]

/-- Pointwise convergent series of spatially affine functions is spatially affine. -/
theorem tsum_affine_of_summable {uSeq : ℕ → ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    (hsum : ∀ x y t : ℝ, Summable (fun n ↦ uSeq n x y t))
    (hu : ∀ x y t : ℝ, u x y t = ∑' n, uSeq n x y t)
    (haff : ∀ (n : ℕ) (t : ℝ),
      ∃ a₀ ax ay : ℝ, ∀ x y : ℝ, uSeq n x y t = a₀ + ax * x + ay * y) :
    ∃ uTilde0 uTildeX uTildeY : ℝ → ℝ, ∀ x y t : ℝ,
      u x y t = uTilde0 t + uTildeX t * x + uTildeY t * y := by
  obtain ⟨uTilde0, uTildeX, uTildeY, h⟩ :=
    tsum_affine_of_summableOn (T := Set.univ)
      (fun x y t _ ↦ hsum x y t) (fun x y t _ ↦ hu x y t) (fun n t _ ↦ haff n t)
  exact ⟨uTilde0, uTildeX, uTildeY, fun x y t ↦ h x y t trivial⟩

/-- Pointwise convergent series of spatially quadratic functions on a time domain `T` is spatially
quadratic on `T`. -/
theorem tsum_quad_of_summableOn {T : Set ℝ} {hSeq : ℕ → ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ → ℝ}
    (hsum : ∀ x y t : ℝ, t ∈ T → Summable (fun n ↦ hSeq n x y t))
    (hh : ∀ x y t : ℝ, t ∈ T → h x y t = ∑' n, hSeq n x y t)
    (hquad : ∀ (n : ℕ) (t : ℝ), t ∈ T →
      ∃ c₀ cx cy cxx cyy cxy : ℝ, ∀ x y : ℝ,
        hSeq n x y t = c₀ + cx * x + cy * y + (1 / 2) * cxx * x ^ 2 +
          (1 / 2) * cyy * y ^ 2 + cxy * (x * y)) :
    ∃ hTilde0 hTildeX hTildeY hTildeXX hTildeYY hTildeXY : ℝ → ℝ, ∀ x y t : ℝ, t ∈ T →
      h x y t =
        hTilde0 t + hTildeX t * x + hTildeY t * y +
          (1 / 2) * hTildeXX t * x ^ 2 + (1 / 2) * hTildeYY t * y ^ 2 +
          hTildeXY t * (x * y) := by
  refine ⟨fun t ↦ ∑' n, hSeq n 0 0 t,
    fun t ↦ ∑' n, (hSeq n 1 0 t - hSeq n (-1) 0 t) / 2,
    fun t ↦ ∑' n, (hSeq n 0 1 t - hSeq n 0 (-1) t) / 2,
    fun t ↦ ∑' n, (hSeq n 1 0 t + hSeq n (-1) 0 t - 2 * hSeq n 0 0 t),
    fun t ↦ ∑' n, (hSeq n 0 1 t + hSeq n 0 (-1) t - 2 * hSeq n 0 0 t),
    fun t ↦ ∑' n, (hSeq n 1 1 t - hSeq n 1 0 t - hSeq n 0 1 t + hSeq n 0 0 t),
    fun x y t ht ↦ ?_⟩
  have hs0 := hsum 0 0 t ht
  have hsx := ((hsum 1 0 t ht).sub (hsum (-1) 0 t ht)).div_const 2
  have hsy := ((hsum 0 1 t ht).sub (hsum 0 (-1) t ht)).div_const 2
  have hsxx := ((hsum 1 0 t ht).add (hsum (-1) 0 t ht)).sub (hs0.mul_left 2)
  have hsyy := ((hsum 0 1 t ht).add (hsum 0 (-1) t ht)).sub (hs0.mul_left 2)
  have hsxy := (((hsum 1 1 t ht).sub (hsum 1 0 t ht)).sub (hsum 0 1 t ht)).add hs0
  have hterm : (fun n ↦ hSeq n x y t) = fun n ↦
      hSeq n 0 0 t + ((hSeq n 1 0 t - hSeq n (-1) 0 t) / 2) * x +
        ((hSeq n 0 1 t - hSeq n 0 (-1) t) / 2) * y +
        (1 / 2) * (hSeq n 1 0 t + hSeq n (-1) 0 t - 2 * hSeq n 0 0 t) * x ^ 2 +
        (1 / 2) * (hSeq n 0 1 t + hSeq n 0 (-1) t - 2 * hSeq n 0 0 t) * y ^ 2 +
        (hSeq n 1 1 t - hSeq n 1 0 t - hSeq n 0 1 t + hSeq n 0 0 t) * (x * y) := by
    ext n
    exact quad_eq_eval (hquad n t ht) x y
  rw [hh x y t ht, hterm,
    ((((hs0.add (hsx.mul_right x)).add (hsy.mul_right y)).add
      ((hsxx.mul_left (1 / 2)).mul_right (x ^ 2))).add
      ((hsyy.mul_left (1 / 2)).mul_right (y ^ 2))).tsum_add (hsxy.mul_right (x * y)),
    (((hs0.add (hsx.mul_right x)).add (hsy.mul_right y)).add
      ((hsxx.mul_left (1 / 2)).mul_right (x ^ 2))).tsum_add
      ((hsyy.mul_left (1 / 2)).mul_right (y ^ 2)),
    ((hs0.add (hsx.mul_right x)).add (hsy.mul_right y)).tsum_add
      ((hsxx.mul_left (1 / 2)).mul_right (x ^ 2)),
    (hs0.add (hsx.mul_right x)).tsum_add (hsy.mul_right y),
    hs0.tsum_add (hsx.mul_right x),
    hsx.tsum_mul_right, hsy.tsum_mul_right,
    (hsxx.mul_left (1 / 2)).tsum_mul_right, hsxx.tsum_mul_left,
    (hsyy.mul_left (1 / 2)).tsum_mul_right, hsyy.tsum_mul_left,
    hsxy.tsum_mul_right]

/-- Pointwise convergent series of spatially quadratic functions is spatially quadratic. -/
theorem tsum_quad_of_summable {hSeq : ℕ → ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ → ℝ}
    (hsum : ∀ x y t : ℝ, Summable (fun n ↦ hSeq n x y t))
    (hh : ∀ x y t : ℝ, h x y t = ∑' n, hSeq n x y t)
    (hquad : ∀ (n : ℕ) (t : ℝ),
      ∃ c₀ cx cy cxx cyy cxy : ℝ, ∀ x y : ℝ,
        hSeq n x y t = c₀ + cx * x + cy * y + (1 / 2) * cxx * x ^ 2 +
          (1 / 2) * cyy * y ^ 2 + cxy * (x * y)) :
    ∃ hTilde0 hTildeX hTildeY hTildeXX hTildeYY hTildeXY : ℝ → ℝ, ∀ x y t : ℝ,
      h x y t =
        hTilde0 t + hTildeX t * x + hTildeY t * y +
          (1 / 2) * hTildeXX t * x ^ 2 + (1 / 2) * hTildeYY t * y ^ 2 +
          hTildeXY t * (x * y) := by
  obtain ⟨hTilde0, hTildeX, hTildeY, hTildeXX, hTildeYY, hTildeXY, h⟩ :=
    tsum_quad_of_summableOn (T := Set.univ)
      (fun x y t _ ↦ hsum x y t) (fun x y t _ ↦ hh x y t) (fun n t _ ↦ hquad n t)
  exact ⟨hTilde0, hTildeX, hTildeY, hTildeXX, hTildeYY, hTildeXY, fun x y t ↦ h x y t trivial⟩

/-! ### Product Rule Identities for Affine × Quadratic Terms -/

private lemma idealBottom_eq_quad (D₀ L l x y : ℝ) :
    idealBottom D₀ L l x y =
      D₀ + 0 * x + 0 * y + (1 / 2) * (-(2 * D₀ / L ^ 2)) * x ^ 2 +
        (1 / 2) * (-(2 * D₀ / l ^ 2)) * y ^ 2 + 0 * (x * y) := by
  rw [idealBottom_def]
  ring

private lemma partialX_affine_mul_quad
    (a₀ ax ay c₀ cx cy cxx cyy cxy x y : ℝ) :
    partialX (fun x' y' ↦
      (a₀ + ax * x' + ay * y') *
        (c₀ + cx * x' + cy * y' + (1 / 2) * cxx * x' ^ 2 +
          (1 / 2) * cyy * y' ^ 2 + cxy * (x' * y'))) x y =
      (ax * c₀ + a₀ * cx) +
        (2 * ax * cx + a₀ * cxx) * x +
        (ax * cy + ay * cx + a₀ * cxy) * y +
        (1 / 2) * (3 * ax * cxx) * x ^ 2 +
        (1 / 2) * (ax * cyy + 2 * ay * cxy) * y ^ 2 +
        (2 * ax * cxy + ay * cxx) * (x * y) := by
  have hu : HasDerivAt (fun x' ↦ a₀ + ax * x' + ay * y) (0 + ax * 1 + 0) x := by
    simpa [Pi.add_def] using
      ((hasDerivAt_const x a₀).add ((hasDerivAt_id x).const_mul ax)).add
        (hasDerivAt_const x (ay * y))
  have hq : HasDerivAt (fun x' ↦
      c₀ + cx * x' + cy * y + (1 / 2) * cxx * x' ^ 2 +
        (1 / 2) * cyy * y ^ 2 + cxy * (x' * y))
      (cx + cxx * x + cxy * y) x := by
    have h1 : HasDerivAt (fun x' ↦ c₀ + cx * x' + cy * y) (0 + cx * 1 + 0) x := by
      simpa [Pi.add_def] using
        ((hasDerivAt_const x c₀).add ((hasDerivAt_id x).const_mul cx)).add
          (hasDerivAt_const x (cy * y))
    have h2 : HasDerivAt (fun x' ↦ (1 / 2) * cxx * x' ^ 2) (cxx * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul ((1 / 2) * cxx) using 1
      ring
    have h3 : HasDerivAt (fun x' ↦ (1 / 2) * cyy * y ^ 2) 0 x :=
      hasDerivAt_const x ((1 / 2) * cyy * y ^ 2)
    have h4 : HasDerivAt (fun x' ↦ cxy * (x' * y)) (cxy * (1 * y)) x := by
      simpa using ((hasDerivAt_id x).mul_const y).const_mul cxy
    convert ((h1.add h2).add h3).add h4 using 1
    ring
  rw [partialX_def, (hu.fun_mul hq).deriv]
  ring

private lemma partialY_affine_mul_quad
    (a₀ ax ay c₀ cx cy cxx cyy cxy x y : ℝ) :
    partialY (fun x' y' ↦
      (a₀ + ax * x' + ay * y') *
        (c₀ + cx * x' + cy * y' + (1 / 2) * cxx * x' ^ 2 +
          (1 / 2) * cyy * y' ^ 2 + cxy * (x' * y'))) x y =
      (ay * c₀ + a₀ * cy) +
        (ay * cx + ax * cy + a₀ * cxy) * x +
        (2 * ay * cy + a₀ * cyy) * y +
        (1 / 2) * (ay * cxx + 2 * ax * cxy) * x ^ 2 +
        (1 / 2) * (3 * ay * cyy) * y ^ 2 +
        (2 * ay * cxy + ax * cyy) * (x * y) := by
  have hu : HasDerivAt (fun y' ↦ a₀ + ax * x + ay * y') (0 + ay * 1) y := by
    simpa [Pi.add_def] using
      (hasDerivAt_const y (a₀ + ax * x)).add ((hasDerivAt_id y).const_mul ay)
  have hq : HasDerivAt (fun y' ↦
      c₀ + cx * x + cy * y' + (1 / 2) * cxx * x ^ 2 +
        (1 / 2) * cyy * y' ^ 2 + cxy * (x * y'))
      (cy + cyy * y + cxy * x) y := by
    have h1 : HasDerivAt (fun y' ↦ c₀ + cx * x + cy * y') (0 + cy * 1) y := by
      simpa [Pi.add_def] using
        (hasDerivAt_const y (c₀ + cx * x)).add ((hasDerivAt_id y).const_mul cy)
    have h2 : HasDerivAt (fun y' ↦ (1 / 2) * cxx * x ^ 2) 0 y :=
      hasDerivAt_const y ((1 / 2) * cxx * x ^ 2)
    have h3 : HasDerivAt (fun y' ↦ (1 / 2) * cyy * y' ^ 2) (cyy * y) y := by
      convert (hasDerivAt_pow 2 y).const_mul ((1 / 2) * cyy) using 1
      ring
    have h4 : HasDerivAt (fun y' ↦ cxy * (x * y')) (cxy * (x * 1)) y := by
      simpa using ((hasDerivAt_id y).const_mul x).const_mul cxy
    convert ((h1.add h2).add h3).add h4 using 1
    ring
  rw [partialY_def, (hu.fun_mul hq).deriv]
  ring

private lemma continuous_intervalIntegral_zero_left {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, g τ) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hg.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt

private lemma sum_affine_mul_const {ι : Type*} (s : Finset ι)
    (a₀ ax ay d : ι → ℝ) (x y : ℝ) :
    (∑ j ∈ s, (a₀ j + ax j * x + ay j * y) * d j) =
      (∑ j ∈ s, a₀ j * d j) + (∑ j ∈ s, ax j * d j) * x + (∑ j ∈ s, ay j * d j) * y := by
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_right_comm]

private lemma partialX_sum_affine_mul_quad {ι : Type*} (s : Finset ι)
    (a₀ ax ay c₀ cx cy cxx cyy cxy : ι → ℝ) (x y : ℝ) :
    partialX (fun x' y' ↦ ∑ j ∈ s,
      (a₀ j + ax j * x' + ay j * y') *
        (c₀ j + cx j * x' + cy j * y' + (1 / 2) * cxx j * x' ^ 2 +
          (1 / 2) * cyy j * y' ^ 2 + cxy j * (x' * y'))) x y =
      (∑ j ∈ s, (ax j * c₀ j + a₀ j * cx j)) +
        (∑ j ∈ s, (2 * ax j * cx j + a₀ j * cxx j)) * x +
        (∑ j ∈ s, (ax j * cy j + ay j * cx j + a₀ j * cxy j)) * y +
        (1 / 2) * (∑ j ∈ s, 3 * ax j * cxx j) * x ^ 2 +
        (1 / 2) * (∑ j ∈ s, (ax j * cyy j + 2 * ay j * cxy j)) * y ^ 2 +
        (∑ j ∈ s, (2 * ax j * cxy j + ay j * cxx j)) * (x * y) := by
  rw [partialX_def, deriv_fun_sum]
  · have hc : (∑ j ∈ s, deriv (fun x' ↦
        (a₀ j + ax j * x' + ay j * y) *
          (c₀ j + cx j * x' + cy j * y + (1 / 2) * cxx j * x' ^ 2 +
            (1 / 2) * cyy j * y ^ 2 + cxy j * (x' * y))) x) =
        ∑ j ∈ s,
          ((ax j * c₀ j + a₀ j * cx j) +
            (2 * ax j * cx j + a₀ j * cxx j) * x +
            (ax j * cy j + ay j * cx j + a₀ j * cxy j) * y +
            (1 / 2) * (3 * ax j * cxx j) * x ^ 2 +
            (1 / 2) * (ax j * cyy j + 2 * ay j * cxy j) * y ^ 2 +
            (2 * ax j * cxy j + ay j * cxx j) * (x * y)) :=
      Finset.sum_congr rfl fun j _ ↦
        (partialX_def _ x y).symm.trans (partialX_affine_mul_quad _ _ _ _ _ _ _ _ _ x y)
    rw [hc]
    simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_add, add_mul]
  · intro j _
    exact (((hasDerivAt_const x (a₀ j)).add ((hasDerivAt_id x).const_mul (ax j))).add
      (hasDerivAt_const x (ay j * y))).mul
      ((((((hasDerivAt_const x (c₀ j)).add ((hasDerivAt_id x).const_mul (cx j))).add
        (hasDerivAt_const x (cy j * y))).add
        ((hasDerivAt_pow 2 x).const_mul ((1 / 2) * cxx j))).add
        (hasDerivAt_const x ((1 / 2) * cyy j * y ^ 2))).add
        (((hasDerivAt_id x).mul_const y).const_mul (cxy j))) |>.differentiableAt

private lemma partialY_sum_affine_mul_quad {ι : Type*} (s : Finset ι)
    (a₀ ax ay c₀ cx cy cxx cyy cxy : ι → ℝ) (x y : ℝ) :
    partialY (fun x' y' ↦ ∑ j ∈ s,
      (a₀ j + ax j * x' + ay j * y') *
        (c₀ j + cx j * x' + cy j * y' + (1 / 2) * cxx j * x' ^ 2 +
          (1 / 2) * cyy j * y' ^ 2 + cxy j * (x' * y'))) x y =
      (∑ j ∈ s, (ay j * c₀ j + a₀ j * cy j)) +
        (∑ j ∈ s, (ay j * cx j + ax j * cy j + a₀ j * cxy j)) * x +
        (∑ j ∈ s, (2 * ay j * cy j + a₀ j * cyy j)) * y +
        (1 / 2) * (∑ j ∈ s, (ay j * cxx j + 2 * ax j * cxy j)) * x ^ 2 +
        (1 / 2) * (∑ j ∈ s, 3 * ay j * cyy j) * y ^ 2 +
        (∑ j ∈ s, (2 * ay j * cxy j + ax j * cyy j)) * (x * y) := by
  rw [partialY_def, deriv_fun_sum]
  · have hc : (∑ j ∈ s, deriv (fun y' ↦
        (a₀ j + ax j * x + ay j * y') *
          (c₀ j + cx j * x + cy j * y' + (1 / 2) * cxx j * x ^ 2 +
            (1 / 2) * cyy j * y' ^ 2 + cxy j * (x * y'))) y) =
        ∑ j ∈ s,
          ((ay j * c₀ j + a₀ j * cy j) +
            (ay j * cx j + ax j * cy j + a₀ j * cxy j) * x +
            (2 * ay j * cy j + a₀ j * cyy j) * y +
            (1 / 2) * (ay j * cxx j + 2 * ax j * cxy j) * x ^ 2 +
            (1 / 2) * (3 * ay j * cyy j) * y ^ 2 +
            (2 * ay j * cxy j + ax j * cyy j) * (x * y)) :=
      Finset.sum_congr rfl fun j _ ↦
        (partialY_def _ x y).symm.trans (partialY_affine_mul_quad _ _ _ _ _ _ _ _ _ x y)
    rw [hc]
    simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_add, add_mul]
  · intro j _
    exact ((hasDerivAt_const y (a₀ j + ax j * x)).add ((hasDerivAt_id y).const_mul (ay j))).mul
      ((((((hasDerivAt_const y (c₀ j + cx j * x)).add
        ((hasDerivAt_id y).const_mul (cy j))).add
        (hasDerivAt_const y ((1 / 2) * cxx j * x ^ 2))).add
        ((hasDerivAt_pow 2 y).const_mul ((1 / 2) * cyy j))).add
        (((hasDerivAt_id y).const_mul x).const_mul (cxy j)))) |>.differentiableAt

/-! ### Polynomial Structure of ADM Iterates (Lemma 2.1) -/

/-- Under the initial conditions of Lemma 2.1, every ADM iterate `(u_n, v_n, h_n)` has
spatially affine velocity components `u_n, v_n` and spatially quadratic free surface height `h_n`,
with continuous time-dependent coefficients. -/
theorem admSeq_poly_form (F f_bar D₀ L l : ℝ) (u₀ v₀ h₀ : ℝ → ℝ → ℝ)
    (hu₀ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ u₀ p.1 p.2))
    (hv₀ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ v₀ p.1 p.2))
    (hh₀ : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ h₀ p.1 p.2))
    (hICx : ∀ x y : ℝ, partialX2 u₀ x y = 0 ∧ partialX2 v₀ x y = 0 ∧ partialX3 h₀ x y = 0)
    (hICy : ∀ x y : ℝ, partialY2 u₀ x y = 0 ∧ partialY2 v₀ x y = 0 ∧ partialY3 h₀ x y = 0)
    (hICxy : ∀ x y : ℝ,
      partialXY u₀ x y = 0 ∧ partialXY v₀ x y = 0 ∧
        partialX2Y h₀ x y = 0 ∧ partialXY2 h₀ x y = 0) (n : ℕ) :
    (∃ a₀ ax ay : ℝ → ℝ,
      Continuous a₀ ∧ Continuous ax ∧ Continuous ay ∧
      ∀ x y t : ℝ, admU F f_bar (idealBottom D₀ L l) u₀ v₀ h₀ n x y t =
        a₀ t + ax t * x + ay t * y) ∧
    (∃ b₀ bx by_ : ℝ → ℝ,
      Continuous b₀ ∧ Continuous bx ∧ Continuous by_ ∧
      ∀ x y t : ℝ, admV F f_bar (idealBottom D₀ L l) u₀ v₀ h₀ n x y t =
        b₀ t + bx t * x + by_ t * y) ∧
    (∃ c₀ cx cy cxx cyy cxy : ℝ → ℝ,
      Continuous c₀ ∧ Continuous cx ∧ Continuous cy ∧
      Continuous cxx ∧ Continuous cyy ∧ Continuous cxy ∧
      ∀ x y t : ℝ, admH F f_bar (idealBottom D₀ L l) u₀ v₀ h₀ n x y t =
        c₀ t + cx t * x + cy t * y + (1 / 2) * cxx t * x ^ 2 +
          (1 / 2) * cyy t * y ^ 2 + cxy t * (x * y)) := by
  let D := idealBottom D₀ L l
  let uSeq := admU F f_bar D u₀ v₀ h₀
  let vSeq := admV F f_bar D u₀ v₀ h₀
  let hSeq := admH F f_bar D u₀ v₀ h₀
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      obtain ⟨a₀, ax, ay, ha⟩ := affine_of_second_partials_zero hu₀
        (fun x y ↦ (hICx x y).1) (fun x y ↦ (hICy x y).1) (fun x y ↦ (hICxy x y).1)
      obtain ⟨b₀, bx, by_, hb⟩ := affine_of_second_partials_zero hv₀
        (fun x y ↦ (hICx x y).2.1) (fun x y ↦ (hICy x y).2.1) (fun x y ↦ (hICxy x y).2.1)
      obtain ⟨c₀, cx, cy, cxx, cyy, cxy, hc⟩ := quad_of_third_partials_zero hh₀
        (fun x y ↦ (hICx x y).2.2) (fun x y ↦ (hICy x y).2.2)
        (fun x y ↦ (hICxy x y).2.2.1) (fun x y ↦ (hICxy x y).2.2.2)
      refine ⟨⟨fun _ ↦ a₀, fun _ ↦ ax, fun _ ↦ ay,
          continuous_const, continuous_const, continuous_const, fun x y t ↦ ?_⟩,
        ⟨fun _ ↦ b₀, fun _ ↦ bx, fun _ ↦ by_,
          continuous_const, continuous_const, continuous_const, fun x y t ↦ ?_⟩,
        ⟨fun _ ↦ c₀, fun _ ↦ cx, fun _ ↦ cy, fun _ ↦ cxx, fun _ ↦ cyy, fun _ ↦ cxy,
          continuous_const, continuous_const, continuous_const,
          continuous_const, continuous_const, continuous_const, fun x y t ↦ ?_⟩⟩
      · rw [admU_zero]; exact ha x y
      · rw [admV_zero]; exact hb x y
      · rw [admH_zero]; exact hc x y
    | succ m =>
      have hsub : ∀ j ≤ m,
          (∃ a₀ ax ay : ℝ → ℝ, Continuous a₀ ∧ Continuous ax ∧ Continuous ay ∧
            ∀ x y t : ℝ, uSeq j x y t = a₀ t + ax t * x + ay t * y) ∧
          (∃ b₀ bx by_ : ℝ → ℝ, Continuous b₀ ∧ Continuous bx ∧ Continuous by_ ∧
            ∀ x y t : ℝ, vSeq j x y t = b₀ t + bx t * x + by_ t * y) ∧
          (∃ c₀ cx cy cxx cyy cxy : ℝ → ℝ,
            Continuous c₀ ∧ Continuous cx ∧ Continuous cy ∧
            Continuous cxx ∧ Continuous cyy ∧ Continuous cxy ∧
            ∀ x y t : ℝ, hSeq j x y t =
              c₀ t + cx t * x + cy t * y + (1 / 2) * cxx t * x ^ 2 +
                (1 / 2) * cyy t * y ^ 2 + cxy t * (x * y)) :=
        fun j hj ↦ ih j (Nat.lt_succ_of_le hj)
      choose a₀ ax ay ha₀c haxc hayc hu_eq using fun j (hj : j ≤ m) ↦ (hsub j hj).1
      choose b₀ bx by_ hb₀c hbxc hbyc hv_eq using fun j (hj : j ≤ m) ↦ (hsub j hj).2.1
      choose c₀ cx cy cxx cyy cxy hc₀c hcxc hcyc hcxxc hcyyc hcxyc hh_eq using
        fun j (hj : j ≤ m) ↦ (hsub j hj).2.2
      have hux_pt : ∀ j (hj : j ≤ m) (x y τ : ℝ),
          partialX (fun x' y' ↦ uSeq j x' y' τ) x y = ax j hj τ := by
        intro j hj x y τ
        have heq : (fun x' y' ↦ uSeq j x' y' τ) =
            fun x' y' ↦ a₀ j hj τ + ax j hj τ * x' + ay j hj τ * y' := by
          ext x' y'; exact hu_eq j hj x' y' τ
        rw [heq]; exact partialX_affine _ _ _ x y
      have huy_pt : ∀ j (hj : j ≤ m) (x y τ : ℝ),
          partialY (fun x' y' ↦ uSeq j x' y' τ) x y = ay j hj τ := by
        intro j hj x y τ
        have heq : (fun x' y' ↦ uSeq j x' y' τ) =
            fun x' y' ↦ a₀ j hj τ + ax j hj τ * x' + ay j hj τ * y' := by
          ext x' y'; exact hu_eq j hj x' y' τ
        rw [heq]; exact partialY_affine _ _ _ x y
      have hvx_pt : ∀ j (hj : j ≤ m) (x y τ : ℝ),
          partialX (fun x' y' ↦ vSeq j x' y' τ) x y = bx j hj τ := by
        intro j hj x y τ
        have heq : (fun x' y' ↦ vSeq j x' y' τ) =
            fun x' y' ↦ b₀ j hj τ + bx j hj τ * x' + by_ j hj τ * y' := by
          ext x' y'; exact hv_eq j hj x' y' τ
        rw [heq]; exact partialX_affine _ _ _ x y
      have hvy_pt : ∀ j (hj : j ≤ m) (x y τ : ℝ),
          partialY (fun x' y' ↦ vSeq j x' y' τ) x y = by_ j hj τ := by
        intro j hj x y τ
        have heq : (fun x' y' ↦ vSeq j x' y' τ) =
            fun x' y' ↦ b₀ j hj τ + bx j hj τ * x' + by_ j hj τ * y' := by
          ext x' y'; exact hv_eq j hj x' y' τ
        rw [heq]; exact partialY_affine _ _ _ x y
      have hhx_pt : ∀ x y τ : ℝ,
          partialX (fun x' y' ↦ hSeq m x' y' τ) x y =
            cx m le_rfl τ + cxx m le_rfl τ * x + cxy m le_rfl τ * y := by
        intro x y τ
        have heq : (fun x' y' ↦ hSeq m x' y' τ) = fun x' y' ↦
            c₀ m le_rfl τ + cx m le_rfl τ * x' + cy m le_rfl τ * y' +
              (1 / 2) * cxx m le_rfl τ * x' ^ 2 +
              (1 / 2) * cyy m le_rfl τ * y' ^ 2 + cxy m le_rfl τ * (x' * y') := by
          ext x' y'; exact hh_eq m le_rfl x' y' τ
        rw [heq]; exact partialX_quad _ _ _ _ _ _ x y
      have hhy_pt : ∀ x y τ : ℝ,
          partialY (fun x' y' ↦ hSeq m x' y' τ) x y =
            cy m le_rfl τ + cyy m le_rfl τ * y + cxy m le_rfl τ * x := by
        intro x y τ
        have heq : (fun x' y' ↦ hSeq m x' y' τ) = fun x' y' ↦
            c₀ m le_rfl τ + cx m le_rfl τ * x' + cy m le_rfl τ * y' +
              (1 / 2) * cxx m le_rfl τ * x' ^ 2 +
              (1 / 2) * cyy m le_rfl τ * y' ^ 2 + cxy m le_rfl τ * (x' * y') := by
          ext x' y'; exact hh_eq m le_rfl x' y' τ
        rw [heq]; exact partialY_quad _ _ _ _ _ _ x y
      let idx := (Finset.range (m + 1)).attach
      have hidx (j : {x // x ∈ Finset.range (m + 1)}) : j.1 ≤ m :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)
      refine ⟨?_, ?_, ?_⟩
      · -- `u_{m+1}` is affine in `(x, y)`
        let A₀ : ℝ → ℝ := fun τ ↦
          -(∑ j ∈ idx, a₀ j.1 (hidx j) τ * ax (m - j.1) (Nat.sub_le m j.1) τ) -
            (∑ j ∈ idx, b₀ j.1 (hidx j) τ * ay (m - j.1) (Nat.sub_le m j.1) τ) -
            (1 / F ^ 2) * cx m le_rfl τ + f_bar * b₀ m le_rfl τ
        let Ax : ℝ → ℝ := fun τ ↦
          -(∑ j ∈ idx, ax j.1 (hidx j) τ * ax (m - j.1) (Nat.sub_le m j.1) τ) -
            (∑ j ∈ idx, bx j.1 (hidx j) τ * ay (m - j.1) (Nat.sub_le m j.1) τ) -
            (1 / F ^ 2) * cxx m le_rfl τ + f_bar * bx m le_rfl τ
        let Ay : ℝ → ℝ := fun τ ↦
          -(∑ j ∈ idx, ay j.1 (hidx j) τ * ax (m - j.1) (Nat.sub_le m j.1) τ) -
            (∑ j ∈ idx, by_ j.1 (hidx j) τ * ay (m - j.1) (Nat.sub_le m j.1) τ) -
            (1 / F ^ 2) * cxy m le_rfl τ + f_bar * by_ m le_rfl τ
        have hA₀c : Continuous A₀ := by unfold A₀; fun_prop
        have hAxc : Continuous Ax := by unfold Ax; fun_prop
        have hAyc : Continuous Ay := by unfold Ay; fun_prop
        refine ⟨fun t ↦ ∫ τ in (0 : ℝ)..t, A₀ τ,
          fun t ↦ ∫ τ in (0 : ℝ)..t, Ax τ,
          fun t ↦ ∫ τ in (0 : ℝ)..t, Ay τ,
          continuous_intervalIntegral_zero_left hA₀c,
          continuous_intervalIntegral_zero_left hAxc,
          continuous_intervalIntegral_zero_left hAyc, fun x y t ↦ ?_⟩
        rw [← intervalIntegral_affine_xy hA₀c hAxc hAyc x y t]
        change admU F f_bar D u₀ v₀ h₀ (m + 1) x y t = _
        rw [admU_succ]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        rw [adomianPoly_def, adomianPoly_def]
        have hs1 : (∑ j ∈ Finset.range (m + 1),
            uSeq j x y τ * partialX (fun x' y' ↦ uSeq (m - j) x' y' τ) x y) =
            (∑ j ∈ idx, a₀ j.1 (hidx j) τ * ax (m - j.1) (Nat.sub_le m j.1) τ) +
              (∑ j ∈ idx, ax j.1 (hidx j) τ * ax (m - j.1) (Nat.sub_le m j.1) τ) * x +
              (∑ j ∈ idx, ay j.1 (hidx j) τ * ax (m - j.1) (Nat.sub_le m j.1) τ) * y := by
          dsimp only [idx]; rw [← Finset.sum_attach]
          have hc : (∑ j ∈ (Finset.range (m + 1)).attach,
              uSeq j.1 x y τ * partialX (fun x' y' ↦ uSeq (m - j.1) x' y' τ) x y) =
              ∑ j ∈ (Finset.range (m + 1)).attach,
                (a₀ j.1 (hidx j) τ + ax j.1 (hidx j) τ * x + ay j.1 (hidx j) τ * y) *
                  ax (m - j.1) (Nat.sub_le m j.1) τ :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [hu_eq j.1 (hidx j) x y τ, hux_pt (m - j.1) (Nat.sub_le m j.1) x y τ]
          rw [hc]; exact sum_affine_mul_const _ _ _ _ _ x y
        have hs2 : (∑ j ∈ Finset.range (m + 1),
            vSeq j x y τ * partialY (fun x' y' ↦ uSeq (m - j) x' y' τ) x y) =
            (∑ j ∈ idx, b₀ j.1 (hidx j) τ * ay (m - j.1) (Nat.sub_le m j.1) τ) +
              (∑ j ∈ idx, bx j.1 (hidx j) τ * ay (m - j.1) (Nat.sub_le m j.1) τ) * x +
              (∑ j ∈ idx, by_ j.1 (hidx j) τ * ay (m - j.1) (Nat.sub_le m j.1) τ) * y := by
          dsimp only [idx]; rw [← Finset.sum_attach]
          have hc : (∑ j ∈ (Finset.range (m + 1)).attach,
              vSeq j.1 x y τ * partialY (fun x' y' ↦ uSeq (m - j.1) x' y' τ) x y) =
              ∑ j ∈ (Finset.range (m + 1)).attach,
                (b₀ j.1 (hidx j) τ + bx j.1 (hidx j) τ * x + by_ j.1 (hidx j) τ * y) *
                  ay (m - j.1) (Nat.sub_le m j.1) τ :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [hv_eq j.1 (hidx j) x y τ, huy_pt (m - j.1) (Nat.sub_le m j.1) x y τ]
          rw [hc]; exact sum_affine_mul_const _ _ _ _ _ x y
        change -(∑ j ∈ Finset.range (m + 1),
            uSeq j x y τ * partialX (fun x' y' ↦ uSeq (m - j) x' y' τ) x y) -
          (∑ j ∈ Finset.range (m + 1),
            vSeq j x y τ * partialY (fun x' y' ↦ uSeq (m - j) x' y' τ) x y) -
          (1 / F ^ 2) * partialX (fun x' y' ↦ hSeq m x' y' τ) x y +
          f_bar * vSeq m x y τ = A₀ τ + Ax τ * x + Ay τ * y
        rw [hs1, hs2, hhx_pt x y τ, hv_eq m le_rfl x y τ]
        dsimp only [A₀, Ax, Ay]
        ring
      · -- `v_{m+1}` is affine in `(x, y)`
        let B₀ : ℝ → ℝ := fun τ ↦
          -(∑ j ∈ idx, a₀ j.1 (hidx j) τ * bx (m - j.1) (Nat.sub_le m j.1) τ) -
            (∑ j ∈ idx, b₀ j.1 (hidx j) τ * by_ (m - j.1) (Nat.sub_le m j.1) τ) -
            (1 / F ^ 2) * cy m le_rfl τ - f_bar * a₀ m le_rfl τ
        let Bx : ℝ → ℝ := fun τ ↦
          -(∑ j ∈ idx, ax j.1 (hidx j) τ * bx (m - j.1) (Nat.sub_le m j.1) τ) -
            (∑ j ∈ idx, bx j.1 (hidx j) τ * by_ (m - j.1) (Nat.sub_le m j.1) τ) -
            (1 / F ^ 2) * cxy m le_rfl τ - f_bar * ax m le_rfl τ
        let By : ℝ → ℝ := fun τ ↦
          -(∑ j ∈ idx, ay j.1 (hidx j) τ * bx (m - j.1) (Nat.sub_le m j.1) τ) -
            (∑ j ∈ idx, by_ j.1 (hidx j) τ * by_ (m - j.1) (Nat.sub_le m j.1) τ) -
            (1 / F ^ 2) * cyy m le_rfl τ - f_bar * ay m le_rfl τ
        have hB₀c : Continuous B₀ := by unfold B₀; fun_prop
        have hBxc : Continuous Bx := by unfold Bx; fun_prop
        have hByc : Continuous By := by unfold By; fun_prop
        refine ⟨fun t ↦ ∫ τ in (0 : ℝ)..t, B₀ τ,
          fun t ↦ ∫ τ in (0 : ℝ)..t, Bx τ,
          fun t ↦ ∫ τ in (0 : ℝ)..t, By τ,
          continuous_intervalIntegral_zero_left hB₀c,
          continuous_intervalIntegral_zero_left hBxc,
          continuous_intervalIntegral_zero_left hByc, fun x y t ↦ ?_⟩
        rw [← intervalIntegral_affine_xy hB₀c hBxc hByc x y t]
        change admV F f_bar D u₀ v₀ h₀ (m + 1) x y t = _
        rw [admV_succ]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        rw [adomianPoly_def, adomianPoly_def]
        have hs1 : (∑ j ∈ Finset.range (m + 1),
            uSeq j x y τ * partialX (fun x' y' ↦ vSeq (m - j) x' y' τ) x y) =
            (∑ j ∈ idx, a₀ j.1 (hidx j) τ * bx (m - j.1) (Nat.sub_le m j.1) τ) +
              (∑ j ∈ idx, ax j.1 (hidx j) τ * bx (m - j.1) (Nat.sub_le m j.1) τ) * x +
              (∑ j ∈ idx, ay j.1 (hidx j) τ * bx (m - j.1) (Nat.sub_le m j.1) τ) * y := by
          dsimp only [idx]; rw [← Finset.sum_attach]
          have hc : (∑ j ∈ (Finset.range (m + 1)).attach,
              uSeq j.1 x y τ * partialX (fun x' y' ↦ vSeq (m - j.1) x' y' τ) x y) =
              ∑ j ∈ (Finset.range (m + 1)).attach,
                (a₀ j.1 (hidx j) τ + ax j.1 (hidx j) τ * x + ay j.1 (hidx j) τ * y) *
                  bx (m - j.1) (Nat.sub_le m j.1) τ :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [hu_eq j.1 (hidx j) x y τ, hvx_pt (m - j.1) (Nat.sub_le m j.1) x y τ]
          rw [hc]; exact sum_affine_mul_const _ _ _ _ _ x y
        have hs2 : (∑ j ∈ Finset.range (m + 1),
            vSeq j x y τ * partialY (fun x' y' ↦ vSeq (m - j) x' y' τ) x y) =
            (∑ j ∈ idx, b₀ j.1 (hidx j) τ * by_ (m - j.1) (Nat.sub_le m j.1) τ) +
              (∑ j ∈ idx, bx j.1 (hidx j) τ * by_ (m - j.1) (Nat.sub_le m j.1) τ) * x +
              (∑ j ∈ idx, by_ j.1 (hidx j) τ * by_ (m - j.1) (Nat.sub_le m j.1) τ) * y := by
          dsimp only [idx]; rw [← Finset.sum_attach]
          have hc : (∑ j ∈ (Finset.range (m + 1)).attach,
              vSeq j.1 x y τ * partialY (fun x' y' ↦ vSeq (m - j) x' y' τ) x y) =
              ∑ j ∈ (Finset.range (m + 1)).attach,
                (b₀ j.1 (hidx j) τ + bx j.1 (hidx j) τ * x + by_ j.1 (hidx j) τ * y) *
                  by_ (m - j.1) (Nat.sub_le m j.1) τ :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [hv_eq j.1 (hidx j) x y τ, hvy_pt (m - j.1) (Nat.sub_le m j.1) x y τ]
          rw [hc]; exact sum_affine_mul_const _ _ _ _ _ x y
        change -(∑ j ∈ Finset.range (m + 1),
            uSeq j x y τ * partialX (fun x' y' ↦ vSeq (m - j) x' y' τ) x y) -
          (∑ j ∈ Finset.range (m + 1),
            vSeq j x y τ * partialY (fun x' y' ↦ vSeq (m - j) x' y' τ) x y) -
          (1 / F ^ 2) * partialY (fun x' y' ↦ hSeq m x' y' τ) x y -
          f_bar * uSeq m x y τ = B₀ τ + Bx τ * x + By τ * y
        rw [hs1, hs2, hhy_pt x y τ, hu_eq m le_rfl x y τ]
        dsimp only [B₀, Bx, By]
        ring
      · -- `h_{m+1}` is quadratic in `(x, y)`
        let d₀ : ℝ := D₀
        let dxx : ℝ := -(2 * D₀ / L ^ 2)
        let dyy : ℝ := -(2 * D₀ / l ^ 2)
        let C₀ : ℝ → ℝ := fun τ ↦
          -(∑ j ∈ idx, (ax j.1 (hidx j) τ * c₀ (m - j.1) (Nat.sub_le m j.1) τ +
              a₀ j.1 (hidx j) τ * cx (m - j.1) (Nat.sub_le m j.1) τ)) -
            (∑ j ∈ idx, (by_ j.1 (hidx j) τ * c₀ (m - j.1) (Nat.sub_le m j.1) τ +
              b₀ j.1 (hidx j) τ * cy (m - j.1) (Nat.sub_le m j.1) τ)) -
            ax m le_rfl τ * d₀ - by_ m le_rfl τ * d₀
        let Cx : ℝ → ℝ := fun τ ↦
          -(∑ j ∈ idx, (2 * ax j.1 (hidx j) τ * cx (m - j.1) (Nat.sub_le m j.1) τ +
              a₀ j.1 (hidx j) τ * cxx (m - j.1) (Nat.sub_le m j.1) τ)) -
            (∑ j ∈ idx, (by_ j.1 (hidx j) τ * cx (m - j.1) (Nat.sub_le m j.1) τ +
              bx j.1 (hidx j) τ * cy (m - j.1) (Nat.sub_le m j.1) τ +
              b₀ j.1 (hidx j) τ * cxy (m - j.1) (Nat.sub_le m j.1) τ)) -
            a₀ m le_rfl τ * dxx
        let Cy : ℝ → ℝ := fun τ ↦
          -(∑ j ∈ idx, (ax j.1 (hidx j) τ * cy (m - j.1) (Nat.sub_le m j.1) τ +
              ay j.1 (hidx j) τ * cx (m - j.1) (Nat.sub_le m j.1) τ +
              a₀ j.1 (hidx j) τ * cxy (m - j.1) (Nat.sub_le m j.1) τ)) -
            (∑ j ∈ idx, (2 * by_ j.1 (hidx j) τ * cy (m - j.1) (Nat.sub_le m j.1) τ +
              b₀ j.1 (hidx j) τ * cyy (m - j.1) (Nat.sub_le m j.1) τ)) -
            b₀ m le_rfl τ * dyy
        let Cxx : ℝ → ℝ := fun τ ↦
          -(∑ j ∈ idx, 3 * ax j.1 (hidx j) τ * cxx (m - j.1) (Nat.sub_le m j.1) τ) -
            (∑ j ∈ idx, (by_ j.1 (hidx j) τ * cxx (m - j.1) (Nat.sub_le m j.1) τ +
              2 * bx j.1 (hidx j) τ * cxy (m - j.1) (Nat.sub_le m j.1) τ)) -
            3 * ax m le_rfl τ * dxx - by_ m le_rfl τ * dxx
        let Cyy : ℝ → ℝ := fun τ ↦
          -(∑ j ∈ idx, (ax j.1 (hidx j) τ * cyy (m - j.1) (Nat.sub_le m j.1) τ +
              2 * ay j.1 (hidx j) τ * cxy (m - j.1) (Nat.sub_le m j.1) τ)) -
            (∑ j ∈ idx, 3 * by_ j.1 (hidx j) τ * cyy (m - j.1) (Nat.sub_le m j.1) τ) -
            ax m le_rfl τ * dyy - 3 * by_ m le_rfl τ * dyy
        let Cxy : ℝ → ℝ := fun τ ↦
          -(∑ j ∈ idx, (2 * ax j.1 (hidx j) τ * cxy (m - j.1) (Nat.sub_le m j.1) τ +
              ay j.1 (hidx j) τ * cxx (m - j.1) (Nat.sub_le m j.1) τ)) -
            (∑ j ∈ idx, (2 * by_ j.1 (hidx j) τ * cxy (m - j.1) (Nat.sub_le m j.1) τ +
              bx j.1 (hidx j) τ * cyy (m - j.1) (Nat.sub_le m j.1) τ)) -
            ay m le_rfl τ * dxx - bx m le_rfl τ * dyy
        have hC₀c : Continuous C₀ := by unfold C₀; fun_prop
        have hCxc : Continuous Cx := by unfold Cx; fun_prop
        have hCyc : Continuous Cy := by unfold Cy; fun_prop
        have hCxxc : Continuous Cxx := by unfold Cxx; fun_prop
        have hCyyc : Continuous Cyy := by unfold Cyy; fun_prop
        have hCxyc : Continuous Cxy := by unfold Cxy; fun_prop
        refine ⟨fun t ↦ ∫ τ in (0 : ℝ)..t, C₀ τ,
          fun t ↦ ∫ τ in (0 : ℝ)..t, Cx τ,
          fun t ↦ ∫ τ in (0 : ℝ)..t, Cy τ,
          fun t ↦ ∫ τ in (0 : ℝ)..t, Cxx τ,
          fun t ↦ ∫ τ in (0 : ℝ)..t, Cyy τ,
          fun t ↦ ∫ τ in (0 : ℝ)..t, Cxy τ,
          continuous_intervalIntegral_zero_left hC₀c,
          continuous_intervalIntegral_zero_left hCxc,
          continuous_intervalIntegral_zero_left hCyc,
          continuous_intervalIntegral_zero_left hCxxc,
          continuous_intervalIntegral_zero_left hCyyc,
          continuous_intervalIntegral_zero_left hCxyc, fun x y t ↦ ?_⟩
        rw [← intervalIntegral_quad_xy hC₀c hCxc hCyc hCxxc hCyyc hCxyc x y t]
        change admH F f_bar D u₀ v₀ h₀ (m + 1) x y t = _
        rw [admH_succ]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        have hprod1 : partialX (fun x' y' ↦
            adomianPoly (fun j ↦ uSeq j x' y' τ) (fun j ↦ hSeq j x' y' τ) m) x y =
            (∑ j ∈ idx, (ax j.1 (hidx j) τ * c₀ (m - j.1) (Nat.sub_le m j.1) τ +
                a₀ j.1 (hidx j) τ * cx (m - j.1) (Nat.sub_le m j.1) τ)) +
              (∑ j ∈ idx, (2 * ax j.1 (hidx j) τ * cx (m - j.1) (Nat.sub_le m j.1) τ +
                a₀ j.1 (hidx j) τ * cxx (m - j.1) (Nat.sub_le m j.1) τ)) * x +
              (∑ j ∈ idx, (ax j.1 (hidx j) τ * cy (m - j.1) (Nat.sub_le m j.1) τ +
                ay j.1 (hidx j) τ * cx (m - j.1) (Nat.sub_le m j.1) τ +
                a₀ j.1 (hidx j) τ * cxy (m - j.1) (Nat.sub_le m j.1) τ)) * y +
              (1 / 2) * (∑ j ∈ idx, 3 * ax j.1 (hidx j) τ * cxx (m - j.1) (Nat.sub_le m j.1) τ) *
                x ^ 2 +
              (1 / 2) * (∑ j ∈ idx, (ax j.1 (hidx j) τ * cyy (m - j.1) (Nat.sub_le m j.1) τ +
                2 * ay j.1 (hidx j) τ * cxy (m - j.1) (Nat.sub_le m j.1) τ)) * y ^ 2 +
              (∑ j ∈ idx, (2 * ax j.1 (hidx j) τ * cxy (m - j.1) (Nat.sub_le m j.1) τ +
                ay j.1 (hidx j) τ * cxx (m - j.1) (Nat.sub_le m j.1) τ)) * (x * y) := by
          have heq : (fun x' y' ↦
              adomianPoly (fun j ↦ uSeq j x' y' τ) (fun j ↦ hSeq j x' y' τ) m) =
              fun x' y' ↦ ∑ j ∈ idx,
                (a₀ j.1 (hidx j) τ + ax j.1 (hidx j) τ * x' +
                  ay j.1 (hidx j) τ * y') *
                  (c₀ (m - j.1) (Nat.sub_le m j.1) τ +
                    cx (m - j.1) (Nat.sub_le m j.1) τ * x' +
                    cy (m - j.1) (Nat.sub_le m j.1) τ * y' +
                    (1 / 2) * cxx (m - j.1) (Nat.sub_le m j.1) τ * x' ^ 2 +
                    (1 / 2) * cyy (m - j.1) (Nat.sub_le m j.1) τ * y' ^ 2 +
                    cxy (m - j.1) (Nat.sub_le m j.1) τ * (x' * y')) := by
            ext x' y'; dsimp only [idx]; rw [adomianPoly_def, ← Finset.sum_attach]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hu_eq j.1 (hidx j) x' y' τ, hh_eq (m - j.1) (Nat.sub_le m j.1) x' y' τ]
          rw [heq]; exact partialX_sum_affine_mul_quad idx _ _ _ _ _ _ _ _ _ x y
        have hprod2 : partialY (fun x' y' ↦
            adomianPoly (fun j ↦ vSeq j x' y' τ) (fun j ↦ hSeq j x' y' τ) m) x y =
            (∑ j ∈ idx, (by_ j.1 (hidx j) τ * c₀ (m - j.1) (Nat.sub_le m j.1) τ +
                b₀ j.1 (hidx j) τ * cy (m - j.1) (Nat.sub_le m j.1) τ)) +
              (∑ j ∈ idx, (by_ j.1 (hidx j) τ * cx (m - j.1) (Nat.sub_le m j.1) τ +
                bx j.1 (hidx j) τ * cy (m - j.1) (Nat.sub_le m j.1) τ +
                b₀ j.1 (hidx j) τ * cxy (m - j.1) (Nat.sub_le m j.1) τ)) * x +
              (∑ j ∈ idx, (2 * by_ j.1 (hidx j) τ * cy (m - j.1) (Nat.sub_le m j.1) τ +
                b₀ j.1 (hidx j) τ * cyy (m - j.1) (Nat.sub_le m j.1) τ)) * y +
              (1 / 2) * (∑ j ∈ idx, (by_ j.1 (hidx j) τ * cxx (m - j.1) (Nat.sub_le m j.1) τ +
                2 * bx j.1 (hidx j) τ * cxy (m - j.1) (Nat.sub_le m j.1) τ)) * x ^ 2 +
              (1 / 2) * (∑ j ∈ idx, 3 * by_ j.1 (hidx j) τ * cyy (m - j.1) (Nat.sub_le m j.1) τ) *
                y ^ 2 +
              (∑ j ∈ idx, (2 * by_ j.1 (hidx j) τ * cxy (m - j.1) (Nat.sub_le m j.1) τ +
                bx j.1 (hidx j) τ * cyy (m - j.1) (Nat.sub_le m j.1) τ)) * (x * y) := by
          have heq : (fun x' y' ↦
              adomianPoly (fun j ↦ vSeq j x' y' τ) (fun j ↦ hSeq j x' y' τ) m) =
              fun x' y' ↦ ∑ j ∈ idx,
                (b₀ j.1 (hidx j) τ + bx j.1 (hidx j) τ * x' +
                  by_ j.1 (hidx j) τ * y') *
                  (c₀ (m - j.1) (Nat.sub_le m j.1) τ +
                    cx (m - j.1) (Nat.sub_le m j.1) τ * x' +
                    cy (m - j.1) (Nat.sub_le m j.1) τ * y' +
                    (1 / 2) * cxx (m - j.1) (Nat.sub_le m j.1) τ * x' ^ 2 +
                    (1 / 2) * cyy (m - j.1) (Nat.sub_le m j.1) τ * y' ^ 2 +
                    cxy (m - j.1) (Nat.sub_le m j.1) τ * (x' * y')) := by
            ext x' y'; dsimp only [idx]; rw [adomianPoly_def, ← Finset.sum_attach]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hv_eq j.1 (hidx j) x' y' τ, hh_eq (m - j.1) (Nat.sub_le m j.1) x' y' τ]
          rw [heq]; exact partialY_sum_affine_mul_quad idx _ _ _ _ _ _ _ _ _ x y
        have huD : partialX (fun x' y' ↦ uSeq m x' y' τ * D x' y') x y =
            (ax m le_rfl τ * d₀ + a₀ m le_rfl τ * 0) +
              (2 * ax m le_rfl τ * 0 + a₀ m le_rfl τ * dxx) * x +
              (ax m le_rfl τ * 0 + ay m le_rfl τ * 0 + a₀ m le_rfl τ * 0) * y +
              (1 / 2) * (3 * ax m le_rfl τ * dxx) * x ^ 2 +
              (1 / 2) * (ax m le_rfl τ * dyy + 2 * ay m le_rfl τ * 0) * y ^ 2 +
              (2 * ax m le_rfl τ * 0 + ay m le_rfl τ * dxx) * (x * y) := by
          have heq : (fun x' y' ↦ uSeq m x' y' τ * D x' y') = fun x' y' ↦
              (a₀ m le_rfl τ + ax m le_rfl τ * x' + ay m le_rfl τ * y') *
                (d₀ + 0 * x' + 0 * y' + (1 / 2) * dxx * x' ^ 2 +
                  (1 / 2) * dyy * y' ^ 2 + 0 * (x' * y')) := by
            ext x' y'; rw [hu_eq m le_rfl x' y' τ]
            dsimp only [D, d₀, dxx, dyy]; rw [idealBottom_eq_quad]
          rw [heq]; exact partialX_affine_mul_quad _ _ _ _ _ _ _ _ _ x y
        have hvD : partialY (fun x' y' ↦ vSeq m x' y' τ * D x' y') x y =
            (by_ m le_rfl τ * d₀ + b₀ m le_rfl τ * 0) +
              (by_ m le_rfl τ * 0 + bx m le_rfl τ * 0 + b₀ m le_rfl τ * 0) * x +
              (2 * by_ m le_rfl τ * 0 + b₀ m le_rfl τ * dyy) * y +
              (1 / 2) * (by_ m le_rfl τ * dxx + 2 * bx m le_rfl τ * 0) * x ^ 2 +
              (1 / 2) * (3 * by_ m le_rfl τ * dyy) * y ^ 2 +
              (2 * by_ m le_rfl τ * 0 + bx m le_rfl τ * dyy) * (x * y) := by
          have heq : (fun x' y' ↦ vSeq m x' y' τ * D x' y') = fun x' y' ↦
              (b₀ m le_rfl τ + bx m le_rfl τ * x' + by_ m le_rfl τ * y') *
                (d₀ + 0 * x' + 0 * y' + (1 / 2) * dxx * x' ^ 2 +
                  (1 / 2) * dyy * y' ^ 2 + 0 * (x' * y')) := by
            ext x' y'; rw [hv_eq m le_rfl x' y' τ]
            dsimp only [D, d₀, dxx, dyy]; rw [idealBottom_eq_quad]
          rw [heq]; exact partialY_affine_mul_quad _ _ _ _ _ _ _ _ _ x y
        change -partialX (fun x' y' ↦
            adomianPoly (fun j ↦ uSeq j x' y' τ) (fun j ↦ hSeq j x' y' τ) m) x y -
          partialY (fun x' y' ↦
            adomianPoly (fun j ↦ vSeq j x' y' τ) (fun j ↦ hSeq j x' y' τ) m) x y -
          partialX (fun x' y' ↦ uSeq m x' y' τ * D x' y') x y -
          partialY (fun x' y' ↦ vSeq m x' y' τ * D x' y') x y =
          C₀ τ + Cx τ * x + Cy τ * y + (1 / 2) * Cxx τ * x ^ 2 +
            (1 / 2) * Cyy τ * y ^ 2 + Cxy τ * (x * y)
        rw [hprod1, hprod2, huD, hvD]
        dsimp only [C₀, Cx, Cy, Cxx, Cyy, Cxy]
        ring

/-- **Lemma 2.1**: if the initial velocity components
`u₀, v₀` have vanishing second spatial partial derivatives and the initial free surface height `h₀`
has vanishing third spatial partial derivatives, then every ADM iterate `(u_n, v_n, h_n)` satisfies
the same vanishing partial derivative conditions for all `n : ℕ`. -/
theorem adm_partial_derivative_coeff (F f_bar D₀ L l : ℝ) (u₀ v₀ h₀ : ℝ → ℝ → ℝ)
    (hu₀ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ u₀ p.1 p.2))
    (hv₀ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ v₀ p.1 p.2))
    (hh₀ : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ h₀ p.1 p.2))
    (hICx : ∀ x y : ℝ, partialX2 u₀ x y = 0 ∧ partialX2 v₀ x y = 0 ∧ partialX3 h₀ x y = 0)
    (hICy : ∀ x y : ℝ, partialY2 u₀ x y = 0 ∧ partialY2 v₀ x y = 0 ∧ partialY3 h₀ x y = 0)
    (hICxy : ∀ x y : ℝ,
      partialXY u₀ x y = 0 ∧ partialXY v₀ x y = 0 ∧
        partialX2Y h₀ x y = 0 ∧ partialXY2 h₀ x y = 0)
    (n : ℕ) (x y t : ℝ) :
    let D := idealBottom D₀ L l
    let un := fun x' y' ↦ admU F f_bar D u₀ v₀ h₀ n x' y' t
    let vn := fun x' y' ↦ admV F f_bar D u₀ v₀ h₀ n x' y' t
    let hn := fun x' y' ↦ admH F f_bar D u₀ v₀ h₀ n x' y' t
    (partialX2 un x y = 0 ∧ partialX2 vn x y = 0 ∧ partialX3 hn x y = 0) ∧
    (partialY2 un x y = 0 ∧ partialY2 vn x y = 0 ∧ partialY3 hn x y = 0) ∧
    (partialXY un x y = 0 ∧ partialXY vn x y = 0 ∧
      partialX2Y hn x y = 0 ∧ partialXY2 hn x y = 0) := by
  obtain ⟨⟨a₀, ax, ay, _, _, _, hu⟩,
    ⟨b₀, bx, by_, _, _, _, hv⟩,
    ⟨c₀, cx, cy, cxx, cyy, cxy, _, _, _, _, _, _, hh⟩⟩ :=
    admSeq_poly_form F f_bar D₀ L l u₀ v₀ h₀ hu₀ hv₀ hh₀ hICx hICy hICxy n
  have hun : (fun x' y' ↦ admU F f_bar (idealBottom D₀ L l) u₀ v₀ h₀ n x' y' t) =
      fun x' y' ↦ a₀ t + ax t * x' + ay t * y' := by
    ext x' y'; exact hu x' y' t
  have hvn : (fun x' y' ↦ admV F f_bar (idealBottom D₀ L l) u₀ v₀ h₀ n x' y' t) =
      fun x' y' ↦ b₀ t + bx t * x' + by_ t * y' := by
    ext x' y'; exact hv x' y' t
  have hhn : (fun x' y' ↦ admH F f_bar (idealBottom D₀ L l) u₀ v₀ h₀ n x' y' t) =
      fun x' y' ↦ c₀ t + cx t * x' + cy t * y' + (1 / 2) * cxx t * x' ^ 2 +
        (1 / 2) * cyy t * y' ^ 2 + cxy t * (x' * y') := by
    ext x' y'; exact hh x' y' t
  dsimp only
  rw [hun, hvn, hhn]
  refine ⟨⟨partialX2_affine _ _ _ x y, partialX2_affine _ _ _ x y,
      partialX3_quad _ _ _ _ _ _ x y⟩,
    ⟨partialY2_affine _ _ _ x y, partialY2_affine _ _ _ x y,
      partialY3_quad _ _ _ _ _ _ x y⟩,
    ⟨partialXY_affine _ _ _ x y, partialXY_affine _ _ _ x y,
      partialX2Y_quad _ _ _ _ _ _ x y, partialXY2_quad _ _ _ _ _ _ x y⟩⟩

/-- **Theorem 2.2**: if `(u, v, h)` is the pointwise sum on
a time domain `T` of the ADM sequence generated from initial conditions `(u₀, v₀, h₀)` with
vanishing second spatial derivatives of `u₀, v₀` and vanishing third spatial derivatives of `h₀`
over an ideal parabolic bottom topography, then for all `t ∈ T`, `u, v` have vanishing second
spatial partial derivatives, `h` has vanishing third spatial partial derivatives, and `(u, v, h)`
admits the spatially affine/quadratic ansatz representation (–
). -/
theorem adm_ansatz_connection (T : Set ℝ) (F f_bar D₀ L l : ℝ) (u₀ v₀ h₀ : ℝ → ℝ → ℝ)
    (u v h : ℝ → ℝ → ℝ → ℝ)
    (hu₀ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ u₀ p.1 p.2))
    (hv₀ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ v₀ p.1 p.2))
    (hh₀ : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ h₀ p.1 p.2))
    (hICx : ∀ x y : ℝ, partialX2 u₀ x y = 0 ∧ partialX2 v₀ x y = 0 ∧ partialX3 h₀ x y = 0)
    (hICy : ∀ x y : ℝ, partialY2 u₀ x y = 0 ∧ partialY2 v₀ x y = 0 ∧ partialY3 h₀ x y = 0)
    (hICxy : ∀ x y : ℝ,
      partialXY u₀ x y = 0 ∧ partialXY v₀ x y = 0 ∧
        partialX2Y h₀ x y = 0 ∧ partialXY2 h₀ x y = 0)
    (hADM : IsADMDecompositionOn T F f_bar (idealBottom D₀ L l) u₀ v₀ h₀ u v h) :
    (∀ x y t : ℝ, t ∈ T →
      (partialX2 (fun x' y' ↦ u x' y' t) x y = 0 ∧
        partialY2 (fun x' y' ↦ u x' y' t) x y = 0 ∧
        partialXY (fun x' y' ↦ u x' y' t) x y = 0) ∧
      (partialX2 (fun x' y' ↦ v x' y' t) x y = 0 ∧
        partialY2 (fun x' y' ↦ v x' y' t) x y = 0 ∧
        partialXY (fun x' y' ↦ v x' y' t) x y = 0) ∧
      (partialX3 (fun x' y' ↦ h x' y' t) x y = 0 ∧
        partialX2Y (fun x' y' ↦ h x' y' t) x y = 0 ∧
        partialXY2 (fun x' y' ↦ h x' y' t) x y = 0 ∧
        partialY3 (fun x' y' ↦ h x' y' t) x y = 0)) ∧
    (∃ uTilde0 uTildeX uTildeY vTilde0 vTildeX vTildeY
      hTilde0 hTildeX hTildeY hTildeXX hTildeYY hTildeXY : ℝ → ℝ,
      ∀ x y t : ℝ, t ∈ T →
        u x y t = uTilde0 t + uTildeX t * x + uTildeY t * y ∧
        v x y t = vTilde0 t + vTildeX t * x + vTildeY t * y ∧
        h x y t =
          hTilde0 t + hTildeX t * x + hTildeY t * y +
            (1 / 2) * hTildeXX t * x ^ 2 + (1 / 2) * hTildeYY t * y ^ 2 +
            hTildeXY t * (x * y)) := by
  rw [isADMDecompositionOn_iff] at hADM
  have hpoly := admSeq_poly_form F f_bar D₀ L l u₀ v₀ h₀ hu₀ hv₀ hh₀ hICx hICy hICxy
  have haff_u : ∀ (n : ℕ) (t : ℝ), t ∈ T →
      ∃ a₀ ax ay : ℝ, ∀ x y : ℝ,
        admU F f_bar (idealBottom D₀ L l) u₀ v₀ h₀ n x y t = a₀ + ax * x + ay * y := by
    intro n t _
    obtain ⟨a₀, ax, ay, _, _, _, hu⟩ := (hpoly n).1
    exact ⟨a₀ t, ax t, ay t, fun x y ↦ hu x y t⟩
  have haff_v : ∀ (n : ℕ) (t : ℝ), t ∈ T →
      ∃ b₀ bx by_ : ℝ, ∀ x y : ℝ,
        admV F f_bar (idealBottom D₀ L l) u₀ v₀ h₀ n x y t = b₀ + bx * x + by_ * y := by
    intro n t _
    obtain ⟨b₀, bx, by_, _, _, _, hv⟩ := (hpoly n).2.1
    exact ⟨b₀ t, bx t, by_ t, fun x y ↦ hv x y t⟩
  have hquad_h : ∀ (n : ℕ) (t : ℝ), t ∈ T →
      ∃ c₀ cx cy cxx cyy cxy : ℝ, ∀ x y : ℝ,
        admH F f_bar (idealBottom D₀ L l) u₀ v₀ h₀ n x y t =
          c₀ + cx * x + cy * y + (1 / 2) * cxx * x ^ 2 +
            (1 / 2) * cyy * y ^ 2 + cxy * (x * y) := by
    intro n t _
    obtain ⟨c₀, cx, cy, cxx, cyy, cxy, _, _, _, _, _, _, hh⟩ := (hpoly n).2.2
    exact ⟨c₀ t, cx t, cy t, cxx t, cyy t, cxy t, fun x y ↦ hh x y t⟩
  obtain ⟨uTilde0, uTildeX, uTildeY, hu_form⟩ :=
    tsum_affine_of_summableOn (fun x y t ht ↦ (hADM x y t ht).1)
      (fun x y t ht ↦ (hADM x y t ht).2.2.2.1) haff_u
  obtain ⟨vTilde0, vTildeX, vTildeY, hv_form⟩ :=
    tsum_affine_of_summableOn (fun x y t ht ↦ (hADM x y t ht).2.1)
      (fun x y t ht ↦ (hADM x y t ht).2.2.2.2.1) haff_v
  obtain ⟨hTilde0, hTildeX, hTildeY, hTildeXX, hTildeYY, hTildeXY, hh_form⟩ :=
    tsum_quad_of_summableOn (fun x y t ht ↦ (hADM x y t ht).2.2.1)
      (fun x y t ht ↦ (hADM x y t ht).2.2.2.2.2) hquad_h
  refine ⟨fun x y t ht ↦ ?_, ⟨uTilde0, uTildeX, uTildeY, vTilde0, vTildeX, vTildeY,
    hTilde0, hTildeX, hTildeY, hTildeXX, hTildeYY, hTildeXY,
    fun x y t ht ↦ ⟨hu_form x y t ht, hv_form x y t ht, hh_form x y t ht⟩⟩⟩
  have hut : (fun x' y' ↦ u x' y' t) = fun x' y' ↦ uTilde0 t + uTildeX t * x' + uTildeY t * y' := by
    ext x' y'; exact hu_form x' y' t ht
  have hvt : (fun x' y' ↦ v x' y' t) = fun x' y' ↦ vTilde0 t + vTildeX t * x' + vTildeY t * y' := by
    ext x' y'; exact hv_form x' y' t ht
  have hht : (fun x' y' ↦ h x' y' t) =
      fun x' y' ↦ hTilde0 t + hTildeX t * x' + hTildeY t * y' +
        (1 / 2) * hTildeXX t * x' ^ 2 + (1 / 2) * hTildeYY t * y' ^ 2 +
        hTildeXY t * (x' * y') := by
    ext x' y'; exact hh_form x' y' t ht
  rw [hut, hvt, hht]
  exact ⟨⟨partialX2_affine _ _ _ x y, partialY2_affine _ _ _ x y, partialXY_affine _ _ _ x y⟩,
    ⟨partialX2_affine _ _ _ x y, partialY2_affine _ _ _ x y, partialXY_affine _ _ _ x y⟩,
    ⟨partialX3_quad _ _ _ _ _ _ x y, partialX2Y_quad _ _ _ _ _ _ x y,
      partialXY2_quad _ _ _ _ _ _ x y, partialY3_quad _ _ _ _ _ _ x y⟩⟩

/-- Global specialization of Theorem 2.2 when the ADM series
converges for all `t : ℝ`. -/
theorem adm_ansatz_connection_global (F f_bar D₀ L l : ℝ) (u₀ v₀ h₀ : ℝ → ℝ → ℝ)
    (u v h : ℝ → ℝ → ℝ → ℝ)
    (hu₀ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ u₀ p.1 p.2))
    (hv₀ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ v₀ p.1 p.2))
    (hh₀ : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ h₀ p.1 p.2))
    (hICx : ∀ x y : ℝ, partialX2 u₀ x y = 0 ∧ partialX2 v₀ x y = 0 ∧ partialX3 h₀ x y = 0)
    (hICy : ∀ x y : ℝ, partialY2 u₀ x y = 0 ∧ partialY2 v₀ x y = 0 ∧ partialY3 h₀ x y = 0)
    (hICxy : ∀ x y : ℝ,
      partialXY u₀ x y = 0 ∧ partialXY v₀ x y = 0 ∧
        partialX2Y h₀ x y = 0 ∧ partialXY2 h₀ x y = 0)
    (hADM : IsADMDecomposition F f_bar (idealBottom D₀ L l) u₀ v₀ h₀ u v h) :
    (∀ x y t : ℝ,
      (partialX2 (fun x' y' ↦ u x' y' t) x y = 0 ∧
        partialY2 (fun x' y' ↦ u x' y' t) x y = 0 ∧
        partialXY (fun x' y' ↦ u x' y' t) x y = 0) ∧
      (partialX2 (fun x' y' ↦ v x' y' t) x y = 0 ∧
        partialY2 (fun x' y' ↦ v x' y' t) x y = 0 ∧
        partialXY (fun x' y' ↦ v x' y' t) x y = 0) ∧
      (partialX3 (fun x' y' ↦ h x' y' t) x y = 0 ∧
        partialX2Y (fun x' y' ↦ h x' y' t) x y = 0 ∧
        partialXY2 (fun x' y' ↦ h x' y' t) x y = 0 ∧
        partialY3 (fun x' y' ↦ h x' y' t) x y = 0)) ∧
    (∃ uTilde0 uTildeX uTildeY vTilde0 vTildeX vTildeY
      hTilde0 hTildeX hTildeY hTildeXX hTildeYY hTildeXY : ℝ → ℝ,
      ∀ x y t : ℝ,
        u x y t = uTilde0 t + uTildeX t * x + uTildeY t * y ∧
        v x y t = vTilde0 t + vTildeX t * x + vTildeY t * y ∧
        h x y t =
          hTilde0 t + hTildeX t * x + hTildeY t * y +
            (1 / 2) * hTildeXX t * x ^ 2 + (1 / 2) * hTildeYY t * y ^ 2 +
            hTildeXY t * (x * y)) := by
  obtain ⟨hderivs, uTilde0, uTildeX, uTildeY, vTilde0, vTildeX, vTildeY,
    hTilde0, hTildeX, hTildeY, hTildeXX, hTildeYY, hTildeXY, hansatz⟩ :=
    adm_ansatz_connection Set.univ F f_bar D₀ L l u₀ v₀ h₀ u v h
      hu₀ hv₀ hh₀ hICx hICy hICxy
      ((isADMDecomposition_iff_on_univ F f_bar (idealBottom D₀ L l) u₀ v₀ h₀ u v h).mp hADM)
  exact ⟨fun x y t ↦ hderivs x y t trivial,
    ⟨uTilde0, uTildeX, uTildeY, vTilde0, vTildeX, vTildeY,
      hTilde0, hTildeX, hTildeY, hTildeXX, hTildeYY, hTildeXY,
      fun x y t ↦ hansatz x y t trivial⟩⟩

/-- Unconditional non-degenerate intended-domain witness for `adm_partial_derivative_coeff`,
`adm_ansatz_connection`, and `IsSWESolution` over nonzero parabolic bottom topography
(`D₀ = 1, L = 1, l = 1, F = 1, f_bar = 1`) with non-constant rotating flow `u(x, y, t) = -y`,
`v(x, y, t) = x` and quadratic free surface `h(x, y, t) = 1 + x² + y²` on `T = Set.univ`. -/
theorem adm_ansatz_connection_nonvacuous :
    ∃ (T : Set ℝ) (F f_bar D₀ L l : ℝ) (u₀ v₀ h₀ : ℝ → ℝ → ℝ) (u v h : ℝ → ℝ → ℝ → ℝ),
      T.Nonempty ∧ D₀ ≠ 0 ∧ L ≠ 0 ∧ l ≠ 0 ∧ F ≠ 0 ∧ f_bar ≠ 0 ∧
      (∃ x₁ y₁ x₂ y₂ : ℝ, u₀ x₁ y₁ ≠ u₀ x₂ y₂) ∧
      (∃ x₁ y₁ x₂ y₂ : ℝ, v₀ x₁ y₁ ≠ v₀ x₂ y₂) ∧
      (∃ x₁ y₁ x₂ y₂ : ℝ, h₀ x₁ y₁ ≠ h₀ x₂ y₂) ∧
      ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ u₀ p.1 p.2) ∧
      ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ v₀ p.1 p.2) ∧
      ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ h₀ p.1 p.2) ∧
      (∀ x y : ℝ, partialX2 u₀ x y = 0 ∧ partialX2 v₀ x y = 0 ∧ partialX3 h₀ x y = 0) ∧
      (∀ x y : ℝ, partialY2 u₀ x y = 0 ∧ partialY2 v₀ x y = 0 ∧ partialY3 h₀ x y = 0) ∧
      (∀ x y : ℝ,
        partialXY u₀ x y = 0 ∧ partialXY v₀ x y = 0 ∧
          partialX2Y h₀ x y = 0 ∧ partialXY2 h₀ x y = 0) ∧
      IsADMDecompositionOn T F f_bar (idealBottom D₀ L l) u₀ v₀ h₀ u v h ∧
      IsSWESolution F f_bar (idealBottom D₀ L l) u v h ∧
      SatisfiesSWEInitial u₀ v₀ h₀ u v h := by
  let u₀ : ℝ → ℝ → ℝ := fun _ y ↦ -y
  let v₀ : ℝ → ℝ → ℝ := fun x _ ↦ x
  let h₀ : ℝ → ℝ → ℝ := fun x y ↦ 1 + x ^ 2 + y ^ 2
  let u : ℝ → ℝ → ℝ → ℝ := fun _ y _ ↦ -y
  let v : ℝ → ℝ → ℝ → ℝ := fun x _ _ ↦ x
  let h : ℝ → ℝ → ℝ → ℝ := fun x y _ ↦ 1 + x ^ 2 + y ^ 2
  let D := idealBottom 1 1 1
  have hu₀_eq : u₀ = fun x' y' ↦ 0 + 0 * x' + (-1) * y' := by
    ext x' y'; dsimp only [u₀]; ring
  have hv₀_eq : v₀ = fun x' y' ↦ 0 + 1 * x' + 0 * y' := by
    ext x' y'; dsimp only [v₀]; ring
  have hh₀_eq : h₀ = fun x' y' ↦
      1 + 0 * x' + 0 * y' + (1 / 2) * 2 * x' ^ 2 + (1 / 2) * 2 * y' ^ 2 + 0 * (x' * y') := by
    ext x' y'; dsimp only [h₀]; ring
  have hzero : ∀ n : ℕ, ∀ x y t : ℝ,
      admU 1 1 D u₀ v₀ h₀ (n + 1) x y t = 0 ∧
      admV 1 1 D u₀ v₀ h₀ (n + 1) x y t = 0 ∧
      admH 1 1 D u₀ v₀ h₀ (n + 1) x y t = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x y t
      cases n with
      | zero =>
        refine ⟨?_, ?_, ?_⟩
        · rw [admU_succ]
          have hint : ∀ τ : ℝ,
              (-adomianPoly (fun j ↦ admU 1 1 D u₀ v₀ h₀ j x y τ)
                  (fun j ↦ partialX (fun x' y' ↦ admU 1 1 D u₀ v₀ h₀ j x' y' τ) x y) 0 -
                adomianPoly (fun j ↦ admV 1 1 D u₀ v₀ h₀ j x y τ)
                  (fun j ↦ partialY (fun x' y' ↦ admU 1 1 D u₀ v₀ h₀ j x' y' τ) x y) 0 -
                (1 / (1 : ℝ) ^ 2) * partialX (fun x' y' ↦ admH 1 1 D u₀ v₀ h₀ 0 x' y' τ) x y +
                1 * admV 1 1 D u₀ v₀ h₀ 0 x y τ) = 0 := by
            intro τ
            simp only [adomianPoly_zero, admU_zero, admV_zero, admH_zero]
            rw [hu₀_eq, hh₀_eq, partialX_affine, partialY_affine, partialX_quad]
            dsimp only [u₀, v₀]
            ring
          simp_rw [hint, intervalIntegral.integral_zero]
        · rw [admV_succ]
          have hint : ∀ τ : ℝ,
              (-adomianPoly (fun j ↦ admU 1 1 D u₀ v₀ h₀ j x y τ)
                  (fun j ↦ partialX (fun x' y' ↦ admV 1 1 D u₀ v₀ h₀ j x' y' τ) x y) 0 -
                adomianPoly (fun j ↦ admV 1 1 D u₀ v₀ h₀ j x y τ)
                  (fun j ↦ partialY (fun x' y' ↦ admV 1 1 D u₀ v₀ h₀ j x' y' τ) x y) 0 -
                (1 / (1 : ℝ) ^ 2) * partialY (fun x' y' ↦ admH 1 1 D u₀ v₀ h₀ 0 x' y' τ) x y -
                1 * admU 1 1 D u₀ v₀ h₀ 0 x y τ) = 0 := by
            intro τ
            simp only [adomianPoly_zero, admU_zero, admV_zero, admH_zero]
            rw [hv₀_eq, hh₀_eq, partialX_affine, partialY_affine, partialY_quad]
            dsimp only [u₀, v₀]
            ring
          simp_rw [hint, intervalIntegral.integral_zero]
        · rw [admH_succ]
          have hint : ∀ τ : ℝ,
              (-partialX (fun x' y' ↦
                  adomianPoly (fun j ↦ admU 1 1 D u₀ v₀ h₀ j x' y' τ)
                    (fun j ↦ admH 1 1 D u₀ v₀ h₀ j x' y' τ) 0) x y -
                partialY (fun x' y' ↦
                  adomianPoly (fun j ↦ admV 1 1 D u₀ v₀ h₀ j x' y' τ)
                    (fun j ↦ admH 1 1 D u₀ v₀ h₀ j x' y' τ) 0) x y -
                partialX (fun x' y' ↦ admU 1 1 D u₀ v₀ h₀ 0 x' y' τ * D x' y') x y -
                partialY (fun x' y' ↦ admV 1 1 D u₀ v₀ h₀ 0 x' y' τ * D x' y') x y) = 0 := by
            intro τ
            simp only [adomianPoly_zero, admU_zero, admV_zero, admH_zero]
            have h1 : (fun x' y' ↦ u₀ x' y' * h₀ x' y') = fun x' y' ↦
                (0 + 0 * x' + (-1) * y') *
                  (1 + 0 * x' + 0 * y' + (1 / 2) * 2 * x' ^ 2 +
                    (1 / 2) * 2 * y' ^ 2 + 0 * (x' * y')) := by
              ext x' y'; dsimp only [u₀, h₀]; ring
            have h2 : (fun x' y' ↦ v₀ x' y' * h₀ x' y') = fun x' y' ↦
                (0 + 1 * x' + 0 * y') *
                  (1 + 0 * x' + 0 * y' + (1 / 2) * 2 * x' ^ 2 +
                    (1 / 2) * 2 * y' ^ 2 + 0 * (x' * y')) := by
              ext x' y'; dsimp only [v₀, h₀]; ring
            have h3 : (fun x' y' ↦ u₀ x' y' * D x' y') = fun x' y' ↦
                (0 + 0 * x' + (-1) * y') *
                  (1 + 0 * x' + 0 * y' + (1 / 2) * (-2) * x' ^ 2 +
                    (1 / 2) * (-2) * y' ^ 2 + 0 * (x' * y')) := by
              ext x' y'; dsimp only [u₀, D]; rw [idealBottom_def]; ring
            have h4 : (fun x' y' ↦ v₀ x' y' * D x' y') = fun x' y' ↦
                (0 + 1 * x' + 0 * y') *
                  (1 + 0 * x' + 0 * y' + (1 / 2) * (-2) * x' ^ 2 +
                    (1 / 2) * (-2) * y' ^ 2 + 0 * (x' * y')) := by
              ext x' y'; dsimp only [v₀, D]; rw [idealBottom_def]; ring
            rw [h1, h2, h3, h4, partialX_affine_mul_quad, partialY_affine_mul_quad,
              partialX_affine_mul_quad, partialY_affine_mul_quad]
            ring
          simp_rw [hint, intervalIntegral.integral_zero]
      | succ m =>
        have h_le : ∀ j : ℕ, 1 ≤ j → j ≤ m + 1 → ∀ a b τ : ℝ,
            admU 1 1 D u₀ v₀ h₀ j a b τ = 0 ∧
            admV 1 1 D u₀ v₀ h₀ j a b τ = 0 ∧
            admH 1 1 D u₀ v₀ h₀ j a b τ = 0 := by
          intro j hj1 hj2 a b τ
          rcases j with _ | k
          · omega
          · exact ih k (by omega) a b τ
        have hUm : ∀ a b τ : ℝ, admU 1 1 D u₀ v₀ h₀ (m + 1) a b τ = 0 :=
          fun a b τ ↦ (h_le (m + 1) (by omega) le_rfl a b τ).1
        have hVm : ∀ a b τ : ℝ, admV 1 1 D u₀ v₀ h₀ (m + 1) a b τ = 0 :=
          fun a b τ ↦ (h_le (m + 1) (by omega) le_rfl a b τ).2.1
        have hHm : ∀ a b τ : ℝ, admH 1 1 D u₀ v₀ h₀ (m + 1) a b τ = 0 :=
          fun a b τ ↦ (h_le (m + 1) (by omega) le_rfl a b τ).2.2
        refine ⟨?_, ?_, ?_⟩
        · rw [admU_succ]
          have hint : ∀ τ : ℝ,
              (-adomianPoly (fun j ↦ admU 1 1 D u₀ v₀ h₀ j x y τ)
                  (fun j ↦ partialX (fun x' y' ↦ admU 1 1 D u₀ v₀ h₀ j x' y' τ) x y) (m + 1) -
                adomianPoly (fun j ↦ admV 1 1 D u₀ v₀ h₀ j x y τ)
                  (fun j ↦ partialY (fun x' y' ↦ admU 1 1 D u₀ v₀ h₀ j x' y' τ) x y) (m + 1) -
                (1 / (1 : ℝ) ^ 2) *
                  partialX (fun x' y' ↦ admH 1 1 D u₀ v₀ h₀ (m + 1) x' y' τ) x y +
                1 * admV 1 1 D u₀ v₀ h₀ (m + 1) x y τ) = 0 := by
            intro τ
            have hs1 : adomianPoly (fun j ↦ admU 1 1 D u₀ v₀ h₀ j x y τ)
                (fun j ↦ partialX (fun x' y' ↦ admU 1 1 D u₀ v₀ h₀ j x' y' τ) x y) (m + 1) = 0 := by
              rw [adomianPoly_def]
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              have hjle : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rcases Nat.eq_zero_or_pos j with rfl | hjpos
              · have heq : (fun x' y' ↦ admU 1 1 D u₀ v₀ h₀ (m + 1 - 0) x' y' τ) = fun _ _ ↦ 0 := by
                  ext x' y'; exact hUm x' y' τ
                rw [heq, partialX_const, mul_zero]
              · rw [(h_le j hjpos hjle x y τ).1, zero_mul]
            have hs2 : adomianPoly (fun j ↦ admV 1 1 D u₀ v₀ h₀ j x y τ)
                (fun j ↦ partialY (fun x' y' ↦ admU 1 1 D u₀ v₀ h₀ j x' y' τ) x y) (m + 1) = 0 := by
              rw [adomianPoly_def]
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              have hjle : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rcases Nat.eq_zero_or_pos j with rfl | hjpos
              · have heq : (fun x' y' ↦ admU 1 1 D u₀ v₀ h₀ (m + 1 - 0) x' y' τ) = fun _ _ ↦ 0 := by
                  ext x' y'; exact hUm x' y' τ
                rw [heq, partialY_const, mul_zero]
              · rw [(h_le j hjpos hjle x y τ).2.1, zero_mul]
            have hhx : partialX (fun x' y' ↦ admH 1 1 D u₀ v₀ h₀ (m + 1) x' y' τ) x y = 0 := by
              have heq : (fun x' y' ↦ admH 1 1 D u₀ v₀ h₀ (m + 1) x' y' τ) = fun _ _ ↦ 0 := by
                ext x' y'; exact hHm x' y' τ
              rw [heq, partialX_const]
            rw [hs1, hs2, hhx, hVm x y τ]
            ring
          simp_rw [hint, intervalIntegral.integral_zero]
        · rw [admV_succ]
          have hint : ∀ τ : ℝ,
              (-adomianPoly (fun j ↦ admU 1 1 D u₀ v₀ h₀ j x y τ)
                  (fun j ↦ partialX (fun x' y' ↦ admV 1 1 D u₀ v₀ h₀ j x' y' τ) x y) (m + 1) -
                adomianPoly (fun j ↦ admV 1 1 D u₀ v₀ h₀ j x y τ)
                  (fun j ↦ partialY (fun x' y' ↦ admV 1 1 D u₀ v₀ h₀ j x' y' τ) x y) (m + 1) -
                (1 / (1 : ℝ) ^ 2) *
                  partialY (fun x' y' ↦ admH 1 1 D u₀ v₀ h₀ (m + 1) x' y' τ) x y -
                1 * admU 1 1 D u₀ v₀ h₀ (m + 1) x y τ) = 0 := by
            intro τ
            have hs1 : adomianPoly (fun j ↦ admU 1 1 D u₀ v₀ h₀ j x y τ)
                (fun j ↦ partialX (fun x' y' ↦ admV 1 1 D u₀ v₀ h₀ j x' y' τ) x y) (m + 1) = 0 := by
              rw [adomianPoly_def]
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              have hjle : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rcases Nat.eq_zero_or_pos j with rfl | hjpos
              · have heq : (fun x' y' ↦ admV 1 1 D u₀ v₀ h₀ (m + 1 - 0) x' y' τ) = fun _ _ ↦ 0 := by
                  ext x' y'; exact hVm x' y' τ
                rw [heq, partialX_const, mul_zero]
              · rw [(h_le j hjpos hjle x y τ).1, zero_mul]
            have hs2 : adomianPoly (fun j ↦ admV 1 1 D u₀ v₀ h₀ j x y τ)
                (fun j ↦ partialY (fun x' y' ↦ admV 1 1 D u₀ v₀ h₀ j x' y' τ) x y) (m + 1) = 0 := by
              rw [adomianPoly_def]
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              have hjle : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rcases Nat.eq_zero_or_pos j with rfl | hjpos
              · have heq : (fun x' y' ↦ admV 1 1 D u₀ v₀ h₀ (m + 1 - 0) x' y' τ) = fun _ _ ↦ 0 := by
                  ext x' y'; exact hVm x' y' τ
                rw [heq, partialY_const, mul_zero]
              · rw [(h_le j hjpos hjle x y τ).2.1, zero_mul]
            have hhy : partialY (fun x' y' ↦ admH 1 1 D u₀ v₀ h₀ (m + 1) x' y' τ) x y = 0 := by
              have heq : (fun x' y' ↦ admH 1 1 D u₀ v₀ h₀ (m + 1) x' y' τ) = fun _ _ ↦ 0 := by
                ext x' y'; exact hHm x' y' τ
              rw [heq, partialY_const]
            rw [hs1, hs2, hhy, hUm x y τ]
            ring
          simp_rw [hint, intervalIntegral.integral_zero]
        · rw [admH_succ]
          have hint : ∀ τ : ℝ,
              (-partialX (fun x' y' ↦
                  adomianPoly (fun j ↦ admU 1 1 D u₀ v₀ h₀ j x' y' τ)
                    (fun j ↦ admH 1 1 D u₀ v₀ h₀ j x' y' τ) (m + 1)) x y -
                partialY (fun x' y' ↦
                  adomianPoly (fun j ↦ admV 1 1 D u₀ v₀ h₀ j x' y' τ)
                    (fun j ↦ admH 1 1 D u₀ v₀ h₀ j x' y' τ) (m + 1)) x y -
                partialX (fun x' y' ↦ admU 1 1 D u₀ v₀ h₀ (m + 1) x' y' τ * D x' y') x y -
                partialY (fun x' y' ↦ admV 1 1 D u₀ v₀ h₀ (m + 1) x' y' τ * D x' y') x y) = 0 := by
            intro τ
            have hp1 : (fun x' y' ↦ adomianPoly (fun j ↦ admU 1 1 D u₀ v₀ h₀ j x' y' τ)
                (fun j ↦ admH 1 1 D u₀ v₀ h₀ j x' y' τ) (m + 1)) = fun _ _ ↦ 0 := by
              ext x' y'; rw [adomianPoly_def]
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              have hjle : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rcases Nat.eq_zero_or_pos j with rfl | hjpos
              · rw [Nat.sub_zero, hHm x' y' τ, mul_zero]
              · rw [(h_le j hjpos hjle x' y' τ).1, zero_mul]
            have hp2 : (fun x' y' ↦ adomianPoly (fun j ↦ admV 1 1 D u₀ v₀ h₀ j x' y' τ)
                (fun j ↦ admH 1 1 D u₀ v₀ h₀ j x' y' τ) (m + 1)) = fun _ _ ↦ 0 := by
              ext x' y'; rw [adomianPoly_def]
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              have hjle : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rcases Nat.eq_zero_or_pos j with rfl | hjpos
              · rw [Nat.sub_zero, hHm x' y' τ, mul_zero]
              · rw [(h_le j hjpos hjle x' y' τ).2.1, zero_mul]
            have huD : (fun x' y' ↦ admU 1 1 D u₀ v₀ h₀ (m + 1) x' y' τ * D x' y') =
                fun _ _ ↦ 0 := by
              ext x' y'; rw [hUm x' y' τ, zero_mul]
            have hvD : (fun x' y' ↦ admV 1 1 D u₀ v₀ h₀ (m + 1) x' y' τ * D x' y') =
                fun _ _ ↦ 0 := by
              ext x' y'; rw [hVm x' y' τ, zero_mul]
            rw [hp1, hp2, huD, hvD, partialX_const, partialY_const]
            ring
          simp_rw [hint, intervalIntegral.integral_zero]
  refine ⟨Set.univ, 1, 1, 1, 1, 1, u₀, v₀, h₀, u, v, h,
    ⟨0, trivial⟩, one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero,
    ⟨0, 0, 0, 1, by simp [u₀]⟩, ⟨0, 0, 1, 0, by simp [v₀]⟩, ⟨0, 0, 1, 0, by norm_num [h₀]⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [u₀]; fun_prop
  · dsimp only [v₀]; fun_prop
  · dsimp only [h₀]; fun_prop
  · intro x y
    rw [hu₀_eq, hv₀_eq, hh₀_eq]
    exact ⟨partialX2_affine _ _ _ x y, partialX2_affine _ _ _ x y, partialX3_quad _ _ _ _ _ _ x y⟩
  · intro x y
    rw [hu₀_eq, hv₀_eq, hh₀_eq]
    exact ⟨partialY2_affine _ _ _ x y, partialY2_affine _ _ _ x y, partialY3_quad _ _ _ _ _ _ x y⟩
  · intro x y
    rw [hu₀_eq, hv₀_eq, hh₀_eq]
    exact ⟨partialXY_affine _ _ _ x y, partialXY_affine _ _ _ x y,
      partialX2Y_quad _ _ _ _ _ _ x y, partialXY2_quad _ _ _ _ _ _ x y⟩
  · rw [isADMDecompositionOn_iff]
    intro x y t _
    have hU_nz : ∀ n ≠ 0, admU 1 1 D u₀ v₀ h₀ n x y t = 0 := fun n hn ↦
      match n with | 0 => absurd rfl hn | k + 1 => (hzero k x y t).1
    have hV_nz : ∀ n ≠ 0, admV 1 1 D u₀ v₀ h₀ n x y t = 0 := fun n hn ↦
      match n with | 0 => absurd rfl hn | k + 1 => (hzero k x y t).2.1
    have hH_nz : ∀ n ≠ 0, admH 1 1 D u₀ v₀ h₀ n x y t = 0 := fun n hn ↦
      match n with | 0 => absurd rfl hn | k + 1 => (hzero k x y t).2.2
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun n hn ↦ hU_nz n (by simpa using hn),
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ hV_nz n (by simpa using hn),
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ hH_nz n (by simpa using hn),
      ?_, ?_, ?_⟩
    · rw [tsum_eq_single 0 hU_nz, admU_zero]
    · rw [tsum_eq_single 0 hV_nz, admV_zero]
    · rw [tsum_eq_single 0 hH_nz, admH_zero]
  · rw [isSWESolution_iff]
    intro x y t
    have hu_slice : (fun x' y' ↦ u x' y' t) = fun x' y' ↦ 0 + 0 * x' + (-1) * y' := by
      ext x' y'; dsimp only [u]; ring
    have hv_slice : (fun x' y' ↦ v x' y' t) = fun x' y' ↦ 0 + 1 * x' + 0 * y' := by
      ext x' y'; dsimp only [v]; ring
    have hh_slice : (fun x' y' ↦ h x' y' t) = fun x' y' ↦
        1 + 0 * x' + 0 * y' + (1 / 2) * 2 * x' ^ 2 + (1 / 2) * 2 * y' ^ 2 + 0 * (x' * y') := by
      ext x' y'; dsimp only [h]; ring
    have hpx : partialX (fun x' y' ↦ u x' y' t * (h x' y' t + D x' y')) x y = 0 := by
      have heq : (fun x' y' ↦ u x' y' t * (h x' y' t + D x' y')) = fun _ y' ↦ -2 * y' := by
        ext x' y'; dsimp only [u, h, D]; rw [idealBottom_def]; ring
      rw [heq, partialX_def]; simp
    have hpy : partialY (fun x' y' ↦ v x' y' t * (h x' y' t + D x' y')) x y = 0 := by
      have heq : (fun x' y' ↦ v x' y' t * (h x' y' t + D x' y')) = fun x' _ ↦ 2 * x' := by
        ext x' y'; dsimp only [v, h, D]; rw [idealBottom_def]; ring
      rw [heq, partialY_def]; simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hasSWEDerivsAt_iff]
      refine ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
        differentiableAt_const _, differentiableAt_id.neg, differentiableAt_id,
        differentiableAt_const _, ?_, ?_, ?_, ?_⟩
      · dsimp only [h]; fun_prop
      · dsimp only [h]; fun_prop
      · simp only [u, h, idealBottom_def]; fun_prop
      · simp only [v, h, idealBottom_def]; fun_prop
    · rw [partialT_def, deriv_const, hu_slice, hh_slice, partialX_affine, partialY_affine,
        partialX_quad]
      dsimp only [u, v]; ring
    · rw [partialT_def, deriv_const, hv_slice, hh_slice, partialX_affine, partialY_affine,
        partialY_quad]
      dsimp only [u, v]; ring
    · rw [partialT_def, deriv_const, hpx, hpy]; ring
  · rw [satisfiesSWEInitial_iff]
    intro x y; exact ⟨rfl, rfl, rfl⟩

/-! ### Relative Integral Squared Error Residual Identities (Section 4) -/

/-- Nonnegativity of the governing-equation squared residual `e_c(N; x, y, t)`. -/
lemma convResidualSq_nonneg (F f_bar : ℝ) (D : ℝ → ℝ → ℝ)
    (uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ) (N : ℕ) (x y t : ℝ) :
    0 ≤ convResidualSq F f_bar D uSeq vSeq hSeq N x y t := by
  rw [convResidualSq_def]
  positivity

/-- Nonnegativity of the exact-solution squared residual `e_{ex}(N; x, y, t)`. -/
lemma exactResidualSq_nonneg (uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ) (N : ℕ)
    (u v h : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    0 ≤ exactResidualSq uSeq vSeq hSeq N u v h x y t := by
  rw [exactResidualSq_def]
  positivity

/-- Nonnegativity of the ADM-numerical squared discrepancy `\hat{e}(N; x, y, t)`. -/
lemma numADMResidualSq_nonneg (uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ) (N : ℕ)
    (uHat vHat hHat : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    0 ≤ numADMResidualSq uSeq vSeq hSeq N uHat vHat hHat x y t := by
  rw [numADMResidualSq_def]
  positivity

/-- Nonnegativity of the exact-numerical squared discrepancy `\hat{e}_{ex}(x, y, t)`. -/
lemma numExactResidualSq_nonneg (u v h uHat vHat hHat : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    0 ≤ numExactResidualSq u v h uHat vHat hHat x y t := by
  rw [numExactResidualSq_def]
  positivity

/-- If the `N`-th ADM partial sum `(S_N(u), S_N(v), S_N(h))` equals an exact shallow-water
solution `(u, v, h)`, then both the governing-equation squared residual `e_c(N; x, y, t)` and the
relative integral squared error `E_c(N)` vanish. -/
theorem convResidualSq_eq_zero_of_isSWESolution (F f_bar Lx Ly T : ℝ) (D : ℝ → ℝ → ℝ)
    (uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ) (N : ℕ) (u v h : ℝ → ℝ → ℝ → ℝ)
    (hsol : IsSWESolution F f_bar D u v h)
    (hu : admPartialSum uSeq N = u) (hv : admPartialSum vSeq N = v)
    (hh : admPartialSum hSeq N = h) :
    (∀ x y t : ℝ, convResidualSq F f_bar D uSeq vSeq hSeq N x y t = 0) ∧
      relIntegralSqError Lx Ly T (convResidualSq F f_bar D uSeq vSeq hSeq N) u v h = 0 := by
  rw [isSWESolution_iff] at hsol
  have hpt : ∀ x y t : ℝ, convResidualSq F f_bar D uSeq vSeq hSeq N x y t = 0 := by
    intro x y t
    rw [convResidualSq_def, hu, hv, hh]
    obtain ⟨_, h1, h2, h3⟩ := hsol x y t
    rw [h1, h2, h3]
    ring
  refine ⟨hpt, ?_⟩
  rw [relIntegralSqError_def]
  simp [hpt]

/-- If the `N`-th ADM partial sum `(S_N(u), S_N(v), S_N(h))` equals `(u, v, h)`, then both the
exact-solution squared residual `e_{ex}(N; x, y, t)` and the relative integral squared error
`E_{ex}(N)` vanish. -/
theorem exactResidualSq_eq_zero (Lx Ly T : ℝ)
    (uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ) (N : ℕ) (u v h : ℝ → ℝ → ℝ → ℝ)
    (hu : admPartialSum uSeq N = u) (hv : admPartialSum vSeq N = v)
    (hh : admPartialSum hSeq N = h) :
    (∀ x y t : ℝ, exactResidualSq uSeq vSeq hSeq N u v h x y t = 0) ∧
      relIntegralSqError Lx Ly T (exactResidualSq uSeq vSeq hSeq N u v h) u v h = 0 := by
  have hpt : ∀ x y t : ℝ, exactResidualSq uSeq vSeq hSeq N u v h x y t = 0 := by
    intro x y t
    rw [exactResidualSq_def, hu, hv, hh]
    ring
  refine ⟨hpt, ?_⟩
  rw [relIntegralSqError_def]
  simp [hpt]

end Papers.arxiv_2301_02957
