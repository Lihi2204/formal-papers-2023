module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Wang, Huishuai Zhang, Zhi-Ming Ma,
   Wei Chen, "Convergence of AdaGrad for Non-convex Objectives: Simple Proofs and Relaxed
   Assumptions", arXiv:2305.18471 (v2), https://arxiv.org/abs/2305.18471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18471.DivergenceSpline

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Certified Degree-`(3, 3)` Polynomial Arithmetic and Pure-`Nat` Centered Forms

Provides exact rational bounds on `Real.log (29 / 11)`, exact integer and pure-`Nat`
degree-`(3, 3)` polynomial representations (`Row4`, `Poly33`, `Row4N`, `Poly33N`), exact
dyadic centered-form shifting (`shiftPoly33N`, `leafBoundsN`), and signed-`Nat` (`Bool × ℕ`)
interval arithmetic with full real-valued soundness proofs.
-/

public section

namespace Papers.arxiv_2305_18471

open scoped BigOperators

/-! ## Section 1: Exact Rational Bounds for `Real.log (29 / 11)` -/

/-- Exact rational enclosure `|Real.log (29 / 11) - 9694006 / 10000000| ≤ 10⁻⁶`. -/
theorem abs_log_29_div_11_sub_le :
    |Real.log (29 / 11 : ℝ) - (9694006 / 10000000 : ℝ)| ≤ (1 / 1000000 : ℝ) := by
  let x : ℝ := 9 / 20
  have hx1 : |x| < 1 := by simp only [x]; norm_num
  have hnx1 : |-x| < 1 := by simp only [abs_neg, x]; norm_num
  have hpos := Real.abs_log_sub_add_sum_range_le hx1 20
  have hneg := Real.abs_log_sub_add_sum_range_le hnx1 20
  have hlog : Real.log (29 / 11 : ℝ) = Real.log (1 - (-x)) - Real.log (1 - x) := by
    rw [← Real.log_div (by norm_num [x]) (by norm_num [x])]
    congr 1; simp only [x]; norm_num
  let Sp : ℝ := ∑ i ∈ Finset.range 20, x ^ (i + 1) / ((i : ℝ) + 1)
  let Sm : ℝ := ∑ i ∈ Finset.range 20, (-x) ^ (i + 1) / ((i : ℝ) + 1)
  have hsum_val : Sp - Sm =
      ∑ i ∈ Finset.range 20,
        ((9 / 20 : ℝ) ^ (i + 1) - (-9 / 20 : ℝ) ^ (i + 1)) / ((i : ℝ) + 1) := by
    simp only [Sp, Sm, x, ← Finset.sum_sub_distrib, ← sub_div]; ring_nf
  have hS_num : |Sp - Sm - (9694006 / 10000000 : ℝ)| ≤ (1 / 10000000 : ℝ) := by
    rw [hsum_val]
    norm_num [Finset.sum_range_succ]
  have hrem_pos : |x| ^ 21 / (1 - |x|) ≤ (1 / 1000000 : ℝ) / 4 := by
    simp only [x]; norm_num
  have hrem_neg : |-x| ^ 21 / (1 - |-x|) ≤ (1 / 1000000 : ℝ) / 4 := by
    simp only [abs_neg, x]; norm_num
  have htri1 : |(Sp + Real.log (1 - x)) - (Sm + Real.log (1 - (-x)))| ≤
      |Sp + Real.log (1 - x)| + |Sm + Real.log (1 - (-x))| :=
    abs_sub _ _
  have hcomb : |Real.log (29 / 11 : ℝ) - (Sp - Sm)| ≤
      |Sp + Real.log (1 - x)| + |Sm + Real.log (1 - (-x))| := by
    have heq : Real.log (29 / 11 : ℝ) - (Sp - Sm) =
        -((Sp + Real.log (1 - x)) - (Sm + Real.log (1 - (-x)))) := by
      rw [hlog]; ring
    rw [heq, abs_neg]
    exact htri1
  calc |Real.log (29 / 11 : ℝ) - (9694006 / 10000000 : ℝ)|
      = |(Real.log (29 / 11 : ℝ) - (Sp - Sm)) + (Sp - Sm - (9694006 / 10000000 : ℝ))| := by
        ring_nf
    _ ≤ |Real.log (29 / 11 : ℝ) - (Sp - Sm)| + |Sp - Sm - (9694006 / 10000000 : ℝ)| :=
        abs_add_le _ _
    _ ≤ (|Sp + Real.log (1 - x)| + |Sm + Real.log (1 - (-x))|) + (1 / 10000000 : ℝ) := by
        gcongr
    _ ≤ ((1 / 1000000 : ℝ) / 4 + (1 / 1000000 : ℝ) / 4) + (1 / 10000000 : ℝ) := by
        linarith [hpos, hneg]
    _ ≤ (1 / 1000000 : ℝ) := by norm_num

/-! ## Section 2: Exact Integer `Row4`, `Poly33`, and Centered-Form Bounds -/

/-- Exact integer cubic polynomial coefficients `c0 + c1*x + c2*x^2 + c3*x^3`. -/
structure Row4 where
  /-- Constant coefficient. -/
  c0 : ℤ
  /-- Linear coefficient. -/
  c1 : ℤ
  /-- Quadratic coefficient. -/
  c2 : ℤ
  /-- Cubic coefficient. -/
  c3 : ℤ
  deriving Repr, DecidableEq

/-- Exact integer bicubic polynomial coefficients `∑_{i,j ≤ 3} c_{i,j} x^i y^j`. -/
structure Poly33 where
  /-- Degree-0 row in `x`. -/
  r0 : Row4
  /-- Degree-1 row in `x`. -/
  r1 : Row4
  /-- Degree-2 row in `x`. -/
  r2 : Row4
  /-- Degree-3 row in `x`. -/
  r3 : Row4
  deriving Repr, DecidableEq

/-- Evaluate an integer cubic `Row4` at `x : ℝ`. -/
@[expose] def evalRow4 (r : Row4) (x : ℝ) : ℝ :=
  (r.c0 : ℝ) + (r.c1 : ℝ) * x + (r.c2 : ℝ) * x ^ 2 + (r.c3 : ℝ) * x ^ 3

/-- Evaluate a bicubic `Poly33` at `(x, y)`. -/
@[expose] def evalPoly33 (p : Poly33) (x y : ℝ) : ℝ :=
  evalRow4 p.r0 y + evalRow4 p.r1 y * x + evalRow4 p.r2 y * x ^ 2 + evalRow4 p.r3 y * x ^ 3

/-- Pointwise sum of two `Row4` polynomials. -/
@[expose] def row4Add (a b : Row4) : Row4 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩

/-- Integer scalar multiple of a `Row4` polynomial. -/
@[expose] def row4Smul (k : ℤ) (a : Row4) : Row4 :=
  ⟨k * a.c0, k * a.c1, k * a.c2, k * a.c3⟩

/-- Zero bicubic polynomial. -/
@[expose] def poly33Zero : Poly33 :=
  ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩

/-- Pointwise sum of two `Poly33` polynomials. -/
@[expose] def poly33Add (a b : Poly33) : Poly33 :=
  ⟨row4Add a.r0 b.r0, row4Add a.r1 b.r1, row4Add a.r2 b.r2, row4Add a.r3 b.r3⟩

/-- Scaled tensor product `k * rx(x) * ry(y)` as a `Poly33`. -/
@[expose] def poly33Tensor (k : ℤ) (rx ry : Row4) : Poly33 :=
  ⟨row4Smul (k * rx.c0) ry, row4Smul (k * rx.c1) ry,
   row4Smul (k * rx.c2) ry, row4Smul (k * rx.c3) ry⟩

theorem evalRow4_add (a b : Row4) (x : ℝ) :
    evalRow4 (row4Add a b) x = evalRow4 a x + evalRow4 b x := by
  simp only [evalRow4, row4Add, Int.cast_add]; ring

theorem evalRow4_smul (k : ℤ) (a : Row4) (x : ℝ) :
    evalRow4 (row4Smul k a) x = (k : ℝ) * evalRow4 a x := by
  simp only [evalRow4, row4Smul, Int.cast_mul]; ring

theorem evalPoly33_zero (x y : ℝ) : evalPoly33 poly33Zero x y = 0 := by
  simp only [evalPoly33, poly33Zero, evalRow4, Int.cast_zero]; ring

theorem evalPoly33_add (a b : Poly33) (x y : ℝ) :
    evalPoly33 (poly33Add a b) x y = evalPoly33 a x y + evalPoly33 b x y := by
  simp only [evalPoly33, poly33Add, evalRow4_add]; ring

theorem evalPoly33_tensor (k : ℤ) (rx ry : Row4) (x y : ℝ) :
    evalPoly33 (poly33Tensor k rx ry) x y = (k : ℝ) * evalRow4 rx x * evalRow4 ry y := by
  simp only [evalPoly33, poly33Tensor, evalRow4_smul]
  simp only [evalRow4, Int.cast_mul]; ring

/-- Centered dyadic shift: `evalRow4 (shiftRow4 r xc K) u = K^3 * evalRow4 r ((xc + u) / K)`. -/
@[expose] def shiftRow4 (r : Row4) (xc K : ℤ) : Row4 :=
  { c0 := r.c0 * K * K * K + xc * (r.c1 * K * K + xc * (r.c2 * K + xc * r.c3))
    c1 := r.c1 * K * K + xc * (2 * r.c2 * K + 3 * xc * r.c3)
    c2 := r.c2 * K + 3 * xc * r.c3
    c3 := r.c3 }

theorem evalRow4_shiftRow4 (r : Row4) (xc : ℤ) {K : ℤ} (hK : (K : ℝ) ≠ 0) (u : ℝ) :
    evalRow4 (shiftRow4 r xc K) u =
      (K : ℝ) ^ 3 * evalRow4 r (((xc : ℝ) + u) / (K : ℝ)) := by
  simp only [evalRow4, shiftRow4, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  field_simp [hK]; ring

/-- Centered dyadic shift of `Poly33` along the `y` variable. -/
@[expose] def shiftPoly33Y (p : Poly33) (yc K : ℤ) : Poly33 :=
  ⟨shiftRow4 p.r0 yc K, shiftRow4 p.r1 yc K, shiftRow4 p.r2 yc K, shiftRow4 p.r3 yc K⟩

/-- Centered dyadic shift of `Poly33` along the `x` variable. -/
@[expose] def shiftPoly33X (p : Poly33) (xc K : ℤ) : Poly33 :=
  let b0 := shiftRow4 ⟨p.r0.c0, p.r1.c0, p.r2.c0, p.r3.c0⟩ xc K
  let b1 := shiftRow4 ⟨p.r0.c1, p.r1.c1, p.r2.c1, p.r3.c1⟩ xc K
  let b2 := shiftRow4 ⟨p.r0.c2, p.r1.c2, p.r2.c2, p.r3.c2⟩ xc K
  let b3 := shiftRow4 ⟨p.r0.c3, p.r1.c3, p.r2.c3, p.r3.c3⟩ xc K
  ⟨⟨b0.c0, b1.c0, b2.c0, b3.c0⟩,
   ⟨b0.c1, b1.c1, b2.c1, b3.c1⟩,
   ⟨b0.c2, b1.c2, b2.c2, b3.c2⟩,
   ⟨b0.c3, b1.c3, b2.c3, b3.c3⟩⟩

/-- Centered dyadic 2D shift of `Poly33` around `(xc / K, yc / K)`. -/
@[expose] def shiftPoly33 (p : Poly33) (xc yc K : ℤ) : Poly33 :=
  shiftPoly33Y (shiftPoly33X p xc K) yc K

theorem evalPoly33_shiftPoly33Y (p : Poly33) (yc : ℤ) {K : ℤ} (hK : (K : ℝ) ≠ 0) (x v : ℝ) :
    evalPoly33 (shiftPoly33Y p yc K) x v =
      (K : ℝ) ^ 3 * evalPoly33 p x (((yc : ℝ) + v) / (K : ℝ)) := by
  simp only [evalPoly33, shiftPoly33Y, evalRow4_shiftRow4 _ _ hK]; ring

theorem evalPoly33_shiftPoly33X (p : Poly33) (xc : ℤ) {K : ℤ} (hK : (K : ℝ) ≠ 0) (u y : ℝ) :
    evalPoly33 (shiftPoly33X p xc K) u y =
      (K : ℝ) ^ 3 * evalPoly33 p (((xc : ℝ) + u) / (K : ℝ)) y := by
  have hdecomp : ∀ (q : Poly33) (x : ℝ),
      evalPoly33 q x y =
        evalRow4 ⟨q.r0.c0, q.r1.c0, q.r2.c0, q.r3.c0⟩ x +
        evalRow4 ⟨q.r0.c1, q.r1.c1, q.r2.c1, q.r3.c1⟩ x * y +
        evalRow4 ⟨q.r0.c2, q.r1.c2, q.r2.c2, q.r3.c2⟩ x * y ^ 2 +
        evalRow4 ⟨q.r0.c3, q.r1.c3, q.r2.c3, q.r3.c3⟩ x * y ^ 3 := by
    intro q x; simp only [evalPoly33, evalRow4]; ring
  rw [hdecomp (shiftPoly33X p xc K) u, hdecomp p (((xc : ℝ) + u) / (K : ℝ))]
  have e0 := evalRow4_shiftRow4 ⟨p.r0.c0, p.r1.c0, p.r2.c0, p.r3.c0⟩ xc hK u
  have e1 := evalRow4_shiftRow4 ⟨p.r0.c1, p.r1.c1, p.r2.c1, p.r3.c1⟩ xc hK u
  have e2 := evalRow4_shiftRow4 ⟨p.r0.c2, p.r1.c2, p.r2.c2, p.r3.c2⟩ xc hK u
  have e3 := evalRow4_shiftRow4 ⟨p.r0.c3, p.r1.c3, p.r2.c3, p.r3.c3⟩ xc hK u
  dsimp only [shiftPoly33X] at *
  rw [e0, e1, e2, e3]; ring

theorem evalPoly33_shiftPoly33 (p : Poly33) (xc yc : ℤ) {K : ℤ} (hK : (K : ℝ) ≠ 0) (u v : ℝ) :
    evalPoly33 (shiftPoly33 p xc yc K) u v =
      (K : ℝ) ^ 6 * evalPoly33 p (((xc : ℝ) + u) / (K : ℝ)) (((yc : ℝ) + v) / (K : ℝ)) := by
  dsimp only [shiftPoly33]
  rw [evalPoly33_shiftPoly33Y _ yc hK u v, evalPoly33_shiftPoly33X p xc hK]; ring

/-- `ℓ₁` norm of a `Row4` coefficient vector. -/
@[expose] def row4AbsSum (r : Row4) : ℤ :=
  |r.c0| + |r.c1| + |r.c2| + |r.c3|

/-- Centered-form oscillation radius `∑_{(i,j) ≠ (0,0)} |c_{i,j}|` of a `Poly33`. -/
@[expose] def poly33Rad (p : Poly33) : ℤ :=
  row4AbsSum p.r0 + row4AbsSum p.r1 + row4AbsSum p.r2 + row4AbsSum p.r3 - |p.r0.c0|

theorem abs_evalPoly33_sub_le (p : Poly33) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |evalPoly33 p u v - (p.r0.c0 : ℝ)| ≤ (poly33Rad p : ℝ) := by
  have hpow_le : ∀ (z : ℝ) (k : ℕ), |z| ≤ 1 → |z ^ k| ≤ 1 := by
    intro z k hz; rw [abs_pow]; exact pow_le_one₀ (abs_nonneg z) hz
  have hterm : ∀ (c : ℤ) (i j : ℕ), |(c : ℝ) * u ^ i * v ^ j| ≤ |(c : ℝ)| := by
    intro c i j
    rw [abs_mul, abs_mul]
    calc |(c : ℝ)| * |u ^ i| * |v ^ j|
        ≤ |(c : ℝ)| * 1 * 1 := by
          gcongr
          · exact hpow_le u i hu
          · exact hpow_le v j hv
      _ = |(c : ℝ)| := by ring
  have hrow : ∀ (r : Row4) (i : ℕ),
      |evalRow4 r v * u ^ i| ≤ (row4AbsSum r : ℝ) := by
    intro r i
    have hid : evalRow4 r v * u ^ i =
        (r.c0 : ℝ) * u ^ i * v ^ 0 + (r.c1 : ℝ) * u ^ i * v ^ 1 +
        (r.c2 : ℝ) * u ^ i * v ^ 2 + (r.c3 : ℝ) * u ^ i * v ^ 3 := by
      simp only [evalRow4, pow_zero, pow_one]; ring
    rw [hid]
    have h1 := abs_add_le ((r.c0 : ℝ) * u ^ i * v ^ 0 + (r.c1 : ℝ) * u ^ i * v ^ 1 +
      (r.c2 : ℝ) * u ^ i * v ^ 2) ((r.c3 : ℝ) * u ^ i * v ^ 3)
    have h2 := abs_add_le ((r.c0 : ℝ) * u ^ i * v ^ 0 + (r.c1 : ℝ) * u ^ i * v ^ 1)
      ((r.c2 : ℝ) * u ^ i * v ^ 2)
    have h3 := abs_add_le ((r.c0 : ℝ) * u ^ i * v ^ 0) ((r.c1 : ℝ) * u ^ i * v ^ 1)
    have hc := hterm r.c0 i 0
    have hd := hterm r.c1 i 1
    have he := hterm r.c2 i 2
    have hf := hterm r.c3 i 3
    simp only [row4AbsSum, Int.cast_add, Int.cast_abs]
    linarith
  have hr0 : |evalRow4 p.r0 v - (p.r0.c0 : ℝ)| ≤ (row4AbsSum p.r0 - |p.r0.c0| : ℤ) := by
    have hid : evalRow4 p.r0 v - (p.r0.c0 : ℝ) =
        (p.r0.c1 : ℝ) * u ^ 0 * v ^ 1 + (p.r0.c2 : ℝ) * u ^ 0 * v ^ 2 +
        (p.r0.c3 : ℝ) * u ^ 0 * v ^ 3 := by
      simp only [evalRow4, pow_zero, pow_one]; ring
    rw [hid]
    have h1 := abs_add_le ((p.r0.c1 : ℝ) * u ^ 0 * v ^ 1 + (p.r0.c2 : ℝ) * u ^ 0 * v ^ 2)
      ((p.r0.c3 : ℝ) * u ^ 0 * v ^ 3)
    have h2 := abs_add_le ((p.r0.c1 : ℝ) * u ^ 0 * v ^ 1) ((p.r0.c2 : ℝ) * u ^ 0 * v ^ 2)
    have hd := hterm p.r0.c1 0 1
    have he := hterm p.r0.c2 0 2
    have hf := hterm p.r0.c3 0 3
    simp only [row4AbsSum, Int.cast_sub, Int.cast_add, Int.cast_abs]
    linarith
  have hmain : evalPoly33 p u v - (p.r0.c0 : ℝ) =
      (evalRow4 p.r0 v - (p.r0.c0 : ℝ)) + evalRow4 p.r1 v * u ^ 1 +
      evalRow4 p.r2 v * u ^ 2 + evalRow4 p.r3 v * u ^ 3 := by
    simp only [evalPoly33, pow_one]; ring
  rw [hmain]
  have a1 := abs_add_le ((evalRow4 p.r0 v - (p.r0.c0 : ℝ)) + evalRow4 p.r1 v * u ^ 1 +
    evalRow4 p.r2 v * u ^ 2) (evalRow4 p.r3 v * u ^ 3)
  have a2 := abs_add_le ((evalRow4 p.r0 v - (p.r0.c0 : ℝ)) + evalRow4 p.r1 v * u ^ 1)
    (evalRow4 p.r2 v * u ^ 2)
  have a3 := abs_add_le (evalRow4 p.r0 v - (p.r0.c0 : ℝ)) (evalRow4 p.r1 v * u ^ 1)
  have b1 := hrow p.r1 1
  have b2 := hrow p.r2 2
  have b3 := hrow p.r3 3
  simp only [poly33Rad, Int.cast_sub, Int.cast_add, Int.cast_abs] at hr0 ⊢
  linarith

/-! ## Section 3: Cubic B-Spline Polynomials -/

/-- Scaled (`6 * b3`) cubic B-spline polynomial pieces on `[0, 1]`. -/
@[expose] def b3Poly : Fin 4 → Row4
  | 0 => ⟨1, -3, 3, -1⟩
  | 1 => ⟨4, 0, -6, 3⟩
  | 2 => ⟨1, 3, 3, -3⟩
  | 3 => ⟨0, 0, 0, 1⟩

/-- Scaled (`6 * b3d`) cubic B-spline first-derivative pieces on `[0, 1]`. -/
@[expose] def b3dPoly : Fin 4 → Row4
  | 0 => ⟨-3, 6, -3, 0⟩
  | 1 => ⟨0, -12, 9, 0⟩
  | 2 => ⟨3, 6, -9, 0⟩
  | 3 => ⟨0, 0, 3, 0⟩

/-- Scaled (`6 * b3dd`) cubic B-spline second-derivative pieces on `[0, 1]`. -/
@[expose] def b3ddPoly : Fin 4 → Row4
  | 0 => ⟨6, -6, 0, 0⟩
  | 1 => ⟨-12, 18, 0, 0⟩
  | 2 => ⟨6, -18, 0, 0⟩
  | 3 => ⟨0, 6, 0, 0⟩

theorem evalRow4_b3Poly {ξ : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) (p : Fin 4) :
    6 * b3 (ξ + 1 - (p.1 : ℝ)) = evalRow4 (b3Poly p) ξ := by
  obtain ⟨hp1, h0', hm1, hm2⟩ := b3_pieces_of_mem_Icc h0 h1
  fin_cases p
  · change 6 * b3 (ξ + 1 - ((0 : ℕ) : ℝ)) = evalRow4 (b3Poly 0) ξ
    rw [Nat.cast_zero, sub_zero, hp1]; dsimp [b3Poly, evalRow4]; ring
  · change 6 * b3 (ξ + 1 - ((1 : ℕ) : ℝ)) = evalRow4 (b3Poly 1) ξ
    rw [Nat.cast_one, add_sub_cancel_right, h0']; dsimp [b3Poly, evalRow4]; ring
  · change 6 * b3 (ξ + 1 - ((2 : ℕ) : ℝ)) = evalRow4 (b3Poly 2) ξ
    rw [Nat.cast_ofNat, show ξ + 1 - 2 = ξ - 1 by ring, hm1]; dsimp [b3Poly, evalRow4]; ring
  · change 6 * b3 (ξ + 1 - ((3 : ℕ) : ℝ)) = evalRow4 (b3Poly 3) ξ
    rw [Nat.cast_ofNat, show ξ + 1 - 3 = ξ - 2 by ring, hm2]; dsimp [b3Poly, evalRow4]; ring

theorem evalRow4_b3dPoly {ξ : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) (p : Fin 4) :
    6 * b3d (ξ + 1 - (p.1 : ℝ)) = evalRow4 (b3dPoly p) ξ := by
  obtain ⟨hp1, h0', hm1, hm2⟩ := b3d_pieces_of_mem_Icc h0 h1
  fin_cases p
  · change 6 * b3d (ξ + 1 - ((0 : ℕ) : ℝ)) = evalRow4 (b3dPoly 0) ξ
    rw [Nat.cast_zero, sub_zero, hp1]; dsimp [b3dPoly, evalRow4]; ring
  · change 6 * b3d (ξ + 1 - ((1 : ℕ) : ℝ)) = evalRow4 (b3dPoly 1) ξ
    rw [Nat.cast_one, add_sub_cancel_right, h0']; dsimp [b3dPoly, evalRow4]; ring
  · change 6 * b3d (ξ + 1 - ((2 : ℕ) : ℝ)) = evalRow4 (b3dPoly 2) ξ
    rw [Nat.cast_ofNat, show ξ + 1 - 2 = ξ - 1 by ring, hm1]; dsimp [b3dPoly, evalRow4]; ring
  · change 6 * b3d (ξ + 1 - ((3 : ℕ) : ℝ)) = evalRow4 (b3dPoly 3) ξ
    rw [Nat.cast_ofNat, show ξ + 1 - 3 = ξ - 2 by ring, hm2]; dsimp [b3dPoly, evalRow4]; ring

theorem evalRow4_b3ddPoly {ξ : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) (p : Fin 4) :
    6 * b3dd (ξ + 1 - (p.1 : ℝ)) = evalRow4 (b3ddPoly p) ξ := by
  obtain ⟨hp1, h0', hm1, hm2⟩ := b3dd_pieces_of_mem_Icc h0 h1
  fin_cases p
  · change 6 * b3dd (ξ + 1 - ((0 : ℕ) : ℝ)) = evalRow4 (b3ddPoly 0) ξ
    rw [Nat.cast_zero, sub_zero, hp1]; dsimp [b3ddPoly, evalRow4]; ring
  · change 6 * b3dd (ξ + 1 - ((1 : ℕ) : ℝ)) = evalRow4 (b3ddPoly 1) ξ
    rw [Nat.cast_one, add_sub_cancel_right, h0']; dsimp [b3ddPoly, evalRow4]; ring
  · change 6 * b3dd (ξ + 1 - ((2 : ℕ) : ℝ)) = evalRow4 (b3ddPoly 2) ξ
    rw [Nat.cast_ofNat, show ξ + 1 - 2 = ξ - 1 by ring, hm1]; dsimp [b3ddPoly, evalRow4]; ring
  · change 6 * b3dd (ξ + 1 - ((3 : ℕ) : ℝ)) = evalRow4 (b3ddPoly 3) ξ
    rw [Nat.cast_ofNat, show ξ + 1 - 3 = ξ - 2 by ring, hm2]; dsimp [b3ddPoly, evalRow4]; ring

theorem sum_abs_b3Poly_le {ξ : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) :
    ∑ p : Fin 4, |evalRow4 (b3Poly p) ξ| ≤ 6 := by
  rw [Fin.sum_univ_four]
  simp only [b3Poly, evalRow4, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
  have hA : 0 ≤ (1 : ℝ) + (-3 : ℝ) * ξ + 3 * ξ ^ 2 + (-1 : ℝ) * ξ ^ 3 := by
    have heq : (1 : ℝ) + (-3 : ℝ) * ξ + 3 * ξ ^ 2 + (-1 : ℝ) * ξ ^ 3 = (1 - ξ) ^ 3 := by ring
    rw [heq]; exact pow_nonneg (sub_nonneg.mpr h1) 3
  have hB : 0 ≤ (4 : ℝ) + 0 * ξ + (-6 : ℝ) * ξ ^ 2 + 3 * ξ ^ 3 := by
    nlinarith [sq_nonneg ξ, sq_nonneg (1 - ξ)]
  have hC : 0 ≤ (1 : ℝ) + 3 * ξ + 3 * ξ ^ 2 + (-3 : ℝ) * ξ ^ 3 := by
    nlinarith [sq_nonneg ξ, sq_nonneg (1 - ξ)]
  have hD : 0 ≤ (0 : ℝ) + 0 * ξ + 0 * ξ ^ 2 + 1 * ξ ^ 3 := by positivity
  rw [abs_of_nonneg hA, abs_of_nonneg hB, abs_of_nonneg hC, abs_of_nonneg hD]
  ring_nf; linarith

theorem sum_abs_b3dPoly_le {ξ : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) :
    ∑ p : Fin 4, |evalRow4 (b3dPoly p) ξ| ≤ 12 := by
  rw [Fin.sum_univ_four]
  simp only [b3dPoly, evalRow4, Int.cast_zero, Int.cast_neg, Int.cast_ofNat]
  have hA : (-3 : ℝ) + 6 * ξ + (-3 : ℝ) * ξ ^ 2 + 0 * ξ ^ 3 ≤ 0 := by
    have heq : (-3 : ℝ) + 6 * ξ + (-3 : ℝ) * ξ ^ 2 + 0 * ξ ^ 3 = -3 * (1 - ξ) ^ 2 := by ring
    rw [heq]; nlinarith [sq_nonneg (1 - ξ)]
  have hB : (0 : ℝ) + (-12 : ℝ) * ξ + 9 * ξ ^ 2 + 0 * ξ ^ 3 ≤ 0 := by nlinarith
  have hC : 0 ≤ (3 : ℝ) + 6 * ξ + (-9 : ℝ) * ξ ^ 2 + 0 * ξ ^ 3 := by
    have heq : (3 : ℝ) + 6 * ξ + (-9 : ℝ) * ξ ^ 2 + 0 * ξ ^ 3 =
        3 * (1 - ξ) * (1 + 3 * ξ) := by ring
    rw [heq]; nlinarith
  have hD : 0 ≤ (0 : ℝ) + 0 * ξ + 3 * ξ ^ 2 + 0 * ξ ^ 3 := by positivity
  rw [abs_of_nonpos hA, abs_of_nonpos hB, abs_of_nonneg hC, abs_of_nonneg hD]
  nlinarith [sq_nonneg (ξ - 1 / 2)]

theorem sum_abs_b3ddPoly_le {ξ : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) :
    ∑ p : Fin 4, |evalRow4 (b3ddPoly p) ξ| ≤ 30 := by
  rw [Fin.sum_univ_four]
  simp only [b3ddPoly, evalRow4, Int.cast_zero, Int.cast_neg, Int.cast_ofNat]
  have hA : 0 ≤ (6 : ℝ) + (-6 : ℝ) * ξ + 0 * ξ ^ 2 + 0 * ξ ^ 3 := by linarith
  have hD : 0 ≤ (0 : ℝ) + 6 * ξ + 0 * ξ ^ 2 + 0 * ξ ^ 3 := by linarith
  have hB : |(-12 : ℝ) + 18 * ξ + 0 * ξ ^ 2 + 0 * ξ ^ 3| ≤ 12 := by
    rw [abs_le]; constructor <;> linarith
  have hC : |(6 : ℝ) + (-18 : ℝ) * ξ + 0 * ξ ^ 2 + 0 * ξ ^ 3| ≤ 12 := by
    rw [abs_le]; constructor <;> linarith
  rw [abs_of_nonneg hA, abs_of_nonneg hD]
  linarith

/-! ## Section 4: Pure-`Nat` Signed Arithmetic and `Poly33N` Centered Forms -/

/-- Signed integer `(neg, val)` encoded purely on `Bool × ℕ` for fast kernel reduction. -/
@[expose] def snToInt (a : Bool × ℕ) : ℤ :=
  if a.1 then -(a.2 : ℤ) else (a.2 : ℤ)

@[simp] theorem snToInt_false (n : ℕ) : snToInt (false, n) = (n : ℤ) := rfl

@[simp] theorem snToInt_true (n : ℕ) : snToInt (true, n) = -(n : ℤ) := rfl

/-- Encode an integer `x : ℤ` as `(neg, |x|)` in `Bool × ℕ`. -/
@[expose] def snOfInt (x : ℤ) : Bool × ℕ :=
  if x < 0 then (true, (-x).toNat) else (false, x.toNat)

/-- Add two signed naturals in `Bool × ℕ`. -/
@[expose] def snAdd (a b : Bool × ℕ) : Bool × ℕ :=
  if a.1 == b.1 then (a.1, Nat.add a.2 b.2)
  else if Nat.ble a.2 b.2 then (b.1, Nat.sub b.2 a.2)
  else (a.1, Nat.sub a.2 b.2)

/-- Multiply two signed naturals in `Bool × ℕ`. -/
@[expose] def snMul (a b : Bool × ℕ) : Bool × ℕ :=
  (xor a.1 b.1, Nat.mul a.2 b.2)

/-- Decide `snToInt a ≤ snToInt b` in `Bool × ℕ`. -/
@[expose] def snLe (a b : Bool × ℕ) : Bool :=
  if a.1 then (if b.1 then Nat.ble b.2 a.2 else true)
  else (if b.1 then (Nat.beq a.2 0 && Nat.beq b.2 0) else Nat.ble a.2 b.2)

/-- Minimum of two signed naturals in `Bool × ℕ`. -/
@[expose] def snMin (a b : Bool × ℕ) : Bool × ℕ := if snLe a b then a else b

/-- Maximum of two signed naturals in `Bool × ℕ`. -/
@[expose] def snMax (a b : Bool × ℕ) : Bool × ℕ := if snLe a b then b else a

/-- Sound lower bound on `|x|` for `x ∈ [lo, hi]`. -/
@[expose] def snMinAbs (lo hi : Bool × ℕ) : ℕ :=
  if (!lo.1) || Nat.beq lo.2 0 then lo.2 else if hi.1 then hi.2 else 0

/-- Sound upper bound on `|x|` for `x ∈ [lo, hi]`. -/
@[expose] def snMaxAbs (lo hi : Bool × ℕ) : ℕ :=
  if Nat.ble lo.2 hi.2 then hi.2 else lo.2

/-- Sound floor division `⌊(midPos - midNeg - rad) / K6⌋` in `Bool × ℕ`. -/
@[expose] def snFdiv (midPos midNeg rad K6 : ℕ) : Bool × ℕ :=
  let b := Nat.add midNeg rad
  if Nat.ble b midPos then (false, Nat.div (Nat.sub midPos b) K6)
  else (true, Nat.add (Nat.div (Nat.sub (Nat.sub b midPos) 1) K6) 1)

/-- Sound ceiling division `⌈(midPos - midNeg + rad) / K6⌉` in `Bool × ℕ`. -/
@[expose] def snCdiv (midPos midNeg rad K6 : ℕ) : Bool × ℕ :=
  let a := Nat.add midPos rad
  if Nat.ble a midNeg then (true, Nat.div (Nat.sub midNeg a) K6)
  else (false, Nat.add (Nat.div (Nat.sub (Nat.sub a midNeg) 1) K6) 1)

/-- Nonnegative integer cubic polynomial coefficients on `ℕ`. -/
structure Row4N where
  /-- Constant coefficient. -/
  c0 : ℕ
  /-- Linear coefficient. -/
  c1 : ℕ
  /-- Quadratic coefficient. -/
  c2 : ℕ
  /-- Cubic coefficient. -/
  c3 : ℕ
  deriving Repr, DecidableEq

/-- Nonnegative integer bicubic polynomial coefficients on `ℕ`. -/
structure Poly33N where
  /-- Degree-0 row in `x`. -/
  r0 : Row4N
  /-- Degree-1 row in `x`. -/
  r1 : Row4N
  /-- Degree-2 row in `x`. -/
  r2 : Row4N
  /-- Degree-3 row in `x`. -/
  r3 : Row4N
  deriving Repr, DecidableEq

/-- Positive part `max x 0` as a natural number. -/
@[expose] def splitPos (x : ℤ) : ℕ := if 0 ≤ x then x.toNat else 0

/-- Negative part `max (-x) 0` as a natural number. -/
@[expose] def splitNeg (x : ℤ) : ℕ := if 0 ≤ x then 0 else (-x).toNat

/-- Split a `Poly33` into positive and negative `Poly33N` parts. -/
@[expose] def splitPoly33 (p : Poly33) : Poly33N × Poly33N :=
  (⟨⟨splitPos p.r0.c0, splitPos p.r0.c1, splitPos p.r0.c2, splitPos p.r0.c3⟩,
    ⟨splitPos p.r1.c0, splitPos p.r1.c1, splitPos p.r1.c2, splitPos p.r1.c3⟩,
    ⟨splitPos p.r2.c0, splitPos p.r2.c1, splitPos p.r2.c2, splitPos p.r2.c3⟩,
    ⟨splitPos p.r3.c0, splitPos p.r3.c1, splitPos p.r3.c2, splitPos p.r3.c3⟩⟩,
   ⟨⟨splitNeg p.r0.c0, splitNeg p.r0.c1, splitNeg p.r0.c2, splitNeg p.r0.c3⟩,
    ⟨splitNeg p.r1.c0, splitNeg p.r1.c1, splitNeg p.r1.c2, splitNeg p.r1.c3⟩,
    ⟨splitNeg p.r2.c0, splitNeg p.r2.c1, splitNeg p.r2.c2, splitNeg p.r2.c3⟩,
    ⟨splitNeg p.r3.c0, splitNeg p.r3.c1, splitNeg p.r3.c2, splitNeg p.r3.c3⟩⟩)

/-- Absolute difference `|a - b|` on `ℕ`. -/
@[expose] def natDiffAbs (a b : ℕ) : ℕ :=
  if Nat.ble a b then Nat.sub b a else Nat.sub a b

/-- Centered dyadic shift of a `Row4N` using precomputed powers of `K` and `xc`. -/
@[expose] def shiftRow4N (r : Row4N) (xc K K2 K3 two_xc three_xc three_xc2 : ℕ) : Row4N :=
  ⟨Nat.add (Nat.mul r.c0 K3)
    (Nat.mul xc (Nat.add (Nat.mul r.c1 K2)
      (Nat.mul xc (Nat.add (Nat.mul r.c2 K) (Nat.mul xc r.c3))))),
   Nat.add (Nat.add (Nat.mul r.c1 K2) (Nat.mul (Nat.mul two_xc r.c2) K))
    (Nat.mul three_xc2 r.c3),
   Nat.add (Nat.mul r.c2 K) (Nat.mul three_xc r.c3),
   r.c3⟩

/-- Centered dyadic 2D shift of a `Poly33N` around `(xc / K, yc / K)`. -/
@[expose] def shiftPoly33N (p : Poly33N)
    (xc yc K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2 : ℕ) : Poly33N :=
  let a := shiftRow4N ⟨p.r0.c0, p.r1.c0, p.r2.c0, p.r3.c0⟩
    xc K K2 K3 two_xc three_xc three_xc2
  let b := shiftRow4N ⟨p.r0.c1, p.r1.c1, p.r2.c1, p.r3.c1⟩
    xc K K2 K3 two_xc three_xc three_xc2
  let c := shiftRow4N ⟨p.r0.c2, p.r1.c2, p.r2.c2, p.r3.c2⟩
    xc K K2 K3 two_xc three_xc three_xc2
  let d := shiftRow4N ⟨p.r0.c3, p.r1.c3, p.r2.c3, p.r3.c3⟩
    xc K K2 K3 two_xc three_xc three_xc2
  ⟨shiftRow4N ⟨a.c0, b.c0, c.c0, d.c0⟩ yc K K2 K3 two_yc three_yc three_yc2,
   shiftRow4N ⟨a.c1, b.c1, c.c1, d.c1⟩ yc K K2 K3 two_yc three_yc three_yc2,
   shiftRow4N ⟨a.c2, b.c2, c.c2, d.c2⟩ yc K K2 K3 two_yc three_yc three_yc2,
   shiftRow4N ⟨a.c3, b.c3, c.c3, d.c3⟩ yc K K2 K3 two_yc three_yc three_yc2⟩

/-- Compute certified interval bounds `(lo, hi)` for a split `Poly33N` on a dyadic subbox. -/
@[expose] def leafBoundsN (pPos pNeg : Poly33N)
    (xc yc K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2 K6 : ℕ)
    (sh : Bool × ℕ) (err : ℕ) : (Bool × ℕ) × (Bool × ℕ) :=
  let qP := shiftPoly33N pPos
    xc yc K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2
  let qN := shiftPoly33N pNeg
    xc yc K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2
  let rad : ℕ :=
    Nat.add
      (Nat.add (Nat.add (natDiffAbs qP.r0.c1 qN.r0.c1) (natDiffAbs qP.r0.c2 qN.r0.c2))
        (Nat.add (natDiffAbs qP.r0.c3 qN.r0.c3) (natDiffAbs qP.r1.c0 qN.r1.c0)))
      (Nat.add
        (Nat.add (Nat.add (natDiffAbs qP.r1.c1 qN.r1.c1) (natDiffAbs qP.r1.c2 qN.r1.c2))
          (Nat.add (natDiffAbs qP.r1.c3 qN.r1.c3) (natDiffAbs qP.r2.c0 qN.r2.c0)))
        (Nat.add
          (Nat.add (Nat.add (natDiffAbs qP.r2.c1 qN.r2.c1) (natDiffAbs qP.r2.c2 qN.r2.c2))
            (Nat.add (natDiffAbs qP.r2.c3 qN.r2.c3) (natDiffAbs qP.r3.c0 qN.r3.c0)))
          (Nat.add (Nat.add (natDiffAbs qP.r3.c1 qN.r3.c1) (natDiffAbs qP.r3.c2 qN.r3.c2))
            (natDiffAbs qP.r3.c3 qN.r3.c3))))
  let lo0 := snFdiv qP.r0.c0 qN.r0.c0 rad K6
  let hi0 := snCdiv qP.r0.c0 qN.r0.c0 rad K6
  (snAdd (snAdd lo0 sh) (true, err), snAdd (snAdd hi0 sh) (false, err))

/-! ## Section 5: Soundness Theorems for `Poly33N` and `Bool × ℕ` Interval Arithmetic -/

theorem snToInt_ofInt (x : ℤ) : snToInt (snOfInt x) = x := by
  by_cases hx : x < 0
  · simp only [snOfInt, hx, ↓reduceIte, snToInt_true]
    rw [Int.toNat_of_nonneg (by omega)]; ring
  · simp only [snOfInt, hx, ↓reduceIte, snToInt_false]
    exact Int.toNat_of_nonneg (by omega)

theorem snToInt_add (a b : Bool × ℕ) : snToInt (snAdd a b) = snToInt a + snToInt b := by
  rcases a with ⟨ba, va⟩
  rcases b with ⟨bb, vb⟩
  cases ba <;> cases bb <;>
    simp only [snAdd, beq_iff_eq, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, snToInt_false, snToInt_true, Nat.add_eq]
  · omega
  · split_ifs with h
    · rw [Nat.ble_eq] at h
      simp only [snToInt_true, Nat.sub_eq]; omega
    · rw [Nat.ble_eq] at h
      simp only [snToInt_false, Nat.sub_eq]; omega
  · split_ifs with h
    · rw [Nat.ble_eq] at h
      simp only [snToInt_false, Nat.sub_eq]; omega
    · rw [Nat.ble_eq] at h
      simp only [snToInt_true, Nat.sub_eq]; omega
  · omega

theorem snToInt_mul (a b : Bool × ℕ) : snToInt (snMul a b) = snToInt a * snToInt b := by
  rcases a with ⟨ba, va⟩
  rcases b with ⟨bb, vb⟩
  cases ba <;> cases bb <;> simp [snMul, snToInt, Nat.mul_eq]

theorem snLe_iff (a b : Bool × ℕ) : snLe a b = true ↔ snToInt a ≤ snToInt b := by
  rcases a with ⟨ba, va⟩
  rcases b with ⟨bb, vb⟩
  cases ba <;> cases bb <;>
    simp only [snLe, snToInt_false, snToInt_true, Bool.false_eq_true, ↓reduceIte]
  · rw [Nat.ble_eq]; omega
  · rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq]; omega
  · exact iff_of_true trivial (by omega)
  · rw [Nat.ble_eq]; omega

theorem snMin_eq (a b : Bool × ℕ) :
    snToInt (snMin a b) = min (snToInt a) (snToInt b) := by
  dsimp only [snMin]
  split_ifs with h
  · exact (min_eq_left ((snLe_iff a b).mp h)).symm
  · have hlt : snToInt b < snToInt a := by
      by_contra hle; exact h ((snLe_iff a b).mpr (not_lt.mp hle))
    exact (min_eq_right hlt.le).symm

theorem snMax_eq (a b : Bool × ℕ) :
    snToInt (snMax a b) = max (snToInt a) (snToInt b) := by
  dsimp only [snMax]
  split_ifs with h
  · exact (max_eq_right ((snLe_iff a b).mp h)).symm
  · have hlt : snToInt b < snToInt a := by
      by_contra hle; exact h ((snLe_iff a b).mpr (not_lt.mp hle))
    exact (max_eq_left hlt.le).symm

theorem snMinAbs_le {lo hi : Bool × ℕ} {x : ℝ}
    (hlo : (snToInt lo : ℝ) ≤ x) (hhi : x ≤ (snToInt hi : ℝ)) :
    ((snMinAbs lo hi : ℕ) : ℝ) ≤ |x| := by
  rcases lo with ⟨blo, vl⟩
  rcases hi with ⟨bhi, vh⟩
  cases blo <;> cases bhi <;>
    simp only [snMinAbs, snToInt_false, snToInt_true, Bool.not_false, Bool.not_true,
      Bool.true_or, Bool.false_or, Nat.beq_eq, Bool.false_eq_true, ↓reduceIte] at hlo hhi ⊢ <;>
    push_cast at hlo hhi
  · rw [abs_of_nonneg (by linarith)]; exact hlo
  · rw [abs_of_nonneg (by linarith)]; exact hlo
  · split_ifs with h
    · rw [h, Nat.cast_zero]; exact abs_nonneg x
    · rw [Nat.cast_zero]; exact abs_nonneg x
  · split_ifs with h
    · rw [h, Nat.cast_zero]; exact abs_nonneg x
    · rw [abs_of_nonpos (by linarith)]; linarith

theorem snMaxAbs_le {lo hi : Bool × ℕ} {x : ℝ}
    (hlo : (snToInt lo : ℝ) ≤ x) (hhi : x ≤ (snToInt hi : ℝ)) :
    |x| ≤ ((snMaxAbs lo hi : ℕ) : ℝ) := by
  have habs (a : Bool × ℕ) : |(snToInt a : ℝ)| = (a.2 : ℝ) := by
    rcases a with ⟨ba, v⟩; cases ba <;> simp [snToInt]
  dsimp only [snMaxAbs]
  split_ifs with h
  · rw [Nat.ble_eq] at h
    have hm1 : |(snToInt lo : ℝ)| ≤ (hi.2 : ℝ) := by rw [habs]; exact_mod_cast h
    have hm2 : |(snToInt hi : ℝ)| ≤ (hi.2 : ℝ) := by rw [habs]
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (snToInt lo : ℝ), le_abs_self (snToInt hi : ℝ)]
  · rw [Nat.ble_eq, not_le] at h
    have hm1 : |(snToInt lo : ℝ)| ≤ (lo.2 : ℝ) := by rw [habs]
    have hm2 : |(snToInt hi : ℝ)| ≤ (lo.2 : ℝ) := by rw [habs]; exact_mod_cast h.le
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (snToInt lo : ℝ), le_abs_self (snToInt hi : ℝ)]

theorem snFdiv_mul_le {midPos midNeg rad K6 : ℕ} (hK6 : 0 < K6) :
    (snToInt (snFdiv midPos midNeg rad K6) : ℝ) * (K6 : ℝ) ≤
      (midPos : ℝ) - (midNeg : ℝ) - (rad : ℝ) := by
  dsimp only [snFdiv]
  simp only [Nat.add_eq]
  split_ifs with h
  · rw [Nat.ble_eq] at h
    dsimp only [snToInt]
    rw [Nat.sub_eq]
    have hmul : (Nat.div (midPos - (midNeg + rad)) K6 : ℕ) * K6 ≤ midPos - (midNeg + rad) :=
      Nat.div_mul_le_self _ _
    have hz : ((Nat.div (midPos - (midNeg + rad)) K6 : ℕ) : ℤ) * (K6 : ℤ) ≤
        (midPos : ℤ) - (midNeg : ℤ) - (rad : ℤ) := by
      zify [h] at hmul; omega
    exact_mod_cast hz
  · rw [Nat.ble_eq, not_le] at h
    dsimp only [snToInt]
    rw [Nat.sub_eq, Nat.sub_eq]
    set d := midNeg + rad - midPos
    have hdm : d - 1 = Nat.div (d - 1) K6 * K6 + (d - 1) % K6 :=
      (Nat.div_add_mod' (d - 1) K6).symm
    have hmod : (d - 1) % K6 < K6 := Nat.mod_lt _ hK6
    have hd_pos : 0 < d := by omega
    have hnat : d ≤ (Nat.div (d - 1) K6 + 1) * K6 := by rw [Nat.add_mul, one_mul]; omega
    have hz : -((Nat.div (d - 1) K6 + 1 : ℕ) : ℤ) * (K6 : ℤ) ≤
        (midPos : ℤ) - (midNeg : ℤ) - (rad : ℤ) := by
      rw [neg_mul]; zify at hnat ⊢
      have hd_eq : (d : ℤ) = (midNeg : ℤ) + (rad : ℤ) - (midPos : ℤ) := by
        dsimp [d]; zify [h.le]
      linarith
    exact_mod_cast hz

theorem le_snCdiv_mul {midPos midNeg rad K6 : ℕ} (hK6 : 0 < K6) :
    (midPos : ℝ) - (midNeg : ℝ) + (rad : ℝ) ≤
      (snToInt (snCdiv midPos midNeg rad K6) : ℝ) * (K6 : ℝ) := by
  dsimp only [snCdiv]
  simp only [Nat.add_eq]
  split_ifs with h
  · rw [Nat.ble_eq] at h
    dsimp only [snToInt]
    rw [Nat.sub_eq]
    have hmul : (Nat.div (midNeg - (midPos + rad)) K6 : ℕ) * K6 ≤ midNeg - (midPos + rad) :=
      Nat.div_mul_le_self _ _
    have hz : (midPos : ℤ) - (midNeg : ℤ) + (rad : ℤ) ≤
        -((Nat.div (midNeg - (midPos + rad)) K6 : ℕ) : ℤ) * (K6 : ℤ) := by
      rw [neg_mul]; zify [h] at hmul; omega
    exact_mod_cast hz
  · rw [Nat.ble_eq, not_le] at h
    dsimp only [snToInt]
    rw [Nat.sub_eq, Nat.sub_eq]
    set d := midPos + rad - midNeg
    have hdm : d - 1 = Nat.div (d - 1) K6 * K6 + (d - 1) % K6 :=
      (Nat.div_add_mod' (d - 1) K6).symm
    have hmod : (d - 1) % K6 < K6 := Nat.mod_lt _ hK6
    have hd_pos : 0 < d := by omega
    have hnat : d ≤ (Nat.div (d - 1) K6 + 1) * K6 := by rw [Nat.add_mul, one_mul]; omega
    have hz : (midPos : ℤ) - (midNeg : ℤ) + (rad : ℤ) ≤
        ((Nat.div (d - 1) K6 + 1 : ℕ) : ℤ) * (K6 : ℤ) := by
      zify at hnat ⊢
      have hd_eq : (d : ℤ) = (midPos : ℤ) + (rad : ℤ) - (midNeg : ℤ) := by
        dsimp [d]; zify [h.le]
      linarith
    exact_mod_cast hz

/-- Reconstruct an integer `Row4` from its positive and negative `Row4N` parts. -/
@[expose] def row4NToRow4 (rP rN : Row4N) : Row4 :=
  ⟨(rP.c0 : ℤ) - (rN.c0 : ℤ), (rP.c1 : ℤ) - (rN.c1 : ℤ),
   (rP.c2 : ℤ) - (rN.c2 : ℤ), (rP.c3 : ℤ) - (rN.c3 : ℤ)⟩

/-- Reconstruct an integer `Poly33` from its positive and negative `Poly33N` parts. -/
@[expose] def poly33NToPoly33 (pP pN : Poly33N) : Poly33 :=
  ⟨row4NToRow4 pP.r0 pN.r0, row4NToRow4 pP.r1 pN.r1,
   row4NToRow4 pP.r2 pN.r2, row4NToRow4 pP.r3 pN.r3⟩

theorem splitPoly33_sound (p : Poly33) :
    poly33NToPoly33 (splitPoly33 p).1 (splitPoly33 p).2 = p := by
  rcases p with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩, ⟨c0, c1, c2, c3⟩, ⟨d0, d1, d2, d3⟩⟩
  simp only [poly33NToPoly33, splitPoly33, row4NToRow4, splitPos, splitNeg]
  congr 1 <;> congr 1 <;> split_ifs <;> omega

theorem shiftRow4N_eq (rP rN : Row4N) (xc K K2 K3 two_xc three_xc three_xc2 : ℕ)
    (hK2 : K2 = K * K) (hK3 : K3 = K2 * K) (h2x : two_xc = 2 * xc)
    (h3x : three_xc = 3 * xc) (h3x2 : three_xc2 = 3 * xc * xc) :
    row4NToRow4 (shiftRow4N rP xc K K2 K3 two_xc three_xc three_xc2)
      (shiftRow4N rN xc K K2 K3 two_xc three_xc three_xc2) =
      shiftRow4 (row4NToRow4 rP rN) (xc : ℤ) (K : ℤ) := by
  subst hK2 hK3 h2x h3x h3x2
  dsimp only [row4NToRow4, shiftRow4N, shiftRow4]
  simp only [Nat.add_eq, Nat.mul_eq]
  congr 1 <;> push_cast <;> ring

theorem shiftPoly33N_eq (pP pN : Poly33N)
    (xc yc K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2 : ℕ)
    (hK2 : K2 = K * K) (hK3 : K3 = K2 * K) (h2x : two_xc = 2 * xc)
    (h3x : three_xc = 3 * xc) (h3x2 : three_xc2 = 3 * xc * xc)
    (h2y : two_yc = 2 * yc) (h3y : three_yc = 3 * yc) (h3y2 : three_yc2 = 3 * yc * yc) :
    poly33NToPoly33
      (shiftPoly33N pP xc yc K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2)
      (shiftPoly33N pN xc yc K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2) =
      shiftPoly33 (poly33NToPoly33 pP pN) (xc : ℤ) (yc : ℤ) (K : ℤ) := by
  dsimp only [shiftPoly33N, shiftPoly33, shiftPoly33Y, shiftPoly33X]
  set aP := shiftRow4N ⟨pP.r0.c0, pP.r1.c0, pP.r2.c0, pP.r3.c0⟩
    xc K K2 K3 two_xc three_xc three_xc2
  set aN := shiftRow4N ⟨pN.r0.c0, pN.r1.c0, pN.r2.c0, pN.r3.c0⟩
    xc K K2 K3 two_xc three_xc three_xc2
  set bP := shiftRow4N ⟨pP.r0.c1, pP.r1.c1, pP.r2.c1, pP.r3.c1⟩
    xc K K2 K3 two_xc three_xc three_xc2
  set bN := shiftRow4N ⟨pN.r0.c1, pN.r1.c1, pN.r2.c1, pN.r3.c1⟩
    xc K K2 K3 two_xc three_xc three_xc2
  set cP := shiftRow4N ⟨pP.r0.c2, pP.r1.c2, pP.r2.c2, pP.r3.c2⟩
    xc K K2 K3 two_xc three_xc three_xc2
  set cN := shiftRow4N ⟨pN.r0.c2, pN.r1.c2, pN.r2.c2, pN.r3.c2⟩
    xc K K2 K3 two_xc three_xc three_xc2
  set dP := shiftRow4N ⟨pP.r0.c3, pP.r1.c3, pP.r2.c3, pP.r3.c3⟩
    xc K K2 K3 two_xc three_xc three_xc2
  set dN := shiftRow4N ⟨pN.r0.c3, pN.r1.c3, pN.r2.c3, pN.r3.c3⟩
    xc K K2 K3 two_xc three_xc three_xc2
  have sx0 := shiftRow4N_eq ⟨pP.r0.c0, pP.r1.c0, pP.r2.c0, pP.r3.c0⟩
    ⟨pN.r0.c0, pN.r1.c0, pN.r2.c0, pN.r3.c0⟩ xc K K2 K3 two_xc three_xc three_xc2
    hK2 hK3 h2x h3x h3x2
  have sx1 := shiftRow4N_eq ⟨pP.r0.c1, pP.r1.c1, pP.r2.c1, pP.r3.c1⟩
    ⟨pN.r0.c1, pN.r1.c1, pN.r2.c1, pN.r3.c1⟩ xc K K2 K3 two_xc three_xc three_xc2
    hK2 hK3 h2x h3x h3x2
  have sx2 := shiftRow4N_eq ⟨pP.r0.c2, pP.r1.c2, pP.r2.c2, pP.r3.c2⟩
    ⟨pN.r0.c2, pN.r1.c2, pN.r2.c2, pN.r3.c2⟩ xc K K2 K3 two_xc three_xc three_xc2
    hK2 hK3 h2x h3x h3x2
  have sx3 := shiftRow4N_eq ⟨pP.r0.c3, pP.r1.c3, pP.r2.c3, pP.r3.c3⟩
    ⟨pN.r0.c3, pN.r1.c3, pN.r2.c3, pN.r3.c3⟩ xc K K2 K3 two_xc three_xc three_xc2
    hK2 hK3 h2x h3x h3x2
  have sy0 := shiftRow4N_eq ⟨aP.c0, bP.c0, cP.c0, dP.c0⟩ ⟨aN.c0, bN.c0, cN.c0, dN.c0⟩
    yc K K2 K3 two_yc three_yc three_yc2 hK2 hK3 h2y h3y h3y2
  have sy1 := shiftRow4N_eq ⟨aP.c1, bP.c1, cP.c1, dP.c1⟩ ⟨aN.c1, bN.c1, cN.c1, dN.c1⟩
    yc K K2 K3 two_yc three_yc three_yc2 hK2 hK3 h2y h3y h3y2
  have sy2 := shiftRow4N_eq ⟨aP.c2, bP.c2, cP.c2, dP.c2⟩ ⟨aN.c2, bN.c2, cN.c2, dN.c2⟩
    yc K K2 K3 two_yc three_yc three_yc2 hK2 hK3 h2y h3y h3y2
  have sy3 := shiftRow4N_eq ⟨aP.c3, bP.c3, cP.c3, dP.c3⟩ ⟨aN.c3, bN.c3, cN.c3, dN.c3⟩
    yc K K2 K3 two_yc three_yc three_yc2 hK2 hK3 h2y h3y h3y2
  dsimp only [poly33NToPoly33]
  rw [sy0, sy1, sy2, sy3]
  have hrow0 : row4NToRow4 ⟨aP.c0, bP.c0, cP.c0, dP.c0⟩ ⟨aN.c0, bN.c0, cN.c0, dN.c0⟩ =
      ⟨(shiftRow4 (row4NToRow4 ⟨pP.r0.c0, pP.r1.c0, pP.r2.c0, pP.r3.c0⟩
          ⟨pN.r0.c0, pN.r1.c0, pN.r2.c0, pN.r3.c0⟩) xc K).c0,
       (shiftRow4 (row4NToRow4 ⟨pP.r0.c1, pP.r1.c1, pP.r2.c1, pP.r3.c1⟩
          ⟨pN.r0.c1, pN.r1.c1, pN.r2.c1, pN.r3.c1⟩) xc K).c0,
       (shiftRow4 (row4NToRow4 ⟨pP.r0.c2, pP.r1.c2, pP.r2.c2, pP.r3.c2⟩
          ⟨pN.r0.c2, pN.r1.c2, pN.r2.c2, pN.r3.c2⟩) xc K).c0,
       (shiftRow4 (row4NToRow4 ⟨pP.r0.c3, pP.r1.c3, pP.r2.c3, pP.r3.c3⟩
          ⟨pN.r0.c3, pN.r1.c3, pN.r2.c3, pN.r3.c3⟩) xc K).c0⟩ := by
    dsimp only [row4NToRow4]; congr 1
    · exact congrArg Row4.c0 sx0
    · exact congrArg Row4.c0 sx1
    · exact congrArg Row4.c0 sx2
    · exact congrArg Row4.c0 sx3
  have hrow1 : row4NToRow4 ⟨aP.c1, bP.c1, cP.c1, dP.c1⟩ ⟨aN.c1, bN.c1, cN.c1, dN.c1⟩ =
      ⟨(shiftRow4 (row4NToRow4 ⟨pP.r0.c0, pP.r1.c0, pP.r2.c0, pP.r3.c0⟩
          ⟨pN.r0.c0, pN.r1.c0, pN.r2.c0, pN.r3.c0⟩) xc K).c1,
       (shiftRow4 (row4NToRow4 ⟨pP.r0.c1, pP.r1.c1, pP.r2.c1, pP.r3.c1⟩
          ⟨pN.r0.c1, pN.r1.c1, pN.r2.c1, pN.r3.c1⟩) xc K).c1,
       (shiftRow4 (row4NToRow4 ⟨pP.r0.c2, pP.r1.c2, pP.r2.c2, pP.r3.c2⟩
          ⟨pN.r0.c2, pN.r1.c2, pN.r2.c2, pN.r3.c2⟩) xc K).c1,
       (shiftRow4 (row4NToRow4 ⟨pP.r0.c3, pP.r1.c3, pP.r2.c3, pP.r3.c3⟩
          ⟨pN.r0.c3, pN.r1.c3, pN.r2.c3, pN.r3.c3⟩) xc K).c1⟩ := by
    dsimp only [row4NToRow4]; congr 1
    · exact congrArg Row4.c1 sx0
    · exact congrArg Row4.c1 sx1
    · exact congrArg Row4.c1 sx2
    · exact congrArg Row4.c1 sx3
  have hrow2 : row4NToRow4 ⟨aP.c2, bP.c2, cP.c2, dP.c2⟩ ⟨aN.c2, bN.c2, cN.c2, dN.c2⟩ =
      ⟨(shiftRow4 (row4NToRow4 ⟨pP.r0.c0, pP.r1.c0, pP.r2.c0, pP.r3.c0⟩
          ⟨pN.r0.c0, pN.r1.c0, pN.r2.c0, pN.r3.c0⟩) xc K).c2,
       (shiftRow4 (row4NToRow4 ⟨pP.r0.c1, pP.r1.c1, pP.r2.c1, pP.r3.c1⟩
          ⟨pN.r0.c1, pN.r1.c1, pN.r2.c1, pN.r3.c1⟩) xc K).c2,
       (shiftRow4 (row4NToRow4 ⟨pP.r0.c2, pP.r1.c2, pP.r2.c2, pP.r3.c2⟩
          ⟨pN.r0.c2, pN.r1.c2, pN.r2.c2, pN.r3.c2⟩) xc K).c2,
       (shiftRow4 (row4NToRow4 ⟨pP.r0.c3, pP.r1.c3, pP.r2.c3, pP.r3.c3⟩
          ⟨pN.r0.c3, pN.r1.c3, pN.r2.c3, pN.r3.c3⟩) xc K).c2⟩ := by
    dsimp only [row4NToRow4]; congr 1
    · exact congrArg Row4.c2 sx0
    · exact congrArg Row4.c2 sx1
    · exact congrArg Row4.c2 sx2
    · exact congrArg Row4.c2 sx3
  have hrow3 : row4NToRow4 ⟨aP.c3, bP.c3, cP.c3, dP.c3⟩ ⟨aN.c3, bN.c3, cN.c3, dN.c3⟩ =
      ⟨(shiftRow4 (row4NToRow4 ⟨pP.r0.c0, pP.r1.c0, pP.r2.c0, pP.r3.c0⟩
          ⟨pN.r0.c0, pN.r1.c0, pN.r2.c0, pN.r3.c0⟩) xc K).c3,
       (shiftRow4 (row4NToRow4 ⟨pP.r0.c1, pP.r1.c1, pP.r2.c1, pP.r3.c1⟩
          ⟨pN.r0.c1, pN.r1.c1, pN.r2.c1, pN.r3.c1⟩) xc K).c3,
       (shiftRow4 (row4NToRow4 ⟨pP.r0.c2, pP.r1.c2, pP.r2.c2, pP.r3.c2⟩
          ⟨pN.r0.c2, pN.r1.c2, pN.r2.c2, pN.r3.c2⟩) xc K).c3,
       (shiftRow4 (row4NToRow4 ⟨pP.r0.c3, pP.r1.c3, pP.r2.c3, pP.r3.c3⟩
          ⟨pN.r0.c3, pN.r1.c3, pN.r2.c3, pN.r3.c3⟩) xc K).c3⟩ := by
    dsimp only [row4NToRow4]; rfl
  rw [hrow0, hrow1, hrow2, hrow3]
  rfl

theorem natDiffAbs_eq (a b : ℕ) :
    ((natDiffAbs a b : ℕ) : ℤ) = |(a : ℤ) - (b : ℤ)| := by
  dsimp only [natDiffAbs]; split_ifs with h
  · rw [Nat.ble_eq] at h; rw [Nat.sub_eq, abs_of_nonpos (by omega)]; zify [h]; ring
  · rw [Nat.ble_eq, not_le] at h; rw [Nat.sub_eq, abs_of_nonneg (by omega)]; zify [h.le]

theorem leafBoundsN_sound {p : Poly33} {pPos pNeg : Poly33N}
    (hp : poly33NToPoly33 pPos pNeg = p)
    {ix iy K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2 K6 : ℕ}
    (hK : 0 < K) (hK2 : K2 = K * K) (hK3 : K3 = K2 * K) (hK6 : K6 = K * K * K * K * K * K)
    (h2x : two_xc = 2 * (2 * ix + 1)) (h3x : three_xc = 3 * (2 * ix + 1))
    (h3x2 : three_xc2 = 3 * (2 * ix + 1) * (2 * ix + 1))
    (h2y : two_yc = 2 * (2 * iy + 1)) (h3y : three_yc = 3 * (2 * iy + 1))
    (h3y2 : three_yc2 = 3 * (2 * iy + 1) * (2 * iy + 1))
    {ξ η val : ℝ} {sh : Bool × ℕ} {err : ℕ}
    (hξ0 : (2 * (ix : ℝ)) / (K : ℝ) ≤ ξ) (hξ1 : ξ ≤ (2 * (ix : ℝ) + 2) / (K : ℝ))
    (hη0 : (2 * (iy : ℝ)) / (K : ℝ) ≤ η) (hη1 : η ≤ (2 * (iy : ℝ) + 2) / (K : ℝ))
    (habs : |val - (evalPoly33 p ξ η + (snToInt sh : ℝ))| ≤ (err : ℝ)) :
    let b := leafBoundsN pPos pNeg (2 * ix + 1) (2 * iy + 1)
      K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2 K6 sh err
    (snToInt b.1 : ℝ) ≤ val ∧ val ≤ (snToInt b.2 : ℝ) := by
  intro b
  dsimp only [b, leafBoundsN]
  set xc : ℕ := 2 * ix + 1
  set yc : ℕ := 2 * iy + 1
  set qP := shiftPoly33N pPos xc yc K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2
  set qN := shiftPoly33N pNeg xc yc K K2 K3 two_xc three_xc three_xc2 two_yc three_yc three_yc2
  have hsh := shiftPoly33N_eq pPos pNeg xc yc K K2 K3 two_xc three_xc three_xc2
    two_yc three_yc three_yc2 hK2 hK3 h2x h3x h3x2 h2y h3y h3y2
  rw [hp] at hsh
  set B := shiftPoly33 p (xc : ℤ) (yc : ℤ) (K : ℤ)
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hK6_pos : 0 < K6 := by rw [hK6]; positivity
  have hK6r : (0 : ℝ) < (K6 : ℝ) := by exact_mod_cast hK6_pos
  have hB_mid : (B.r0.c0 : ℝ) = (qP.r0.c0 : ℝ) - (qN.r0.c0 : ℝ) := by
    have h0 := congrArg (fun q : Poly33 => q.r0.c0) hsh
    dsimp only [poly33NToPoly33, row4NToRow4] at h0
    exact_mod_cast h0.symm
  have hB_rad : (poly33Rad B : ℝ) =
      ((Nat.add
        (Nat.add (Nat.add (natDiffAbs qP.r0.c1 qN.r0.c1) (natDiffAbs qP.r0.c2 qN.r0.c2))
          (Nat.add (natDiffAbs qP.r0.c3 qN.r0.c3) (natDiffAbs qP.r1.c0 qN.r1.c0)))
        (Nat.add
          (Nat.add (Nat.add (natDiffAbs qP.r1.c1 qN.r1.c1) (natDiffAbs qP.r1.c2 qN.r1.c2))
            (Nat.add (natDiffAbs qP.r1.c3 qN.r1.c3) (natDiffAbs qP.r2.c0 qN.r2.c0)))
          (Nat.add
            (Nat.add (Nat.add (natDiffAbs qP.r2.c1 qN.r2.c1) (natDiffAbs qP.r2.c2 qN.r2.c2))
              (Nat.add (natDiffAbs qP.r2.c3 qN.r2.c3) (natDiffAbs qP.r3.c0 qN.r3.c0)))
            (Nat.add (Nat.add (natDiffAbs qP.r3.c1 qN.r3.c1) (natDiffAbs qP.r3.c2 qN.r3.c2))
              (natDiffAbs qP.r3.c3 qN.r3.c3)))) : ℕ) : ℝ) := by
    have h0 := hsh.symm
    have hc : ∀ (rP rN : Row4N) (r : Row4), row4NToRow4 rP rN = r →
        ((r.c0 : ℤ) = (rP.c0 : ℤ) - (rN.c0 : ℤ) ∧
         (r.c1 : ℤ) = (rP.c1 : ℤ) - (rN.c1 : ℤ) ∧
         (r.c2 : ℤ) = (rP.c2 : ℤ) - (rN.c2 : ℤ) ∧
         (r.c3 : ℤ) = (rP.c3 : ℤ) - (rN.c3 : ℤ)) := by
      intro rP rN r h; cases r; cases h; exact ⟨rfl, rfl, rfl, rfl⟩
    have hr0 := congrArg Poly33.r0 h0
    have hr1 := congrArg Poly33.r1 h0
    have hr2 := congrArg Poly33.r2 h0
    have hr3 := congrArg Poly33.r3 h0
    rcases hc _ _ _ hr0.symm with ⟨c00, c01, c02, c03⟩
    rcases hc _ _ _ hr1.symm with ⟨c10, c11, c12, c13⟩
    rcases hc _ _ _ hr2.symm with ⟨c20, c21, c22, c23⟩
    rcases hc _ _ _ hr3.symm with ⟨c30, c31, c32, c33⟩
    have hz : poly33Rad B =
        ((Nat.add
          (Nat.add (Nat.add (natDiffAbs qP.r0.c1 qN.r0.c1) (natDiffAbs qP.r0.c2 qN.r0.c2))
            (Nat.add (natDiffAbs qP.r0.c3 qN.r0.c3) (natDiffAbs qP.r1.c0 qN.r1.c0)))
          (Nat.add
            (Nat.add (Nat.add (natDiffAbs qP.r1.c1 qN.r1.c1) (natDiffAbs qP.r1.c2 qN.r1.c2))
              (Nat.add (natDiffAbs qP.r1.c3 qN.r1.c3) (natDiffAbs qP.r2.c0 qN.r2.c0)))
            (Nat.add
              (Nat.add (Nat.add (natDiffAbs qP.r2.c1 qN.r2.c1) (natDiffAbs qP.r2.c2 qN.r2.c2))
                (Nat.add (natDiffAbs qP.r2.c3 qN.r2.c3) (natDiffAbs qP.r3.c0 qN.r3.c0)))
              (Nat.add (Nat.add (natDiffAbs qP.r3.c1 qN.r3.c1) (natDiffAbs qP.r3.c2 qN.r3.c2))
                (natDiffAbs qP.r3.c3 qN.r3.c3)))) : ℕ) : ℤ) := by
      simp only [poly33Rad, row4AbsSum, c01, c02, c03, c10, c11, c12, c13,
        c20, c21, c22, c23, c30, c31, c32, c33, Nat.add_eq]
      push_cast [natDiffAbs_eq]
      ring
    exact_mod_cast hz
  let u : ℝ := (K : ℝ) * ξ - ((xc : ℤ) : ℝ)
  let v : ℝ := (K : ℝ) * η - ((yc : ℤ) : ℝ)
  have hu : |u| ≤ 1 := by
    rw [abs_le]
    have hx0 : 2 * (ix : ℝ) ≤ (K : ℝ) * ξ := (div_le_iff₀' hKr).mp hξ0
    have hx1 : (K : ℝ) * ξ ≤ 2 * (ix : ℝ) + 2 := (le_div_iff₀' hKr).mp hξ1
    have hxc : ((xc : ℤ) : ℝ) = 2 * (ix : ℝ) + 1 := by dsimp [xc]; push_cast; ring
    constructor <;> linarith
  have hv : |v| ≤ 1 := by
    rw [abs_le]
    have hy0 : 2 * (iy : ℝ) ≤ (K : ℝ) * η := (div_le_iff₀' hKr).mp hη0
    have hy1 : (K : ℝ) * η ≤ 2 * (iy : ℝ) + 2 := (le_div_iff₀' hKr).mp hη1
    have hyc : ((yc : ℤ) : ℝ) = 2 * (iy : ℝ) + 1 := by dsimp [yc]; push_cast; ring
    constructor <;> linarith
  have hξ_eq : ξ = (((xc : ℤ) : ℝ) + u) / ((K : ℤ) : ℝ) := by
    dsimp [u]; push_cast; field_simp [hKr.ne']; ring
  have hη_eq : η = (((yc : ℤ) : ℝ) + v) / ((K : ℤ) : ℝ) := by
    dsimp [v]; push_cast; field_simp [hKr.ne']; ring
  have hev := evalPoly33_shiftPoly33 p (xc : ℤ) (yc : ℤ)
    (show ((K : ℤ) : ℝ) ≠ 0 by exact_mod_cast hK.ne') u v
  rw [← hξ_eq, ← hη_eq] at hev
  have hK6_eq : (K6 : ℝ) = ((K : ℤ) : ℝ) ^ 6 := by rw [hK6]; push_cast; ring
  have hrad := abs_le.mp (abs_evalPoly33_sub_le B hu hv)
  have hmid_lo : (B.r0.c0 : ℝ) - (poly33Rad B : ℝ) ≤ (K6 : ℝ) * evalPoly33 p ξ η := by
    rw [hK6_eq, ← hev]; exact sub_le_iff_le_add'.mpr (by linarith [hrad.1])
  have hmid_hi : (K6 : ℝ) * evalPoly33 p ξ η ≤ (B.r0.c0 : ℝ) + (poly33Rad B : ℝ) := by
    rw [hK6_eq, ← hev]; linarith [hrad.2]
  have hf := snFdiv_mul_le (midPos := qP.r0.c0) (midNeg := qN.r0.c0)
    (rad := Nat.add
      (Nat.add (Nat.add (natDiffAbs qP.r0.c1 qN.r0.c1) (natDiffAbs qP.r0.c2 qN.r0.c2))
        (Nat.add (natDiffAbs qP.r0.c3 qN.r0.c3) (natDiffAbs qP.r1.c0 qN.r1.c0)))
      (Nat.add
        (Nat.add (Nat.add (natDiffAbs qP.r1.c1 qN.r1.c1) (natDiffAbs qP.r1.c2 qN.r1.c2))
          (Nat.add (natDiffAbs qP.r1.c3 qN.r1.c3) (natDiffAbs qP.r2.c0 qN.r2.c0)))
        (Nat.add
          (Nat.add (Nat.add (natDiffAbs qP.r2.c1 qN.r2.c1) (natDiffAbs qP.r2.c2 qN.r2.c2))
            (Nat.add (natDiffAbs qP.r2.c3 qN.r2.c3) (natDiffAbs qP.r3.c0 qN.r3.c0)))
          (Nat.add (Nat.add (natDiffAbs qP.r3.c1 qN.r3.c1) (natDiffAbs qP.r3.c2 qN.r3.c2))
            (natDiffAbs qP.r3.c3 qN.r3.c3))))) hK6_pos
  have hc := le_snCdiv_mul (midPos := qP.r0.c0) (midNeg := qN.r0.c0)
    (rad := Nat.add
      (Nat.add (Nat.add (natDiffAbs qP.r0.c1 qN.r0.c1) (natDiffAbs qP.r0.c2 qN.r0.c2))
        (Nat.add (natDiffAbs qP.r0.c3 qN.r0.c3) (natDiffAbs qP.r1.c0 qN.r1.c0)))
      (Nat.add
        (Nat.add (Nat.add (natDiffAbs qP.r1.c1 qN.r1.c1) (natDiffAbs qP.r1.c2 qN.r1.c2))
          (Nat.add (natDiffAbs qP.r1.c3 qN.r1.c3) (natDiffAbs qP.r2.c0 qN.r2.c0)))
        (Nat.add
          (Nat.add (Nat.add (natDiffAbs qP.r2.c1 qN.r2.c1) (natDiffAbs qP.r2.c2 qN.r2.c2))
            (Nat.add (natDiffAbs qP.r2.c3 qN.r2.c3) (natDiffAbs qP.r3.c0 qN.r3.c0)))
          (Nat.add (Nat.add (natDiffAbs qP.r3.c1 qN.r3.c1) (natDiffAbs qP.r3.c2 qN.r3.c2))
            (natDiffAbs qP.r3.c3 qN.r3.c3))))) hK6_pos
  rw [← hB_rad, ← hB_mid] at hf hc
  have hlo : (snToInt (snFdiv qP.r0.c0 qN.r0.c0 _ K6) : ℝ) ≤ evalPoly33 p ξ η :=
    le_of_mul_le_mul_right (by linarith [hf, hmid_lo]) hK6r
  have hhi : evalPoly33 p ξ η ≤ (snToInt (snCdiv qP.r0.c0 qN.r0.c0 _ K6) : ℝ) :=
    le_of_mul_le_mul_right (by linarith [hmid_hi, hc]) hK6r
  have ha := abs_le.mp habs
  constructor
  · rw [snToInt_add, snToInt_add, snToInt_true]; push_cast; linarith
  · rw [snToInt_add, snToInt_add, snToInt_false]; push_cast; linarith

theorem mulRange_sn_le {a1 b1 a2 b2 : Bool × ℕ} {x y : ℝ}
    (hx1 : (snToInt a1 : ℝ) ≤ x) (hx2 : x ≤ (snToInt b1 : ℝ))
    (hy1 : (snToInt a2 : ℝ) ≤ y) (hy2 : y ≤ (snToInt b2 : ℝ)) :
    (snToInt (snMin (snMin (snMul a1 a2) (snMul a1 b2))
      (snMin (snMul b1 a2) (snMul b1 b2))) : ℝ) ≤ x * y ∧
    x * y ≤ (snToInt (snMax (snMax (snMul a1 a2) (snMul a1 b2))
      (snMax (snMul b1 a2) (snMul b1 b2))) : ℝ) := by
  have hx_decomp : ∃ t ∈ Set.Icc (0 : ℝ) 1,
      x = (1 - t) * (snToInt a1 : ℝ) + t * (snToInt b1 : ℝ) := by
    rcases eq_or_lt_of_le (hx1.trans hx2) with heq | hlt
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
    · refine ⟨(x - snToInt a1) / (snToInt b1 - snToInt a1),
        ⟨div_nonneg (sub_nonneg.mpr hx1) (sub_pos.mpr hlt).le,
         (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)⟩, ?_⟩
      field_simp [(sub_pos.mpr hlt).ne']; ring
  have hy_decomp : ∃ s ∈ Set.Icc (0 : ℝ) 1,
      y = (1 - s) * (snToInt a2 : ℝ) + s * (snToInt b2 : ℝ) := by
    rcases eq_or_lt_of_le (hy1.trans hy2) with heq | hlt
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
    · refine ⟨(y - snToInt a2) / (snToInt b2 - snToInt a2),
        ⟨div_nonneg (sub_nonneg.mpr hy1) (sub_pos.mpr hlt).le,
         (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)⟩, ?_⟩
      field_simp [(sub_pos.mpr hlt).ne']; ring
  rcases hx_decomp with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rcases hy_decomp with ⟨s, ⟨hs0, hs1⟩, rfl⟩
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have hsum : (1 - t) * (1 - s) + (1 - t) * s + t * (1 - s) + t * s = 1 := by ring
  have hexp : ((1 - t) * (snToInt a1 : ℝ) + t * (snToInt b1 : ℝ)) *
      ((1 - s) * (snToInt a2 : ℝ) + s * (snToInt b2 : ℝ)) =
      ((1 - t) * (1 - s)) * ((snToInt a1 : ℝ) * (snToInt a2 : ℝ)) +
      ((1 - t) * s) * ((snToInt a1 : ℝ) * (snToInt b2 : ℝ)) +
      (t * (1 - s)) * ((snToInt b1 : ℝ) * (snToInt a2 : ℝ)) +
      (t * s) * ((snToInt b1 : ℝ) * (snToInt b2 : ℝ)) := by ring
  rw [hexp]
  rw [snMin_eq, snMin_eq, snMin_eq, snMax_eq, snMax_eq, snMax_eq,
    snToInt_mul, snToInt_mul, snToInt_mul, snToInt_mul]
  simp only [Int.cast_min, Int.cast_max, Int.cast_mul]
  have w1 : 0 ≤ (1 - t) * (1 - s) := mul_nonneg h1t h1s
  have w2 : 0 ≤ (1 - t) * s := mul_nonneg h1t hs0
  have w3 : 0 ≤ t * (1 - s) := mul_nonneg ht0 h1s
  have w4 : 0 ≤ t * s := mul_nonneg ht0 hs0
  have m1 : min (min ((snToInt a1 : ℝ) * (snToInt a2 : ℝ))
        ((snToInt a1 : ℝ) * (snToInt b2 : ℝ)))
      (min ((snToInt b1 : ℝ) * (snToInt a2 : ℝ)) ((snToInt b1 : ℝ) * (snToInt b2 : ℝ))) ≤
      (snToInt a1 : ℝ) * (snToInt a2 : ℝ) :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have m2 : min (min ((snToInt a1 : ℝ) * (snToInt a2 : ℝ))
        ((snToInt a1 : ℝ) * (snToInt b2 : ℝ)))
      (min ((snToInt b1 : ℝ) * (snToInt a2 : ℝ)) ((snToInt b1 : ℝ) * (snToInt b2 : ℝ))) ≤
      (snToInt a1 : ℝ) * (snToInt b2 : ℝ) :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have m3 : min (min ((snToInt a1 : ℝ) * (snToInt a2 : ℝ))
        ((snToInt a1 : ℝ) * (snToInt b2 : ℝ)))
      (min ((snToInt b1 : ℝ) * (snToInt a2 : ℝ)) ((snToInt b1 : ℝ) * (snToInt b2 : ℝ))) ≤
      (snToInt b1 : ℝ) * (snToInt a2 : ℝ) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have m4 : min (min ((snToInt a1 : ℝ) * (snToInt a2 : ℝ))
        ((snToInt a1 : ℝ) * (snToInt b2 : ℝ)))
      (min ((snToInt b1 : ℝ) * (snToInt a2 : ℝ)) ((snToInt b1 : ℝ) * (snToInt b2 : ℝ))) ≤
      (snToInt b1 : ℝ) * (snToInt b2 : ℝ) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have M1 : (snToInt a1 : ℝ) * (snToInt a2 : ℝ) ≤
      max (max ((snToInt a1 : ℝ) * (snToInt a2 : ℝ)) ((snToInt a1 : ℝ) * (snToInt b2 : ℝ)))
        (max ((snToInt b1 : ℝ) * (snToInt a2 : ℝ)) ((snToInt b1 : ℝ) * (snToInt b2 : ℝ))) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have M2 : (snToInt a1 : ℝ) * (snToInt b2 : ℝ) ≤
      max (max ((snToInt a1 : ℝ) * (snToInt a2 : ℝ)) ((snToInt a1 : ℝ) * (snToInt b2 : ℝ)))
        (max ((snToInt b1 : ℝ) * (snToInt a2 : ℝ)) ((snToInt b1 : ℝ) * (snToInt b2 : ℝ))) :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have M3 : (snToInt b1 : ℝ) * (snToInt a2 : ℝ) ≤
      max (max ((snToInt a1 : ℝ) * (snToInt a2 : ℝ)) ((snToInt a1 : ℝ) * (snToInt b2 : ℝ)))
        (max ((snToInt b1 : ℝ) * (snToInt a2 : ℝ)) ((snToInt b1 : ℝ) * (snToInt b2 : ℝ))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have M4 : (snToInt b1 : ℝ) * (snToInt b2 : ℝ) ≤
      max (max ((snToInt a1 : ℝ) * (snToInt a2 : ℝ)) ((snToInt a1 : ℝ) * (snToInt b2 : ℝ)))
        (max ((snToInt b1 : ℝ) * (snToInt a2 : ℝ)) ((snToInt b1 : ℝ) * (snToInt b2 : ℝ))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  constructor
  · calc _ = min (min ((snToInt a1 : ℝ) * (snToInt a2 : ℝ))
            ((snToInt a1 : ℝ) * (snToInt b2 : ℝ)))
          (min ((snToInt b1 : ℝ) * (snToInt a2 : ℝ)) ((snToInt b1 : ℝ) * (snToInt b2 : ℝ))) *
          ((1 - t) * (1 - s) + (1 - t) * s + t * (1 - s) + t * s) := by rw [hsum, mul_one]
      _ ≤ _ := by nlinarith
  · calc _ ≤ max (max ((snToInt a1 : ℝ) * (snToInt a2 : ℝ))
            ((snToInt a1 : ℝ) * (snToInt b2 : ℝ)))
          (max ((snToInt b1 : ℝ) * (snToInt a2 : ℝ)) ((snToInt b1 : ℝ) * (snToInt b2 : ℝ))) *
          ((1 - t) * (1 - s) + (1 - t) * s + t * (1 - s) + t * s) := by nlinarith
      _ = _ := by rw [hsum, mul_one]

end Papers.arxiv_2305_18471
