module

public import Papers.arxiv_2312_01683.Defs
public import Papers.arxiv_2312_01683.Copositivity3D
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisheng Song, Jinjie Liu, "Copositivity
   criteria of a class of fourth order 3-dimensional symmetric tensors", arXiv:2312.01683,
   https://arxiv.org/abs/2312.01683. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Sections 3.3 and 3.4: General 4th-Order 3D Symmetric Tensors and Ternary Quartic Inequalities

Formalizes Sections 3.3 and 3.4 of Song and Liu (`arXiv:2312.01683v3`, `main.tex:549-663`):
- **Section 3.3 (`main.tex:552-589`)**: Diagonal rescaling `rescale4D3`, equivalence of
  (strict) copositivity between `T` and `rescale4D3 T`, and **Theorems 3.9, 3.10, and 3.11**
  (`t_{iiii} > 0`).
- **Section 3.4 (`main.tex:590-662`)**:
  * **Theorem 3.12 (i)–(vii)** (`\label{thm:312}`): strict ternary quartic inequalities on
    `ℝ³₊ \ {0}`, including both expanded and compact forms plus the counterexample `x = (1, 1, 0)`
    to the parenthetical typo in (v)–(vii).
  * **Theorem 3.13 (a)–(d)** (`\label{thm:313}`): non-strict ternary quartic inequalities on `ℝ³₊`
    with exact equality `↔` characterizations, plus the counterexample `x = (10, 1, 10)` to the
    expanded-form typo in (d).
  * **Theorem 3.14 (e)–(g)** (`\label{thm:314}`): non-strict ternary quartic inequalities on `ℝ³₊`
    with exact equality `↔` characterizations, plus the counterexample `x = (1, 0, 1)` to the
    equality-condition typo in (f).
- Intended-domain non-vacuity witnesses on `CubicTensor 4 3 ℝ`.
-/

@[expose] public section

namespace Papers.arxiv_2312_01683

open CubicTensor Matrix

/-! ### Additional Ternary Quartic Polynomials for Section 3.3 and Theorem 3.12 -/

/-- The ternary quartic polynomial
`P_E(x₁, x₂, x₃) = (x₁ + x₂ + x₃)⁴ - 12(x₁²x₂² + x₁²x₃² + x₂²x₃² + 2x₁²x₂x₃)`
appearing in Corollary 3.2, Theorem 3.9(1), and Theorem 3.12(ii)–(iv) (`main.tex:602-610`). -/
def polyE (x1 x2 x3 : ℝ) : ℝ :=
  (x1 + x2 + x3) ^ 4 -
    12 * (x1 ^ 2 * x2 ^ 2 + x1 ^ 2 * x3 ^ 2 + x2 ^ 2 * x3 ^ 2 + 2 * x1 ^ 2 * x2 * x3)

theorem polyE_expanded (x1 x2 x3 : ℝ) :
    polyE x1 x2 x3 =
      x1 ^ 4 + x2 ^ 4 + x3 ^ 4 -
      6 * x1 ^ 2 * x2 ^ 2 - 6 * x1 ^ 2 * x3 ^ 2 - 6 * x2 ^ 2 * x3 ^ 2 +
      4 * x1 ^ 3 * x2 + 4 * x1 ^ 3 * x3 + 4 * x1 * x2 ^ 3 +
      4 * x1 * x3 ^ 3 + 4 * x2 ^ 3 * x3 + 4 * x2 * x3 ^ 3 -
      12 * x1 ^ 2 * x2 * x3 + 12 * x1 * x2 ^ 2 * x3 + 12 * x1 * x2 * x3 ^ 2 := by
  unfold polyE; ring

theorem polyE_sos (x1 x2 x3 : ℝ) :
    polyE x1 x2 x3 =
      x1 ^ 4 + (1 / 4) * (x2 + x3) ^ 4 +
      x1 * (x2 + x3) * ((2 * x1 - (3 / 2) * (x2 + x3)) ^ 2 + (7 / 4) * (x2 + x3) ^ 2) +
      (3 / 4) * (x2 - x3) ^ 2 * ((x2 + x3) ^ 2 + 4 * x2 * x3) := by
  unfold polyE; ring

theorem polyE_pos {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hne : ¬(x1 = 0 ∧ x2 = 0 ∧ x3 = 0)) :
    0 < polyE x1 x2 x3 := by
  rw [polyE_sos]
  have hmain : 0 < x1 ^ 4 + (1 / 4) * (x2 + x3) ^ 4 := by
    by_contra hle
    push Not at hle
    have h1 : x1 ^ 4 = 0 := by
      nlinarith [pow_nonneg hx1 4, pow_nonneg (add_nonneg hx2 hx3) 4]
    have h23 : (x2 + x3) ^ 4 = 0 := by
      nlinarith [pow_nonneg hx1 4, pow_nonneg (add_nonneg hx2 hx3) 4]
    have hx10 : x1 = 0 := eq_zero_of_pow_eq_zero h1
    have h230 : x2 + x3 = 0 := eq_zero_of_pow_eq_zero h23
    exact hne ⟨hx10, by linarith, by linarith⟩
  have hrest1 : 0 ≤ x1 * (x2 + x3) *
      ((2 * x1 - (3 / 2) * (x2 + x3)) ^ 2 + (7 / 4) * (x2 + x3) ^ 2) := by positivity
  have hrest2 : 0 ≤ (3 / 4) * (x2 - x3) ^ 2 * ((x2 + x3) ^ 2 + 4 * x2 * x3) := by positivity
  linarith

/-- The ternary quartic polynomial `P_F(x₁, x₂, x₃)` appearing in Theorem 3.3(2),
Theorem 3.11(1), and Theorem 3.12(v)–(vii) (`main.tex:407, 611-620`). -/
def polyF (x1 x2 x3 : ℝ) : ℝ :=
  x1 ^ 4 + x2 ^ 4 + x3 ^ 4 -
  6 * x1 ^ 2 * x2 ^ 2 + 6 * x1 ^ 2 * x3 ^ 2 - 6 * x2 ^ 2 * x3 ^ 2 +
  4 * x1 ^ 3 * x2 + 4 * x1 ^ 3 * x3 + 4 * x1 * x2 ^ 3 +
  4 * x1 * x3 ^ 3 + 4 * x2 ^ 3 * x3 + 4 * x2 * x3 ^ 3 -
  12 * x1 ^ 2 * x2 * x3 + 12 * x1 * x2 ^ 2 * x3 - 12 * x1 * x2 * x3 ^ 2

theorem polyF_compact_repaired (x1 x2 x3 : ℝ) :
    polyF x1 x2 x3 =
      (x1 - x2 + x3) ^ 4 - 12 * (x1 ^ 2 * x2 ^ 2 + x2 ^ 2 * x3 ^ 2) +
        8 * (x1 ^ 3 * x2 + x1 * x2 ^ 3 + x2 ^ 3 * x3 + x2 * x3 ^ 3) := by
  unfold polyF; ring

theorem polyF_sos_ge (x1 x2 x3 : ℝ) :
    polyF x1 x2 x3 =
      x2 ^ 4 + (x1 + x3) ^ 4 +
      x2 * (x1 + x3) *
        ((2 * x2 - (3 / 2) * (x1 + x3)) ^ 2 + (7 / 4) * (x1 + x3) ^ 2) +
      24 * x1 * x3 * x2 * (x2 - (x1 + x3)) := by
  unfold polyF; ring

theorem polyF_sos_le (x1 x2 x3 : ℝ) :
    polyF x1 x2 x3 =
      ((x1 + x3) ^ 2 - x2 * (x1 + x3) - (1 / 2) * x2 ^ 2) ^ 2 +
      3 * x2 ^ 3 * (x1 + x3) + (3 / 4) * x2 ^ 4 +
      6 * (x1 - x3) ^ 2 * x2 * ((x1 + x3) - x2) := by
  unfold polyF; ring

theorem polyF_pos {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hne : ¬(x1 = 0 ∧ x2 = 0 ∧ x3 = 0)) :
    0 < polyF x1 x2 x3 := by
  rcases le_total (x1 + x3) x2 with hge | hle
  · rw [polyF_sos_ge]
    have hsub : 0 ≤ x2 - (x1 + x3) := sub_nonneg.mpr hge
    have hx2_pos : 0 < x2 := by
      by_contra h0
      push Not at h0
      exact hne ⟨by linarith, by linarith, by linarith⟩
    have hmain : 0 < x2 ^ 4 := pow_pos hx2_pos 4
    have hrest : 0 ≤ (x1 + x3) ^ 4 +
        x2 * (x1 + x3) *
          ((2 * x2 - (3 / 2) * (x1 + x3)) ^ 2 + (7 / 4) * (x1 + x3) ^ 2) +
        24 * x1 * x3 * x2 * (x2 - (x1 + x3)) := by positivity
    linarith
  · rw [polyF_sos_le]
    have hsub : 0 ≤ (x1 + x3) - x2 := sub_nonneg.mpr hle
    rcases eq_or_lt_of_le hx2 with rfl | hx2_pos
    · have hs_pos : 0 < x1 + x3 := by
        by_contra h0
        push Not at h0
        exact hne ⟨by linarith, rfl, by linarith⟩
      have hsq : 0 < ((x1 + x3) ^ 2 - 0 * (x1 + x3) - (1 / 2) * 0 ^ 2) ^ 2 := by
        simp only [zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero]
        exact pow_pos (pow_pos hs_pos 2) 2
      linarith
    · have hmain : 0 < (3 / 4) * x2 ^ 4 := by positivity
      have hrest : 0 ≤ ((x1 + x3) ^ 2 - x2 * (x1 + x3) - (1 / 2) * x2 ^ 2) ^ 2 +
          3 * x2 ^ 3 * (x1 + x3) + 6 * (x1 - x3) ^ 2 * x2 * ((x1 + x3) - x2) := by positivity
      linarith

/-! ### Section 3.3: Diagonal Rescaling and Theorems 3.9, 3.10, 3.11 (`main.tex:552-589`) -/

/-- Fourth-root diagonal scaling factor `d_i = (T ![i, i, i, i]) ^ (1 / 4)` (`main.tex:556`). -/
noncomputable def diagScale4D3 (T : CubicTensor 4 3 ℝ) (i : Fin 3) : ℝ :=
  (T ![i, i, i, i]) ^ (1 / 4 : ℝ)

/-- Diagonally rescaled 4th-order 3-dimensional tensor `T'` with unit diagonal entries
(`main.tex:552-555`). -/
noncomputable def rescale4D3 (T : CubicTensor 4 3 ℝ) : CubicTensor 4 3 ℝ :=
  fun idx ↦ T idx / ∏ r : Fin 4, diagScale4D3 T (idx r)

theorem IsSymmetric.rescale4D3 {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric) :
    (Papers.arxiv_2312_01683.rescale4D3 T).IsSymmetric := by
  intro π idx
  simp only [Papers.arxiv_2312_01683.rescale4D3, hT π idx]
  congr 1
  exact Equiv.prod_comp π (fun r ↦ diagScale4D3 T (idx r))

/-- Rescaling identity `T' x^4 = T y^4` for `x_i = t_{iiii}^{1/4} y_i` (`main.tex:556-561`). -/
theorem homogForm_rescale4D3_mul (T : CubicTensor 4 3 ℝ)
    (hpos : ∀ i : Fin 3, 0 < T ![i, i, i, i]) (y : Fin 3 → ℝ) :
    (rescale4D3 T).homogForm (fun i ↦ diagScale4D3 T i * y i) = T.homogForm y := by
  have hd : ∀ i : Fin 3, diagScale4D3 T i ≠ 0 := fun i ↦
    (Real.rpow_pos_of_pos (hpos i) _).ne'
  simp only [homogForm_def, rescale4D3, Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hprod : ∏ r : Fin 4, diagScale4D3 T (idx r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ ↦ hd (idx r)
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ hprod]

/-- Inverse rescaling identity `T (x / d)^4 = T' x^4` (`main.tex:556-561`). -/
theorem homogForm_rescale4D3_div (T : CubicTensor 4 3 ℝ)
    (hpos : ∀ i : Fin 3, 0 < T ![i, i, i, i]) (x : Fin 3 → ℝ) :
    T.homogForm (fun i ↦ x i / diagScale4D3 T i) = (rescale4D3 T).homogForm x := by
  rw [← homogForm_rescale4D3_mul T hpos]
  congr 1
  funext i
  exact mul_div_cancel₀ (x i) (Real.rpow_pos_of_pos (hpos i) _).ne'

/-- Copositivity of `T` is equivalent to copositivity of `rescale4D3 T` (`main.tex:562`). -/
theorem isCopositive_iff_rescale4D3 (T : CubicTensor 4 3 ℝ)
    (hpos : ∀ i : Fin 3, 0 < T ![i, i, i, i]) :
    T.IsCopositive ↔ (rescale4D3 T).IsCopositive := by
  constructor
  · intro hcop x hx
    rw [← homogForm_rescale4D3_div T hpos x]
    exact hcop _ fun i ↦ div_nonneg (hx i) (Real.rpow_pos_of_pos (hpos i) _).le
  · intro hcop y hy
    rw [← homogForm_rescale4D3_mul T hpos y]
    exact hcop _ fun i ↦ mul_nonneg (Real.rpow_pos_of_pos (hpos i) _).le (hy i)

/-- Strict copositivity of `T` is equivalent to strict copositivity of `rescale4D3 T`
(`main.tex:562`). -/
theorem isStrictlyCopositive_iff_rescale4D3 (T : CubicTensor 4 3 ℝ)
    (hpos : ∀ i : Fin 3, 0 < T ![i, i, i, i]) :
    T.IsStrictlyCopositive ↔ (rescale4D3 T).IsStrictlyCopositive := by
  constructor
  · intro hscop x hx hne
    rw [← homogForm_rescale4D3_div T hpos x]
    refine hscop _ (fun i ↦ div_nonneg (hx i) (Real.rpow_pos_of_pos (hpos i) _).le) ?_
    intro hzero
    apply hne
    funext i
    have hi := congrFun hzero i
    dsimp at hi
    exact (div_eq_zero_iff.mp hi).resolve_right (Real.rpow_pos_of_pos (hpos i) _).ne'
  · intro hscop y hy hne
    rw [← homogForm_rescale4D3_mul T hpos y]
    refine hscop _ (fun i ↦ mul_nonneg (Real.rpow_pos_of_pos (hpos i) _).le (hy i)) ?_
    intro hzero
    apply hne
    funext i
    have hi := congrFun hzero i
    dsimp at hi
    exact (mul_eq_zero.mp hi).resolve_left (Real.rpow_pos_of_pos (hpos i) _).ne'

private lemma rpow_quarter_pow_four {a : ℝ} (ha : 0 < a) :
    (a ^ (1 / 4 : ℝ)) ^ 4 = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
  norm_num

private lemma rpow_quarter_sq_mul_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a ^ (1 / 4 : ℝ)) ^ 2 * (b ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (a * b) := by
  rw [Real.sqrt_eq_rpow, Real.mul_rpow ha.le hb.le, ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le]
  norm_num

private lemma rpow_quarter_cube {a : ℝ} (ha : 0 < a) :
    (a ^ (1 / 4 : ℝ)) ^ 3 = a ^ (3 / 4 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
  norm_num

private lemma rescale4D3_diag_eq_one {T : CubicTensor 4 3 ℝ}
    (hpos : ∀ i : Fin 3, 0 < T ![i, i, i, i]) (i : Fin 3) :
    (rescale4D3 T) ![i, i, i, i] = 1 := by
  simp only [rescale4D3, diagScale4D3, Fin.prod_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hpow : (T ![i, i, i, i] ^ (1 / 4 : ℝ)) * (T ![i, i, i, i] ^ (1 / 4 : ℝ)) *
      (T ![i, i, i, i] ^ (1 / 4 : ℝ)) * (T ![i, i, i, i] ^ (1 / 4 : ℝ)) = T ![i, i, i, i] := by
    calc (T ![i, i, i, i] ^ (1 / 4 : ℝ)) * (T ![i, i, i, i] ^ (1 / 4 : ℝ)) *
        (T ![i, i, i, i] ^ (1 / 4 : ℝ)) * (T ![i, i, i, i] ^ (1 / 4 : ℝ))
      _ = (T ![i, i, i, i] ^ (1 / 4 : ℝ)) ^ 4 := by ring
      _ = T ![i, i, i, i] := rpow_quarter_pow_four (hpos i)
  rw [hpow, div_self (hpos i).ne']

private lemma rescale4D3_iijj_ge {T : CubicTensor 4 3 ℝ}
    (hpos : ∀ i : Fin 3, 0 < T ![i, i, i, i]) {i j : Fin 3} {c : ℝ}
    (h : c * Real.sqrt (T ![i, i, i, i] * T ![j, j, j, j]) ≤ T ![i, i, j, j]) :
    c ≤ (rescale4D3 T) ![i, i, j, j] := by
  simp only [rescale4D3, diagScale4D3, Fin.prod_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hden_eq : (T ![i, i, i, i] ^ (1 / 4 : ℝ)) * (T ![i, i, i, i] ^ (1 / 4 : ℝ)) *
      (T ![j, j, j, j] ^ (1 / 4 : ℝ)) * (T ![j, j, j, j] ^ (1 / 4 : ℝ)) =
      Real.sqrt (T ![i, i, i, i] * T ![j, j, j, j]) := by
    calc (T ![i, i, i, i] ^ (1 / 4 : ℝ)) * (T ![i, i, i, i] ^ (1 / 4 : ℝ)) *
        (T ![j, j, j, j] ^ (1 / 4 : ℝ)) * (T ![j, j, j, j] ^ (1 / 4 : ℝ))
      _ = (T ![i, i, i, i] ^ (1 / 4 : ℝ)) ^ 2 * (T ![j, j, j, j] ^ (1 / 4 : ℝ)) ^ 2 := by ring
      _ = Real.sqrt (T ![i, i, i, i] * T ![j, j, j, j]) :=
        rpow_quarter_sq_mul_sq (hpos i) (hpos j)
  rw [hden_eq, le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos (hpos i) (hpos j)))]
  exact h

private lemma rescale4D3_iiij_ge {T : CubicTensor 4 3 ℝ}
    (hpos : ∀ i : Fin 3, 0 < T ![i, i, i, i]) {i j : Fin 3} {c : ℝ}
    (h : c * (T ![i, i, i, i] ^ (3 / 4 : ℝ) * T ![j, j, j, j] ^ (1 / 4 : ℝ)) ≤ T ![i, i, i, j]) :
    c ≤ (rescale4D3 T) ![i, i, i, j] := by
  simp only [rescale4D3, diagScale4D3, Fin.prod_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hden_eq : (T ![i, i, i, i] ^ (1 / 4 : ℝ)) * (T ![i, i, i, i] ^ (1 / 4 : ℝ)) *
      (T ![i, i, i, i] ^ (1 / 4 : ℝ)) * (T ![j, j, j, j] ^ (1 / 4 : ℝ)) =
      T ![i, i, i, i] ^ (3 / 4 : ℝ) * T ![j, j, j, j] ^ (1 / 4 : ℝ) := by
    calc (T ![i, i, i, i] ^ (1 / 4 : ℝ)) * (T ![i, i, i, i] ^ (1 / 4 : ℝ)) *
        (T ![i, i, i, i] ^ (1 / 4 : ℝ)) * (T ![j, j, j, j] ^ (1 / 4 : ℝ))
      _ = (T ![i, i, i, i] ^ (1 / 4 : ℝ)) ^ 3 * T ![j, j, j, j] ^ (1 / 4 : ℝ) := by ring
      _ = T ![i, i, i, i] ^ (3 / 4 : ℝ) * T ![j, j, j, j] ^ (1 / 4 : ℝ) := by
        rw [rpow_quarter_cube (hpos i)]
  have hden_pos : 0 < T ![i, i, i, i] ^ (3 / 4 : ℝ) * T ![j, j, j, j] ^ (1 / 4 : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos (hpos i) _) (Real.rpow_pos_of_pos (hpos j) _)
  rw [hden_eq, le_div_iff₀ hden_pos]
  exact h

private lemma rpow_quarter_sq_mul_two {a b c : ℝ} (ha : 0 < a) :
    (a ^ (1 / 4 : ℝ)) ^ 2 * b ^ (1 / 4 : ℝ) * c ^ (1 / 4 : ℝ) =
      a ^ (1 / 2 : ℝ) * b ^ (1 / 4 : ℝ) * c ^ (1 / 4 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
  norm_num

private lemma rescale4D3_1123_ge {T : CubicTensor 4 3 ℝ}
    (hpos : ∀ i : Fin 3, 0 < T ![i, i, i, i]) {c : ℝ}
    (h : c * (T ![0, 0, 0, 0] ^ (1 / 2 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
      T ![2, 2, 2, 2] ^ (1 / 4 : ℝ)) ≤ T ![0, 0, 1, 2]) :
    c ≤ (rescale4D3 T) ![0, 0, 1, 2] := by
  simp only [rescale4D3, diagScale4D3, Fin.prod_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hden : (T ![0, 0, 0, 0] ^ (1 / 4 : ℝ)) * (T ![0, 0, 0, 0] ^ (1 / 4 : ℝ)) *
      (T ![1, 1, 1, 1] ^ (1 / 4 : ℝ)) * (T ![2, 2, 2, 2] ^ (1 / 4 : ℝ)) =
      T ![0, 0, 0, 0] ^ (1 / 2 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
        T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) := by
    calc (T ![0, 0, 0, 0] ^ (1 / 4 : ℝ)) * (T ![0, 0, 0, 0] ^ (1 / 4 : ℝ)) *
        (T ![1, 1, 1, 1] ^ (1 / 4 : ℝ)) * (T ![2, 2, 2, 2] ^ (1 / 4 : ℝ))
      _ = (T ![0, 0, 0, 0] ^ (1 / 4 : ℝ)) ^ 2 * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) := by ring
      _ = _ := rpow_quarter_sq_mul_two (hpos 0)
  have hdpos : 0 < T ![0, 0, 0, 0] ^ (1 / 2 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
      T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (hpos 0) _) (Real.rpow_pos_of_pos (hpos 1) _))
      (Real.rpow_pos_of_pos (hpos 2) _)
  rw [hden, le_div_iff₀ hdpos]
  exact h

private lemma rescale4D3_1223_ge {T : CubicTensor 4 3 ℝ}
    (hpos : ∀ i : Fin 3, 0 < T ![i, i, i, i]) {c : ℝ}
    (h : c * (T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 2 : ℝ) *
      T ![2, 2, 2, 2] ^ (1 / 4 : ℝ)) ≤ T ![0, 1, 1, 2]) :
    c ≤ (rescale4D3 T) ![0, 1, 1, 2] := by
  simp only [rescale4D3, diagScale4D3, Fin.prod_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hden : (T ![0, 0, 0, 0] ^ (1 / 4 : ℝ)) * (T ![1, 1, 1, 1] ^ (1 / 4 : ℝ)) *
      (T ![1, 1, 1, 1] ^ (1 / 4 : ℝ)) * (T ![2, 2, 2, 2] ^ (1 / 4 : ℝ)) =
      T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 2 : ℝ) *
        T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) := by
    have hq := rpow_quarter_sq_mul_two (b := T ![0, 0, 0, 0]) (c := T ![2, 2, 2, 2]) (hpos 1)
    linear_combination hq
  have hdpos : 0 < T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 2 : ℝ) *
      T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (hpos 0) _) (Real.rpow_pos_of_pos (hpos 1) _))
      (Real.rpow_pos_of_pos (hpos 2) _)
  rw [hden, le_div_iff₀ hdpos]
  exact h

private lemma rescale4D3_1233_ge {T : CubicTensor 4 3 ℝ}
    (hpos : ∀ i : Fin 3, 0 < T ![i, i, i, i]) {c : ℝ}
    (h : c * (T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
      T ![2, 2, 2, 2] ^ (1 / 2 : ℝ)) ≤ T ![0, 1, 2, 2]) :
    c ≤ (rescale4D3 T) ![0, 1, 2, 2] := by
  simp only [rescale4D3, diagScale4D3, Fin.prod_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hden : (T ![0, 0, 0, 0] ^ (1 / 4 : ℝ)) * (T ![1, 1, 1, 1] ^ (1 / 4 : ℝ)) *
      (T ![2, 2, 2, 2] ^ (1 / 4 : ℝ)) * (T ![2, 2, 2, 2] ^ (1 / 4 : ℝ)) =
      T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
        T ![2, 2, 2, 2] ^ (1 / 2 : ℝ) := by
    have hq := rpow_quarter_sq_mul_two (b := T ![0, 0, 0, 0]) (c := T ![1, 1, 1, 1]) (hpos 2)
    linear_combination hq
  have hdpos : 0 < T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
      T ![2, 2, 2, 2] ^ (1 / 2 : ℝ) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (hpos 0) _) (Real.rpow_pos_of_pos (hpos 1) _))
      (Real.rpow_pos_of_pos (hpos 2) _)
  rw [hden, le_div_iff₀ hdpos]
  exact h

private lemma symm_swap03_ge {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    {i j : Fin 3} {c : ℝ} (h : c ≤ T ![i, i, i, j]) : c ≤ T ![j, i, i, i] := by
  have hp : (![i, i, i, j] : Fin 4 → Fin 3) = ![j, i, i, i] ∘ Equiv.swap 0 3 := by
    funext k; fin_cases k <;> rfl
  rwa [hp, hT] at h

private lemma rescale4D3_six_iiij_ge {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (hpos : ∀ i : Fin 3, 0 < T ![i, i, i, i]) {c : ℝ}
    (hiiij : ∀ i j : Fin 3, i ≠ j →
      c * (T ![i, i, i, i] ^ (3 / 4 : ℝ) * T ![j, j, j, j] ^ (1 / 4 : ℝ)) ≤ T ![i, i, i, j]) :
    c ≤ (rescale4D3 T) ![0, 0, 0, 1] ∧ c ≤ (rescale4D3 T) ![0, 0, 0, 2] ∧
    c ≤ (rescale4D3 T) ![0, 1, 1, 1] ∧ c ≤ (rescale4D3 T) ![0, 2, 2, 2] ∧
    c ≤ (rescale4D3 T) ![1, 1, 1, 2] ∧ c ≤ (rescale4D3 T) ![1, 2, 2, 2] := by
  have hT' := IsSymmetric.rescale4D3 hT
  have hb (i j : Fin 3) (hij : i ≠ j) : c ≤ (rescale4D3 T) ![i, i, i, j] :=
    rescale4D3_iiij_ge hpos (hiiij i j hij)
  exact ⟨hb 0 1 (by decide), hb 0 2 (by decide),
    symm_swap03_ge hT' (hb 1 0 (by decide)), symm_swap03_ge hT' (hb 2 0 (by decide)),
    hb 1 2 (by decide), symm_swap03_ge hT' (hb 2 1 (by decide))⟩

private theorem cor32_isStrictlyCopositive_aux {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (hiiii : ∀ i : Fin 3, 1 ≤ T ![i, i, i, i])
    (hiiij : ∀ i j : Fin 3, i ≠ j → 1 ≤ T ![i, i, i, j])
    (hiijj : ∀ i j : Fin 3, i ≠ j → -1 ≤ T ![i, i, j, j])
    (hcases :
      (-1 ≤ T ![0, 0, 1, 2] ∧ 1 ≤ T ![0, 1, 1, 2] ∧ 1 ≤ T ![0, 1, 2, 2]) ∨
      (1 ≤ T ![0, 0, 1, 2] ∧ -1 ≤ T ![0, 1, 1, 2] ∧ 1 ≤ T ![0, 1, 2, 2]) ∨
      (1 ≤ T ![0, 0, 1, 2] ∧ 1 ≤ T ![0, 1, 1, 2] ∧ -1 ≤ T ![0, 1, 2, 2])) :
    T.IsStrictlyCopositive := by
  intro x hx hne
  have hne' : ¬(x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) := by
    rintro ⟨h0, h1, h2⟩
    apply hne; funext i; fin_cases i <;> simp [h0, h1, h2]
  have h0111 : 1 ≤ T ![0, 1, 1, 1] := symm_swap03_ge hT (hiiij 1 0 (by decide))
  have h0222 : 1 ≤ T ![0, 2, 2, 2] := symm_swap03_ge hT (hiiij 2 0 (by decide))
  have h1222 : 1 ≤ T ![1, 2, 2, 2] := symm_swap03_ge hT (hiiij 2 1 (by decide))
  rcases hcases with ⟨h1123, h1223, h1233⟩ | ⟨h1123, h1223, h1233⟩ | ⟨h1123, h1223, h1233⟩
  · refine (polyE_pos (hx 0) (hx 1) (hx 2) hne').trans_le ?_
    refine (le_of_eq (by rw [polyE_expanded]; ring)).trans
      (homogForm_four_three_ge hT (hiiii 0) (hiiii 1) (hiiii 2)
        (hiijj 0 1 (by decide)) (hiijj 0 2 (by decide)) (hiijj 1 2 (by decide))
        (hiiij 0 1 (by decide)) (hiiij 0 2 (by decide)) h0111 h0222
        (hiiij 1 2 (by decide)) h1222 h1123 h1223 h1233 hx)
  · refine (polyE_pos (hx 1) (hx 0) (hx 2) (by tauto)).trans_le ?_
    refine (le_of_eq (by rw [polyE_expanded]; ring)).trans
      (homogForm_four_three_ge hT (hiiii 0) (hiiii 1) (hiiii 2)
        (hiijj 0 1 (by decide)) (hiijj 0 2 (by decide)) (hiijj 1 2 (by decide))
        (hiiij 0 1 (by decide)) (hiiij 0 2 (by decide)) h0111 h0222
        (hiiij 1 2 (by decide)) h1222 h1123 h1223 h1233 hx)
  · refine (polyE_pos (hx 2) (hx 0) (hx 1) (by tauto)).trans_le ?_
    refine (le_of_eq (by rw [polyE_expanded]; ring)).trans
      (homogForm_four_three_ge hT (hiiii 0) (hiiii 1) (hiiii 2)
        (hiijj 0 1 (by decide)) (hiijj 0 2 (by decide)) (hiijj 1 2 (by decide))
        (hiiij 0 1 (by decide)) (hiiij 0 2 (by decide)) h0111 h0222
        (hiiij 1 2 (by decide)) h1222 h1123 h1223 h1233 hx)

/-- **Theorem 3.9 Part (1) (`\label{thm:39}`, `main.tex:564-569`)**:
General diagonal-rescaled strict copositivity criterion under condition (a), (b), or (c). -/
theorem thm39_part1_isStrictlyCopositive {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (hpos : ∀ i : Fin 3, 0 < T ![i, i, i, i])
    (hiijj : ∀ i j : Fin 3, i ≠ j →
      -Real.sqrt (T ![i, i, i, i] * T ![j, j, j, j]) ≤ T ![i, i, j, j])
    (hiiij : ∀ i j : Fin 3, i ≠ j →
      T ![i, i, i, i] ^ (3 / 4 : ℝ) * T ![j, j, j, j] ^ (1 / 4 : ℝ) ≤ T ![i, i, i, j])
    (hcases :
      (-(T ![0, 0, 0, 0] ^ (1 / 2 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ)) ≤ T ![0, 0, 1, 2] ∧
        T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 2 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) ≤ T ![0, 1, 1, 2] ∧
        T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 2 : ℝ) ≤ T ![0, 1, 2, 2]) ∨
      (T ![0, 0, 0, 0] ^ (1 / 2 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) ≤ T ![0, 0, 1, 2] ∧
        -(T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 2 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ)) ≤ T ![0, 1, 1, 2] ∧
        T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 2 : ℝ) ≤ T ![0, 1, 2, 2]) ∨
      (T ![0, 0, 0, 0] ^ (1 / 2 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) ≤ T ![0, 0, 1, 2] ∧
        T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 2 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) ≤ T ![0, 1, 1, 2] ∧
        -(T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 2 : ℝ)) ≤ T ![0, 1, 2, 2])) :
    T.IsStrictlyCopositive := by
  rw [isStrictlyCopositive_iff_rescale4D3 T hpos]
  refine cor32_isStrictlyCopositive_aux (IsSymmetric.rescale4D3 hT)
    (fun i ↦ by rw [rescale4D3_diag_eq_one hpos i])
    (fun i j hij ↦ rescale4D3_iiij_ge hpos (by linarith [hiiij i j hij]))
    (fun i j hij ↦ rescale4D3_iijj_ge hpos (by linarith [hiijj i j hij])) ?_
  rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨rescale4D3_1123_ge hpos (by linarith),
      rescale4D3_1223_ge hpos (by linarith), rescale4D3_1233_ge hpos (by linarith)⟩
  · exact Or.inr (Or.inl ⟨rescale4D3_1123_ge hpos (by linarith),
      rescale4D3_1223_ge hpos (by linarith), rescale4D3_1233_ge hpos (by linarith)⟩)
  · exact Or.inr (Or.inr ⟨rescale4D3_1123_ge hpos (by linarith),
      rescale4D3_1223_ge hpos (by linarith), rescale4D3_1233_ge hpos (by linarith)⟩)

/-- **Theorem 3.9 Part (2) (`\label{thm:39}`, `main.tex:564-571`, all branches (a), (b), (c))**:
General diagonal-rescaled copositivity criterion under condition (a), (b), or (c) when
`t_{iijj} ≥ √(t_{iiii} t_{jjjj})`, `t_{iiij} ≥ -t_{iiii}^{3/4} t_{jjjj}^{1/4}`, and at least
one `t_{iiij}` associated with the negative `t_{iijk}` entry satisfies
`t_{iiij} ≥ t_{iiii}^{3/4} t_{jjjj}^{1/4}`. -/
theorem thm39_part2_isCopositive {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (hpos : ∀ i : Fin 3, 0 < T ![i, i, i, i])
    (hiijj : ∀ i j : Fin 3, i ≠ j →
      Real.sqrt (T ![i, i, i, i] * T ![j, j, j, j]) ≤ T ![i, i, j, j])
    (hiiij : ∀ i j : Fin 3, i ≠ j →
      -(T ![i, i, i, i] ^ (3 / 4 : ℝ) * T ![j, j, j, j] ^ (1 / 4 : ℝ)) ≤ T ![i, i, i, j])
    (hcases :
      (-(T ![0, 0, 0, 0] ^ (1 / 2 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ)) ≤ T ![0, 0, 1, 2] ∧
        T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 2 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) ≤ T ![0, 1, 1, 2] ∧
        T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 2 : ℝ) ≤ T ![0, 1, 2, 2] ∧
        (T ![0, 0, 0, 0] ^ (3 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) ≤ T ![0, 0, 0, 1] ∨
          T ![0, 0, 0, 0] ^ (3 / 4 : ℝ) * T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) ≤ T ![0, 0, 0, 2])) ∨
      (T ![0, 0, 0, 0] ^ (1 / 2 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) ≤ T ![0, 0, 1, 2] ∧
        -(T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 2 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ)) ≤ T ![0, 1, 1, 2] ∧
        T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 2 : ℝ) ≤ T ![0, 1, 2, 2] ∧
        (T ![1, 1, 1, 1] ^ (3 / 4 : ℝ) * T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) ≤ T ![1, 1, 1, 0] ∨
          T ![1, 1, 1, 1] ^ (3 / 4 : ℝ) * T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) ≤ T ![1, 1, 1, 2])) ∨
      (T ![0, 0, 0, 0] ^ (1 / 2 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) ≤ T ![0, 0, 1, 2] ∧
        T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 2 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) ≤ T ![0, 1, 1, 2] ∧
        -(T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 2 : ℝ)) ≤ T ![0, 1, 2, 2] ∧
        (T ![2, 2, 2, 2] ^ (3 / 4 : ℝ) * T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) ≤ T ![2, 2, 2, 0] ∨
          T ![2, 2, 2, 2] ^ (3 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) ≤ T ![2, 2, 2, 1]))) :
    T.IsCopositive := by
  rw [isCopositive_iff_rescale4D3 T hpos]
  have hT' := IsSymmetric.rescale4D3 hT
  have hd : ∀ i : Fin 3, 1 ≤ (rescale4D3 T) ![i, i, i, i] :=
    fun i ↦ by rw [rescale4D3_diag_eq_one hpos i]
  have hij : ∀ i j : Fin 3, i ≠ j → 1 ≤ (rescale4D3 T) ![i, i, j, j] :=
    fun i j hij ↦ rescale4D3_iijj_ge hpos (by linarith [hiijj i j hij])
  obtain ⟨h0001, h0002, h0111, h0222, h1112, h1222⟩ :=
    rescale4D3_six_iiij_ge hT hpos (c := -1) fun i j hij ↦ by linarith [hiiij i j hij]
  rcases hcases with ⟨h1, h2, h3, hcond⟩ | ⟨h1, h2, h3, hcond⟩ | ⟨h1, h2, h3, hcond⟩
  · refine thm37_case1a_isCopositive hT' hd hij h0111 h0222 h1112 h1222
      (rescale4D3_1123_ge hpos (by linarith)) (rescale4D3_1223_ge hpos (by linarith))
      (rescale4D3_1233_ge hpos (by linarith)) ?_
    exact hcond.imp (fun h ↦ ⟨rescale4D3_iiij_ge hpos (by linarith), h0002⟩)
      (fun h ↦ ⟨h0001, rescale4D3_iiij_ge hpos (by linarith)⟩)
  · refine thm37_case1b_isCopositive hT' hd hij h0001 h0002 h0222 h1222
      (rescale4D3_1123_ge hpos (by linarith)) (rescale4D3_1223_ge hpos (by linarith))
      (rescale4D3_1233_ge hpos (by linarith)) ?_
    exact hcond.imp (fun h ↦ ⟨symm_swap03_ge hT' (rescale4D3_iiij_ge hpos (by linarith)), h1112⟩)
      (fun h ↦ ⟨h0111, rescale4D3_iiij_ge hpos (by linarith)⟩)
  · refine thm37_case1c_isCopositive hT' hd hij h0001 h0002 h0111 h1112
      (rescale4D3_1123_ge hpos (by linarith)) (rescale4D3_1223_ge hpos (by linarith))
      (rescale4D3_1233_ge hpos (by linarith)) ?_
    exact hcond.imp (fun h ↦ ⟨symm_swap03_ge hT' (rescale4D3_iiij_ge hpos (by linarith)), h1222⟩)
      (fun h ↦ ⟨h0222, symm_swap03_ge hT' (rescale4D3_iiij_ge hpos (by linarith))⟩)

/-- **Theorem 3.10 (`\label{thm:310}`, `main.tex:575-577`)**:
General diagonal-rescaled strict copositivity criterion when `t_{1123}, t_{1223}, t_{1233}`
satisfy the `-1` rescaled lower bounds and `t_{iijj} ≥ √(t_{iiii} t_{jjjj})`,
`t_{iiij} ≥ t_{iiii}^{3/4} t_{jjjj}^{1/4}`. -/
theorem thm310_isStrictlyCopositive {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (hpos : ∀ i : Fin 3, 0 < T ![i, i, i, i])
    (hiijj : ∀ i j : Fin 3, i ≠ j →
      Real.sqrt (T ![i, i, i, i] * T ![j, j, j, j]) ≤ T ![i, i, j, j])
    (hiiij : ∀ i j : Fin 3, i ≠ j →
      T ![i, i, i, i] ^ (3 / 4 : ℝ) * T ![j, j, j, j] ^ (1 / 4 : ℝ) ≤ T ![i, i, i, j])
    (h1123 : -(T ![0, 0, 0, 0] ^ (1 / 2 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
      T ![2, 2, 2, 2] ^ (1 / 4 : ℝ)) ≤ T ![0, 0, 1, 2])
    (h1223 : -(T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 2 : ℝ) *
      T ![2, 2, 2, 2] ^ (1 / 4 : ℝ)) ≤ T ![0, 1, 1, 2])
    (h1233 : -(T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
      T ![2, 2, 2, 2] ^ (1 / 2 : ℝ)) ≤ T ![0, 1, 2, 2]) :
    T.IsStrictlyCopositive := by
  rw [isStrictlyCopositive_iff_rescale4D3 T hpos]
  have hT' := IsSymmetric.rescale4D3 hT
  intro x hx hne
  have hne' : ¬(x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) := by
    rintro ⟨h0, h1, h2⟩
    apply hne; funext i; fin_cases i <;> simp [h0, h1, h2]
  have h00 : 1 ≤ (rescale4D3 T) ![0, 0, 0, 0] := by rw [rescale4D3_diag_eq_one hpos 0]
  have h11 : 1 ≤ (rescale4D3 T) ![1, 1, 1, 1] := by rw [rescale4D3_diag_eq_one hpos 1]
  have h22 : 1 ≤ (rescale4D3 T) ![2, 2, 2, 2] := by rw [rescale4D3_diag_eq_one hpos 2]
  have h01 : 1 ≤ (rescale4D3 T) ![0, 0, 1, 1] :=
    rescale4D3_iijj_ge hpos (by linarith [hiijj 0 1 (by decide)])
  have h02 : 1 ≤ (rescale4D3 T) ![0, 0, 2, 2] :=
    rescale4D3_iijj_ge hpos (by linarith [hiijj 0 2 (by decide)])
  have h12 : 1 ≤ (rescale4D3 T) ![1, 1, 2, 2] :=
    rescale4D3_iijj_ge hpos (by linarith [hiijj 1 2 (by decide)])
  obtain ⟨h0001, h0002, h0111, h0222, h1112, h1222⟩ :=
    rescale4D3_six_iiij_ge hT hpos (c := 1) fun i j hij ↦ by linarith [hiiij i j hij]
  refine (polyD_pos (hx 0) (hx 1) (hx 2) hne').trans_le ?_
  refine (le_of_eq (by rw [polyD_expanded]; ring)).trans
    (homogForm_four_three_ge hT' h00 h11 h22 h01 h02 h12
      h0001 h0002 h0111 h0222 h1112 h1222
      (rescale4D3_1123_ge (c := -1) hpos (by linarith))
      (rescale4D3_1223_ge (c := -1) hpos (by linarith))
      (rescale4D3_1233_ge (c := -1) hpos (by linarith)) hx)

/-- **Theorem 3.11 Part (1) (`\label{thm:311}`, `main.tex:581-587`, all branches (a), (b), (c))**:
General diagonal-rescaled strict copositivity criterion when two of `{t'_{1123}, t'_{1223},
t'_{1233}}` satisfy the `-1` bound, the third satisfies the `+1` bound, `t'_{iiij} ≥ 1`, all
`t'_{iijj} ≥ -1`, and the matching `t'_{iijj} ≥ 1`. -/
theorem thm311_part1_isStrictlyCopositive {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (hpos : ∀ i : Fin 3, 0 < T ![i, i, i, i])
    (hiijj : ∀ i j : Fin 3, i ≠ j →
      -Real.sqrt (T ![i, i, i, i] * T ![j, j, j, j]) ≤ T ![i, i, j, j])
    (hiiij : ∀ i j : Fin 3, i ≠ j →
      T ![i, i, i, i] ^ (3 / 4 : ℝ) * T ![j, j, j, j] ^ (1 / 4 : ℝ) ≤ T ![i, i, i, j])
    (hcases :
      (-(T ![0, 0, 0, 0] ^ (1 / 2 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ)) ≤ T ![0, 0, 1, 2] ∧
        -(T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 2 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ)) ≤ T ![0, 1, 1, 2] ∧
        T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 2 : ℝ) ≤ T ![0, 1, 2, 2] ∧
        Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) ≤ T ![0, 0, 1, 1]) ∨
      (T ![0, 0, 0, 0] ^ (1 / 2 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) ≤ T ![0, 0, 1, 2] ∧
        -(T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 2 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ)) ≤ T ![0, 1, 1, 2] ∧
        -(T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 2 : ℝ)) ≤ T ![0, 1, 2, 2] ∧
        Real.sqrt (T ![1, 1, 1, 1] * T ![2, 2, 2, 2]) ≤ T ![1, 1, 2, 2]) ∨
      (-(T ![0, 0, 0, 0] ^ (1 / 2 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ)) ≤ T ![0, 0, 1, 2] ∧
        T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 2 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) ≤ T ![0, 1, 1, 2] ∧
        -(T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 2 : ℝ)) ≤ T ![0, 1, 2, 2] ∧
        Real.sqrt (T ![0, 0, 0, 0] * T ![2, 2, 2, 2]) ≤ T ![0, 0, 2, 2])) :
    T.IsStrictlyCopositive := by
  rw [isStrictlyCopositive_iff_rescale4D3 T hpos]
  have hT' := IsSymmetric.rescale4D3 hT
  intro x hx hne
  have hne' : ¬(x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) := by
    rintro ⟨h0, h1, h2⟩
    apply hne; funext i; fin_cases i <;> simp [h0, h1, h2]
  have h00 : 1 ≤ (rescale4D3 T) ![0, 0, 0, 0] := by rw [rescale4D3_diag_eq_one hpos 0]
  have h11 : 1 ≤ (rescale4D3 T) ![1, 1, 1, 1] := by rw [rescale4D3_diag_eq_one hpos 1]
  have h22 : 1 ≤ (rescale4D3 T) ![2, 2, 2, 2] := by rw [rescale4D3_diag_eq_one hpos 2]
  have h01m : -1 ≤ (rescale4D3 T) ![0, 0, 1, 1] :=
    rescale4D3_iijj_ge hpos (by linarith [hiijj 0 1 (by decide)])
  have h02m : -1 ≤ (rescale4D3 T) ![0, 0, 2, 2] :=
    rescale4D3_iijj_ge hpos (by linarith [hiijj 0 2 (by decide)])
  have h12m : -1 ≤ (rescale4D3 T) ![1, 1, 2, 2] :=
    rescale4D3_iijj_ge hpos (by linarith [hiijj 1 2 (by decide)])
  obtain ⟨h0001, h0002, h0111, h0222, h1112, h1222⟩ :=
    rescale4D3_six_iiij_ge hT hpos (c := 1) fun i j hij ↦ by linarith [hiiij i j hij]
  rcases hcases with ⟨h1, h2, h3, h01⟩ | ⟨h1, h2, h3, h12⟩ | ⟨h1, h2, h3, h02⟩
  · refine (polyF_pos (hx 0) (hx 2) (hx 1) (by tauto)).trans_le ?_
    refine (le_of_eq (by unfold polyF; ring)).trans
      (homogForm_four_three_ge hT' h00 h11 h22
        (rescale4D3_iijj_ge (c := 1) hpos (by linarith [h01])) h02m h12m
        h0001 h0002 h0111 h0222 h1112 h1222
        (rescale4D3_1123_ge (c := -1) hpos (by linarith))
        (rescale4D3_1223_ge (c := -1) hpos (by linarith))
        (rescale4D3_1233_ge (c := 1) hpos (by linarith)) hx)
  · refine (polyF_pos (hx 1) (hx 0) (hx 2) (by tauto)).trans_le ?_
    refine (le_of_eq (by unfold polyF; ring)).trans
      (homogForm_four_three_ge hT' h00 h11 h22
        h01m h02m (rescale4D3_iijj_ge (c := 1) hpos (by linarith [h12]))
        h0001 h0002 h0111 h0222 h1112 h1222
        (rescale4D3_1123_ge (c := 1) hpos (by linarith))
        (rescale4D3_1223_ge (c := -1) hpos (by linarith))
        (rescale4D3_1233_ge (c := -1) hpos (by linarith)) hx)
  · refine (polyF_pos (hx 0) (hx 1) (hx 2) hne').trans_le ?_
    refine (le_of_eq (by unfold polyF; ring)).trans
      (homogForm_four_three_ge hT' h00 h11 h22
        h01m (rescale4D3_iijj_ge (c := 1) hpos (by linarith [h02])) h12m
        h0001 h0002 h0111 h0222 h1112 h1222
        (rescale4D3_1123_ge (c := -1) hpos (by linarith))
        (rescale4D3_1223_ge (c := 1) hpos (by linarith))
        (rescale4D3_1233_ge (c := -1) hpos (by linarith)) hx)

/-- **Counterexample to literal Theorem 3.11 Part (1) without lower bounds on the two unpaired
`t_{iijj}` entries (`\label{thm:311}`, `main.tex:581-587`)**:
The symmetric tensor `T = mkSymm4D3 1 1 1 1 (-10) 1 1 1 1 1 1 1 (-1) (-1) 1` satisfies every
explicit hypothesis of Theorem 3.11(a) and (1) (`t_{iiii} = 1 > 0`, `t_{iiij} = 1 ≥ 1`,
`t_{1122} = 1 ≥ 1`, `t_{1123} = t_{1223} = -1`, `t_{1233} = 1`), yet
`T.homogForm ![1, 0, 1] = -50 < 0`, so `T` is not strictly copositive. -/
theorem cex_thm311_part1_omitted_hiijj :
    ∃ T : CubicTensor 4 3 ℝ, T.IsSymmetric ∧
      (∀ i : Fin 3, 0 < T ![i, i, i, i]) ∧
      (∀ i j : Fin 3, i ≠ j →
        T ![i, i, i, i] ^ (3 / 4 : ℝ) * T ![j, j, j, j] ^ (1 / 4 : ℝ) ≤ T ![i, i, i, j]) ∧
      -(T ![0, 0, 0, 0] ^ (1 / 2 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ)) ≤ T ![0, 0, 1, 2] ∧
      -(T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 2 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ)) ≤ T ![0, 1, 1, 2] ∧
      T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 2 : ℝ) ≤ T ![0, 1, 2, 2] ∧
      Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) ≤ T ![0, 0, 1, 1] ∧
      ¬T.IsStrictlyCopositive := by
  let T : CubicTensor 4 3 ℝ := mkSymm4D3 1 1 1 1 (-10) 1 1 1 1 1 1 1 (-1) (-1) 1
  have hT : T.IsSymmetric := isSymmetric_mkSymm4D3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hdiag : ∀ i : Fin 3, T ![i, i, i, i] = 1 := fun i ↦ by fin_cases i <;> rfl
  refine ⟨T, hT, fun i ↦ by rw [hdiag]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hdiag i, hdiag j]
    have hval : T ![i, i, i, j] = 1 := by
      fin_cases i <;> fin_cases j <;> first | contradiction | rfl
    rw [hval]
    norm_num
  · simp only [hdiag]; have : T ![0, 0, 1, 2] = -1 := rfl; rw [this]; norm_num
  · simp only [hdiag]; have : T ![0, 1, 1, 2] = -1 := rfl; rw [this]; norm_num
  · simp only [hdiag]; have : T ![0, 1, 2, 2] = 1 := rfl; rw [this]; norm_num
  · simp only [hdiag]; have : T ![0, 0, 1, 1] = 1 := rfl; rw [this]; norm_num
  · intro hscop
    have hne : (![1, 0, 1] : Fin 3 → ℝ) ≠ 0 := fun h ↦
      (by norm_num : (1 : ℝ) ≠ 0) (by simpa using congr_fun h (0 : Fin 3))
    have hpos := hscop ![1, 0, 1] (fun i ↦ by fin_cases i <;> norm_num) hne
    rw [IsSymmetric.homogForm_four_three hT ![1, 0, 1]] at hpos
    have h1 : T ![0, 0, 0, 0] = 1 := rfl
    have h2 : T ![1, 1, 1, 1] = 1 := rfl
    have h3 : T ![2, 2, 2, 2] = 1 := rfl
    have h4 : T ![0, 0, 1, 1] = 1 := rfl
    have h5 : T ![0, 0, 2, 2] = -10 := rfl
    have h6 : T ![1, 1, 2, 2] = 1 := rfl
    have h7 : T ![0, 0, 0, 1] = 1 := rfl
    have h8 : T ![0, 0, 0, 2] = 1 := rfl
    have h9 : T ![0, 1, 1, 1] = 1 := rfl
    have h10 : T ![0, 2, 2, 2] = 1 := rfl
    have h11 : T ![1, 1, 1, 2] = 1 := rfl
    have h12 : T ![1, 2, 2, 2] = 1 := rfl
    have h13 : T ![0, 0, 1, 2] = -1 := rfl
    have h14 : T ![0, 1, 1, 2] = -1 := rfl
    have h15 : T ![0, 1, 2, 2] = 1 := rfl
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15] at hpos
    norm_num at hpos

/-- **Theorem 3.11 Part (2) (`\label{thm:311}`, `main.tex:581-589`, all branches (a), (b), (c),
repaired with the omitted `hiiij` lower bound and the third pair-clause from Theorem 3.7(2) /
Theorem 3.8(3))**:
General diagonal-rescaled copositivity criterion under condition (a), (b), or (c). -/
theorem thm311_part2_isCopositive {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (hpos : ∀ i : Fin 3, 0 < T ![i, i, i, i])
    (hiijj : ∀ i j : Fin 3, i ≠ j →
      Real.sqrt (T ![i, i, i, i] * T ![j, j, j, j]) ≤ T ![i, i, j, j])
    (hiiij : ∀ i j : Fin 3, i ≠ j →
      -(T ![i, i, i, i] ^ (3 / 4 : ℝ) * T ![j, j, j, j] ^ (1 / 4 : ℝ)) ≤ T ![i, i, i, j])
    (hcases :
      (-(T ![0, 0, 0, 0] ^ (1 / 2 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ)) ≤ T ![0, 0, 1, 2] ∧
        -(T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 2 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ)) ≤ T ![0, 1, 1, 2] ∧
        T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 2 : ℝ) ≤ T ![0, 1, 2, 2] ∧
        (T ![0, 0, 0, 0] ^ (3 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) ≤ T ![0, 0, 0, 1] ∨
          T ![0, 0, 0, 0] ^ (3 / 4 : ℝ) * T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) ≤ T ![0, 0, 0, 2]) ∧
        (T ![1, 1, 1, 1] ^ (3 / 4 : ℝ) * T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) ≤ T ![1, 1, 1, 0] ∨
          T ![1, 1, 1, 1] ^ (3 / 4 : ℝ) * T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) ≤ T ![1, 1, 1, 2]) ∧
        (T ![0, 0, 0, 0] ^ (3 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) ≤ T ![0, 0, 0, 1] ∨
          T ![1, 1, 1, 1] ^ (3 / 4 : ℝ) * T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) ≤ T ![1, 1, 1, 0])) ∨
      (T ![0, 0, 0, 0] ^ (1 / 2 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) ≤ T ![0, 0, 1, 2] ∧
        -(T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 2 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ)) ≤ T ![0, 1, 1, 2] ∧
        -(T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 2 : ℝ)) ≤ T ![0, 1, 2, 2] ∧
        (T ![1, 1, 1, 1] ^ (3 / 4 : ℝ) * T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) ≤ T ![1, 1, 1, 0] ∨
          T ![1, 1, 1, 1] ^ (3 / 4 : ℝ) * T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) ≤ T ![1, 1, 1, 2]) ∧
        (T ![2, 2, 2, 2] ^ (3 / 4 : ℝ) * T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) ≤ T ![2, 2, 2, 0] ∨
          T ![2, 2, 2, 2] ^ (3 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) ≤ T ![2, 2, 2, 1]) ∧
        (T ![1, 1, 1, 1] ^ (3 / 4 : ℝ) * T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) ≤ T ![1, 1, 1, 2] ∨
          T ![2, 2, 2, 2] ^ (3 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) ≤ T ![2, 2, 2, 1])) ∨
      (-(T ![0, 0, 0, 0] ^ (1 / 2 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ)) ≤ T ![0, 0, 1, 2] ∧
        T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 2 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) ≤ T ![0, 1, 1, 2] ∧
        -(T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 2 : ℝ)) ≤ T ![0, 1, 2, 2] ∧
        (T ![0, 0, 0, 0] ^ (3 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) ≤ T ![0, 0, 0, 1] ∨
          T ![0, 0, 0, 0] ^ (3 / 4 : ℝ) * T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) ≤ T ![0, 0, 0, 2]) ∧
        (T ![2, 2, 2, 2] ^ (3 / 4 : ℝ) * T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) ≤ T ![2, 2, 2, 0] ∨
          T ![2, 2, 2, 2] ^ (3 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) ≤ T ![2, 2, 2, 1]) ∧
        (T ![0, 0, 0, 0] ^ (3 / 4 : ℝ) * T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) ≤ T ![0, 0, 0, 2] ∨
          T ![2, 2, 2, 2] ^ (3 / 4 : ℝ) * T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) ≤ T ![2, 2, 2, 0]))) :
    T.IsCopositive := by
  rw [isCopositive_iff_rescale4D3 T hpos]
  have hT' := IsSymmetric.rescale4D3 hT
  have hd : ∀ i : Fin 3, 1 ≤ (rescale4D3 T) ![i, i, i, i] :=
    fun i ↦ by rw [rescale4D3_diag_eq_one hpos i]
  have hij : ∀ i j : Fin 3, i ≠ j → 1 ≤ (rescale4D3 T) ![i, i, j, j] :=
    fun i j hij ↦ rescale4D3_iijj_ge hpos (by linarith [hiijj i j hij])
  obtain ⟨h0001, h0002, h0111, h0222, h1112, h1222⟩ :=
    rescale4D3_six_iiij_ge hT hpos (c := -1) fun i j hij ↦ by linarith [hiiij i j hij]
  rcases hcases with ⟨h1, h2, h3, hr1, hr2, hp⟩ | ⟨h1, h2, h3, hr2, hr3, hp⟩ |
    ⟨h1, h2, h3, hr1, hr3, hp⟩
  · exact thm37_case2_isCopositive hT' hd hij h0001 h0002 h0111 h0222 h1112 h1222
      (rescale4D3_1123_ge hpos (by linarith)) (rescale4D3_1223_ge hpos (by linarith))
      (rescale4D3_1233_ge hpos (by linarith))
      (hr1.imp (fun h ↦ rescale4D3_iiij_ge hpos (by linarith))
        (fun h ↦ rescale4D3_iiij_ge hpos (by linarith)))
      (hr2.imp (fun h ↦ symm_swap03_ge hT' (rescale4D3_iiij_ge hpos (by linarith)))
        (fun h ↦ rescale4D3_iiij_ge hpos (by linarith)))
      (hp.imp (fun h ↦ rescale4D3_iiij_ge hpos (by linarith))
        (fun h ↦ symm_swap03_ge hT' (rescale4D3_iiij_ge hpos (by linarith))))
  · exact thm37_case2c_isCopositive hT' hd hij h0001 h0002 h0111 h0222 h1112 h1222
      (rescale4D3_1123_ge hpos (by linarith)) (rescale4D3_1223_ge hpos (by linarith))
      (rescale4D3_1233_ge hpos (by linarith))
      (hr2.imp (fun h ↦ symm_swap03_ge hT' (rescale4D3_iiij_ge hpos (by linarith)))
        (fun h ↦ rescale4D3_iiij_ge hpos (by linarith)))
      (hr3.imp (fun h ↦ symm_swap03_ge hT' (rescale4D3_iiij_ge hpos (by linarith)))
        (fun h ↦ symm_swap03_ge hT' (rescale4D3_iiij_ge hpos (by linarith))))
      (hp.imp (fun h ↦ rescale4D3_iiij_ge hpos (by linarith))
        (fun h ↦ symm_swap03_ge hT' (rescale4D3_iiij_ge hpos (by linarith))))
  · exact thm37_case2b_isCopositive hT' hd hij h0001 h0002 h0111 h0222 h1112 h1222
      (rescale4D3_1123_ge hpos (by linarith)) (rescale4D3_1223_ge hpos (by linarith))
      (rescale4D3_1233_ge hpos (by linarith))
      (hr1.imp (fun h ↦ rescale4D3_iiij_ge hpos (by linarith))
        (fun h ↦ rescale4D3_iiij_ge hpos (by linarith)))
      (hr3.imp (fun h ↦ symm_swap03_ge hT' (rescale4D3_iiij_ge hpos (by linarith)))
        (fun h ↦ symm_swap03_ge hT' (rescale4D3_iiij_ge hpos (by linarith))))
      (hp.imp (fun h ↦ rescale4D3_iiij_ge hpos (by linarith))
        (fun h ↦ symm_swap03_ge hT' (rescale4D3_iiij_ge hpos (by linarith))))

/-- **Counterexample to literal Theorem 3.11 Part (2) without lower bounds on the remaining
`t_{iiij}` entries (`\label{thm:311}`, `main.tex:581-585, 588`)**:
The symmetric tensor `T = mkSymm4D3 1 1 1 1 1 1 1 1 1 (-100) 1 1 (-1) (-1) 1` satisfies every
explicit hypothesis of Theorem 3.11(a) and (2) (including all four positive bounds
`t_{1112} = t_{1113} = t_{1222} = t_{2223} = 1`, which also satisfy the repaired Theorem 3.7(2)
pairing condition), yet `T.homogForm ![1, 0, 1] = -388 < 0`, so `T` is not copositive. -/
theorem cex_thm311_part2_omitted_hiiij :
    ∃ T : CubicTensor 4 3 ℝ, T.IsSymmetric ∧
      (∀ i : Fin 3, 0 < T ![i, i, i, i]) ∧
      (∀ i j : Fin 3, i ≠ j →
        Real.sqrt (T ![i, i, i, i] * T ![j, j, j, j]) ≤ T ![i, i, j, j]) ∧
      -(T ![0, 0, 0, 0] ^ (1 / 2 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ)) ≤ T ![0, 0, 1, 2] ∧
      -(T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 2 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 4 : ℝ)) ≤ T ![0, 1, 1, 2] ∧
      T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) *
          T ![2, 2, 2, 2] ^ (1 / 2 : ℝ) ≤ T ![0, 1, 2, 2] ∧
      T ![0, 0, 0, 0] ^ (3 / 4 : ℝ) * T ![1, 1, 1, 1] ^ (1 / 4 : ℝ) ≤ T ![0, 0, 0, 1] ∧
      T ![0, 0, 0, 0] ^ (3 / 4 : ℝ) * T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) ≤ T ![0, 0, 0, 2] ∧
      T ![1, 1, 1, 1] ^ (3 / 4 : ℝ) * T ![0, 0, 0, 0] ^ (1 / 4 : ℝ) ≤ T ![1, 1, 1, 0] ∧
      T ![1, 1, 1, 1] ^ (3 / 4 : ℝ) * T ![2, 2, 2, 2] ^ (1 / 4 : ℝ) ≤ T ![1, 1, 1, 2] ∧
      ¬T.IsCopositive := by
  let T : CubicTensor 4 3 ℝ := mkSymm4D3 1 1 1 1 1 1 1 1 1 (-100) 1 1 (-1) (-1) 1
  have hT : T.IsSymmetric := isSymmetric_mkSymm4D3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hdiag : ∀ i : Fin 3, T ![i, i, i, i] = 1 := fun i ↦ by fin_cases i <;> rfl
  refine ⟨T, hT, fun i ↦ by rw [hdiag]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hdiag i, hdiag j]
    have hval : T ![i, i, j, j] = 1 := by
      fin_cases i <;> fin_cases j <;> first | contradiction | rfl
    rw [hval]
    norm_num
  · simp only [hdiag]; have : T ![0, 0, 1, 2] = -1 := rfl; rw [this]; norm_num
  · simp only [hdiag]; have : T ![0, 1, 1, 2] = -1 := rfl; rw [this]; norm_num
  · simp only [hdiag]; have : T ![0, 1, 2, 2] = 1 := rfl; rw [this]; norm_num
  · simp only [hdiag]; have : T ![0, 0, 0, 1] = 1 := rfl; rw [this]; norm_num
  · simp only [hdiag]; have : T ![0, 0, 0, 2] = 1 := rfl; rw [this]; norm_num
  · simp only [hdiag]; have : T ![1, 1, 1, 0] = 1 := rfl; rw [this]; norm_num
  · simp only [hdiag]; have : T ![1, 1, 1, 2] = 1 := rfl; rw [this]; norm_num
  · intro hcop
    have hnn := hcop ![1, 0, 1] (fun i ↦ by fin_cases i <;> norm_num)
    rw [IsSymmetric.homogForm_four_three hT ![1, 0, 1]] at hnn
    have h1 : T ![0, 0, 0, 0] = 1 := rfl
    have h2 : T ![1, 1, 1, 1] = 1 := rfl
    have h3 : T ![2, 2, 2, 2] = 1 := rfl
    have h4 : T ![0, 0, 1, 1] = 1 := rfl
    have h5 : T ![0, 0, 2, 2] = 1 := rfl
    have h6 : T ![1, 1, 2, 2] = 1 := rfl
    have h7 : T ![0, 0, 0, 1] = 1 := rfl
    have h8 : T ![0, 0, 0, 2] = 1 := rfl
    have h9 : T ![0, 1, 1, 1] = 1 := rfl
    have h10 : T ![0, 2, 2, 2] = -100 := rfl
    have h11 : T ![1, 1, 1, 2] = 1 := rfl
    have h12 : T ![1, 2, 2, 2] = 1 := rfl
    have h13 : T ![0, 0, 1, 2] = -1 := rfl
    have h14 : T ![0, 1, 1, 2] = -1 := rfl
    have h15 : T ![0, 1, 2, 2] = 1 := rfl
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15] at hnn
    norm_num at hnn

/-! ### Section 3.4: Ternary Quartic Inequalities — Theorems 3.12, 3.13, 3.14 -/

/-- **Theorem 3.12 (i) (`\label{thm:312}`, `main.tex:598-601`, compact form)**:
For `x₁, x₂, x₃ ≥ 0` not all zero, `(x₁ + x₂ + x₃)⁴ > 24 x₁ x₂ x₃ (x₁ + x₂ + x₃)`. -/
theorem thm312_i_compact {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hne : ¬(x1 = 0 ∧ x2 = 0 ∧ x3 = 0)) :
    24 * x1 * x2 * x3 * (x1 + x2 + x3) < (x1 + x2 + x3) ^ 4 := by
  have h := polyD_pos hx1 hx2 hx3 hne
  rw [polyD_def] at h
  linarith

/-- **Theorem 3.12 (i) (`\label{thm:312}`, `main.tex:598-600`, expanded form)**. -/
theorem thm312_i_expanded {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hne : ¬(x1 = 0 ∧ x2 = 0 ∧ x3 = 0)) :
    12 * x1 ^ 2 * x2 * x3 + 12 * x1 * x2 ^ 2 * x3 + 12 * x1 * x2 * x3 ^ 2 <
      x1 ^ 4 + x2 ^ 4 + x3 ^ 4 +
      6 * x1 ^ 2 * x2 ^ 2 + 6 * x1 ^ 2 * x3 ^ 2 + 6 * x2 ^ 2 * x3 ^ 2 +
      4 * x1 ^ 3 * x3 + 4 * x1 * x2 ^ 3 + 4 * x1 * x3 ^ 3 +
      4 * x2 ^ 3 * x3 + 4 * x2 * x3 ^ 3 + 4 * x1 ^ 3 * x2 := by
  have h := polyD_pos hx1 hx2 hx3 hne
  rw [polyD_expanded] at h
  linarith

/-- **Theorem 3.12 (ii) (`\label{thm:312}`, `main.tex:602-604`, compact form)**. -/
theorem thm312_ii_compact {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hne : ¬(x1 = 0 ∧ x2 = 0 ∧ x3 = 0)) :
    12 * (x1 ^ 2 * x2 ^ 2 + x1 ^ 2 * x3 ^ 2 + x2 ^ 2 * x3 ^ 2 + 2 * x1 ^ 2 * x2 * x3) <
      (x1 + x2 + x3) ^ 4 := by
  have h := polyE_pos hx1 hx2 hx3 hne
  unfold polyE at h
  linarith

/-- **Theorem 3.12 (ii) (`\label{thm:312}`, `main.tex:602-603`, expanded form)**. -/
theorem thm312_ii_expanded {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hne : ¬(x1 = 0 ∧ x2 = 0 ∧ x3 = 0)) :
    6 * x1 ^ 2 * x2 ^ 2 + 6 * x1 ^ 2 * x3 ^ 2 + 6 * x2 ^ 2 * x3 ^ 2 + 12 * x1 ^ 2 * x2 * x3 <
      x1 ^ 4 + x2 ^ 4 + x3 ^ 4 +
      4 * x1 ^ 3 * x3 + 4 * x1 * x2 ^ 3 + 4 * x1 * x3 ^ 3 +
      4 * x2 ^ 3 * x3 + 4 * x2 * x3 ^ 3 + 4 * x1 ^ 3 * x2 +
      12 * x1 * x2 ^ 2 * x3 + 12 * x1 * x2 * x3 ^ 2 := by
  have h := polyE_pos hx1 hx2 hx3 hne
  rw [polyE_expanded] at h
  linarith

/-- **Theorem 3.12 (iii) (`\label{thm:312}`, `main.tex:605-607`, compact form)**. -/
theorem thm312_iii_compact {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hne : ¬(x1 = 0 ∧ x2 = 0 ∧ x3 = 0)) :
    12 * (x1 ^ 2 * x2 ^ 2 + x1 ^ 2 * x3 ^ 2 + x2 ^ 2 * x3 ^ 2 + 2 * x1 * x2 * x3 ^ 2) <
      (x1 + x2 + x3) ^ 4 := by
  have h := polyE_pos hx3 hx1 hx2 (by tauto)
  unfold polyE at h
  linarith

/-- **Theorem 3.12 (iii) (`\label{thm:312}`, `main.tex:605-606`, expanded form)**. -/
theorem thm312_iii_expanded {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hne : ¬(x1 = 0 ∧ x2 = 0 ∧ x3 = 0)) :
    6 * x1 ^ 2 * x2 ^ 2 + 6 * x1 ^ 2 * x3 ^ 2 + 6 * x2 ^ 2 * x3 ^ 2 + 12 * x1 * x2 * x3 ^ 2 <
      x1 ^ 4 + x2 ^ 4 + x3 ^ 4 +
      4 * x1 ^ 3 * x3 + 4 * x1 * x2 ^ 3 + 4 * x1 * x3 ^ 3 +
      4 * x2 ^ 3 * x3 + 4 * x2 * x3 ^ 3 + 4 * x1 ^ 3 * x2 +
      12 * x1 * x2 ^ 2 * x3 + 12 * x1 ^ 2 * x2 * x3 := by
  have h := polyE_pos hx3 hx1 hx2 (by tauto)
  rw [polyE_expanded] at h
  linarith

/-- **Theorem 3.12 (iv) (`\label{thm:312}`, `main.tex:608-610`, compact form)**. -/
theorem thm312_iv_compact {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hne : ¬(x1 = 0 ∧ x2 = 0 ∧ x3 = 0)) :
    12 * (x1 ^ 2 * x2 ^ 2 + x1 ^ 2 * x3 ^ 2 + x2 ^ 2 * x3 ^ 2 + 2 * x1 * x2 ^ 2 * x3) <
      (x1 + x2 + x3) ^ 4 := by
  have h := polyE_pos hx2 hx1 hx3 (by tauto)
  unfold polyE at h
  linarith

/-- **Theorem 3.12 (iv) (`\label{thm:312}`, `main.tex:608-609`, expanded form)**. -/
theorem thm312_iv_expanded {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hne : ¬(x1 = 0 ∧ x2 = 0 ∧ x3 = 0)) :
    6 * x1 ^ 2 * x2 ^ 2 + 6 * x1 ^ 2 * x3 ^ 2 + 6 * x2 ^ 2 * x3 ^ 2 + 12 * x1 * x2 ^ 2 * x3 <
      x1 ^ 4 + x2 ^ 4 + x3 ^ 4 +
      4 * x1 ^ 3 * x3 + 4 * x1 * x2 ^ 3 + 4 * x1 * x3 ^ 3 +
      4 * x2 ^ 3 * x3 + 4 * x2 * x3 ^ 3 + 4 * x1 ^ 3 * x2 +
      12 * x1 ^ 2 * x2 * x3 + 12 * x1 * x2 * x3 ^ 2 := by
  have h := polyE_pos hx2 hx1 hx3 (by tauto)
  rw [polyE_expanded] at h
  linarith

/-- **Theorem 3.12 (v) (`\label{thm:312}`, `main.tex:611-613`, expanded form)**. -/
theorem thm312_v_expanded {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hne : ¬(x1 = 0 ∧ x2 = 0 ∧ x3 = 0)) :
    6 * x1 ^ 2 * x2 ^ 2 + 6 * x2 ^ 2 * x3 ^ 2 + 12 * x1 ^ 2 * x2 * x3 + 12 * x1 * x2 * x3 ^ 2 <
      x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + 6 * x1 ^ 2 * x3 ^ 2 +
      4 * x1 ^ 3 * x3 + 4 * x1 * x2 ^ 3 + 4 * x1 * x3 ^ 3 +
      4 * x2 ^ 3 * x3 + 4 * x2 * x3 ^ 3 + 4 * x1 ^ 3 * x2 + 12 * x1 * x2 ^ 2 * x3 := by
  have h := polyF_pos hx1 hx2 hx3 hne
  unfold polyF at h
  linarith

/-- **Theorem 3.12 (v) Sharp Compact Form (`main.tex:613`, repaired)**:
The expanded inequality of Theorem 3.12(v) is equivalent to
`(x₁ - x₂ + x₃)⁴ + 8(x₁³x₂ + x₁x₂³ + x₂³x₃ + x₂x₃³) > 12(x₁²x₂² + x₂²x₃²)`. -/
theorem thm312_v_compact_repaired {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hne : ¬(x1 = 0 ∧ x2 = 0 ∧ x3 = 0)) :
    12 * (x1 ^ 2 * x2 ^ 2 + x2 ^ 2 * x3 ^ 2) <
      (x1 - x2 + x3) ^ 4 + 8 * (x1 ^ 3 * x2 + x1 * x2 ^ 3 + x2 ^ 3 * x3 + x2 * x3 ^ 3) := by
  have h := polyF_pos hx1 hx2 hx3 hne
  rw [polyF_compact_repaired] at h
  linarith

/-- **Counterexample to the parenthetical typo `(x₁ - x₂ + x₃)⁴ > 12(x₁²x₂² + x₂²x₃²)` in
Theorem 3.12 (v) (`main.tex:613`)** at `(x₁, x₂, x₃) = (1, 1, 0)`. -/
theorem cex_thm312_v_parenthetical :
    ∃ x1 x2 x3 : ℝ, 0 ≤ x1 ∧ 0 ≤ x2 ∧ 0 ≤ x3 ∧ ¬(x1 = 0 ∧ x2 = 0 ∧ x3 = 0) ∧
      ¬(12 * (x1 ^ 2 * x2 ^ 2 + x2 ^ 2 * x3 ^ 2) < (x1 - x2 + x3) ^ 4) :=
  ⟨1, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Theorem 3.12 (vi) (`\label{thm:312}`, `main.tex:614-616`, expanded form)**. -/
theorem thm312_vi_expanded {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hne : ¬(x1 = 0 ∧ x2 = 0 ∧ x3 = 0)) :
    6 * x1 ^ 2 * x3 ^ 2 + 6 * x1 ^ 2 * x2 ^ 2 + 12 * x1 * x2 ^ 2 * x3 + 12 * x1 * x2 * x3 ^ 2 <
      x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + 6 * x2 ^ 2 * x3 ^ 2 +
      4 * x1 ^ 3 * x3 + 4 * x1 * x2 ^ 3 + 4 * x1 * x3 ^ 3 +
      4 * x2 ^ 3 * x3 + 4 * x2 * x3 ^ 3 + 4 * x1 ^ 3 * x2 + 12 * x1 ^ 2 * x2 * x3 := by
  have h := polyF_pos hx2 hx1 hx3 (by tauto)
  unfold polyF at h
  linarith

/-- **Theorem 3.12 (vi) Sharp Compact Form (`main.tex:616`, repaired)**:
The expanded inequality of Theorem 3.12(vi) is equivalent to
`(x₂ - x₁ + x₃)⁴ + 8(x₁³x₂ + x₁x₂³ + x₁³x₃ + x₁x₃³) > 12(x₁²x₃² + x₂²x₁²)`. -/
theorem thm312_vi_compact_repaired {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hne : ¬(x1 = 0 ∧ x2 = 0 ∧ x3 = 0)) :
    12 * (x1 ^ 2 * x3 ^ 2 + x2 ^ 2 * x1 ^ 2) <
      (x2 - x1 + x3) ^ 4 + 8 * (x1 ^ 3 * x2 + x1 * x2 ^ 3 + x1 ^ 3 * x3 + x1 * x3 ^ 3) := by
  have h := polyF_pos hx2 hx1 hx3 (by tauto)
  rw [polyF_compact_repaired] at h
  linarith

/-- **Counterexample to the parenthetical typo `(x₂ - x₁ + x₃)⁴ > 12(x₁²x₃² + x₂²x₁²)` in
Theorem 3.12 (vi) (`main.tex:616`)** at `(x₁, x₂, x₃) = (1, 1, 0)`. -/
theorem cex_thm312_vi_parenthetical :
    ∃ x1 x2 x3 : ℝ, 0 ≤ x1 ∧ 0 ≤ x2 ∧ 0 ≤ x3 ∧ ¬(x1 = 0 ∧ x2 = 0 ∧ x3 = 0) ∧
      ¬(12 * (x1 ^ 2 * x3 ^ 2 + x2 ^ 2 * x1 ^ 2) < (x2 - x1 + x3) ^ 4) :=
  ⟨1, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Theorem 3.12 (vii) (`\label{thm:312}`, `main.tex:617-619`, expanded form)**. -/
theorem thm312_vii_expanded {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hne : ¬(x1 = 0 ∧ x2 = 0 ∧ x3 = 0)) :
    6 * x1 ^ 2 * x3 ^ 2 + 6 * x2 ^ 2 * x3 ^ 2 + 12 * x1 * x2 ^ 2 * x3 + 12 * x1 ^ 2 * x2 * x3 <
      x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + 6 * x1 ^ 2 * x2 ^ 2 +
      4 * x1 ^ 3 * x3 + 4 * x1 * x2 ^ 3 + 4 * x1 * x3 ^ 3 +
      4 * x2 ^ 3 * x3 + 4 * x2 * x3 ^ 3 + 4 * x1 ^ 3 * x2 + 12 * x1 * x2 * x3 ^ 2 := by
  have h := polyF_pos hx1 hx3 hx2 (by tauto)
  unfold polyF at h
  linarith

/-- **Theorem 3.12 (vii) Sharp Compact Form (`main.tex:619`, repaired)**:
The expanded inequality of Theorem 3.12(vii) is equivalent to
`(x₁ + x₂ - x₃)⁴ + 8(x₁³x₃ + x₁x₃³ + x₂³x₃ + x₂x₃³) > 12(x₁²x₃² + x₂²x₃²)`. -/
theorem thm312_vii_compact_repaired {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hne : ¬(x1 = 0 ∧ x2 = 0 ∧ x3 = 0)) :
    12 * (x1 ^ 2 * x3 ^ 2 + x2 ^ 2 * x3 ^ 2) <
      (x1 + x2 - x3) ^ 4 + 8 * (x1 ^ 3 * x3 + x1 * x3 ^ 3 + x2 ^ 3 * x3 + x2 * x3 ^ 3) := by
  have h := polyF_pos hx1 hx3 hx2 (by tauto)
  rw [polyF_compact_repaired] at h
  linarith

/-- **Counterexample to the parenthetical typo `(x₁ + x₂ - x₃)⁴ > 12(x₁²x₃² + x₂²x₃²)` in
Theorem 3.12 (vii) (`main.tex:619`)** at `(x₁, x₂, x₃) = (1, 0, 1)`. -/
theorem cex_thm312_vii_parenthetical :
    ∃ x1 x2 x3 : ℝ, 0 ≤ x1 ∧ 0 ≤ x2 ∧ 0 ≤ x3 ∧ ¬(x1 = 0 ∧ x2 = 0 ∧ x3 = 0) ∧
      ¬(12 * (x1 ^ 2 * x3 ^ 2 + x2 ^ 2 * x3 ^ 2) < (x1 + x2 - x3) ^ 4) :=
  ⟨1, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Theorem 3.13 (a) (`\label{thm:313}`, `main.tex:625-628`, compact inequality and equality
characterization)**. -/
theorem thm313_a {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) :
    8 * (x1 ^ 3 * x3 + x1 * x2 ^ 3 + x2 ^ 3 * x3 + x2 * x3 ^ 3 + x1 ^ 3 * x2 + x1 * x3 ^ 3) ≤
      (x1 + x2 + x3) ^ 4 ∧
    ((x1 + x2 + x3) ^ 4 =
      8 * (x1 ^ 3 * x3 + x1 * x2 ^ 3 + x2 ^ 3 * x3 + x2 * x3 ^ 3 + x1 ^ 3 * x2 + x1 * x3 ^ 3) ↔
      (x1 = x2 ∧ x3 = 0) ∨ (x1 = 0 ∧ x2 = x3) ∨ (x1 = x3 ∧ x2 = 0)) := by
  have hnn := polyA_nonneg hx1 hx2 hx3
  have heq := polyA_eq_zero_iff hx1 hx2 hx3
  rw [polyA_def] at hnn heq
  refine ⟨by linarith, ?_⟩
  rw [← sub_eq_zero]
  convert heq using 2
  ring

/-- **Theorem 3.13 (b) (`\label{thm:313}`, `main.tex:629-632`, compact inequality and equality
characterization)**. -/
theorem thm313_b {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) :
    8 * x1 ^ 2 * x2 * (x1 - 3 * x3) ≤ (x1 + x2 - x3) ^ 4 ∧
    ((x1 + x2 - x3) ^ 4 = 8 * x1 ^ 2 * x2 * (x1 - 3 * x3) ↔
      (x1 = 0 ∧ x2 = x3) ∨ (x2 = 0 ∧ x1 = x3)) := by
  have hnn := polyB_nonneg (x2 := x1) hx2 hx3
  have heq := polyB_eq_zero_iff hx2 hx1 hx3
  rw [polyB_def] at hnn heq
  refine ⟨by linarith, ?_⟩
  rw [← sub_eq_zero]
  have hring : (x1 + x2 - x3) ^ 4 - 8 * x1 ^ 2 * x2 * (x1 - 3 * x3) =
      (x2 + x1 - x3) ^ 4 + 8 * x2 * x1 ^ 2 * (3 * x3 - x1) := by ring
  rw [hring, heq]
  tauto

/-- **Theorem 3.13 (c) (`\label{thm:313}`, `main.tex:633-636`, compact inequality and equality
characterization)**. -/
theorem thm313_c {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) :
    8 * x1 * x3 ^ 2 * (x3 - 3 * x2) ≤ (x1 - x2 + x3) ^ 4 ∧
    ((x1 - x2 + x3) ^ 4 = 8 * x1 * x3 ^ 2 * (x3 - 3 * x2) ↔
      (x1 = x2 ∧ x3 = 0) ∨ (x1 = 0 ∧ x2 = x3)) := by
  have hnn := polyB_nonneg (x2 := x3) hx1 hx2
  have heq := polyB_eq_zero_iff hx1 hx3 hx2
  rw [polyB_def] at hnn heq
  refine ⟨by linarith, ?_⟩
  rw [← sub_eq_zero]
  have hring : (x1 - x2 + x3) ^ 4 - 8 * x1 * x3 ^ 2 * (x3 - 3 * x2) =
      (x1 + x3 - x2) ^ 4 + 8 * x1 * x3 ^ 2 * (3 * x2 - x3) := by ring
  rw [hring, heq]
  tauto

/-- **Theorem 3.13 (d) (`\label{thm:313}`, `main.tex:637-640`, compact inequality and equality
characterization)**. -/
theorem thm313_d_compact {x1 x2 x3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) :
    8 * x2 ^ 2 * x3 * (x2 - 3 * x1) ≤ (x2 + x3 - x1) ^ 4 ∧
    ((x2 + x3 - x1) ^ 4 = 8 * x2 ^ 2 * x3 * (x2 - 3 * x1) ↔
      (x1 = x2 ∧ x3 = 0) ∨ (x2 = 0 ∧ x1 = x3)) := by
  have hnn := polyB_nonneg (x2 := x2) hx3 hx1
  have heq := polyB_eq_zero_iff hx3 hx2 hx1
  rw [polyB_def] at hnn heq
  refine ⟨by linarith, ?_⟩
  rw [← sub_eq_zero]
  have hring : (x2 + x3 - x1) ^ 4 - 8 * x2 ^ 2 * x3 * (x2 - 3 * x1) =
      (x3 + x2 - x1) ^ 4 + 8 * x3 * x2 ^ 2 * (3 * x1 - x2) := by ring
  rw [hring, heq]
  tauto

/-- **Counterexample to the expanded-form typo in Theorem 3.13 (d) (`main.tex:637-638`)** at
`(x₁, x₂, x₃) = (10, 1, 10)` (where `+4 x₂ x₃³` was printed on the RHS at `main.tex:638` instead
of `+4 x₁ x₂³`). -/
theorem cex_thm313_d_expanded_typo :
    ∃ x1 x2 x3 : ℝ, 0 ≤ x1 ∧ 0 ≤ x2 ∧ 0 ≤ x3 ∧
      ¬(4 * x1 ^ 3 * x3 + 4 * x1 * x3 ^ 3 + 4 * x2 ^ 3 * x3 + 4 * x2 * x3 ^ 3 +
          4 * x1 ^ 3 * x2 + 12 * x1 * x2 * x3 ^ 2 ≤
        x1 ^ 4 + x2 ^ 4 + x3 ^ 4 +
          6 * x1 ^ 2 * x2 ^ 2 + 6 * x1 ^ 2 * x3 ^ 2 + 6 * x2 ^ 2 * x3 ^ 2 +
          12 * x1 * x2 ^ 2 * x3 + 12 * x1 ^ 2 * x2 * x3 + 4 * x2 * x3 ^ 3) :=
  ⟨10, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Theorem 3.14 (e) (`\label{thm:314}`, `main.tex:653-655`, compact inequality and equality
characterization)**. -/
theorem thm314_e (x1 x2 x3 : ℝ) :
    8 * (x1 * x2 ^ 3 - x2 ^ 3 * x3) ≤ (x1 + x2 - x3) ^ 4 ∧
    ((x1 + x2 - x3) ^ 4 = 8 * (x1 * x2 ^ 3 - x2 ^ 3 * x3) ↔ x2 = 0 ∧ x1 = x3) := by
  have hnn := polyC_nonneg x1 x2 x3
  have heq := polyC_eq_zero_iff x1 x2 x3
  rw [polyC_def] at hnn heq
  refine ⟨by linarith, ?_⟩
  rw [← sub_eq_zero]
  have hring : (x1 + x2 - x3) ^ 4 - 8 * (x1 * x2 ^ 3 - x2 ^ 3 * x3) =
      (x1 + x2 - x3) ^ 4 + 8 * x2 ^ 3 * (x3 - x1) := by ring
  rw [hring, heq]

/-- **Theorem 3.14 (f) (`\label{thm:314}`, `main.tex:656-658`, repaired equality characterization
`x₃ = 0 ∧ x₁ = x₂`)**. -/
theorem thm314_f_repaired (x1 x2 x3 : ℝ) :
    8 * (x2 * x3 ^ 3 - x1 * x3 ^ 3) ≤ (x3 + x2 - x1) ^ 4 ∧
    ((x3 + x2 - x1) ^ 4 = 8 * (x2 * x3 ^ 3 - x1 * x3 ^ 3) ↔ x3 = 0 ∧ x1 = x2) := by
  have hnn := polyC_nonneg x2 x3 x1
  have heq := polyC_eq_zero_iff x2 x3 x1
  rw [polyC_def] at hnn heq
  refine ⟨by linarith, ?_⟩
  rw [← sub_eq_zero]
  have hring : (x3 + x2 - x1) ^ 4 - 8 * (x2 * x3 ^ 3 - x1 * x3 ^ 3) =
      (x2 + x3 - x1) ^ 4 + 8 * x3 ^ 3 * (x1 - x2) := by ring
  rw [hring, heq, eq_comm (a := x2)]

/-- **Counterexample to the equality-condition typo `x₂ = 0 ∧ x₁ = x₃` in Theorem 3.14 (f)
(`main.tex:658`)** at `(x₁, x₂, x₃) = (1, 0, 1)`, where
`(x₃ + x₂ - x₁)⁴ = 0 ≠ -8 = 8(x₂x₃³ - x₁x₃³)`. -/
theorem cex_thm314_f_eq_typo :
    ∃ x1 x2 x3 : ℝ, 0 ≤ x1 ∧ 0 ≤ x2 ∧ 0 ≤ x3 ∧ (x2 = 0 ∧ x1 = x3) ∧
      (x3 + x2 - x1) ^ 4 ≠ 8 * (x2 * x3 ^ 3 - x1 * x3 ^ 3) :=
  ⟨1, 0, 1, by norm_num, by norm_num, by norm_num, ⟨rfl, rfl⟩, by norm_num⟩

/-- **Theorem 3.14 (g) (`\label{thm:314}`, `main.tex:659-661`, compact inequality and equality
characterization)**. -/
theorem thm314_g (x1 x2 x3 : ℝ) :
    8 * (x1 * x3 ^ 3 - x2 * x3 ^ 3) ≤ (x1 + x3 - x2) ^ 4 ∧
    ((x1 + x3 - x2) ^ 4 = 8 * (x1 * x3 ^ 3 - x2 * x3 ^ 3) ↔ x3 = 0 ∧ x1 = x2) := by
  have hnn := polyC_nonneg x1 x3 x2
  have heq := polyC_eq_zero_iff x1 x3 x2
  rw [polyC_def] at hnn heq
  refine ⟨by linarith, ?_⟩
  rw [← sub_eq_zero]
  have hring : (x1 + x3 - x2) ^ 4 - 8 * (x1 * x3 ^ 3 - x2 * x3 ^ 3) =
      (x1 + x3 - x2) ^ 4 + 8 * x3 ^ 3 * (x2 - x1) := by ring
  rw [hring, heq]

/-! ### Intended-Domain Non-Vacuity Witnesses -/

/-- Non-degenerate 4th-order 3-dimensional symmetric `±1` tensor witnessing Theorem 3.7 Case (3)
and Theorem 3.10. -/
def witnessTensor3D : CubicTensor 4 3 ℝ :=
  mkSymm4D3 1 1 1 1 1 1 1 1 1 1 1 1 (-1) (-1) (-1)

theorem isStrictlyCopositive_witnessTensor3D : witnessTensor3D.IsStrictlyCopositive := by
  have hT : witnessTensor3D.IsSymmetric :=
    isSymmetric_mkSymm4D3 1 1 1 1 1 1 1 1 1 1 1 1 (-1) (-1) (-1)
  intro x hx hne
  have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
  have hne' : ¬(x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) := by
    rintro ⟨h0, h1, h2⟩
    apply hne; funext i; fin_cases i <;> simp [h0, h1, h2]
  have heq : witnessTensor3D.homogForm x = polyD (x 0) (x 1) (x 2) := by
    rw [IsSymmetric.homogForm_four_three hT x, polyD_expanded]
    have h1 : witnessTensor3D ![0, 0, 0, 0] = 1 := rfl
    have h2 : witnessTensor3D ![1, 1, 1, 1] = 1 := rfl
    have h3 : witnessTensor3D ![2, 2, 2, 2] = 1 := rfl
    have h4 : witnessTensor3D ![0, 0, 1, 1] = 1 := rfl
    have h5 : witnessTensor3D ![0, 0, 2, 2] = 1 := rfl
    have h6 : witnessTensor3D ![1, 1, 2, 2] = 1 := rfl
    have h7 : witnessTensor3D ![0, 0, 0, 1] = 1 := rfl
    have h8 : witnessTensor3D ![0, 0, 0, 2] = 1 := rfl
    have h9 : witnessTensor3D ![0, 1, 1, 1] = 1 := rfl
    have h10 : witnessTensor3D ![0, 2, 2, 2] = 1 := rfl
    have h11 : witnessTensor3D ![1, 1, 1, 2] = 1 := rfl
    have h12 : witnessTensor3D ![1, 2, 2, 2] = 1 := rfl
    have h13 : witnessTensor3D ![0, 0, 1, 2] = -1 := rfl
    have h14 : witnessTensor3D ![0, 1, 1, 2] = -1 := rfl
    have h15 : witnessTensor3D ![0, 1, 2, 2] = -1 := rfl
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
    ring
  rw [heq]
  exact polyD_pos hx0 hx1 hx2 hne'

end Papers.arxiv_2312_01683
