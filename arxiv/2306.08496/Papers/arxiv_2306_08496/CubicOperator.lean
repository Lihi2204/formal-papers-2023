module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. M. Mavlonov, Kh. N. Khushvaktov, G. P.
   Arzikulov, F. H. Haydarov, "On positive fixed points of operator of Hammerstein type with
   degenerate kernel and Gibbs Measures", arXiv:2306.08496 (v1),
   https://arxiv.org/abs/2306.08496. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Positive Fixed Points of Cubic Operators on $\mathbb{R}^2$

This module formalizes Section 4 of I. M. Mavlonov, Kh. N. Khushvaktov, G. P. Arzikulov, and
F. H. Haydarov, *On positive fixed points of operator of Hammerstein type with degenerate kernel
and Gibbs Measures* (`arXiv:2306.08496v1`).

## Main declarations

- `PosCone2`, `NonzeroPosCone2`, `StrictPosCone2`: the positive cone $\mathbb{R}_2^+$,
  punctured positive cone $\mathbb{R}_2^+ \setminus \{0\}$, and strictly positive cone
  $\mathbb{R}_2^>$ in $\mathbb{R}^2$.
- `CubicCoeffs`, `CubicCoeffs.IsPositive`, `cubicOperator`: the eight positive coefficients
  $a_{ij}, b_{ij} > 0$ and the homogeneous cubic operator
  $\mathcal{C} : \mathbb{R}^2 \to \mathbb{R}^2$.
- `quarticPoly`, `quarticPoly_eval`, `quarticPoly_natDegree`, `quarticPoly_ne_zero`: the
  associated quartic polynomial $P_4(\xi)$ of degree $4$ with leading coefficient $a_{22}$.
- `cubicFixedPoint_strictPos_and_root`, `cubicFixedPoint_of_pos_root`: strict positivity of
  nontrivial positive fixed points of $\mathcal{C}$ and explicit reconstruction from positive
  roots of $P_4(\xi)$.
- `cubicFixedPointEquivPosRoot`, `ncard_cubicFixedPoint_eq`: the canonical bijection between
  nontrivial positive fixed points of $\mathcal{C}$ and positive roots of $P_4(\xi)$.
- `finite_cubicFixedPoint`, `one_le_ncard_cubicFixedPoint`, `ncard_cubicFixedPoint_le_three`:
  existence of at least one and at most three positive fixed points of $\mathcal{C}$.

## Source correspondence

- Cones $\mathbb{R}_2^+$, $\mathbb{R}_2^>$: `main.tex`,
  lines 370–372.
- Cubic operator $\mathcal{C}$: `main.tex`, lines 423–430.
- Lemma `l4.1.` (`e4.1`, `e4.2`): `main.tex`, lines 431–445.
- Quartic polynomial $P_4(\xi)$ (`add`) and Proposition `l4.1.`:
  `main.tex`, lines 450–463.
- Lemma `l4.4.`: `main.tex`, lines 464–465.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_08496

open Polynomial Set

/-! ### Cones in $\mathbb{R}^2$ and the Cubic Operator $\mathcal{C}$ -/

/-- The closed positive quadrant
$\mathbb{R}_2^+ = \{(x, y) \in \mathbb{R}^2 : x \ge 0,\; y \ge 0\}$. -/
def PosCone2 : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2}

/-- The punctured positive quadrant $\mathbb{R}_2^+ \setminus \{0\}$. -/
def NonzeroPosCone2 : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p ≠ 0}

/-- The open strictly positive quadrant
$\mathbb{R}_2^> = \{(x, y) \in \mathbb{R}^2 : x > 0,\; y > 0\}$. -/
def StrictPosCone2 : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2}

@[simp]
theorem mem_posCone2 {p : ℝ × ℝ} : p ∈ PosCone2 ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 :=
  Iff.rfl

@[simp]
theorem mem_nonzeroPosCone2 {p : ℝ × ℝ} : p ∈ NonzeroPosCone2 ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p ≠ 0 :=
  Iff.rfl

@[simp]
theorem mem_strictPosCone2 {p : ℝ × ℝ} : p ∈ StrictPosCone2 ↔ 0 < p.1 ∧ 0 < p.2 :=
  Iff.rfl

/-- Every point in $\mathbb{R}_2^>$ belongs to $\mathbb{R}_2^+ \setminus \{0\}$. -/
theorem strictPosCone2_subset_nonzeroPosCone2 : StrictPosCone2 ⊆ NonzeroPosCone2 := by
  intro p hp
  refine ⟨le_of_lt hp.1, le_of_lt hp.2, ?_⟩
  intro h0
  rw [h0] at hp
  exact lt_irrefl 0 hp.1

/-- Every point in $\mathbb{R}_2^+ \setminus \{0\}$ belongs to $\mathbb{R}_2^+$. -/
theorem nonzeroPosCone2_subset_posCone2 : NonzeroPosCone2 ⊆ PosCone2 :=
  fun _ hp ↦ ⟨hp.1, hp.2.1⟩

/-- The eight real coefficients $a_{11}, a_{12}, a_{21}, a_{22}, b_{11}, b_{12}, b_{21}, b_{22}$
defining a homogeneous cubic operator on $\mathbb{R}^2$. -/
@[ext]
structure CubicCoeffs where
  /-- Coefficient of $x^3$ in the first coordinate. -/
  a₁₁ : ℝ
  /-- Coefficient of $3x^2y$ in the first coordinate. -/
  a₁₂ : ℝ
  /-- Coefficient of $3xy^2$ in the first coordinate. -/
  a₂₁ : ℝ
  /-- Coefficient of $y^3$ in the first coordinate. -/
  a₂₂ : ℝ
  /-- Coefficient of $x^3$ in the second coordinate. -/
  b₁₁ : ℝ
  /-- Coefficient of $3x^2y$ in the second coordinate. -/
  b₁₂ : ℝ
  /-- Coefficient of $3xy^2$ in the second coordinate. -/
  b₂₁ : ℝ
  /-- Coefficient of $y^3$ in the second coordinate. -/
  b₂₂ : ℝ

/-- Positivity condition requiring all eight coefficients of `CubicCoeffs` to be strictly
positive. -/
def CubicCoeffs.IsPositive (c : CubicCoeffs) : Prop :=
  0 < c.a₁₁ ∧ 0 < c.a₁₂ ∧ 0 < c.a₂₁ ∧ 0 < c.a₂₂ ∧
  0 < c.b₁₁ ∧ 0 < c.b₁₂ ∧ 0 < c.b₂₁ ∧ 0 < c.b₂₂

/-- Standard unit coefficient tuple with all eight entries equal to $1$. -/
def CubicCoeffs.one : CubicCoeffs where
  a₁₁ := 1
  a₁₂ := 1
  a₂₁ := 1
  a₂₂ := 1
  b₁₁ := 1
  b₁₂ := 1
  b₂₁ := 1
  b₂₂ := 1

/-- The unit coefficient tuple `CubicCoeffs.one` has strictly positive entries. -/
theorem CubicCoeffs.isPositive_one : CubicCoeffs.one.IsPositive :=
  ⟨zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
   zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one⟩

/-- The homogeneous cubic operator $\mathcal{C} : \mathbb{R}^2 \to \mathbb{R}^2$ given by
$\mathcal{C}(x, y) = (a_{11}x^3 + 3a_{12}x^2y + 3a_{21}xy^2 + a_{22}y^3,\;
b_{11}x^3 + 3b_{12}x^2y + 3b_{21}xy^2 + b_{22}y^3)$. -/
def cubicOperator (c : CubicCoeffs) (p : ℝ × ℝ) : ℝ × ℝ :=
  (c.a₁₁ * p.1 ^ 3 + 3 * c.a₁₂ * p.1 ^ 2 * p.2 + 3 * c.a₂₁ * p.1 * p.2 ^ 2 + c.a₂₂ * p.2 ^ 3,
   c.b₁₁ * p.1 ^ 3 + 3 * c.b₁₂ * p.1 ^ 2 * p.2 + 3 * c.b₂₁ * p.1 * p.2 ^ 2 + c.b₂₂ * p.2 ^ 3)

/-- Coordinate formula for `cubicOperator c p`. -/
theorem cubicOperator_apply (c : CubicCoeffs) (p : ℝ × ℝ) :
    cubicOperator c p =
      (c.a₁₁ * p.1 ^ 3 + 3 * c.a₁₂ * p.1 ^ 2 * p.2 + 3 * c.a₂₁ * p.1 * p.2 ^ 2 + c.a₂₂ * p.2 ^ 3,
       c.b₁₁ * p.1 ^ 3 + 3 * c.b₁₂ * p.1 ^ 2 * p.2 + 3 * c.b₂₁ * p.1 * p.2 ^ 2 + c.b₂₂ * p.2 ^ 3) :=
  rfl

/-- The cubic operator $\mathcal{C}$ maps $\mathbb{R}_2^+$ into $\mathbb{R}_2^+$ when its
coefficients are positive. -/
theorem cubicOperator_mapsTo_posCone2 {c : CubicCoeffs} (hc : c.IsPositive) :
    MapsTo (cubicOperator c) PosCone2 PosCone2 := by
  intro p hp
  rcases hc with ⟨ha₁₁, ha₁₂, ha₂₁, ha₂₂, hb₁₁, hb₁₂, hb₂₁, hb₂₂⟩
  rcases hp with ⟨hx, hy⟩
  simp only [mem_posCone2, cubicOperator_apply]
  refine ⟨?_, ?_⟩ <;> positivity

/-! ### Associated Quartic Polynomial $P_4(\xi)$ -/

/-- The quartic polynomial
$P_4(\xi) = a_{22}\xi^4 + (3a_{21} - b_{22})\xi^3 + 3(a_{12} - b_{21})\xi^2 +
(a_{11} - 3b_{12})\xi - b_{11}$
associated to `c : CubicCoeffs`. -/
noncomputable def quarticPoly (c : CubicCoeffs) : Polynomial ℝ :=
  C c.a₂₂ * X ^ 4 + C (3 * c.a₂₁ - c.b₂₂) * X ^ 3 + C (3 * (c.a₁₂ - c.b₂₁)) * X ^ 2 +
    C (c.a₁₁ - 3 * c.b₁₂) * X + C (-c.b₁₁)

@[simp]
theorem quarticPoly_eval (c : CubicCoeffs) (ξ : ℝ) :
    (quarticPoly c).eval ξ =
      c.a₂₂ * ξ ^ 4 + (3 * c.a₂₁ - c.b₂₂) * ξ ^ 3 + 3 * (c.a₁₂ - c.b₂₁) * ξ ^ 2 +
        (c.a₁₁ - 3 * c.b₁₂) * ξ - c.b₁₁ := by
  unfold quarticPoly
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

private lemma quarticPoly_tail_natDegree_le (c : CubicCoeffs) :
    (C (3 * c.a₂₁ - c.b₂₂) * X ^ 3 + C (3 * (c.a₁₂ - c.b₂₁)) * X ^ 2 +
      C (c.a₁₁ - 3 * c.b₁₂) * X + C (-c.b₁₁)).natDegree ≤ 3 := by
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · exact natDegree_C_mul_X_pow_le (3 * c.a₂₁ - c.b₂₂) 3
      · exact le_trans (natDegree_C_mul_X_pow_le (3 * (c.a₁₂ - c.b₂₁)) 2) (by norm_num)
    · have h1 : (C (c.a₁₁ - 3 * c.b₁₂) * X).natDegree ≤ 1 := by
        simpa using natDegree_C_mul_X_pow_le (c.a₁₁ - 3 * c.b₁₂) 1
      exact le_trans h1 (by norm_num)
  · simp

/-- When $a_{22} > 0$, the quartic polynomial $P_4(\xi)$ has exact degree $4$. -/
theorem quarticPoly_natDegree {c : CubicCoeffs} (ha : 0 < c.a₂₂) :
    (quarticPoly c).natDegree = 4 := by
  have hlead : (C c.a₂₂ * (X : ℝ[X]) ^ 4).natDegree = 4 :=
    natDegree_C_mul_X_pow 4 c.a₂₂ (ne_of_gt ha)
  have hlt :
      (C (3 * c.a₂₁ - c.b₂₂) * X ^ 3 + C (3 * (c.a₁₂ - c.b₂₁)) * X ^ 2 +
        C (c.a₁₁ - 3 * c.b₁₂) * X + C (-c.b₁₁)).natDegree <
      (C c.a₂₂ * (X : ℝ[X]) ^ 4).natDegree := by
    rw [hlead]
    exact lt_of_le_of_lt (quarticPoly_tail_natDegree_le c) (by norm_num)
  have hassoc :
      quarticPoly c =
        C c.a₂₂ * X ^ 4 +
          (C (3 * c.a₂₁ - c.b₂₂) * X ^ 3 + C (3 * (c.a₁₂ - c.b₂₁)) * X ^ 2 +
            C (c.a₁₁ - 3 * c.b₁₂) * X + C (-c.b₁₁)) := by
    unfold quarticPoly
    ring
  rw [hassoc, natDegree_add_eq_left_of_natDegree_lt hlt, hlead]

/-- When $a_{22} > 0$, the quartic polynomial $P_4(\xi)$ is nonzero. -/
theorem quarticPoly_ne_zero {c : CubicCoeffs} (ha : 0 < c.a₂₂) :
    quarticPoly c ≠ 0 := by
  intro h0
  have hdeg := quarticPoly_natDegree ha
  rw [h0, natDegree_zero] at hdeg
  exact absurd hdeg (by norm_num)

/-! ### Reduction of Positive Fixed Points to Positive Roots of $P_4(\xi)$ -/

private noncomputable def cubicDenom (c : CubicCoeffs) (ξ : ℝ) : ℝ :=
  c.a₁₁ + 3 * c.a₁₂ * ξ + 3 * c.a₂₁ * ξ ^ 2 + c.a₂₂ * ξ ^ 3

private lemma cubicDenom_pos {c : CubicCoeffs} (hc : c.IsPositive) {ξ : ℝ} (hξ : 0 < ξ) :
    0 < cubicDenom c ξ := by
  rcases hc with ⟨ha₁₁, ha₁₂, ha₂₁, ha₂₂, _⟩
  unfold cubicDenom
  positivity

private lemma quarticPoly_eval_eq_sub_cubicDenom (c : CubicCoeffs) (ξ : ℝ) :
    (quarticPoly c).eval ξ =
      ξ * cubicDenom c ξ -
        (c.b₁₁ + 3 * c.b₁₂ * ξ + 3 * c.b₂₁ * ξ ^ 2 + c.b₂₂ * ξ ^ 3) := by
  unfold cubicDenom
  rw [quarticPoly_eval]
  ring

/-- Any nontrivial positive fixed point $p = (x_0, y_0) \in \mathbb{R}_2^+ \setminus \{0\}$ of
$\mathcal{C}$ lies in the strictly positive cone $\mathbb{R}_2^>$, and the ratio
$\xi_0 = y_0 / x_0$ is a root of $P_4(\xi)$. -/
theorem cubicFixedPoint_strictPos_and_root {c : CubicCoeffs} (hc : c.IsPositive)
    {p : ℝ × ℝ} (hp : p ∈ NonzeroPosCone2) (hfix : cubicOperator c p = p) :
    p ∈ StrictPosCone2 ∧ (quarticPoly c).eval (p.2 / p.1) = 0 := by
  have ha₂₂ : 0 < c.a₂₂ := hc.2.2.2.1
  have hb₁₁ : 0 < c.b₁₁ := hc.2.2.2.2.1
  rcases hp with ⟨hx0, hy0, hp0⟩
  have h1 :
      c.a₁₁ * p.1 ^ 3 + 3 * c.a₁₂ * p.1 ^ 2 * p.2 + 3 * c.a₂₁ * p.1 * p.2 ^ 2 +
        c.a₂₂ * p.2 ^ 3 = p.1 :=
    congrArg Prod.fst hfix
  have h2 :
      c.b₁₁ * p.1 ^ 3 + 3 * c.b₁₂ * p.1 ^ 2 * p.2 + 3 * c.b₂₁ * p.1 * p.2 ^ 2 +
        c.b₂₂ * p.2 ^ 3 = p.2 :=
    congrArg Prod.snd hfix
  have hx_pos : 0 < p.1 := by
    by_cases hx : p.1 = 0
    · have hy_ne : p.2 ≠ 0 := by
        intro hy
        exact hp0 (Prod.ext hx hy)
      have hy_pos : 0 < p.2 := lt_of_le_of_ne hy0 (Ne.symm hy_ne)
      have hterm : 0 < c.a₂₂ * p.2 ^ 3 := by positivity
      have h1_zero : c.a₂₂ * p.2 ^ 3 = 0 := by
        simpa [hx] using h1
      linarith
    · exact lt_of_le_of_ne hx0 (Ne.symm hx)
  have hy_pos : 0 < p.2 := by
    have hb₁₂ : 0 < c.b₁₂ := hc.2.2.2.2.2.1
    have hb₂₁ : 0 < c.b₂₁ := hc.2.2.2.2.2.2.1
    have hb₂₂ : 0 < c.b₂₂ := hc.2.2.2.2.2.2.2
    rw [← h2]
    have hterm : 0 < c.b₁₁ * p.1 ^ 3 := by positivity
    have hrest :
        0 ≤ 3 * c.b₁₂ * p.1 ^ 2 * p.2 + 3 * c.b₂₁ * p.1 * p.2 ^ 2 + c.b₂₂ * p.2 ^ 3 := by
      positivity
    linarith
  refine ⟨⟨hx_pos, hy_pos⟩, ?_⟩
  set ξ := p.2 / p.1
  have hy_eq : p.2 = ξ * p.1 := (div_mul_cancel₀ p.2 (ne_of_gt hx_pos)).symm
  have h1' : p.1 * (p.1 ^ 2 * cubicDenom c ξ - 1) = 0 := by
    have hsub :
        c.a₁₁ * p.1 ^ 3 + 3 * c.a₁₂ * p.1 ^ 2 * p.2 + 3 * c.a₂₁ * p.1 * p.2 ^ 2 +
          c.a₂₂ * p.2 ^ 3 - p.1 = 0 := sub_eq_zero.mpr h1
    rw [hy_eq] at hsub
    unfold cubicDenom
    linear_combination hsub
  have h1_unit : p.1 ^ 2 * cubicDenom c ξ = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left (ne_of_gt hx_pos))
  have h2' :
      p.1 * (p.1 ^ 2 * (c.b₁₁ + 3 * c.b₁₂ * ξ + 3 * c.b₂₁ * ξ ^ 2 + c.b₂₂ * ξ ^ 3) - ξ) = 0 := by
    have hsub :
        c.b₁₁ * p.1 ^ 3 + 3 * c.b₁₂ * p.1 ^ 2 * p.2 + 3 * c.b₂₁ * p.1 * p.2 ^ 2 +
          c.b₂₂ * p.2 ^ 3 - p.2 = 0 := sub_eq_zero.mpr h2
    rw [hy_eq] at hsub
    linear_combination hsub
  have h2_unit : p.1 ^ 2 * (c.b₁₁ + 3 * c.b₁₂ * ξ + 3 * c.b₂₁ * ξ ^ 2 + c.b₂₂ * ξ ^ 3) = ξ :=
    sub_eq_zero.mp ((mul_eq_zero.mp h2').resolve_left (ne_of_gt hx_pos))
  have hprod : p.1 ^ 2 * (quarticPoly c).eval ξ = 0 := by
    rw [quarticPoly_eval_eq_sub_cubicDenom]
    linear_combination ξ * h1_unit - h2_unit
  exact (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 2 (ne_of_gt hx_pos))

/-- The candidate fixed point $(x_0, \xi_0 x_0)$ constructed from a positive root $\xi_0$ of
$P_4(\xi)$, where $x_0 = (a_{11} + 3a_{12}\xi_0 + 3a_{21}\xi_0^2 + a_{22}\xi_0^3)^{-1/2}$. -/
noncomputable def cubicFixedPointOfRoot (c : CubicCoeffs) (ξ : ℝ) : ℝ × ℝ :=
  (((c.a₁₁ + 3 * c.a₁₂ * ξ + 3 * c.a₂₁ * ξ ^ 2 + c.a₂₂ * ξ ^ 3) ^ ((1 : ℝ) / 2))⁻¹,
   ξ * ((c.a₁₁ + 3 * c.a₁₂ * ξ + 3 * c.a₂₁ * ξ ^ 2 + c.a₂₂ * ξ ^ 3) ^ ((1 : ℝ) / 2))⁻¹)

@[simp]
theorem cubicFixedPointOfRoot_apply (c : CubicCoeffs) (ξ : ℝ) :
    cubicFixedPointOfRoot c ξ =
      (((c.a₁₁ + 3 * c.a₁₂ * ξ + 3 * c.a₂₁ * ξ ^ 2 + c.a₂₂ * ξ ^ 3) ^ ((1 : ℝ) / 2))⁻¹,
       ξ * ((c.a₁₁ + 3 * c.a₁₂ * ξ + 3 * c.a₂₁ * ξ ^ 2 + c.a₂₂ * ξ ^ 3) ^ ((1 : ℝ) / 2))⁻¹) :=
  rfl

/-- Equivalence between the $1/2$-power and square-root forms of `cubicFixedPointOfRoot`. -/
theorem cubicFixedPointOfRoot_eq_inv_sqrt (c : CubicCoeffs) (ξ : ℝ) :
    cubicFixedPointOfRoot c ξ =
      ((Real.sqrt (c.a₁₁ + 3 * c.a₁₂ * ξ + 3 * c.a₂₁ * ξ ^ 2 + c.a₂₂ * ξ ^ 3))⁻¹,
       ξ * (Real.sqrt (c.a₁₁ + 3 * c.a₁₂ * ξ + 3 * c.a₂₁ * ξ ^ 2 + c.a₂₂ * ξ ^ 3))⁻¹) := by
  simp only [cubicFixedPointOfRoot_apply, Real.sqrt_eq_rpow]

private lemma rpow_half_inv_sq {D : ℝ} (hD : 0 < D) :
    ((D ^ ((1 : ℝ) / 2))⁻¹) ^ 2 * D = 1 := by
  have hhalf_pos : 0 < D ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hD _
  have hsq : (D ^ ((1 : ℝ) / 2)) ^ 2 = D := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hD)]
    norm_num
  rw [inv_pow, hsq]
  exact inv_mul_cancel₀ (ne_of_gt hD)

/-- If $\xi_0 > 0$ is a root of $P_4(\xi)$, then $(x_0, \xi_0 x_0)$ belongs to $\mathbb{R}_2^>$
and is a fixed point of $\mathcal{C}$, where
$x_0 = (a_{11} + 3a_{12}\xi_0 + 3a_{21}\xi_0^2 + a_{22}\xi_0^3)^{-1/2}$. -/
theorem cubicFixedPoint_of_pos_root {c : CubicCoeffs} (hc : c.IsPositive)
    {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) (hroot : (quarticPoly c).eval ξ₀ = 0) :
    let x₀ := ((c.a₁₁ + 3 * c.a₁₂ * ξ₀ + 3 * c.a₂₁ * ξ₀ ^ 2 + c.a₂₂ * ξ₀ ^ 3) ^ ((1 : ℝ) / 2))⁻¹
    (x₀, ξ₀ * x₀) ∈ StrictPosCone2 ∧ cubicOperator c (x₀, ξ₀ * x₀) = (x₀, ξ₀ * x₀) := by
  intro x₀
  have hD : 0 < cubicDenom c ξ₀ := cubicDenom_pos hc hξ₀
  have hx₀_pos : 0 < x₀ := inv_pos.mpr (Real.rpow_pos_of_pos hD _)
  have hx₀_sq : x₀ ^ 2 * cubicDenom c ξ₀ = 1 := rpow_half_inv_sq hD
  have hb_rel :
      c.b₁₁ + 3 * c.b₁₂ * ξ₀ + 3 * c.b₂₁ * ξ₀ ^ 2 + c.b₂₂ * ξ₀ ^ 3 =
        ξ₀ * cubicDenom c ξ₀ := by
    have hdiff := quarticPoly_eval_eq_sub_cubicDenom c ξ₀
    rw [hroot] at hdiff
    linarith
  refine ⟨⟨hx₀_pos, mul_pos hξ₀ hx₀_pos⟩, ?_⟩
  simp only [cubicOperator_apply]
  refine Prod.ext ?_ ?_
  · have hfst :
        c.a₁₁ * x₀ ^ 3 + 3 * c.a₁₂ * x₀ ^ 2 * (ξ₀ * x₀) + 3 * c.a₂₁ * x₀ * (ξ₀ * x₀) ^ 2 +
          c.a₂₂ * (ξ₀ * x₀) ^ 3 = x₀ * (x₀ ^ 2 * cubicDenom c ξ₀) := by
      unfold cubicDenom
      ring
    rw [hfst, hx₀_sq, mul_one]
  · have hsnd :
        c.b₁₁ * x₀ ^ 3 + 3 * c.b₁₂ * x₀ ^ 2 * (ξ₀ * x₀) + 3 * c.b₂₁ * x₀ * (ξ₀ * x₀) ^ 2 +
          c.b₂₂ * (ξ₀ * x₀) ^ 3 =
          x₀ * (x₀ ^ 2 * (c.b₁₁ + 3 * c.b₁₂ * ξ₀ + 3 * c.b₂₁ * ξ₀ ^ 2 + c.b₂₂ * ξ₀ ^ 3)) := by
      ring
    rw [hsnd, hb_rel]
    calc
      x₀ * (x₀ ^ 2 * (ξ₀ * cubicDenom c ξ₀)) = ξ₀ * x₀ * (x₀ ^ 2 * cubicDenom c ξ₀) := by ring
      _ = ξ₀ * x₀ * 1 := by rw [hx₀_sq]
      _ = ξ₀ * x₀ := mul_one _

/-- For positive coefficients, the nontrivial positive fixed points of $\mathcal{C}$ in
$\mathbb{R}_2^+ \setminus \{0\}$ coincide with the strictly positive fixed points in
$\mathbb{R}_2^>$. -/
theorem cubicFixedPoint_mem_nonzeroPosCone2_iff_strictPosCone2 {c : CubicCoeffs}
    (hc : c.IsPositive) :
    {p : ℝ × ℝ | p ∈ NonzeroPosCone2 ∧ cubicOperator c p = p} =
      {p : ℝ × ℝ | p ∈ StrictPosCone2 ∧ cubicOperator c p = p} := by
  ext p
  simp only [mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨(cubicFixedPoint_strictPos_and_root hc h.1 h.2).1, h.2⟩,
    fun h ↦ ⟨strictPosCone2_subset_nonzeroPosCone2 h.1, h.2⟩⟩

/-- Canonical bijection between nontrivial positive fixed points of $\mathcal{C}$ in
$\mathbb{R}_2^+ \setminus \{0\}$ and positive roots of the quartic polynomial $P_4(\xi)$. -/
noncomputable def cubicFixedPointEquivPosRoot {c : CubicCoeffs} (hc : c.IsPositive) :
    {p : ℝ × ℝ // p ∈ NonzeroPosCone2 ∧ cubicOperator c p = p} ≃
      {ξ : ℝ // 0 < ξ ∧ (quarticPoly c).eval ξ = 0} where
  toFun p :=
    have hp := cubicFixedPoint_strictPos_and_root hc p.2.1 p.2.2
    ⟨p.1.2 / p.1.1, div_pos hp.1.2 hp.1.1, hp.2⟩
  invFun ξ :=
    have hξ := cubicFixedPoint_of_pos_root hc ξ.2.1 ξ.2.2
    ⟨cubicFixedPointOfRoot c ξ.1, strictPosCone2_subset_nonzeroPosCone2 hξ.1, hξ.2⟩
  left_inv p := by
    apply Subtype.ext
    have hp := (cubicFixedPoint_strictPos_and_root hc p.2.1 p.2.2).1
    have hx_pos : 0 < p.1.1 := hp.1
    set ξ := p.1.2 / p.1.1
    have hy_eq : p.1.2 = ξ * p.1.1 := (div_mul_cancel₀ p.1.2 (ne_of_gt hx_pos)).symm
    have h1 :
        c.a₁₁ * p.1.1 ^ 3 + 3 * c.a₁₂ * p.1.1 ^ 2 * p.1.2 +
          3 * c.a₂₁ * p.1.1 * p.1.2 ^ 2 + c.a₂₂ * p.1.2 ^ 3 = p.1.1 :=
      congrArg Prod.fst p.2.2
    have h1' : p.1.1 * (p.1.1 ^ 2 * cubicDenom c ξ - 1) = 0 := by
      have hsub :
          c.a₁₁ * p.1.1 ^ 3 + 3 * c.a₁₂ * p.1.1 ^ 2 * p.1.2 +
            3 * c.a₂₁ * p.1.1 * p.1.2 ^ 2 + c.a₂₂ * p.1.2 ^ 3 - p.1.1 = 0 := sub_eq_zero.mpr h1
      rw [hy_eq] at hsub
      unfold cubicDenom
      linear_combination hsub
    have hD_eq : cubicDenom c ξ = (p.1.1⁻¹) ^ 2 := by
      have hmul : p.1.1 ^ 2 * cubicDenom c ξ = 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left (ne_of_gt hx_pos))
      calc
        cubicDenom c ξ = (p.1.1 ^ 2)⁻¹ * (p.1.1 ^ 2 * cubicDenom c ξ) := by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hx_pos)), one_mul]
        _ = (p.1.1 ^ 2)⁻¹ * 1 := by rw [hmul]
        _ = (p.1.1⁻¹) ^ 2 := by rw [mul_one, inv_pow]
    have hrpow : (cubicDenom c ξ) ^ ((1 : ℝ) / 2) = p.1.1⁻¹ := by
      rw [hD_eq, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr (le_of_lt hx_pos))]
      norm_num
    have hx_rec : ((cubicDenom c ξ) ^ ((1 : ℝ) / 2))⁻¹ = p.1.1 := by
      rw [hrpow, inv_inv]
    simp only [cubicFixedPointOfRoot_apply]
    change (((cubicDenom c ξ) ^ ((1 : ℝ) / 2))⁻¹, ξ * ((cubicDenom c ξ) ^ ((1 : ℝ) / 2))⁻¹) = p.1
    rw [hx_rec, ← hy_eq]
  right_inv ξ := by
    apply Subtype.ext
    have hD : 0 < cubicDenom c ξ.1 := cubicDenom_pos hc ξ.2.1
    have hx₀_pos : 0 < ((cubicDenom c ξ.1) ^ ((1 : ℝ) / 2))⁻¹ :=
      inv_pos.mpr (Real.rpow_pos_of_pos hD _)
    simp only [cubicFixedPointOfRoot_apply]
    exact mul_div_cancel_right₀ ξ.1 (ne_of_gt hx₀_pos)

@[simp]
theorem cubicFixedPointEquivPosRoot_apply {c : CubicCoeffs} (hc : c.IsPositive)
    (p : {p : ℝ × ℝ // p ∈ NonzeroPosCone2 ∧ cubicOperator c p = p}) :
    (cubicFixedPointEquivPosRoot hc p : ℝ) = p.1.2 / p.1.1 :=
  rfl

@[simp]
theorem cubicFixedPointEquivPosRoot_symm_apply {c : CubicCoeffs} (hc : c.IsPositive)
    (ξ : {ξ : ℝ // 0 < ξ ∧ (quarticPoly c).eval ξ = 0}) :
    ((cubicFixedPointEquivPosRoot hc).symm ξ : ℝ × ℝ) = cubicFixedPointOfRoot c ξ.1 :=
  rfl

/-- The number of nontrivial positive fixed points of $\mathcal{C}$ equals the number of
positive roots of $P_4(\xi)$. -/
theorem ncard_cubicFixedPoint_eq {c : CubicCoeffs} (hc : c.IsPositive) :
    {p : ℝ × ℝ | p ∈ NonzeroPosCone2 ∧ cubicOperator c p = p}.ncard =
      {ξ : ℝ | 0 < ξ ∧ (quarticPoly c).eval ξ = 0}.ncard :=
  Set.ncard_congr' (cubicFixedPointEquivPosRoot hc)

/-! ### Existence and Upper Bound of Three Positive Fixed Points -/

/-- At $\xi = 0$, the quartic polynomial takes the strictly negative value
$P_4(0) = -b_{11} < 0$. -/
theorem quarticPoly_eval_zero_lt_zero {c : CubicCoeffs} (hc : c.IsPositive) :
    (quarticPoly c).eval 0 < 0 := by
  have hb₁₁ : 0 < c.b₁₁ := hc.2.2.2.2.1
  simp only [quarticPoly_eval, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, zero_sub, Right.neg_neg_iff]
  exact hb₁₁

private lemma quarticPoly_eval_pos_of_large_abs {c : CubicCoeffs} (hc : c.IsPositive)
    {ξ : ℝ} (hξ_ge : 1 ≤ |ξ|)
    (hξ_big :
      2 * (|3 * c.a₂₁ - c.b₂₂| + 3 * |c.a₁₂ - c.b₂₁| + |c.a₁₁ - 3 * c.b₁₂| + |c.b₁₁|) <
        c.a₂₂ * |ξ|) :
    0 < (quarticPoly c).eval ξ := by
  have ha₂₂ : 0 < c.a₂₂ := hc.2.2.2.1
  have habs_pos : 0 < |ξ| := lt_of_lt_of_le zero_lt_one hξ_ge
  have h1 : (3 * c.a₂₁ - c.b₂₂) * ξ ^ 3 ≥ -(|3 * c.a₂₁ - c.b₂₂| * |ξ| ^ 3) := by
    have hle : -((3 * c.a₂₁ - c.b₂₂) * ξ ^ 3) ≤ |(3 * c.a₂₁ - c.b₂₂) * ξ ^ 3| :=
      neg_le_abs _
    rw [abs_mul, abs_pow] at hle
    linarith
  have h2 : 3 * (c.a₁₂ - c.b₂₁) * ξ ^ 2 ≥ -(3 * |c.a₁₂ - c.b₂₁| * |ξ| ^ 3) := by
    have hle : -(3 * (c.a₁₂ - c.b₂₁) * ξ ^ 2) ≤ |3 * (c.a₁₂ - c.b₂₁) * ξ ^ 2| :=
      neg_le_abs _
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow] at hle
    have hstep : 3 * |c.a₁₂ - c.b₂₁| * |ξ| ^ 2 ≤ 3 * |c.a₁₂ - c.b₂₁| * |ξ| ^ 3 := by
      gcongr
      norm_num
    linarith
  have h3 : (c.a₁₁ - 3 * c.b₁₂) * ξ ≥ -(|c.a₁₁ - 3 * c.b₁₂| * |ξ| ^ 3) := by
    have hle : -((c.a₁₁ - 3 * c.b₁₂) * ξ) ≤ |(c.a₁₁ - 3 * c.b₁₂) * ξ| := neg_le_abs _
    rw [abs_mul] at hle
    have hstep : |c.a₁₁ - 3 * c.b₁₂| * |ξ| ≤ |c.a₁₁ - 3 * c.b₁₂| * |ξ| ^ 3 := by
      gcongr
      exact le_self_pow₀ hξ_ge (by norm_num)
    linarith
  have h4 : -c.b₁₁ ≥ -(|c.b₁₁| * |ξ| ^ 3) := by
    have hle : c.b₁₁ ≤ |c.b₁₁| := le_abs_self _
    have hstep : |c.b₁₁| * 1 ≤ |c.b₁₁| * |ξ| ^ 3 := by
      gcongr
      exact one_le_pow₀ hξ_ge
    linarith
  have hlead_eq : ξ ^ 4 = |ξ| ^ 4 := by
    calc
      ξ ^ 4 = (ξ ^ 2) ^ 2 := by ring
      _ = (|ξ| ^ 2) ^ 2 := by rw [sq_abs]
      _ = |ξ| ^ 4 := by ring
  have hM_nonneg :
      0 ≤ |3 * c.a₂₁ - c.b₂₂| + 3 * |c.a₁₂ - c.b₂₁| + |c.a₁₁ - 3 * c.b₁₂| + |c.b₁₁| := by
    positivity
  have hdom :
      (|3 * c.a₂₁ - c.b₂₂| + 3 * |c.a₁₂ - c.b₂₁| + |c.a₁₁ - 3 * c.b₁₂| + |c.b₁₁|) * |ξ| ^ 3 <
        c.a₂₂ * |ξ| ^ 4 := by
    have hmul :
        (|3 * c.a₂₁ - c.b₂₂| + 3 * |c.a₁₂ - c.b₂₁| + |c.a₁₁ - 3 * c.b₁₂| + |c.b₁₁|) * |ξ| ^ 3 <
          (c.a₂₂ * |ξ|) * |ξ| ^ 3 := by
      apply mul_lt_mul_of_pos_right _ (pow_pos habs_pos 3)
      linarith
    calc
      (|3 * c.a₂₁ - c.b₂₂| + 3 * |c.a₁₂ - c.b₂₁| + |c.a₁₁ - 3 * c.b₁₂| + |c.b₁₁|) * |ξ| ^ 3 <
          (c.a₂₂ * |ξ|) * |ξ| ^ 3 := hmul
      _ = c.a₂₂ * |ξ| ^ 4 := by ring
  rw [quarticPoly_eval, hlead_eq]
  linarith

/-- For sufficiently large $R > 0$, both $P_4(R) > 0$ and $P_4(-R) > 0$. -/
theorem exists_pos_large_quarticPoly_eval_pos {c : CubicCoeffs} (hc : c.IsPositive) :
    ∃ R : ℝ, 0 < R ∧ 0 < (quarticPoly c).eval R ∧ 0 < (quarticPoly c).eval (-R) := by
  have ha₂₂ : 0 < c.a₂₂ := hc.2.2.2.1
  set M := |3 * c.a₂₁ - c.b₂₂| + 3 * |c.a₁₂ - c.b₂₁| + |c.a₁₁ - 3 * c.b₁₂| + |c.b₁₁|
  refine ⟨max 1 (2 * M / c.a₂₂ + 1), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_, ?_⟩
  · set R := max 1 (2 * M / c.a₂₂ + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hR_abs : |R| = R := abs_of_pos hR_pos
    refine quarticPoly_eval_pos_of_large_abs hc ?_ ?_
    · rw [hR_abs]
      exact le_max_left _ _
    · rw [hR_abs]
      have hgt : 2 * M / c.a₂₂ < R :=
        lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      exact (div_lt_iff₀' ha₂₂).mp hgt
  · set R := max 1 (2 * M / c.a₂₂ + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hR_abs : |-R| = R := by rw [abs_neg, abs_of_pos hR_pos]
    refine quarticPoly_eval_pos_of_large_abs hc ?_ ?_
    · rw [hR_abs]
      exact le_max_left _ _
    · rw [hR_abs]
      have hgt : 2 * M / c.a₂₂ < R :=
        lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      exact (div_lt_iff₀' ha₂₂).mp hgt

/-- By the Intermediate Value Theorem, $P_4(\xi)$ has at least one strictly positive root and at
least one strictly negative root. -/
theorem exists_pos_and_neg_root_quarticPoly {c : CubicCoeffs} (hc : c.IsPositive) :
    (∃ ξ₁ : ℝ, 0 < ξ₁ ∧ (quarticPoly c).eval ξ₁ = 0) ∧
      (∃ ξ₂ : ℝ, ξ₂ < 0 ∧ (quarticPoly c).eval ξ₂ = 0) := by
  obtain ⟨R, hR_pos, hR_eval, hnegR_eval⟩ := exists_pos_large_quarticPoly_eval_pos hc
  have hzero_eval : (quarticPoly c).eval 0 < 0 := quarticPoly_eval_zero_lt_zero hc
  have hcont : Continuous fun ξ : ℝ ↦ (quarticPoly c).eval ξ := (quarticPoly c).continuous
  refine ⟨?_, ?_⟩
  · have hmem : (0 : ℝ) ∈ Ioo ((quarticPoly c).eval 0) ((quarticPoly c).eval R) :=
      ⟨hzero_eval, hR_eval⟩
    obtain ⟨ξ₁, hξ₁_mem, hξ₁_eval⟩ :=
      intermediate_value_Ioo (le_of_lt hR_pos) hcont.continuousOn hmem
    exact ⟨ξ₁, hξ₁_mem.1, hξ₁_eval⟩
  · have hmem : (0 : ℝ) ∈ Ioo ((quarticPoly c).eval 0) ((quarticPoly c).eval (-R)) :=
      ⟨hzero_eval, hnegR_eval⟩
    obtain ⟨ξ₂, hξ₂_mem, hξ₂_eval⟩ :=
      intermediate_value_Ioo' (by linarith : -R ≤ 0) hcont.continuousOn hmem
    exact ⟨ξ₂, hξ₂_mem.2, hξ₂_eval⟩

/-- The set of positive roots of $P_4(\xi)$ is finite. -/
theorem finite_pos_root_quarticPoly {c : CubicCoeffs} (hc : c.IsPositive) :
    {ξ : ℝ | 0 < ξ ∧ (quarticPoly c).eval ξ = 0}.Finite := by
  classical
  have hp0 : quarticPoly c ≠ 0 := quarticPoly_ne_zero hc.2.2.2.1
  refine ((quarticPoly c).roots.toFinset.finite_toSet).subset ?_
  intro ξ hξ
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp0, IsRoot]
  exact hξ.2

/-- The quartic polynomial $P_4(\xi)$ has at least one positive root. -/
theorem one_le_ncard_pos_root_quarticPoly {c : CubicCoeffs} (hc : c.IsPositive) :
    1 ≤ {ξ : ℝ | 0 < ξ ∧ (quarticPoly c).eval ξ = 0}.ncard := by
  obtain ⟨⟨ξ₁, hξ₁_pos, hξ₁_eval⟩, _⟩ := exists_pos_and_neg_root_quarticPoly hc
  have hne : {ξ : ℝ | 0 < ξ ∧ (quarticPoly c).eval ξ = 0}.Nonempty :=
    ⟨ξ₁, hξ₁_pos, hξ₁_eval⟩
  exact Nat.succ_le_of_lt ((Set.ncard_pos (finite_pos_root_quarticPoly hc)).mpr hne)

/-- The quartic polynomial $P_4(\xi)$ has at most three positive roots (since it has degree $4$
and at least one negative root). -/
theorem ncard_pos_root_quarticPoly_le_three {c : CubicCoeffs} (hc : c.IsPositive) :
    {ξ : ℝ | 0 < ξ ∧ (quarticPoly c).eval ξ = 0}.ncard ≤ 3 := by
  classical
  have ha₂₂ : 0 < c.a₂₂ := hc.2.2.2.1
  have hp0 : quarticPoly c ≠ 0 := quarticPoly_ne_zero ha₂₂
  obtain ⟨_, ⟨ξ₂, hξ₂_neg, hξ₂_eval⟩⟩ := exists_pos_and_neg_root_quarticPoly hc
  set S := {ξ : ℝ | 0 < ξ ∧ (quarticPoly c).eval ξ = 0}
  have hS_fin : S.Finite := finite_pos_root_quarticPoly hc
  have hnot_mem : ξ₂ ∉ S := fun h ↦ lt_asymm hξ₂_neg h.1
  have hsub : insert ξ₂ S ⊆ ((quarticPoly c).roots.toFinset : Set ℝ) := by
    intro ξ hξ
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp0, IsRoot]
    rcases mem_insert_iff.mp hξ with rfl | hmem
    · exact hξ₂_eval
    · exact hmem.2
  have hcard_le : (insert ξ₂ S).ncard ≤ 4 := by
    calc
      (insert ξ₂ S).ncard ≤ ((quarticPoly c).roots.toFinset : Set ℝ).ncard :=
        Set.ncard_le_ncard hsub ((quarticPoly c).roots.toFinset.finite_toSet)
      _ = (quarticPoly c).roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ (quarticPoly c).roots.card := Multiset.toFinset_card_le _
      _ ≤ (quarticPoly c).natDegree := (quarticPoly c).card_roots'
      _ = 4 := quarticPoly_natDegree ha₂₂
  rw [Set.ncard_insert_of_notMem hnot_mem hS_fin] at hcard_le
  omega

/-- The set of nontrivial positive fixed points of $\mathcal{C}$ is finite. -/
theorem finite_cubicFixedPoint {c : CubicCoeffs} (hc : c.IsPositive) :
    {p : ℝ × ℝ | p ∈ NonzeroPosCone2 ∧ cubicOperator c p = p}.Finite :=
  (Equiv.set_finite_iff (cubicFixedPointEquivPosRoot hc)).mpr (finite_pos_root_quarticPoly hc)

/-- The cubic operator $\mathcal{C}$ has at least one nontrivial positive fixed point. -/
theorem one_le_ncard_cubicFixedPoint {c : CubicCoeffs} (hc : c.IsPositive) :
    1 ≤ {p : ℝ × ℝ | p ∈ NonzeroPosCone2 ∧ cubicOperator c p = p}.ncard := by
  rw [ncard_cubicFixedPoint_eq hc]
  exact one_le_ncard_pos_root_quarticPoly hc

/-- The cubic operator $\mathcal{C}$ has at most three nontrivial positive fixed points. -/
theorem ncard_cubicFixedPoint_le_three {c : CubicCoeffs} (hc : c.IsPositive) :
    {p : ℝ × ℝ | p ∈ NonzeroPosCone2 ∧ cubicOperator c p = p}.ncard ≤ 3 := by
  rw [ncard_cubicFixedPoint_eq hc]
  exact ncard_pos_root_quarticPoly_le_three hc

/-- Lemma `l4.4.` (lower bound in $\mathbb{R}_2^>$): $1 \le N_{\mathrm{fix}}^>(\mathcal{C})$. -/
theorem one_le_ncard_strictPos_cubicFixedPoint {c : CubicCoeffs} (hc : c.IsPositive) :
    1 ≤ {p : ℝ × ℝ | p ∈ StrictPosCone2 ∧ cubicOperator c p = p}.ncard := by
  rw [← cubicFixedPoint_mem_nonzeroPosCone2_iff_strictPosCone2 hc]
  exact one_le_ncard_cubicFixedPoint hc

/-- Lemma `l4.4.` (upper bound in $\mathbb{R}_2^>$): $N_{\mathrm{fix}}^>(\mathcal{C}) \le 3$. -/
theorem ncard_strictPos_cubicFixedPoint_le_three {c : CubicCoeffs} (hc : c.IsPositive) :
    {p : ℝ × ℝ | p ∈ StrictPosCone2 ∧ cubicOperator c p = p}.ncard ≤ 3 := by
  rw [← cubicFixedPoint_mem_nonzeroPosCone2_iff_strictPosCone2 hc]
  exact ncard_cubicFixedPoint_le_three hc

end Papers.arxiv_2306_08496
