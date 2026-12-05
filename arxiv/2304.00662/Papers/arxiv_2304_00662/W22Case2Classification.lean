module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Laraiedh, Sergei Silvestrov,
   "Averaging operators on $q$-deformed Witt and $q$-deformed $W(2,2)$ algebras",
   arXiv:2304.00662 (v1), https://arxiv.org/abs/2304.00662, DOI:
   https://doi.org/10.1080/00927872.2025.2460101. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00662.W22DegZeroClassification

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

/-!
# Section 4 Case 2 Paper Operators, Induced Brackets, Multiplicativity, and Counterexamples

This module formalizes the explicit degree-$0$ operator families $P_0^1, \dots, P_0^5$, induced
brackets $\{ \cdot, \cdot \}^1, \dots, \{ \cdot, \cdot \}^5$, multiplicativity characterizations
at $q \in \{1, -1\}$ and $q^2 = -1$, and concrete counterexamples on $\mathcal{W}^1$ over
$\mathbb{Q}$ and at $q^2 = -1$ over $\mathbb{Q}(i)$ corresponding to Section 4 Case 2 of
Laraiedh and Silvestrov (`arXiv:2304.00662v1`).

## Main declarations

- `Papers.«arxiv-2304.00662».QDeformedWitt.paperW22DegZeroOp1`..`paperW22DegZeroOp5`,
  `paperW22DegZeroLeibniz1`, `paperW22DegZeroLeibniz1W`,
  `paperW22DegZeroLeibniz2`..`paperW22DegZeroLeibniz5`.
- `Papers.«arxiv-2304.00662».QDeformedWitt.isMultiplicative_w22Twist_specialParam_iff_eq_zero`,
  `isMultiplicative_averagingBracket_w22SpecialParam_iff_eq_zero`,
  `isMultiplicative_paperW22DegZeroLeibniz_iff`,
  `isMultiplicative_paperW22DegZeroLeibniz3_of_sq_eq_neg_one`.
- `Papers.«arxiv-2304.00662».QDeformedWitt.exists_w22DegZeroOp_prop2_counterexample`,
  `exists_w22DegZeroOp_prop3_counterexample`,
  `not_isAveragingOp_paperW22DegZeroOp1`..`5`,
  `isAveragingOp_w22DegZero_linear_counterexample`,
  `isAveragingOp_w22DegZero_sq_counterexample`,
  `not_isHomLeibniz_paperW22DegZeroLeibniz1`..`5`,
  `exists_w22DegZero_sq_eq_neg_one_multiplicative_counterexample`.

## Source correspondence

- Ismail Laraiedh and Sergei Silvestrov, `arXiv:2304.00662v1`
  (`main.tex`, Section 4 Case 2, lines 1698–1925):
  `\label{prop2:q=1,-1}`, `\label{prop3:q=1,-1}`, `\label{classification 2:q-1,-1}`,
  `\label{thm:Leibniz}`, and Proposition (lines 1898–1924).

- Formalization notes:
  1. Propositions `\label{prop2:q=1,-1}` and `\label{prop3:q=1,-1}` and Theorem
     `\label{classification 2:q-1,-1}` specialize only to $n = 0$, omit the zero-multiplier branches
     $(\mu_2, \mu_3) = (0, 0)$ and $\mu_1 = 0$, set $g_1(m) = 0$ rather than $g_1(m) = g_1(0)$ for
     $(\mu_2, \mu_3) = (1, 1)$, leave $\nu_1, \dots, \nu_4$ unconstrained, and omit non-constant
     solutions (`isAveragingOp_w22DegZero_linear_counterexample`,
     `isAveragingOp_w22DegZero_sq_counterexample`).
  2. In Theorem `\label{thm:Leibniz}` item (i) (line 1857), $\{W_m, W_n\}^1$ prints $L_{m+n}$
     whereas $[P_0^1(W_m), W_n]$ in the proof (line 1893) yields $W_{m+n}$; both are formalized via
     `paperW22DegZeroLeibniz1` and `paperW22DegZeroLeibniz1W`.
  3. Proposition 4.15 (lines 1898–1900) sits inside Section 4 Case 2
     ($(q, d) \in \{1\} \times \mathbb{Z} \cup \{-1\} \times 2\mathbb{Z}$), so $q \in \{1, -1\}$
     and $\beta \neq 0$ are the ambient parameter scope (not repeated in the statement itself).
     `isMultiplicative_paperW22DegZeroLeibniz_iff` formalizes Proposition 4.15 under
     `q = 1 ∨ q = -1` and `β ≠ 0`, while
     `exists_w22DegZero_sq_eq_neg_one_multiplicative_counterexample` records that outside Case 2
     ($q^2 = -1$), `paperW22DegZeroLeibniz3` is multiplicative.
-/

@[expose] public section

namespace Papers.arxiv_2304_00662

namespace QDeformedWitt

section Operators

variable {K : Type*} [Field K]

/-! ### Paper degree-$0$ operators, induced brackets, and multiplicativity -/

variable (K) in
/-- First degree-$0$ operator family $P_0^1$. -/
noncomputable def paperW22DegZeroOp1 (ν₁ ν₂ ν₃ ν₄ γ : K) : Module.End K (W22Space K) :=
  w22DegZeroOp K (fun m ↦ if m = 0 then ν₁ else 0) (fun m ↦ (if m = 0 then ν₃ else 0) + γ)
    (fun m ↦ if m = 0 then ν₂ else 0) (fun m ↦ if m = 0 then ν₄ else 0)

variable (K) in
/-- Second degree-$0$ operator family $P_0^2$. -/
noncomputable def paperW22DegZeroOp2 (ν₁ ν₂ ν₃ ν₄ β γ : K) : Module.End K (W22Space K) :=
  w22DegZeroOp K (fun m ↦ (if m = 0 then ν₁ else 0) + β) (fun m ↦ (if m = 0 then ν₃ else 0) + γ)
    (fun m ↦ if m = 0 then ν₂ else 0) (fun m ↦ if m = 0 then ν₄ else 0)

variable (K) in
/-- Third degree-$0$ operator family $P_0^3$. -/
noncomputable def paperW22DegZeroOp3 (ν₁ ν₂ ν₃ ν₄ β : K) : Module.End K (W22Space K) :=
  w22DegZeroOp K (fun m ↦ (if m = 0 then ν₁ else 0) + β) (fun m ↦ if m = 0 then ν₃ else 0)
    (fun m ↦ if m = 0 then ν₂ else 0) (fun m ↦ (if m = 0 then ν₄ else 0) + β)

variable (K) in
/-- Fourth degree-$0$ operator family $P_0^4$. -/
noncomputable def paperW22DegZeroOp4 (ν₁ ν₂ ν₃ ν₄ γ β : K) : Module.End K (W22Space K) :=
  w22DegZeroOp K (fun m ↦ (if m = 0 then ν₁ else 0) + γ) (fun m ↦ if m = 0 then ν₃ else 0)
    (fun m ↦ if m = 0 then ν₂ else 0) (fun m ↦ (if m = 0 then ν₄ else 0) + β)

variable (K) in
/-- Fifth degree-$0$ operator family $P_0^5$. -/
noncomputable def paperW22DegZeroOp5 (ν₁ ν₂ ν₃ ν₄ γ θ β : K) : Module.End K (W22Space K) :=
  w22DegZeroOp K (fun m ↦ (if m = 0 then ν₁ else 0) + γ)
    (fun m ↦ (if m = 0 then ν₃ else 0) + (γ * θ - γ ^ 2) / β)
    (fun m ↦ (if m = 0 then ν₂ else 0) + β) (fun m ↦ (if m = 0 then ν₄ else 0) + θ - γ)

@[simp, grind =] theorem paperW22DegZeroOp1_L (ν₁ ν₂ ν₃ ν₄ γ : K) (m : ℤ) :
    paperW22DegZeroOp1 K ν₁ ν₂ ν₃ ν₄ γ (w22L m) =
      (if m = 0 then ν₁ else 0) • w22L m + ((if m = 0 then ν₃ else 0) + γ) • w22W m := by
  simp [paperW22DegZeroOp1]
@[simp, grind =] theorem paperW22DegZeroOp1_W (ν₁ ν₂ ν₃ ν₄ γ : K) (m : ℤ) :
    paperW22DegZeroOp1 K ν₁ ν₂ ν₃ ν₄ γ (w22W m) =
      (if m = 0 then ν₂ else 0) • w22L m + (if m = 0 then ν₄ else 0) • w22W m := by
  simp [paperW22DegZeroOp1]
@[simp, grind =] theorem paperW22DegZeroOp2_L (ν₁ ν₂ ν₃ ν₄ β γ : K) (m : ℤ) :
    paperW22DegZeroOp2 K ν₁ ν₂ ν₃ ν₄ β γ (w22L m) =
      ((if m = 0 then ν₁ else 0) + β) • w22L m + ((if m = 0 then ν₃ else 0) + γ) • w22W m := by
  simp [paperW22DegZeroOp2]
@[simp, grind =] theorem paperW22DegZeroOp2_W (ν₁ ν₂ ν₃ ν₄ β γ : K) (m : ℤ) :
    paperW22DegZeroOp2 K ν₁ ν₂ ν₃ ν₄ β γ (w22W m) =
      (if m = 0 then ν₂ else 0) • w22L m + (if m = 0 then ν₄ else 0) • w22W m := by
  simp [paperW22DegZeroOp2]
@[simp, grind =] theorem paperW22DegZeroOp3_L (ν₁ ν₂ ν₃ ν₄ β : K) (m : ℤ) :
    paperW22DegZeroOp3 K ν₁ ν₂ ν₃ ν₄ β (w22L m) =
      ((if m = 0 then ν₁ else 0) + β) • w22L m + (if m = 0 then ν₃ else 0) • w22W m := by
  simp [paperW22DegZeroOp3]
@[simp, grind =] theorem paperW22DegZeroOp3_W (ν₁ ν₂ ν₃ ν₄ β : K) (m : ℤ) :
    paperW22DegZeroOp3 K ν₁ ν₂ ν₃ ν₄ β (w22W m) =
      (if m = 0 then ν₂ else 0) • w22L m + ((if m = 0 then ν₄ else 0) + β) • w22W m := by
  simp [paperW22DegZeroOp3]
@[simp, grind =] theorem paperW22DegZeroOp4_L (ν₁ ν₂ ν₃ ν₄ γ β : K) (m : ℤ) :
    paperW22DegZeroOp4 K ν₁ ν₂ ν₃ ν₄ γ β (w22L m) =
      ((if m = 0 then ν₁ else 0) + γ) • w22L m + (if m = 0 then ν₃ else 0) • w22W m := by
  simp [paperW22DegZeroOp4]
@[simp, grind =] theorem paperW22DegZeroOp4_W (ν₁ ν₂ ν₃ ν₄ γ β : K) (m : ℤ) :
    paperW22DegZeroOp4 K ν₁ ν₂ ν₃ ν₄ γ β (w22W m) =
      (if m = 0 then ν₂ else 0) • w22L m + ((if m = 0 then ν₄ else 0) + β) • w22W m := by
  simp [paperW22DegZeroOp4]
@[simp, grind =] theorem paperW22DegZeroOp5_L (ν₁ ν₂ ν₃ ν₄ γ θ β : K) (m : ℤ) :
    paperW22DegZeroOp5 K ν₁ ν₂ ν₃ ν₄ γ θ β (w22L m) =
      ((if m = 0 then ν₁ else 0) + γ) • w22L m +
        ((if m = 0 then ν₃ else 0) + (γ * θ - γ ^ 2) / β) • w22W m := by
  simp [paperW22DegZeroOp5]
@[simp, grind =] theorem paperW22DegZeroOp5_W (ν₁ ν₂ ν₃ ν₄ γ θ β : K) (m : ℤ) :
    paperW22DegZeroOp5 K ν₁ ν₂ ν₃ ν₄ γ θ β (w22W m) =
      ((if m = 0 then ν₂ else 0) + β) • w22L m +
        ((if m = 0 then ν₄ else 0) + θ - γ) • w22W m := by
  simp [paperW22DegZeroOp5]

variable (K) in
/-- First degree-$0$ bracket family $\{\cdot, \cdot\}^1$ as printed in the statement (with
$\{W_m, W_n\}^1 = \nu_2 \delta_{m,0} [m - n]_q L_{m+n}$). -/
noncomputable def paperW22DegZeroLeibniz1 (q ν₁ ν₂ ν₃ ν₄ γ : K) :
    W22Space K →ₗ[K] W22Space K →ₗ[K] W22Space K :=
  (w22Basis K).constr K fun i ↦ (w22Basis K).constr K fun j ↦ match i, j with
    | Sum.inl m, Sum.inl n =>
      ((if m = 0 then ν₁ else 0) * qBracket q (m - n)) • w22L (m + n) +
        (((if m = 0 then ν₃ else 0) + γ) * qBracket q (m - n)) • w22W (m + n)
    | Sum.inl m, Sum.inr n => ((if m = 0 then ν₁ else 0) * qBracket q (m - n)) • w22W (m + n)
    | Sum.inr m, Sum.inl n =>
      ((if m = 0 then ν₂ else 0) * qBracket q (m - n)) • w22L (m + n) +
        ((if m = 0 then ν₄ else 0) * qBracket q (m - n)) • w22W (m + n)
    | Sum.inr m, Sum.inr n => ((if m = 0 then ν₂ else 0) * qBracket q (m - n)) • w22L (m + n)

variable (K) in
/-- First degree-$0$ bracket family $[P_0^1(\cdot), \cdot]_q$ matching the proof computation. -/
noncomputable def paperW22DegZeroLeibniz1W (q ν₁ ν₂ ν₃ ν₄ γ : K) :
    W22Space K →ₗ[K] W22Space K →ₗ[K] W22Space K :=
  HomBracket.averagingBracket (w22Bracket K q) (paperW22DegZeroOp1 K ν₁ ν₂ ν₃ ν₄ γ)

variable (K) in
/-- Second degree-$0$ bracket family $\{\cdot, \cdot\}^2 = [P_0^2(\cdot), \cdot]_q$. -/
noncomputable def paperW22DegZeroLeibniz2 (q ν₁ ν₂ ν₃ ν₄ β γ : K) :
    W22Space K →ₗ[K] W22Space K →ₗ[K] W22Space K :=
  HomBracket.averagingBracket (w22Bracket K q) (paperW22DegZeroOp2 K ν₁ ν₂ ν₃ ν₄ β γ)

variable (K) in
/-- Third degree-$0$ bracket family $\{\cdot, \cdot\}^3 = [P_0^3(\cdot), \cdot]_q$. -/
noncomputable def paperW22DegZeroLeibniz3 (q ν₁ ν₂ ν₃ ν₄ β : K) :
    W22Space K →ₗ[K] W22Space K →ₗ[K] W22Space K :=
  HomBracket.averagingBracket (w22Bracket K q) (paperW22DegZeroOp3 K ν₁ ν₂ ν₃ ν₄ β)

variable (K) in
/-- Fourth degree-$0$ bracket family $\{\cdot, \cdot\}^4 = [P_0^4(\cdot), \cdot]_q$. -/
noncomputable def paperW22DegZeroLeibniz4 (q ν₁ ν₂ ν₃ ν₄ γ β : K) :
    W22Space K →ₗ[K] W22Space K →ₗ[K] W22Space K :=
  HomBracket.averagingBracket (w22Bracket K q) (paperW22DegZeroOp4 K ν₁ ν₂ ν₃ ν₄ γ β)

variable (K) in
/-- Fifth degree-$0$ bracket family $\{\cdot, \cdot\}^5 = [P_0^5(\cdot), \cdot]_q$. -/
noncomputable def paperW22DegZeroLeibniz5 (q ν₁ ν₂ ν₃ ν₄ γ θ β : K) :
    W22Space K →ₗ[K] W22Space K →ₗ[K] W22Space K :=
  HomBracket.averagingBracket (w22Bracket K q) (paperW22DegZeroOp5 K ν₁ ν₂ ν₃ ν₄ γ θ β)

@[simp, grind =] theorem paperW22DegZeroLeibniz1_L_L (q ν₁ ν₂ ν₃ ν₄ γ : K) (m n : ℤ) :
    paperW22DegZeroLeibniz1 K q ν₁ ν₂ ν₃ ν₄ γ (w22L m) (w22L n) =
      ((if m = 0 then ν₁ else 0) * qBracket q (m - n)) • w22L (m + n) +
        (((if m = 0 then ν₃ else 0) + γ) * qBracket q (m - n)) • w22W (m + n) := by
  rw [paperW22DegZeroLeibniz1, ← w22Basis_inl K m, ← w22Basis_inl K n, (w22Basis K).constr_basis,
    (w22Basis K).constr_basis]
@[simp, grind =] theorem paperW22DegZeroLeibniz1_L_W (q ν₁ ν₂ ν₃ ν₄ γ : K) (m n : ℤ) :
    paperW22DegZeroLeibniz1 K q ν₁ ν₂ ν₃ ν₄ γ (w22L m) (w22W n) =
      ((if m = 0 then ν₁ else 0) * qBracket q (m - n)) • w22W (m + n) := by
  rw [paperW22DegZeroLeibniz1, ← w22Basis_inl K m, ← w22Basis_inr K n, (w22Basis K).constr_basis,
    (w22Basis K).constr_basis]
@[simp, grind =] theorem paperW22DegZeroLeibniz1_W_L (q ν₁ ν₂ ν₃ ν₄ γ : K) (m n : ℤ) :
    paperW22DegZeroLeibniz1 K q ν₁ ν₂ ν₃ ν₄ γ (w22W m) (w22L n) =
      ((if m = 0 then ν₂ else 0) * qBracket q (m - n)) • w22L (m + n) +
        ((if m = 0 then ν₄ else 0) * qBracket q (m - n)) • w22W (m + n) := by
  rw [paperW22DegZeroLeibniz1, ← w22Basis_inr K m, ← w22Basis_inl K n, (w22Basis K).constr_basis,
    (w22Basis K).constr_basis]
@[simp, grind =] theorem paperW22DegZeroLeibniz1_W_W (q ν₁ ν₂ ν₃ ν₄ γ : K) (m n : ℤ) :
    paperW22DegZeroLeibniz1 K q ν₁ ν₂ ν₃ ν₄ γ (w22W m) (w22W n) =
      ((if m = 0 then ν₂ else 0) * qBracket q (m - n)) • w22L (m + n) := by
  rw [paperW22DegZeroLeibniz1, ← w22Basis_inr K m, ← w22Basis_inr K n, (w22Basis K).constr_basis,
    (w22Basis K).constr_basis]
@[simp, grind =] theorem paperW22DegZeroLeibniz1W_apply (q ν₁ ν₂ ν₃ ν₄ γ : K) (x y : W22Space K) :
    paperW22DegZeroLeibniz1W K q ν₁ ν₂ ν₃ ν₄ γ x y =
      w22Bracket K q (paperW22DegZeroOp1 K ν₁ ν₂ ν₃ ν₄ γ x) y := rfl
@[simp, grind =] theorem paperW22DegZeroLeibniz2_apply (q ν₁ ν₂ ν₃ ν₄ β γ : K) (x y : W22Space K) :
    paperW22DegZeroLeibniz2 K q ν₁ ν₂ ν₃ ν₄ β γ x y =
      w22Bracket K q (paperW22DegZeroOp2 K ν₁ ν₂ ν₃ ν₄ β γ x) y := rfl
@[simp, grind =] theorem paperW22DegZeroLeibniz3_apply (q ν₁ ν₂ ν₃ ν₄ β : K) (x y : W22Space K) :
    paperW22DegZeroLeibniz3 K q ν₁ ν₂ ν₃ ν₄ β x y =
      w22Bracket K q (paperW22DegZeroOp3 K ν₁ ν₂ ν₃ ν₄ β x) y := rfl
@[simp, grind =] theorem paperW22DegZeroLeibniz4_apply (q ν₁ ν₂ ν₃ ν₄ γ β : K) (x y : W22Space K) :
    paperW22DegZeroLeibniz4 K q ν₁ ν₂ ν₃ ν₄ γ β x y =
      w22Bracket K q (paperW22DegZeroOp4 K ν₁ ν₂ ν₃ ν₄ γ β x) y := rfl
@[simp, grind =]
theorem paperW22DegZeroLeibniz5_apply (q ν₁ ν₂ ν₃ ν₄ γ θ β : K) (x y : W22Space K) :
    paperW22DegZeroLeibniz5 K q ν₁ ν₂ ν₃ ν₄ γ θ β x y =
      w22Bracket K q (paperW22DegZeroOp5 K ν₁ ν₂ ν₃ ν₄ γ θ β x) y := rfl

/-! ### Multiplicativity criteria at $q \in \{1, -1\}$ and $q^2 = -1$ -/

private lemma neg_one_zpow_mul_self (k : ℤ) : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by
  rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), ← two_mul, zpow_mul, zpow_two]; simp

private lemma neg_one_zpow_neg (k : ℤ) : (-1 : K) ^ (-k) = (-1 : K) ^ k :=
  (zpow_neg (-1 : K) k).trans (inv_eq_of_mul_eq_one_right (neg_one_zpow_mul_self k))

private theorem w22Twist_comp_self_eq_four_smul_id {q : K} (hq : q = 1 ∨ q = -1) :
    (w22Twist K q).comp (w22Twist K q) = (4 : K) • LinearMap.id := by
  have hsq (n : ℤ) : (q ^ n + q ^ (-n)) * (q ^ n + q ^ (-n)) = 4 := by
    rcases hq with rfl | rfl
    · norm_num
    · rw [neg_one_zpow_neg]; linear_combination 4 * neg_one_zpow_mul_self (K := K) n
  refine w22_ext_L_W (fun n ↦ ?_) (fun n ↦ ?_) <;>
    simp only [LinearMap.comp_apply, w22Twist_L, w22Twist_W, map_smul, smul_smul, hsq n,
      LinearMap.smul_apply, LinearMap.id_apply]

/-- Over a field $K$ of characteristic zero, for $q \in \{1, -1\}$, any bilinear bracket `B` on
`W22Space K` is multiplicative with respect to `w22Twist K q` if and only if `B = 0`. -/
theorem isMultiplicative_w22Twist_specialParam_iff_eq_zero [CharZero K] {q : K}
    (hq : q = 1 ∨ q = -1) (B : W22Space K →ₗ[K] W22Space K →ₗ[K] W22Space K) :
    HomBracket.IsMultiplicative B (w22Twist K q) ↔ B = 0 := by
  refine ⟨fun hM ↦ LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_,
    fun h0 ↦ by rw [h0]; infer_instance⟩
  have hα2 (z : W22Space K) : w22Twist K q (w22Twist K q z) = (4 : K) • z := by
    simpa [LinearMap.comp_apply] using
      LinearMap.congr_fun (w22Twist_comp_self_eq_four_smul_id (K := K) hq) z
  have hstep : (4 : K) • B x y = (16 : K) • B x y := by
    calc (4 : K) • B x y = w22Twist K q (w22Twist K q (B x y)) := (hα2 (B x y)).symm
      _ = B (w22Twist K q (w22Twist K q x)) (w22Twist K q (w22Twist K q y)) := by
        rw [hM.map_bracket, hM.map_bracket]
      _ = (16 : K) • B x y := by
        rw [hα2 x, hα2 y, LinearMap.map_smul₂, map_smul, smul_smul]; norm_num
  have hsub : ((16 : K) - 4) • B x y = 0 := by rw [sub_smul, sub_eq_zero]; exact hstep.symm
  norm_num at hsub; exact hsub

/-- Over a field $K$ of characteristic zero, for $q \in \{1, -1\}$ and any endomorphism
`P : Module.End K (W22Space K)`, `HomBracket.averagingBracket (w22Bracket K q) P` is multiplicative
with respect to `w22Twist K q` iff `HomBracket.averagingBracket (w22Bracket K q) P = 0`. -/
theorem isMultiplicative_averagingBracket_w22SpecialParam_iff_eq_zero [CharZero K] {q : K}
    (hq : q = 1 ∨ q = -1) (P : Module.End K (W22Space K)) :
    HomBracket.IsMultiplicative (HomBracket.averagingBracket (w22Bracket K q) P) (w22Twist K q) ↔
      HomBracket.averagingBracket (w22Bracket K q) P = 0 :=
  isMultiplicative_w22Twist_specialParam_iff_eq_zero hq _

/-- For $q \in \{1, -1\}$ over a field of characteristic zero, `paperW22DegZeroLeibniz1` is
multiplicative with respect to `w22Twist K q` iff $\nu_1 = \nu_2 = \nu_3 = \nu_4 = \gamma = 0$. -/
theorem isMultiplicative_paperW22DegZeroLeibniz1_iff [CharZero K] {q ν₁ ν₂ ν₃ ν₄ γ : K}
    (hq : q = 1 ∨ q = -1) :
    HomBracket.IsMultiplicative (paperW22DegZeroLeibniz1 K q ν₁ ν₂ ν₃ ν₄ γ) (w22Twist K q) ↔
      ν₁ = 0 ∧ ν₂ = 0 ∧ ν₃ = 0 ∧ ν₄ = 0 ∧ γ = 0 := by
  rw [isMultiplicative_w22Twist_specialParam_iff_eq_zero hq]
  have hq0 : q ≠ 0 := by rcases hq with rfl | rfl <;> norm_num
  have hbr1 : qBracket q 1 = 1 := qBracket_one_index hq0
  have hbrm1 : qBracket q (-1) = -1 := by rw [qBracket_neg, hbr1]
  refine ⟨fun h0 ↦ ?_, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ?_⟩
  · have h10 : paperW22DegZeroLeibniz1 K q ν₁ ν₂ ν₃ ν₄ γ (w22L 1) (w22L 0) = 0 := by simp [h0]
    have h01 : paperW22DegZeroLeibniz1 K q ν₁ ν₂ ν₃ ν₄ γ (w22L 0) (w22L 1) = 0 := by simp [h0]
    have hw01 : paperW22DegZeroLeibniz1 K q ν₁ ν₂ ν₃ ν₄ γ (w22W 0) (w22L 1) = 0 := by simp [h0]
    simp only [paperW22DegZeroLeibniz1_L_L, paperW22DegZeroLeibniz1_W_L, sub_zero, zero_sub, hbr1,
      hbrm1, ↓reduceIte, one_ne_zero, zero_add, add_zero, mul_one, mul_neg,
      w22_smul_L_add_smul_W_eq_zero_iff, neg_eq_zero] at h10 h01 hw01
    exact ⟨h01.1, hw01.1, by linear_combination h01.2 - h10.2, hw01.2, h10.2⟩
  · subst h1 h2 h3 h4 h5
    refine w22_ext_L_W₂ (fun m n ↦ ?_) (fun m n ↦ ?_) (fun m n ↦ ?_) (fun m n ↦ ?_) <;> simp

/-- For $q \in \{1, -1\}$ over a field of characteristic zero, `paperW22DegZeroLeibniz1W` is
multiplicative with respect to `w22Twist K q` iff $\nu_1 = \nu_2 = \nu_3 = \nu_4 = \gamma = 0$. -/
theorem isMultiplicative_paperW22DegZeroLeibniz1W_iff [CharZero K] {q ν₁ ν₂ ν₃ ν₄ γ : K}
    (hq : q = 1 ∨ q = -1) :
    HomBracket.IsMultiplicative (paperW22DegZeroLeibniz1W K q ν₁ ν₂ ν₃ ν₄ γ) (w22Twist K q) ↔
      ν₁ = 0 ∧ ν₂ = 0 ∧ ν₃ = 0 ∧ ν₄ = 0 ∧ γ = 0 := by
  rw [isMultiplicative_w22Twist_specialParam_iff_eq_zero hq]
  have hq0 : q ≠ 0 := by rcases hq with rfl | rfl <;> norm_num
  have hbr1 : qBracket q 1 = 1 := qBracket_one_index hq0
  have hbrm1 : qBracket q (-1) = -1 := by rw [qBracket_neg, hbr1]
  refine ⟨fun h0 ↦ ?_, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ?_⟩
  · have h10 : paperW22DegZeroLeibniz1W K q ν₁ ν₂ ν₃ ν₄ γ (w22L 1) (w22L 0) = 0 := by simp [h0]
    have h01 : paperW22DegZeroLeibniz1W K q ν₁ ν₂ ν₃ ν₄ γ (w22L 0) (w22L 1) = 0 := by simp [h0]
    have hw01 : paperW22DegZeroLeibniz1W K q ν₁ ν₂ ν₃ ν₄ γ (w22W 0) (w22L 1) = 0 := by simp [h0]
    simp only [paperW22DegZeroLeibniz1W_apply, paperW22DegZeroOp1_L, paperW22DegZeroOp1_W,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, w22Bracket_L_L, w22Bracket_W_L,
      sub_zero, zero_sub, hbr1, hbrm1, ↓reduceIte, one_ne_zero, zero_add, add_zero, smul_smul,
      mul_one, mul_neg, w22_smul_L_add_smul_W_eq_zero_iff, neg_eq_zero] at h10 h01 hw01
    exact ⟨h01.1, hw01.1, by linear_combination h01.2 - h10.2, hw01.2, h10.2⟩
  · subst h1 h2 h3 h4 h5
    refine w22_ext_L_W₂ (fun m n ↦ ?_) (fun m n ↦ ?_) (fun m n ↦ ?_) (fun m n ↦ ?_) <;> simp

/-- Unified `Fin 5`-indexed multiplicativity characterization for $q \in \{1, -1\}$ and
$\beta \neq 0$: among `paperW22DegZeroLeibniz1`–`5`, the $i$-th bracket is multiplicative with
respect to `w22Twist K q` iff $i = 0$ ($1$-based $i = 1$) and
$\nu_1 = \nu_2 = \nu_3 = \nu_4 = \gamma = 0$. -/
theorem isMultiplicative_paperW22DegZeroLeibniz_iff [CharZero K]
    {q ν₁ ν₂ ν₃ ν₄ γ θ β : K} (hq : q = 1 ∨ q = -1) (hβ : β ≠ 0) (i : Fin 5) :
    HomBracket.IsMultiplicative
        (match i with
        | 0 => paperW22DegZeroLeibniz1 K q ν₁ ν₂ ν₃ ν₄ γ
        | 1 => paperW22DegZeroLeibniz2 K q ν₁ ν₂ ν₃ ν₄ β γ
        | 2 => paperW22DegZeroLeibniz3 K q ν₁ ν₂ ν₃ ν₄ β
        | 3 => paperW22DegZeroLeibniz4 K q ν₁ ν₂ ν₃ ν₄ γ β
        | 4 => paperW22DegZeroLeibniz5 K q ν₁ ν₂ ν₃ ν₄ γ θ β)
        (w22Twist K q) ↔
      i = 0 ∧ ν₁ = 0 ∧ ν₂ = 0 ∧ ν₃ = 0 ∧ ν₄ = 0 ∧ γ = 0 := by
  have hbr1 : qBracket q 1 = 1 := qBracket_one_index (by rcases hq with rfl | rfl <;> norm_num)
  have ref {B} {P : Prop} (u v : W22Space K) (idx : ℤ ⊕ ℤ) (hv : B u v idx = β)
      (hM : HomBracket.IsMultiplicative B (w22Twist K q)) : P :=
    False.elim
      (hβ (hv ▸ by simp [(isMultiplicative_w22Twist_specialParam_iff_eq_zero hq B).mp hM]))
  fin_cases i <;> dsimp only
  · simpa using isMultiplicative_paperW22DegZeroLeibniz1_iff hq
  · exact ⟨ref (B := paperW22DegZeroLeibniz2 K q ν₁ ν₂ ν₃ ν₄ β γ) (w22L 1) (w22L 0) (Sum.inl 1)
      (by simp [hbr1, map_add, LinearMap.add_apply]), fun h ↦ nomatch h.1⟩
  · exact ⟨ref (B := paperW22DegZeroLeibniz3 K q ν₁ ν₂ ν₃ ν₄ β) (w22L 1) (w22L 0) (Sum.inl 1)
      (by simp [hbr1]), fun h ↦ nomatch h.1⟩
  · exact ⟨ref (B := paperW22DegZeroLeibniz4 K q ν₁ ν₂ ν₃ ν₄ γ β) (w22W 1) (w22L 0) (Sum.inr 1)
      (by simp [hbr1]), fun h ↦ nomatch h.1⟩
  · exact ⟨ref (B := paperW22DegZeroLeibniz5 K q ν₁ ν₂ ν₃ ν₄ γ θ β) (w22W 1) (w22L 0) (Sum.inl 1)
      (by simp [hbr1, map_add, LinearMap.add_apply]), fun h ↦ nomatch h.1⟩

/-- When $q^2 = -1$ over a field $K$ of characteristic zero, `paperW22DegZeroOp3 K 0 0 0 0 β` is an
averaging operator on $\mathcal{W}^q$, and its induced Hom-Leibniz algebra
`paperW22DegZeroLeibniz3 K q 0 0 0 0 β` is multiplicative with respect to `w22Twist K q`. -/
theorem isMultiplicative_paperW22DegZeroLeibniz3_of_sq_eq_neg_one [CharZero K] {q : K}
    (hq : q ^ 2 = -1) (β : K) :
    HomBracket.IsAveragingOp (w22Bracket K q) (w22Twist K q) (paperW22DegZeroOp3 K 0 0 0 0 β) ∧
      HomBracket.IsHomLeibniz (paperW22DegZeroLeibniz3 K q 0 0 0 0 β) (w22Twist K q) ∧
      HomBracket.IsMultiplicative (paperW22DegZeroLeibniz3 K q 0 0 0 0 β) (w22Twist K q) := by
  have hq0 : q ≠ 0 := by rintro rfl; norm_num at hq
  have hq1 : q ≠ 1 := by rintro rfl; norm_num at hq
  have hqm1 : q ≠ -1 := by rintro rfl; norm_num at hq
  have hq2 : q ^ (2 : ℤ) = -1 := by simpa using hq
  have hop : paperW22DegZeroOp3 K 0 0 0 0 β = β • LinearMap.id :=
    w22_ext_L_W (fun _ ↦ by simp) (fun _ ↦ by simp)
  have havg : HomBracket.IsAveragingOp (w22Bracket K q) (w22Twist K q)
      (paperW22DegZeroOp3 K 0 0 0 0 β) :=
    hop ▸ (HomBracket.isAveragingOp_id (w22Bracket K q) (w22Twist K q)).smul β
  have hlie : HomBracket.IsHomLie (w22Bracket K q) (w22Twist K q) := isHomLie_w22 hq0
  have hleib : HomBracket.IsHomLeibniz (paperW22DegZeroLeibniz3 K q 0 0 0 0 β) (w22Twist K q) :=
    @HomBracket.IsAveragingOp.isHomLeibniz_averagingBracket _ _ _ _ _ _ _ _ hlie.toIsHomLeibniz havg
  refine ⟨havg, hleib, ⟨fun x y ↦ ?_⟩⟩
  let B := paperW22DegZeroLeibniz3 K q 0 0 0 0 β
  let α := w22Twist K q
  suffices hbil : B.compr₂ α = B.compl₁₂ α α from
    LinearMap.congr_fun (LinearMap.congr_fun hbil x) y
  have hscalar (m n : ℤ) :
      β * qBracket q (m - n) * (q ^ (m + n) + q ^ (-(m + n))) =
        (q ^ n + q ^ (-n)) * ((q ^ m + q ^ (-m)) * (β * qBracket q (m - n))) := by
    have h2 : qBracket q (2 * (m - n)) = 0 := by
      rw [qBracket_eq_zero_iff hq0 hq1 hqm1]
      have hexp : q ^ (2 * (2 * (m - n))) = ((q ^ (2 : ℤ)) ^ (2 : ℤ)) ^ (m - n) := by
        rw [← zpow_mul, ← zpow_mul]
      rw [hexp, hq2]; norm_num
    have hmul := qBracket_two_mul hq0 (m - n); rw [h2] at hmul
    have hdiff : (q ^ m + q ^ (-m)) * (q ^ n + q ^ (-n)) - (q ^ (m + n) + q ^ (-(m + n))) =
        q ^ (m - n) + q ^ (-(m - n)) := by
      rw [zpow_add₀ hq0 m n, show -(m + n) = -m + -n by omega, zpow_add₀ hq0 (-m) (-n),
        show m - n = m + -n by omega, zpow_add₀ hq0 m (-n),
        show -(m + -n) = -m + n by omega, zpow_add₀ hq0 (-m) n]; ring
    exact sub_eq_zero.mp (by
      calc β * qBracket q (m - n) * (q ^ (m + n) + q ^ (-(m + n))) -
              (q ^ n + q ^ (-n)) * ((q ^ m + q ^ (-m)) * (β * qBracket q (m - n)))
          = -β * (((q ^ m + q ^ (-m)) * (q ^ n + q ^ (-n)) - (q ^ (m + n) + q ^ (-(m + n)))) *
              qBracket q (m - n)) := by ring
        _ = -β * 0 := by rw [hdiff, ← hmul]
        _ = 0 := mul_zero _)
  refine w22_ext_L_W₂ (fun m n ↦ ?_) (fun m n ↦ ?_) (fun m n ↦ ?_) (fun m n ↦ ?_) <;>
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, B, α,
      paperW22DegZeroLeibniz3_apply, hop, LinearMap.smul_apply, LinearMap.id_apply, w22Twist_L,
      w22Twist_W, map_smul, w22Bracket_L_L, w22Bracket_L_W, w22Bracket_W_L, w22Bracket_W_W,
      smul_zero, map_zero, smul_smul, hscalar m n]

end Operators

/-! ### Concrete counterexamples on $\mathcal{W}^1$ over $\mathbb{Q}$ and at $q^2 = -1$ -/

section Counterexamples

private lemma not_isAveragingOp_of_ne {P : Module.End ℚ (W22Space ℚ)} (u v : W22Space ℚ)
    (idx : ℤ ⊕ ℤ) (hne : w22Bracket ℚ 1 (P u) (P v) idx ≠ P (w22Bracket ℚ 1 (P u) v) idx) :
    ¬ HomBracket.IsAveragingOp (w22Bracket ℚ 1) (w22Twist ℚ 1) P :=
  fun hP ↦ hne (congrArg (· idx) (hP.map_bracket_left u v))

private lemma not_isHomLeibniz_of_ne {B : W22Space ℚ →ₗ[ℚ] W22Space ℚ →ₗ[ℚ] W22Space ℚ}
    (u v w : W22Space ℚ) (idx : ℤ ⊕ ℤ)
    (hne : B (w22Twist ℚ 1 u) (B v w) idx ≠
      (B (B u v) (w22Twist ℚ 1 w) + B (w22Twist ℚ 1 v) (B u w)) idx) :
    ¬ HomBracket.IsHomLeibniz B (w22Twist ℚ 1) :=
  fun hL ↦ hne (congrArg (· idx) (hL.hom_leibniz u v w))

/-- Necessary-condition counterexample on $\mathcal{W}^1$ over $\mathbb{Q}$:
$f_1 = \mathbf{1}_{2\mathbb{Z}}$ and $g_1 = f_2 = g_2 = 0$ defines a degree-$0$ averaging operator
with $f_2(0) = 0$ and $f_1(0) = 1 \neq 0$, yet $f_1(1) = 0 \neq f_1(0)$ and
$g_2(1) = 0 \neq f_1(0)$. -/
theorem exists_w22DegZeroOp_prop2_counterexample :
    ∃ f₁ g₁ f₂ g₂ : ℤ → ℚ,
      HomBracket.IsAveragingOp (w22Bracket ℚ 1) (w22Twist ℚ 1) (w22DegZeroOp ℚ f₁ g₁ f₂ g₂) ∧
        f₂ 0 = 0 ∧ f₁ 0 ≠ 0 ∧ f₁ 1 ≠ f₁ 0 ∧ g₂ 1 ≠ f₁ 0 := by
  classical
  let S : AddSubgroup ℤ := AddSubgroup.zmultiples 2
  have hS : S ≠ ⊥ := fun h ↦ (by decide : (2 : ℤ) ≠ 0)
    (AddSubgroup.mem_bot.mp (h ▸ AddSubgroup.mem_zmultiples 2))
  have h1S : (1 : ℤ) ∉ S := fun h ↦ by
    rcases AddSubgroup.mem_zmultiples_iff.mp h with ⟨k, hk⟩; rw [zsmul_eq_mul] at hk; omega
  refine ⟨fun m ↦ if m ∈ S then 1 else 0, 0, 0, 0, ?_, rfl, by simp [S.zero_mem],
    by simp [h1S, S.zero_mem], by simp [S.zero_mem]⟩
  rw [isAveragingOp_w22DegZeroOp_iff (qBracket_one_eq_zero_iff (K := ℚ))]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 0, S, one_ne_zero, hS,
    fun _ ↦ rfl, fun m ↦ by simp, rfl, rfl⟩)))))

/-- Necessary-condition counterexample on $\mathcal{W}^1$ over $\mathbb{Q}$: $f_2(0) = 1$,
$f_2(m) = 0$ ($m \neq 0$), and $f_1 = g_1 = g_2 = 0$ defines a degree-$0$ averaging operator with
$f_2(0) \neq 0$ and $f_2(1) = 0 \neq f_2(0)$. -/
theorem exists_w22DegZeroOp_prop3_counterexample :
    ∃ f₁ g₁ f₂ g₂ : ℤ → ℚ,
      HomBracket.IsAveragingOp (w22Bracket ℚ 1) (w22Twist ℚ 1) (w22DegZeroOp ℚ f₁ g₁ f₂ g₂) ∧
        f₂ 0 ≠ 0 ∧ f₂ 1 ≠ f₂ 0 := by
  refine ⟨0, 0, fun m ↦ if m = 0 then 1 else 0, 0, ?_, by simp, by simp⟩
  rw [isAveragingOp_w22DegZeroOp_iff (qBracket_one_eq_zero_iff (K := ℚ))]
  exact Or.inr (Or.inl fun m hm ↦ ⟨rfl, rfl, by simp [hm], rfl⟩)

/-- `paperW22DegZeroOp1 ℚ 1 0 0 0 1` ($\nu_1 = 1, \gamma = 1$) is not an averaging operator. -/
theorem not_isAveragingOp_paperW22DegZeroOp1 :
    ¬ HomBracket.IsAveragingOp (w22Bracket ℚ 1) (w22Twist ℚ 1) (paperW22DegZeroOp1 ℚ 1 0 0 0 1) :=
  not_isAveragingOp_of_ne (w22L 1) (w22L 0) (Sum.inr 1) (by norm_num)

/-- `paperW22DegZeroOp2 ℚ 0 0 0 0 1 1` ($\beta = 1, \gamma = 1$) is not an averaging operator. -/
theorem not_isAveragingOp_paperW22DegZeroOp2 :
    ¬ HomBracket.IsAveragingOp (w22Bracket ℚ 1) (w22Twist ℚ 1) (paperW22DegZeroOp2 ℚ 0 0 0 0 1 1) :=
  not_isAveragingOp_of_ne (w22L 1) (w22L 0) (Sum.inr 1) (by norm_num)

/-- `paperW22DegZeroOp3 ℚ 1 0 0 0 1` ($\nu_1 = 1, \beta = 1$) is not an averaging operator. -/
theorem not_isAveragingOp_paperW22DegZeroOp3 :
    ¬ HomBracket.IsAveragingOp (w22Bracket ℚ 1) (w22Twist ℚ 1) (paperW22DegZeroOp3 ℚ 1 0 0 0 1) :=
  not_isAveragingOp_of_ne (w22L 1) (w22L 0) (Sum.inl 1) (by norm_num)

/-- `paperW22DegZeroOp4 ℚ 0 0 0 0 0 1` ($\gamma = 0, \beta = 1$) is not an averaging operator. -/
theorem not_isAveragingOp_paperW22DegZeroOp4 :
    ¬ HomBracket.IsAveragingOp (w22Bracket ℚ 1) (w22Twist ℚ 1) (paperW22DegZeroOp4 ℚ 0 0 0 0 0 1) :=
  not_isAveragingOp_of_ne (w22W 1) (w22L 0) (Sum.inr 1) (by norm_num)

/-- `paperW22DegZeroOp5 ℚ 0 0 0 0 2 3 1` ($\gamma = 2, \theta = 3, \beta = 1$) is not averaging. -/
theorem not_isAveragingOp_paperW22DegZeroOp5 :
    ¬ HomBracket.IsAveragingOp (w22Bracket ℚ 1) (w22Twist ℚ 1)
        (paperW22DegZeroOp5 ℚ 0 0 0 0 2 3 1) :=
  not_isAveragingOp_of_ne (w22W 1) (w22L 0) (Sum.inr 1) (by norm_num)

private lemma ne_paperW22DegZeroOp_of_inr_one_ne_two {P : Module.End ℚ (W22Space ℚ)}
    (h12 : P (w22L 1) (Sum.inr 1) ≠ P (w22L 2) (Sum.inr 2)) (ν₁ ν₂ ν₃ ν₄ γ θ β : ℚ) :
    P ≠ paperW22DegZeroOp1 ℚ ν₁ ν₂ ν₃ ν₄ γ ∧ P ≠ paperW22DegZeroOp2 ℚ ν₁ ν₂ ν₃ ν₄ β γ ∧
      P ≠ paperW22DegZeroOp3 ℚ ν₁ ν₂ ν₃ ν₄ β ∧ P ≠ paperW22DegZeroOp4 ℚ ν₁ ν₂ ν₃ ν₄ γ β ∧
      P ≠ paperW22DegZeroOp5 ℚ ν₁ ν₂ ν₃ ν₄ γ θ β := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> apply h12 <;> rw [h] <;> simp

/-- Completeness counterexample on $\mathcal{W}^1$: $L_m \mapsto L_m + m W_m$, $W_m \mapsto 0$ is a
degree-$0$ averaging operator on $\mathcal{W}^1$ absent from $P_0^1, \dots, P_0^5$. -/
theorem isAveragingOp_w22DegZero_linear_counterexample :
    let P := w22DegZeroOp ℚ (fun _ ↦ 1) (fun m ↦ (m : ℚ)) 0 0
    HomBracket.IsAveragingOp (w22Bracket ℚ 1) (w22Twist ℚ 1) P ∧
      ∀ ν₁ ν₂ ν₃ ν₄ γ θ β : ℚ,
        P ≠ paperW22DegZeroOp1 ℚ ν₁ ν₂ ν₃ ν₄ γ ∧ P ≠ paperW22DegZeroOp2 ℚ ν₁ ν₂ ν₃ ν₄ β γ ∧
          P ≠ paperW22DegZeroOp3 ℚ ν₁ ν₂ ν₃ ν₄ β ∧ P ≠ paperW22DegZeroOp4 ℚ ν₁ ν₂ ν₃ ν₄ γ β ∧
          P ≠ paperW22DegZeroOp5 ℚ ν₁ ν₂ ν₃ ν₄ γ θ β := by
  classical
  refine ⟨?_, ne_paperW22DegZeroOp_of_inr_one_ne_two (by norm_num)⟩
  rw [isAveragingOp_w22DegZeroOp_iff (qBracket_one_eq_zero_iff (K := ℚ))]
  have htop : (⊤ : AddSubgroup ℤ) ≠ ⊥ := fun h ↦
    one_ne_zero (AddSubgroup.mem_bot.mp (h ▸ AddSubgroup.mem_top (1 : ℤ)))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 1, ⊤, one_ne_zero, htop,
    fun m ↦ by simp, fun m ↦ by simp, rfl, rfl⟩)))))

/-- Completeness counterexample on $\mathcal{W}^1$: $L_m \mapsto m^2 W_m$, $W_m \mapsto 0$ is a
degree-$0$ averaging operator on $\mathcal{W}^1$ absent from $P_0^1, \dots, P_0^5$. -/
theorem isAveragingOp_w22DegZero_sq_counterexample :
    let P := w22DegZeroOp ℚ 0 (fun m ↦ (m : ℚ) ^ 2) 0 0
    HomBracket.IsAveragingOp (w22Bracket ℚ 1) (w22Twist ℚ 1) P ∧
      ∀ ν₁ ν₂ ν₃ ν₄ γ θ β : ℚ,
        P ≠ paperW22DegZeroOp1 ℚ ν₁ ν₂ ν₃ ν₄ γ ∧ P ≠ paperW22DegZeroOp2 ℚ ν₁ ν₂ ν₃ ν₄ β γ ∧
          P ≠ paperW22DegZeroOp3 ℚ ν₁ ν₂ ν₃ ν₄ β ∧ P ≠ paperW22DegZeroOp4 ℚ ν₁ ν₂ ν₃ ν₄ γ β ∧
          P ≠ paperW22DegZeroOp5 ℚ ν₁ ν₂ ν₃ ν₄ γ θ β := by
  refine ⟨?_, ne_paperW22DegZeroOp_of_inr_one_ne_two (by norm_num)⟩
  rw [isAveragingOp_w22DegZeroOp_iff (qBracket_one_eq_zero_iff (K := ℚ))]
  exact Or.inl ⟨rfl, rfl, rfl⟩

/-- `paperW22DegZeroLeibniz1 ℚ 1 1 0 0 0 1` ($\nu_1 = 1, \gamma = 1$) fails `IsHomLeibniz`. -/
theorem not_isHomLeibniz_paperW22DegZeroLeibniz1 :
    ¬ HomBracket.IsHomLeibniz (paperW22DegZeroLeibniz1 ℚ 1 1 0 0 0 1) (w22Twist ℚ 1) :=
  not_isHomLeibniz_of_ne (w22L 1) (w22L 0) (w22L 2) (Sum.inr 3) (by norm_num)

/-- `paperW22DegZeroLeibniz1W ℚ 1 1 0 0 0 1` ($\nu_1 = 1, \gamma = 1$) fails `IsHomLeibniz`. -/
theorem not_isHomLeibniz_paperW22DegZeroLeibniz1W :
    ¬ HomBracket.IsHomLeibniz (paperW22DegZeroLeibniz1W ℚ 1 1 0 0 0 1) (w22Twist ℚ 1) :=
  not_isHomLeibniz_of_ne (w22L 1) (w22L 0) (w22L 2) (Sum.inr 3) (by norm_num)

/-- `paperW22DegZeroLeibniz2 ℚ 1 0 0 0 0 1 1` ($\beta = 1, \gamma = 1$) fails `IsHomLeibniz`. -/
theorem not_isHomLeibniz_paperW22DegZeroLeibniz2 :
    ¬ HomBracket.IsHomLeibniz (paperW22DegZeroLeibniz2 ℚ 1 0 0 0 0 1 1) (w22Twist ℚ 1) :=
  not_isHomLeibniz_of_ne (w22L 1) (w22L 0) (w22L 2) (Sum.inr 3) (by norm_num)

/-- `paperW22DegZeroLeibniz3 ℚ 1 1 0 0 0 1` ($\nu_1 = 1, \beta = 1$) fails `IsHomLeibniz`. -/
theorem not_isHomLeibniz_paperW22DegZeroLeibniz3 :
    ¬ HomBracket.IsHomLeibniz (paperW22DegZeroLeibniz3 ℚ 1 1 0 0 0 1) (w22Twist ℚ 1) :=
  not_isHomLeibniz_of_ne (w22L 1) (w22L (-1)) (w22L 2) (Sum.inl 2) (by norm_num)

/-- `paperW22DegZeroLeibniz4 ℚ 1 0 0 0 0 0 1` ($\gamma = 0, \beta = 1$) fails `IsHomLeibniz`. -/
theorem not_isHomLeibniz_paperW22DegZeroLeibniz4 :
    ¬ HomBracket.IsHomLeibniz (paperW22DegZeroLeibniz4 ℚ 1 0 0 0 0 0 1) (w22Twist ℚ 1) :=
  not_isHomLeibniz_of_ne (w22W 1) (w22L 0) (w22L 2) (Sum.inr 3) (by norm_num)

/-- `paperW22DegZeroLeibniz5 ℚ 1 0 0 0 0 2 3 1` ($\gamma = 2, \theta = 3, \beta = 1$) fails
`IsHomLeibniz`. -/
theorem not_isHomLeibniz_paperW22DegZeroLeibniz5 :
    ¬ HomBracket.IsHomLeibniz (paperW22DegZeroLeibniz5 ℚ 1 0 0 0 0 2 3 1) (w22Twist ℚ 1) :=
  not_isHomLeibniz_of_ne (w22W 1) (w22W 0) (w22L 2) (Sum.inr 3) (by norm_num)

/-- Concrete characteristic-zero ground-field witness over $\mathbb{Q}(i)$ showing that when
$q \notin \{1, -1\}$ ($q^2 = -1$), `paperW22DegZeroOp3 K 0 0 0 0 1` ($i = 3, \beta = 1 \neq 0$) is
a genuine degree-$0$ averaging operator whose induced Hom-Leibniz algebra
`paperW22DegZeroLeibniz3 K q 0 0 0 0 1` is multiplicative with respect to `w22Twist K q`. -/
theorem exists_w22DegZero_sq_eq_neg_one_multiplicative_counterexample :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (q : K),
      q ^ 2 = -1 ∧ q ≠ 1 ∧ q ≠ -1 ∧
        HomBracket.IsAveragingOp (w22Bracket K q) (w22Twist K q)
          (paperW22DegZeroOp3 K 0 0 0 0 1) ∧
        HomBracket.IsHomLeibniz (paperW22DegZeroLeibniz3 K q 0 0 0 0 1) (w22Twist K q) ∧
        HomBracket.IsMultiplicative (paperW22DegZeroLeibniz3 K q 0 0 0 0 1) (w22Twist K q) := by
  let hnsq : Fact (¬ IsSquare (-1 : ℚ)) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith⟩
  let fK : Field (QuadraticAlgebra ℚ (-1) 0) := inferInstance
  let czK : CharZero (QuadraticAlgebra ℚ (-1) 0) :=
    ⟨fun m n h ↦ Nat.cast_injective (R := ℚ) (by simpa using congrArg QuadraticAlgebra.re h)⟩
  let q : QuadraticAlgebra ℚ (-1) 0 := QuadraticAlgebra.omega
  have hq : q ^ 2 = -1 := by rw [sq, QuadraticAlgebra.omega_mul_omega_eq_mk]; ext <;> rfl
  have hq1 : q ≠ 1 := fun h ↦ one_ne_zero (congrArg QuadraticAlgebra.im h : (1 : ℚ) = 0)
  have hqm1 : q ≠ -1 := fun h ↦ one_ne_zero (congrArg QuadraticAlgebra.im h : (1 : ℚ) = 0)
  obtain ⟨havg, hleib, hmult⟩ :=
    @isMultiplicative_paperW22DegZeroLeibniz3_of_sq_eq_neg_one
      (QuadraticAlgebra ℚ (-1) 0) fK czK q hq 1
  exact ⟨QuadraticAlgebra ℚ (-1) 0, fK, czK, q, hq, hq1, hqm1, havg, hleib, hmult⟩

end Counterexamples


end QDeformedWitt

end Papers.arxiv_2304_00662
