module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinjie Gao, Haibin Kan, Yuan Li, Jiahua Xu,
   Qichun Wang, "Trace Monomial Boolean Functions with Large High-Order Nonlinearities",
   arXiv:2309.11229 (v1), https://arxiv.org/abs/2309.11229. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11229.WeilAndQuartic

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear Kernel Dimension Distribution for Derivatives of $\mathrm{tr}_n(x^7)$

Kernel polynomial analysis and distribution of $\dim \mathcal{E}_{D_a f}$ for
$f(x) = \mathrm{tr}_n(x^7)$ over $\mathbb{F}_{2^n}$ (`arXiv:2309.11229v1`, Section 3.1,
`Theorem \ref{dimension_kernel}`, `main.tex:633-779`).

## Source correspondence & errata

- `main.tex:673` uses `Proposition \ref{equivalent}`; we use `linearKernel_comp_mul_left`.
- `main.tex:677` omits $a^7$ inside the constant trace term and `main.tex:685` writes $(a^7)^{-4}$
  for Frobenius inverses before taking fourth powers; we cancel shifts via `absTrace_sq` and
  `absTrace_pow_two_pow`.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2309_11229

/-! ### 1. The function $\mathrm{tr}_n(x^7)$ and its kernel polynomials -/

section CubicSevenPolynomials

/-- The cubic trace monomial Boolean function $f(x) = \mathrm{tr}_n(x^7)$. -/
noncomputable def cubicSevenFunc (F : Type*) [Field F] [Algebra (ZMod 2) F] (x : F) : ZMod 2 :=
  absTrace F (x ^ 7)
lemma cubicSevenFunc_def (F : Type*) [Field F] [Algebra (ZMod 2) F] :
    cubicSevenFunc F = fun x ↦ absTrace F (x ^ 7) := by ext x; rw [cubicSevenFunc]
@[simp] lemma cubicSevenFunc_apply (F : Type*) [Field F] [Algebra (ZMod 2) F] (x : F) :
    cubicSevenFunc F x = absTrace F (x ^ 7) := by rw [cubicSevenFunc]

/-- Every first-order derivative $D_a(\mathrm{tr}_n(x^7))$ is a quadratic Boolean function. -/
theorem isQuadraticFunction_deriv_cubicSevenFunc {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (a : F) : IsQuadraticFunction F (deriv a (cubicSevenFunc F)) := by
  have hb : binaryWeight 7 = 3 := by
    rw [show (7 : ℕ) = 2 * 3 + 1 by rfl, binaryWeight_two_mul_add_one,
      show (3 : ℕ) = 2 * 1 + 1 by rfl, binaryWeight_two_mul_add_one,
      show (1 : ℕ) = 2 * 0 + 1 by rfl, binaryWeight_two_mul_add_one, binaryWeight_zero]
  have hf : cubicSevenFunc F ∈ rmCodeOver F 3 := by
    rw [cubicSevenFunc_def]; simpa [one_mul, hb] using absTrace_mul_pow_mem_rmCodeOver (1 : F) 7
  rw [isQuadraticFunction_iff]; simpa using deriv_mem_rmCodeOver hf a

/-- Auxiliary polynomial function $Q(a, b) = a^{14}(b^2 + b)^4 + a^7(b^2 + b)$. -/
def cubicSevenQ {F : Type*} [CommRing F] (a b : F) : F :=
  (a ^ 7) ^ 2 * (b ^ 2 + b) ^ 4 + a ^ 7 * (b ^ 2 + b)
lemma cubicSevenQ_def (F : Type*) [CommRing F] : (cubicSevenQ : F → F → F) =
    fun a b ↦ (a ^ 7) ^ 2 * (b ^ 2 + b) ^ 4 + a ^ 7 * (b ^ 2 + b) := by ext a b; rw [cubicSevenQ]
@[simp] lemma cubicSevenQ_apply {F : Type*} [CommRing F] (a b : F) :
    cubicSevenQ a b = (a ^ 7) ^ 2 * (b ^ 2 + b) ^ 4 + a ^ 7 * (b ^ 2 + b) := by rw [cubicSevenQ]

/-- Auxiliary polynomial function $P(a, b) = Q(a, b)(Q(a, b) + 1)$. -/
def cubicSevenP {F : Type*} [CommRing F] (a b : F) : F := cubicSevenQ a b * (cubicSevenQ a b + 1)
lemma cubicSevenP_def (F : Type*) [CommRing F] : (cubicSevenP : F → F → F) =
    fun a b ↦ cubicSevenQ a b * (cubicSevenQ a b + 1) := by ext a b; rw [cubicSevenP]
lemma cubicSevenP_apply {F : Type*} [CommRing F] (a b : F) :
    cubicSevenP a b = cubicSevenQ a b * (cubicSevenQ a b + 1) := by rw [cubicSevenP]

/-- Univariate polynomial $Q(a, X) \in F[X]$. -/
noncomputable def cubicSevenQPoly {F : Type*} [CommRing F] (a : F) : F[X] :=
  C ((a ^ 7) ^ 2) * (X ^ 2 + X) ^ 4 + C (a ^ 7) * (X ^ 2 + X)
lemma cubicSevenQPoly_def {F : Type*} [CommRing F] (a : F) : cubicSevenQPoly a =
    C ((a ^ 7) ^ 2) * (X ^ 2 + X) ^ 4 + C (a ^ 7) * (X ^ 2 + X) := by rw [cubicSevenQPoly]
lemma eval_cubicSevenQPoly {F : Type*} [CommRing F] (a b : F) :
    (cubicSevenQPoly a).eval b = cubicSevenQ a b := by simp [cubicSevenQPoly_def]

/-- Univariate polynomial $P(a, X) = Q(a, X)(Q(a, X) + 1) \in F[X]$. -/
noncomputable def cubicSevenPPoly {F : Type*} [CommRing F] (a : F) : F[X] :=
  cubicSevenQPoly a * (cubicSevenQPoly a + 1)
lemma cubicSevenPPoly_def {F : Type*} [CommRing F] (a : F) :
    cubicSevenPPoly a = cubicSevenQPoly a * (cubicSevenQPoly a + 1) := by rw [cubicSevenPPoly]
lemma eval_cubicSevenPPoly {F : Type*} [CommRing F] (a b : F) : (cubicSevenPPoly a).eval b =
    cubicSevenP a b := by simp [cubicSevenPPoly_def, eval_cubicSevenQPoly, cubicSevenP_apply]

private lemma charP_two_of_alg {F : Type*} [Field F] [Algebra (ZMod 2) F] : CharP F 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
private lemma charTwo_add_sq {R : Type*} [CommRing R] [CharP R 2] (x y : R) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by rw [add_sq, show (2 : R) = 0 from CharTwo.two_eq_zero]; ring
private lemma charTwo_add_pow_four {R : Type*} [CommRing R] [CharP R 2] (x y : R) :
    (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
  rw [show (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 by ring, charTwo_add_sq, charTwo_add_sq]; ring
private lemma eq_of_sub_eq_two_mul {R : Type*} [CommRing R] [CharP R 2] {u v w : R}
    (h : u - v = (2 : R) * w) : u = v := by rwa [CharTwo.two_eq_zero, zero_mul, sub_eq_zero] at h
private lemma deriv_cubicSevenFunc_mul {F : Type*} [Field F] [Algebra (ZMod 2) F] (a x : F) :
    deriv a (cubicSevenFunc F) (a * x) =
      absTrace F (a ^ 7 * (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1)) := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  rw [deriv_apply, cubicSevenFunc_apply, cubicSevenFunc_apply, ← absTrace_add]; congr 1
  rw [show a * x + a = a * (x + 1) by ring, mul_pow, mul_pow, show (x + 1) ^ 7 = (x + 1) ^ 4 *
    (x + 1) ^ 2 * (x + 1) by ring, charTwo_add_pow_four, charTwo_add_sq, one_pow]
  exact eq_of_sub_eq_two_mul (w := a ^ 7 * x ^ 7) (by ring)
private lemma deriv_deriv_cubicSevenFunc_mul {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (a b x : F) :
    deriv b (fun y ↦ deriv a (cubicSevenFunc F) (a * y)) x =
      absTrace F (cubicSevenP a b * x ^ 4) +
        absTrace F (a ^ 7 * (b ^ 6 + b ^ 5 + b ^ 4 + b ^ 3 + b ^ 2 + b)) := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  have hb4 : (b ^ 4 + b) ^ 2 = (b ^ 2 + b) ^ 4 + (b ^ 2 + b) ^ 2 := by
    rw [charTwo_add_sq, charTwo_add_pow_four, charTwo_add_sq]
    exact eq_of_sub_eq_two_mul (w := -b ^ 4) (by ring)
  have hsub : (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) + ((x + b) ^ 6 + (x + b) ^ 5 +
      (x + b) ^ 4 + (x + b) ^ 3 + (x + b) ^ 2 + (x + b) + 1) = (b ^ 2 + b) * x ^ 4 +
      (b ^ 4 + b) * x ^ 2 + (b ^ 4 + b ^ 2) * x +
      (b ^ 6 + b ^ 5 + b ^ 4 + b ^ 3 + b ^ 2 + b) := by
    rw [show (x + b) ^ 6 = (x + b) ^ 4 * (x + b) ^ 2 by ring, show (x + b) ^ 5 = (x + b) ^ 4 *
      (x + b) by ring, show (x + b) ^ 3 = (x + b) ^ 2 * (x + b) by ring, charTwo_add_pow_four,
      charTwo_add_sq]
    exact eq_of_sub_eq_two_mul (w := x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) (by ring)
  rw [deriv_apply, deriv_cubicSevenFunc_mul, deriv_cubicSevenFunc_mul, ← absTrace_add, ← mul_add,
    hsub, mul_add, mul_add, mul_add, absTrace_add, absTrace_add, absTrace_add,
    ← absTrace_sq (F := F) (a ^ 7 * ((b ^ 4 + b) * x ^ 2)),
    ← absTrace_pow_two_pow (F := F) 2 (a ^ 7 * ((b ^ 4 + b ^ 2) * x)), ← absTrace_add,
    ← absTrace_add]; congr 2
  rw [show (a ^ 7 * ((b ^ 4 + b) * x ^ 2)) ^ 2 = (a ^ 7) ^ 2 * (b ^ 4 + b) ^ 2 * x ^ 4 by ring,
    show (a ^ 7 * ((b ^ 4 + b ^ 2) * x)) ^ 2 ^ 2 = (a ^ 7) ^ 4 * ((b ^ 2 + b) ^ 2) ^ 4 * x ^ 4 by
      rw [show b ^ 4 + b ^ 2 = (b ^ 2 + b) ^ 2 by rw [charTwo_add_sq]; ring]; ring,
    hb4, cubicSevenP_apply, cubicSevenQ_apply]
  exact eq_of_sub_eq_two_mul (w := -(a ^ 7) ^ 3 * (b ^ 2 + b) ^ 5 * x ^ 4) (by ring)

/-- Kernel membership characterization (`main.tex:673-700`): for `a ≠ 0`,
`a * b ∈ linearKernel F (deriv a (cubicSevenFunc F)) ↔ cubicSevenP a b = 0`. -/
theorem mem_linearKernel_deriv_cubicSevenFunc_iff {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {a : F} (ha : a ≠ 0) (b : F) :
    a * b ∈ linearKernel F (deriv a (cubicSevenFunc F)) ↔ cubicSevenP a b = 0 := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  rw [← linearKernel_comp_mul_left (deriv a (cubicSevenFunc F)) ha,
    mem_linearKernel_iff_deriv_eq_const]; simp_rw [deriv_deriv_cubicSevenFunc_mul]
  have hsq : Function.Bijective (fun x : F ↦ x ^ 2) := Finite.injective_iff_bijective.mp
    fun x y hxy ↦ CharTwo.add_eq_zero.mp <| mul_self_eq_zero.mp
      (by rw [← sq, charTwo_add_sq, hxy, CharTwo.add_self_eq_zero])
  refine ⟨fun h ↦ eq_zero_of_forall_absTrace_mul_eq_zero fun y ↦ ?_,
    fun hp x ↦ by simp only [hp, zero_mul, absTrace_zero, zero_add]⟩
  obtain ⟨z, rfl⟩ := hsq.2 y; obtain ⟨x, rfl⟩ := hsq.2 z; have hx := h x; dsimp only at *
  rw [zero_pow (by decide : 4 ≠ 0), mul_zero, absTrace_zero, zero_add] at hx
  rw [show (x ^ 2) ^ 2 = x ^ 4 by ring]; exact add_right_cancel (hx.trans (zero_add _).symm)

/-- Disjoint splitting `P(a, b) = 0 ↔ Q(a, b) = 0 ∨ Q(a, b) + 1 = 0`. -/
theorem cubicSevenP_eq_zero_iff {F : Type*} [Field F] (a b : F) :
    cubicSevenP a b = 0 ↔ cubicSevenQ a b = 0 ∨ cubicSevenQ a b + 1 = 0 := by
  rw [cubicSevenP_apply, mul_eq_zero]

/-- Equation `\eqref{eq3}`: `Q(a, b) = 0 ↔ b = 0 ∨ b = 1 ∨ (b^2 + b)^3 = (a^7)⁻¹` (`a ≠ 0`). -/
theorem cubicSevenQ_eq_zero_iff {F : Type*} [Field F] [CharP F 2] {a : F} (ha : a ≠ 0) (b : F) :
    cubicSevenQ a b = 0 ↔ b = 0 ∨ b = 1 ∨ (b ^ 2 + b) ^ 3 = (a ^ 7)⁻¹ := by
  have ha7 : a ^ 7 ≠ 0 := pow_ne_zero 7 ha
  rw [show cubicSevenQ a b = a ^ 7 * (b ^ 2 + b) * (a ^ 7 * (b ^ 2 + b) ^ 3 + 1) by
      rw [cubicSevenQ_apply]; ring, mul_eq_zero, mul_eq_zero, show b ^ 2 + b = 0 ↔ b = 0 ∨ b = 1
      by rw [show b ^ 2 + b = b * (b + 1) by ring, mul_eq_zero, CharTwo.add_eq_zero],
    CharTwo.add_eq_zero, show a ^ 7 * (b ^ 2 + b) ^ 3 = 1 ↔ (b ^ 2 + b) ^ 3 = (a ^ 7)⁻¹ from
      ⟨fun h ↦ mul_left_cancel₀ ha7 (by rw [h, mul_inv_cancel₀ ha7]),
       fun h ↦ by rw [h, mul_inv_cancel₀ ha7]⟩]; simp only [ha7, false_or, or_assoc]

private lemma cubicSevenQPoly_expand {F : Type*} [Field F] [CharP F 2] (a : F) :
    cubicSevenQPoly a = C ((a ^ 7) ^ 2) * X ^ 8 + C ((a ^ 7) ^ 2) * X ^ 4 +
      C (a ^ 7) * X ^ 2 + C (a ^ 7) * X := by
  rw [cubicSevenQPoly_def, show (X ^ 2 + X : F[X]) ^ 4 = X ^ 8 + X ^ 4 by
    rw [charTwo_add_pow_four]; ring]; ring

/-- `Q(a, X)` is a `2`-linearized polynomial of degree `8` when `a ≠ 0`. -/
theorem cubicSevenQPoly_isTwoLinearized {F : Type*} [Field F] [CharP F 2] (a : F) :
    (cubicSevenQPoly a).IsQLinearized 2 := by
  rw [show cubicSevenQPoly a = C ((a ^ 7) ^ 2) * X ^ 2 ^ 3 + C ((a ^ 7) ^ 2) * X ^ 2 ^ 2 +
      C (a ^ 7) * X ^ 2 ^ 1 + C (a ^ 7) * X ^ 2 ^ 0 by rw [cubicSevenQPoly_expand]; norm_num]
  exact (((IsQLinearized.C_mul_X_pow 2 3 _).add (IsQLinearized.C_mul_X_pow 2 2 _)).add
    (IsQLinearized.C_mul_X_pow 2 1 _)).add (IsQLinearized.C_mul_X_pow 2 0 _)

theorem cubicSevenQPoly_natDegree {F : Type*} [Field F] [CharP F 2] {a : F} (ha : a ≠ 0) :
    (cubicSevenQPoly a).natDegree = 8 := by
  set t : F[X] := C ((a ^ 7) ^ 2) * X ^ 4 + C (a ^ 7) * X ^ 2 + C (a ^ 7) * X
  have ht : t.natDegree ≤ 4 := (natDegree_add_le _ _).trans <| max_le
    ((natDegree_add_le _ _).trans <| max_le (natDegree_C_mul_X_pow_le _ 4)
      ((natDegree_C_mul_X_pow_le _ 2).trans (by omega)))
    (by simpa only [pow_one] using (natDegree_C_mul_X_pow_le (a ^ 7) 1).trans (by omega))
  have h8 : (C ((a ^ 7) ^ 2) * X ^ 8).natDegree = 8 :=
    natDegree_C_mul_X_pow 8 _ (pow_ne_zero 2 (pow_ne_zero 7 ha))
  rw [show cubicSevenQPoly a = t + C ((a ^ 7) ^ 2) * X ^ 8 by rw [cubicSevenQPoly_expand]; ring,
    natDegree_add_eq_right_of_natDegree_lt (by omega), h8]

theorem cubicSevenQPoly_add_one_natDegree {F : Type*} [Field F] [CharP F 2] {a : F} (ha : a ≠ 0) :
    (cubicSevenQPoly a + 1).natDegree = 8 :=
  (natDegree_add_eq_left_of_natDegree_lt (by
    rw [natDegree_one, cubicSevenQPoly_natDegree ha]; omega)).trans (cubicSevenQPoly_natDegree ha)

/-- `P(a, X)` is a `2`-linearized polynomial of degree `16` when `a ≠ 0`. -/
theorem cubicSevenPPoly_isTwoLinearized {F : Type*} [Field F] [CharP F 2] (a : F) :
    (cubicSevenPPoly a).IsQLinearized 2 := by
  have hQ := cubicSevenQPoly_expand a
  rw [show cubicSevenPPoly a = (cubicSevenQPoly a) ^ 2 + cubicSevenQPoly a by
    rw [cubicSevenPPoly_def]; ring, show (cubicSevenQPoly a) ^ 2 = C ((a ^ 7) ^ 4) * X ^ 16 +
    C ((a ^ 7) ^ 4) * X ^ 8 + C ((a ^ 7) ^ 2) * X ^ 4 + C ((a ^ 7) ^ 2) * X ^ 2 by
    rw [hQ, charTwo_add_sq, charTwo_add_sq, charTwo_add_sq]
    simp only [mul_pow, ← C_pow, ← pow_mul], hQ, show (C ((a ^ 7) ^ 4) * X ^ 16 +
    C ((a ^ 7) ^ 4) * X ^ 8 + C ((a ^ 7) ^ 2) * X ^ 4 + C ((a ^ 7) ^ 2) * X ^ 2) +
    (C ((a ^ 7) ^ 2) * X ^ 8 + C ((a ^ 7) ^ 2) * X ^ 4 + C (a ^ 7) * X ^ 2 + C (a ^ 7) * X) =
    C ((a ^ 7) ^ 4) * X ^ 2 ^ 4 + C ((a ^ 7) ^ 4 + (a ^ 7) ^ 2) * X ^ 2 ^ 3 +
    C ((a ^ 7) ^ 2 + a ^ 7) * X ^ 2 ^ 1 + C (a ^ 7) * X ^ 2 ^ 0 by
    rw [C_add, C_add]; exact eq_of_sub_eq_two_mul (w := C ((a ^ 7) ^ 2) * X ^ 4)
      (by norm_num; ring)]
  exact (((IsQLinearized.C_mul_X_pow 2 4 _).add (IsQLinearized.C_mul_X_pow 2 3 _)).add
    (IsQLinearized.C_mul_X_pow 2 1 _)).add (IsQLinearized.C_mul_X_pow 2 0 _)

theorem cubicSevenPPoly_natDegree {F : Type*} [Field F] [CharP F 2] {a : F} (ha : a ≠ 0) :
    (cubicSevenPPoly a).natDegree = 16 := by
  have hQ := cubicSevenQPoly_natDegree ha; have hQ1 := cubicSevenQPoly_add_one_natDegree ha
  rw [cubicSevenPPoly_def, natDegree_mul (fun h ↦ by simp [h] at hQ) (fun h ↦ by simp [h] at hQ1),
    hQ, hQ1]

end CubicSevenPolynomials

/-! ### 2. Kernel dimension restrictions for even and odd $n$ -/

section KernelBounds

private noncomputable abbrev kdim {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (a : F) : ℕ :=
  Module.finrank (ZMod 2) (linearKernelSubmodule (isQuadraticFunction_deriv_cubicSevenFunc a))
private lemma card_filter_cubicSevenP_eq_two_pow_finrank {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] {a : F} (ha : a ≠ 0) :
    #(univ.filter fun b : F ↦ cubicSevenP a b = 0) = 2 ^ kdim a := by
  classical
  have hq := isQuadraticFunction_deriv_cubicSevenFunc (F := F) a
  rw [kdim, ← card_linearKernelSubmodule hq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine card_bij (fun b _ ↦ a * b) (fun _ hb ↦ mem_filter.mpr ⟨mem_univ _,
    (mem_linearKernelSubmodule_iff hq).mpr ((mem_linearKernel_deriv_cubicSevenFunc_iff ha _).mpr
      (mem_filter.mp hb).2)⟩) (fun _ _ _ _ h ↦ mul_left_cancel₀ ha h) fun y hy ↦ ⟨a⁻¹ * y,
    (mem_filter.mpr ⟨mem_univ _, (by
      rw [← mem_linearKernel_deriv_cubicSevenFunc_iff ha, mul_inv_cancel_left₀ ha y]
      exact (mem_linearKernelSubmodule_iff hq).mp (mem_filter.mp hy).2)⟩),
    mul_inv_cancel_left₀ ha y⟩
private lemma card_filter_cubicSevenP_eq_add {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : F) : #(univ.filter fun b : F ↦ cubicSevenP a b = 0) =
      #(univ.filter fun b : F ↦ cubicSevenQ a b = 0) +
        #(univ.filter fun b : F ↦ cubicSevenQ a b + 1 = 0) := by
  rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 ↦
    one_ne_zero (by rwa [h1, zero_add] at h2))]; congr 1; ext b; simp [cubicSevenP_apply]
private lemma card_filter_cubicSevenQ_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {a : F} (ha : a ≠ 0) : #(univ.filter fun b : F ↦ cubicSevenQ a b = 0) ≤ 8 ∧
      #(univ.filter fun b : F ↦ cubicSevenQ a b + 1 = 0) ≤ 8 := by
  have hle (P : F[X]) (hP : P ≠ 0) : #(univ.filter fun b : F ↦ P.eval b = 0) ≤ P.natDegree :=
    (card_le_card fun b hb ↦ by rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def]; exact
      (mem_filter.mp hb).2).trans ((Multiset.toFinset_card_le _).trans P.card_roots')
  have hQd := cubicSevenQPoly_natDegree ha; have hQ1d := cubicSevenQPoly_add_one_natDegree ha
  exact ⟨by simpa only [eval_cubicSevenQPoly] using
      (hle _ fun h ↦ by simp [h] at hQd).trans_eq hQd,
    by simpa only [eval_add, eval_one, eval_cubicSevenQPoly] using
      (hle _ fun h ↦ by simp [h] at hQ1d).trans_eq hQ1d⟩
private lemma finrank_deriv_cubicSevenFunc_ge_one_le_four {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {a : F} (ha : a ≠ 0) : 1 ≤ kdim a ∧ kdim a ≤ 4 := by
  classical
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  have hN := card_filter_cubicSevenP_eq_two_pow_finrank ha
  have h2 : 2 ≤ #(univ.filter fun b : F ↦ cubicSevenQ a b = 0) :=
    (card_pair (zero_ne_one (α := F))).symm.trans_le <| card_le_card fun b hb ↦ mem_filter.mpr
      ⟨mem_univ _, by rcases (by simpa using hb : b = 0 ∨ b = 1) with rfl | rfl <;>
        simp [CharTwo.add_self_eq_zero]⟩
  have hadd := card_filter_cubicSevenP_eq_add a; have h8 := card_filter_cubicSevenQ_le ha
  refine ⟨Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hN; omega, not_lt.mp fun h5 ↦ ?_⟩
  have : 32 ≤ 2 ^ kdim a := (by decide : 32 = 2 ^ 5) ▸ Nat.pow_le_pow_right two_pos h5; omega

/-- For even `n` and `a ≠ 0`, `dim E_{D_a f} ∈ {2, 4}`, and `dim = 4 ↔ N_1(a) = 8`. -/
theorem finrank_linearKernelSubmodule_deriv_cubicSevenFunc_even_mem {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] (heven : Even (Module.finrank (ZMod 2) F))
    {a : F} (ha : a ≠ 0) :
    (Module.finrank (ZMod 2)
        (linearKernelSubmodule (isQuadraticFunction_deriv_cubicSevenFunc a)) = 2 ∨
      Module.finrank (ZMod 2)
        (linearKernelSubmodule (isQuadraticFunction_deriv_cubicSevenFunc a)) = 4) ∧
      (Module.finrank (ZMod 2)
        (linearKernelSubmodule (isQuadraticFunction_deriv_cubicSevenFunc a)) = 4 ↔
        #(Finset.univ.filter fun b : F ↦ cubicSevenQ a b = 0) = 8) := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  have hpar := finrank_linearKernelSubmodule_mod_two (isQuadraticFunction_deriv_cubicSevenFunc a)
  obtain ⟨_, _⟩ := heven; obtain ⟨_, _⟩ := finrank_deriv_cubicSevenFunc_ge_one_le_four ha
  have hd_mem : kdim a = 2 ∨ kdim a = 4 := by change kdim a % 2 = _ at hpar; omega
  have hN := card_filter_cubicSevenP_eq_two_pow_finrank ha
  have hadd := card_filter_cubicSevenP_eq_add a; have hle8 := card_filter_cubicSevenQ_le ha
  exact ⟨hd_mem, ⟨fun hd4 ↦ by change kdim a = 4 at hd4; rw [hd4] at hN; omega,
    fun _ ↦ hd_mem.resolve_left fun hd2 ↦ by rw [hd2] at hN; omega⟩⟩

private lemma card_filter_cubicSevenQ_add_one_le_four_of_odd {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] (hodd : Odd (Module.finrank (ZMod 2) F))
    {a : F} (ha : a ≠ 0) : #(univ.filter fun b : F ↦ cubicSevenQ a b + 1 = 0) ≤ 4 := by
  have _ : CharP F 2 := charP_two_of_alg (F := F); set c : F := (a ^ 7)⁻¹
  have ha7 : a ^ 7 ≠ 0 := pow_ne_zero 7 ha
  set A := univ.filter fun b : F ↦ cubicSevenQ a b + 1 = 0
  set T : Finset F := univ.filter fun u : F ↦ u ^ 4 + c * u + c ^ 2 = 0
  have hT_le : #T ≤ 2 := by
    have h := card_roots_quartic_odd hodd (inv_ne_zero ha7) (c ^ 2)
    change #T = 0 ∨ #T = 2 at h; omega
  have hmemA (b : F) : b ∈ A ↔ b ^ 2 + b ∈ T := by
    simp only [A, T, mem_filter, mem_univ, true_and]
    rw [show cubicSevenQ a b + 1 = (a ^ 7) ^ 2 * ((b ^ 2 + b) ^ 4 + c * (b ^ 2 + b) + c ^ 2) by
      rw [cubicSevenQ_apply]; simp only [c]; field_simp [ha7], mul_eq_zero]; simp [ha7]
  rw [show #(univ.filter fun b : F ↦ cubicSevenQ a b + 1 = 0) = #A from rfl,
    card_eq_sum_card_fiberwise (f := fun b : F ↦ b ^ 2 + b) (s := A) (t := T)
      fun b hb ↦ (hmemA b).mp hb]
  have h2 (u : F) : #(A.filter fun b : F ↦ b ^ 2 + b = u) ≤ 2 :=
    (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
      (by rw [card_roots_sq_add_self u]; split_ifs <;> omega)
  exact (sum_le_sum fun u _ ↦ h2 u).trans (by rw [sum_const, smul_eq_mul]; omega)

/-- For odd `n` and `a ≠ 0`, `dim E_{D_a f} ∈ {1, 3}`, and
`dim = 3 ↔ absTrace F ((a ^ 7) ^ ((2 ^ n - 2) / 3)) = 0`. -/
theorem finrank_linearKernelSubmodule_deriv_cubicSevenFunc_odd_mem {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod 2) F] (hodd : Odd (Module.finrank (ZMod 2) F))
    {a : F} (ha : a ≠ 0) :
    (Module.finrank (ZMod 2)
        (linearKernelSubmodule (isQuadraticFunction_deriv_cubicSevenFunc a)) = 1 ∨
      Module.finrank (ZMod 2)
        (linearKernelSubmodule (isQuadraticFunction_deriv_cubicSevenFunc a)) = 3) ∧
      (Module.finrank (ZMod 2)
        (linearKernelSubmodule (isQuadraticFunction_deriv_cubicSevenFunc a)) = 3 ↔
        absTrace F ((a ^ 7) ^ ((2 ^ Module.finrank (ZMod 2) F - 2) / 3)) = 0) := by
  classical
  have _ : CharP F 2 := charP_two_of_alg (F := F); set n := Module.finrank (ZMod 2) F
  have hpar := finrank_linearKernelSubmodule_mod_two (isQuadraticFunction_deriv_cubicSevenFunc a)
  obtain ⟨m, hm⟩ := hodd; obtain ⟨_, _⟩ := finrank_deriv_cubicSevenFunc_ge_one_le_four ha
  have hd_mem : kdim a = 1 ∨ kdim a = 3 := by change kdim a % 2 = n % 2 at hpar; omega
  set y₀ : F := (a ^ 7) ^ ((2 ^ n - 2) / 3)
  have hy₀ : y₀ ^ 3 = (a ^ 7)⁻¹ := pow_div_three_cube_eq_inv_of_odd ⟨m, hm⟩ (pow_ne_zero 7 ha)
  have hy0_ne : y₀ ≠ 0 := fun hz ↦
    inv_ne_zero (pow_ne_zero 7 ha) (by rw [← hy₀, hz, zero_pow (by decide : 3 ≠ 0)])
  have hdisj : Disjoint ({0, 1} : Finset F) (univ.filter fun b : F ↦ b ^ 2 + b = y₀) :=
    disjoint_left.mpr fun b hb hm ↦ by rcases (by simpa using hb : b = 0 ∨ b = 1) with rfl | rfl <;>
      simp [hy0_ne.symm, CharTwo.add_self_eq_zero] at hm
  have hN1 : #(univ.filter fun b : F ↦ cubicSevenQ a b = 0) =
      2 + if absTrace F y₀ = 0 then 2 else 0 := by
    rw [show (univ.filter fun b : F ↦ cubicSevenQ a b = 0) = ({0, 1} : Finset F) ∪
        (univ.filter fun b : F ↦ b ^ 2 + b = y₀) from by ext b; simp only [mem_filter, mem_univ,
          true_and, mem_union, mem_insert, mem_singleton, cubicSevenQ_eq_zero_iff ha b, ← hy₀,
          (pow_three_bijective_of_odd_finrank (F := F) ⟨m, hm⟩).1.eq_iff, or_assoc],
      card_union_of_disjoint hdisj, card_pair (zero_ne_one (α := F)), card_roots_sq_add_self y₀]
  have hN2 := card_filter_cubicSevenQ_add_one_le_four_of_odd ⟨m, hm⟩ ha
  have hadd := card_filter_cubicSevenP_eq_add a
  have hN := card_filter_cubicSevenP_eq_two_pow_finrank ha; refine ⟨hd_mem, ?_⟩
  by_cases htr : absTrace F y₀ = 0 <;> simp only [htr, ↓reduceIte] at hN1
  · exact ⟨fun _ ↦ htr, fun _ ↦ hd_mem.resolve_left fun hd1 ↦ by rw [hd1] at hN; omega⟩
  · exact ⟨fun hd3 ↦ by change kdim a = 3 at hd3; rw [hd3] at hN; omega, (absurd · htr)⟩

end KernelBounds

/-! ### 3. Distribution of $\dim \mathcal{E}_{D_a f}$ (`Theorem \ref{dimension_kernel}`) -/

section DimensionDistribution

private noncomputable def filterDimNeZero (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] (k : ℕ) : Finset F := univ.filter fun a : F ↦ a ≠ 0 ∧ kdim a = k
private lemma card_filter_add_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] : #(s.filter p) + #(s.filter fun x ↦ ¬ p x) = #s := by
  rw [card_filter, card_filter, ← sum_add_distrib]
  exact (sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl).trans (by simp)

/-- Divisibility `3 ∣ 2^n - 1` for even `n`. -/
lemma three_dvd_two_pow_sub_one_of_even {n : ℕ} (hn : Even n) : 3 ∣ 2 ^ n - 1 := by
  obtain ⟨m, rfl⟩ := hn; induction m with | zero => norm_num | succ m ih =>
    have hp : 1 ≤ 2 ^ (m + m) := Nat.one_le_pow _ 2 two_pos; obtain ⟨k, hk⟩ := ih
    exact ⟨4 * k + 1, by rw [show (m + 1) + (m + 1) = (m + m) + 2 by ring, pow_add]; omega⟩

private lemma three_dvd_card_units {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] (heven : Even (Module.finrank (ZMod 2) F)) : 3 ∣ Fintype.card Fˣ := by
  rw [Fintype.card_units, BooleanFunction.card_eq_two_pow_finrank]
  exact three_dvd_two_pow_sub_one_of_even heven
private lemma seven_dvd_two_pow_sub_one_iff {n : ℕ} : 7 ∣ 2 ^ n - 1 ↔ 3 ∣ n := by
  have hmod : ∀ k : ℕ, 2 ^ (3 * k) % 7 = 1 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]; norm_num
  have hp : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 two_pos
  rw [show (7 ∣ 2 ^ n - 1) ↔ 2 ^ n % 7 = 1 by omega, show 2 ^ n % 7 = 2 ^ (n % 3) % 7 by
    conv_lhs => rw [(Nat.div_add_mod n 3).symm, pow_add, Nat.mul_mod, hmod, one_mul, Nat.mod_mod]]
  have hr : n % 3 < 3 := Nat.mod_lt n (by decide)
  interval_cases hr0 : n % 3 <;> simp [Nat.dvd_iff_mod_eq_zero, hr0]
private lemma coprime_seven_card_sub_one {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (hndvd : ¬ 3 ∣ Module.finrank (ZMod 2) F) : Nat.Coprime 7 (Fintype.card F - 1) := by
  rw [BooleanFunction.card_eq_two_pow_finrank]
  exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr
    (mt seven_dvd_two_pow_sub_one_iff.mp hndvd)
private lemma card_pow_eq_one_units {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd0 : 0 < d) (hd : d ∣ Fintype.card Fˣ) :
    #(univ.filter fun x : Fˣ ↦ x ^ d = 1) = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ); obtain ⟨q, hq⟩ := hd
  have hord : orderOf g = Fintype.card Fˣ :=
    Nat.card_eq_fintype_card (α := Fˣ) ▸ orderOf_eq_card_of_forall_mem_zpowers hg
  have hq0 : 0 < q := by have := Fintype.card_pos (α := Fˣ); nlinarith
  have hdiff (a b : Fin d) (hle : a.1 ≤ b.1) (hab : g ^ (a.1 * q) = g ^ (b.1 * q)) :
      a.1 = b.1 := by
    have h1 : g ^ ((b.1 - a.1) * q) = 1 := mul_left_cancel (a := g ^ (a.1 * q)) <| by
      rw [mul_one, ← pow_add, ← add_mul, Nat.add_sub_cancel' hle]; exact hab.symm
    have := Nat.eq_zero_of_dvd_of_lt ((Nat.mul_dvd_mul_iff_right hq0).mp
      (hq ▸ hord ▸ orderOf_dvd_iff_pow_eq_one.mpr h1)) (by omega); omega
  refine le_antisymm (IsCyclic.card_pow_eq_one_le hd0) <| (Fintype.card_fin d).symm.trans_le <|
    card_le_card_of_injOn (fun i : Fin d ↦ g ^ (i.1 * q)) (fun i _ ↦ mem_coe.mpr <| mem_filter.mpr
      ⟨mem_univ _, by rw [← pow_mul, show i.1 * q * d = d * q * i.1 by ring, ← hq, ← hord,
        pow_mul, pow_orderOf_eq_one, one_pow]⟩) fun i _ j _ hij ↦ Fin.ext <|
      (le_total i.1 j.1).elim (fun h ↦ hdiff i j h hij) fun h ↦ (hdiff j i h hij.symm).symm
private lemma card_filter_pow_eq_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd0 : 0 < d) (hd : d ∣ Fintype.card Fˣ) (S : Finset Fˣ)
    (hS : ∀ c ∈ S, ∃ u : Fˣ, u ^ d = c) : #(univ.filter fun u : Fˣ ↦ u ^ d ∈ S) = d * #S := by
  let A := univ.filter fun u : Fˣ ↦ u ^ d ∈ S
  have hfib (c : Fˣ) (hc : c ∈ S) : #(A.filter fun u : Fˣ ↦ u ^ d = c) = d := by
    obtain ⟨u₀, rfl⟩ := hS c hc
    rw [show A.filter (· ^ d = u₀ ^ d) = univ.filter (· ^ d = u₀ ^ d) by
      ext u; simp only [A, mem_filter, mem_univ, true_and]; exact ⟨(·.2), fun h ↦ ⟨h ▸ hc, h⟩⟩]
    exact (card_bij (fun u _ ↦ u * u₀⁻¹) (fun u hu ↦ mem_filter.mpr ⟨mem_univ _, by
      rw [mul_pow, (mem_filter.mp hu).2, inv_pow, mul_inv_cancel]⟩) (fun _ _ _ _ h ↦
      mul_right_cancel h) fun z hz ↦ ⟨z * u₀, mem_filter.mpr ⟨mem_univ _, by
        rw [mul_pow, (mem_filter.mp hz).2, one_mul]⟩, mul_inv_cancel_right z u₀⟩).trans
      (card_pow_eq_one_units hd0 hd)
  rw [card_eq_sum_card_fiberwise (f := (· ^ d)) (s := A) (t := S)
    (fun _ hu ↦ (mem_filter.mp hu).2), sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]
private lemma cube_roots_structure {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (heven : Even (Module.finrank (ZMod 2) F)) : ∃ ω : Fˣ, ω ≠ 1 ∧ ω ^ 2 ≠ 1 ∧ ω ≠ ω ^ 2 ∧
      (∀ u₀ : Fˣ, absTrace F (u₀ : F) + absTrace F ((u₀ * ω : Fˣ) : F) +
        absTrace F ((u₀ * ω ^ 2 : Fˣ) : F) = 0) ∧
      (∀ u₀ y : F, y ^ 3 = u₀ ^ 3 ↔ y = u₀ ∨ y = u₀ * ω ∨ y = u₀ * ω ^ 2) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F; have _ : CharP F 2 := charP_two_of_alg
  have hc3 := card_pow_eq_one_units (F := F) (by decide : 0 < 3) (three_dvd_card_units heven)
  obtain ⟨ω, hω⟩ := card_pos.mp (by rw [card_erase_of_mem (by simp), hc3]; omega :
    0 < ((univ.filter fun x : Fˣ ↦ x ^ 3 = 1).erase 1).card)
  rw [mem_erase, mem_filter] at hω; rcases hω with ⟨hω1, _, hω3⟩
  have hωf : (ω : F) ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, hω3, Units.val_one]
  have hsum : (ω : F) ^ 2 + (ω : F) + 1 = 0 := (mul_eq_zero.mp (by
    rw [show ((ω : F) + 1) * ((ω : F) ^ 2 + (ω : F) + 1) = (ω : F) ^ 3 + 1 +
      2 * ((ω : F) ^ 2 + (ω : F)) by ring, hωf, CharTwo.two_eq_zero]
    simp [CharTwo.add_self_eq_zero])).resolve_left fun h ↦
      hω1 (Units.ext (by simpa using CharTwo.add_eq_zero.mp h))
  refine ⟨ω, hω1, fun h2 ↦ hω1 (by simpa [h2] using (hω3.symm.trans (pow_succ ω 2)).symm),
    fun h ↦ hω1 (mul_left_cancel (by simpa [sq] using h.symm : ω * ω = ω * 1)), fun u₀ ↦ ?_,
    fun u₀ y ↦ ?_⟩
  · rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, ← absTrace_add, ← absTrace_add,
      show (u₀ : F) + u₀ * ω + u₀ * ω ^ 2 = (u₀ : F) * ((ω : F) ^ 2 + ω + 1) by ring, hsum,
      mul_zero, absTrace_zero]
  · rw [← CharTwo.add_eq_zero, show y ^ 3 + u₀ ^ 3 = (y + u₀) * (y + u₀ * (ω : F)) *
      (y + u₀ * (ω : F) ^ 2) by rw [show (y + u₀) * (y + u₀ * (ω : F)) * (y + u₀ * (ω : F) ^ 2) =
        y ^ 3 + u₀ ^ 3 * (ω : F) ^ 3 + (y ^ 2 * u₀ + y * u₀ ^ 2 * (ω : F)) *
        ((ω : F) ^ 2 + (ω : F) + 1) by ring, hωf, hsum]; ring, mul_eq_zero, mul_eq_zero]
    simp only [CharTwo.add_eq_zero, or_assoc]
private lemma sum_trace_one_over_cubes {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] (heven : Even (Module.finrank (ZMod 2) F)) (K : Finset Fˣ)
    (hK : ∀ c ∈ K, ∃ u : Fˣ, u ^ 3 = c) :
    #(univ.filter fun u : Fˣ ↦ u ^ 3 ∈ K ∧ absTrace F (u : F) = 1) =
      2 * #(K.filter fun c ↦ ¬ ∀ u : Fˣ, u ^ 3 = c → absTrace F (u : F) = 0) := by
  let A := univ.filter fun u : Fˣ ↦ u ^ 3 ∈ K ∧ absTrace F (u : F) = 1
  let p : Fˣ → Prop := fun c ↦ ¬ ∀ u : Fˣ, u ^ 3 = c → absTrace F (u : F) = 0
  obtain ⟨ω, hω1, hω2, hω12, htr_sum, hcube⟩ := cube_roots_structure heven
  have hmem (u₀ u : Fˣ) : u ^ 3 = u₀ ^ 3 ↔ u = u₀ ∨ u = u₀ * ω ∨ u = u₀ * ω ^ 2 := by
    simpa [← Units.val_pow_eq_pow_val, Units.ext_iff] using hcube (u₀ : F) (u : F)
  have hfib (c : Fˣ) (hc : c ∈ K) : #(A.filter (· ^ 3 = c)) = if p c then 2 else 0 := by
    split_ifs with hc2
    · obtain ⟨u₀, rfl⟩ := hK c hc
      rw [show A.filter (· ^ 3 = u₀ ^ 3) = ({u₀, u₀ * ω, u₀ * ω ^ 2} : Finset Fˣ).filter
          (fun u : Fˣ ↦ absTrace F (u : F) = 1) by
        ext u; simp only [A, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        exact ⟨fun ⟨⟨_, h⟩, h3⟩ ↦ ⟨(hmem u₀ u).mp h3, h⟩,
          fun ⟨h3, h⟩ ↦ ⟨⟨(hmem u₀ u).mpr h3 ▸ hc, h⟩, (hmem u₀ u).mpr h3⟩⟩, card_filter,
        sum_insert (by simp [hω1, hω2]), sum_pair (by simp [hω12])]
      exact (by decide : ∀ x y z : ZMod 2, x + y + z = 0 → ¬ (x = 0 ∧ y = 0 ∧ z = 0) →
        (if x = 1 then 1 else 0) + ((if y = 1 then 1 else 0) + (if z = 1 then 1 else 0)) = 2)
        _ _ _ (htr_sum u₀) fun ⟨_, _, _⟩ ↦ hc2 fun u hu ↦ by
          rcases (hmem u₀ u).mp hu with rfl | rfl | rfl <;> assumption
    · exact card_eq_zero.mpr <| filter_eq_empty_iff.mpr fun u hu h3 ↦
        hc2 fun hall ↦ zero_ne_one (hall u h3 ▸ (mem_filter.mp hu).2.2)
  rw [card_eq_sum_card_fiberwise (f := (· ^ 3)) (s := A) (t := K)
    (fun _ hu ↦ (mem_filter.mp hu).2.1), sum_congr rfl hfib, ← sum_filter (p := p),
    sum_const, smul_eq_mul, mul_comm]
private lemma card_filter_cubicSevenQ_eq_eight_iff_units {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] (heven : Even (Module.finrank (ZMod 2) F)) (a : Fˣ) :
    #(univ.filter fun b : F ↦ cubicSevenQ (a : F) b = 0) = 8 ↔
      (∃ u : Fˣ, u ^ 3 = (a ^ 7)⁻¹) ∧ ∀ u : Fˣ, u ^ 3 = (a ^ 7)⁻¹ → absTrace F (u : F) = 0 := by
  have _ : CharP F 2 := charP_two_of_alg (F := F); set c : Fˣ := (a ^ 7)⁻¹
  let S (x : F) : Finset F := univ.filter fun b : F ↦ b ^ 2 + b = x
  have hdisj {x y : F} (hxy : x ≠ y) : Disjoint (S x) (S y) :=
    disjoint_filter.mpr fun _ _ h1 h2 ↦ hxy (h1.symm.trans h2)
  have h0 (b : F) : b = 0 ∨ b = 1 ↔ b ^ 2 + b = 0 := by
    rw [show b ^ 2 + b = b * (b + 1) by ring, mul_eq_zero, CharTwo.add_eq_zero]
  by_cases hc : ∃ u : Fˣ, u ^ 3 = c
  · obtain ⟨u₀, hu₀⟩ := hc
    obtain ⟨ω, hω1, hω2, hω12, htr_sum, hcube⟩ := cube_roots_structure heven
    have hmem (u : Fˣ) : u ^ 3 = c ↔ u = u₀ ∨ u = u₀ * ω ∨ u = u₀ * ω ^ 2 := by
      simpa [← hu₀, ← Units.val_pow_eq_pow_val, Units.ext_iff] using hcube (u₀ : F) (u : F)
    have hcval : (u₀ : F) ^ 3 = ((a : F) ^ 7)⁻¹ := by simpa [c] using congrArg Units.val hu₀
    have hA : (univ.filter fun b : F ↦ cubicSevenQ (a : F) b = 0) =
        S 0 ∪ (S (u₀ : F) ∪ (S ((u₀ * ω : Fˣ) : F) ∪ S ((u₀ * ω ^ 2 : Fˣ) : F))) := by
      ext b; simp only [S, mem_union, mem_filter, mem_univ, true_and,
        cubicSevenQ_eq_zero_iff a.ne_zero b]
      rw [← or_assoc, h0 b, ← hcval, hcube (u₀ : F)]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    rw [hA, card_union_of_disjoint (disjoint_union_right.mpr ⟨hdisj (Units.ne_zero _).symm,
        disjoint_union_right.mpr ⟨hdisj (Units.ne_zero _).symm, hdisj (Units.ne_zero _).symm⟩⟩),
      card_union_of_disjoint (disjoint_union_right.mpr
        ⟨hdisj fun h ↦ hω1 (by simpa using (Units.ext h).symm),
         hdisj fun h ↦ hω2 (by simpa using (Units.ext h).symm)⟩),
      card_union_of_disjoint (hdisj fun h ↦ hω12 (by simpa using mul_left_cancel (Units.ext h)))]
    simp only [S, card_roots_sq_add_self, absTrace_zero, ↓reduceIte,
      eq_true (⟨u₀, hu₀⟩ : ∃ u : Fˣ, u ^ 3 = c), true_and]
    refine ((by decide : ∀ x y z : ZMod 2, x + y + z = 0 → ((2 + ((if x = 0 then 2 else 0) +
      ((if y = 0 then 2 else 0) + (if z = 0 then 2 else 0))) = 8) ↔ x = 0 ∧ y = 0 ∧ z = 0))
      _ _ _ (htr_sum u₀)).trans ⟨fun ⟨_, _, _⟩ u hu ↦ by
        rcases (hmem u).mp hu with rfl | rfl | rfl <;> assumption, fun h ↦
      ⟨h _ hu₀, h _ ((hmem _).mpr (Or.inr (Or.inl rfl))),
        h _ ((hmem _).mpr (Or.inr (Or.inr rfl)))⟩⟩
  · have hA : (univ.filter fun b : F ↦ cubicSevenQ (a : F) b = 0) = S 0 := by
      ext b; simp only [S, mem_filter, mem_univ, true_and, cubicSevenQ_eq_zero_iff a.ne_zero b]
      refine ⟨(·.elim (fun hb ↦ (h0 b).mp (Or.inl hb)) (·.elim (fun hb ↦ (h0 b).mp (Or.inr hb))
        fun hcb ↦ False.elim <| hc ⟨Units.mk0 (b ^ 2 + b) (fun hz ↦
          inv_ne_zero (pow_ne_zero 7 a.ne_zero) (by
            rw [hz, zero_pow (by decide : 3 ≠ 0)] at hcb
            exact hcb.symm)), Units.ext (by simpa [c, Units.val_pow_eq_pow_val] using hcb)⟩)),
        fun hb ↦ ((h0 b).mpr hb).elim Or.inl (Or.inr ∘ Or.inl)⟩
    rw [hA]; simp only [S, card_roots_sq_add_self, absTrace_zero, ↓reduceIte]
    exact ⟨fun h ↦ by omega, fun h ↦ (hc h.1).elim⟩
private lemma card_units_eq_card_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : F → Prop) [DecidablePred P] :
    #(univ.filter fun a : F ↦ a ≠ 0 ∧ P a) = #(univ.filter fun a : Fˣ ↦ P (a : F)) :=
  (card_bij (fun (a : Fˣ) _ ↦ (a : F)) (fun a ha ↦ mem_filter.mpr ⟨mem_univ _, a.ne_zero,
    (mem_filter.mp ha).2⟩) (fun _ _ _ _ h ↦ Units.ext h) fun a ha ↦ let ⟨ha0, hPa⟩ :=
    (mem_filter.mp ha).2; ⟨Units.mk0 a ha0, mem_filter.mpr ⟨mem_univ _, hPa⟩, rfl⟩).symm
private lemma card_units_filter_eq_card_filter {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : F → Prop) [DecidablePred P] (h0 : ¬ P 0) :
    #(univ.filter fun u : Fˣ ↦ P (u : F)) = #(univ.filter fun x : F ↦ P x) := by
  rw [← card_units_eq_card_ne_zero P]; congr 1; ext a
  simp only [mem_filter, mem_univ, true_and]; exact ⟨(·.2), fun ha ↦ ⟨fun hz ↦ h0 (hz ▸ ha), ha⟩⟩
private lemma card_ne_zero_partition_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] {d₁ d₂ : ℕ} (hne : d₁ ≠ d₂)
    (hmem : ∀ a : F, a ≠ 0 → kdim a = d₁ ∨ kdim a = d₂) :
    #(filterDimNeZero F d₁) + #(filterDimNeZero F d₂) = 2 ^ Module.finrank (ZMod 2) F - 1 := by
  rw [← card_union_of_disjoint (disjoint_left.mpr fun a h1 h2 ↦
      hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)),
    show filterDimNeZero F d₁ ∪ filterDimNeZero F d₂ = univ.erase (0 : F) from (by
      ext a
      simp only [filterDimNeZero, mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
      exact ⟨(·.elim (·.1) (·.1)), fun ha ↦ (hmem a ha).elim (Or.inl ⟨ha, ·⟩) (Or.inr ⟨ha, ·⟩)⟩),
    card_erase_of_mem (mem_univ _), card_univ, BooleanFunction.card_eq_two_pow_finrank]
private lemma card_finrank_even_eq_units {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] (heven : Even (Module.finrank (ZMod 2) F)) (S1 : Finset Fˣ)
    (hS1 : ∀ c : Fˣ, (∃ a : Fˣ, a ^ 7 = c) →
      (c ∈ S1 ↔ (∃ u : Fˣ, u ^ 3 = c) ∧ ∀ u : Fˣ, u ^ 3 = c → absTrace F (u : F) = 0)) :
    #(filterDimNeZero F 4) = #(univ.filter fun a : Fˣ ↦ a ^ 7 ∈ S1) := by
  rw [filterDimNeZero, card_units_eq_card_ne_zero, show #(univ.filter fun a : Fˣ ↦ kdim (a : F) = 4)
      = #(univ.filter fun a : Fˣ ↦ (a ^ 7)⁻¹ ∈ S1) by
    congr 1; ext a; simp only [mem_filter, mem_univ, true_and]; dsimp only [kdim]
    rw [(finrank_linearKernelSubmodule_deriv_cubicSevenFunc_even_mem heven a.ne_zero).2,
      card_filter_cubicSevenQ_eq_eight_iff_units heven a, ← hS1 _ ⟨a⁻¹, inv_pow _ 7⟩]]
  exact card_bij (fun a _ ↦ a⁻¹) (fun a ha ↦ mem_filter.mpr ⟨mem_univ _, by simpa [inv_pow] using
    (mem_filter.mp ha).2⟩) (fun _ _ _ _ h ↦ inv_inj.mp h) fun b hb ↦ ⟨b⁻¹, mem_filter.mpr
    ⟨mem_univ _, by simpa [inv_pow] using (mem_filter.mp hb).2⟩, inv_inv b⟩

/-- `Theorem \ref{dimension_kernel}` (Case 1.1): even `n` and `¬ 3 ∣ n`. -/
theorem card_finrank_deriv_cubicSevenFunc_even_not_three_dvd {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] (heven : Even (Module.finrank (ZMod 2) F))
    (hndvd : ¬ 3 ∣ Module.finrank (ZMod 2) F) :
    #(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ Module.finrank (ZMod 2)
        (linearKernelSubmodule (isQuadraticFunction_deriv_cubicSevenFunc a)) = 2) =
        (11 * 2 ^ (Module.finrank (ZMod 2) F - 2) - 2) / 3 ∧
      #(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ Module.finrank (ZMod 2)
        (linearKernelSubmodule (isQuadraticFunction_deriv_cubicSevenFunc a)) = 4) =
        (2 ^ (Module.finrank (ZMod 2) F - 2) - 1) / 3 := by
  change #(filterDimNeZero F 2) = _ ∧ #(filterDimNeZero F 4) = _
  set n := Module.finrank (ZMod 2) F; have ⟨_, _⟩ := heven
  have hn2 : 2 ≤ n := by have := Module.finrank_pos (R := ZMod 2) (M := F); omega
  let H3 : Finset Fˣ := univ.filter fun c : Fˣ ↦ ∃ u : Fˣ, u ^ 3 = c
  let S1 := H3.filter fun c ↦ ∀ u : Fˣ, u ^ 3 = c → absTrace F (u : F) = 0
  let S2 := H3.filter fun c ↦ ¬ ∀ u : Fˣ, u ^ 3 = c → absTrace F (u : F) = 0
  have hS_sum : 3 * (#S1 + #S2) = 2 ^ n - 1 := by
    rw [card_filter_add_filter_not, ← card_filter_pow_eq_mul (by decide : 0 < 3)
      (three_dvd_card_units heven) H3 fun _ hc ↦ (mem_filter.mp hc).2,
      show (univ.filter fun u : Fˣ ↦ u ^ 3 ∈ H3) = univ from by ext u; simp [H3], card_univ,
      Fintype.card_units, BooleanFunction.card_eq_two_pow_finrank]
  have hS2_eq : 2 * #S2 = 2 ^ (n - 1) := by
    rw [← sum_trace_one_over_cubes heven H3 fun _ hc ↦ (mem_filter.mp hc).2,
      show #(univ.filter fun u : Fˣ ↦ u ^ 3 ∈ H3 ∧ absTrace F (u : F) = 1) =
        #(univ.filter fun u : Fˣ ↦ absTrace F (u : F) = 1) from by congr 1; ext u; simp [H3],
      card_units_filter_eq_card_filter (absTrace F · = 1) (by simp), card_filter_absTrace_eq]
  have hp1 : 1 ≤ 2 ^ (n - 2) := Nat.one_le_pow _ 2 two_pos
  have hp2 : 2 ^ n = 4 * 2 ^ (n - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add, show 2 + (n - 2) = n by omega]
  have hp3 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  have h3S1 : 3 * #S1 = 2 ^ (n - 2) - 1 := by omega
  have h4s : #(filterDimNeZero F 4) = #S1 := by
    rw [card_finrank_even_eq_units heven S1 (fun c _ ↦ by simp [S1, H3])]
    have hbij := FiniteField.units_pow_bijective_of_coprime (coprime_seven_card_sub_one hndvd)
    exact card_bij (fun a _ ↦ a ^ 7) (fun _ ha ↦ (mem_filter.mp ha).2) (fun _ _ _ _ h ↦ hbij.1 h)
      fun c hc ↦ let ⟨a, ha⟩ := hbij.2 c
        ⟨a, mem_filter.mpr ⟨mem_univ _, by rwa [← ha] at hc⟩, ha⟩
  have htot : #(filterDimNeZero F 2) + #(filterDimNeZero F 4) = 2 ^ n - 1 :=
    card_ne_zero_partition_two (by decide) fun _ ha ↦
      (finrank_linearKernelSubmodule_deriv_cubicSevenFunc_even_mem heven ha).1
  have hmul3 : 3 * (2 ^ n - 1 - #S1) = 11 * 2 ^ (n - 2) - 2 := by omega
  exact ⟨by rw [← hmul3, Nat.mul_div_right _ (by decide)]; omega,
    by rw [h4s, ← h3S1, Nat.mul_div_right _ (by decide)]⟩
private lemma even_three_dvd_counts {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] (heven : Even (Module.finrank (ZMod 2) F))
    (hdvd : 3 ∣ Module.finrank (ZMod 2) F) :
    ∃ s1 s2 : ℕ, 21 * (s1 + s2) = 2 ^ Module.finrank (ZMod 2) F - 1 ∧
      14 * s2 = hammingWeight (cubicSevenFunc F) ∧ #(filterDimNeZero F 4) = 7 * s1 ∧
      #(filterDimNeZero F 2) = 2 ^ Module.finrank (ZMod 2) F - 1 - 7 * s1 := by
  set n := Module.finrank (ZMod 2) F; have hp : 1 ≤ 2 ^ n := Nat.one_le_pow _ 2 two_pos
  have hdvd7 : 7 ∣ Fintype.card Fˣ := by
    rw [Fintype.card_units, BooleanFunction.card_eq_two_pow_finrank]
    exact seven_dvd_two_pow_sub_one_iff.mpr hdvd
  let H7 : Finset Fˣ := univ.filter fun u : Fˣ ↦ ∃ a : Fˣ, a ^ 7 = u
  let H21 := H7.filter fun c ↦ ∃ u : Fˣ, u ^ 3 = c
  let S1 := H21.filter fun c ↦ ∀ u : Fˣ, u ^ 3 = c → absTrace F (u : F) = 0
  let S2 := H21.filter fun c ↦ ¬ ∀ u : Fˣ, u ^ 3 = c → absTrace F (u : F) = 0
  have hu_mem (u : Fˣ) : u ∈ H7 ↔ u ^ 3 ∈ H21 := by
    simp only [H21, H7, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨⟨a ^ 3, by rw [← ha, ← pow_mul, mul_comm 3 7, pow_mul]⟩, u, rfl⟩,
      fun ⟨⟨a, ha⟩, _⟩ ↦ ⟨u * (a ^ 2)⁻¹, by rw [mul_pow, inv_pow, ← pow_mul, mul_comm 2 7,
        pow_mul, ha, ← pow_mul, show (7 : ℕ) = 1 + 6 by rfl, pow_add, pow_one, mul_assoc,
        mul_inv_cancel, mul_one]⟩⟩
  have hH7 : 7 * #H7 = 2 ^ n - 1 := by
    rw [← card_filter_pow_eq_mul (by decide : 0 < 7) hdvd7 H7 fun _ hu ↦ (mem_filter.mp hu).2,
      show (univ.filter fun a : Fˣ ↦ a ^ 7 ∈ H7) = univ from by ext a; simp [H7], card_univ,
      Fintype.card_units, BooleanFunction.card_eq_two_pow_finrank]
  have hH21 : 3 * #H21 = #H7 := by
    rw [← card_filter_pow_eq_mul (by decide : 0 < 3) (three_dvd_card_units heven) H21
      fun _ hc ↦ (mem_filter.mp hc).2]; congr 1; ext u; simp [hu_mem u]
  have hS_sum : 21 * (#S1 + #S2) = 2 ^ n - 1 := by
    have := card_filter_add_filter_not H21 (fun c ↦ ∀ u : Fˣ, u ^ 3 = c → absTrace F (u : F) = 0)
    change #S1 + #S2 = #H21 at this; omega
  have hwt : 14 * #S2 = hammingWeight (cubicSevenFunc F) := by
    let T7 := H7.filter fun u : Fˣ ↦ absTrace F (u : F) = 1
    have hT7 : 2 * #S2 = #T7 := (sum_trace_one_over_cubes heven H21 fun _ hc ↦
      (mem_filter.mp hc).2).symm.trans (by congr 1; ext u; simp [T7, hu_mem])
    have h7T : 7 * #T7 = hammingWeight (cubicSevenFunc F) := by
      rw [← card_filter_pow_eq_mul (by decide) hdvd7 T7 fun _ hu ↦
        (mem_filter.mp (mem_filter.mp hu).1).2, hammingWeight_eq_card_eq_one,
        ← card_units_filter_eq_card_filter (fun x : F ↦ cubicSevenFunc F x = 1) (by simp)]
      congr 1; ext a; simp only [T7, H7, mem_filter, mem_univ, true_and, cubicSevenFunc_apply,
        Units.val_pow_eq_pow_val]; exact ⟨(·.2), fun ht ↦ ⟨⟨a, rfl⟩, ht⟩⟩
    omega
  have h4 : #(filterDimNeZero F 4) = 7 * #S1 := by
    rw [card_finrank_even_eq_units heven S1 fun c hc7 ↦ by
      simp only [S1, H21, H7, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨⟨_, h⟩, a⟩ ↦ ⟨h, a⟩, fun ⟨h, a⟩ ↦ ⟨⟨hc7, h⟩, a⟩⟩]
    exact card_filter_pow_eq_mul (by decide : 0 < 7) hdvd7 S1
      fun _ hc ↦ (mem_filter.mp (mem_filter.mp (mem_filter.mp hc).1).1).2
  have htot : #(filterDimNeZero F 2) + #(filterDimNeZero F 4) = 2 ^ n - 1 :=
    card_ne_zero_partition_two (by decide) fun _ ha ↦
      (finrank_linearKernelSubmodule_deriv_cubicSevenFunc_even_mem heven ha).1
  exact ⟨#S1, #S2, hS_sum, hwt, h4, by omega⟩

/-- Exact divisibility `14 ∣ wt(tr_n(x^7))` when `n` is even and `3 ∣ n` (`main.tex:759`). -/
theorem fourteen_dvd_hammingWeight_cubicSevenFunc {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (heven : Even (Module.finrank (ZMod 2) F))
    (hdvd : 3 ∣ Module.finrank (ZMod 2) F) : 14 ∣ hammingWeight (cubicSevenFunc F) := by
  classical
  obtain ⟨_, s2, _, hwt, _⟩ := even_three_dvd_counts heven hdvd; exact ⟨s2, hwt.symm⟩

/-- Upper bound `3 * wt(tr_n(x^7)) ≤ 2 * (2 ^ n - 1)` when `n` is even and `3 ∣ n`. -/
theorem three_mul_hammingWeight_cubicSevenFunc_le {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (heven : Even (Module.finrank (ZMod 2) F))
    (hdvd : 3 ∣ Module.finrank (ZMod 2) F) :
    3 * hammingWeight (cubicSevenFunc F) ≤ 2 * (2 ^ Module.finrank (ZMod 2) F - 1) := by
  classical
  obtain ⟨_, _, hsum, hwt, _⟩ := even_three_dvd_counts heven hdvd; omega

/-- General upper bound `wt(tr_n(x^7)) ≤ 2 ^ n - 1`. -/
theorem hammingWeight_cubicSevenFunc_le {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] :
    hammingWeight (cubicSevenFunc F) ≤ 2 ^ Module.finrank (ZMod 2) F - 1 := by
  classical
  rw [hammingWeight_apply]; refine (card_le_card (t := univ.erase (0 : F)) ?_).trans ?_
  · intro x hx; exact mem_erase.mpr ⟨fun h0 ↦ (mem_filter.mp hx).2 (by simp [h0]), mem_univ x⟩
  · rw [card_erase_of_mem (mem_univ (0 : F)), card_univ, BooleanFunction.card_eq_two_pow_finrank]

/-- `Theorem \ref{dimension_kernel}` (Case 1.2): even `n` and `3 ∣ n`. -/
theorem card_finrank_deriv_cubicSevenFunc_even_three_dvd {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] (heven : Even (Module.finrank (ZMod 2) F))
    (hdvd : 3 ∣ Module.finrank (ZMod 2) F) :
    #(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ Module.finrank (ZMod 2)
        (linearKernelSubmodule (isQuadraticFunction_deriv_cubicSevenFunc a)) = 2) =
        2 * (2 ^ Module.finrank (ZMod 2) F - 1) / 3 + hammingWeight (cubicSevenFunc F) / 2 ∧
      #(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ Module.finrank (ZMod 2)
        (linearKernelSubmodule (isQuadraticFunction_deriv_cubicSevenFunc a)) = 4) =
        (2 ^ Module.finrank (ZMod 2) F - 1) / 3 - hammingWeight (cubicSevenFunc F) / 2 := by
  change #(filterDimNeZero F 2) = _ ∧ #(filterDimNeZero F 4) = _
  obtain ⟨_, _, _, _, _, _⟩ := even_three_dvd_counts heven hdvd; refine ⟨?_, ?_⟩ <;> omega
private lemma card_finrank_odd_eq_hammingWeight {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] (hodd : Odd (Module.finrank (ZMod 2) F)) :
    #(filterDimNeZero F 1) = hammingWeight (cubicSevenFunc F) := by
  set n := Module.finrank (ZMod 2) F; let φ : Fˣ → Fˣ := fun a ↦ a ^ ((2 ^ n - 2) / 3)
  have hφ_cube (a : Fˣ) : φ a ^ 3 = a⁻¹ :=
    Units.ext (by simpa [φ] using pow_div_three_cube_eq_inv_of_odd hodd a.ne_zero)
  have hφ_bij : Function.Bijective φ := Finite.injective_iff_bijective.mp fun a b hab ↦
    inv_inj.mp (by rw [← hφ_cube a, hab, hφ_cube b])
  rw [filterDimNeZero, card_units_eq_card_ne_zero, hammingWeight_eq_card_eq_one,
    ← card_units_filter_eq_card_filter (fun x : F ↦ cubicSevenFunc F x = 1) (by simp)]
  have hiff (a : Fˣ) : kdim (a : F) = 1 ↔ cubicSevenFunc F (φ a : F) = 1 := by
    have hmem := finrank_linearKernelSubmodule_deriv_cubicSevenFunc_odd_mem hodd a.ne_zero
    rw [show kdim (a : F) = 1 ↔ kdim (a : F) ≠ 3 by rcases hmem.1 with h | h <;> simp [h],
      ne_eq, hmem.2, show ((a : F) ^ 7) ^ ((2 ^ n - 2) / 3) = (φ a : F) ^ 7 by
        simp only [φ, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm], cubicSevenFunc_apply]
    exact (by decide : ∀ t : ZMod 2, ¬ t = 0 ↔ t = 1) _
  exact card_bij (fun a _ ↦ φ a) (fun a ha ↦ mem_filter.mpr ⟨mem_univ _, (hiff a).mp
    (mem_filter.mp ha).2⟩) (fun _ _ _ _ h ↦ hφ_bij.1 h) fun u hu ↦ let ⟨a, ha⟩ := hφ_bij.2 u
    ⟨a, mem_filter.mpr ⟨mem_univ _, (hiff a).mpr (ha ▸ (mem_filter.mp hu).2)⟩, ha⟩

/-- `Theorem \ref{dimension_kernel}` (Case 2.1): odd `n` and `¬ 3 ∣ n`. -/
theorem card_finrank_deriv_cubicSevenFunc_odd_not_three_dvd {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] (hodd : Odd (Module.finrank (ZMod 2) F))
    (hndvd : ¬ 3 ∣ Module.finrank (ZMod 2) F) :
    #(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ Module.finrank (ZMod 2)
        (linearKernelSubmodule (isQuadraticFunction_deriv_cubicSevenFunc a)) = 1) =
        2 ^ (Module.finrank (ZMod 2) F - 1) ∧
      #(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ Module.finrank (ZMod 2)
        (linearKernelSubmodule (isQuadraticFunction_deriv_cubicSevenFunc a)) = 3) =
        2 ^ (Module.finrank (ZMod 2) F - 1) - 1 := by
  change #(filterDimNeZero F 1) = _ ∧ #(filterDimNeZero F 3) = _
  set n := Module.finrank (ZMod 2) F; have hn1 : 1 ≤ n := Module.finrank_pos
  have hp1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ 2 two_pos
  have hbij := FiniteField.pow_bijective_of_coprime (Fq := F) (by decide : 7 ≠ 0)
    (coprime_seven_card_sub_one hndvd)
  have hwt : hammingWeight (cubicSevenFunc F) = 2 ^ (n - 1) := by
    rw [hammingWeight_eq_card_eq_one, ← card_filter_absTrace_eq (F := F) 1]
    exact card_bij (fun x _ ↦ x ^ 7) (fun _ hx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp
      hx).2⟩) (fun _ _ _ _ h ↦ hbij.1 h) fun y hy ↦ let ⟨x, hx⟩ := hbij.2 y
      ⟨x, mem_filter.mpr ⟨mem_univ _, by simpa [hx] using (mem_filter.mp hy).2⟩, hx⟩
  have htot : #(filterDimNeZero F 1) + #(filterDimNeZero F 3) = 2 ^ n - 1 :=
    card_ne_zero_partition_two (by decide) fun _ ha ↦
      (finrank_linearKernelSubmodule_deriv_cubicSevenFunc_odd_mem hodd ha).1
  have hp2 : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn1]
  have h1 := (card_finrank_odd_eq_hammingWeight hodd).trans hwt; exact ⟨h1, by omega⟩

/-- `Theorem \ref{dimension_kernel}` (Case 2.2): odd `n` and `3 ∣ n`. -/
theorem card_finrank_deriv_cubicSevenFunc_odd_three_dvd {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] (hodd : Odd (Module.finrank (ZMod 2) F)) :
    #(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ Module.finrank (ZMod 2)
        (linearKernelSubmodule (isQuadraticFunction_deriv_cubicSevenFunc a)) = 1) =
        hammingWeight (cubicSevenFunc F) ∧
      #(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ Module.finrank (ZMod 2)
        (linearKernelSubmodule (isQuadraticFunction_deriv_cubicSevenFunc a)) = 3) =
        2 ^ Module.finrank (ZMod 2) F - 1 - hammingWeight (cubicSevenFunc F) := by
  change #(filterDimNeZero F 1) = _ ∧ #(filterDimNeZero F 3) = _
  have h1 := card_finrank_odd_eq_hammingWeight hodd
  have htot := card_ne_zero_partition_two (F := F) (d₁ := 1) (d₂ := 3) (by decide)
    fun _ ha ↦ (finrank_linearKernelSubmodule_deriv_cubicSevenFunc_odd_mem hodd ha).1
  exact ⟨h1, by omega⟩

/-- `Theorem \ref{dimension_kernel}` (`main.tex:633-664`): complete distribution of
$\dim \mathcal{E}_{D_a f}$ over $a \in \mathbb{F}_{2^n}^*$ for $f(x) = \mathrm{tr}_n(x^7)$. -/
theorem finrank_linearKernel_deriv_cubicSevenFunc (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] :
    (Even (Module.finrank (ZMod 2) F) → ¬ 3 ∣ Module.finrank (ZMod 2) F →
      #(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ Module.finrank (ZMod 2)
          (linearKernelSubmodule (isQuadraticFunction_deriv_cubicSevenFunc a)) = 2) =
          (11 * 2 ^ (Module.finrank (ZMod 2) F - 2) - 2) / 3 ∧
        #(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ Module.finrank (ZMod 2)
          (linearKernelSubmodule (isQuadraticFunction_deriv_cubicSevenFunc a)) = 4) =
          (2 ^ (Module.finrank (ZMod 2) F - 2) - 1) / 3) ∧
    (Even (Module.finrank (ZMod 2) F) → 3 ∣ Module.finrank (ZMod 2) F →
      #(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ Module.finrank (ZMod 2)
          (linearKernelSubmodule (isQuadraticFunction_deriv_cubicSevenFunc a)) = 2) =
          2 * (2 ^ Module.finrank (ZMod 2) F - 1) / 3 + hammingWeight (cubicSevenFunc F) / 2 ∧
        #(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ Module.finrank (ZMod 2)
          (linearKernelSubmodule (isQuadraticFunction_deriv_cubicSevenFunc a)) = 4) =
          (2 ^ Module.finrank (ZMod 2) F - 1) / 3 - hammingWeight (cubicSevenFunc F) / 2) ∧
    (Odd (Module.finrank (ZMod 2) F) → ¬ 3 ∣ Module.finrank (ZMod 2) F →
      #(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ Module.finrank (ZMod 2)
          (linearKernelSubmodule (isQuadraticFunction_deriv_cubicSevenFunc a)) = 1) =
          2 ^ (Module.finrank (ZMod 2) F - 1) ∧
        #(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ Module.finrank (ZMod 2)
          (linearKernelSubmodule (isQuadraticFunction_deriv_cubicSevenFunc a)) = 3) =
          2 ^ (Module.finrank (ZMod 2) F - 1) - 1) ∧
    (Odd (Module.finrank (ZMod 2) F) → 3 ∣ Module.finrank (ZMod 2) F →
      #(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ Module.finrank (ZMod 2)
          (linearKernelSubmodule (isQuadraticFunction_deriv_cubicSevenFunc a)) = 1) =
          hammingWeight (cubicSevenFunc F) ∧
        #(Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ Module.finrank (ZMod 2)
          (linearKernelSubmodule (isQuadraticFunction_deriv_cubicSevenFunc a)) = 3) =
          2 ^ Module.finrank (ZMod 2) F - 1 - hammingWeight (cubicSevenFunc F)) :=
  ⟨card_finrank_deriv_cubicSevenFunc_even_not_three_dvd,
   card_finrank_deriv_cubicSevenFunc_even_three_dvd,
   card_finrank_deriv_cubicSevenFunc_odd_not_three_dvd,
   fun ho _ ↦ card_finrank_deriv_cubicSevenFunc_odd_three_dvd ho⟩

end DimensionDistribution

end Papers.arxiv_2309_11229
