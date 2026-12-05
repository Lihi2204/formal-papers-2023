module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam M Tahir, "On the mixed monotonicity of
   polynomial functions", arXiv:2312.15517v2, https://arxiv.org/abs/2312.15517. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Mixed Monotonicity of Polynomial Functions

This module defines the fundamental mathematical objects used in Sections II and III of
Adam M. Tahir, "On the mixed monotonicity of polynomial functions" (`arXiv:2312.15517v2`):

- The monomial vector `x^{σ} = [1, x, ..., x^σ]ᵀ` (`monomialVec`), the Gram degree
  `gramDegree d = ⌈d / 2⌉` (`gramDegree`), the quadratic form polynomial
  `x ↦ (x^{σ})ᵀ M x^{σ}` (`gramPoly`), the Gram zero-form subspace `ℒ` (`gramZeroSet`),
  and the Gram matrix representation predicate (`IsGramRep`).
- The existence of a Gram matrix representation for every real polynomial (`exists_isGramRep`).
- The formal antiderivative of a real polynomial with zero constant term (`polyIntegral`) and
  its derivative identity (`derivative_polyIntegral`).
- Mixed monotone decomposition functions and mixed monotonicity on a domain `X`
  (Definition 2, `IsMixedMonotoneDecomp` and `IsMixedMonotoneOn`).
-/

namespace Papers.arxiv_2312_15517

open Polynomial Matrix BigOperators

public section

/-! ### Section II.B: Gram Matrix Representation of Polynomials -/

/-- The Gram degree `σ` associated to a polynomial of degree `d`:
`σ = d / 2` if `d` is even, and `(d + 1) / 2` if `d` is odd. -/
def gramDegree (d : ℕ) : ℕ := (d + 1) / 2

/-- Explicit formula for `gramDegree` in terms of parity of `d`. -/
theorem gramDegree_eq_ite (d : ℕ) :
    gramDegree d = if Even d then d / 2 else (d + 1) / 2 := by
  unfold gramDegree
  split_ifs with h
  · rcases h with ⟨k, rfl⟩
    omega
  · rfl

/-- `d ≤ 2 * gramDegree d` for every natural number `d`. -/
theorem le_two_mul_gramDegree (d : ℕ) : d ≤ 2 * gramDegree d := by
  unfold gramDegree
  omega

/-- The vector of monomials `x^{σ} = [1, x, ..., x^σ]ᵀ ∈ ℝ^{σ + 1}`. -/
def monomialVec (σ : ℕ) (x : ℝ) : Fin (σ + 1) → ℝ :=
  fun i => x ^ (i : ℕ)

@[simp]
theorem monomialVec_apply (σ : ℕ) (x : ℝ) (i : Fin (σ + 1)) :
    monomialVec σ x i = x ^ (i : ℕ) := by rfl

/-- The quadratic form `(x^{σ})ᵀ M x^{σ}` evaluated at `x ∈ ℝ`. -/
def gramEval {σ : ℕ} (M : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) (x : ℝ) : ℝ :=
  dotProduct (monomialVec σ x) (M.mulVec (monomialVec σ x))

theorem gramEval_def {σ : ℕ} (M : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) (x : ℝ) :
    gramEval M x = dotProduct (monomialVec σ x) (M.mulVec (monomialVec σ x)) := by rfl

/-- Expansion of `gramEval M x` as a double sum over `Fin (σ + 1)`. -/
theorem gramEval_eq_sum {σ : ℕ} (M : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) (x : ℝ) :
    gramEval M x = ∑ i : Fin (σ + 1), ∑ j : Fin (σ + 1), M i j * x ^ ((i : ℕ) + (j : ℕ)) := by
  simp only [gramEval, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [monomialVec_apply, pow_add]
  ring

@[simp]
theorem gramEval_zero {σ : ℕ} (x : ℝ) :
    gramEval (0 : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) x = 0 := by
  simp [gramEval]

@[simp]
theorem gramEval_add {σ : ℕ} (A B : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) (x : ℝ) :
    gramEval (A + B) x = gramEval A x + gramEval B x := by
  simp [gramEval, add_mulVec, dotProduct_add]

@[simp]
theorem gramEval_sub {σ : ℕ} (A B : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) (x : ℝ) :
    gramEval (A - B) x = gramEval A x - gramEval B x := by
  simp [gramEval, sub_mulVec, dotProduct_sub]

/-- If `M` is positive semidefinite, then `gramEval M x ≥ 0` for all `x ∈ ℝ`. -/
theorem gramEval_nonneg_of_posSemidef {σ : ℕ} {M : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ}
    (hM : M.PosSemidef) (x : ℝ) : 0 ≤ gramEval M x := by
  simpa [gramEval] using hM.dotProduct_mulVec_nonneg (monomialVec σ x)

/-- The polynomial `∑ i, ∑ j, M i j * X^(i + j)` associated with a matrix `M`. -/
noncomputable def gramPoly {σ : ℕ} (M : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) : ℝ[X] :=
  ∑ i : Fin (σ + 1), ∑ j : Fin (σ + 1), C (M i j) * X ^ ((i : ℕ) + (j : ℕ))

theorem gramPoly_def {σ : ℕ} (M : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) :
    gramPoly M = ∑ i : Fin (σ + 1), ∑ j : Fin (σ + 1), C (M i j) * X ^ ((i : ℕ) + (j : ℕ)) := by
  rfl

@[simp]
theorem eval_gramPoly {σ : ℕ} (M : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) (x : ℝ) :
    (gramPoly M).eval x = gramEval M x := by
  rw [gramPoly, gramEval_eq_sum]
  change (evalRingHom x) _ = _
  simp [map_sum]

@[simp]
theorem gramPoly_add {σ : ℕ} (A B : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) :
    gramPoly (A + B) = gramPoly A + gramPoly B := by
  simp only [gramPoly, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]

@[simp]
theorem gramPoly_sub {σ : ℕ} (A B : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) :
    gramPoly (A - B) = gramPoly A - gramPoly B := by
  simp only [gramPoly, Matrix.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

/-- The subspace `ℒ` of symmetric `(σ + 1) × (σ + 1)` matrices whose associated quadratic form
vanishes identically on `ℝ` (Equation (1) of the paper). -/
def gramZeroSet (σ : ℕ) : Set (Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) :=
  {L | L.IsSymm ∧ ∀ x : ℝ, gramEval L x = 0}

@[simp]
theorem mem_gramZeroSet_iff {σ : ℕ} {L : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ} :
    L ∈ gramZeroSet σ ↔ L.IsSymm ∧ ∀ x : ℝ, gramEval L x = 0 := by rfl

theorem zero_mem_gramZeroSet (σ : ℕ) :
    (0 : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) ∈ gramZeroSet σ :=
  ⟨isSymm_zero, fun _ => gramEval_zero _⟩

/-- `G` is a symmetric Gram matrix representation of the polynomial `p` of degree parameter `σ`
if `G` is symmetric and `p(x) = (x^{σ})ᵀ G x^{σ}` for all `x ∈ ℝ`. -/
def IsGramRep {σ : ℕ} (p : ℝ[X]) (G : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ) : Prop :=
  G.IsSymm ∧ ∀ x : ℝ, p.eval x = gramEval G x

@[simp]
theorem isGramRep_iff {σ : ℕ} {p : ℝ[X]} {G : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ} :
    IsGramRep p G ↔ G.IsSymm ∧ ∀ x : ℝ, p.eval x = gramEval G x := by rfl

/-- Adding an element `L ∈ ℒ` preserves the Gram matrix representation of `p`. -/
theorem IsGramRep.add_gramZero {σ : ℕ} {p : ℝ[X]}
    {G L : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ}
    (hG : IsGramRep p G) (hL : L ∈ gramZeroSet σ) :
    IsGramRep p (G + L) := by
  refine ⟨hG.1.add hL.1, fun x => ?_⟩
  rw [gramEval_add, hL.2 x, add_zero, hG.2 x]

/-- Every real polynomial `p` has a symmetric Gram matrix representation of degree
`σ = gramDegree p.natDegree`. -/
theorem exists_isGramRep (p : ℝ[X]) :
    ∃ G : Matrix (Fin (gramDegree p.natDegree + 1)) (Fin (gramDegree p.natDegree + 1)) ℝ,
      IsGramRep p G := by
  set σ := gramDegree p.natDegree
  let G : Matrix (Fin (σ + 1)) (Fin (σ + 1)) ℝ := Matrix.of fun i j =>
    if (i : ℕ) = (j : ℕ) then p.coeff (2 * (i : ℕ))
    else if (i : ℕ) + 1 = (j : ℕ) then p.coeff (2 * (i : ℕ) + 1) / 2
    else if (j : ℕ) + 1 = (i : ℕ) then p.coeff (2 * (j : ℕ) + 1) / 2
    else 0
  refine ⟨G, ?_, fun x => ?_⟩
  · ext i j
    simp only [G, transpose_apply, of_apply]
    split_ifs <;> first | omega | rfl | (congr 1; omega)
  · rw [gramEval_eq_sum]
    have hdeg : p.natDegree ≤ 2 * σ := le_two_mul_gramDegree p.natDegree
    rw [p.eval_eq_sum_range' (n := 2 * σ + 1) (by omega)]
    have hsplit : ∀ k : ℕ,
        ∑ m ∈ Finset.range (2 * k + 1), p.coeff m * x ^ m =
          (∑ i ∈ Finset.range (k + 1), p.coeff (2 * i) * x ^ (2 * i)) +
          (∑ i ∈ Finset.range k, p.coeff (2 * i + 1) * x ^ (2 * i + 1)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
        have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, h2,
          Finset.sum_range_succ (f := fun i => p.coeff (2 * i) * x ^ (2 * i)) (k + 1),
          Finset.sum_range_succ (f := fun i => p.coeff (2 * i + 1) * x ^ (2 * i + 1)) k]
        ring
    rw [hsplit σ]
    have hGsum :
        ∑ i : Fin (σ + 1), ∑ j : Fin (σ + 1), G i j * x ^ ((i : ℕ) + (j : ℕ)) =
          (∑ i : Fin (σ + 1), p.coeff (2 * (i : ℕ)) * x ^ (2 * (i : ℕ))) +
          (∑ i : Fin (σ + 1),
            if (i : ℕ) < σ then p.coeff (2 * (i : ℕ) + 1) / 2 * x ^ (2 * (i : ℕ) + 1) else 0) +
          (∑ j : Fin (σ + 1),
            if (j : ℕ) < σ then p.coeff (2 * (j : ℕ) + 1) / 2 * x ^ (2 * (j : ℕ) + 1) else 0) := by
      have hterm : ∀ i j : Fin (σ + 1),
          G i j * x ^ ((i : ℕ) + (j : ℕ)) =
            (if i = j then p.coeff (2 * (i : ℕ)) * x ^ (2 * (i : ℕ)) else 0) +
            (if (i : ℕ) + 1 = (j : ℕ) then
              p.coeff (2 * (i : ℕ) + 1) / 2 * x ^ (2 * (i : ℕ) + 1) else 0) +
            (if (j : ℕ) + 1 = (i : ℕ) then
              p.coeff (2 * (j : ℕ) + 1) / 2 * x ^ (2 * (j : ℕ) + 1) else 0) := by
        intro i j
        simp only [G, of_apply]
        by_cases h1 : (i : ℕ) = (j : ℕ)
        · have hij : i = j := Fin.ext h1
          subst hij
          simp [two_mul]
        · have hij : i ≠ j := fun h => h1 (congrArg Fin.val h)
          by_cases h2 : (i : ℕ) + 1 = (j : ℕ)
          · have h3 : (j : ℕ) + 1 ≠ (i : ℕ) := by omega
            have hpow : (i : ℕ) + (j : ℕ) = 2 * (i : ℕ) + 1 := by omega
            simp only [h1, hij, h2, h3, ↓reduceIte, zero_add, add_zero, hpow]
          · by_cases h3 : (j : ℕ) + 1 = (i : ℕ)
            · have hpow : (i : ℕ) + (j : ℕ) = 2 * (j : ℕ) + 1 := by omega
              simp only [h1, hij, h2, h3, ↓reduceIte, zero_add, hpow]
            · simp only [h1, hij, h2, h3, ↓reduceIte, zero_mul, add_zero]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp
        · refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : (i : ℕ) < σ
          · let j0 : Fin (σ + 1) := ⟨(i : ℕ) + 1, by omega⟩
            rw [Finset.sum_eq_single j0]
            · simp [j0, hi]
            · intro j _ hj
              have hne : (i : ℕ) + 1 ≠ (j : ℕ) := fun heq => hj (Fin.ext heq.symm)
              simp [hne]
            · intro hmem; exact (hmem (Finset.mem_univ j0)).elim
          · simp only [hi, ↓reduceIte]
            refine Finset.sum_eq_zero fun j _ => ?_
            have hne : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
            simp [hne]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : (j : ℕ) < σ
        · let i0 : Fin (σ + 1) := ⟨(j : ℕ) + 1, by omega⟩
          rw [Finset.sum_eq_single i0]
          · simp [i0, hj]
          · intro i _ hi
            have hne : (j : ℕ) + 1 ≠ (i : ℕ) := fun heq => hi (Fin.ext heq.symm)
            simp [hne]
          · intro hmem; exact (hmem (Finset.mem_univ i0)).elim
        · simp only [hj, ↓reduceIte]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne : (j : ℕ) + 1 ≠ (i : ℕ) := by omega
          simp [hne]
    rw [hGsum]
    have hdiag :
        ∑ i : Fin (σ + 1), p.coeff (2 * (i : ℕ)) * x ^ (2 * (i : ℕ)) =
          ∑ i ∈ Finset.range (σ + 1), p.coeff (2 * i) * x ^ (2 * i) :=
      Fin.sum_univ_eq_sum_range (fun i => p.coeff (2 * i) * x ^ (2 * i)) (σ + 1)
    have hoff :
        ∑ i : Fin (σ + 1),
            (if (i : ℕ) < σ then p.coeff (2 * (i : ℕ) + 1) / 2 * x ^ (2 * (i : ℕ) + 1) else 0) =
          ∑ i ∈ Finset.range σ, p.coeff (2 * i + 1) / 2 * x ^ (2 * i + 1) := by
      rw [Fin.sum_univ_eq_sum_range
        (fun i => if i < σ then p.coeff (2 * i + 1) / 2 * x ^ (2 * i + 1) else 0) (σ + 1)]
      rw [Finset.sum_range_succ]
      simp only [lt_irrefl, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      simp [hi]
    rw [hdiag, hoff]
    have hadd :
        (∑ i ∈ Finset.range σ, p.coeff (2 * i + 1) / 2 * x ^ (2 * i + 1)) +
        (∑ i ∈ Finset.range σ, p.coeff (2 * i + 1) / 2 * x ^ (2 * i + 1)) =
          ∑ i ∈ Finset.range σ, p.coeff (2 * i + 1) * x ^ (2 * i + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith

/-! ### Formal Antiderivative of Univariate Real Polynomials -/

/-- The formal antiderivative `∫₀ˣ p(t) dt` of a real polynomial `p`, returning a polynomial with
zero constant term whose derivative is `p`. -/
noncomputable def polyIntegral (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k / ((k : ℝ) + 1)) * X ^ (k + 1)

theorem polyIntegral_def (p : ℝ[X]) :
    polyIntegral p =
      ∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k / ((k : ℝ) + 1)) * X ^ (k + 1) := by
  rfl

@[simp]
theorem eval_polyIntegral_zero (p : ℝ[X]) : (polyIntegral p).eval 0 = 0 := by
  rw [polyIntegral]
  change (evalRingHom 0) _ = 0
  simp [map_sum]

@[simp]
theorem derivative_polyIntegral (p : ℝ[X]) :
    Polynomial.derivative (polyIntegral p) = p := by
  rw [polyIntegral, map_sum]
  have hterm : ∀ k ∈ Finset.range (p.natDegree + 1),
      Polynomial.derivative (C (p.coeff k / ((k : ℝ) + 1)) * X ^ (k + 1)) =
        C (p.coeff k) * X ^ k := by
    intro k _
    rw [derivative_C_mul_X_pow]
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    congr 1
    exact congrArg C (div_mul_cancel₀ _ hne)
  rw [Finset.sum_congr rfl hterm]
  exact (p.as_sum_range_C_mul_X_pow).symm

/-- `polyIntegral` is additive on real polynomials. -/
theorem polyIntegral_add (p q : ℝ[X]) :
    polyIntegral (p + q) = polyIntegral p + polyIntegral q := by
  ext n
  cases n with
  | zero =>
    simp [coeff_zero_eq_eval_zero]
  | succ k =>
    have hcoeff : ∀ r : ℝ[X], (polyIntegral r).coeff (k + 1) * ((k : ℝ) + 1) = r.coeff k := by
      intro r
      have hd := congrArg (fun f : ℝ[X] => f.coeff k) (derivative_polyIntegral r)
      rw [coeff_derivative] at hd
      exact hd
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    apply mul_right_cancel₀ hne
    rw [coeff_add, add_mul, hcoeff (p + q), hcoeff p, hcoeff q, coeff_add]

/-- `polyIntegral` respects subtraction on real polynomials. -/
theorem polyIntegral_sub (p q : ℝ[X]) :
    polyIntegral (p - q) = polyIntegral p - polyIntegral q := by
  have h := polyIntegral_add (p - q) q
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- Fundamental theorem of calculus for polynomials: `p = polyIntegral p' + C (p.eval 0)`. -/
theorem polyIntegral_derivative_add_C (p : ℝ[X]) :
    polyIntegral (Polynomial.derivative p) + C (p.eval 0) = p := by
  ext n
  cases n with
  | zero =>
    simp [coeff_zero_eq_eval_zero]
  | succ k =>
    have hd := congrArg (fun f : ℝ[X] => f.coeff k)
      (derivative_polyIntegral (Polynomial.derivative p))
    rw [coeff_derivative, coeff_derivative] at hd
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp only [coeff_add, coeff_C_succ, add_zero]
    exact mul_right_cancel₀ hne hd

/-! ### Section III: Mixed Monotonicity (Definition 2) -/

/-- Definition 2 (cf. Definition 4 in [SuffMixMonotone]):
`g : α → α → β` is a *mixed monotone decomposition function* for `f : α → β` on `X : Set α` if:
1. `g x x = f x` for all `x ∈ X`;
2. `g` is monotonically increasing in its first argument on `X`;
3. `g` is monotonically decreasing in its second argument on `X`. -/
def IsMixedMonotoneDecomp {α β : Type*} [Preorder α] [Preorder β]
    (X : Set α) (f : α → β) (g : α → α → β) : Prop :=
  (∀ x ∈ X, g x x = f x) ∧
  (∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y ∈ X, x₂ ≤ x₁ → g x₂ y ≤ g x₁ y) ∧
  (∀ x ∈ X, ∀ y₁ ∈ X, ∀ y₂ ∈ X, y₂ ≤ y₁ → g x y₁ ≤ g x y₂)

@[simp]
theorem isMixedMonotoneDecomp_iff {α β : Type*} [Preorder α] [Preorder β]
    (X : Set α) (f : α → β) (g : α → α → β) :
    IsMixedMonotoneDecomp X f g ↔
      (∀ x ∈ X, g x x = f x) ∧
      (∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y ∈ X, x₂ ≤ x₁ → g x₂ y ≤ g x₁ y) ∧
      (∀ x ∈ X, ∀ y₁ ∈ X, ∀ y₂ ∈ X, y₂ ≤ y₁ → g x y₁ ≤ g x y₂) := by rfl

/-- Definition 2: `f : α → β` is *mixed monotone on `X`* if there exists a mixed monotone
decomposition function `g` for `f` on `X`. -/
def IsMixedMonotoneOn {α β : Type*} [Preorder α] [Preorder β]
    (X : Set α) (f : α → β) : Prop :=
  ∃ g : α → α → β, IsMixedMonotoneDecomp X f g

@[simp]
theorem isMixedMonotoneOn_iff {α β : Type*} [Preorder α] [Preorder β]
    (X : Set α) (f : α → β) :
    IsMixedMonotoneOn X f ↔ ∃ g : α → α → β, IsMixedMonotoneDecomp X f g := by rfl

end

end Papers.arxiv_2312_15517
