module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Yang, Robert Calderbank,
   "Spatially-Coupled QLDPC Codes", arXiv:2305.00137 (v6), https://arxiv.org/abs/2305.00137,
   DOI: https://doi.org/10.22331/q-2025-04-07-1693. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00137.CycleCounting
public import PaperLib.Algebra.Polynomial.BivariateLaurent
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Characteristic Polynomials and Trail Probability for 2D-SC HGP Codes

Formalization of the probabilistic trail framework of Section V.B of Siyi Yang and Robert
Calderbank, *Spatially-Coupled QLDPC Codes* (`arXiv:2305.00137v6`), under standard Lean axioms:

1. **Characteristic Polynomials**: bivariate real Laurent polynomials `BiLaurentReal`, coefficient
   extractor `coeff2D`, coordinate inversion `biLaurentRealInv`, `charPoly`, `charPolyInv`,
   convolution formula `coeff2D_pow_mul_inv`, symmetry `coeff2D_pow_mul_inv_neg`, and support
   bounds.
2. **Trail Probability (`eq. (64)`)**: edge assignments `partOfEdgeAssign`, independent product
   weights `assignProb`, edge-simplicity `CycleCandidate.IsEdgeSimple` (automatic for all
   base-simple, 4-cycle, and 6-cycle candidates), `trail_probability_eq_coeff2D`, modular range
   bounds, periodic congruence lift `trail_probability_mod_zero`, and the repeated-edge 8-walk
   counterexample `counterexample_theorem4_repeated_edge_walk`.
-/

public section

namespace Papers.arxiv_2305_00137

open scoped BigOperators
open PaperLib

/-! ### Section 1: Characteristic Polynomials over `ℝ` -/

section CharacteristicPoly

/-- Bivariate Laurent polynomials over `ℝ` in indeterminates `S` (`varX`) and `T` (`varY`). -/
abbrev BiLaurentReal : Type := LaurentPolynomial.BivariateLaurent ℝ

/-- Coefficient `[q]_{i,j}` of `S^i T^j` in a bivariate real Laurent polynomial `q`. -/
noncomputable def coeff2D (q : BiLaurentReal) (i j : ℤ) : ℝ :=
  (q.coeff j).coeff i

theorem coeff2D_def (q : BiLaurentReal) (i j : ℤ) :
    coeff2D q i j = (q.coeff j).coeff i := by rfl

@[simp]
theorem coeff2D_zero (i j : ℤ) : coeff2D 0 i j = 0 := by
  simp [coeff2D_def, AddMonoidAlgebra.coeff_zero]

@[simp]
theorem coeff2D_one (i j : ℤ) : coeff2D 1 i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  have h : (1 : BiLaurentReal) =
      LaurentPolynomial.C (LaurentPolynomial.C (1 : ℝ)) * LaurentPolynomial.monomial ℝ 0 0 := by
    simp
  rw [coeff2D_def, h, LaurentPolynomial.coeff_coeff_C_C_mul_monomial]
  by_cases hij : i = 0 ∧ j = 0
  · simp [hij]
  · have hji : ¬(0 = j ∧ 0 = i) := fun ⟨hj, hi⟩ ↦ hij ⟨hi.symm, hj.symm⟩
    simp [hij, hji]

@[simp]
theorem coeff2D_add (p q : BiLaurentReal) (i j : ℤ) :
    coeff2D (p + q) i j = coeff2D p i j + coeff2D q i j := by rfl

@[simp]
theorem coeff2D_sub (p q : BiLaurentReal) (i j : ℤ) :
    coeff2D (p - q) i j = coeff2D p i j - coeff2D q i j := by rfl

@[simp]
theorem coeff2D_neg (p : BiLaurentReal) (i j : ℤ) :
    coeff2D (-p) i j = -coeff2D p i j := by rfl

@[simp]
theorem coeff2D_C_C_mul (c : ℝ) (q : BiLaurentReal) (i j : ℤ) :
    coeff2D (LaurentPolynomial.C (LaurentPolynomial.C c) * q) i j = c * coeff2D q i j := by
  rw [← LaurentPolynomial.smul_eq_C_mul, coeff2D_def, coeff2D_def, AddMonoidAlgebra.coeff_smul]
  change (LaurentPolynomial.C c * q.coeff j).coeff i = c * (q.coeff j).coeff i
  rw [← LaurentPolynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul]
  rfl

@[simp]
theorem coeff2D_sum {ι : Type*} (s : Finset ι) (f : ι → BiLaurentReal) (i j : ℤ) :
    coeff2D (∑ a ∈ s, f a) i j = ∑ a ∈ s, coeff2D (f a) i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => simp [Finset.sum_insert has, ih]

theorem coeff2D_C_C_mul_monomial (s : ℝ) (l m i j : ℤ) :
    coeff2D (LaurentPolynomial.C (LaurentPolynomial.C s) * LaurentPolynomial.monomial ℝ l m) i j =
      if m = j ∧ l = i then s else 0 := by
  rw [coeff2D_def, LaurentPolynomial.coeff_coeff_C_C_mul_monomial]

@[simp]
theorem coeff2D_monomial (l m i j : ℤ) :
    coeff2D (LaurentPolynomial.monomial ℝ l m) i j = if m = j ∧ l = i then 1 else 0 := by
  rw [coeff2D_def, LaurentPolynomial.coeff_coeff_monomial]

theorem coeff2D_ext {p q : BiLaurentReal} (h : ∀ i j : ℤ, coeff2D p i j = coeff2D q i j) :
    p = q :=
  LaurentPolynomial.bivariate_ext h

/-- Coordinate inversion `f(S, T) ↦ f(S⁻¹, T⁻¹)` on `BiLaurentReal`. -/
noncomputable def biLaurentRealInv : BiLaurentReal →+* BiLaurentReal :=
  LaurentPolynomial.evalTwo
    ((LaurentPolynomial.C : LaurentPolynomial ℝ →+* BiLaurentReal).comp LaurentPolynomial.C)
    (LaurentPolynomial.varXUnit ℝ)⁻¹ (LaurentPolynomial.varYUnit ℝ)⁻¹

theorem biLaurentRealInv_def :
    biLaurentRealInv =
      LaurentPolynomial.evalTwo
        ((LaurentPolynomial.C : LaurentPolynomial ℝ →+* BiLaurentReal).comp LaurentPolynomial.C)
        (LaurentPolynomial.varXUnit ℝ)⁻¹ (LaurentPolynomial.varYUnit ℝ)⁻¹ := by rfl

@[simp]
theorem biLaurentRealInv_C_C (s : ℝ) :
    biLaurentRealInv (LaurentPolynomial.C (LaurentPolynomial.C s)) =
      LaurentPolynomial.C (LaurentPolynomial.C s) := by
  simp [biLaurentRealInv_def]

@[simp]
theorem biLaurentRealInv_monomial (i j : ℤ) :
    biLaurentRealInv (LaurentPolynomial.monomial ℝ i j) =
      LaurentPolynomial.monomial ℝ (-i) (-j) := by
  simp only [biLaurentRealInv_def, LaurentPolynomial.evalTwo_monomial, inv_zpow, ← zpow_neg,
    LaurentPolynomial.varXUnit_zpow_val, LaurentPolynomial.varYUnit_zpow_val,
    LaurentPolynomial.monomial_mul_monomial, add_zero, zero_add]

@[simp]
theorem biLaurentRealInv_invol (p : BiLaurentReal) :
    biLaurentRealInv (biLaurentRealInv p) = p := by
  induction p using LaurentPolynomial.bivariate_induction_on with
  | add p q hp hq => simp [hp, hq]
  | C_C_mul_monomial _ _ _ => simp

@[simp]
theorem coeff2D_biLaurentRealInv (p : BiLaurentReal) (i j : ℤ) :
    coeff2D (biLaurentRealInv p) i j = coeff2D p (-i) (-j) := by
  induction p using LaurentPolynomial.bivariate_induction_on with
  | add p q hp hq => simp [hp, hq]
  | C_C_mul_monomial a b s =>
    simp only [map_mul, biLaurentRealInv_C_C, biLaurentRealInv_monomial, coeff2D_C_C_mul_monomial]
    have hiff : (-b = j ∧ -a = i) ↔ (b = -j ∧ a = -i) := by omega
    simp [hiff]

/-- Multiplication convolution on `BiLaurentReal` when the left factor is supported on `S₁ × S₂`.
-/
theorem coeff2D_mul_of_support {p q : BiLaurentReal} {S₁ S₂ : Finset ℤ}
    (hp : ∀ i j : ℤ, coeff2D p i j ≠ 0 → i ∈ S₁ ∧ j ∈ S₂) (k l : ℤ) :
    coeff2D (p * q) k l = ∑ i ∈ S₁, ∑ j ∈ S₂, coeff2D p i j * coeff2D q (k - i) (l - j) := by
  have hp_eq : p = ∑ i ∈ S₁, ∑ j ∈ S₂,
      LaurentPolynomial.C (LaurentPolynomial.C (coeff2D p i j)) *
        LaurentPolynomial.monomial ℝ i j := by
    refine coeff2D_ext fun a b ↦ ?_
    rw [coeff2D_sum]
    by_cases hmem : a ∈ S₁ ∧ b ∈ S₂
    · rw [Finset.sum_eq_single a]
      · rw [coeff2D_sum, Finset.sum_eq_single b]
        · simp
        · intro j _ hjb; simp [hjb]
        · intro hm; exact absurd hmem.2 hm
      · intro i _ hia
        rw [coeff2D_sum]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [hia]
      · intro hm; exact absurd hmem.1 hm
    · have h0 : coeff2D p a b = 0 := by_contra fun hne ↦ hmem (hp a b hne)
      rw [h0]; symm
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [coeff2D_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [coeff2D_C_C_mul_monomial]
      split_ifs with heq
      · exact absurd ⟨heq.2 ▸ hi, heq.1 ▸ hj⟩ hmem
      · rfl
  have hmul : ∀ i j : ℤ, coeff2D (LaurentPolynomial.C (LaurentPolynomial.C (coeff2D p i j)) *
      (LaurentPolynomial.monomial ℝ i j * q)) k l = coeff2D p i j * coeff2D q (k - i) (l - j) :=
    fun i j ↦ by
      rw [coeff2D_C_C_mul]; congr 1
      induction q using LaurentPolynomial.bivariate_induction_on with
      | add q₁ q₂ h₁ h₂ => simp [mul_add, h₁, h₂]
      | C_C_mul_monomial a b t =>
        rw [← mul_assoc, mul_comm (LaurentPolynomial.monomial ℝ i j)
          (LaurentPolynomial.C (LaurentPolynomial.C t)), mul_assoc,
          LaurentPolynomial.monomial_mul_monomial, coeff2D_C_C_mul_monomial,
          coeff2D_C_C_mul_monomial]
        have hiff : (j + b = l ∧ i + a = k) ↔ (b = l - j ∧ a = k - i) := by omega
        by_cases h1 : j + b = l ∧ i + a = k
        · simp [hiff.mp h1]
        · simp [h1, mt hiff.mpr h1]
  conv_lhs => rw [hp_eq, Finset.sum_mul]
  simp_rw [Finset.sum_mul, coeff2D_sum, mul_assoc, hmul]

/-- Characteristic polynomial `f(S, T) = ∑_{i=0}^{m₁} ∑_{j=0}^{m₂} p_{i,j} S^i T^j`. -/
noncomputable def charPoly (m₁ m₂ : ℕ) (p : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) : BiLaurentReal :=
  ∑ x : Fin (m₁ + 1) × Fin (m₂ + 1),
    LaurentPolynomial.C (LaurentPolynomial.C (p x)) *
      LaurentPolynomial.monomial ℝ (x.1 : ℤ) (x.2 : ℤ)

theorem charPoly_def (m₁ m₂ : ℕ) (p : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) :
    charPoly m₁ m₂ p =
      ∑ x : Fin (m₁ + 1) × Fin (m₂ + 1),
        LaurentPolynomial.C (LaurentPolynomial.C (p x)) *
          LaurentPolynomial.monomial ℝ (x.1 : ℤ) (x.2 : ℤ) := by rfl

/-- Inverted characteristic polynomial `f̄(S, T) = f(S⁻¹, T⁻¹)`. -/
noncomputable def charPolyInv (m₁ m₂ : ℕ) (p : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) :
    BiLaurentReal :=
  biLaurentRealInv (charPoly m₁ m₂ p)

theorem charPolyInv_def (m₁ m₂ : ℕ) (p : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) :
    charPolyInv m₁ m₂ p = biLaurentRealInv (charPoly m₁ m₂ p) := by rfl

@[simp]
theorem biLaurentRealInv_charPoly (m₁ m₂ : ℕ) (p : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) :
    biLaurentRealInv (charPoly m₁ m₂ p) = charPolyInv m₁ m₂ p := by rfl

@[simp]
theorem biLaurentRealInv_charPolyInv (m₁ m₂ : ℕ) (p : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) :
    biLaurentRealInv (charPolyInv m₁ m₂ p) = charPoly m₁ m₂ p := by
  rw [charPolyInv_def, biLaurentRealInv_invol]

theorem charPolyInv_eq_sum (m₁ m₂ : ℕ) (p : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) :
    charPolyInv m₁ m₂ p =
      ∑ x : Fin (m₁ + 1) × Fin (m₂ + 1),
        LaurentPolynomial.C (LaurentPolynomial.C (p x)) *
          LaurentPolynomial.monomial ℝ (-(x.1 : ℤ)) (-(x.2 : ℤ)) := by
  simp [charPolyInv_def, charPoly_def, map_sum]

@[simp]
theorem coeff2D_charPoly (m₁ m₂ : ℕ) (p : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) (i j : ℤ) :
    coeff2D (charPoly m₁ m₂ p) i j =
      if h : (0 ≤ i ∧ i ≤ m₁) ∧ (0 ≤ j ∧ j ≤ m₂) then
        p (⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩)
      else 0 := by
  rw [charPoly_def, coeff2D_sum]
  split_ifs with h
  · let x₀ : Fin (m₁ + 1) × Fin (m₂ + 1) := (⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩)
    have hx₀1 : ((x₀.1 : ℕ) : ℤ) = i := by simp [x₀]; omega
    have hx₀2 : ((x₀.2 : ℕ) : ℤ) = j := by simp [x₀]; omega
    rw [Finset.sum_eq_single x₀]
    · simp [hx₀1, hx₀2]; rfl
    · intro x _ hx
      rw [coeff2D_C_C_mul_monomial]
      have hne : ¬((x.2 : ℤ) = j ∧ (x.1 : ℤ) = i) := fun ⟨h2, h1⟩ ↦
        hx (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ x₀) hm
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [coeff2D_C_C_mul_monomial]
    exact ite_eq_right_iff.mpr fun ⟨h2, h1⟩ ↦ absurd (by omega) h

@[simp]
theorem coeff2D_charPolyInv (m₁ m₂ : ℕ) (p : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) (i j : ℤ) :
    coeff2D (charPolyInv m₁ m₂ p) i j = coeff2D (charPoly m₁ m₂ p) (-i) (-j) := by
  rw [charPolyInv_def, coeff2D_biLaurentRealInv]

theorem charPoly_mul_charPolyInv (m₁ m₂ : ℕ) (p : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) :
    charPoly m₁ m₂ p * charPolyInv m₁ m₂ p =
      ∑ x : Fin (m₁ + 1) × Fin (m₂ + 1), ∑ y : Fin (m₁ + 1) × Fin (m₂ + 1),
        LaurentPolynomial.C (LaurentPolynomial.C (p x * p y)) *
          LaurentPolynomial.monomial ℝ ((x.1 : ℤ) - (y.1 : ℤ)) ((x.2 : ℤ) - (y.2 : ℤ)) := by
  rw [charPoly_def, charPolyInv_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [mul_mul_mul_comm, ← map_mul, ← map_mul, LaurentPolynomial.monomial_mul_monomial,
    sub_eq_add_neg, sub_eq_add_neg]

private theorem prod_C_C_mul_monomial {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (dx dy : ι → ℤ) :
    (∏ k ∈ s,
      LaurentPolynomial.C (LaurentPolynomial.C (c k)) *
        LaurentPolynomial.monomial ℝ (dx k) (dy k)) =
      LaurentPolynomial.C (LaurentPolynomial.C (∏ k ∈ s, c k)) *
        LaurentPolynomial.monomial ℝ (∑ k ∈ s, dx k) (∑ k ∈ s, dy k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, ih, Finset.prod_insert has, Finset.sum_insert has,
      Finset.sum_insert has, mul_mul_mul_comm, ← map_mul, ← map_mul,
      LaurentPolynomial.monomial_mul_monomial]

private theorem charPoly_mul_charPolyInv_pow (m₁ m₂ g : ℕ)
    (p : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) :
    (charPoly m₁ m₂ p * charPolyInv m₁ m₂ p) ^ g =
      ∑ x : Fin g → Fin (m₁ + 1) × Fin (m₂ + 1),
      ∑ y : Fin g → Fin (m₁ + 1) × Fin (m₂ + 1),
        LaurentPolynomial.C (LaurentPolynomial.C (∏ k : Fin g, p (x k) * p (y k))) *
          LaurentPolynomial.monomial ℝ
            (∑ k : Fin g, (((x k).1 : ℤ) - ((y k).1 : ℤ)))
            (∑ k : Fin g, (((x k).2 : ℤ) - ((y k).2 : ℤ))) := by
  rw [charPoly_mul_charPolyInv]
  let I := Fin (m₁ + 1) × Fin (m₂ + 1)
  let term : I × I → BiLaurentReal := fun z ↦
    LaurentPolynomial.C (LaurentPolynomial.C (p z.1 * p z.2)) *
      LaurentPolynomial.monomial ℝ ((z.1.1 : ℤ) - (z.2.1 : ℤ)) ((z.1.2 : ℤ) - (z.2.2 : ℤ))
  have hsum : (∑ x : I, ∑ y : I,
      LaurentPolynomial.C (LaurentPolynomial.C (p x * p y)) *
        LaurentPolynomial.monomial ℝ ((x.1 : ℤ) - (y.1 : ℤ)) ((x.2 : ℤ) - (y.2 : ℤ))) =
      ∑ z : I × I, term z := (Fintype.sum_prod_type term).symm
  have hpow : (∑ z : I × I, term z) ^ g = ∏ _k : Fin g, ∑ z : I × I, term z := by simp
  rw [hsum, hpow, Fintype.prod_sum (fun (_ : Fin g) (z : I × I) ↦ term z)]
  let efun : (Fin g → I × I) ≃ (Fin g → I) × (Fin g → I) :=
    { toFun := fun f ↦ (fun k ↦ (f k).1, fun k ↦ (f k).2)
      invFun := fun xy k ↦ (xy.1 k, xy.2 k)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let rhs : ((Fin g → I) × (Fin g → I)) → BiLaurentReal := fun xy ↦
    LaurentPolynomial.C (LaurentPolynomial.C (∏ k : Fin g, p (xy.1 k) * p (xy.2 k))) *
      LaurentPolynomial.monomial ℝ
        (∑ k : Fin g, (((xy.1 k).1 : ℤ) - ((xy.2 k).1 : ℤ)))
        (∑ k : Fin g, (((xy.1 k).2 : ℤ) - ((xy.2 k).2 : ℤ)))
  have hterm_eq : ∀ z : Fin g → I × I, (∏ i : Fin g, term (z i)) = rhs (efun z) := fun z ↦ by
    simpa [term, rhs, efun] using prod_C_C_mul_monomial Finset.univ
      (fun k ↦ p (z k).1 * p (z k).2)
      (fun k ↦ ((z k).1.1 : ℤ) - ((z k).2.1 : ℤ))
      (fun k ↦ ((z k).1.2 : ℤ) - ((z k).2.2 : ℤ))
  rw [Fintype.sum_equiv efun _ rhs hterm_eq]
  exact Fintype.sum_prod_type rhs

/-- **Convolution formula**: `[ (f f̄)^g ]_{i,j}` sums `∏_k p(x_k) p(y_k)` over all `g`-tuples
`x, y : Fin g → Fin (m₁ + 1) × Fin (m₂ + 1)` with `∑ (x_k - y_k) = (i, j)`. -/
theorem coeff2D_pow_mul_inv (m₁ m₂ g : ℕ) (p : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) (i j : ℤ) :
    coeff2D ((charPoly m₁ m₂ p * charPolyInv m₁ m₂ p) ^ g) i j =
      ∑ x : Fin g → Fin (m₁ + 1) × Fin (m₂ + 1),
      ∑ y : Fin g → Fin (m₁ + 1) × Fin (m₂ + 1),
        if (∑ k : Fin g, (((x k).1 : ℤ) - ((y k).1 : ℤ))) = i ∧
            (∑ k : Fin g, (((x k).2 : ℤ) - ((y k).2 : ℤ))) = j then
          ∏ k : Fin g, p (x k) * p (y k)
        else 0 := by
  rw [charPoly_mul_charPolyInv_pow, coeff2D_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [coeff2D_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [coeff2D_C_C_mul_monomial, and_comm]

theorem biLaurentRealInv_mul_charPolyInv_pow (m₁ m₂ g : ℕ)
    (p : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) :
    biLaurentRealInv ((charPoly m₁ m₂ p * charPolyInv m₁ m₂ p) ^ g) =
      (charPoly m₁ m₂ p * charPolyInv m₁ m₂ p) ^ g := by
  simp only [map_pow, map_mul, biLaurentRealInv_charPoly, biLaurentRealInv_charPolyInv, mul_comm]

/-- Symmetry of `(f f̄)^g`: `[ (f f̄)^g ]_{-i,-j} = [ (f f̄)^g ]_{i,j}`. -/
theorem coeff2D_pow_mul_inv_neg (m₁ m₂ g : ℕ) (p : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) (i j : ℤ) :
    coeff2D ((charPoly m₁ m₂ p * charPolyInv m₁ m₂ p) ^ g) (-i) (-j) =
      coeff2D ((charPoly m₁ m₂ p * charPolyInv m₁ m₂ p) ^ g) i j := by
  rw [← coeff2D_biLaurentRealInv, biLaurentRealInv_mul_charPolyInv_pow]

/-- Support bound for `(f f̄)^g`: `[ (f f̄)^g ]_{i,j} = 0` whenever `|i| > g * m₁` or
`|j| > g * m₂`. -/
theorem coeff2D_pow_mul_inv_eq_zero_of_out (m₁ m₂ g : ℕ)
    (p : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) {i j : ℤ}
    (h : ¬(-(g * m₁ : ℤ) ≤ i ∧ i ≤ (g * m₁ : ℤ)) ∨
        ¬(-(g * m₂ : ℤ) ≤ j ∧ j ≤ (g * m₂ : ℤ))) :
    coeff2D ((charPoly m₁ m₂ p * charPolyInv m₁ m₂ p) ^ g) i j = 0 := by
  rw [coeff2D_pow_mul_inv]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  refine ite_eq_right_iff.mpr fun ⟨hi, hj⟩ ↦ False.elim ?_
  have h1 : ∀ k : Fin g, -(m₁ : ℤ) ≤ ((x k).1 : ℤ) - ((y k).1 : ℤ) ∧
      ((x k).1 : ℤ) - ((y k).1 : ℤ) ≤ m₁ := fun k ↦ by omega
  have h2 : ∀ k : Fin g, -(m₂ : ℤ) ≤ ((x k).2 : ℤ) - ((y k).2 : ℤ) ∧
      ((x k).2 : ℤ) - ((y k).2 : ℤ) ≤ m₂ := fun k ↦ by omega
  have hs1l : ∑ _k : Fin g, -(m₁ : ℤ) ≤ i :=
    hi ▸ Finset.sum_le_sum fun k _ ↦ (h1 k).1
  have hs1u : i ≤ ∑ _k : Fin g, (m₁ : ℤ) :=
    hi ▸ Finset.sum_le_sum fun k _ ↦ (h1 k).2
  have hs2l : ∑ _k : Fin g, -(m₂ : ℤ) ≤ j :=
    hj ▸ Finset.sum_le_sum fun k _ ↦ (h2 k).1
  have hs2u : j ≤ ∑ _k : Fin g, (m₂ : ℤ) :=
    hj ▸ Finset.sum_le_sum fun k _ ↦ (h2 k).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_neg] at hs1l hs1u hs2l hs2u
  omega

end CharacteristicPoly

/-! ### Section 2: Trail Probability (`eq. (64)`) and Repeated-Edge Counterexample -/

section TrailProbability

/-- Set of nonzero entries (Tanner graph edges) of a binary base matrix `B`. -/
abbrev BaseEdge {r n : ℕ} (B : Matrix (Fin r) (Fin n) (ZMod 2)) : Type :=
  {e : Fin r × Fin n // B e.1 e.2 = 1}

/-- Extend an assignment `P : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1)` by `(0, 0)` on zero
entries of `B` to form a full partitioning matrix. -/
def partOfEdgeAssign {r n m₁ m₂ : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (P : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1)) :
    Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)) :=
  Matrix.of fun i j ↦ if h : B i j = 1 then P ⟨(i, j), h⟩ else (0, 0)

theorem partOfEdgeAssign_def {r n m₁ m₂ : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (P : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1)) :
    partOfEdgeAssign P =
      Matrix.of fun i j ↦ if h : B i j = 1 then P ⟨(i, j), h⟩ else (0, 0) := by rfl

@[simp]
theorem partOfEdgeAssign_apply_edge {r n m₁ m₂ : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (P : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1)) (e : BaseEdge B) :
    partOfEdgeAssign P e.1.1 e.1.2 = P e := by
  simp [partOfEdgeAssign_def, e.2]

/-- Independent product probability weight of a partitioning assignment `P : BaseEdge B → ...`. -/
def assignProb {r n m₁ m₂ : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (p : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ)
    (P : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1)) : ℝ :=
  ∏ e : BaseEdge B, p (P e)

theorem assignProb_def {r n m₁ m₂ : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (p : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ)
    (P : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1)) :
    assignProb p P = ∏ e : BaseEdge B, p (P e) := by rfl

private theorem sum_pi_prod_eq_pow {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (w : β → ℝ) : (∑ f : α → β, ∏ a : α, w (f a)) = (∑ b : β, w b) ^ Fintype.card α := by
  rw [← Fintype.prod_sum (fun (_ : α) b ↦ w b)]
  simp

/-- The product weights `assignProb p P` sum to `(∑ x, p x) ^ |BaseEdge B|` (and to `1` when
`∑ x, p x = 1`). -/
theorem sum_assignProb {r n m₁ m₂ : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (p : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) :
    (∑ P : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1), assignProb p P) =
      (∑ x, p x) ^ Fintype.card (BaseEdge B) :=
  sum_pi_prod_eq_pow p

private theorem altSumInt_eq_sum {r n g m : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B g) (P : Matrix (Fin r) (Fin n) (Fin (m + 1))) :
    C.altSumInt P = ∑ k : Fin g,
      (((P (C.rows k) (C.cols k) : ℕ) : ℤ) -
        ((P (C.rows k) (C.cols (C.nextIdx k)) : ℕ) : ℤ)) := rfl

private theorem nextIdx_eq_mod {r n g : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B g) (k : Fin g) :
    C.nextIdx k = ⟨(k.val + 1) % g, Nat.mod_lt _ (by have := C.hg; omega)⟩ := rfl

/-- 2D integer alternating sum of a `CycleCandidate` with respect to partitioning matrix `P`. -/
def CycleCandidate.altSum2DInt {r n g m₁ m₂ : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B g) (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1))) :
    ℤ × ℤ :=
  (C.altSumInt (P.map Prod.fst), C.altSumInt (P.map Prod.snd))

theorem CycleCandidate.altSum2DInt_def {r n g m₁ m₂ : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B g) (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1))) :
    C.altSum2DInt P = (C.altSumInt (P.map Prod.fst), C.altSumInt (P.map Prod.snd)) := by rfl

@[simp]
theorem CycleCandidate.altSum2DMod_eq_cast {r n g m₁ m₂ : ℕ}
    {B : Matrix (Fin r) (Fin n) (ZMod 2)} (L₁ L₂ : ℕ) (C : CycleCandidate B g)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1))) :
    C.altSum2DMod L₁ L₂ P =
      (((C.altSum2DInt P).1 : ZMod L₁), ((C.altSum2DInt P).2 : ZMod L₂)) := by rfl

/-- The `2 * g` oriented edges traversed by `C`, indexed by `Fin g ⊕ Fin g` (`inl` for
positive-sign edges `(rows k, cols k)` and `inr` for negative-sign edges `(rows k, cols
(nextIdx k))`). -/
def CycleCandidate.edgeList {r n g : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B g) : Fin g ⊕ Fin g → BaseEdge B
  | Sum.inl k => ⟨(C.rows k, C.cols k), C.edge_left k⟩
  | Sum.inr k => ⟨(C.rows k, C.cols (C.nextIdx k)), C.edge_right_next k⟩

/-- A `CycleCandidate` is edge-simple if its `2 * g` traversed Tanner graph edges are pairwise
distinct. -/
def CycleCandidate.IsEdgeSimple {r n g : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B g) : Prop :=
  Function.Injective C.edgeList

theorem CycleCandidate.isEdgeSimple_def {r n g : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B g) : C.IsEdgeSimple ↔ Function.Injective C.edgeList := by rfl

@[simp]
theorem CycleCandidate.edgeList_inl {r n g : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B g) (k : Fin g) :
    C.edgeList (Sum.inl k) = ⟨(C.rows k, C.cols k), C.edge_left k⟩ := by rfl

@[simp]
theorem CycleCandidate.edgeList_inr {r n g : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B g) (k : Fin g) :
    C.edgeList (Sum.inr k) = ⟨(C.rows k, C.cols (C.nextIdx k)), C.edge_right_next k⟩ := by rfl

/-- Every base-simple cycle candidate is edge-simple. -/
theorem CycleCandidate.IsBaseSimple.isEdgeSimple {r n g : ℕ}
    {B : Matrix (Fin r) (Fin n) (ZMod 2)} {C : CycleCandidate B g}
    (h : C.IsBaseSimple) : C.IsEdgeSimple := by
  rintro (a | a) (b | b) hab
  · exact congrArg Sum.inl (h.2 (congrArg (fun e ↦ e.1.1) hab))
  · have hrow : C.rows a = C.rows b := congrArg (fun e ↦ e.1.1) hab
    have r_eq : a = b := h.2 hrow
    subst r_eq
    have hcol : C.cols a = C.cols (C.nextIdx a) := congrArg (fun e ↦ e.1.2) hab
    exact absurd hcol (C.cols_ne_next a)
  · have hrow : C.rows a = C.rows b := congrArg (fun e ↦ e.1.1) hab
    have r_eq : a = b := h.2 hrow
    subst r_eq
    have hcol : C.cols (C.nextIdx a) = C.cols a := congrArg (fun e ↦ e.1.2) hab
    exact absurd hcol.symm (C.cols_ne_next a)
  · exact congrArg Sum.inr (h.2 (congrArg (fun e ↦ e.1.1) hab))

/-- Every 4-cycle candidate (`g = 2`) is automatically base-simple and hence edge-simple. -/
theorem CycleCandidate.isEdgeSimple_of_two {r n : ℕ}
    {B : Matrix (Fin r) (Fin n) (ZMod 2)} (C : CycleCandidate B 2) : C.IsEdgeSimple := by
  refine CycleCandidate.IsBaseSimple.isEdgeSimple ⟨?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab (C.cols_ne_next 0)
    · exact absurd hab.symm (C.cols_ne_next 0)
    · rfl
  · intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab (C.rows_ne_next 0)
    · exact absurd hab.symm (C.rows_ne_next 0)
    · rfl

/-- Every 6-cycle candidate (`g = 3`) is automatically base-simple and hence edge-simple. -/
theorem CycleCandidate.isEdgeSimple_of_three {r n : ℕ}
    {B : Matrix (Fin r) (Fin n) (ZMod 2)} (C : CycleCandidate B 3) : C.IsEdgeSimple := by
  refine CycleCandidate.IsBaseSimple.isEdgeSimple ⟨?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab (C.cols_ne_next 0)
    · exact absurd hab.symm (C.cols_ne_next 2)
    · exact absurd hab.symm (C.cols_ne_next 0)
    · rfl
    · exact absurd hab (C.cols_ne_next 1)
    · exact absurd hab (C.cols_ne_next 2)
    · exact absurd hab.symm (C.cols_ne_next 1)
    · rfl
  · intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab (C.rows_ne_next 0)
    · exact absurd hab.symm (C.rows_ne_next 2)
    · exact absurd hab.symm (C.rows_ne_next 0)
    · rfl
    · exact absurd hab (C.rows_ne_next 1)
    · exact absurd hab (C.rows_ne_next 2)
    · exact absurd hab.symm (C.rows_ne_next 1)
    · rfl

/-- **Trail Probability Theorem (eq. (64))**: when `C` is edge-simple and `∑ x, p x = 1`, the
probability that a random partitioning assignment gives `C` alternating sum `(i, j)` equals
`[(f(S, T) f(S⁻¹, T⁻¹))^g]_{i,j}`. -/
theorem trail_probability_eq_coeff2D {r n g m₁ m₂ : ℕ}
    {B : Matrix (Fin r) (Fin n) (ZMod 2)} (C : CycleCandidate B g) (hsimple : C.IsEdgeSimple)
    (p : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) (hp : ∑ x, p x = 1) (i j : ℤ) :
    (∑ P : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
        if C.altSum2DInt (partOfEdgeAssign P) = (i, j) then assignProb p P else 0) =
      coeff2D ((charPoly m₁ m₂ p * charPolyInv m₁ m₂ p) ^ g) i j := by
  classical
  let I := Fin (m₁ + 1) × Fin (m₂ + 1)
  let R := Set.range C.edgeList
  let e1 : (Fin g ⊕ Fin g) ≃ R := Equiv.ofInjective C.edgeList hsimple
  let e2 : R ⊕ {e : BaseEdge B // e ∉ R} ≃ BaseEdge B := Equiv.Set.sumCompl R
  let eBase : (Fin g ⊕ Fin g) ⊕ {e : BaseEdge B // e ∉ R} ≃ BaseEdge B :=
    (e1.sumCongr (Equiv.refl _)).trans e2
  let eAssign : (((Fin g → I) × (Fin g → I)) × ({e : BaseEdge B // e ∉ R} → I)) ≃
      (BaseEdge B → I) :=
    ((Equiv.sumArrowEquivProdArrow _ _ I).symm.prodCongr (Equiv.refl _)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ I).symm.trans (Equiv.piCongrLeft (fun _ ↦ I) eBase))
  have hAlt : ∀ xyQ : ((Fin g → I) × (Fin g → I)) × ({e : BaseEdge B // e ∉ R} → I),
      C.altSum2DInt (partOfEdgeAssign (eAssign xyQ)) =
        (∑ k : Fin g, (((xyQ.1.1 k).1 : ℤ) - ((xyQ.1.2 k).1 : ℤ)),
         ∑ k : Fin g, (((xyQ.1.1 k).2 : ℤ) - ((xyQ.1.2 k).2 : ℤ))) := by
    rintro ⟨⟨x, y⟩, Q⟩
    have hL : ∀ k : Fin g, eAssign ((x, y), Q) (C.edgeList (Sum.inl k)) = x k := fun k ↦ by
      have harg : C.edgeList (Sum.inl k) = eBase (Sum.inl (Sum.inl k)) := rfl
      rw [harg]
      dsimp [eAssign]
      rw [Equiv.piCongrLeft_apply_apply]
      rfl
    have hR : ∀ k : Fin g, eAssign ((x, y), Q) (C.edgeList (Sum.inr k)) = y k := fun k ↦ by
      have harg : C.edgeList (Sum.inr k) = eBase (Sum.inl (Sum.inr k)) := rfl
      rw [harg]
      dsimp [eAssign]
      rw [Equiv.piCongrLeft_apply_apply]
      rfl
    ext <;> simp only [CycleCandidate.altSum2DInt_def, altSumInt_eq_sum, Matrix.map_apply]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : partOfEdgeAssign (eAssign ((x, y), Q)) (C.rows k) (C.cols k) = x k := by
        simpa [CycleCandidate.edgeList] using
          (partOfEdgeAssign_apply_edge (eAssign ((x, y), Q)) (C.edgeList (Sum.inl k))).trans
            (hL k)
      have h2 : partOfEdgeAssign (eAssign ((x, y), Q)) (C.rows k) (C.cols (C.nextIdx k)) =
          y k := by
        simpa [CycleCandidate.edgeList] using
          (partOfEdgeAssign_apply_edge (eAssign ((x, y), Q)) (C.edgeList (Sum.inr k))).trans
            (hR k)
      rw [h1, h2]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : partOfEdgeAssign (eAssign ((x, y), Q)) (C.rows k) (C.cols k) = x k := by
        simpa [CycleCandidate.edgeList] using
          (partOfEdgeAssign_apply_edge (eAssign ((x, y), Q)) (C.edgeList (Sum.inl k))).trans
            (hL k)
      have h2 : partOfEdgeAssign (eAssign ((x, y), Q)) (C.rows k) (C.cols (C.nextIdx k)) =
          y k := by
        simpa [CycleCandidate.edgeList] using
          (partOfEdgeAssign_apply_edge (eAssign ((x, y), Q)) (C.edgeList (Sum.inr k))).trans
            (hR k)
      rw [h1, h2]
  have hProb : ∀ xyQ : ((Fin g → I) × (Fin g → I)) × ({e : BaseEdge B // e ∉ R} → I),
      assignProb p (eAssign xyQ) =
        (∏ k : Fin g, p (xyQ.1.1 k) * p (xyQ.1.2 k)) *
          (∏ e : {e : BaseEdge B // e ∉ R}, p (xyQ.2 e)) := by
    rintro ⟨⟨x, y⟩, Q⟩
    dsimp [assignProb]
    rw [← Fintype.prod_equiv eBase (fun z ↦ p (eAssign ((x, y), Q) (eBase z)))
      (fun e ↦ p (eAssign ((x, y), Q) e)) (fun _ ↦ rfl)]
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    congr 1
    · rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      congr 1
      · dsimp [eAssign]; rw [Equiv.piCongrLeft_apply_apply]; rfl
      · dsimp [eAssign]; rw [Equiv.piCongrLeft_apply_apply]; rfl
    · refine Finset.prod_congr rfl fun e _ ↦ ?_
      dsimp [eAssign]; rw [Equiv.piCongrLeft_apply_apply]; rfl
  rw [← Fintype.sum_equiv eAssign
    (fun xyQ ↦ if C.altSum2DInt (partOfEdgeAssign (eAssign xyQ)) = (i, j) then
      assignProb p (eAssign xyQ) else 0)
    (fun P ↦ if C.altSum2DInt (partOfEdgeAssign P) = (i, j) then assignProb p P else 0)
    (fun _ ↦ rfl)]
  simp_rw [hAlt, hProb, Prod.mk.injEq]
  rw [Fintype.sum_prod_type]
  have hfactor : ∀ (xy : (Fin g → I) × (Fin g → I)),
      (∑ Q : {e : BaseEdge B // e ∉ R} → I,
        if (∑ k : Fin g, (((xy.1 k).1 : ℤ) - ((xy.2 k).1 : ℤ))) = i ∧
            (∑ k : Fin g, (((xy.1 k).2 : ℤ) - ((xy.2 k).2 : ℤ))) = j then
          (∏ k : Fin g, p (xy.1 k) * p (xy.2 k)) * (∏ e, p (Q e))
        else 0) =
      (if (∑ k : Fin g, (((xy.1 k).1 : ℤ) - ((xy.2 k).1 : ℤ))) = i ∧
          (∑ k : Fin g, (((xy.1 k).2 : ℤ) - ((xy.2 k).2 : ℤ))) = j then
        ∏ k : Fin g, p (xy.1 k) * p (xy.2 k)
      else 0) * (∑ Q : {e : BaseEdge B // e ∉ R} → I, ∏ e, p (Q e)) := fun xy ↦ by
    split_ifs <;> simp [Finset.mul_sum]
  have hsum_xy : ∀ xy : (Fin g → I) × (Fin g → I),
      (∑ Q : {e : BaseEdge B // e ∉ R} → I,
        if (∑ k : Fin g, (((xy.1 k).1 : ℤ) - ((xy.2 k).1 : ℤ))) = i ∧
            (∑ k : Fin g, (((xy.1 k).2 : ℤ) - ((xy.2 k).2 : ℤ))) = j then
          (∏ k : Fin g, p (xy.1 k) * p (xy.2 k)) * (∏ e, p (Q e))
        else 0) =
      if (∑ k : Fin g, (((xy.1 k).1 : ℤ) - ((xy.2 k).1 : ℤ))) = i ∧
          (∑ k : Fin g, (((xy.1 k).2 : ℤ) - ((xy.2 k).2 : ℤ))) = j then
        ∏ k : Fin g, p (xy.1 k) * p (xy.2 k)
      else 0 := fun xy ↦ by
    rw [hfactor xy, sum_pi_prod_eq_pow p, hp, one_pow, mul_one]
  rw [Finset.sum_congr rfl fun xy _ ↦ hsum_xy xy]
  rw [Fintype.sum_prod_type, ← coeff2D_pow_mul_inv]

/-- Range bound for integer alternating sums along a `CycleCandidate`. -/
theorem CycleCandidate.abs_altSumInt_le {r n g m : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B g) (P : Matrix (Fin r) (Fin n) (Fin (m + 1))) :
    |C.altSumInt P| ≤ (g : ℤ) * m := by
  have hterm : ∀ k : Fin g,
      |((P (C.rows k) (C.cols k) : ℕ) : ℤ) -
        ((P (C.rows k) (C.cols (C.nextIdx k)) : ℕ) : ℤ)| ≤ (m : ℤ) := fun k ↦ by
    have h1 := (P (C.rows k) (C.cols k)).isLt
    have h2 := (P (C.rows k) (C.cols (C.nextIdx k))).isLt
    rw [abs_le]; constructor <;> omega
  calc |C.altSumInt P|
      ≤ ∑ k : Fin g, |((P (C.rows k) (C.cols k) : ℕ) : ℤ) -
          ((P (C.rows k) (C.cols (C.nextIdx k)) : ℕ) : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin g, (m : ℤ) := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (g : ℤ) * m := by simp

theorem CycleCandidate.abs_altSum2DInt_le {r n g m₁ m₂ : ℕ}
    {B : Matrix (Fin r) (Fin n) (ZMod 2)} (C : CycleCandidate B g)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1))) :
    |(C.altSum2DInt P).1| ≤ (g : ℤ) * m₁ ∧ |(C.altSum2DInt P).2| ≤ (g : ℤ) * m₂ :=
  ⟨C.abs_altSumInt_le (P.map Prod.fst), C.abs_altSumInt_le (P.map Prod.snd)⟩

theorem CycleCandidate.abs_altSum2DInt_le_four {r n g m₁ m₂ : ℕ}
    {B : Matrix (Fin r) (Fin n) (ZMod 2)} (C : CycleCandidate B g) (hg : g ≤ 4)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1))) :
    |(C.altSum2DInt P).1| ≤ 4 * (m₁ : ℤ) ∧ |(C.altSum2DInt P).2| ≤ 4 * (m₂ : ℤ) := by
  have h := C.abs_altSum2DInt_le P
  constructor <;> nlinarith [show (g : ℤ) ≤ 4 by omega, show (0 : ℤ) ≤ m₁ by omega,
    show (0 : ℤ) ≤ m₂ by omega]

theorem zmod_cast_eq_zero_iff_of_abs_lt {L : ℕ} {k : ℤ} (hk : |k| < L) :
    (k : ZMod L) = 0 ↔ k = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, by rintro rfl; exact dvd_zero _⟩
  rw [abs_lt] at hk
  have hq0 : q = 0 := by
    by_contra hq0
    rcases lt_or_gt_of_ne hq0 with hneg | hpos
    · have : q ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ q := by omega
      nlinarith
  rw [hq0, mul_zero] at hq
  exact hq

theorem CycleCandidate.altSum2DMod_eq_zero_iff_int {r n g m₁ m₂ L₁ L₂ : ℕ}
    {B : Matrix (Fin r) (Fin n) (ZMod 2)} (C : CycleCandidate B g)
    (hL₁ : g * m₁ < L₁) (hL₂ : g * m₂ < L₂)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1))) :
    C.altSum2DMod L₁ L₂ P = (0, 0) ↔ C.altSum2DInt P = (0, 0) := by
  have h := C.abs_altSum2DInt_le P
  simp only [CycleCandidate.altSum2DMod_eq_cast, Prod.mk.injEq]
  rw [zmod_cast_eq_zero_iff_of_abs_lt (by omega), zmod_cast_eq_zero_iff_of_abs_lt (by omega)]
  exact ⟨fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2, fun h0 ↦ ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩⟩

/-- Periodic modular lift probability: for arbitrary coupling lengths `(L₁, L₂)`, the probability
that `C.altSum2DMod L₁ L₂ = (0, 0)` sums `coeff2D ((f f̄)^g) k₁ k₂` over integer multiples of
`(L₁, L₂)` in `[-g*m₁, g*m₁] × [-g*m₂, g*m₂]`. -/
theorem trail_probability_mod_zero {r n g m₁ m₂ L₁ L₂ : ℕ}
    {B : Matrix (Fin r) (Fin n) (ZMod 2)} (C : CycleCandidate B g) (hsimple : C.IsEdgeSimple)
    (p : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) (hp : ∑ x, p x = 1) :
    (∑ P : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
        if C.altSum2DMod L₁ L₂ (partOfEdgeAssign P) = (0, 0) then assignProb p P else 0) =
      ∑ k₁ ∈ Finset.Icc (-(g * m₁ : ℤ)) (g * m₁),
      ∑ k₂ ∈ Finset.Icc (-(g * m₂ : ℤ)) (g * m₂),
        if (k₁ : ZMod L₁) = 0 ∧ (k₂ : ZMod L₂) = 0 then
          coeff2D ((charPoly m₁ m₂ p * charPolyInv m₁ m₂ p) ^ g) k₁ k₂
        else 0 := by
  have hsplit : ∀ P : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
      (if C.altSum2DMod L₁ L₂ (partOfEdgeAssign P) = (0, 0) then assignProb p P else 0) =
        ∑ k₁ ∈ Finset.Icc (-(g * m₁ : ℤ)) (g * m₁),
        ∑ k₂ ∈ Finset.Icc (-(g * m₂ : ℤ)) (g * m₂),
          if (k₁ : ZMod L₁) = 0 ∧ (k₂ : ZMod L₂) = 0 then
            (if C.altSum2DInt (partOfEdgeAssign P) = (k₁, k₂) then assignProb p P else 0)
          else 0 := fun P ↦ by
    have hb := C.abs_altSum2DInt_le (partOfEdgeAssign P)
    have hmem₁ : (C.altSum2DInt (partOfEdgeAssign P)).1 ∈ Finset.Icc (-(g * m₁ : ℤ)) (g * m₁) :=
      Finset.mem_Icc.mpr (abs_le.mp hb.1)
    have hmem₂ : (C.altSum2DInt (partOfEdgeAssign P)).2 ∈ Finset.Icc (-(g * m₂ : ℤ)) (g * m₂) :=
      Finset.mem_Icc.mpr (abs_le.mp hb.2)
    symm
    rw [Finset.sum_eq_single (C.altSum2DInt (partOfEdgeAssign P)).1]
    · rw [Finset.sum_eq_single (C.altSum2DInt (partOfEdgeAssign P)).2]
      · simp [Prod.ext_iff]
      · intro k₂ _ hk₂; split_ifs with h1 h2
        · exact absurd (congrArg Prod.snd h2).symm hk₂
        · rfl
        · rfl
      · intro hm; exact absurd hmem₂ hm
    · intro k₁ _ hk₁
      refine Finset.sum_eq_zero fun k₂ _ ↦ ?_
      split_ifs with h1 h2
      · exact absurd (congrArg Prod.fst h2).symm hk₁
      · rfl
      · rfl
    · intro hm; exact absurd hmem₁ hm
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  split_ifs with h
  · exact trail_probability_eq_coeff2D C hsimple p hp k₁ k₂
  · simp

/-- Twice-traversed 4-cycle in `1_{2×2}`: a non-edge-simple `CycleCandidate` of length 8
(`g = 4`). -/
def twiceC4TrailCandidate : CycleCandidate ex12aBase 4 where
  hg := by omega
  cols := ![0, 1, 0, 1]
  rows := ![0, 1, 0, 1]
  cols_ne_next := by decide
  rows_ne_next := by decide
  edge_left := by decide
  edge_right := by decide

/-- **Counterexample to Theorem 4 without edge-simplicity**: on `twiceC4TrailCandidate` (`1_{2×2}`,
`m₁ = 1, m₂ = 0`, uniform weights `p = 1/2`), `twiceC4TrailCandidate` is not edge-simple and its
actual probability of `altSum2DInt = (0, 0)` is `3 / 8`, whereas `[(f f̄)^4]_{0,0} = 35 / 128`. -/
theorem counterexample_theorem4_repeated_edge_walk :
    let p : Fin 2 × Fin 1 → ℝ := fun _ ↦ 1 / 2
    ¬ twiceC4TrailCandidate.IsEdgeSimple ∧
      (∑ P : BaseEdge ex12aBase → Fin 2 × Fin 1,
        if twiceC4TrailCandidate.altSum2DInt (partOfEdgeAssign P) = (0, 0) then
          assignProb p P else 0) = (3 / 8 : ℝ) ∧
      coeff2D ((charPoly 1 0 p * charPolyInv 1 0 p) ^ 4) 0 0 = (35 / 128 : ℝ) ∧
      (3 / 8 : ℝ) ≠ (35 / 128 : ℝ) := by
  intro p
  refine ⟨fun hinj ↦ ?_, ?_, ?_, by norm_num⟩
  · have h02 : twiceC4TrailCandidate.edgeList (Sum.inl 0) =
    twiceC4TrailCandidate.edgeList (Sum.inl 2) := by
      decide
    have := hinj h02
    simp at this
  · let e00 : BaseEdge ex12aBase := ⟨(0, 0), by decide⟩
    let e01 : BaseEdge ex12aBase := ⟨(0, 1), by decide⟩
    let e10 : BaseEdge ex12aBase := ⟨(1, 0), by decide⟩
    let e11 : BaseEdge ex12aBase := ⟨(1, 1), by decide⟩
    let eqv : (BaseEdge ex12aBase → Fin 2 × Fin 1) ≃
        (Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
      { toFun := fun P ↦ ((P e00).1, (P e01).1, (P e10).1, (P e11).1)
        invFun := fun ⟨a, b, c, d⟩ e ↦
          if e.1 = (0, 0) then (a, 0) else if e.1 = (0, 1) then (b, 0)
          else if e.1 = (1, 0) then (c, 0) else (d, 0)
        left_inv := fun P ↦ by
          funext ⟨⟨r, c⟩, h⟩
          fin_cases r <;> fin_cases c <;> exact Prod.ext rfl (Fin.ext (by omega))
        right_inv := fun ⟨a, b, c, d⟩ ↦ by simp [e00, e01, e10, e11] }
    rw [← Fintype.sum_equiv eqv.symm
      (fun abcd ↦ if twiceC4TrailCandidate.altSum2DInt (partOfEdgeAssign (eqv.symm abcd)) =
        (0, 0) then
        assignProb p (eqv.symm abcd) else 0)
      (fun P ↦ if twiceC4TrailCandidate.altSum2DInt (partOfEdgeAssign P) = (0, 0) then
        assignProb p P else 0)
      (fun _ ↦ rfl)]
    have hcard : Fintype.card (BaseEdge ex12aBase) = 4 := by decide
    have hprob : ∀ abcd : Fin 2 × Fin 2 × Fin 2 × Fin 2,
        assignProb p (eqv.symm abcd) = (1 / 16 : ℝ) := fun ⟨a, b, c, d⟩ ↦ by
      simp [assignProb_def, p, hcard]; norm_num
    have hex12_1 : ∀ i j : Fin 2, ex12aBase i j = 1 := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> decide
    have halt : ∀ abcd : Fin 2 × Fin 2 × Fin 2 × Fin 2,
        twiceC4TrailCandidate.altSum2DInt (partOfEdgeAssign (eqv.symm abcd)) = (0, 0) ↔
          (abcd.1 : ℕ) + (abcd.2.2.2 : ℕ) = (abcd.2.1 : ℕ) + (abcd.2.2.1 : ℕ) := by
      rintro ⟨a, b, c, d⟩
      simp [CycleCandidate.altSum2DInt_def, altSumInt_eq_sum, Fin.sum_univ_four,
        twiceC4TrailCandidate, nextIdx_eq_mod, partOfEdgeAssign_def, hex12_1, eqv]
      omega
    simp_rw [hprob, halt]
    have hcnt : (∑ abcd : Fin 2 × Fin 2 × Fin 2 × Fin 2,
        if (abcd.1 : ℕ) + (abcd.2.2.2 : ℕ) = (abcd.2.1 : ℕ) + (abcd.2.2.1 : ℕ) then
          (1 / 16 : ℝ) else 0) =
        ((Finset.univ.filter fun abcd : Fin 2 × Fin 2 × Fin 2 × Fin 2 ↦
          (abcd.1 : ℕ) + (abcd.2.2.2 : ℕ) = (abcd.2.1 : ℕ) + (abcd.2.2.1 : ℕ)).card : ℝ) *
          (1 / 16 : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hcnt, show (Finset.univ.filter fun abcd : Fin 2 × Fin 2 × Fin 2 × Fin 2 ↦
        (abcd.1 : ℕ) + (abcd.2.2.2 : ℕ) = (abcd.2.1 : ℕ) + (abcd.2.2.1 : ℕ)).card = 6 by decide]
    norm_num
  · rw [coeff2D_pow_mul_inv]
    have hpval : ∀ x y : Fin 4 → Fin 2 × Fin 1,
        (∏ k : Fin 4, p (x k) * p (y k)) = (1 / 256 : ℝ) := fun x y ↦ by
      simp [p]; norm_num
    simp_rw [hpval]
    let eqv : ((Fin 4 → Fin 2 × Fin 1) × (Fin 4 → Fin 2 × Fin 1)) ≃
        ((Fin 4 → Fin 2) × (Fin 4 → Fin 2)) :=
      { toFun := fun ⟨x, y⟩ ↦ (fun k ↦ (x k).1, fun k ↦ (y k).1)
        invFun := fun ⟨x, y⟩ ↦ (fun k ↦ (x k, 0), fun k ↦ (y k, 0))
        left_inv := fun ⟨x, y⟩ ↦ by ext k <;> simp
        right_inv := fun ⟨x, y⟩ ↦ by ext k <;> rfl }
    rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv eqv.symm
      (fun xy ↦
        if (∑ k : Fin 4, ((((eqv.symm xy).1 k).1 : ℤ) - (((eqv.symm xy).2 k).1 : ℤ))) = 0 ∧
           (∑ k : Fin 4, ((((eqv.symm xy).1 k).2 : ℤ) - (((eqv.symm xy).2 k).2 : ℤ))) = 0 then
          (1 / 256 : ℝ) else 0)
      (fun xy ↦
        if (∑ k : Fin 4, (((xy.1 k).1 : ℤ) - ((xy.2 k).1 : ℤ))) = 0 ∧
           (∑ k : Fin 4, (((xy.1 k).2 : ℤ) - ((xy.2 k).2 : ℤ))) = 0 then
          (1 / 256 : ℝ) else 0)
      (fun _ ↦ rfl)]
    have hcond : ∀ xy : (Fin 4 → Fin 2) × (Fin 4 → Fin 2),
        ((∑ k : Fin 4, (((xy.1 k : ℕ) : ℤ) - ((xy.2 k : ℕ) : ℤ))) = 0 ∧
          (∑ _k : Fin 4, (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))) = 0) ↔
          (∑ k : Fin 4, (xy.1 k : ℕ)) = ∑ k : Fin 4, (xy.2 k : ℕ) := fun xy ↦ by
      simp [Fin.sum_univ_four]; omega
    simp_rw [eqv, Equiv.coe_fn_symm_mk]
    have hsimp : ∀ xy : (Fin 4 → Fin 2) × (Fin 4 → Fin 2),
        (if (∑ k : Fin 4, ((((xy.1 k, (0 : Fin 1)).1 : ℕ) : ℤ) -
              (((xy.2 k, (0 : Fin 1)).1 : ℕ) : ℤ))) = 0 ∧
            (∑ k : Fin 4, ((((xy.1 k, (0 : Fin 1)).2 : ℕ) : ℤ) -
              (((xy.2 k, (0 : Fin 1)).2 : ℕ) : ℤ))) = 0 then (1 / 256 : ℝ) else 0) =
          if (∑ k : Fin 4, (xy.1 k : ℕ)) = ∑ k : Fin 4, (xy.2 k : ℕ) then
            (1 / 256 : ℝ) else 0 := fun xy ↦ by
      dsimp only
      exact if_congr (hcond xy) rfl rfl
    simp_rw [hsimp]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      show (Finset.univ.filter fun xy : (Fin 4 → Fin 2) × (Fin 4 → Fin 2) ↦
        (∑ k : Fin 4, (xy.1 k : ℕ)) = ∑ k : Fin 4, (xy.2 k : ℕ)).card = 70 by decide]
    norm_num

end TrailProbability

end Papers.arxiv_2305_00137
