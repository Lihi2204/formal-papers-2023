/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cleonice F. Bracciali, Glalco S. Costa,
   Teresa E. Pérez, "Centrosymmetric and reverse matrices in bivariate orthogonal polynomials",
   arXiv:2310.08239, https://arxiv.org/abs/2310.08239, DOI:
   https://doi.org/10.1016/j.laa.2024.03.037. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ReverseMatrix
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Core Algebraic Definitions for Reflexive Bivariate Orthogonal Polynomials

This module introduces the algebraic definitions and APIs for bivariate polynomial systems,
variable transposition, reflexive polynomial vectors, bivariate moment functionals,
orthogonal/monic/orthonormal polynomial systems, shift matrices `L_{n,1}, L_{n,2}`, and
three-term relations.

## Main declarations

* `varX`, `varY`, `swapVars`, `bivExp`, `monomialBiv`, `canonicalBasisVec`: bivariate
  indeterminates, variable-swap algebra equivalence `x ↔ y`, bivariate monomials, and canonical
  degree-`n` basis vectors `𝕏_n`.
* `IsReflexivePolyVec`, `IsReflexivePS`: reflexive polynomial vectors and systems.
* `IsMonicBivPoly`, `IsPolynomialSystem`, `IsMonicPS`: monic bivariate polynomials, polynomial
  systems, and monic polynomial systems.
* `gramMatrix`, `IsOPS`, `IsMOPS`, `IsOrthonormalPS`, `IsPosDefFunctional`,
  `IsReflexiveFunctional`, `IsCentrallySymmetricFunctional`: Gram matrices, orthogonality
  predicates, positive-definite, reflexive, and centrally symmetric moment functionals.
* `L1Matrix`, `L2Matrix`, `prevVec`, `prevTranspose`, `SatisfiesGeneral3TR`, `SatisfiesM3TR`,
  `SatisfiesO3TR`: shift matrices and general, monic, and orthonormal three-term relations.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2310.08239`), Sections 1 and 3:
* Section 1 (lines 90–156): `varX`, `varY`, `monomialBiv`, `IsMonicBivPoly`,
  `IsPolynomialSystem`, `IsMonicPS`, `gramMatrix`, `IsOPS`, `IsMOPS`,
  `IsCentrallySymmetricFunctional`, `IsReflexiveFunctional`, `SatisfiesGeneral3TR`.
* Section 3 (lines 422–578): `canonicalBasisVec`, `IsReflexivePolyVec`, `IsReflexivePS`,
  `IsOrthonormalPS`, `L1Matrix`, `L2Matrix`, `SatisfiesM3TR`, `SatisfiesO3TR`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_08239

open scoped BigOperators Matrix

/-! ### 1. Bivariate indeterminates, variable swap, and canonical basis vectors -/

/-- The first bivariate indeterminate `x` in `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def varX : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0

/-- The second bivariate indeterminate `y` in `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def varY : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1

/-- Definitional expansion of `varX`. -/
theorem varX_def : varX = MvPolynomial.X 0 := by rfl

/-- Definitional expansion of `varY`. -/
theorem varY_def : varY = MvPolynomial.X 1 := by rfl

/-- Evaluation of `varX` at `(x, y)`. -/
@[simp]
theorem eval_varX (x y : ℝ) : MvPolynomial.eval ![x, y] varX = x := by
  simp [varX]

/-- Evaluation of `varY` at `(x, y)`. -/
@[simp]
theorem eval_varY (x y : ℝ) : MvPolynomial.eval ![x, y] varY = y := by
  simp [varY]

/-- The `ℝ`-algebra involution swapping the two variables `x ↔ y` on `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def swapVars : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)

/-- Definitional expansion of `swapVars`. -/
theorem swapVars_def :
    swapVars = MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1) := by rfl

/-- `swapVars` maps `varX` to `varY`. -/
@[simp]
theorem swapVars_varX : swapVars varX = varY := by
  simp [swapVars, varX, varY]

/-- `swapVars` maps `varY` to `varX`. -/
@[simp]
theorem swapVars_varY : swapVars varY = varX := by
  simp [swapVars, varX, varY]

/-- `swapVars` is self-inverse as an algebra equivalence. -/
@[simp]
theorem swapVars_symm : swapVars.symm = swapVars := by
  have hsymm : (Equiv.swap (0 : Fin 2) 1).symm = Equiv.swap (0 : Fin 2) 1 :=
    Equiv.symm_swap 0 1
  rw [swapVars_def, MvPolynomial.renameEquiv_symm, hsymm]

/-- Applying `swapVars` twice is the identity. -/
@[simp]
theorem swapVars_swapVars (p : MvPolynomial (Fin 2) ℝ) : swapVars (swapVars p) = p := by
  simpa [swapVars_symm] using swapVars.symm_apply_apply p

/-- `swapVars` preserves constants `MvPolynomial.C r`. -/
@[simp]
theorem swapVars_C (r : ℝ) : swapVars (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [swapVars]

/-- Evaluating `swapVars p` at `(x, y)` equals evaluating `p` at `(y, x)`. -/
@[simp]
theorem eval_swapVars (p : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    MvPolynomial.eval ![x, y] (swapVars p) = MvPolynomial.eval ![y, x] p := by
  rw [swapVars_def, MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
  have hfun : (![x, y] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![y, x] := by
    funext i
    fin_cases i <;> simp
  rw [hfun]

/-- `swapVars` preserves total degree. -/
@[simp]
theorem totalDegree_swapVars (p : MvPolynomial (Fin 2) ℝ) :
    (swapVars p).totalDegree = p.totalDegree := by
  apply le_antisymm
  · rw [swapVars_def, MvPolynomial.renameEquiv_apply]
    exact MvPolynomial.totalDegree_rename_le _ p
  · conv_lhs => rw [← swapVars_swapVars p]
    rw [swapVars_def, MvPolynomial.renameEquiv_apply]
    exact MvPolynomial.totalDegree_rename_le _ (swapVars p)

/-- The exponent vector `(a, b) : Fin 2 →₀ ℕ` representing `x^a y^b`. -/
noncomputable def bivExp (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

/-- Definitional expansion of `bivExp`. -/
theorem bivExp_def (a b : ℕ) : bivExp a b = Finsupp.single 0 a + Finsupp.single 1 b := by rfl

/-- Evaluation of `bivExp a b` at `0`. -/
@[simp]
theorem bivExp_apply_zero (a b : ℕ) : bivExp a b 0 = a := by
  simp [bivExp]

/-- Evaluation of `bivExp a b` at `1`. -/
@[simp]
theorem bivExp_apply_one (a b : ℕ) : bivExp a b 1 = b := by
  simp [bivExp]

/-- Every `s : Fin 2 →₀ ℕ` equals `bivExp (s 0) (s 1)`. -/
theorem bivExp_eta (s : Fin 2 →₀ ℕ) : bivExp (s 0) (s 1) = s := by
  ext i
  fin_cases i <;> simp [bivExp]

/-- The degree of `bivExp a b` is `a + b`. -/
@[simp]
theorem degree_bivExp (a b : ℕ) : (bivExp a b).degree = a + b := by
  rw [bivExp_def, map_add, Finsupp.degree_single, Finsupp.degree_single]

/-- For any `s : Fin 2 →₀ ℕ`, `s.degree = s 0 + s 1`. -/
theorem degree_eq_add_fin_two (s : Fin 2 →₀ ℕ) : s.degree = s 0 + s 1 := by
  conv_lhs => rw [← bivExp_eta s]
  rw [degree_bivExp]

/-- `bivExp` is injective. -/
theorem bivExp_injective {a₁ b₁ a₂ b₂ : ℕ} (h : bivExp a₁ b₁ = bivExp a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
  have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
  simpa using And.intro h0 h1

/-- The bivariate monomial `x^a y^b`. -/
noncomputable def monomialBiv (a b : ℕ) : MvPolynomial (Fin 2) ℝ :=
  varX ^ a * varY ^ b

/-- Definitional expansion of `monomialBiv`. -/
theorem monomialBiv_def (a b : ℕ) : monomialBiv a b = varX ^ a * varY ^ b := by rfl

/-- `monomialBiv a b` equals `MvPolynomial.monomial (bivExp a b) 1`. -/
theorem monomialBiv_eq_monomial (a b : ℕ) :
    monomialBiv a b = MvPolynomial.monomial (bivExp a b) 1 := by
  rw [monomialBiv_def, varX_def, varY_def, bivExp_def, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]

/-- Evaluation of `monomialBiv a b` at `(x, y)` is `x^a * y^b`. -/
@[simp]
theorem eval_monomialBiv (a b : ℕ) (x y : ℝ) :
    MvPolynomial.eval ![x, y] (monomialBiv a b) = x ^ a * y ^ b := by
  simp [monomialBiv]

/-- `swapVars` maps `monomialBiv a b` to `monomialBiv b a`. -/
@[simp]
theorem swapVars_monomialBiv (a b : ℕ) : swapVars (monomialBiv a b) = monomialBiv b a := by
  simp [monomialBiv, mul_comm]

/-- `monomialBiv 0 0 = 1`. -/
@[simp]
theorem monomialBiv_zero_zero : monomialBiv 0 0 = 1 := by
  simp [monomialBiv]

/-- Multiplying two bivariate monomials adds their exponents. -/
@[simp]
theorem monomialBiv_mul_monomialBiv (a₁ b₁ a₂ b₂ : ℕ) :
    monomialBiv a₁ b₁ * monomialBiv a₂ b₂ = monomialBiv (a₁ + a₂) (b₁ + b₂) := by
  simp only [monomialBiv_def, pow_add]
  ring

/-- The total degree of `monomialBiv a b` is `a + b`. -/
@[simp]
theorem totalDegree_monomialBiv (a b : ℕ) : (monomialBiv a b).totalDegree = a + b := by
  rw [monomialBiv_eq_monomial, MvPolynomial.totalDegree_monomial _ (one_ne_zero),
    Finsupp.sum_fintype]
  · simp [Fin.sum_univ_two]
  · intro _; rfl

/-- Coefficient of `monomialBiv a b` at `s`. -/
theorem coeff_monomialBiv (a b : ℕ) (s : Fin 2 →₀ ℕ) :
    (monomialBiv a b).coeff s = if bivExp a b = s then 1 else 0 := by
  rw [monomialBiv_eq_monomial, MvPolynomial.coeff_monomial]

/-- Every bivariate polynomial expands as a finite linear combination of
`monomialBiv (s 0) (s 1)`. -/
theorem mvPolynomial_eq_sum_monomialBiv (p : MvPolynomial (Fin 2) ℝ) :
    p = ∑ s ∈ p.support, MvPolynomial.C (p.coeff s) * monomialBiv (s 0) (s 1) := by
  conv_lhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [monomialBiv_eq_monomial, bivExp_eta, MvPolynomial.C_mul_monomial, mul_one]

/-- The canonical degree-`n` polynomial vector
`𝕏_n = (x^n, x^{n-1} y, …, x y^{n-1}, y^n)^T`. -/
noncomputable def canonicalBasisVec (n : ℕ) : Fin (n + 1) → MvPolynomial (Fin 2) ℝ :=
  fun k ↦ monomialBiv (n - k.val) k.val

/-- Definitional expansion of `canonicalBasisVec`. -/
theorem canonicalBasisVec_def (n : ℕ) :
    canonicalBasisVec n = fun k : Fin (n + 1) ↦ monomialBiv (n - k.val) k.val := by rfl

/-- Entrywise evaluation of `canonicalBasisVec`. -/
@[simp]
theorem canonicalBasisVec_apply (n : ℕ) (k : Fin (n + 1)) :
    canonicalBasisVec n k = monomialBiv (n - k.val) k.val := by rfl

/-- `canonicalBasisVec 0 0 = 1`. -/
theorem canonicalBasisVec_zero (k : Fin 1) : canonicalBasisVec 0 k = 1 := by
  fin_cases k
  simp [canonicalBasisVec]

/-- Total degree of every entry of `canonicalBasisVec n` is `n`. -/
theorem totalDegree_canonicalBasisVec (n : ℕ) (k : Fin (n + 1)) :
    (canonicalBasisVec n k).totalDegree = n := by
  rw [canonicalBasisVec_apply, totalDegree_monomialBiv]
  omega

/-- `swapVars` reverses the entries of `canonicalBasisVec n`. -/
theorem swapVars_canonicalBasisVec (n : ℕ) (k : Fin (n + 1)) :
    swapVars (canonicalBasisVec n k) = canonicalBasisVec n k.rev := by
  simp only [canonicalBasisVec_apply, swapVars_monomialBiv, Fin.val_rev]
  congr 1 <;> omega

/-- The entries of `canonicalBasisVec n` are linearly independent over `ℝ`. -/
theorem linearIndependent_canonicalBasisVec (n : ℕ) :
    LinearIndependent ℝ (canonicalBasisVec n) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have hk := congrArg (fun q : MvPolynomial (Fin 2) ℝ ↦ q.coeff (bivExp (n - k.val) k.val)) hg
  simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hk
  have hterm : ∀ j : Fin (n + 1),
      (g j • canonicalBasisVec n j).coeff (bivExp (n - k.val) k.val) =
        if j = k then g k else 0 := by
    intro j
    rw [MvPolynomial.coeff_smul, smul_eq_mul, canonicalBasisVec_apply, coeff_monomialBiv]
    by_cases hjk : j = k
    · subst hjk
      simp
    · have hne : bivExp (n - j.val) j.val ≠ bivExp (n - k.val) k.val := by
        intro heq
        exact hjk (Fin.ext (bivExp_injective heq).2)
      simp [hne, hjk]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
  exact hk

/-! ### 2. Reflexive polynomial vectors, monic polynomials, and polynomial systems -/

/-- A degree-`n` polynomial vector `P : Fin (n + 1) → MvPolynomial (Fin 2) ℝ` is reflexive when
`P_{n-k, k}(x, y) = P_{k, n-k}(y, x)` for all `k : Fin (n + 1)`. -/
def IsReflexivePolyVec {n : ℕ} (P : Fin (n + 1) → MvPolynomial (Fin 2) ℝ) : Prop :=
  ∀ k : Fin (n + 1), P k = swapVars (P k.rev)

/-- Entrywise characterization of `IsReflexivePolyVec`. -/
theorem isReflexivePolyVec_iff {n : ℕ} (P : Fin (n + 1) → MvPolynomial (Fin 2) ℝ) :
    IsReflexivePolyVec P ↔ ∀ k : Fin (n + 1), P k = swapVars (P k.rev) := by rfl

/-- Equivalent form of `IsReflexivePolyVec`: `swapVars (P k) = P k.rev`. -/
theorem isReflexivePolyVec_iff_swapVars {n : ℕ} (P : Fin (n + 1) → MvPolynomial (Fin 2) ℝ) :
    IsReflexivePolyVec P ↔ ∀ k : Fin (n + 1), swapVars (P k) = P k.rev := by
  constructor
  · intro h k
    have hk := h k.rev
    rw [Fin.rev_rev] at hk
    exact hk.symm
  · intro h k
    rw [h k.rev, Fin.rev_rev]

/-- The canonical basis vector `𝕏_n` is reflexive. -/
theorem isReflexivePolyVec_canonicalBasisVec (n : ℕ) :
    IsReflexivePolyVec (canonicalBasisVec n) := by
  rw [isReflexivePolyVec_iff_swapVars]
  exact swapVars_canonicalBasisVec n

/-- A polynomial system `P` is reflexive when every degree-`n` vector `P n` is reflexive. -/
def IsReflexivePS (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) : Prop :=
  ∀ n : ℕ, IsReflexivePolyVec (P n)

/-- Definitional expansion of `IsReflexivePS`. -/
theorem isReflexivePS_def (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) :
    IsReflexivePS P ↔ ∀ n : ℕ, IsReflexivePolyVec (P n) := by rfl

/-- A bivariate polynomial `p` is monic of degree `n` with leading monomial `x^{n-k} y^k`
when `p.totalDegree ≤ n` and its homogeneous degree-`n` part equals `canonicalBasisVec n k`. -/
def IsMonicBivPoly (n : ℕ) (k : Fin (n + 1)) (p : MvPolynomial (Fin 2) ℝ) : Prop :=
  p.totalDegree ≤ n ∧
    ∀ s : Fin 2 →₀ ℕ, s.degree = n → p.coeff s = (canonicalBasisVec n k).coeff s

/-- Definitional expansion of `IsMonicBivPoly`. -/
theorem isMonicBivPoly_def (n : ℕ) (k : Fin (n + 1)) (p : MvPolynomial (Fin 2) ℝ) :
    IsMonicBivPoly n k p ↔
      p.totalDegree ≤ n ∧
        ∀ s : Fin 2 →₀ ℕ, s.degree = n → p.coeff s = (canonicalBasisVec n k).coeff s := by rfl

/-- A degree-`0` bivariate polynomial is monic iff it equals `1`. -/
theorem isMonicBivPoly_zero_iff (k : Fin 1) (p : MvPolynomial (Fin 2) ℝ) :
    IsMonicBivPoly 0 k p ↔ p = 1 := by
  fin_cases k
  constructor
  · rintro ⟨hdeg, hcoeff⟩
    ext s
    by_cases hs : s = 0
    · subst hs
      have h0 := hcoeff 0 (by simp [degree_eq_add_fin_two])
      simpa using h0
    · have hpos : 0 < s.degree := by
        rw [degree_eq_add_fin_two]
        by_contra hle
        apply hs
        ext i
        fin_cases i <;> simp <;> omega
      have hlt : p.totalDegree < s.degree := lt_of_le_of_lt hdeg hpos
      have hp0 : p.coeff s = 0 := MvPolynomial.coeff_eq_zero_of_totalDegree_lt hlt
      have h10 : (1 : MvPolynomial (Fin 2) ℝ).coeff s = 0 := by
        rw [MvPolynomial.coeff_one, ite_eq_right_iff]
        intro heq
        exact absurd heq.symm hs
      rw [hp0, h10]
  · rintro rfl
    exact ⟨by simp, fun _ _ ↦ by simp⟩

private theorem totalDegree_le_iff_coeff_eq_zero (p : MvPolynomial (Fin 2) ℝ) (m : ℕ) :
    p.totalDegree ≤ m ↔ ∀ s : Fin 2 →₀ ℕ, m < s.degree → p.coeff s = 0 := by
  constructor
  · intro h s hs
    exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt h hs)
  · intro h
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro s hs
    by_contra hlt
    push Not at hlt
    exact (MvPolynomial.mem_support_iff.mp hs) (h s hlt)

/-- For `n ≥ 1`, `p` is monic with leading term `x^{n-k} y^k` iff
`p - canonicalBasisVec n k ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (n - 1)`. -/
theorem isMonicBivPoly_iff_sub_mem {n : ℕ} (hn : 0 < n) (k : Fin (n + 1))
    (p : MvPolynomial (Fin 2) ℝ) :
    IsMonicBivPoly n k p ↔
      p - canonicalBasisVec n k ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (n - 1) := by
  rw [MvPolynomial.mem_restrictTotalDegree, totalDegree_le_iff_coeff_eq_zero]
  constructor
  · rintro ⟨hdeg, hlead⟩ s hs
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    by_cases hsn : s.degree = n
    · rw [hlead s hsn, sub_self]
    · have hgt : n < s.degree := by omega
      have hp0 : p.coeff s = 0 :=
        MvPolynomial.coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hdeg hgt)
      have hc0 : (canonicalBasisVec n k).coeff s = 0 :=
        MvPolynomial.coeff_eq_zero_of_totalDegree_lt
          (by rw [totalDegree_canonicalBasisVec]; exact hgt)
      rw [hp0, hc0, sub_zero]
  · intro hsub
    refine ⟨?_, ?_⟩
    · rw [totalDegree_le_iff_coeff_eq_zero]
      intro s hs
      have hsub0 := hsub s (by omega)
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] at hsub0
      rw [hsub0]
      exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt
        (by rw [totalDegree_canonicalBasisVec]; exact hs)
    · intro s hs
      have hsub0 := hsub s (by omega)
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] at hsub0
      exact hsub0

/-- Every monic bivariate polynomial of degree `n` has exact total degree `n`. -/
theorem IsMonicBivPoly.totalDegree_eq {n : ℕ} {k : Fin (n + 1)} {p : MvPolynomial (Fin 2) ℝ}
    (hp : IsMonicBivPoly n k p) : p.totalDegree = n := by
  apply le_antisymm hp.1
  have hcoeff : p.coeff (bivExp (n - k.val) k.val) = 1 := by
    have hdeg : (bivExp (n - k.val) k.val).degree = n := by
      rw [degree_bivExp]
      omega
    rw [hp.2 _ hdeg, canonicalBasisVec_apply, coeff_monomialBiv]
    simp
  have hmem : bivExp (n - k.val) k.val ∈ p.support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact one_ne_zero
  have hle : (bivExp (n - k.val) k.val).degree ≤ p.totalDegree :=
    MvPolynomial.le_totalDegree hmem
  rw [degree_bivExp] at hle
  omega

/-- The coefficient of the leading monomial `bivExp (n - k) k` in a monic polynomial is `1`. -/
theorem IsMonicBivPoly.coeff_lead {n : ℕ} {k : Fin (n + 1)} {p : MvPolynomial (Fin 2) ℝ}
    (hp : IsMonicBivPoly n k p) : p.coeff (bivExp (n - k.val) k.val) = 1 := by
  have hdeg : (bivExp (n - k.val) k.val).degree = n := by
    rw [degree_bivExp]
    omega
  rw [hp.2 _ hdeg, canonicalBasisVec_apply, coeff_monomialBiv]
  simp

/-- `canonicalBasisVec n k` is monic of degree `n` with leading term `(n - k, k)`. -/
theorem isMonicBivPoly_canonicalBasisVec (n : ℕ) (k : Fin (n + 1)) :
    IsMonicBivPoly n k (canonicalBasisVec n k) :=
  ⟨by rw [totalDegree_canonicalBasisVec], fun _ _ ↦ rfl⟩

/-- `swapVars` maps a monic polynomial of index `k` to a monic polynomial of index `k.rev`. -/
theorem IsMonicBivPoly.map_swapVars {n : ℕ} {k : Fin (n + 1)} {p : MvPolynomial (Fin 2) ℝ}
    (hp : IsMonicBivPoly n k p) : IsMonicBivPoly n k.rev (swapVars p) := by
  refine ⟨by rw [totalDegree_swapVars]; exact hp.1, fun s hs ↦ ?_⟩
  let e : Equiv.Perm (Fin 2) := Equiv.swap (0 : Fin 2) 1
  have hmap : s.mapDomain e = bivExp (s 1) (s 0) := by
    conv_lhs => rw [← bivExp_eta s]
    rw [bivExp_def, Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      bivExp_def, add_comm]
    simp [e]
  have hs_eq : (s.mapDomain e).mapDomain e = s := by
    rw [hmap, bivExp_def, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, add_comm]
    simpa [e, bivExp_def] using bivExp_eta s
  have hdeg_map : (s.mapDomain e).degree = n := by
    rw [hmap, degree_bivExp, add_comm, ← degree_eq_add_fin_two, hs]
  have hswap_p : (swapVars p).coeff s = p.coeff (s.mapDomain e) := by
    conv_lhs => rw [← hs_eq]
    rw [swapVars_def, MvPolynomial.renameEquiv_apply,
      MvPolynomial.coeff_rename_mapDomain e e.injective]
  have hswap_c : (canonicalBasisVec n k.rev).coeff s =
      (canonicalBasisVec n k).coeff (s.mapDomain e) := by
    rw [← swapVars_canonicalBasisVec]
    conv_lhs => rw [← hs_eq]
    rw [swapVars_def, MvPolynomial.renameEquiv_apply,
      MvPolynomial.coeff_rename_mapDomain e e.injective]
  rw [hswap_p, hswap_c]
  exact hp.2 (s.mapDomain e) hdeg_map

/-- A polynomial system (PS) is a sequence `{ℙ_n}_{n ≥ 0}` of vectors of size `n + 1` whose
entries each have exact total degree `n` and are linearly independent over `ℝ`. -/
def IsPolynomialSystem (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) : Prop :=
  (∀ n (k : Fin (n + 1)), (P n k).totalDegree = n) ∧ (∀ n, LinearIndependent ℝ (P n))

/-- Definitional expansion of `IsPolynomialSystem`. -/
theorem isPolynomialSystem_def (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) :
    IsPolynomialSystem P ↔
      (∀ n (k : Fin (n + 1)), (P n k).totalDegree = n) ∧ (∀ n, LinearIndependent ℝ (P n)) := by
  rfl

/-- A monic polynomial system has every entry `P n k` monic with leading term `x^{n-k} y^k`. -/
def IsMonicPS (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) : Prop :=
  ∀ n (k : Fin (n + 1)), IsMonicBivPoly n k (P n k)

/-- Definitional expansion of `IsMonicPS`. -/
theorem isMonicPS_def (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) :
    IsMonicPS P ↔ ∀ n (k : Fin (n + 1)), IsMonicBivPoly n k (P n k) := by rfl

/-- Every monic polynomial system is a polynomial system. -/
theorem IsMonicPS.isPolynomialSystem {P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    (hP : IsMonicPS P) : IsPolynomialSystem P := by
  refine ⟨fun n k ↦ (hP n k).totalDegree_eq, fun n ↦ ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have hdeg : (bivExp (n - k.val) k.val).degree = n := by
    rw [degree_bivExp]
    omega
  have hk := congrArg (fun q : MvPolynomial (Fin 2) ℝ ↦ q.coeff (bivExp (n - k.val) k.val)) hg
  simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hk
  have hterm : ∀ j : Fin (n + 1),
      (g j • P n j).coeff (bivExp (n - k.val) k.val) = if j = k then g k else 0 := by
    intro j
    rw [MvPolynomial.coeff_smul, smul_eq_mul, (hP n j).2 _ hdeg, canonicalBasisVec_apply,
      coeff_monomialBiv]
    by_cases hjk : j = k
    · subst hjk
      simp
    · have hne : bivExp (n - j.val) j.val ≠ bivExp (n - k.val) k.val := by
        intro heq
        exact hjk (Fin.ext (bivExp_injective heq).2)
      simp [hne, hjk]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
  exact hk

/-- The canonical basis `{𝕏_n}` is a monic polynomial system. -/
theorem isMonicPS_canonicalBasisVec : IsMonicPS canonicalBasisVec :=
  fun n k ↦ isMonicBivPoly_canonicalBasisVec n k

/-! ### 3. Moment functionals, Gram matrices, and orthogonality predicates -/

/-- The Gram matrix `⟨u, P_m P_n^T⟩` of size `(m + 1) × (n + 1)` associated with a linear moment
functional `u` and a polynomial system `P`. -/
noncomputable def gramMatrix (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) (m n : ℕ) :
    Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ u (P m i * P n j)

/-- Definitional expansion of `gramMatrix`. -/
theorem gramMatrix_def (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) (m n : ℕ) :
    gramMatrix u P m n = Matrix.of fun i j ↦ u (P m i * P n j) := by rfl

/-- Entrywise evaluation of `gramMatrix`. -/
@[simp]
theorem gramMatrix_apply (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) (m n : ℕ)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    gramMatrix u P m n i j = u (P m i * P n j) := by rfl

/-- The diagonal Gram matrix `gramMatrix u P n n` is always symmetric. -/
theorem gramMatrix_isSymm (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) (n : ℕ) :
    (gramMatrix u P n n).IsSymm := by
  ext i j
  simp [mul_comm]

/-- An orthogonal polynomial system (OPS) associated with a moment functional `u`. -/
def IsOPS (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) : Prop :=
  IsPolynomialSystem P ∧
    (∀ n : ℕ, (gramMatrix u P n n).PosDef) ∧
    (∀ m n : ℕ, m ≠ n → gramMatrix u P m n = 0)

/-- Definitional expansion of `IsOPS`. -/
theorem isOPS_def (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) :
    IsOPS u P ↔
      IsPolynomialSystem P ∧
        (∀ n : ℕ, (gramMatrix u P n n).PosDef) ∧
        (∀ m n : ℕ, m ≠ n → gramMatrix u P m n = 0) := by rfl

/-- A monic orthogonal polynomial system (MOPS) associated with `u`. -/
def IsMOPS (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) : Prop :=
  IsOPS u Q ∧ IsMonicPS Q

/-- Definitional expansion of `IsMOPS`. -/
theorem isMOPS_def (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) :
    IsMOPS u Q ↔ IsOPS u Q ∧ IsMonicPS Q := by rfl

/-- An orthonormal polynomial system associated with `u` (`H_n = I_{n+1}`). -/
def IsOrthonormalPS (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) : Prop :=
  IsOPS u P ∧ ∀ n : ℕ, gramMatrix u P n n = 1

/-- Definitional expansion of `IsOrthonormalPS`. -/
theorem isOrthonormalPS_def (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) :
    IsOrthonormalPS u P ↔ IsOPS u P ∧ ∀ n : ℕ, gramMatrix u P n n = 1 := by rfl

/-- A moment functional `u` is positive definite when `u (p * p) > 0` for all nonzero `p`. -/
def IsPosDefFunctional (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) : Prop :=
  ∀ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 → 0 < u (p * p)

/-- Definitional expansion of `IsPosDefFunctional`. -/
theorem isPosDefFunctional_def (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) :
    IsPosDefFunctional u ↔ ∀ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 → 0 < u (p * p) := by rfl

/-- A moment functional `u` is reflexive when `⟨u, x^m y^n⟩ = ⟨u, x^n y^m⟩` for all `m, n`. -/
def IsReflexiveFunctional (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) : Prop :=
  ∀ m n : ℕ, u (monomialBiv m n) = u (monomialBiv n m)

/-- Definitional expansion of `IsReflexiveFunctional`. -/
theorem isReflexiveFunctional_def (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) :
    IsReflexiveFunctional u ↔ ∀ m n : ℕ, u (monomialBiv m n) = u (monomialBiv n m) := by rfl

/-- A moment functional `u` is reflexive iff it is invariant under `swapVars`. -/
theorem isReflexiveFunctional_iff_swapVars (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) :
    IsReflexiveFunctional u ↔ ∀ p : MvPolynomial (Fin 2) ℝ, u (swapVars p) = u p := by
  constructor
  · intro href p
    conv_lhs => rw [mvPolynomial_eq_sum_monomialBiv p]
    conv_rhs => rw [mvPolynomial_eq_sum_monomialBiv p]
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_mul, swapVars_C, swapVars_monomialBiv, MvPolynomial.C_mul', MvPolynomial.C_mul',
      map_smul, map_smul, href (s 1) (s 0)]
  · intro h m n
    simpa [swapVars_monomialBiv] using (h (monomialBiv m n)).symm

/-- A moment functional `u` is centrally symmetric when `⟨u, x^m y^n⟩ = 0` whenever `m + n`
is odd. -/
def IsCentrallySymmetricFunctional (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) : Prop :=
  ∀ m n : ℕ, Odd (m + n) → u (monomialBiv m n) = 0

/-- Definitional expansion of `IsCentrallySymmetricFunctional`. -/
theorem isCentrallySymmetricFunctional_def (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) :
    IsCentrallySymmetricFunctional u ↔
      ∀ m n : ℕ, Odd (m + n) → u (monomialBiv m n) = 0 := by rfl

/-! ### 4. Shift matrices `L_{n,1}`, `L_{n,2}` and three-term relations -/

/-- The `(n + 1) × (n + 2)` shift matrix `L_{n,1}` with ones on the main diagonal and a zero
final column, satisfying `x 𝕏_n = L_{n,1} 𝕏_{n+1}`. -/
def L1Matrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ :=
  Matrix.of fun i j ↦ if j = i.castSucc then 1 else 0

/-- The `(n + 1) × (n + 2)` shift matrix `L_{n,2}` with a zero first column and ones on the
first superdiagonal, satisfying `y 𝕏_n = L_{n,2} 𝕏_{n+1}`. -/
def L2Matrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ :=
  Matrix.of fun i j ↦ if j = i.succ then 1 else 0

/-- Definitional expansion of `L1Matrix`. -/
theorem L1Matrix_def (n : ℕ) :
    L1Matrix n = Matrix.of fun i j ↦ if j = i.castSucc then (1 : ℝ) else 0 := by rfl

/-- Definitional expansion of `L2Matrix`. -/
theorem L2Matrix_def (n : ℕ) :
    L2Matrix n = Matrix.of fun i j ↦ if j = i.succ then (1 : ℝ) else 0 := by rfl

/-- Entrywise evaluation of `L1Matrix`. -/
@[simp]
theorem L1Matrix_apply (n : ℕ) (i : Fin (n + 1)) (j : Fin (n + 2)) :
    L1Matrix n i j = if j = i.castSucc then 1 else 0 := by rfl

/-- Entrywise evaluation of `L2Matrix`. -/
@[simp]
theorem L2Matrix_apply (n : ℕ) (i : Fin (n + 1)) (j : Fin (n + 2)) :
    L2Matrix n i j = if j = i.succ then 1 else 0 := by rfl

/-- `L_{n,1}` and `L_{n,2}` are mutual reverse matrices: `L_{n,1} ⇋ L_{n,2}`. -/
theorem L1Matrix_isReverse_L2Matrix (n : ℕ) : (L1Matrix n).IsReverse (L2Matrix n) := by
  rw [Matrix.isReverse_def]
  ext i j
  simp only [Matrix.rectReverse_apply, L1Matrix_apply, L2Matrix_apply]
  have hiff : j.rev = i.rev.castSucc ↔ j = i.succ := by
    constructor <;> intro h <;> ext <;> have hv := congrArg Fin.val h <;>
      simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ] at hv ⊢ <;> omega
  simp [hiff]

/-- Applying `L1Matrix n` to a vector `v : Fin (n + 2) → MvPolynomial (Fin 2) ℝ` selects
entries `0, …, n`. -/
@[simp]
theorem L1Matrix_map_mulVec (n : ℕ) (v : Fin (n + 2) → MvPolynomial (Fin 2) ℝ)
    (i : Fin (n + 1)) :
    ((L1Matrix n).map MvPolynomial.C *ᵥ v) i = v i.castSucc := by
  simp [Matrix.mulVec, dotProduct, L1Matrix_apply, apply_ite]

/-- Applying `L2Matrix n` to a vector `v : Fin (n + 2) → MvPolynomial (Fin 2) ℝ` selects
entries `1, …, n + 1`. -/
@[simp]
theorem L2Matrix_map_mulVec (n : ℕ) (v : Fin (n + 2) → MvPolynomial (Fin 2) ℝ)
    (i : Fin (n + 1)) :
    ((L2Matrix n).map MvPolynomial.C *ᵥ v) i = v i.succ := by
  simp [Matrix.mulVec, dotProduct, L2Matrix_apply, apply_ite]

/-- The canonical basis satisfies `x 𝕏_n = L_{n,1} 𝕏_{n+1}`. -/
theorem varX_mul_canonicalBasisVec (n : ℕ) :
    (fun k : Fin (n + 1) ↦ varX * canonicalBasisVec n k) =
      (L1Matrix n).map MvPolynomial.C *ᵥ canonicalBasisVec (n + 1) := by
  funext k
  rw [L1Matrix_map_mulVec, canonicalBasisVec_apply, canonicalBasisVec_apply, Fin.val_castSucc,
    monomialBiv_def, monomialBiv_def]
  have hsub : n + 1 - k.val = (n - k.val) + 1 := by omega
  rw [hsub, pow_succ]
  ring

/-- The canonical basis satisfies `y 𝕏_n = L_{n,2} 𝕏_{n+1}`. -/
theorem varY_mul_canonicalBasisVec (n : ℕ) :
    (fun k : Fin (n + 1) ↦ varY * canonicalBasisVec n k) =
      (L2Matrix n).map MvPolynomial.C *ᵥ canonicalBasisVec (n + 1) := by
  funext k
  rw [L2Matrix_map_mulVec, canonicalBasisVec_apply, canonicalBasisVec_apply, Fin.val_succ,
    monomialBiv_def, monomialBiv_def]
  have hsub : n + 1 - (k.val + 1) = n - k.val := by omega
  rw [hsub, pow_succ]
  ring

/-- The shifted polynomial vector `P_{n-1}` of length `n` (equal to `Fin.elim0` for `n = 0`
and `P (n - 1)` for `n ≥ 1`). -/
def prevVec (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) :
    ∀ n : ℕ, Fin n → MvPolynomial (Fin 2) ℝ
  | 0 => Fin.elim0
  | n + 1 => P n

/-- Evaluation of `prevVec` at `0`. -/
@[simp]
theorem prevVec_zero (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) :
    prevVec P 0 = Fin.elim0 := by rfl

/-- Evaluation of `prevVec` at `n + 1`. -/
@[simp]
theorem prevVec_succ (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ) (n : ℕ) :
    prevVec P (n + 1) = P n := by rfl

/-- The shifted transposed matrix `A_{n-1}^T` of size `(n + 1) × n` (equal to the unique
`1 × 0` zero matrix for `n = 0` and `(A (n - 1))ᵀ` for `n ≥ 1`). -/
def prevTranspose (A : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ) :
    ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ
  | 0 => 0
  | n + 1 => (A n)ᵀ

/-- Evaluation of `prevTranspose` at `0`. -/
@[simp]
theorem prevTranspose_zero (A : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ) :
    prevTranspose A 0 = 0 := by rfl

/-- Evaluation of `prevTranspose` at `n + 1`. -/
@[simp]
theorem prevTranspose_succ (A : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ) (n : ℕ) :
    prevTranspose A (n + 1) = (A n)ᵀ := by rfl

/-- General three-term relations for a polynomial system `P`:
`x P_n = Λ_{n,1} P_{n+1} + Γ_{n,1} P_n + Υ_{n,1} P_{n-1}` and
`y P_n = Λ_{n,2} P_{n+1} + Γ_{n,2} P_n + Υ_{n,2} P_{n-1}` for all `n ≥ 0` (with `P_{-1} = 0`). -/
def SatisfiesGeneral3TR (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (Λ₁ Λ₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ)
    (Γ₁ Γ₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (Υ₁ Υ₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ) : Prop :=
  ∀ n : ℕ,
    ((fun k ↦ varX * P n k) =
      (Λ₁ n).map MvPolynomial.C *ᵥ P (n + 1) +
        (Γ₁ n).map MvPolynomial.C *ᵥ P n +
        (Υ₁ n).map MvPolynomial.C *ᵥ prevVec P n) ∧
    ((fun k ↦ varY * P n k) =
      (Λ₂ n).map MvPolynomial.C *ᵥ P (n + 1) +
        (Γ₂ n).map MvPolynomial.C *ᵥ P n +
        (Υ₂ n).map MvPolynomial.C *ᵥ prevVec P n)

/-- Definitional expansion of `SatisfiesGeneral3TR`. -/
theorem satisfiesGeneral3TR_def (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (Λ₁ Λ₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ)
    (Γ₁ Γ₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (Υ₁ Υ₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ) :
    SatisfiesGeneral3TR P Λ₁ Λ₂ Γ₁ Γ₂ Υ₁ Υ₂ ↔
      ∀ n : ℕ,
        ((fun k ↦ varX * P n k) =
          (Λ₁ n).map MvPolynomial.C *ᵥ P (n + 1) +
            (Γ₁ n).map MvPolynomial.C *ᵥ P n +
            (Υ₁ n).map MvPolynomial.C *ᵥ prevVec P n) ∧
        ((fun k ↦ varY * P n k) =
          (Λ₂ n).map MvPolynomial.C *ᵥ P (n + 1) +
            (Γ₂ n).map MvPolynomial.C *ᵥ P n +
            (Υ₂ n).map MvPolynomial.C *ᵥ prevVec P n) := by rfl

/-- Monic three-term relations:
`x_i Q_n = L_{n,i} Q_{n+1} + C_{n,i} Q_n + D_{n,i} Q_{n-1}` for `i = 1, 2` and `n ≥ 0`. -/
def SatisfiesM3TR (Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (C₁ C₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (D₁ D₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ) : Prop :=
  SatisfiesGeneral3TR Q L1Matrix L2Matrix C₁ C₂ D₁ D₂

/-- Definitional expansion of `SatisfiesM3TR`. -/
theorem satisfiesM3TR_def (Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (C₁ C₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (D₁ D₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ) :
    SatisfiesM3TR Q C₁ C₂ D₁ D₂ ↔ SatisfiesGeneral3TR Q L1Matrix L2Matrix C₁ C₂ D₁ D₂ := by rfl

/-- Orthonormal three-term relations:
`x_i P_n = A_{n,i} P_{n+1} + B_{n,i} P_n + A_{n-1,i}^T P_{n-1}` for `i = 1, 2` and `n ≥ 0`. -/
def SatisfiesO3TR (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (A₁ A₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ)
    (B₁ B₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  SatisfiesGeneral3TR P A₁ A₂ B₁ B₂ (prevTranspose A₁) (prevTranspose A₂)

/-- Definitional expansion of `SatisfiesO3TR`. -/
theorem satisfiesO3TR_def (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (A₁ A₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ)
    (B₁ B₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    SatisfiesO3TR P A₁ A₂ B₁ B₂ ↔
      SatisfiesGeneral3TR P A₁ A₂ B₁ B₂ (prevTranspose A₁) (prevTranspose A₂) := by rfl

end Papers.arxiv_2310_08239
