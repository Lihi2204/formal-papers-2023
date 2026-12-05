module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eun Hye Lee, Ramin Takloo-Bighash, "A two
   variable zeta function associated to the space of binary forms of degree $d$",
   arXiv:2309.05861, https://arxiv.org/abs/2309.05861. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Binary Forms of Degree `d`, Invariant `I₂`, and the Two-Variable Zeta Function

This module formalizes Section 1 of Eun Hye Lee and Ramin Takloo-Bighash,
*"A two variable zeta function associated to the space of binary forms of degree $d$"*
(`main.tex`, `arXiv:2309.05861`).

We model the space of degree-`d` binary forms over a commutative semiring `R` as
`MvPolynomial.homogeneousSubmodule (Fin 2) R d` (with `X = X 0` and `Y = X 1`), equip it with
its coefficient extraction and reconstruction API, define the integral positive forms `X_d^+`
(`integralPosForms`), the upper-triangular unipotent subgroup `Γ_∞ = ⟨T⟩ ≤ SL₂(ℤ)` (`gammaInf`),
and a left `MulAction` of `SL₂(ℤ)` on `BinaryForm R d` such that `T^k` acts by
`F(X + kY, Y)`. We prove the fundamental-domain reduction `0 ≤ a_{d-1} < d · a_d`, the
`Γ_∞`-invariance of `I₂(F) = (d - 1) a_{d-1}² - 2 d a_d a_{d-2}` for `d ≥ 2`, and define the
two-variable zeta series `Z_d(s₁, s₂)` (`zetaBinaryForm`), proving it vanishes identically for
odd `d`.

## Main declarations

* `Papers.arxiv_2309_05861.BinaryForm`: homogeneous bivariate polynomials of degree `d`.
* `Papers.arxiv_2309_05861.BinaryForm.coeff`, `Papers.arxiv_2309_05861.BinaryForm.ofCoeff`,
  `Papers.arxiv_2309_05861.BinaryForm.eq_sum_coeff`: coefficient extraction and expansion.
* `Papers.arxiv_2309_05861.integralPosForms`: the set `X_d^+` of integral forms with `0 < a_d`.
* `Papers.arxiv_2309_05861.gammaInf`: `Subgroup.zpowers ModularGroup.T ≤ SL₂(ℤ)`.
* `Papers.arxiv_2309_05861.BinaryForm.instMulActionSL2`: left action of `SL₂(ℤ)` on binary
  forms sending `T^k` to `F(X, Y) ↦ F(X + kY, Y)`.
* `Papers.arxiv_2309_05861.exists_gammaInf_smul_coeff_bounds`: fundamental domain reduction in
  `X_d^+` modulo `Γ_∞`.
* `Papers.arxiv_2309_05861.invI2`, `Papers.arxiv_2309_05861.invI2_smul_gammaInf`: the
  invariant `I₂` and its `Γ_∞`-invariance for `d ≥ 2`.
* `Papers.arxiv_2309_05861.zetaBinaryForm`,
  `Papers.arxiv_2309_05861.zetaBinaryForm_eq_zero_of_odd`:
  the two-variable zeta series `Z_d(s₁, s₂)` and its vanishing for odd `d`.

## Source correspondence

Corresponds to Section 1 (`\section{Introduction}`, lines 53–101) of
`main.tex` (`arXiv:2309.05861`):
* Space `X_d` and `X_d^+`: `BinaryForm`, `integralPosForms`.
* Subgroup `Γ_∞` and action on `X_d^+`: `gammaInf`, `BinaryForm.instMulActionSL2`,
  `exists_gammaInf_smul_coeff_bounds`.
* `Γ_∞`-invariance of `I₂`: `invI2`, `invI2_smul_gammaInf`.
* Two-variable zeta function `Z_d(s₁, s₂)`: `zetaBinaryForm`, `zetaBinaryForm_eq_zero_of_odd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_05861

open MvPolynomial

/-- The space of binary forms of degree `d` over a commutative semiring `R`, realized as the
submodule of homogeneous polynomials of total degree `d` in two variables `X 0` (`X`) and
`X 1` (`Y`). -/
def BinaryForm (R : Type*) [CommSemiring R] (d : ℕ) : Type _ :=
  MvPolynomial.homogeneousSubmodule (Fin 2) R d

namespace BinaryForm

section Basic

variable {R : Type*} [CommSemiring R] {d : ℕ}

noncomputable instance instAddCommMonoid : AddCommMonoid (BinaryForm R d) :=
  inferInstanceAs (AddCommMonoid (MvPolynomial.homogeneousSubmodule (Fin 2) R d))

noncomputable instance instModule : Module R (BinaryForm R d) :=
  inferInstanceAs (Module R (MvPolynomial.homogeneousSubmodule (Fin 2) R d))

noncomputable instance instAddCommGroup {S : Type*} [CommRing S] {d : ℕ} :
    AddCommGroup (BinaryForm S d) :=
  inferInstanceAs (AddCommGroup (MvPolynomial.homogeneousSubmodule (Fin 2) S d))

instance instCoeOut : CoeOut (BinaryForm R d) (MvPolynomial (Fin 2) R) :=
  ⟨Subtype.val⟩

@[ext]
theorem ext {F G : BinaryForm R d} (h : (F : MvPolynomial (Fin 2) R) = G) : F = G :=
  Subtype.ext h

/-- A binary form of degree `d` is homogeneous of degree `d`. -/
theorem isHomogeneous (F : BinaryForm R d) :
    (F : MvPolynomial (Fin 2) R).IsHomogeneous d :=
  F.2

@[simp]
theorem coe_zero : ((0 : BinaryForm R d) : MvPolynomial (Fin 2) R) = 0 :=
  rfl

@[simp]
theorem coe_add (F G : BinaryForm R d) :
    ((F + G : BinaryForm R d) : MvPolynomial (Fin 2) R) = F + G :=
  rfl

@[simp]
theorem coe_smul (c : R) (F : BinaryForm R d) :
    ((c • F : BinaryForm R d) : MvPolynomial (Fin 2) R) = c • (F : MvPolynomial (Fin 2) R) :=
  rfl

@[simp]
theorem coe_neg {S : Type*} [CommRing S] (F : BinaryForm S d) :
    ((-F : BinaryForm S d) : MvPolynomial (Fin 2) S) = -F :=
  rfl

@[simp]
theorem coe_sub {S : Type*} [CommRing S] (F G : BinaryForm S d) :
    ((F - G : BinaryForm S d) : MvPolynomial (Fin 2) S) = F - G :=
  rfl

/-- The `r`-th coefficient `a_r` of a binary form `F(X, Y) = ∑_{r=0}^d a_r X^r Y^{d-r}`,
extracted as the coefficient of `X 0 ^ r * X 1 ^ (d - r)`. For `r > d`, this vanishes by
homogeneity. -/
noncomputable def coeff (F : BinaryForm R d) (r : ℕ) : R :=
  (F : MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 r + Finsupp.single 1 (d - r))

theorem coeff_def (F : BinaryForm R d) (r : ℕ) :
    coeff F r =
      (F : MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 r + Finsupp.single 1 (d - r)) :=
  rfl

@[simp]
theorem coeff_zero (r : ℕ) : coeff (0 : BinaryForm R d) r = 0 := by
  simp [coeff_def]

@[simp]
theorem coeff_add (F G : BinaryForm R d) (r : ℕ) :
    coeff (F + G) r = coeff F r + coeff G r := by
  simp [coeff_def]

@[simp]
theorem coeff_smul (c : R) (F : BinaryForm R d) (r : ℕ) :
    coeff (c • F) r = c * coeff F r := by
  simp [coeff_def]

@[simp]
theorem coeff_neg {S : Type*} [CommRing S] (F : BinaryForm S d) (r : ℕ) :
    coeff (-F) r = -coeff F r := by
  simp [coeff_def]

@[simp]
theorem coeff_sub {S : Type*} [CommRing S] (F G : BinaryForm S d) (r : ℕ) :
    coeff (F - G) r = coeff F r - coeff G r := by
  simp [coeff_def]

/-- Coefficients indexed strictly above the degree `d` vanish. -/
theorem coeff_eq_zero_of_lt (F : BinaryForm R d) {r : ℕ} (hr : d < r) : coeff F r = 0 := by
  rw [coeff_def]
  apply F.isHomogeneous.coeff_eq_zero
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, add_zero, zero_add]
  omega

private theorem monomial_term_eq (c : R) (r s : ℕ) :
    C c * (X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ r * X (1 : Fin 2) ^ s =
      monomial (Finsupp.single 0 r + Finsupp.single 1 s) c := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, mul_assoc, monomial_mul_monomial, C_mul_monomial,
    one_mul, mul_one]

/-- Construct a degree-`d` binary form `∑_{r=0}^d a_r X^r Y^{d-r}` from its `(d + 1)`
coefficients `a : Fin (d + 1) → R`. -/
noncomputable def ofCoeff (a : Fin (d + 1) → R) : BinaryForm R d :=
  ⟨∑ r : Fin (d + 1), C (a r) * X 0 ^ (r : ℕ) * X 1 ^ (d - r), by
    rw [mem_homogeneousSubmodule]
    refine IsHomogeneous.sum _ _ _ fun r _ ↦ ?_
    have hr : (r : ℕ) ≤ d := Nat.lt_succ_iff.mp r.isLt
    have hdeg : 0 + (r : ℕ) + (d - (r : ℕ)) = d := by omega
    have hmem := ((isHomogeneous_C (Fin 2) (a r)).mul (isHomogeneous_X_pow (0 : Fin 2) r)).mul
      (isHomogeneous_X_pow (1 : Fin 2) (d - r))
    rwa [hdeg] at hmem⟩

theorem ofCoeff_def (a : Fin (d + 1) → R) :
    (ofCoeff a : MvPolynomial (Fin 2) R) =
      ∑ r : Fin (d + 1), C (a r) * X 0 ^ (r : ℕ) * X 1 ^ (d - r) :=
  rfl

@[simp]
theorem coe_ofCoeff (a : Fin (d + 1) → R) :
    (ofCoeff a : MvPolynomial (Fin 2) R) =
      ∑ r : Fin (d + 1), C (a r) * X 0 ^ (r : ℕ) * X 1 ^ (d - r) :=
  rfl

@[simp]
theorem coeff_ofCoeff (a : Fin (d + 1) → R) (r : Fin (d + 1)) :
    coeff (ofCoeff a) r = a r := by
  classical
  rw [coeff_def, coe_ofCoeff, MvPolynomial.coeff_sum]
  simp_rw [monomial_term_eq, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hs
    rw [ite_eq_right]
    intro h
    exfalso
    apply hs
    ext
    simpa [Finsupp.single_apply] using DFunLike.congr_fun h 0
  · simp

theorem coeff_ofCoeff_of_le (a : Fin (d + 1) → R) {r : ℕ} (hr : r ≤ d) :
    coeff (ofCoeff a) r = a ⟨r, Nat.lt_succ_of_le hr⟩ :=
  coeff_ofCoeff a ⟨r, Nat.lt_succ_of_le hr⟩

/-- Every degree-`d` binary form equals the sum `∑_{r=0}^d a_r X^r Y^{d-r}` of its
coefficients. -/
theorem eq_sum_coeff (F : BinaryForm R d) :
    (F : MvPolynomial (Fin 2) R) =
      ∑ r : Fin (d + 1), C (coeff F r) * X 0 ^ (r : ℕ) * X 1 ^ (d - r) := by
  classical
  ext m
  rw [MvPolynomial.coeff_sum]
  simp_rw [monomial_term_eq, MvPolynomial.coeff_monomial]
  by_cases hm : m.degree = d
  · have hm0 : m 0 ≤ d := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hm
      omega
    have hm1 : m 1 = d - m 0 := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hm
      omega
    have hm_eq : Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single 1 (d - m 0) = m := by
      ext i
      fin_cases i
      · simp
      · simp [hm1]
    let r₀ : Fin (d + 1) := ⟨m 0, Nat.lt_succ_of_le hm0⟩
    rw [Finset.sum_eq_single r₀]
    · simp only [r₀, hm_eq, ite_true, coeff_def]
    · intro s _ hs
      rw [ite_eq_right]
      intro h
      exfalso
      apply hs
      ext
      simpa [r₀] using DFunLike.congr_fun h 0
    · simp
  · rw [F.isHomogeneous.coeff_eq_zero hm]
    symm
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [ite_eq_right]
    intro h
    exfalso
    apply hm
    rw [← h, Finsupp.degree_eq_sum, Fin.sum_univ_two]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.isValue,
      Fin.reduceEq, ite_true, ite_false, add_zero, zero_add]
    have hs : (s : ℕ) ≤ d := Nat.lt_succ_iff.mp s.isLt
    omega

@[simp]
theorem ofCoeff_coeff (F : BinaryForm R d) :
    ofCoeff (fun r : Fin (d + 1) ↦ coeff F r) = F :=
  ext (F.eq_sum_coeff.symm)

end Basic

section Action

variable {R : Type*} [CommRing R] {d : ℕ}

private theorem isHomogeneous_slSubstVec (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (i : Fin 2) :
    (![(C (γ 1 1 : R) : MvPolynomial (Fin 2) R) * X 0 + C (γ 0 1 : R) * X 1,
      (C (γ 1 0 : R) : MvPolynomial (Fin 2) R) * X 0 + C (γ 0 0 : R) * X 1] i).IsHomogeneous
      1 := by
  fin_cases i <;>
    exact IsHomogeneous.add (isHomogeneous_C_mul_X _ 0) (isHomogeneous_C_mul_X _ 1)

private theorem slSubstAlgHom_one :
    aeval (fun i : Fin 2 ↦
      ![(C ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) 1 1 : R) : MvPolynomial (Fin 2) R) * X 0 +
          C ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) 0 1 : R) * X 1,
        (C ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) 1 0 : R) : MvPolynomial (Fin 2) R) * X 0 +
          C ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) 0 0 : R) * X 1] i) =
      AlgHom.id R (MvPolynomial (Fin 2) R) := by
  refine algHom_ext fun i ↦ ?_
  fin_cases i <;> simp

private theorem slSubstAlgHom_mul (γ₁ γ₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    aeval ![(C ((γ₁ * γ₂) 1 1 : R) : MvPolynomial (Fin 2) R) * X 0 +
        C ((γ₁ * γ₂) 0 1 : R) * X 1,
      (C ((γ₁ * γ₂) 1 0 : R) : MvPolynomial (Fin 2) R) * X 0 +
        C ((γ₁ * γ₂) 0 0 : R) * X 1] =
      (aeval ![(C (γ₁ 1 1 : R) : MvPolynomial (Fin 2) R) * X 0 + C (γ₁ 0 1 : R) * X 1,
        (C (γ₁ 1 0 : R) : MvPolynomial (Fin 2) R) * X 0 + C (γ₁ 0 0 : R) * X 1]).comp
      (aeval ![(C (γ₂ 1 1 : R) : MvPolynomial (Fin 2) R) * X 0 + C (γ₂ 0 1 : R) * X 1,
        (C (γ₂ 1 0 : R) : MvPolynomial (Fin 2) R) * X 0 + C (γ₂ 0 0 : R) * X 1]) := by
  refine algHom_ext fun i ↦ ?_
  fin_cases i
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

private theorem isHomogeneous_smul_aux (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    {p : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous d) :
    (aeval ![(C (γ 1 1 : R) : MvPolynomial (Fin 2) R) * X 0 + C (γ 0 1 : R) * X 1,
        (C (γ 1 0 : R) : MvPolynomial (Fin 2) R) * X 0 + C (γ 0 0 : R) * X 1]
      p).IsHomogeneous d := by
  have h := hp.aeval
    ![(C (γ 1 1 : R) : MvPolynomial (Fin 2) R) * X 0 + C (γ 0 1 : R) * X 1,
      (C (γ 1 0 : R) : MvPolynomial (Fin 2) R) * X 0 + C (γ 0 0 : R) * X 1]
    (isHomogeneous_slSubstVec (R := R) γ)
  rwa [one_mul] at h

/-- The left action of `SL₂(ℤ)` on `BinaryForm R d`, induced by linear substitution of the
variables `(X, Y) ↦ (γ₁₁ X + γ₀₁ Y, γ₁₀ X + γ₀₀ Y)` so that `T^k = !![1, k; 0, 1]` acts by
`F(X, Y) ↦ F(X + k Y, Y)`. -/
noncomputable instance instSMulSL2 :
    SMul (Matrix.SpecialLinearGroup (Fin 2) ℤ) (BinaryForm R d) where
  smul γ F := ⟨aeval ![C (γ 1 1 : R) * X 0 + C (γ 0 1 : R) * X 1,
      C (γ 1 0 : R) * X 0 + C (γ 0 0 : R) * X 1] (F : MvPolynomial (Fin 2) R), by
    rw [mem_homogeneousSubmodule]
    exact isHomogeneous_smul_aux γ F.isHomogeneous⟩

theorem coe_smul_SL2 (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (F : BinaryForm R d) :
    ((γ • F : BinaryForm R d) : MvPolynomial (Fin 2) R) =
      aeval ![C (γ 1 1 : R) * X 0 + C (γ 0 1 : R) * X 1,
        C (γ 1 0 : R) * X 0 + C (γ 0 0 : R) * X 1] (F : MvPolynomial (Fin 2) R) :=
  rfl

noncomputable instance instMulActionSL2 :
    MulAction (Matrix.SpecialLinearGroup (Fin 2) ℤ) (BinaryForm R d) where
  one_smul F := ext (by
    rw [coe_smul_SL2]
    exact DFunLike.congr_fun (slSubstAlgHom_one (R := R)) (F : MvPolynomial (Fin 2) R))
  mul_smul γ₁ γ₂ F := ext (by
    simp only [coe_smul_SL2]
    exact DFunLike.congr_fun (slSubstAlgHom_mul (R := R) γ₁ γ₂) (F : MvPolynomial (Fin 2) R))

noncomputable instance instDistribMulActionSL2 :
    DistribMulAction (Matrix.SpecialLinearGroup (Fin 2) ℤ) (BinaryForm R d) where
  smul_zero γ := ext (by simp [coe_smul_SL2])
  smul_add γ F G := ext (by simp [coe_smul_SL2])

theorem smul_SL2_smul (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (c : R)
    (F : BinaryForm R d) : γ • (c • F) = c • (γ • F) :=
  ext (by simp [coe_smul_SL2])

/-- Acting by `ModularGroup.T ^ k` substitutes `(X, Y) ↦ (X + k Y, Y)`. -/
theorem T_zpow_smul_apply (k : ℤ) (F : BinaryForm R d) :
    (((ModularGroup.T ^ k) • F : BinaryForm R d) : MvPolynomial (Fin 2) R) =
      aeval ![X 0 + C (k : R) * X 1, X 1] (F : MvPolynomial (Fin 2) R) := by
  rw [coe_smul_SL2]
  have h00 : (ModularGroup.T ^ k) 0 0 = 1 := by simp [ModularGroup.coe_T_zpow]
  have h01 : (ModularGroup.T ^ k) 0 1 = k := by simp [ModularGroup.coe_T_zpow]
  have h10 : (ModularGroup.T ^ k) 1 0 = 0 := by simp [ModularGroup.coe_T_zpow]
  have h11 : (ModularGroup.T ^ k) 1 1 = 1 := by simp [ModularGroup.coe_T_zpow]
  rw [h00, h01, h10, h11]
  simp

/-- Expanded form of `(ModularGroup.T ^ k) • F` as `∑_{r=0}^d a_r (X + k Y)^r Y^{d-r}`. -/
theorem T_zpow_smul_eq_sum (k : ℤ) (F : BinaryForm R d) :
    (((ModularGroup.T ^ k) • F : BinaryForm R d) : MvPolynomial (Fin 2) R) =
      ∑ r : Fin (d + 1),
        C (coeff F r) * (X 0 + C (k : R) * X 1) ^ (r : ℕ) * X 1 ^ (d - r) := by
  rw [T_zpow_smul_apply]
  conv_lhs => rw [F.eq_sum_coeff]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Coefficient formula for `(ModularGroup.T ^ k) • F`: for `j ≤ d`, the `j`-th coefficient of
`F(X + k Y, Y)` is `∑_{r=j}^d a_r · C(r, j) · k^{r - j}`. -/
theorem coeff_T_zpow_smul (k : ℤ) (F : BinaryForm R d) {j : ℕ} (hj : j ≤ d) :
    coeff ((ModularGroup.T ^ k) • F) j =
      ∑ r ∈ Finset.Icc j d, coeff F r * (r.choose j : R) * (k : R) ^ (r - j) := by
  classical
  rw [coeff_def, T_zpow_smul_eq_sum, MvPolynomial.coeff_sum]
  trans ∑ r : Fin (d + 1),
      if j ≤ (r : ℕ) then coeff F r * ((r : ℕ).choose j : R) * (k : R) ^ ((r : ℕ) - j)
      else 0
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [add_pow, Finset.mul_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
    trans ∑ m ∈ Finset.range ((r : ℕ) + 1),
        if m = j ∧ m ≤ (r : ℕ) then
          coeff F r * ((r : ℕ).choose j : R) * (k : R) ^ ((r : ℕ) - j)
        else 0
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_pow, ← C_pow]
      have hreord :
          (C (coeff F r) : MvPolynomial (Fin 2) R) *
              (X 0 ^ m * (C ((k : R) ^ ((r : ℕ) - m)) * X 1 ^ ((r : ℕ) - m)) *
                ((r : ℕ).choose m : MvPolynomial (Fin 2) R)) * X 1 ^ (d - r) =
            C (coeff F r * ((r : ℕ).choose m : R) * (k : R) ^ ((r : ℕ) - m)) *
              X 0 ^ m * X 1 ^ ((r : ℕ) - m + (d - r)) := by
        rw [← C_eq_natCast, pow_add]
        simp only [map_mul]
        ring
      rw [hreord, monomial_term_eq, MvPolynomial.coeff_monomial]
      have hr_le : (r : ℕ) ≤ d := Nat.lt_succ_iff.mp r.isLt
      by_cases hcond : m = j ∧ m ≤ (r : ℕ)
      · rcases hcond with ⟨rfl, hm_le⟩
        have heq : Finsupp.single (0 : Fin 2) m + Finsupp.single 1 (r - m + (d - r)) =
            Finsupp.single 0 m + Finsupp.single 1 (d - m) := by
          ext i
          fin_cases i
          · simp
          · simp; omega
        simp only [heq, hm_le, ite_true, and_self]
      · simp only [hcond, ite_false]
        rw [ite_eq_right]
        intro heq
        exfalso
        apply hcond
        have h0 := DFunLike.congr_fun heq (0 : Fin 2)
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.isValue,
          Fin.reduceEq, ite_true, ite_false, add_zero] at h0
        have h1 := DFunLike.congr_fun heq (1 : Fin 2)
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.isValue,
          Fin.reduceEq, ite_true, ite_false, zero_add] at h1
        omega
    · split_ifs with hjr
      · rw [Finset.sum_eq_single j]
        · simp [hjr]
        · intro m _ hm
          simp [hm]
        · intro hj_mem
          exfalso
          exact hj_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hjr))
      · refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [ite_eq_right]
        rintro ⟨rfl, hm⟩
        exact (hjr hm).elim
  · rw [Fin.sum_univ_eq_sum_range
      (fun r ↦ if j ≤ r then coeff F r * (r.choose j : R) * (k : R) ^ (r - j) else 0) (d + 1)]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega

@[simp]
theorem coeff_T_zpow_smul_top (k : ℤ) (F : BinaryForm R d) :
    coeff ((ModularGroup.T ^ k) • F) d = coeff F d := by
  rw [coeff_T_zpow_smul k F le_rfl]
  simp

theorem coeff_T_zpow_smul_sub_one (hd : 1 ≤ d) (k : ℤ) (F : BinaryForm R d) :
    coeff ((ModularGroup.T ^ k) • F) (d - 1) =
      coeff F (d - 1) + (d : R) * (k : R) * coeff F d := by
  rw [coeff_T_zpow_smul k F (Nat.sub_le d 1)]
  have hIcc : Finset.Icc (d - 1) d = {d - 1, d} := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hIcc, Finset.sum_pair (by omega)]
  have hsub : d - (d - 1) = 1 := by omega
  have hchoose : d.choose (d - 1) = d := by
    cases d with
    | zero => omega
    | succ n => simp
  rw [Nat.choose_self, hsub, hchoose]
  simp only [Nat.sub_self, pow_zero, Nat.cast_one, mul_one, pow_one]
  ring

theorem coeff_T_zpow_smul_sub_two (hd : 2 ≤ d) (k : ℤ) (F : BinaryForm R d) :
    coeff ((ModularGroup.T ^ k) • F) (d - 2) =
      coeff F (d - 2) + ((d - 1 : ℕ) : R) * (k : R) * coeff F (d - 1) +
        (d.choose 2 : R) * (k : R) ^ 2 * coeff F d := by
  rw [coeff_T_zpow_smul k F (Nat.sub_le d 2)]
  have hIcc : Finset.Icc (d - 2) d = {d - 2, d - 1, d} := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have h1 : d - 2 ∉ ({d - 1, d} : Finset ℕ) := by simp; omega
  have h2 : d - 1 ≠ d := by omega
  rw [hIcc, Finset.sum_insert h1, Finset.sum_pair h2]
  have hsub1 : (d - 1) - (d - 2) = 1 := by omega
  have hsub2 : d - (d - 2) = 2 := by omega
  have hch1 : (d - 1).choose (d - 2) = d - 1 := by
    have : d - 1 = (d - 2) + 1 := by omega
    rw [this]
    simp
  have hch2 : d.choose (d - 2) = d.choose 2 := by
    rw [← Nat.choose_symm (Nat.sub_le d 2), hsub2]
  rw [Nat.choose_self, Nat.sub_self, hsub1, hsub2, hch1, hch2]
  simp only [pow_zero, Nat.cast_one, mul_one, pow_one]
  ring

end Action

end BinaryForm

section Section1

/-- The set `X_d^+` of integral binary forms of degree `d` with positive leading coefficient
`0 < a_d`. -/
def integralPosForms (d : ℕ) : Set (BinaryForm ℤ d) :=
  { F | 0 < BinaryForm.coeff F d }

@[simp]
theorem mem_integralPosForms (d : ℕ) (F : BinaryForm ℤ d) :
    F ∈ integralPosForms d ↔ 0 < BinaryForm.coeff F d :=
  Iff.rfl

/-- The upper-triangular unipotent subgroup `Γ_∞ = ⟨T⟩ ≤ SL₂(ℤ)`. -/
def gammaInf : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  Subgroup.zpowers ModularGroup.T

theorem gammaInf_def : gammaInf = Subgroup.zpowers ModularGroup.T :=
  rfl

theorem mem_gammaInf_iff (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    γ ∈ gammaInf ↔ ∃ k : ℤ, ModularGroup.T ^ k = γ :=
  Subgroup.mem_zpowers_iff

theorem T_zpow_mem_gammaInf (k : ℤ) : ModularGroup.T ^ k ∈ gammaInf :=
  Subgroup.zpow_mem_zpowers ModularGroup.T k

theorem gammaInf_smul_mem_integralPosForms {d : ℕ}
    {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hγ : γ ∈ gammaInf)
    {F : BinaryForm ℤ d} (hF : F ∈ integralPosForms d) :
    γ • F ∈ integralPosForms d := by
  obtain ⟨k, rfl⟩ := (mem_gammaInf_iff γ).mp hγ
  simpa [mem_integralPosForms] using hF

/-- Fundamental domain representative modulo `Γ_∞`: for `1 ≤ d` and `F ∈ X_d^+`, there exists
`γ ∈ Γ_∞` such that `0 ≤ a_{d-1}(γ • F) < d · a_d(γ • F)`. -/
theorem exists_gammaInf_smul_coeff_bounds {d : ℕ} (hd : 1 ≤ d)
    {F : BinaryForm ℤ d} (hF : F ∈ integralPosForms d) :
    ∃ γ ∈ gammaInf,
      0 ≤ BinaryForm.coeff (γ • F) (d - 1) ∧
        BinaryForm.coeff (γ • F) (d - 1) < (d : ℤ) * BinaryForm.coeff (γ • F) d := by
  let a : ℤ := BinaryForm.coeff F d
  let b : ℤ := BinaryForm.coeff F (d - 1)
  let m : ℤ := (d : ℤ) * a
  have ha : 0 < a := hF
  have hd_pos : (0 : ℤ) < d := Int.natCast_pos.mpr hd
  have hm : 0 < m := mul_pos hd_pos ha
  let k : ℤ := -(b / m)
  refine ⟨ModularGroup.T ^ k, T_zpow_mem_gammaInf k, ?_⟩
  rw [BinaryForm.coeff_T_zpow_smul_sub_one hd, BinaryForm.coeff_T_zpow_smul_top]
  simp only [Int.cast_id]
  have hmod : b + (d : ℤ) * k * a = b % m := by
    have hdiv := Int.mul_ediv_add_emod b m
    have hk : (d : ℤ) * k * a = -(m * (b / m)) := by
      dsimp [k, m]
      ring
    linarith
  change 0 ≤ b + (d : ℤ) * k * a ∧ b + (d : ℤ) * k * a < m
  rw [hmod]
  exact ⟨Int.emod_nonneg b (ne_of_gt hm), Int.emod_lt_of_pos b hm⟩

/-- The `Γ_∞`-invariant `I₂(F) = (d - 1) a_{d-1}² - 2 d a_d a_{d-2}` of a degree-`d` binary
form `F`. -/
noncomputable def invI2 {R : Type*} [CommRing R] {d : ℕ} (F : BinaryForm R d) : R :=
  ((d : R) - 1) * (BinaryForm.coeff F (d - 1)) ^ 2 -
    2 * (d : R) * BinaryForm.coeff F d * BinaryForm.coeff F (d - 2)

theorem invI2_def {R : Type*} [CommRing R] {d : ℕ} (F : BinaryForm R d) :
    invI2 F =
      ((d : R) - 1) * (BinaryForm.coeff F (d - 1)) ^ 2 -
        2 * (d : R) * BinaryForm.coeff F d * BinaryForm.coeff F (d - 2) :=
  rfl

/-- Negated `invI2` in terms of `a = coeff F d`, `b = coeff F (d - 1)`, `c = coeff F (d - 2)`. -/
theorem neg_invI2_eq {R : Type*} [CommRing R] {d : ℕ} (F : BinaryForm R d) :
    -invI2 F =
      2 * (d : R) * BinaryForm.coeff F d * BinaryForm.coeff F (d - 2) -
        ((d : R) - 1) * (BinaryForm.coeff F (d - 1)) ^ 2 := by
  rw [invI2_def]
  ring

/-- Invariance of `I₂` under the action of `Γ_∞` for binary forms of degree `d ≥ 2`. -/
theorem invI2_smul_gammaInf {R : Type*} [CommRing R] {d : ℕ} (hd : 2 ≤ d)
    {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hγ : γ ∈ gammaInf) (F : BinaryForm R d) :
    invI2 (γ • F) = invI2 F := by
  obtain ⟨k, rfl⟩ := (mem_gammaInf_iff γ).mp hγ
  rw [invI2_def, invI2_def, BinaryForm.coeff_T_zpow_smul_top,
    BinaryForm.coeff_T_zpow_smul_sub_one (by omega),
    BinaryForm.coeff_T_zpow_smul_sub_two hd]
  have h1 : 1 ≤ d := by omega
  have hpred : ((d - 1 : ℕ) : R) = (d : R) - 1 := Nat.cast_pred h1
  have hchoose_nat : 2 * (d.choose 2) = d * (d - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd]
  have hchoose : 2 * (d.choose 2 : R) = (d : R) * ((d : R) - 1) := by
    have := congrArg (Nat.cast : ℕ → R) hchoose_nat
    simpa [hpred] using this
  rw [hpred]
  linear_combination
    -((d : R) * (BinaryForm.coeff F d) ^ 2 * (k : R) ^ 2 * hchoose)

/-- The two-variable zeta series `Z_d(s₁, s₂)` associated to binary forms of degree `d`, defined
by summing `(a^{s₁} (2 d a c - (d - 1) b²)^{s₂})⁻¹` over integer triples `(a, b, c)` with
`a > 0`, `0 ≤ b < d a`, and `2 d a c - (d - 1) b² > 0` odd and square-free. -/
noncomputable def zetaBinaryForm (d : ℕ) (s₁ s₂ : ℂ) : ℂ :=
  ∑' t : { t : ℤ × ℤ × ℤ //
      0 < t.1 ∧ 0 ≤ t.2.1 ∧ t.2.1 < (d : ℤ) * t.1 ∧
      0 < 2 * (d : ℤ) * t.1 * t.2.2 - ((d : ℤ) - 1) * t.2.1 ^ 2 ∧
      Odd (2 * (d : ℤ) * t.1 * t.2.2 - ((d : ℤ) - 1) * t.2.1 ^ 2) ∧
      Squarefree (2 * (d : ℤ) * t.1 * t.2.2 - ((d : ℤ) - 1) * t.2.1 ^ 2).natAbs },
    ((t.1.1 : ℂ) ^ s₁ *
      ((2 * (d : ℤ) * t.1.1 * t.1.2.2 - ((d : ℤ) - 1) * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ s₂)⁻¹

theorem zetaBinaryForm_def (d : ℕ) (s₁ s₂ : ℂ) :
    zetaBinaryForm d s₁ s₂ =
      ∑' t : { t : ℤ × ℤ × ℤ //
          0 < t.1 ∧ 0 ≤ t.2.1 ∧ t.2.1 < (d : ℤ) * t.1 ∧
          0 < 2 * (d : ℤ) * t.1 * t.2.2 - ((d : ℤ) - 1) * t.2.1 ^ 2 ∧
          Odd (2 * (d : ℤ) * t.1 * t.2.2 - ((d : ℤ) - 1) * t.2.1 ^ 2) ∧
          Squarefree (2 * (d : ℤ) * t.1 * t.2.2 - ((d : ℤ) - 1) * t.2.1 ^ 2).natAbs },
        ((t.1.1 : ℂ) ^ s₁ *
          ((2 * (d : ℤ) * t.1.1 * t.1.2.2 - ((d : ℤ) - 1) * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ s₂)⁻¹ :=
  rfl

/-- When `d` is odd, `2 d a c - (d - 1) b²` is always even, so the index subtype of
`zetaBinaryForm d s₁ s₂` is empty and the zeta function vanishes identically. -/
theorem zetaBinaryForm_eq_zero_of_odd {d : ℕ} (hd : Odd d) (s₁ s₂ : ℂ) :
    zetaBinaryForm d s₁ s₂ = 0 := by
  let _ : IsEmpty { t : ℤ × ℤ × ℤ //
      0 < t.1 ∧ 0 ≤ t.2.1 ∧ t.2.1 < (d : ℤ) * t.1 ∧
      0 < 2 * (d : ℤ) * t.1 * t.2.2 - ((d : ℤ) - 1) * t.2.1 ^ 2 ∧
      Odd (2 * (d : ℤ) * t.1 * t.2.2 - ((d : ℤ) - 1) * t.2.1 ^ 2) ∧
      Squarefree (2 * (d : ℤ) * t.1 * t.2.2 - ((d : ℤ) - 1) * t.2.1 ^ 2).natAbs } := by
    refine ⟨fun ⟨(a, b, c), _, _, _, _, hodd, _⟩ ↦ ?_⟩
    rcases hd with ⟨m, rfl⟩
    have heven :
        Even (2 * ((2 * m + 1 : ℕ) : ℤ) * a * c - (((2 * m + 1 : ℕ) : ℤ) - 1) * b ^ 2) := by
      refine ⟨((2 * m + 1 : ℕ) : ℤ) * a * c - (m : ℤ) * b ^ 2, ?_⟩
      push_cast
      ring
    exact (Int.not_odd_iff_even.mpr heven) hodd
  rw [zetaBinaryForm_def]
  exact tsum_empty

/-- Non-vacuity witness for `d = 2`: the index subtype of `zetaBinaryForm 2` is inhabited,
for instance by `(a, b, c) = (1, 1, 1)` where `2 d a c - (d - 1) b² = 3`. -/
theorem nonempty_zetaBinaryForm_index_two :
    Nonempty { t : ℤ × ℤ × ℤ //
      0 < t.1 ∧ 0 ≤ t.2.1 ∧ t.2.1 < ((2 : ℕ) : ℤ) * t.1 ∧
      0 < 2 * ((2 : ℕ) : ℤ) * t.1 * t.2.2 - (((2 : ℕ) : ℤ) - 1) * t.2.1 ^ 2 ∧
      Odd (2 * ((2 : ℕ) : ℤ) * t.1 * t.2.2 - (((2 : ℕ) : ℤ) - 1) * t.2.1 ^ 2) ∧
      Squarefree
        (2 * ((2 : ℕ) : ℤ) * t.1 * t.2.2 - (((2 : ℕ) : ℤ) - 1) * t.2.1 ^ 2).natAbs } := by
  refine ⟨⟨(1, 1, 1), by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩⟩
  · decide
  · norm_num
    exact (by decide : Nat.Prime 3).squarefree

/-- Non-vacuity witness for `integralPosForms 2` and `invI2`: `X² + X Y + Y²` lies in
`X_2^+` and has `I₂ = -3`. -/
theorem exists_integralPosForms_two :
    ∃ F ∈ integralPosForms 2, invI2 F = -3 := by
  refine ⟨BinaryForm.ofCoeff ![1, 1, 1], ?_, ?_⟩
  · rw [mem_integralPosForms, BinaryForm.coeff_ofCoeff_of_le _ (by omega)]
    norm_num
  · rw [invI2_def, BinaryForm.coeff_ofCoeff_of_le _ (by omega),
      BinaryForm.coeff_ofCoeff_of_le _ (by omega),
      BinaryForm.coeff_ofCoeff_of_le _ (by omega)]
    norm_num

end Section1

end Papers.arxiv_2309_05861
