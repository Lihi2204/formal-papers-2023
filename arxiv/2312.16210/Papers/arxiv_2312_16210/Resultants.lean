module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James H. Davenport, Matthew England, Scott
   McCallum, Ali K. Uncu, "Iterated Resultants and Rational Functions in Real Quantifier
   Elimination", arXiv:2312.16210 (v1), https://arxiv.org/abs/2312.16210, DOI:
   https://doi.org/10.1007/s11786-025-00606-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.InertiaForm
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.RingTheory.Polynomial.IrreducibleBasis.Basic
public import TauCeti.RingTheory.Polynomial.SquarefreeBasis

import PaperLib.RingTheory.Polynomial.ModularResultant
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Resultants: Univariate, CAD Conventions, and Multivariate Theory (Section 2)

This module formalizes Section 2 of Davenport, England, McCallum, and
Uncu, *Iterated Resultants and Rational Functions in Real Quantifier Elimination*
(`arXiv:2312.16210v1`), strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Section 2.1**: `univariateResultantOverParam` for univariate
   polynomials in `(K[y₁, …, yₛ])[x]` and the exact specialization vanishing criterion (common root
   over `AlgebraicClosure K` or simultaneous vanishing of both leading coefficients), covering all
   degree-drop cases.
2. **Section 2.2**: The motivating CAD example `f = x^2 - 1`,
   `g = x^2 - 2x + 1` (noting Mathlib's Sylvester sign convention `(X + 1).resultant (X - 1) = -2`
   and `(X - 1).resultant (X + 1) = 2`), multiplicativity and power laws (`res(f, g^2) =
   res(f, g)^2`), common-factor vanishing, discriminant vanishing for repeated factors, and
   nonvanishing/product decompositions over squarefree and irreducible bases.
3. **Section 2.3**: Van der Waerden's inertia forms
   (`MvPolynomial.IsInertiaForm`, `MvPolynomial.inertiaFormIdeal`), primality and resultant-system
   vanishing over extensions (Definition 2.2), principality and uniqueness up to sign of the
   generic multivariate resultant (Proposition 2.3), Macaulay's homogeneous resultant vanishing
   criterion (Proposition 2.4), and McCallum's affine/infinity multivariate resultant vanishing
   theorem under parameter specialization `y = β` (Proposition 2.5), together with its projective
   hyperplane-at-infinity interpretation and reduction to Section 2.1 when `m = 1`.

## Source correspondence

* `arXiv:2312.16210v1`, Section 2.1:
  `univariateResultantOverParam`, `univariateResultantOverParam_aeval_eq_zero_iff`,
  `univariateResultantOverParam_aeval_algClosure_eq_zero_iff`,
  `univariateResultantOverParam_eval_eq_zero_iff`.
* `arXiv:2312.16210v1`, Section 2.2 (`\label{subsec:notation}`, Remark 2.1 `\label{convention1}`):
  `sec2Example_factor_f`, `sec2Example_factor_g`, `sec2Example_common_root`,
  `sec2Example_traditional_resultant`, `sec2Example_reduced_resultant`,
  `sec2Example_reduced_resultant_abs`, `resultant_mul_left_of_isDomain`,
  `resultant_mul_right_of_isDomain`, `resultant_pow_left_of_isDomain`,
  `resultant_pow_right_of_isDomain`, `resultant_sq_right_of_isDomain`,
  `resultant_eq_zero_of_dvd_of_natDegree_pos`, `exists_reduced_coprime_resultant_ne_zero`,
  `resultant_div_gcd_ne_zero`, `discr_eq_zero_of_sq_dvd`, `resultant_prod_basis_eq`,
  `squarefreeBasis_discr_and_exists_irreducibleBasis`, `map_resultant_prod_basis_eq_zero_iff`.
* `arXiv:2312.16210v1`, Section 2.3 (`\label{subsec:mresTheory}`, Def. 2.2, Props. 2.3–2.5):
  `isInertiaForm_def_iff`, `inertiaFormIdeal_isPrime`, `inertiaFormIdeal_vanishing_iff`,
  `genericMultivariateResultant_principal_and_ne_zero`,
  `genericMultivariateResultant_unique_up_to_sign`,
  `homogeneousResultant_vanishing_iff_algClosure`,
  `homogeneousResultant_vanishing_iff_exists_extension`, `leadingForm_map`,
  `projHomogenize_map`, `aeval_multivariateResultant`, `multivariateResultant_aeval_eq_zero_iff`,
  `multivariateResultant_fin_one_vanishing_iff`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2312_16210

open MvPolynomial Polynomial

/-! ### Section 2.1: Univariate Resultants over `K[y₁, …, yₛ][x]` -/

/-- The univariate resultant of two polynomials `f, g ∈ (K[y₁, …, yₛ])[x]` with coefficients in
the parameter polynomial ring `K[y₁, …, yₛ]`. -/
noncomputable def univariateResultantOverParam {K : Type*} [Field K] {s : ℕ}
    (f g : Polynomial (MvPolynomial (Fin s) K)) : MvPolynomial (Fin s) K :=
  f.resultant g

theorem univariateResultantOverParam_def {K : Type*} [Field K] {s : ℕ}
    (f g : Polynomial (MvPolynomial (Fin s) K)) :
    univariateResultantOverParam f g = f.resultant g := by
  rw [univariateResultantOverParam]

private lemma map_resultant_eq_zero_iff_of_pos {R L : Type*} [CommRing R] [Field L]
    [IsAlgClosed L] (φ : R →+* L) {f g : R[X]}
    (hf : 0 < f.natDegree) (hg : 0 < g.natDegree) :
    φ (f.resultant g) = 0 ↔
      (∃ x : L, (f.map φ).eval x = 0 ∧ (g.map φ).eval x = 0) ∨
        (φ f.leadingCoeff = 0 ∧ φ g.leadingCoeff = 0) := by
  rw [← Polynomial.resultant_map_map]
  set fφ := f.map φ
  set gφ := g.map φ
  have hf_le : fφ.natDegree ≤ f.natDegree := Polynomial.natDegree_map_le
  have hg_le : gφ.natDegree ≤ g.natDegree := Polynomial.natDegree_map_le
  have hfa : φ f.leadingCoeff = fφ.coeff f.natDegree := by
    rw [Polynomial.leadingCoeff, Polynomial.coeff_map]
  have hgb : φ g.leadingCoeff = gφ.coeff g.natDegree := by
    rw [Polynomial.leadingCoeff, Polynomial.coeff_map]
  rw [hfa, hgb]
  by_cases ha : fφ.coeff f.natDegree = 0 <;> by_cases hb : gφ.coeff g.natDegree = 0
  · have hf_lt : fφ.natDegree < f.natDegree := by
      rcases eq_or_ne fφ 0 with h0 | h0
      · simpa [h0] using hf
      · exact lt_of_le_of_ne hf_le fun heq ↦
          Polynomial.leadingCoeff_ne_zero.mpr h0 (by rw [Polynomial.leadingCoeff, heq, ha])
    have hg_lt : gφ.natDegree < g.natDegree := by
      rcases eq_or_ne gφ 0 with h0 | h0
      · simpa [h0] using hg
      · exact lt_of_le_of_ne hg_le fun heq ↦
          Polynomial.leadingCoeff_ne_zero.mpr h0 (by rw [Polynomial.leadingCoeff, heq, hb])
    simp [Polynomial.resultant_eq_zero_of_lt_lt _ _ _ _ hf_lt hg_lt, ha, hb]
  · have hg_eq : gφ.natDegree = g.natDegree := by
      by_contra hne
      exact hb (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hg_le hne))
    have hg0 : gφ ≠ 0 := fun h0 ↦ hb (by simp [h0])
    have hres :
        fφ.resultant gφ f.natDegree g.natDegree =
          (-1) ^ (gφ.natDegree * (f.natDegree - fφ.natDegree)) *
            gφ.coeff gφ.natDegree ^ (f.natDegree - fφ.natDegree) *
              fφ.resultant gφ := by
      have hsum : fφ.natDegree + (f.natDegree - fφ.natDegree) = f.natDegree :=
        Nat.add_sub_of_le hf_le
      calc
        fφ.resultant gφ f.natDegree g.natDegree =
            fφ.resultant gφ (fφ.natDegree + (f.natDegree - fφ.natDegree)) gφ.natDegree := by
          rw [hsum, hg_eq]
        _ = (-1) ^ (gφ.natDegree * (f.natDegree - fφ.natDegree)) *
              gφ.coeff gφ.natDegree ^ (f.natDegree - fφ.natDegree) *
                fφ.resultant gφ :=
          Polynomial.resultant_add_left_deg fφ gφ fφ.natDegree gφ.natDegree
            (f.natDegree - fφ.natDegree) le_rfl
    have hc0 :
        (-1 : L) ^ (gφ.natDegree * (f.natDegree - fφ.natDegree)) *
            gφ.coeff gφ.natDegree ^ (f.natDegree - fφ.natDegree) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (pow_ne_zero _ (by rwa [hg_eq]))
    rw [hres, mul_eq_zero, or_iff_right hc0,
      Polynomial.resultant_eq_zero_iff_exists_isRoot (Or.inr hg0)]
    simp [Polynomial.IsRoot, ha, hb]
  · have hf_eq : fφ.natDegree = f.natDegree := by
      by_contra hne
      exact ha (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hf_le hne))
    have hf0 : fφ ≠ 0 := fun h0 ↦ ha (by simp [h0])
    have hres :
        fφ.resultant gφ f.natDegree g.natDegree =
          fφ.coeff fφ.natDegree ^ (g.natDegree - gφ.natDegree) *
            fφ.resultant gφ := by
      have hsum : gφ.natDegree + (g.natDegree - gφ.natDegree) = g.natDegree :=
        Nat.add_sub_of_le hg_le
      calc
        fφ.resultant gφ f.natDegree g.natDegree =
            fφ.resultant gφ fφ.natDegree (gφ.natDegree + (g.natDegree - gφ.natDegree)) := by
          rw [hf_eq, hsum]
        _ = fφ.coeff fφ.natDegree ^ (g.natDegree - gφ.natDegree) * fφ.resultant gφ :=
          Polynomial.resultant_add_right_deg fφ gφ fφ.natDegree gφ.natDegree
            (g.natDegree - gφ.natDegree) le_rfl
    have hc0 : fφ.coeff fφ.natDegree ^ (g.natDegree - gφ.natDegree) ≠ 0 :=
      pow_ne_zero _ (by rwa [hf_eq])
    rw [hres, mul_eq_zero, or_iff_right hc0,
      Polynomial.resultant_eq_zero_iff_exists_isRoot (Or.inl hf0)]
    simp [Polynomial.IsRoot, ha, hb]
  · have hf_eq : fφ.natDegree = f.natDegree := by
      by_contra hne
      exact ha (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hf_le hne))
    have hg_eq : gφ.natDegree = g.natDegree := by
      by_contra hne
      exact hb (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hg_le hne))
    have hf0 : fφ ≠ 0 := fun h0 ↦ ha (by simp [h0])
    have hres : fφ.resultant gφ f.natDegree g.natDegree = fφ.resultant gφ := by
      rw [← hf_eq, ← hg_eq]
    rw [hres, Polynomial.resultant_eq_zero_iff_exists_isRoot (Or.inl hf0)]
    simp [Polynomial.IsRoot, ha, hb]

/-- **Section 2.1 vanishing theorem** over an algebraically closed extension `L` of `K`:
for positive-degree polynomials `f, g ∈ (K[y₁, …, yₛ])[x]` and any specialization `β : Fin s → L`,
the specialized univariate resultant vanishes if and only if either `f(β, x)` and `g(β, x)` share a
root in `L` or both leading coefficients vanish at `β`. -/
theorem univariateResultantOverParam_aeval_eq_zero_iff {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsAlgClosed L] {s : ℕ} {f g : Polynomial (MvPolynomial (Fin s) K)}
    (hf : 0 < f.natDegree) (hg : 0 < g.natDegree) (β : Fin s → L) :
    MvPolynomial.aeval β (univariateResultantOverParam f g) = 0 ↔
      (∃ x : L,
          (f.map (MvPolynomial.aeval β).toRingHom).eval x = 0 ∧
            (g.map (MvPolynomial.aeval β).toRingHom).eval x = 0) ∨
        (MvPolynomial.aeval β f.leadingCoeff = 0 ∧
          MvPolynomial.aeval β g.leadingCoeff = 0) := by
  rw [univariateResultantOverParam_def]
  exact map_resultant_eq_zero_iff_of_pos (MvPolynomial.aeval β).toRingHom hf hg

/-- **Section 2.1 vanishing theorem** over `AlgebraicClosure K` for parameter tuples
`β : Fin s → AlgebraicClosure K`. -/
theorem univariateResultantOverParam_aeval_algClosure_eq_zero_iff {K : Type*} [Field K] {s : ℕ}
    {f g : Polynomial (MvPolynomial (Fin s) K)} (hf : 0 < f.natDegree) (hg : 0 < g.natDegree)
    (β : Fin s → AlgebraicClosure K) :
    MvPolynomial.aeval β (univariateResultantOverParam f g) = 0 ↔
      (∃ x : AlgebraicClosure K,
          (f.map (MvPolynomial.aeval β).toRingHom).eval x = 0 ∧
            (g.map (MvPolynomial.aeval β).toRingHom).eval x = 0) ∨
        (MvPolynomial.aeval β f.leadingCoeff = 0 ∧
          MvPolynomial.aeval β g.leadingCoeff = 0) :=
  univariateResultantOverParam_aeval_eq_zero_iff hf hg β

/-- **Section 2.1 display equation** (for `β ∈ K^s`): evaluating the univariate resultant at
`β : Fin s → K` yields zero if and only if either the specialized polynomials share a root in
`AlgebraicClosure K` or both leading coefficients vanish at `β`. -/
theorem univariateResultantOverParam_eval_eq_zero_iff {K : Type*} [Field K] {s : ℕ}
    {f g : Polynomial (MvPolynomial (Fin s) K)} (hf : 0 < f.natDegree) (hg : 0 < g.natDegree)
    (β : Fin s → K) :
    MvPolynomial.eval β (univariateResultantOverParam f g) = 0 ↔
      (∃ x : AlgebraicClosure K,
          (f.map (MvPolynomial.eval β)).aeval x = 0 ∧
            (g.map (MvPolynomial.eval β)).aeval x = 0) ∨
        (MvPolynomial.eval β f.leadingCoeff = 0 ∧
          MvPolynomial.eval β g.leadingCoeff = 0) := by
  let β' : Fin s → AlgebraicClosure K := fun i ↦ algebraMap K (AlgebraicClosure K) (β i)
  have hcomp :
      (MvPolynomial.aeval β').toRingHom =
        (algebraMap K (AlgebraicClosure K)).comp (MvPolynomial.eval β) := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
    · simp
    · simp [β']
  have hmap : ∀ p : Polynomial (MvPolynomial (Fin s) K),
      (p.map (MvPolynomial.eval β)).map (algebraMap K (AlgebraicClosure K)) =
        p.map (MvPolynomial.aeval β').toRingHom := fun p ↦ by
    rw [Polynomial.map_map, hcomp]
  have heval : ∀ (p : Polynomial (MvPolynomial (Fin s) K)) (x : AlgebraicClosure K),
      (p.map (MvPolynomial.aeval β').toRingHom).eval x =
        (p.map (MvPolynomial.eval β)).aeval x := fun p x ↦ by
    rw [← hmap p, Polynomial.eval_map]
    rfl
  have hzero : ∀ r : MvPolynomial (Fin s) K,
      MvPolynomial.eval β r = 0 ↔ MvPolynomial.aeval β' r = 0 := fun r ↦ by
    have h := RingHom.congr_fun hcomp r
    change MvPolynomial.aeval β' r = algebraMap K (AlgebraicClosure K) (MvPolynomial.eval β r) at h
    rw [h]
    exact (map_eq_zero_iff (algebraMap K (AlgebraicClosure K))
      (RingHom.injective (algebraMap K (AlgebraicClosure K)))).symm
  rw [hzero, univariateResultantOverParam_aeval_algClosure_eq_zero_iff hf hg β', hzero, hzero]
  simp only [heval]

/-- Witness for the leading-coefficient-drop disjunct in Section 2.1: for
`f = y₀ x + 1` and `g = y₀ x + 2` in `ℚ[y₀][x]`, specializing at `y₀ = 0` gives constants `1` and
`2` with no common root, yet the resultant vanishes because both leading coefficients vanish. -/
theorem univariateResultantOverParam_leadingCoeff_zero_witness :
    let f : Polynomial (MvPolynomial (Fin 1) ℚ) :=
      Polynomial.C (MvPolynomial.X 0) * Polynomial.X + 1
    let g : Polynomial (MvPolynomial (Fin 1) ℚ) :=
      Polynomial.C (MvPolynomial.X 0) * Polynomial.X + 2
    MvPolynomial.eval (fun _ ↦ (0 : ℚ)) (univariateResultantOverParam f g) = 0 ∧
      ¬ ∃ x : AlgebraicClosure ℚ,
          (f.map (MvPolynomial.eval (fun _ ↦ (0 : ℚ)))).aeval x = 0 ∧
            (g.map (MvPolynomial.eval (fun _ ↦ (0 : ℚ)))).aeval x = 0 := by
  intro f g
  have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hdeg_f0 : (Polynomial.C (MvPolynomial.X 0) * Polynomial.X :
      Polynomial (MvPolynomial (Fin 1) ℚ)).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul_X _ hX0]
  have hdeg_1 : (1 : Polynomial (MvPolynomial (Fin 1) ℚ)).natDegree = 0 := Polynomial.natDegree_one
  have hdeg_2 : (2 : Polynomial (MvPolynomial (Fin 1) ℚ)).natDegree = 0 :=
    Polynomial.natDegree_ofNat 2
  have hf_deg : f.natDegree = 1 := by
    dsimp only [f]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hdeg_f0]
  have hg_deg : g.natDegree = 1 := by
    dsimp only [g]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hdeg_f0]
  have hlc_f : f.leadingCoeff = MvPolynomial.X 0 := by
    rw [Polynomial.leadingCoeff, hf_deg]
    simp [f, Polynomial.coeff_one]
  have hlc_g : g.leadingCoeff = MvPolynomial.X 0 := by
    rw [Polynomial.leadingCoeff, hg_deg]
    have h2 : (2 : Polynomial (MvPolynomial (Fin 1) ℚ)) = Polynomial.C 2 :=
      (map_ofNat Polynomial.C 2).symm
    simp [g, h2]
  refine ⟨?_, ?_⟩
  · rw [univariateResultantOverParam_eval_eq_zero_iff (by omega) (by omega)]
    right
    simp [hlc_f, hlc_g]
  · rintro ⟨x, hx, _⟩
    have hf0 : f.map (MvPolynomial.eval (fun _ ↦ (0 : ℚ))) = 1 := by simp [f]
    rw [hf0, map_one] at hx
    exact one_ne_zero hx

/-! ### Section 2.2: CAD Notation, Example, and Reduced Resultants -/

/-- Factorization of `f = x^2 - 1` in `ℤ[x]` (Section 2.2 Example). -/
theorem sec2Example_factor_f :
    (Polynomial.X ^ 2 - 1 : ℤ[X]) = (Polynomial.X - 1) * (Polynomial.X + 1) := by
  ring

/-- Factorization of `g = x^2 - 2x + 1` in `ℤ[x]` (Section 2.2 Example). -/
theorem sec2Example_factor_g :
    (Polynomial.X ^ 2 - 2 * Polynomial.X + 1 : ℤ[X]) = (Polynomial.X - 1) ^ 2 := by
  ring

/-- Both `x^2 - 1` and `x^2 - 2x + 1` vanish at `x = 1`. -/
theorem sec2Example_common_root :
    (Polynomial.X ^ 2 - 1 : ℤ[X]).eval 1 = 0 ∧
      (Polynomial.X ^ 2 - 2 * Polynomial.X + 1 : ℤ[X]).eval 1 = 0 := by
  simp

/-- The traditional resultant of `x^2 - 1` and `x^2 - 2x + 1` in `ℤ[x]` vanishes (Section 2.2). -/
theorem sec2Example_traditional_resultant :
    (Polynomial.X ^ 2 - 1 : ℤ[X]).resultant (Polynomial.X ^ 2 - 2 * Polynomial.X + 1) = 0 := by
  rw [sec2Example_factor_f, sec2Example_factor_g]
  have hf1 : (Polynomial.X - 1 : ℤ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have hf2 : (Polynomial.X + 1 : ℤ[X]) ≠ 0 := Polynomial.X_add_C_ne_zero 1
  have hdeg : ((Polynomial.X - 1 : ℤ[X]) * (Polynomial.X + 1)).natDegree =
      (Polynomial.X - 1 : ℤ[X]).natDegree + (Polynomial.X + 1 : ℤ[X]).natDegree :=
    Polynomial.natDegree_mul hf1 hf2
  change ((Polynomial.X - 1 : ℤ[X]) * (Polynomial.X + 1)).resultant
      ((Polynomial.X - 1 : ℤ[X]) ^ 2)
      ((Polynomial.X - 1 : ℤ[X]) * (Polynomial.X + 1)).natDegree
      ((Polynomial.X - 1 : ℤ[X]) ^ 2).natDegree = 0
  rw [hdeg, Polynomial.resultant_mul_left _ _ _ _ le_rfl]
  have h1 : (Polynomial.X - 1 : ℤ[X]).natDegree = 1 := Polynomial.natDegree_X_sub_C 1
  have h2 : ((Polynomial.X - 1 : ℤ[X]) ^ 2).natDegree = 2 := by compute_degree!
  have hz :
      (Polynomial.X - 1 : ℤ[X]).resultant ((Polynomial.X - 1 : ℤ[X]) ^ 2)
        (Polynomial.X - 1 : ℤ[X]).natDegree ((Polynomial.X - 1 : ℤ[X]) ^ 2).natDegree = 0 := by
    rw [h1, h2]
    change (Polynomial.X - Polynomial.C (1 : ℤ)).resultant ((Polynomial.X - 1) ^ 2) 1 2 = 0
    rw [Polynomial.resultant_X_sub_C_left ((Polynomial.X - 1 : ℤ[X]) ^ 2) 2 1 (by rw [h2])]
    simp
  rw [hz, zero_mul]

/-- After removing the common factor `x - 1` and repeated factors, the reduced resultant in
Section 2.2 satisfies `(x + 1).resultant (x - 1) = -2` under Mathlib's Sylvester sign convention
(and `(x - 1).resultant (x + 1) = 2`, matching `±2` with the paper's opposite sign convention). -/
theorem sec2Example_reduced_resultant :
    (Polynomial.X + 1 : ℤ[X]).resultant (Polynomial.X - 1) = -2 ∧
      (Polynomial.X - 1 : ℤ[X]).resultant (Polynomial.X + 1) = 2 := by
  have h1 : (Polynomial.X + 1 : ℤ[X]).natDegree = 1 := Polynomial.natDegree_X_add_C 1
  have h2 : (Polynomial.X - 1 : ℤ[X]).natDegree = 1 := Polynomial.natDegree_X_sub_C 1
  constructor
  · change (Polynomial.X + Polynomial.C (1 : ℤ)).resultant (Polynomial.X - 1)
      (Polynomial.X + 1 : ℤ[X]).natDegree (Polynomial.X - 1 : ℤ[X]).natDegree = -2
    rw [h1, h2, Polynomial.resultant_X_add_C_left (Polynomial.X - 1 : ℤ[X]) 1 1 (by rw [h2])]
    norm_num
  · change (Polynomial.X - Polynomial.C (1 : ℤ)).resultant (Polynomial.X + 1)
      (Polynomial.X - 1 : ℤ[X]).natDegree (Polynomial.X + 1 : ℤ[X]).natDegree = 2
    rw [h2, h1, Polynomial.resultant_X_sub_C_left (Polynomial.X + 1 : ℤ[X]) 1 1 (by rw [h1])]
    norm_num

/-- Absolute value of the reduced resultant in Section 2.2 is `2`. -/
theorem sec2Example_reduced_resultant_abs :
    |(Polynomial.X + 1 : ℤ[X]).resultant (Polynomial.X - 1)| = 2 := by
  rw [sec2Example_reduced_resultant.1]
  norm_num

/-- Multiplicativity of the univariate resultant in the first argument over an integral domain
(Remark 2.1). -/
theorem resultant_mul_left_of_isDomain {R : Type*} [CommRing R] [IsDomain R]
    {f₁ f₂ g : R[X]} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) :
    (f₁ * f₂).resultant g = f₁.resultant g * f₂.resultant g := by
  rw [Polynomial.natDegree_mul hf₁ hf₂]
  exact Polynomial.resultant_mul_left f₁ f₂ g g.natDegree le_rfl

/-- Multiplicativity of the univariate resultant in the second argument over an integral domain
(Remark 2.1). -/
theorem resultant_mul_right_of_isDomain {R : Type*} [CommRing R] [IsDomain R]
    {f g₁ g₂ : R[X]} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) :
    f.resultant (g₁ * g₂) = f.resultant g₁ * f.resultant g₂ := by
  rw [Polynomial.natDegree_mul hg₁ hg₂]
  exact Polynomial.resultant_mul_right f g₁ g₂ f.natDegree le_rfl

/-- Power multiplicativity in the first argument over an integral domain (Remark 2.1). -/
theorem resultant_pow_left_of_isDomain {R : Type*} [CommRing R] [IsDomain R]
    (f g : R[X]) (k : ℕ) :
    (f ^ k).resultant g = (f.resultant g) ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rcases eq_or_ne f 0 with rfl | hf
    · rw [zero_pow hk]
      simp only [Polynomial.resultant_zero_left]
      rcases eq_or_ne g.natDegree 0 with hg0 | hg0
      · simp [hg0]
      · simp [zero_pow hg0, zero_pow hk]
    · have hlc : f.leadingCoeff ^ k ≠ 0 := pow_ne_zero k (Polynomial.leadingCoeff_ne_zero.mpr hf)
      exact Polynomial.resultant_pow_left f g k g.natDegree hlc le_rfl

/-- Power multiplicativity in the second argument over an integral domain (Remark 2.1):
`res(f, g^k) = res(f, g)^k`. -/
theorem resultant_pow_right_of_isDomain {R : Type*} [CommRing R] [IsDomain R]
    (f g : R[X]) (k : ℕ) :
    f.resultant (g ^ k) = (f.resultant g) ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rcases eq_or_ne g 0 with rfl | hg
    · rw [zero_pow hk]
      simp only [Polynomial.resultant_zero_right]
      rcases eq_or_ne f.natDegree 0 with hf0 | hf0
      · simp [hf0]
      · simp [zero_pow hf0, zero_pow hk]
    · have hlc : g.leadingCoeff ^ k ≠ 0 := pow_ne_zero k (Polynomial.leadingCoeff_ne_zero.mpr hg)
      exact Polynomial.resultant_pow_right f g f.natDegree k le_rfl hlc

/-- Quadratic repeated-factor identity verbatim from Remark 2.1:
`res(f, g^2) = res(f, g)^2`. -/
theorem resultant_sq_right_of_isDomain {R : Type*} [CommRing R] [IsDomain R] (f g : R[X]) :
    f.resultant (g ^ 2) = (f.resultant g) ^ 2 :=
  resultant_pow_right_of_isDomain f g 2

/-- **Common-factor vanishing** (Remark 2.1): if nonzero `f, g : R[X]` over an integral domain
share a nonconstant divisor `h`, then their resultant vanishes. -/
theorem resultant_eq_zero_of_dvd_of_natDegree_pos {R : Type*} [CommRing R] [IsDomain R]
    {f g h : R[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hhf : h ∣ f) (hhg : h ∣ g)
    (hh : 0 < h.natDegree) :
    f.resultant g = 0 := by
  obtain ⟨u, rfl⟩ := hhf
  obtain ⟨v, rfl⟩ := hhg
  have hh0 : h ≠ 0 := left_ne_zero_of_mul hf
  have hu0 : u ≠ 0 := right_ne_zero_of_mul hf
  have hv0 : v ≠ 0 := right_ne_zero_of_mul hg
  rw [resultant_mul_left_of_isDomain hh0 hu0, resultant_mul_right_of_isDomain hh0 hv0,
    Polynomial.resultant_self_eq_zero h (ne_of_gt hh), zero_mul, zero_mul]

/-- **CAD common-factor removal** over a field (Remark 2.1): any nonzero `f, g : K[X]` factor
as `f = d * f₀` and `g = d * g₀` with `IsCoprime f₀ g₀` (taking `d = gcd f g`), so the reduced
resultant `f₀.resultant g₀` is nonzero while `f.resultant g` factors through `d.resultant d`. -/
theorem exists_reduced_coprime_resultant_ne_zero {K : Type*} [Field K] {f g : K[X]}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ d f₀ g₀ : K[X], f = d * f₀ ∧ g = d * g₀ ∧ IsCoprime f₀ g₀ ∧
      f₀.resultant g₀ ≠ 0 ∧
      f.resultant g = d.resultant d * d.resultant g₀ * (f₀.resultant d * f₀.resultant g₀) := by
  classical
  let d := EuclideanDomain.gcd f g
  have hd0 : d ≠ 0 := fun h ↦ hf (EuclideanDomain.gcd_eq_zero_iff.mp h).1
  obtain ⟨f₀, hf₀⟩ := EuclideanDomain.gcd_dvd_left f g
  obtain ⟨g₀, hg₀⟩ := EuclideanDomain.gcd_dvd_right f g
  have hf₀_ne : f₀ ≠ 0 := fun h ↦ hf (by rw [hf₀, h, mul_zero])
  have hg₀_ne : g₀ ≠ 0 := fun h ↦ hg (by rw [hg₀, h, mul_zero])
  have hcop : IsCoprime f₀ g₀ := by
    refine ⟨EuclideanDomain.gcdA f g, EuclideanDomain.gcdB f g, ?_⟩
    have hab : d = (d * f₀) * EuclideanDomain.gcdA f g + (d * g₀) * EuclideanDomain.gcdB f g := by
      rw [← hf₀, ← hg₀]
      exact EuclideanDomain.gcd_eq_gcd_ab f g
    have hab' : d * 1 = d * (EuclideanDomain.gcdA f g * f₀ + EuclideanDomain.gcdB f g * g₀) := by
      calc d * 1 = d := mul_one d
        _ = (d * f₀) * EuclideanDomain.gcdA f g + (d * g₀) * EuclideanDomain.gcdB f g := hab
        _ = d * (EuclideanDomain.gcdA f g * f₀ + EuclideanDomain.gcdB f g * g₀) := by ring
    exact (mul_left_cancel₀ hd0 hab').symm
  have hres_eq : f.resultant g = (d * f₀).resultant (d * g₀) := by
    rw [← hf₀, ← hg₀]
  refine ⟨d, f₀, g₀, hf₀, hg₀, hcop, Polynomial.resultant_ne_zero f₀ g₀ hcop, ?_⟩
  rw [hres_eq, resultant_mul_left_of_isDomain hd0 hf₀_ne,
    resultant_mul_right_of_isDomain hd0 hg₀_ne,
    resultant_mul_right_of_isDomain hd0 hg₀_ne]

/-- Dividing `f, g : K[X]` (not both zero) by `EuclideanDomain.gcd f g` yields a nonzero reduced
resultant (Remark 2.1). -/
theorem resultant_div_gcd_ne_zero {K : Type*} [Field K] [DecidableEq K] {f g : K[X]}
    (hfg : f ≠ 0 ∨ g ≠ 0) :
    (f / EuclideanDomain.gcd f g).resultant (g / EuclideanDomain.gcd f g) ≠ 0 := by
  let d := EuclideanDomain.gcd f g
  have hd0 : d ≠ 0 := fun h ↦ by
    rcases EuclideanDomain.gcd_eq_zero_iff.mp h with ⟨rfl, rfl⟩
    exact hfg.elim (fun hf ↦ hf rfl) (fun hg ↦ hg rfl)
  obtain ⟨f₀, hf₀⟩ := EuclideanDomain.gcd_dvd_left f g
  obtain ⟨g₀, hg₀⟩ := EuclideanDomain.gcd_dvd_right f g
  have hf_div : f / d = f₀ := by
    apply mul_left_cancel₀ hd0
    calc d * (f / d) = f := EuclideanDomain.mul_div_cancel' hd0 (EuclideanDomain.gcd_dvd_left f g)
      _ = d * f₀ := hf₀
  have hg_div : g / d = g₀ := by
    apply mul_left_cancel₀ hd0
    calc d * (g / d) = g := EuclideanDomain.mul_div_cancel' hd0 (EuclideanDomain.gcd_dvd_right f g)
      _ = d * g₀ := hg₀
  have hcop : IsCoprime f₀ g₀ := by
    refine ⟨EuclideanDomain.gcdA f g, EuclideanDomain.gcdB f g, ?_⟩
    have hab : d = (d * f₀) * EuclideanDomain.gcdA f g + (d * g₀) * EuclideanDomain.gcdB f g := by
      rw [← hf₀, ← hg₀]
      exact EuclideanDomain.gcd_eq_gcd_ab f g
    have hab' : d * 1 = d * (EuclideanDomain.gcdA f g * f₀ + EuclideanDomain.gcdB f g * g₀) := by
      calc d * 1 = d := mul_one d
        _ = (d * f₀) * EuclideanDomain.gcdA f g + (d * g₀) * EuclideanDomain.gcdB f g := hab
        _ = d * (EuclideanDomain.gcdA f g * f₀ + EuclideanDomain.gcdB f g * g₀) := by ring
    exact (mul_left_cancel₀ hd0 hab').symm
  rw [hf_div, hg_div]
  exact Polynomial.resultant_ne_zero f₀ g₀ hcop

/-- **Discriminant vanishing for repeated factors** (Remark 2.1): if `h^2 ∣ f` for a nonconstant
polynomial `h : K[X]` and `f ≠ 0`, then `f.discr = 0`. -/
theorem discr_eq_zero_of_sq_dvd {K : Type*} [Field K] {f h : K[X]}
    (hf : f ≠ 0) (hhf : h ^ 2 ∣ f) (hh : 0 < h.natDegree) :
    f.discr = 0 := by
  by_contra hne
  have hsep : f.Separable := (Polynomial.discr_ne_zero_iff hf).mp hne
  have hsf : Squarefree f := hsep.squarefree
  have hunit : IsUnit h := hsf h (by simpa [pow_two] using hhf)
  have hdeg0 : h.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  omega

/-- **Squarefree-basis resultant product decomposition and nonvanishing** (Section 2.2):
for any polynomials `f = C c * ∏ b ∈ B, b ^ e b` and `g = C c' * ∏ b ∈ B, b ^ e' b` factored over a
squarefree basis `B` of `F : Finset D[X]` (`c ≠ 0`, `c' ≠ 0`), `f.resultant g` decomposes into a
nonzero scalar prefactor times `∏ b ∈ B, ∏ b' ∈ B, (b.resultant b') ^ (e b * e' b')`, and every
distinct pair `b ≠ b'` in `B` has `b.resultant b' ≠ 0`. -/
theorem resultant_prod_basis_eq {D : Type*} [CommRing D] [IsDomain D] [IsGCDMonoid D]
    {F B : Finset D[X]} (hB : F.IsSquarefreeBasis B) {c c' : D} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (e e' : D[X] → ℕ) :
    let f := Polynomial.C c * ∏ b ∈ B, b ^ e b
    let g := Polynomial.C c' * ∏ b ∈ B, b ^ e' b
    (f.resultant g =
        c ^ g.natDegree * c' ^ f.natDegree *
          ∏ b ∈ B, ∏ b' ∈ B, (b.resultant b') ^ (e b * e' b')) ∧
      (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → b.resultant b' ≠ 0) := by
  intro f g
  have hb_ne : ∀ b ∈ B, b ≠ 0 := fun b hb h0 ↦ by
    have := hB.natDegree_pos b hb
    simp [h0] at this
  have hprod_lc : ∀ m : D[X] → ℕ, (∏ b ∈ B, (b ^ m b).leadingCoeff) ≠ 0 := fun m ↦
    Finset.prod_ne_zero_iff.mpr fun b hb ↦ by
      rw [Polynomial.leadingCoeff_pow]
      exact pow_ne_zero (m b) (Polynomial.leadingCoeff_ne_zero.mpr (hb_ne b hb))
  have hf_deg : f.natDegree = (∏ b ∈ B, b ^ e b).natDegree :=
    Polynomial.natDegree_C_mul hc
  have hg_deg : g.natDegree = (∏ b ∈ B, b ^ e' b).natDegree :=
    Polynomial.natDegree_C_mul hc'
  refine ⟨?_, fun b hb b' hb' hne ↦ hB.resultant_ne_zero hb hb' hne⟩
  have hC_left : ∀ (r : D) (p q : D[X]), r ≠ 0 →
      (Polynomial.C r * p).resultant q = r ^ q.natDegree * p.resultant q := fun r p q hr ↦ by
    calc (Polynomial.C r * p).resultant q =
          (Polynomial.C r * p).resultant q (Polynomial.C r * p).natDegree q.natDegree := rfl
      _ = (Polynomial.C r * p).resultant q p.natDegree q.natDegree := by
          rw [Polynomial.natDegree_C_mul hr]
      _ = r ^ q.natDegree * p.resultant q :=
          Polynomial.resultant_C_mul_left p q p.natDegree q.natDegree r
  have hC_right : ∀ (p : D[X]) (r : D) (q : D[X]), r ≠ 0 →
      p.resultant (Polynomial.C r * q) = r ^ p.natDegree * p.resultant q := fun p r q hr ↦ by
    calc p.resultant (Polynomial.C r * q) =
          p.resultant (Polynomial.C r * q) p.natDegree (Polynomial.C r * q).natDegree := rfl
      _ = p.resultant (Polynomial.C r * q) p.natDegree q.natDegree := by
          rw [Polynomial.natDegree_C_mul hr]
      _ = r ^ p.natDegree * p.resultant q :=
          Polynomial.resultant_C_mul_right p q p.natDegree q.natDegree r
  have hres1 :
      f.resultant g =
        c ^ g.natDegree * c' ^ f.natDegree *
          (∏ b ∈ B, b ^ e b).resultant (∏ b' ∈ B, b' ^ e' b') := by
    dsimp only [f, g]
    rw [hC_left c _ _ hc, hC_right _ c' _ hc', hf_deg, hg_deg]
    ring
  rw [hres1]
  congr 1
  rw [Polynomial.resultant_prod_left B (fun b ↦ b ^ e b) _ _ (hprod_lc e) le_rfl]
  refine Finset.prod_congr rfl fun b hb ↦ ?_
  rw [Polynomial.resultant_prod_right B (b ^ e b) (fun b' ↦ b' ^ e' b') _ le_rfl (hprod_lc e')]
  refine Finset.prod_congr rfl fun b' hb' ↦ ?_
  rw [resultant_pow_left_of_isDomain, resultant_pow_right_of_isDomain, ← pow_mul, mul_comm]

/-- In characteristic zero, every element and finite subset product of a squarefree basis
`F.IsSquarefreeBasis B` has nonzero discriminant, and every finite family admits an irreducible
basis (`Finset.exists_isIrreducibleBasis`), which is in particular a squarefree basis. -/
theorem squarefreeBasis_discr_and_exists_irreducibleBasis {D : Type*} [CommRing D] [IsDomain D]
    [IsGCDMonoid D] [CharZero D] (F : Finset D[X]) :
    (∀ B : Finset D[X], F.IsSquarefreeBasis B →
        (∀ b ∈ B, b.discr ≠ 0) ∧ (∀ A ⊆ B, (∏ b ∈ A, b).discr ≠ 0)) ∧
      ∃ B : Finset D[X], F.IsIrreducibleBasis B ∧ F.IsSquarefreeBasis B := by
  refine ⟨fun B hB ↦ ⟨fun b hb ↦ hB.discr_ne_zero hb, fun A hA ↦ hB.discr_prod_ne_zero hA⟩, ?_⟩
  obtain ⟨B, hB⟩ := Finset.exists_isIrreducibleBasis F
  exact ⟨B, hB, hB.isSquarefreeBasis⟩

/-- **Invariance of resultant vanishing locus under removing repeated factors** (Remark 2.1):
under any homomorphism `φ : D →+* L` into a field `L` not annihilating `c, c'`, the specialized
resultant of `C c * ∏ b ∈ B, b ^ e b` and `C c' * ∏ b ∈ B, b ^ e' b` vanishes if and only if
`φ (b.resultant b') = 0` for some `b, b' ∈ B` with `0 < e b` and `0 < e' b'`, independently of
multiplicities. -/
theorem map_resultant_prod_basis_eq_zero_iff {D L : Type*} [CommRing D] [IsDomain D]
    [IsGCDMonoid D] [Field L] (φ : D →+* L) {F B : Finset D[X]} (hB : F.IsSquarefreeBasis B)
    {c c' : D} (hc : c ≠ 0) (hc' : c' ≠ 0) (hφc : φ c ≠ 0) (hφc' : φ c' ≠ 0)
    (e e' : D[X] → ℕ) :
    φ ((Polynomial.C c * ∏ b ∈ B, b ^ e b).resultant
        (Polynomial.C c' * ∏ b ∈ B, b ^ e' b)) = 0 ↔
      ∃ b ∈ B, ∃ b' ∈ B, 0 < e b ∧ 0 < e' b' ∧ φ (b.resultant b') = 0 := by
  have hdec := (resultant_prod_basis_eq hB hc hc' e e').1
  rw [hdec, map_mul, map_mul, map_pow, map_pow, map_prod]
  have hscalar : φ c ^ (Polynomial.C c' * ∏ b ∈ B, b ^ e' b).natDegree *
      φ c' ^ (Polynomial.C c * ∏ b ∈ B, b ^ e b).natDegree ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hφc) (pow_ne_zero _ hφc')
  rw [mul_eq_zero, or_iff_right hscalar, Finset.prod_eq_zero_iff]
  simp only [map_prod, Finset.prod_eq_zero_iff, map_pow, pow_eq_zero_iff']
  constructor
  · rintro ⟨b, hb, b', hb', h0, hne⟩
    have h1 : 0 < e b := Nat.pos_of_ne_zero (left_ne_zero_of_mul hne)
    have h2 : 0 < e' b' := Nat.pos_of_ne_zero (right_ne_zero_of_mul hne)
    exact ⟨b, hb, b', hb', h1, h2, h0⟩
  · rintro ⟨b, hb, b', hb', he, he', h0⟩
    exact ⟨b, hb, b', hb', h0, mul_ne_zero (ne_of_gt he) (ne_of_gt he')⟩

/-! ### Section 2.3: Multivariate Resultants -/

/-- **Definition 2.2**: `T ∈ ℤ[A]` is an inertia form for the generic
homogeneous polynomials `F₁, …, Fᵣ` of degrees `d` in `n` variables if `x_i^τ * T` lies in the
ideal generated by `F₁, …, Fᵣ` for some `i` and `τ`. -/
theorem isInertiaForm_def_iff {r n : ℕ} (d : Fin r → ℕ)
    (T : MvPolynomial (MvPolynomial.GenericHomogeneousIdx n d) ℤ) :
    MvPolynomial.IsInertiaForm d T ↔
      ∃ (i : Fin n) (τ : ℕ),
        MvPolynomial.X i ^ τ * MvPolynomial.C T ∈
          Ideal.span (Set.range (MvPolynomial.genericHomogeneousPoly n d)) :=
  MvPolynomial.isInertiaForm_iff d T

/-- **Van der Waerden's primality theorem** (Section 2.3): for `n > 0` and any degree tuple
`d : Fin r → ℕ`, the inertia form ideal `inertiaFormIdeal n d hn` is a prime ideal of `ℤ[A]`. -/
theorem inertiaFormIdeal_isPrime {r n : ℕ} (d : Fin r → ℕ) (hn : 0 < n) :
    (MvPolynomial.inertiaFormIdeal n d hn).IsPrime :=
  MvPolynomial.isPrime_inertiaFormIdeal d hn

/-- **Van der Waerden's resultant-system vanishing theorem** (Section 2.3) over
`AlgebraicClosure K`. -/
theorem inertiaFormIdeal_vanishing_iff {K : Type*} [Field K] {r n : ℕ} {d : Fin r → ℕ}
    (hn : 0 < n) {F : Fin r → MvPolynomial (Fin n) K} (hF : ∀ k, (F k).IsHomogeneous (d k)) :
    (∀ T ∈ MvPolynomial.inertiaFormIdeal n d hn,
        MvPolynomial.specializeHomogeneousCoeff d F T = 0) ↔
      ∃ x : Fin n → AlgebraicClosure K, x ≠ 0 ∧ ∀ k, MvPolynomial.aeval x (F k) = 0 :=
  MvPolynomial.forall_specialize_inertiaForm_eq_zero_iff (L := AlgebraicClosure K) hn hF

/-- **Van der Waerden's resultant-system vanishing theorem** (Section 2.3) phrased literally in
terms of existence of a nontrivial zero in *some* field extension `L` of `K`. -/
theorem inertiaFormIdeal_vanishing_iff_exists_extension {K : Type u} [Field K] {r n : ℕ}
    {d : Fin r → ℕ} (hn : 0 < n) {F : Fin r → MvPolynomial (Fin n) K}
    (hF : ∀ k, (F k).IsHomogeneous (d k)) :
    (∀ T ∈ MvPolynomial.inertiaFormIdeal n d hn,
        MvPolynomial.specializeHomogeneousCoeff d F T = 0) ↔
      ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
        ∃ x : Fin n → L, x ≠ 0 ∧ ∀ k, MvPolynomial.aeval x (F k) = 0 := by
  constructor
  · intro h
    obtain ⟨x, hx0, hxk⟩ := (inertiaFormIdeal_vanishing_iff hn hF).mp h
    exact ⟨AlgebraicClosure K, inferInstance, inferInstance, x, hx0, hxk⟩
  · rintro ⟨L, _, _, x, hx0, hxk⟩ T hT
    obtain ⟨i, hxi⟩ : ∃ i : Fin n, x i ≠ 0 := by
      by_contra! hall
      exact hx0 (funext hall)
    obtain ⟨τ, hτ⟩ := (MvPolynomial.isInertiaForm_iff_forall_var hn).mp
      ((MvPolynomial.mem_inertiaFormIdeal_iff hn).mp hT) i
    let φ := MvPolynomial.specializeHomogeneousCoeff d F
    let ev : MvPolynomial (Fin n) (MvPolynomial (MvPolynomial.GenericHomogeneousIdx n d) ℤ) →+*
        L :=
      (MvPolynomial.aeval x).toRingHom.comp (MvPolynomial.map φ)
    have hev0 : ev (MvPolynomial.X i ^ τ * MvPolynomial.C T) = 0 := by
      rw [← RingHom.mem_ker]
      refine Ideal.span_le.mpr ?_ hτ
      rintro _ ⟨k, rfl⟩
      change MvPolynomial.aeval x
        (MvPolynomial.map φ (MvPolynomial.genericHomogeneousPoly n d k)) = 0
      rw [MvPolynomial.map_specializeHomogeneousCoeff_genericHomogeneousPoly (hF k), hxk k]
    have hev_lhs : ev (MvPolynomial.X i ^ τ * MvPolynomial.C T) =
        x i ^ τ * algebraMap K L (φ T) := by
      change MvPolynomial.aeval x (MvPolynomial.map φ (MvPolynomial.X i ^ τ * MvPolynomial.C T)) =
        _
      simp
    rw [hev_lhs, mul_eq_zero] at hev0
    exact (RingHom.injective (algebraMap K L))
      ((hev0.resolve_left (pow_ne_zero τ hxi)).trans (map_zero _).symm)

/-- **Proposition 2.3** (`[McCallumWinkler2018a, Prop. 5]`): for `n > 0` and positive degrees
`d : Fin n → ℕ`, `inertiaFormIdeal n d hn` is a nonzero principal ideal of `ℤ[A]` generated by
`R = genericMultivariateResultant hn d hd ≠ 0`. -/
theorem genericMultivariateResultant_principal_and_ne_zero {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ)
    (hd : ∀ k, 0 < d k) :
    MvPolynomial.inertiaFormIdeal n d hn ≠ ⊥ ∧
      (MvPolynomial.inertiaFormIdeal n d hn).IsPrincipal ∧
      MvPolynomial.genericMultivariateResultant hn d hd ≠ 0 ∧
      Ideal.span {MvPolynomial.genericMultivariateResultant hn d hd} =
        MvPolynomial.inertiaFormIdeal n d hn :=
  ⟨MvPolynomial.inertiaFormIdeal_ne_bot hn d,
    MvPolynomial.isPrincipal_inertiaFormIdeal hn hd,
    MvPolynomial.genericMultivariateResultant_ne_zero hn d hd,
    MvPolynomial.span_genericMultivariateResultant hn d hd⟩

/-- **Proposition 2.3 uniqueness up to sign**: a polynomial `R' ∈ ℤ[A]` generates
`inertiaFormIdeal n d hn` if and only if `R' = R` or `R' = -R`, where
`R = genericMultivariateResultant hn d hd`. -/
theorem genericMultivariateResultant_unique_up_to_sign {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ)
    (hd : ∀ k, 0 < d k)
    (R' : MvPolynomial (MvPolynomial.GenericHomogeneousIdx n d) ℤ) :
    Ideal.span {R'} = MvPolynomial.inertiaFormIdeal n d hn ↔
      R' = MvPolynomial.genericMultivariateResultant hn d hd ∨
        R' = -MvPolynomial.genericMultivariateResultant hn d hd := by
  rw [← MvPolynomial.span_genericMultivariateResultant hn d hd,
    Ideal.span_singleton_eq_span_singleton,
    MvPolynomial.associated_genericMultivariateResultant_iff hn d hd]

/-- **Proposition 2.4** (`[McCallumWinkler2018a, Prop. 6]`): for homogeneous polynomials
`F : Fin n → MvPolynomial (Fin n) K` of positive degrees `d`, `homogeneousResultant hn d hd F = 0`
if and only if `F` has a common nontrivial zero in `AlgebraicClosure K`. -/
theorem homogeneousResultant_vanishing_iff_algClosure {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    {d : Fin n → ℕ} (hd : ∀ k, 0 < d k) {F : Fin n → MvPolynomial (Fin n) K}
    (hF : ∀ k, (F k).IsHomogeneous (d k)) :
    MvPolynomial.homogeneousResultant hn d hd F = 0 ↔
      ∃ x : Fin n → AlgebraicClosure K, x ≠ 0 ∧ ∀ i, MvPolynomial.aeval x (F i) = 0 :=
  MvPolynomial.homogeneousResultant_eq_zero_iff (L := AlgebraicClosure K) hn hd hF

/-- **Proposition 2.4** (`[McCallumWinkler2018a, Prop. 6]`) in any given algebraically closed
extension `L` of `K`. -/
theorem homogeneousResultant_vanishing_iff_of_isAlgClosed {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsAlgClosed L] {n : ℕ} (hn : 0 < n) {d : Fin n → ℕ} (hd : ∀ k, 0 < d k)
    {F : Fin n → MvPolynomial (Fin n) K} (hF : ∀ k, (F k).IsHomogeneous (d k)) :
    MvPolynomial.homogeneousResultant hn d hd F = 0 ↔
      ∃ x : Fin n → L, x ≠ 0 ∧ ∀ i, MvPolynomial.aeval x (F i) = 0 :=
  MvPolynomial.homogeneousResultant_eq_zero_iff (L := L) hn hd hF

/-- **Proposition 2.4** (`[McCallumWinkler2018a, Prop. 6]`) phrased literally as existence of a
nontrivial zero in *some* field extension `L` of `K`. -/
theorem homogeneousResultant_vanishing_iff_exists_extension {K : Type u} [Field K] {n : ℕ}
    (hn : 0 < n) {d : Fin n → ℕ} (hd : ∀ k, 0 < d k) {F : Fin n → MvPolynomial (Fin n) K}
    (hF : ∀ k, (F k).IsHomogeneous (d k)) :
    MvPolynomial.homogeneousResultant hn d hd F = 0 ↔
      ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
        ∃ x : Fin n → L, x ≠ 0 ∧ ∀ i, MvPolynomial.aeval x (F i) = 0 := by
  rw [← inertiaFormIdeal_vanishing_iff_exists_extension hn hF]
  constructor
  · intro h0 T hT
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp
      (MvPolynomial.span_genericMultivariateResultant hn d hd ▸ hT)
    rw [MvPolynomial.homogeneousResultant_def] at h0
    rw [map_mul, h0, zero_mul]
  · intro hall
    rw [MvPolynomial.homogeneousResultant_def]
    exact hall _ (MvPolynomial.genericMultivariateResultant_mem_inertiaFormIdeal hn d hd)

/-- Compatibility of `MvPolynomial.leadingForm` with coefficient-ring homomorphisms. -/
theorem leadingForm_map {σ R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (d : ℕ) (p : MvPolynomial σ R) :
    MvPolynomial.map φ (MvPolynomial.leadingForm d p) =
      MvPolynomial.leadingForm d (MvPolynomial.map φ p) :=
  MvPolynomial.map_leadingForm φ d p

/-- Compatibility of `MvPolynomial.projHomogenize` with coefficient-ring homomorphisms when the
homogenization degree is fixed at `d`. -/
theorem projHomogenize_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (m d : ℕ) (p : MvPolynomial (Fin m) R) :
    MvPolynomial.map φ (MvPolynomial.projHomogenize m d p) =
      MvPolynomial.projHomogenize m d (MvPolynomial.map φ p) := by
  rw [MvPolynomial.projHomogenize_def, MvPolynomial.projHomogenize_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, MvPolynomial.map_X, ← MvPolynomial.leadingForm_def,
    ← MvPolynomial.leadingForm_def, MvPolynomial.map_leadingForm, MvPolynomial.map_rename]

/-- Specialization of `MvPolynomial.affineMultivariateResultant` along `MvPolynomial.aeval β` for
parameter tuple `β : Fin s → L`. -/
theorem aeval_multivariateResultant {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    {s m : ℕ} (d : Fin (m + 1) → ℕ) (hd : ∀ i, 0 < d i)
    (f : Fin (m + 1) → MvPolynomial (Fin m) (MvPolynomial (Fin s) K)) (β : Fin s → L) :
    MvPolynomial.aeval β (MvPolynomial.affineMultivariateResultant d hd f) =
      MvPolynomial.affineMultivariateResultant d hd
        fun i ↦ MvPolynomial.map (MvPolynomial.aeval β).toRingHom (f i) :=
  MvPolynomial.map_affineMultivariateResultant (MvPolynomial.aeval β).toRingHom d hd f

/-- Specialization of `MvPolynomial.affineMultivariateResultant` along `MvPolynomial.eval β` for
`β : Fin s → K`. -/
theorem eval_multivariateResultant {K : Type*} [Field K] {s m : ℕ}
    (d : Fin (m + 1) → ℕ) (hd : ∀ i, 0 < d i)
    (f : Fin (m + 1) → MvPolynomial (Fin m) (MvPolynomial (Fin s) K)) (β : Fin s → K) :
    MvPolynomial.eval β (MvPolynomial.affineMultivariateResultant d hd f) =
      MvPolynomial.affineMultivariateResultant d hd
        fun i ↦ MvPolynomial.map (MvPolynomial.eval β) (f i) :=
  MvPolynomial.map_affineMultivariateResultant (MvPolynomial.eval β) d hd f

private lemma totalDegree_map_le' {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) : (MvPolynomial.map φ p).totalDegree ≤ p.totalDegree := by
  classical
  refine Finset.sup_le fun s hs ↦ MvPolynomial.le_totalDegree ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hs
  exact MvPolynomial.mem_support_iff.mpr fun h ↦ hs (by rw [h, map_zero])

/-- **Proposition 2.5** (`[McCallum1999b, Theorem 2.4]`) over an algebraically closed extension
`L` of `K`: for `f : Fin (m + 1) → MvPolynomial (Fin m) (MvPolynomial (Fin s) K)` of total
degrees `≤ d i` (`d i > 0`) and `β : Fin s → L`, the specialized multivariate resultant vanishes
if and only if either the specialized leading forms `H_{i, dᵢ}(β, x)` have a common nontrivial zero
in `Fin m → L` or the specialized inhomogeneous polynomials `fᵢ(β, x)` have a common zero in
`Fin m → L`. -/
theorem multivariateResultant_aeval_eq_zero_iff {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsAlgClosed L] {s m : ℕ} {d : Fin (m + 1) → ℕ} (hd : ∀ i, 0 < d i)
    {f : Fin (m + 1) → MvPolynomial (Fin m) (MvPolynomial (Fin s) K)}
    (hf : ∀ i, (f i).totalDegree ≤ d i) (β : Fin s → L) :
    MvPolynomial.aeval β (MvPolynomial.affineMultivariateResultant d hd f) = 0 ↔
      (∃ x : Fin m → L, x ≠ 0 ∧
          ∀ i, MvPolynomial.eval x
            (MvPolynomial.map (MvPolynomial.aeval β).toRingHom
              (MvPolynomial.leadingForm (d i) (f i))) = 0) ∨
        (∃ x : Fin m → L,
          ∀ i, MvPolynomial.eval x
            (MvPolynomial.map (MvPolynomial.aeval β).toRingHom (f i)) = 0) := by
  let φ : MvPolynomial (Fin s) K →+* L := (MvPolynomial.aeval β).toRingHom
  have hdeg : ∀ i, (MvPolynomial.map φ (f i)).totalDegree ≤ d i := fun i ↦
    (totalDegree_map_le' φ (f i)).trans (hf i)
  rw [aeval_multivariateResultant,
    MvPolynomial.affineMultivariateResultant_eq_zero_iff (K := L) (L := L) hd hdeg]
  simp_rw [leadingForm_map, MvPolynomial.aeval_eq_eval]
  rfl

/-- **Proposition 2.5** (`[McCallum1999b, Theorem 2.4]`) over `AlgebraicClosure K` for
`β : Fin s → AlgebraicClosure K`. -/
theorem multivariateResultant_aeval_algClosure_eq_zero_iff {K : Type*} [Field K] {s m : ℕ}
    {d : Fin (m + 1) → ℕ} (hd : ∀ i, 0 < d i)
    {f : Fin (m + 1) → MvPolynomial (Fin m) (MvPolynomial (Fin s) K)}
    (hf : ∀ i, (f i).totalDegree ≤ d i) (β : Fin s → AlgebraicClosure K) :
    MvPolynomial.aeval β (MvPolynomial.affineMultivariateResultant d hd f) = 0 ↔
      (∃ x : Fin m → AlgebraicClosure K, x ≠ 0 ∧
          ∀ i, MvPolynomial.eval x
            (MvPolynomial.map (MvPolynomial.aeval β).toRingHom
              (MvPolynomial.leadingForm (d i) (f i))) = 0) ∨
        (∃ x : Fin m → AlgebraicClosure K,
          ∀ i, MvPolynomial.eval x
            (MvPolynomial.map (MvPolynomial.aeval β).toRingHom (f i)) = 0) :=
  multivariateResultant_aeval_eq_zero_iff hd hf β

/-- **Proposition 2.5** specialized directly to the exact total degrees `d i = (f i).totalDegree`
when `∀ i, 0 < (f i).totalDegree`. -/
theorem multivariateResultant_totalDegree_aeval_eq_zero_iff {K : Type*} [Field K] {s m : ℕ}
    {f : Fin (m + 1) → MvPolynomial (Fin m) (MvPolynomial (Fin s) K)}
    (hd : ∀ i, 0 < (f i).totalDegree) (β : Fin s → AlgebraicClosure K) :
    MvPolynomial.aeval β
        (MvPolynomial.affineMultivariateResultant (fun i ↦ (f i).totalDegree) hd f) = 0 ↔
      (∃ x : Fin m → AlgebraicClosure K, x ≠ 0 ∧
          ∀ i, MvPolynomial.eval x
            (MvPolynomial.map (MvPolynomial.aeval β).toRingHom
              (MvPolynomial.leadingForm (f i).totalDegree (f i))) = 0) ∨
        (∃ x : Fin m → AlgebraicClosure K,
          ∀ i, MvPolynomial.eval x
            (MvPolynomial.map (MvPolynomial.aeval β).toRingHom (f i)) = 0) :=
  multivariateResultant_aeval_algClosure_eq_zero_iff hd (fun _ ↦ le_rfl) β

/-- **Proposition 2.5** for base-field parameter tuples `β : Fin s → K` using
`MvPolynomial.eval β`. -/
theorem multivariateResultant_eval_eq_zero_iff {K : Type*} [Field K] {s m : ℕ}
    {d : Fin (m + 1) → ℕ} (hd : ∀ i, 0 < d i)
    {f : Fin (m + 1) → MvPolynomial (Fin m) (MvPolynomial (Fin s) K)}
    (hf : ∀ i, (f i).totalDegree ≤ d i) (β : Fin s → K) :
    MvPolynomial.eval β (MvPolynomial.affineMultivariateResultant d hd f) = 0 ↔
      (∃ x : Fin m → AlgebraicClosure K, x ≠ 0 ∧
          ∀ i, MvPolynomial.aeval x
            (MvPolynomial.map (MvPolynomial.eval β)
              (MvPolynomial.leadingForm (d i) (f i))) = 0) ∨
        (∃ x : Fin m → AlgebraicClosure K,
          ∀ i, MvPolynomial.aeval x (MvPolynomial.map (MvPolynomial.eval β) (f i)) = 0) := by
  let β' : Fin s → AlgebraicClosure K := fun i ↦ algebraMap K (AlgebraicClosure K) (β i)
  have hcomp :
      (MvPolynomial.aeval β').toRingHom =
        (algebraMap K (AlgebraicClosure K)).comp (MvPolynomial.eval β) := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
    · simp
    · simp [β']
  have hmap : ∀ p : MvPolynomial (Fin m) (MvPolynomial (Fin s) K),
      MvPolynomial.map (algebraMap K (AlgebraicClosure K))
          (MvPolynomial.map (MvPolynomial.eval β) p) =
        MvPolynomial.map (MvPolynomial.aeval β').toRingHom p := fun p ↦ by
    rw [MvPolynomial.map_map, hcomp]
  have heval_map : ∀ (x : Fin m → AlgebraicClosure K)
      (p : MvPolynomial (Fin m) (MvPolynomial (Fin s) K)),
      MvPolynomial.aeval x (MvPolynomial.map (MvPolynomial.eval β) p) =
        MvPolynomial.eval x (MvPolynomial.map (MvPolynomial.aeval β').toRingHom p) := by
    intro x p
    rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map, hmap p]
  have hzero : MvPolynomial.eval β (MvPolynomial.affineMultivariateResultant d hd f) = 0 ↔
      MvPolynomial.aeval β' (MvPolynomial.affineMultivariateResultant d hd f) = 0 := by
    have h := RingHom.congr_fun hcomp (MvPolynomial.affineMultivariateResultant d hd f)
    change MvPolynomial.aeval β' (MvPolynomial.affineMultivariateResultant d hd f) =
      algebraMap K (AlgebraicClosure K)
        (MvPolynomial.eval β (MvPolynomial.affineMultivariateResultant d hd f)) at h
    rw [h]
    exact (map_eq_zero_iff (algebraMap K (AlgebraicClosure K))
      (RingHom.injective (algebraMap K (AlgebraicClosure K)))).symm
  rw [hzero, multivariateResultant_aeval_algClosure_eq_zero_iff hd hf β']
  simp_rw [heval_map]

/-- Projective geometric interpretation of Proposition 2.5 (lines 214–216): for the specialized
homogenizations `F_i = projHomogenize m (d i) (map (aeval β) (f i))`, case (a) corresponds to
zeros `(0, x)` on the hyperplane at infinity `x₀ = 0`, while case (b) corresponds to affine zeros
`(1, x)` on the chart `x₀ = 1`. -/
theorem projHomogenize_infinity_and_affine_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {s m : ℕ} (d : Fin (m + 1) → ℕ)
    (f : Fin (m + 1) → MvPolynomial (Fin m) (MvPolynomial (Fin s) K))
    (hf : ∀ i, (f i).totalDegree ≤ d i) (β : Fin s → L) (x : Fin m → L) (i : Fin (m + 1)) :
    let φ : MvPolynomial (Fin s) K →+* L := (MvPolynomial.aeval β).toRingHom
    let F := fun k ↦ MvPolynomial.projHomogenize m (d k) (MvPolynomial.map φ (f k))
    (MvPolynomial.eval (Fin.cons 0 x) (F i) =
        MvPolynomial.eval x (MvPolynomial.map φ (MvPolynomial.leadingForm (d i) (f i)))) ∧
      (MvPolynomial.eval (Fin.cons 1 x) (F i) =
        MvPolynomial.eval x (MvPolynomial.map φ (f i))) := by
  intro φ F
  refine ⟨?_, ?_⟩
  · dsimp only [F]
    rw [MvPolynomial.eval_cons_zero_projHomogenize, MvPolynomial.map_leadingForm]
  · dsimp only [F]
    exact MvPolynomial.eval_projHomogenize_cons_one ((totalDegree_map_le' φ (f i)).trans (hf i)) x

private lemma totalDegree_sum_le' {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (g : ι → MvPolynomial σ R) {n : ℕ} (hg : ∀ i ∈ s, (g i).totalDegree ≤ n) :
    (∑ i ∈ s, g i).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hg a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))

/-- Reduction of Proposition 2.5 to Section 2.1 when `m = 1` (`n = 2`): for two univariate
polynomials `f₀, f₁ ∈ (K[y])[x]` of positive degrees `d₀, d₁`, viewing them in
`MvPolynomial (Fin 1) (K[y])`, the `m = 1` multivariate resultant vanishes at `β : Fin s → L` if
and only if `f₀(β, x)` and `f₁(β, x)` share a root in `L` or both leading coefficients vanish at
`β`. -/
theorem multivariateResultant_fin_one_vanishing_iff {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsAlgClosed L] {s : ℕ} {f₀ f₁ : Polynomial (MvPolynomial (Fin s) K)}
    (hd₀ : 0 < f₀.natDegree) (hd₁ : 0 < f₁.natDegree) (β : Fin s → L) :
    let toMv : Polynomial (MvPolynomial (Fin s) K) →
        MvPolynomial (Fin 1) (MvPolynomial (Fin s) K) :=
      fun p ↦ Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) p
    let d : Fin 2 → ℕ := ![f₀.natDegree, f₁.natDegree]
    let hd : ∀ i : Fin 2, 0 < d i := fun i ↦ by fin_cases i <;> assumption
    MvPolynomial.aeval β
        (MvPolynomial.affineMultivariateResultant d hd ![toMv f₀, toMv f₁]) = 0 ↔
      (∃ x : L,
          (f₀.map (MvPolynomial.aeval β).toRingHom).eval x = 0 ∧
            (f₁.map (MvPolynomial.aeval β).toRingHom).eval x = 0) ∨
        (MvPolynomial.aeval β f₀.leadingCoeff = 0 ∧
          MvPolynomial.aeval β f₁.leadingCoeff = 0) := by
  intro toMv d hd
  let φ : MvPolynomial (Fin s) K →+* L := (MvPolynomial.aeval β).toRingHom
  have htoMv_deg : ∀ p : Polynomial (MvPolynomial (Fin s) K),
      (toMv p).totalDegree ≤ p.natDegree := by
    intro p
    rw [show toMv p = ∑ i ∈ Finset.range (p.natDegree + 1),
        MvPolynomial.C (p.coeff i) * MvPolynomial.X 0 ^ i by
      dsimp only [toMv]
      rw [Polynomial.eval₂_eq_sum_range]]
    refine totalDegree_sum_le' _ _ fun i hi ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    refine (add_le_add (MvPolynomial.totalDegree_C _).le
      (MvPolynomial.totalDegree_pow _ _)).trans ?_
    simp only [MvPolynomial.totalDegree_X, mul_one, zero_add]
    exact Finset.mem_range_succ_iff.mp hi
  have htoMv_lead : ∀ p : Polynomial (MvPolynomial (Fin s) K),
      MvPolynomial.leadingForm p.natDegree (toMv p) =
        MvPolynomial.C p.leadingCoeff * MvPolynomial.X 0 ^ p.natDegree := by
    intro p
    rw [MvPolynomial.leadingForm_def]
    dsimp only [toMv]
    rw [Polynomial.eval₂_eq_sum_range, map_sum, Finset.sum_eq_single p.natDegree]
    · have hhom :
          (MvPolynomial.C (p.coeff p.natDegree) *
              (MvPolynomial.X 0 : MvPolynomial (Fin 1) (MvPolynomial (Fin s) K)) ^
                p.natDegree).IsHomogeneous p.natDegree := by
        simpa using (MvPolynomial.isHomogeneous_C _ (p.coeff p.natDegree)).mul
          (MvPolynomial.isHomogeneous_X_pow (0 : Fin 1) p.natDegree)
      rw [MvPolynomial.homogeneousComponent_eq_self hhom, Polynomial.leadingCoeff]
    · intro i hi hne
      have hi_lt : i < p.natDegree := lt_of_le_of_ne (Finset.mem_range_succ_iff.mp hi) hne
      have hdeg_lt :
          (MvPolynomial.C (p.coeff i) *
              (MvPolynomial.X 0 : MvPolynomial (Fin 1) (MvPolynomial (Fin s) K)) ^
                i).totalDegree < p.natDegree := by
        refine lt_of_le_of_lt ((MvPolynomial.totalDegree_mul _ _).trans ?_) hi_lt
        refine (add_le_add (MvPolynomial.totalDegree_C _).le
          (MvPolynomial.totalDegree_pow _ _)).trans_eq ?_
        simp
      exact MvPolynomial.homogeneousComponent_eq_zero p.natDegree _ hdeg_lt
    · intro h
      exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
  have htoMv_eval : ∀ (p : Polynomial (MvPolynomial (Fin s) K)) (x : L),
      MvPolynomial.eval (fun _ ↦ x) (MvPolynomial.map φ (toMv p)) = (p.map φ).eval x := by
    intro p x
    let ψ : MvPolynomial (Fin 1) (MvPolynomial (Fin s) K) →+* L :=
      (MvPolynomial.eval (fun _ ↦ x)).comp (MvPolynomial.map φ)
    have hcomp_C : ψ.comp MvPolynomial.C = φ := by
      refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun j ↦ ?_)
      · simp [ψ]
      · simp [ψ]
    have hψ : ψ (toMv p) = Polynomial.eval₂ φ x p := by
      dsimp only [toMv]
      rw [Polynomial.hom_eval₂, hcomp_C]
      simp [ψ]
    change ψ (toMv p) = (p.map φ).eval x
    rw [hψ, Polynomial.eval_map]
  have hf_le : ∀ i : Fin 2, ((![toMv f₀, toMv f₁] : Fin 2 → _) i).totalDegree ≤ d i := fun i ↦ by
    fin_cases i <;> exact htoMv_deg _
  rw [multivariateResultant_aeval_eq_zero_iff hd hf_le β]
  constructor
  · rintro (⟨x, hx0, hlead⟩ | ⟨x, haff⟩)
    · right
      have hx0' : x 0 ≠ 0 := fun h ↦ hx0 (funext fun j ↦ by fin_cases j; exact h)
      have hlead0 := hlead 0
      have hlead1 := hlead 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, d, htoMv_lead, map_mul, map_pow,
        MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.eval_C,
        MvPolynomial.eval_X] at hlead0 hlead1
      exact ⟨(mul_eq_zero.mp hlead0).resolve_right (pow_ne_zero _ hx0'),
        (mul_eq_zero.mp hlead1).resolve_right (pow_ne_zero _ hx0')⟩
    · left
      have hx_const : x = fun _ ↦ x 0 := funext fun j ↦ by fin_cases j; rfl
      refine ⟨x 0, ?_, ?_⟩
      · have h0 : MvPolynomial.eval (fun _ ↦ x 0) (MvPolynomial.map φ (toMv f₀)) = 0 := by
          simpa [φ, ← hx_const] using haff 0
        rwa [← htoMv_eval f₀ (x 0)]
      · have h1 : MvPolynomial.eval (fun _ ↦ x 0) (MvPolynomial.map φ (toMv f₁)) = 0 := by
          simpa [φ, ← hx_const] using haff 1
        rwa [← htoMv_eval f₁ (x 0)]
  · rintro (⟨x, hx0, hx1⟩ | ⟨ha, hb⟩)
    · right
      refine ⟨fun _ ↦ x, fun i ↦ ?_⟩
      fin_cases i
      · change MvPolynomial.eval (fun _ ↦ x) (MvPolynomial.map φ (toMv f₀)) = 0
        rw [htoMv_eval]; exact hx0
      · change MvPolynomial.eval (fun _ ↦ x) (MvPolynomial.map φ (toMv f₁)) = 0
        rw [htoMv_eval]; exact hx1
    · left
      refine ⟨fun _ ↦ (1 : L), fun h ↦ one_ne_zero (congrFun h 0), fun i ↦ ?_⟩
      fin_cases i <;> simp [d, htoMv_lead, ha, hb]

end Papers.arxiv_2312_16210
