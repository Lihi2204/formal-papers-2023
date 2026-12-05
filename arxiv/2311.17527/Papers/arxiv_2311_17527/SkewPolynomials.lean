module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Ou-azzou, Mustapha Najmeddine, Nuh
   Aydin, "On $(n,\sigma)-$equivalence relation between skew constacyclic codes",
   arXiv:2311.17527 (v1), https://arxiv.org/abs/2311.17527. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2311.17527/README.md.
-/

public import PaperLib.Algebra.OreExtension.Basic
public import PaperLib.Algebra.OreExtension.Division
public import PaperLib.Algebra.OreExtension.Factorization
public import PaperLib.Algebra.OreExtension.Opposite
public import PaperLib.Algebra.OreExtension.VariableChange
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import Mathlib.Algebra.Field.Opposite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Skew Polynomial Rings, Ore's Properties, and Lam–Leroy Right Evaluation

Foundational theory of univariate skew polynomial rings `F[x, σ]` without derivation
(`SkewPoly F σ`), Ore's structural properties over fields and finite fields, Lam–Leroy truncated
norms and right evaluation, and the variable-scaling automorphism `x ↦ α x`.

## Main declarations

* `twistAlgHom`, `SkewPoly`: the skew polynomial ring `F[x, σ]` defined as
  `TauCeti.OreExtension (twistAlgHom σ) 0`.
* `fixedSubfield`, `centerEmbed`, `skewPoly_mul_comm_iff`, `mem_center_skewPoly_iff`,
  `range_centerEmbed_eq_center`, `twoSided_centerEmbed_mul_X_pow`,
  `twoSidedIdeal_skewPoly_eq_span`, `rightDivMod_skewPoly`, `leftDivMod_skewPoly`,
  `existsUnique_monic_leftIdeal_gen`: Ore's commutativity, center, two-sided ideal, right/left
  Euclidean division, and principal left ideal theorems.
* `skewNorm`, `qBracket`, `rightEval`, `skewNorm_eq_pow_qBracket`, `rightEval_spec`,
  `rightEval_eq_sum`, `rightEval_eq_sum_qBracket`, `rightEval_C_mul_X_pow_sub_C`,
  `rightDvd_X_sub_C_iff_rightEval`: Lam–Leroy truncated skew norms `N_i(α)`, `q`-brackets
  `[i]_s`, right evaluation `f(a)`, remainder theorem, and linear right-factor criterion.
* `skewPolyScaleAlgEquiv`: the `ℕ`-algebra automorphism `f(x) ↦ f(α x)` of `SkewPoly F σ` for
  `α : Fˣ`.

## Source correspondence

* `main.tex` (`arXiv:2311.17527v1`, Section 2, `\label{S2}`,
  lines 166–205):
  * Skew polynomial ring `F_q[x, σ]` with `x a = σ(a) x`: `SkewPoly`, `skewPoly_X_mul_C`.
  * Proposition 1 (`\label{PPP.1}`, Ore 1933, lines 173–181):
    * Item 1: `skewPoly_mul_comm_iff`.
    * Item 2: `fixedSubfield`, `centerEmbed`, `mem_center_skewPoly_iff`,
      `range_centerEmbed_eq_center`.
    * Item 3: `twoSided_centerEmbed_mul_X_pow`, `twoSidedIdeal_skewPoly_eq_span`.
    * Item 4: `rightDivMod_skewPoly`, `leftDivMod_skewPoly`, `existsUnique_monic_leftIdeal_gen`.
  * Definition 2 (`\label{def.2}`, lines 184–187) and equations (1)–(3) (`\label{e1}`,
    `\label{Eqsigma}`, lines 188–205): `skewNorm`, `qBracket`, `skewNorm_eq_pow_qBracket`,
    `rightEval`, `rightEval_spec`, `rightEval_eq_sum`, `rightEval_eq_sum_qBracket`,
    `rightEval_C_mul_X_pow_sub_C`, `rightDvd_X_sub_C_iff_rightEval`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_17527

open TauCeti.OreExtension

/-! ### Skew polynomial ring `F[x, σ]` -/

section SkewPolyBasic

/-- A ring automorphism `σ : F ≃+* F` viewed as an `ℕ`-algebra endomorphism of `F`. -/
def twistAlgHom {F : Type*} [Semiring F] (σ : F ≃+* F) : F →ₐ[ℕ] F where
  __ := σ.toRingHom
  commutes' n := by simp

/-- Evaluation of `twistAlgHom σ`. -/
@[simp, grind =]
theorem twistAlgHom_apply {F : Type*} [Semiring F] (σ : F ≃+* F) (a : F) :
    twistAlgHom σ a = σ a :=
  rfl

/-- Iterates of `twistAlgHom σ` agree with iterates of `σ`. -/
@[simp]
theorem twistAlgHom_iterate {F : Type*} [Semiring F] (σ : F ≃+* F) (n : ℕ) (a : F) :
    ((twistAlgHom σ : F → F)^[n]) a = (σ^[n]) a :=
  rfl

/-- The skew polynomial ring `F[x, σ]` without derivation over a semiring `F` twisted by
`σ : F ≃+* F`, with multiplication determined by `X * C a = C (σ a) * X`. -/
abbrev SkewPoly (F : Type*) [Semiring F] (σ : F ≃+* F) :=
  TauCeti.OreExtension (twistAlgHom σ) 0

variable {F : Type*} [Semiring F] {σ : F ≃+* F}

/-- The defining skew commutation relation `X * C a = C (σ a) * X` in `SkewPoly F σ`. -/
@[simp]
theorem skewPoly_X_mul_C (a : F) :
    (X : SkewPoly F σ) * C a = C (σ a) * X :=
  X_mul_C_zero a

/-- Iterated skew commutation `X ^ n * C a = C ((σ^[n]) a) * X ^ n` in `SkewPoly F σ`. -/
theorem skewPoly_X_pow_mul_C (n : ℕ) (a : F) :
    (X : SkewPoly F σ) ^ n * C a = C ((σ^[n]) a) * X ^ n :=
  X_pow_mul_C_zero n a

/-- Twisted Cauchy multiplication formula in `SkewPoly F σ`. -/
theorem skewPoly_coeff_mul (p q : SkewPoly F σ) (n : ℕ) :
    coeff (p * q) n =
      ∑ ij ∈ Finset.antidiagonal n, coeff p ij.1 * (σ^[ij.1]) (coeff q ij.2) :=
  coeff_mul_zero_derivation p q n

/-- Constant coefficient of `X * p` in `SkewPoly F σ` is `0`. -/
theorem skewPoly_coeff_X_mul_zero (p : SkewPoly F σ) :
    coeff ((X : SkewPoly F σ) * p) 0 = 0 := by
  simp

/-- Higher coefficients of `X * p` in `SkewPoly F σ` satisfy
`coeff (X * p) (n + 1) = σ (coeff p n)`. -/
theorem skewPoly_coeff_X_mul_succ (p : SkewPoly F σ) (n : ℕ) :
    coeff ((X : SkewPoly F σ) * p) (n + 1) = σ (coeff p n) := by
  simp

/-- Constant coefficient of `p * X` in `SkewPoly F σ` is `0`. -/
@[simp]
theorem skewPoly_coeff_mul_X_zero (p : SkewPoly F σ) :
    coeff (p * (X : SkewPoly F σ)) 0 = 0 := by
  rw [skewPoly_coeff_mul]
  simp

/-- Higher coefficients of `p * X` in `SkewPoly F σ` satisfy `coeff (p * X) (n + 1) = coeff p n`. -/
@[simp]
theorem skewPoly_coeff_mul_X_succ (p : SkewPoly F σ) (n : ℕ) :
    coeff (p * (X : SkewPoly F σ)) (n + 1) = coeff p n := by
  rw [skewPoly_coeff_mul, Finset.sum_eq_single (n, 1)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    by_cases hj : j = 1
    · subst hj
      have hi : i = n := by omega
      subst hi
      exact absurd rfl hne
    · simp [coeff_X, hj]
  · intro hmem
    exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hmem

/-- Coefficient of `p * C a` in `SkewPoly F σ` is `coeff p n * (σ^[n]) a`. -/
@[simp]
theorem skewPoly_coeff_mul_C (p : SkewPoly F σ) (a : F) (n : ℕ) :
    coeff (p * C a) n = coeff p n * (σ^[n]) a := by
  rw [skewPoly_coeff_mul, Finset.sum_eq_single (n, 0)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    by_cases hj : j = 0
    · subst hj
      have hi : i = n := by omega
      subst hi
      exact absurd rfl hne
    · simp [coeff_C, hj]
  · intro hmem
    exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hmem

/-- Every skew polynomial `p : SkewPoly F σ` is the sum of `C (coeff p i) * X ^ i` over
`i ∈ Finset.range (p.natDegree + 1)`. -/
theorem skewPoly_eq_sum_range (p : SkewPoly F σ) :
    p = ∑ i ∈ Finset.range (p.natDegree + 1), C (coeff p i) * X ^ i := by
  simp_rw [C_mul_X_pow_eq_monomial]
  have hsub : ∑ i ∈ p.toFinsupp.support, monomial (σ := twistAlgHom σ) (δ := 0) i (coeff p i) =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        monomial (σ := twistAlgHom σ) (δ := 0) i (coeff p i) := by
    refine Finset.sum_subset (fun i hi ↦ ?_) (fun i _ hi ↦ ?_)
    · rw [Finset.mem_range, Nat.lt_succ_iff]
      exact le_natDegree_of_ne_zero (by simpa only [coeff_def] using Finsupp.mem_support_iff.mp hi)
    · have h0 : coeff p i = 0 := by
        simpa only [coeff_def, Finsupp.mem_support_iff, not_not] using hi
      ext m
      simp [h0]
  rw [← hsub, TauCeti.OreExtension.sum_monomial_eq]

end SkewPolyBasic

section SkewPolyRing

variable {F : Type*} [Ring F] {σ : F ≃+* F}

/-- Over a nontrivial ring `F`, `natDegree (X ^ n - C a) = n` for every `n > 0`. -/
@[simp]
theorem natDegree_X_pow_sub_C [Nontrivial F] {n : ℕ} (hn : 0 < n) (a : F) :
    (X ^ n - C a : SkewPoly F σ).natDegree = n := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · refine natDegree_le_iff.mpr fun j hj ↦ ?_
    rw [coeff_sub, X_pow_eq_monomial, coeff_monomial, coeff_C]
    simp [show n ≠ j by omega, show j ≠ 0 by omega]
  · rw [coeff_sub, X_pow_eq_monomial, coeff_monomial, coeff_C]
    simp [show n ≠ 0 by omega]

/-- Over a nontrivial ring `F`, `X ^ n - C a` is monic of degree `n` for every `n > 0`. -/
theorem monic_X_pow_sub_C [Nontrivial F] {n : ℕ} (hn : 0 < n) (a : F) :
    (X ^ n - C a : SkewPoly F σ).Monic := by
  rw [monic_iff, leadingCoeff_def, natDegree_X_pow_sub_C hn, coeff_sub, X_pow_eq_monomial,
    coeff_monomial, coeff_C]
  simp [show n ≠ 0 by omega]

/-- Over a nontrivial ring `F`, `X ^ n - C a ≠ 0` for every `n > 0`. -/
theorem X_pow_sub_C_ne_zero [Nontrivial F] {n : ℕ} (hn : 0 < n) (a : F) :
    (X ^ n - C a : SkewPoly F σ) ≠ 0 :=
  (monic_X_pow_sub_C hn a).ne_zero

end SkewPolyRing

/-! ### Proposition 1 (`\label{PPP.1}`): Ore's structural properties of `F[x, σ]` -/

section OreProperties

/-- Over a commutative semiring `F`, `SkewPoly F σ` is commutative if and only if
`σ = RingEquiv.refl F`. -/
theorem skewPoly_mul_comm_iff {F : Type*} [CommSemiring F] (σ : F ≃+* F) :
    (∀ p q : SkewPoly F σ, p * q = q * p) ↔ σ = RingEquiv.refl F := by
  rw [mul_comm_iff]
  refine ⟨fun ⟨_, hσ, _⟩ ↦ ?_, ?_⟩
  · ext a
    exact congrFun (congrArg DFunLike.coe hσ) a
  · rintro rfl
    refine ⟨fun a b ↦ mul_comm a b, ?_, rfl⟩
    ext a
    rfl

/-- The fixed subfield `Fix_σ(F) = {a ∈ F | σ(a) = a}` of a field automorphism `σ : F ≃+* F`. -/
def fixedSubfield {F : Type*} [Field F] (σ : F ≃+* F) : Subfield F where
  carrier := {a : F | σ a = a}
  zero_mem' := map_zero σ
  add_mem' {a b} ha hb := by
    change σ (a + b) = a + b
    rw [map_add, ha, hb]
  neg_mem' {a} ha := by
    change σ (-a) = -a
    rw [map_neg, ha]
  one_mem' := map_one σ
  mul_mem' {a b} ha hb := by
    change σ (a * b) = a * b
    rw [map_mul, ha, hb]
  inv_mem' {a} ha := by
    change σ a⁻¹ = a⁻¹
    rw [map_inv₀, ha]

/-- Membership in `fixedSubfield σ`. -/
@[simp, grind =]
theorem mem_fixedSubfield_iff {F : Type*} [Field F] {σ : F ≃+* F} {a : F} :
    a ∈ fixedSubfield σ ↔ σ a = a :=
  Iff.rfl

private lemma iterate_apply_eq_pow_apply {F : Type*} [Field F] (σ : F ≃+* F) (n : ℕ) (a : F) :
    (σ^[n]) a = (σ ^ n) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    exact congrArg σ ih

private lemma X_pow_orderOf_comm_C {F : Type*} [Field F] (σ : F ≃+* F) (a : F) :
    (X : SkewPoly F σ) ^ orderOf σ * C a = C a * X ^ orderOf σ := by
  rw [skewPoly_X_pow_mul_C]
  congr 2
  rw [iterate_apply_eq_pow_apply, pow_orderOf_eq_one]
  rfl

/-- The canonical central polynomial embedding `Fix_σ(F)[X] →+* SkewPoly F σ` sending `X ↦ X ^ s`
where `s = orderOf σ`. -/
def centerEmbed {F : Type*} [Field F] (σ : F ≃+* F) :
    Polynomial (fixedSubfield σ) →+* SkewPoly F σ where
  toFun h := Polynomial.eval₂
    ((CRingHom (σ := twistAlgHom σ) (δ := 0)).comp (fixedSubfield σ).subtype)
    ((X : SkewPoly F σ) ^ orderOf σ) h
  map_one' := Polynomial.eval₂_one _ _
  map_mul' p q := by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [add_mul, Polynomial.eval₂_add, Polynomial.eval₂_add, add_mul, hp₁, hp₂]
    | monomial n a =>
      rw [Polynomial.eval₂_monomial]
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ =>
        rw [mul_add, Polynomial.eval₂_add, Polynomial.eval₂_add, mul_add, hq₁, hq₂]
      | monomial m b =>
        rw [Polynomial.monomial_mul_monomial, Polynomial.eval₂_monomial,
          Polynomial.eval₂_monomial]
        simp only [RingHom.coe_comp, Function.comp_apply, CRingHom_eq_C, Subfield.coe_subtype,
          Subfield.coe_mul, C_mul]
        have hcomm : ((X : SkewPoly F σ) ^ orderOf σ) ^ n * C (b : F) =
            C (b : F) * ((X : SkewPoly F σ) ^ orderOf σ) ^ n := by
          induction n with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, mul_assoc, X_pow_orderOf_comm_C, ← mul_assoc, ih, mul_assoc]
        symm
        calc
          C (a : F) * ((X : SkewPoly F σ) ^ orderOf σ) ^ n *
              (C (b : F) * ((X : SkewPoly F σ) ^ orderOf σ) ^ m)
              = C (a : F) * (((X : SkewPoly F σ) ^ orderOf σ) ^ n * C (b : F)) *
                  ((X : SkewPoly F σ) ^ orderOf σ) ^ m := by simp only [mul_assoc]
          _ = C (a : F) * (C (b : F) * ((X : SkewPoly F σ) ^ orderOf σ) ^ n) *
                  ((X : SkewPoly F σ) ^ orderOf σ) ^ m := by rw [hcomm]
          _ = C (a : F) * C (b : F) * ((X : SkewPoly F σ) ^ orderOf σ) ^ (n + m) := by
              rw [pow_add]; simp only [mul_assoc]
  map_zero' := Polynomial.eval₂_zero _ _
  map_add' _ _ := Polynomial.eval₂_add _ _

/-- Evaluation of `centerEmbed σ` on constants. -/
@[simp]
theorem centerEmbed_C {F : Type*} [Field F] (σ : F ≃+* F) (a : fixedSubfield σ) :
    centerEmbed σ (Polynomial.C a) = C (a : F) := by
  change Polynomial.eval₂ _ _ (Polynomial.C a) = C (a : F)
  rw [Polynomial.eval₂_C]
  simp only [RingHom.coe_comp, Function.comp_apply, CRingHom_eq_C, Subfield.coe_subtype]

/-- Evaluation of `centerEmbed σ` on `Polynomial.X`. -/
@[simp]
theorem centerEmbed_X {F : Type*} [Field F] (σ : F ≃+* F) :
    centerEmbed σ Polynomial.X = (X : SkewPoly F σ) ^ orderOf σ := by
  change Polynomial.eval₂ _ _ Polynomial.X = _
  rw [Polynomial.eval₂_X]

/-- Evaluation of `centerEmbed σ` on monomials. -/
@[simp]
theorem centerEmbed_monomial {F : Type*} [Field F] (σ : F ≃+* F) (n : ℕ)
    (a : fixedSubfield σ) :
    centerEmbed σ (Polynomial.monomial n a) =
      C (a : F) * (X : SkewPoly F σ) ^ (n * orderOf σ) := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, centerEmbed_C, centerEmbed_X,
    ← pow_mul, mul_comm n (orderOf σ)]

/-- Explicit coefficient formula for `centerEmbed σ h` when `0 < orderOf σ`. -/
theorem coeff_centerEmbed {F : Type*} [Field F] {σ : F ≃+* F} (hs : 0 < orderOf σ)
    (h : Polynomial (fixedSubfield σ)) (n : ℕ) :
    coeff (centerEmbed σ h) n =
      if orderOf σ ∣ n then (h.coeff (n / orderOf σ) : F) else 0 := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeff_add, hp, hq, Polynomial.coeff_add, Subfield.coe_add]
    split_ifs <;> simp
  | monomial m a =>
    rw [centerEmbed_monomial, C_mul_X_pow_eq_monomial, coeff_monomial]
    by_cases hmn : m * orderOf σ = n
    · subst hmn
      have hdvd : orderOf σ ∣ m * orderOf σ := dvd_mul_left _ _
      simp [hdvd, Nat.mul_div_cancel m hs]
    · by_cases hdvd : orderOf σ ∣ n
      · have hne : n / orderOf σ ≠ m := fun hdiv ↦ hmn (by
          rw [← hdiv, Nat.div_mul_cancel hdvd])
        simp only [hmn, ↓reduceIte, hdvd, Polynomial.coeff_monomial,
          Finsupp.single_eq_of_ne hne, ZeroMemClass.coe_zero]
      · simp [hmn, hdvd]

/-- When `0 < orderOf σ`, `centerEmbed σ` is injective. -/
theorem centerEmbed_injective {F : Type*} [Field F] {σ : F ≃+* F} (hs : 0 < orderOf σ) :
    Function.Injective (centerEmbed σ) := by
  intro p q hpq
  ext m
  have h := congrArg (fun f ↦ coeff f (m * orderOf σ)) hpq
  rw [coeff_centerEmbed hs, coeff_centerEmbed hs] at h
  have hdvd : orderOf σ ∣ m * orderOf σ := dvd_mul_left _ _
  simpa [hdvd, Nat.mul_div_cancel m hs] using h

/-- An element of `SkewPoly F σ` over a field `F` lies in the center if and only if it lies in the
range of `centerEmbed σ`. -/
theorem mem_center_skewPoly_iff {F : Type*} [Field F] (σ : F ≃+* F)
    (f : SkewPoly F σ) :
    f ∈ Subring.center (SkewPoly F σ) ↔ f ∈ (centerEmbed σ).range := by
  constructor
  · intro hf
    rw [Subring.mem_center_iff] at hf
    have hX : X * f = f * X := hf X
    have hC : ∀ a : F, C a * f = f * C a := fun a ↦ hf (C a)
    have hfix : ∀ i : ℕ, σ (coeff f i) = coeff f i := fun i ↦ by
      have hi := congrArg (fun p ↦ coeff p (i + 1)) hX
      simpa using hi
    have hdvd : ∀ i : ℕ, coeff f i ≠ 0 → orderOf σ ∣ i := fun i hne ↦ by
      rw [orderOf_dvd_iff_pow_eq_one]
      ext a
      change (σ ^ i) a = a
      have ha := congrArg (fun p ↦ coeff p i) (hC a)
      simp only [coeff_C_mul, skewPoly_coeff_mul_C] at ha
      rw [mul_comm a (coeff f i)] at ha
      exact ((mul_right_inj' hne).mp (by rw [← iterate_apply_eq_pow_apply, ← ha])).symm
    let h : Polynomial (fixedSubfield σ) :=
      ∑ i ∈ f.toFinsupp.support,
        Polynomial.monomial (i / orderOf σ) ⟨coeff f i, hfix i⟩
    refine ⟨h, ?_⟩
    rw [map_sum]
    conv_rhs => rw [← TauCeti.OreExtension.sum_monomial_eq f]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : coeff f i ≠ 0 := by
      simpa only [coeff_def] using Finsupp.mem_support_iff.mp hi
    rw [centerEmbed_monomial, C_mul_X_pow_eq_monomial, Nat.div_mul_cancel (hdvd i hne)]
  · rintro ⟨h, rfl⟩
    rw [Subring.mem_center_iff]
    intro g
    induction h using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, mul_add, add_mul, hp, hq]
    | monomial m a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, centerEmbed_C, centerEmbed_X]
      have hcommC : Commute g (C (a : F)) := by
        induction g using induction_on_mul with
        | C b => rw [Commute, SemiconjBy, ← C_mul, ← C_mul, mul_comm]
        | X => rw [Commute, SemiconjBy, skewPoly_X_mul_C, a.2]
        | add p q hp hq => exact hp.add_left hq
        | mul p q hp hq => exact hp.mul_left hq
      have hcommX_base : Commute g ((X : SkewPoly F σ) ^ orderOf σ) := by
        clear hcommC
        induction g using induction_on_mul with
        | C b => exact (X_pow_orderOf_comm_C σ b).symm
        | X => rw [Commute, SemiconjBy, ← pow_succ', ← pow_succ]
        | add p q hp hq => exact hp.add_left hq
        | mul p q hp hq => exact hp.mul_left hq
      exact hcommC.mul_right (hcommX_base.pow_right m)

/-- The center of `SkewPoly F σ` over a field `F` equals `(centerEmbed σ).range`. -/
theorem range_centerEmbed_eq_center {F : Type*} [Field F] (σ : F ≃+* F) :
    (centerEmbed σ).range = Subring.center (SkewPoly F σ) :=
  SetLike.ext fun f ↦ (mem_center_skewPoly_iff σ f).symm

/-- `SkewPoly F σ` over a field `F` admits unique right Euclidean division with remainder. -/
theorem rightDivMod_skewPoly {F : Type*} [Field F] (σ : F ≃+* F) (p g : SkewPoly F σ)
    (hg : g ≠ 0) :
    ∃! qr : SkewPoly F σ × SkewPoly F σ,
      p = qr.1 * g + qr.2 ∧ (qr.2 = 0 ∨ qr.2.natDegree < g.natDegree) :=
  existsUnique_div_mod_of_isUnit_leadingCoeff
    (isUnit_iff_ne_zero.mpr (leadingCoeff_eq_zero.not.mpr hg)) p

/-- `SkewPoly F σ` over a field `F` admits unique left Euclidean division with remainder. -/
theorem leftDivMod_skewPoly {F : Type*} [Field F] (σ : F ≃+* F) (p g : SkewPoly F σ)
    (hg : g ≠ 0) :
    ∃! qr : SkewPoly F σ × SkewPoly F σ,
      p = g * qr.1 + qr.2 ∧ (qr.2 = 0 ∨ qr.2.natDegree < g.natDegree) := by
  let hbij : Function.Bijective (twistAlgHom σ) := σ.bijective
  let e := mulOppositeAlgEquivOfBijective (σ := twistAlgHom σ) hbij 0
  have hg_op : e (MulOpposite.op g) ≠ 0 := by
    intro h0
    apply hg
    exact MulOpposite.op_injective (e.injective (by simpa using h0))
  have hu : IsUnit (e (MulOpposite.op g)).leadingCoeff :=
    isUnit_iff_ne_zero.mpr (leadingCoeff_eq_zero.not.mpr hg_op)
  obtain ⟨q', r', hdiv, hdeg⟩ := exists_div_mod_of_isUnit_leadingCoeff hu (e (MulOpposite.op p))
  let q : SkewPoly F σ := (e.symm q').unop
  let r : SkewPoly F σ := (e.symm r').unop
  refine ⟨(q, r), ⟨?_, ?_⟩, ?_⟩
  · have h1 := congrArg e.symm hdiv
    simp only [AlgEquiv.symm_apply_apply, map_add, map_mul] at h1
    have h2 := congrArg MulOpposite.unop h1
    simpa [q, r] using h2
  · rcases hdeg with hr0 | hrlt
    · left
      have h1 : e.symm r' = 0 := by simp [hr0]
      exact congrArg MulOpposite.unop h1
    · right
      have hdeg_r : r.natDegree = r'.natDegree :=
        natDegree_unop_mulOppositeAlgEquivOfBijective_symm hbij 0 r'
      have hdeg_g : g.natDegree = (e (MulOpposite.op g)).natDegree :=
        (natDegree_mulOppositeAlgEquivOfBijective hbij 0 (MulOpposite.op g)).symm
      dsimp only
      omega
  · rintro ⟨q₁, r₁⟩ ⟨hdiv₁, hdeg₁⟩
    dsimp only at hdiv₁ hdeg₁
    have h1 : e (MulOpposite.op p) = e (MulOpposite.op q₁) * e (MulOpposite.op g) +
        e (MulOpposite.op r₁) := by
      have hop : MulOpposite.op p = MulOpposite.op q₁ * MulOpposite.op g + MulOpposite.op r₁ := by
        simpa [MulOpposite.op_mul, MulOpposite.op_add] using congrArg MulOpposite.op hdiv₁
      rw [hop, map_add, map_mul]
    have hdeg₁' : e (MulOpposite.op r₁) = 0 ∨
        (e (MulOpposite.op r₁)).natDegree < (e (MulOpposite.op g)).natDegree := by
      rcases hdeg₁ with hr0 | hrlt
      · left; rw [hr0]; simp
      · right
        rw [natDegree_mulOppositeAlgEquivOfBijective hbij 0 (MulOpposite.op r₁),
          natDegree_mulOppositeAlgEquivOfBijective hbij 0 (MulOpposite.op g)]
        exact hrlt
    obtain ⟨hq_eq, hr_eq⟩ := div_mod_unique_of_isUnit_leadingCoeff hu h1 hdeg₁' hdiv hdeg
    have hq_unop : q₁ = q := by
      have h := congrArg (fun z ↦ (e.symm z).unop) hq_eq
      simpa [q] using h
    have hr_unop : r₁ = r := by
      have h := congrArg (fun z ↦ (e.symm z).unop) hr_eq
      simpa [r] using h
    exact Prod.ext hq_unop hr_unop

/-- Every nonzero left ideal of `SkewPoly F σ` over a field `F` is generated by a unique monic skew
polynomial. -/
theorem existsUnique_monic_leftIdeal_gen {F : Type*} [Field F] {σ : F ≃+* F}
    {I : Ideal (SkewPoly F σ)} (hI : I ≠ ⊥) :
    ∃! g : SkewPoly F σ, g.Monic ∧ I = Ideal.span ({g} : Set (SkewPoly F σ)) := by
  obtain ⟨g, hg, hspan⟩ := exists_monic_span_singleton_of_ne_bot hI
  exact ⟨g, ⟨hg, hspan⟩, fun g' ⟨hg', hspan'⟩ ↦
    eq_of_monic_span_singleton_eq hg' hg (hspan'.symm.trans hspan)⟩

/-- Every element `centerEmbed σ h * X ^ m` is two-sided in `SkewPoly F σ` (its left and right
multiples coincide). -/
theorem twoSided_centerEmbed_mul_X_pow {F : Type*} [Field F] (σ : F ≃+* F)
    (h : Polynomial (fixedSubfield σ)) (m : ℕ) (p : SkewPoly F σ) :
    (∃ q : SkewPoly F σ, p * (centerEmbed σ h * X ^ m) = (centerEmbed σ h * X ^ m) * q) ∧
      (∃ q : SkewPoly F σ, (centerEmbed σ h * X ^ m) * p = q * (centerEmbed σ h * X ^ m)) := by
  have hcent : ∀ u : SkewPoly F σ, u * centerEmbed σ h = centerEmbed σ h * u := fun u ↦ by
    have hm := (mem_center_skewPoly_iff σ (centerEmbed σ h)).mpr ⟨h, rfl⟩
    exact Subring.mem_center_iff.mp hm u
  constructor
  · let p' : SkewPoly F σ :=
      ∑ i ∈ p.toFinsupp.support, monomial i ((σ.symm^[m]) (coeff p i))
    refine ⟨p', ?_⟩
    have hcomm : X ^ m * p' = p * X ^ m := by
      calc
        X ^ m * p' = ∑ i ∈ p.toFinsupp.support, X ^ m * monomial i ((σ.symm^[m]) (coeff p i)) := by
          rw [Finset.mul_sum]
        _ = ∑ i ∈ p.toFinsupp.support, monomial i (coeff p i) * X ^ m := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, skewPoly_X_pow_mul_C]
          have hinv : (σ^[m]) ((σ.symm^[m]) (coeff p i)) = coeff p i := by
            induction m with
            | zero => rfl
            | succ k ih =>
              rw [Function.iterate_succ_apply σ, Function.iterate_succ_apply' σ.symm,
                σ.apply_symm_apply, ih]
          rw [hinv, mul_assoc, ← pow_add, add_comm m i, pow_add, ← mul_assoc,
            C_mul_X_pow_eq_monomial]
        _ = p * X ^ m := by rw [← Finset.sum_mul, TauCeti.OreExtension.sum_monomial_eq]
    rw [← mul_assoc p, hcent p, mul_assoc (centerEmbed σ h), ← hcomm, ← mul_assoc]
  · let p' : SkewPoly F σ :=
      ∑ i ∈ p.toFinsupp.support, monomial i ((σ^[m]) (coeff p i))
    refine ⟨p', ?_⟩
    have hcomm : X ^ m * p = p' * X ^ m := by
      calc
        X ^ m * p = ∑ i ∈ p.toFinsupp.support, X ^ m * monomial i (coeff p i) := by
          conv_lhs => rw [← TauCeti.OreExtension.sum_monomial_eq p]
          rw [Finset.mul_sum]
        _ = ∑ i ∈ p.toFinsupp.support, monomial i ((σ^[m]) (coeff p i)) * X ^ m := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, skewPoly_X_pow_mul_C,
            mul_assoc, ← pow_add, add_comm m i, pow_add, ← mul_assoc, C_mul_X_pow_eq_monomial]
        _ = p' * X ^ m := by rw [← Finset.sum_mul]
    rw [mul_assoc (centerEmbed σ h), hcomm, ← mul_assoc (centerEmbed σ h), ← hcent p', mul_assoc]

/-- Every two-sided ideal `I` of `SkewPoly F σ` over a field `F` is generated by an element of the
form `centerEmbed σ h * X ^ m` for some `h : Polynomial (fixedSubfield σ)` and `m : ℕ`. -/
theorem twoSidedIdeal_skewPoly_eq_span {F : Type*} [Field F] (σ : F ≃+* F)
    (I : TwoSidedIdeal (SkewPoly F σ)) :
    ∃ (h : Polynomial (fixedSubfield σ)) (m : ℕ),
      I = TwoSidedIdeal.span ({centerEmbed σ h * X ^ m} : Set (SkewPoly F σ)) := by
  classical
  by_cases hI : I = ⊥
  · refine ⟨0, 0, ?_⟩
    rw [hI, map_zero, zero_mul]
    exact le_antisymm bot_le
      (TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr (TwoSidedIdeal.zero_mem ⊥)))
  · have hne_bot : ∃ p : SkewPoly F σ, p ∈ I ∧ p ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hI
      ext p
      simp only [TwoSidedIdeal.mem_bot]
      exact ⟨fun hp ↦ hall p hp, fun hp ↦ hp ▸ I.zero_mem⟩
    obtain ⟨p₀, hp₀I, hp₀_ne⟩ := hne_bot
    let P : ℕ → Prop := fun d ↦ ∃ q₀ : SkewPoly F σ, q₀ ∈ I ∧ q₀ ≠ 0 ∧ q₀.natDegree = d
    have hP : ∃ d, P d := ⟨p₀.natDegree, p₀, hp₀I, hp₀_ne, rfl⟩
    let d := Nat.find hP
    obtain ⟨q₀, hq₀I, hq₀_ne, hq₀_deg⟩ : P d := Nat.find_spec hP
    have hmin : ∀ r : SkewPoly F σ, r ∈ I → r ≠ 0 → d ≤ r.natDegree :=
      fun r hrI hr_ne ↦ Nat.find_min' hP ⟨r, hrI, hr_ne, rfl⟩
    have hlc_ne : q₀.leadingCoeff ≠ 0 := leadingCoeff_eq_zero.not.mpr hq₀_ne
    let g : SkewPoly F σ := C q₀.leadingCoeff⁻¹ * q₀
    have hgI : g ∈ I := I.mul_mem_left (C q₀.leadingCoeff⁻¹) _ hq₀I
    have hC_ne : C (σ := twistAlgHom σ) (δ := 0) q₀.leadingCoeff⁻¹ ≠ 0 :=
      fun h0 ↦ inv_ne_zero hlc_ne (C_injective (by simpa using h0))
    have hg_deg : g.natDegree = d := by
      rw [natDegree_mul σ.injective hC_ne hq₀_ne, natDegree_C, zero_add, hq₀_deg]
    have hg_monic : g.Monic := by
      rw [monic_iff, leadingCoeff_mul σ.injective, leadingCoeff_C, natDegree_C,
        Function.iterate_zero_apply, inv_mul_cancel₀ hlc_ne]
    have hg_ne : g ≠ 0 := hg_monic.ne_zero
    have hg_coeff_d : coeff g d = 1 := by
      rw [← hg_deg, ← leadingCoeff_def, monic_iff.mp hg_monic]
    have hleft_gen : ∀ p : SkewPoly F σ, p ∈ I → ∃ q : SkewPoly F σ, p = q * g := by
      intro p hpI
      have hr_eq : modByUnit p hg_monic.isUnit_leadingCoeff =
          p - divByUnit p hg_monic.isUnit_leadingCoeff * g := by
        rw [eq_sub_iff_add_eq', divByUnit_mul_add_modByUnit]
      have hrI : modByUnit p hg_monic.isUnit_leadingCoeff ∈ I := by
        rw [hr_eq]
        exact I.sub_mem hpI (I.mul_mem_left _ _ hgI)
      have hr0 : modByUnit p hg_monic.isUnit_leadingCoeff = 0 := by
        by_contra hr_ne
        have hr_lt := Or.resolve_left
          (modByUnit_eq_zero_or_natDegree_lt p hg_monic.isUnit_leadingCoeff) hr_ne
        have hle := hmin (modByUnit p hg_monic.isUnit_leadingCoeff) hrI hr_ne
        omega
      exact (modByUnit_eq_zero_iff_exists_mul p hg_monic.isUnit_leadingCoeff).mp hr0
    have hcomm_C : ∀ a : F, g * C a = C ((σ^[d]) a) * g := fun a ↦ by
      let r : SkewPoly F σ := g * C a - C ((σ^[d]) a) * g
      have hrI : r ∈ I :=
        I.sub_mem (I.mul_mem_right _ (C a) hgI) (I.mul_mem_left (C ((σ^[d]) a)) _ hgI)
      by_contra hne
      have hr_ne : r ≠ 0 := sub_ne_zero.mpr hne
      have hr_lt : r.natDegree < d := by
        by_contra hge
        push Not at hge
        have hlc_r : coeff r r.natDegree ≠ 0 := by
          rw [← leadingCoeff_def]
          exact leadingCoeff_eq_zero.not.mpr hr_ne
        apply hlc_r
        rcases eq_or_lt_of_le hge with heq | hgt
        · rw [← heq]
          simp [r, hg_coeff_d]
        · have hg0 : coeff g r.natDegree = 0 :=
            coeff_eq_zero_of_natDegree_lt (hg_deg ▸ hgt)
          simp [r, hg0]
      have hle := hmin r hrI hr_ne
      omega
    have hdvd_diff : ∀ i : ℕ, coeff g i ≠ 0 → orderOf σ ∣ (d - i) := fun i hi_ne ↦ by
      have hi_le : i ≤ d := hg_deg ▸ le_natDegree_of_ne_zero hi_ne
      rw [orderOf_dvd_iff_pow_eq_one]
      ext a
      have ha := congrArg (fun p ↦ coeff p i) (hcomm_C a)
      simp only [skewPoly_coeff_mul_C, coeff_C_mul] at ha
      rw [mul_comm ((σ^[d]) a) (coeff g i)] at ha
      have hpow_eq : (σ ^ i) a = (σ ^ d) a := by
        simpa only [iterate_apply_eq_pow_apply] using (mul_right_inj' hi_ne).mp ha
      have hadd : i + (d - i) = d := Nat.add_sub_of_le hi_le
      have hcomp : (σ ^ i) ((σ ^ (d - i)) a) = (σ ^ i) a := by
        change (σ ^ i * σ ^ (d - i)) a = (σ ^ i) a
        rw [← pow_add, hadd, ← hpow_eq]
      exact (σ ^ i).injective hcomp
    have hcomm_X : X * g = g * X := by
      let u : SkewPoly F σ := X * g - g * X
      have huI : u ∈ I := I.sub_mem (I.mul_mem_left X _ hgI) (I.mul_mem_right _ X hgI)
      obtain ⟨q, hq⟩ := hleft_gen u huI
      have hu_deg : u.natDegree ≤ d := by
        refine natDegree_le_iff.mpr fun j hj ↦ ?_
        cases j with
        | zero => simp [u]
        | succ k =>
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hgt
          · simp [u, hg_coeff_d]
          · have hgk : coeff g k = 0 := coeff_eq_zero_of_natDegree_lt (hg_deg ▸ hgt)
            simp [u, hgk]
      have hq_deg : q.natDegree = 0 := by
        by_cases hq0 : q = 0
        · simp [hq0]
        · have hmul_deg := natDegree_mul σ.injective hq0 hg_ne
          rw [← hq, hg_deg] at hmul_deg
          omega
      have hqC : q = C (coeff q 0) := eq_C_coeff_zero_of_natDegree_eq_zero hq_deg
      have hsupp : g.toFinsupp.support.Nonempty :=
        Finsupp.support_nonempty_iff.mpr fun hz ↦ hg_ne (toFinsupp_injective (by simpa using hz))
      let m := g.toFinsupp.support.min' hsupp
      have hm_mem : m ∈ g.toFinsupp.support := Finset.min'_mem _ hsupp
      have hm_ne : coeff g m ≠ 0 := by
        simpa only [coeff_def] using Finsupp.mem_support_iff.mp hm_mem
      have hu_m : coeff u m = 0 := by
        cases hm : m with
        | zero => simp [u]
        | succ k =>
          have hk_lt : k < m := by omega
          have hk_not : k ∉ g.toFinsupp.support := fun hk ↦
            not_le_of_gt hk_lt (Finset.min'_le _ k hk)
          have hgk : coeff g k = 0 := by
            simpa only [coeff_def, Finsupp.mem_support_iff, not_not] using hk_not
          simp [u, hgk]
      have hqg_m : coeff (q * g) m = coeff q 0 * coeff g m := by
        rw [hqC, coeff_C_mul]
        simp
      have hc0 : coeff q 0 = 0 := by
        have heq := congrArg (fun p ↦ coeff p m) hq
        rw [hu_m, hqg_m] at heq
        exact (mul_eq_zero.mp heq.symm).resolve_right hm_ne
      have hq0 : q = 0 := by rw [hqC, hc0, map_zero]
      rw [hq0, zero_mul] at hq
      exact sub_eq_zero.mp hq
    have hfix : ∀ i : ℕ, σ (coeff g i) = coeff g i := fun i ↦ by
      have hi := congrArg (fun p ↦ coeff p (i + 1)) hcomm_X
      simpa using hi
    have hsupp : g.toFinsupp.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun hz ↦ hg_ne (toFinsupp_injective (by simpa using hz))
    let m := g.toFinsupp.support.min' hsupp
    have hm_mem : m ∈ g.toFinsupp.support := Finset.min'_mem _ hsupp
    have hm_ne : coeff g m ≠ 0 := by
      simpa only [coeff_def] using Finsupp.mem_support_iff.mp hm_mem
    have hm_le_d : m ≤ d := hg_deg ▸ le_natDegree_of_ne_zero hm_ne
    have hdvd_dm : orderOf σ ∣ (d - m) := hdvd_diff m hm_ne
    let h : Polynomial (fixedSubfield σ) :=
      ∑ i ∈ g.toFinsupp.support,
        Polynomial.monomial ((i - m) / orderOf σ) ⟨coeff g i, hfix i⟩
    refine ⟨h, m, ?_⟩
    have hg_eq : centerEmbed σ h * X ^ m = g := by
      rw [map_sum, Finset.sum_mul]
      conv_rhs => rw [← TauCeti.OreExtension.sum_monomial_eq g]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_ne : coeff g i ≠ 0 := by
        simpa only [coeff_def] using Finsupp.mem_support_iff.mp hi
      have hm_le_i : m ≤ i := Finset.min'_le _ i hi
      have hi_le_d : i ≤ d := hg_deg ▸ le_natDegree_of_ne_zero hi_ne
      have hdvd_di : orderOf σ ∣ (d - i) := hdvd_diff i hi_ne
      have hsum_eq : (d - i) + (i - m) = d - m := by omega
      have hdvd_im : orderOf σ ∣ (i - m) :=
        (Nat.dvd_add_right hdvd_di).mp (hsum_eq.symm ▸ hdvd_dm)
      rw [centerEmbed_monomial, mul_assoc, ← pow_add, Nat.div_mul_cancel hdvd_im,
        Nat.sub_add_cancel hm_le_i, C_mul_X_pow_eq_monomial]
    rw [hg_eq]
    refine le_antisymm (fun p hpI ↦ ?_)
      (TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr hgI))
    obtain ⟨q, rfl⟩ := hleft_gen p hpI
    exact TwoSidedIdeal.mul_mem_left _ q g (TwoSidedIdeal.subset_span (Set.mem_singleton g))

end OreProperties

/-! ### Definition 2 (`\label{def.2}`) and eqs. (1)–(3): Lam–Leroy norms and right evaluation -/

section LamLeroyEval

/-- The `i`-th Lam–Leroy truncated skew norm `N_i(α) = σ^{i-1}(α) ⋯ σ(α) α` (with `N_0(α) = 1`)
for `σ : F ≃+* F`. -/
def skewNorm {F : Type*} [Ring F] (σ : F ≃+* F) (α : F) (i : ℕ) : F :=
  normPower (twistAlgHom σ) 0 α i

@[simp, grind =]
theorem skewNorm_zero {F : Type*} [Ring F] (σ : F ≃+* F) (α : F) :
    skewNorm σ α 0 = 1 :=
  rfl

@[simp, grind =]
theorem skewNorm_succ {F : Type*} [Ring F] (σ : F ≃+* F) (α : F) (i : ℕ) :
    skewNorm σ α (i + 1) = σ (skewNorm σ α i) * α := by
  simp [skewNorm]

@[grind =]
theorem skewNorm_one {F : Type*} [Ring F] (σ : F ≃+* F) (α : F) :
    skewNorm σ α 1 = α := by
  simp

@[simp]
theorem skewNorm_one_base {F : Type*} [Ring F] (σ : F ≃+* F) (i : ℕ) :
    skewNorm σ 1 i = 1 := by
  induction i with
  | zero => simp
  | succ i ih => simp [ih]

theorem skewNorm_zero_base {F : Type*} [Ring F] (σ : F ≃+* F) {i : ℕ} (hi : 0 < i) :
    skewNorm σ 0 i = 0 := by
  cases i with
  | zero => omega
  | succ k => simp

/-- Explicit product formula `N_i(α) = ∏_{j < i} σ^j(α)`. -/
theorem skewNorm_eq_prod {F : Type*} [CommRing F] (σ : F ≃+* F) (α : F) (i : ℕ) :
    skewNorm σ α i = ∏ j ∈ Finset.range i, (σ^[j]) α := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [skewNorm_succ, ih, map_prod,
      Finset.prod_congr rfl (fun j _ ↦ (Function.iterate_succ_apply' σ j α).symm),
      Finset.prod_range_succ' (fun j ↦ (σ^[j]) α) i]
    rfl

/-- Over a commutative ring, `N_i(α * β) = N_i(α) * N_i(β)`. -/
theorem skewNorm_mul {F : Type*} [CommRing F] (σ : F ≃+* F) (α β : F) (i : ℕ) :
    skewNorm σ (α * β) i = skewNorm σ α i * skewNorm σ β i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [skewNorm_succ, ih, map_mul, skewNorm_succ, skewNorm_succ]
    ring

/-- Over a commutative ring, `N_i(α ^ k) = N_i(α) ^ k`. -/
theorem skewNorm_pow {F : Type*} [CommRing F] (σ : F ≃+* F) (α : F) (k i : ℕ) :
    skewNorm σ (α ^ k) i = (skewNorm σ α i) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, skewNorm_mul, ih, pow_succ]

/-- Over a field, `N_i(α⁻¹) = (N_i(α))⁻¹`. -/
theorem skewNorm_inv {F : Type*} [Field F] (σ : F ≃+* F) (α : F) (i : ℕ) :
    skewNorm σ α⁻¹ i = (skewNorm σ α i)⁻¹ := by
  rcases eq_or_ne α 0 with rfl | hα
  · cases i with
    | zero => simp
    | succ k => simp
  · have hmul : skewNorm σ α i * skewNorm σ α⁻¹ i = 1 := by
      rw [← skewNorm_mul, mul_inv_cancel₀ hα, skewNorm_one_base]
    exact eq_inv_of_mul_eq_one_right hmul

/-- Over a field, `α ≠ 0 → N_i(α) ≠ 0`. -/
theorem skewNorm_ne_zero {F : Type*} [Field F] (σ : F ≃+* F) {α : F} (hα : α ≠ 0) (i : ℕ) :
    skewNorm σ α i ≠ 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [skewNorm_succ]
    exact mul_ne_zero ((map_ne_zero_iff σ σ.injective).mpr ih) hα

private lemma iterate_map_mul {F : Type*} [Semiring F] (σ : F ≃+* F) (i : ℕ) (x y : F) :
    (σ^[i]) (x * y) = (σ^[i]) x * (σ^[i]) y := by
  induction i generalizing x y with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_mul, ih]

private lemma skewNorm_succ_eq_pow_mul {F : Type*} [CommRing F] (σ : F ≃+* F) (α : F) (i : ℕ) :
    skewNorm σ α (i + 1) = (σ^[i]) α * skewNorm σ α i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [skewNorm_succ, ih, map_mul, Function.iterate_succ_apply', mul_assoc, ← skewNorm_succ, ih]

/-- Index-addition law `N_{i + j}(α) = N_i(α) * σ^i(N_j(α))` over a commutative ring. -/
theorem skewNorm_add {F : Type*} [CommRing F] (σ : F ≃+* F) (α : F) (i j : ℕ) :
    skewNorm σ α (i + j) = skewNorm σ α i * (σ^[i]) (skewNorm σ α j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, skewNorm_succ, ih, map_mul, skewNorm_succ, iterate_map_mul]
    calc
      σ (skewNorm σ α i) * σ ((σ^[i]) (skewNorm σ α j)) * α
          = (σ (skewNorm σ α i) * α) * (σ^[i]) (σ (skewNorm σ α j)) := by
              rw [← Function.iterate_succ_apply' σ i (skewNorm σ α j),
                Function.iterate_succ_apply σ i (skewNorm σ α j)]
              ring
      _ = ((σ^[i]) α * skewNorm σ α i) * (σ^[i]) (σ (skewNorm σ α j)) := by
              rw [← skewNorm_succ, skewNorm_succ_eq_pow_mul]
      _ = skewNorm σ α i * ((σ^[i]) (σ (skewNorm σ α j)) * (σ^[i]) α) := by ring

/-- Index-subtraction identity `N_i(α) * σ^i(N_{j - i}(α)) = N_j(α)` for `i ≤ j`. -/
theorem skewNorm_sub {F : Type*} [CommRing F] (σ : F ≃+* F) (α : F) {i j : ℕ} (hij : i ≤ j) :
    skewNorm σ α i * (σ^[i]) (skewNorm σ α (j - i)) = skewNorm σ α j := by
  rw [← skewNorm_add, Nat.add_sub_of_le hij]

/-- When `σ = RingEquiv.refl F`, `skewNorm` reduces to ordinary powers `α ^ i`. -/
@[simp]
theorem skewNorm_refl {F : Type*} [Ring F] (α : F) (i : ℕ) :
    skewNorm (RingEquiv.refl F) α i = α ^ i := by
  induction i with
  | zero => simp
  | succ i ih => simp [ih, pow_succ]

/-- The `q`-bracket `[i]_s = ∑_{j=0}^{i-1} p^{s j}`, equal to `(p^{s i} - 1) / (p^s - 1)` when
`p^s > 1` and equal to `i` when `s = 0`. -/
def qBracket (p s i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, p ^ (s * j)

@[simp]
theorem qBracket_zero (p s : ℕ) : qBracket p s 0 = 0 := rfl

@[simp]
theorem qBracket_succ (p s i : ℕ) :
    qBracket p s (i + 1) = qBracket p s i + p ^ (s * i) :=
  Finset.sum_range_succ _ i

theorem qBracket_one (p s : ℕ) : qBracket p s 1 = 1 := by simp

@[simp]
theorem qBracket_zero_twist (p i : ℕ) : qBracket p 0 i = i := by
  simp [qBracket]

/-- Geometric-series identity `qBracket p s i * (p ^ s - 1) = p ^ (s * i) - 1` when `1 ≤ p ^ s`. -/
theorem qBracket_mul_pred {p s : ℕ} (hps : 1 ≤ p ^ s) (i : ℕ) :
    qBracket p s i * (p ^ s - 1) = p ^ (s * i) - 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [qBracket_succ, add_mul, ih, Nat.mul_succ, pow_add]
    have hpow : 1 ≤ p ^ (s * i) := by
      rw [pow_mul]
      exact Nat.one_le_pow i (p ^ s) hps
    have hmul : 1 ≤ p ^ (s * i) * p ^ s := Nat.mul_pos hpow hps
    apply Nat.cast_injective (R := ℤ)
    push_cast [hpow, hps, hmul]
    ring

/-- Explicit division formula `[i]_s = (p^{s i} - 1) / (p^s - 1)` when `1 < p ^ s`. -/
theorem qBracket_eq_div {p s : ℕ} (hps : 1 < p ^ s) (i : ℕ) :
    qBracket p s i = (p ^ (s * i) - 1) / (p ^ s - 1) := by
  rw [← qBracket_mul_pred (by omega : 1 ≤ p ^ s) i, Nat.mul_div_cancel _ (by omega)]

/-- For `p = 2, s = 1`, `[i]_1 = 2 ^ i - 1`. -/
@[simp]
theorem qBracket_two_one (i : ℕ) : qBracket 2 1 i = 2 ^ i - 1 := by
  simpa using qBracket_eq_div (p := 2) (s := 1) (by omega) i

/-- Over a commutative ring `F`, when `σ(a) = a ^ (p ^ s)` for all `a : F`,
`skewNorm σ α i = α ^ qBracket p s i`. -/
theorem skewNorm_eq_pow_qBracket {F : Type*} [CommRing F] {σ : F ≃+* F} {p s : ℕ}
    (hσ : ∀ a : F, σ a = a ^ (p ^ s)) (α : F) (i : ℕ) :
    skewNorm σ α i = α ^ qBracket p s i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [skewNorm_succ, ih, hσ, ← pow_mul, ← pow_succ]
    congr 1
    simp only [qBracket, Finset.sum_range_succ', mul_zero, pow_zero]
    have hsum : (∑ x ∈ Finset.range i, p ^ (s * (x + 1))) =
        p ^ s * ∑ j ∈ Finset.range i, p ^ (s * j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.mul_succ, pow_add, mul_comm]
    rw [hsum, mul_comm (∑ j ∈ Finset.range i, p ^ (s * j)) (p ^ s)]

/-- Lam–Leroy right evaluation `f(a)` of `f : SkewPoly F σ` at `a : F`, defined as the unique
remainder `r` in `f = q * (X - C a) + C r`. -/
def rightEval {F : Type*} [Ring F] (σ : F ≃+* F) (a : F) (f : SkewPoly F σ) : F :=
  skewEval a f

/-- Right-division characterization `f = q * (X - C a) + C (rightEval σ a f)` for a unique quotient
`q : SkewPoly F σ`. -/
theorem rightEval_spec {F : Type*} [Ring F] (σ : F ≃+* F) (a : F) (f : SkewPoly F σ) :
    ∃! q : SkewPoly F σ, f = q * (X - C a) + C (rightEval σ a f) :=
  existsUnique_mul_X_sub_C_add_C_skewEval a f

/-- Expansion of Lam–Leroy right evaluation in terms of truncated skew norms:
`rightEval σ α f = ∑_{i=0}^{deg f} coeff f i * N_i(α)`. -/
theorem rightEval_eq_sum {F : Type*} [Ring F] (σ : F ≃+* F) (α : F) (f : SkewPoly F σ) :
    rightEval σ α f = ∑ i ∈ Finset.range (f.natDegree + 1), coeff f i * skewNorm σ α i := by
  unfold rightEval skewNorm
  conv_lhs => rw [skewPoly_eq_sum_range f]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [skewEval_C_mul, skewEval_X_pow]

/-- Over a commutative ring `F`, when `σ(a) = a ^ (p ^ s)` for all `a : F`,
`rightEval σ α f = ∑_{i=0}^{deg f} coeff f i * α ^ [i]_s`. -/
theorem rightEval_eq_sum_qBracket {F : Type*} [CommRing F] {σ : F ≃+* F} {p s : ℕ}
    (hσ : ∀ a : F, σ a = a ^ (p ^ s)) (α : F) (f : SkewPoly F σ) :
    rightEval σ α f =
      ∑ i ∈ Finset.range (f.natDegree + 1), coeff f i * α ^ qBracket p s i := by
  rw [rightEval_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [skewNorm_eq_pow_qBracket hσ]

/-- Right evaluation of `C lam * X ^ n - C μ` at `α` equals `lam * N_n(α) - μ`. -/
theorem rightEval_C_mul_X_pow_sub_C {F : Type*} [Ring F] (σ : F ≃+* F) (lam μ α : F) (n : ℕ) :
    rightEval σ α (C lam * X ^ n - C μ) = lam * skewNorm σ α n - μ := by
  unfold rightEval skewNorm
  rw [map_sub, skewEval_C_mul, skewEval_X_pow, skewEval_C]

/-- Right evaluation of `X ^ n - C lam` at `α` equals `N_n(α) - lam`. -/
@[simp]
theorem rightEval_X_pow_sub_C {F : Type*} [Ring F] (σ : F ≃+* F) (lam α : F) (n : ℕ) :
    rightEval σ α (X ^ n - C lam) = skewNorm σ α n - lam := by
  simpa using rightEval_C_mul_X_pow_sub_C σ 1 lam α n

/-- `X - C a` right-divides `f` in `SkewPoly F σ` if and only if `rightEval σ a f = 0`. -/
theorem rightDvd_X_sub_C_iff_rightEval {F : Type*} [Ring F] (σ : F ≃+* F) (a : F)
    (f : SkewPoly F σ) :
    TauCeti.OreExtension.RightDvd (X - C a) f ↔ rightEval σ a f = 0 :=
  rightDvd_X_sub_C_iff

end LamLeroyEval

/-! ### Variable-scaling automorphism `x ↦ α x` of `F[x, σ]` -/

section ScaleAutomorphism

variable {F : Type*} [CommRing F]

private lemma C_unit_mul_X_comm (σ : F ≃+* F) (α : Fˣ) (a : F) :
    (C (σ := twistAlgHom σ) (δ := 0) (α : F) * X) * C a =
      C (σ a) * (C (α : F) * X) + C ((0 : TauCeti.SigmaDerivation (twistAlgHom σ)) a) := by
  simp only [TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
  rw [mul_assoc, skewPoly_X_mul_C, ← mul_assoc, ← C_mul, mul_comm (α : F) (σ a), C_mul, mul_assoc]

private lemma C_unit_inv_mul_X_comm (σ : F ≃+* F) (α : Fˣ) (a : F) :
    (C (σ := twistAlgHom σ) (δ := 0) (↑α⁻¹ : F) * X) * C a =
      C (σ a) * (C (↑α⁻¹ : F) * X) + C ((0 : TauCeti.SigmaDerivation (twistAlgHom σ)) a) := by
  simp only [TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
  rw [mul_assoc, skewPoly_X_mul_C, ← mul_assoc, ← C_mul, mul_comm (↑α⁻¹ : F) (σ a), C_mul,
    mul_assoc]

/-- The `ℕ`-algebra automorphism `f(x) ↦ f(α x)` of `SkewPoly F σ` for `α : Fˣ` over a commutative
ring `F`, fixing `C a` and sending `X ↦ C α * X`. -/
def skewPolyScaleAlgEquiv (σ : F ≃+* F) (α : Fˣ) : SkewPoly F σ ≃ₐ[ℕ] SkewPoly F σ :=
  let fwd : SkewPoly F σ →ₐ[ℕ] SkewPoly F σ :=
    liftAlgHom CAlgHom (C (α : F) * X) (fun a ↦ by
      simpa only [CAlgHom_eq_C, twistAlgHom_apply] using C_unit_mul_X_comm σ α a)
  let bwd : SkewPoly F σ →ₐ[ℕ] SkewPoly F σ :=
    liftAlgHom CAlgHom (C (↑α⁻¹ : F) * X) (fun a ↦ by
      simpa only [CAlgHom_eq_C, twistAlgHom_apply] using C_unit_inv_mul_X_comm σ α a)
  AlgEquiv.ofAlgHom fwd bwd
    (algHom_ext
      (fun a ↦ by simp [fwd, bwd])
      (by simp [fwd, bwd, ← mul_assoc, ← C_mul]))
    (algHom_ext
      (fun a ↦ by simp [fwd, bwd])
      (by simp [fwd, bwd, ← mul_assoc, ← C_mul]))

@[simp, grind =]
theorem skewPolyScaleAlgEquiv_C (σ : F ≃+* F) (α : Fˣ) (a : F) :
    skewPolyScaleAlgEquiv σ α (C a) = C a := by
  simp [skewPolyScaleAlgEquiv]

@[simp, grind =]
theorem skewPolyScaleAlgEquiv_X (σ : F ≃+* F) (α : Fˣ) :
    skewPolyScaleAlgEquiv σ α X = C (α : F) * X := by
  simp [skewPolyScaleAlgEquiv]

@[simp, grind =]
theorem skewPolyScaleAlgEquiv_symm_C (σ : F ≃+* F) (α : Fˣ) (a : F) :
    (skewPolyScaleAlgEquiv σ α).symm (C a) = C a := by
  simp [skewPolyScaleAlgEquiv]

@[simp, grind =]
theorem skewPolyScaleAlgEquiv_symm_X (σ : F ≃+* F) (α : Fˣ) :
    (skewPolyScaleAlgEquiv σ α).symm X = C (↑α⁻¹ : F) * X := by
  simp [skewPolyScaleAlgEquiv]

/-- Action of `skewPolyScaleAlgEquiv σ α` on `X ^ n`: `X ^ n ↦ C (N_n(α)) * X ^ n`. -/
@[simp]
theorem skewPolyScaleAlgEquiv_X_pow (σ : F ≃+* F) (α : Fˣ) (n : ℕ) :
    skewPolyScaleAlgEquiv σ α (X ^ n) = C (skewNorm σ (α : F) n) * X ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, skewPolyScaleAlgEquiv_X, ih, skewNorm_succ, C_mul,
      mul_assoc (C (α : F)), ← mul_assoc X, skewPoly_X_mul_C, mul_assoc (C (σ (skewNorm σ _ n))),
      ← pow_succ', ← mul_assoc, ← C_mul, mul_comm (α : F), C_mul]

/-- Action of `skewPolyScaleAlgEquiv σ α` on monomials. -/
@[simp]
theorem skewPolyScaleAlgEquiv_monomial (σ : F ≃+* F) (α : Fˣ) (n : ℕ) (a : F) :
    skewPolyScaleAlgEquiv σ α (monomial n a) = monomial n (a * skewNorm σ (α : F) n) := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, skewPolyScaleAlgEquiv_C, skewPolyScaleAlgEquiv_X_pow,
    ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial]

/-- Coefficient formula for `skewPolyScaleAlgEquiv σ α f`: the `j`-th coefficient is multiplied by
`N_j(α)`. -/
@[simp]
theorem coeff_skewPolyScaleAlgEquiv (σ : F ≃+* F) (α : Fˣ) (f : SkewPoly F σ) (j : ℕ) :
    coeff (skewPolyScaleAlgEquiv σ α f) j = coeff f j * skewNorm σ (α : F) j := by
  induction f using induction_on with
  | zero => simp
  | add n a p _ _ ih =>
    rw [map_add, coeff_add, coeff_add, add_mul, ih, skewPolyScaleAlgEquiv_monomial,
      coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp

/-- `skewPolyScaleAlgEquiv σ α` preserves `natDegree`. -/
@[simp]
theorem natDegree_skewPolyScaleAlgEquiv (σ : F ≃+* F) (α : Fˣ) (f : SkewPoly F σ) :
    (skewPolyScaleAlgEquiv σ α f).natDegree = f.natDegree := by
  refine le_antisymm ?_ ?_
  · refine natDegree_le_iff.mpr fun j hj ↦ ?_
    rw [coeff_skewPolyScaleAlgEquiv, coeff_eq_zero_of_natDegree_lt hj, zero_mul]
  · refine natDegree_le_iff.mpr fun j hj ↦ ?_
    have h0 := coeff_eq_zero_of_natDegree_lt (p := skewPolyScaleAlgEquiv σ α f) hj
    rw [coeff_skewPolyScaleAlgEquiv] at h0
    have hunit : IsUnit (skewNorm σ (α : F) j) := by
      have hprod : skewNorm σ (α : F) j * skewNorm σ (↑α⁻¹ : F) j = 1 := by
        rw [← skewNorm_mul, Units.mul_inv, skewNorm_one_base]
      exact ⟨⟨skewNorm σ (α : F) j, skewNorm σ (↑α⁻¹ : F) j, hprod, by rwa [mul_comm]⟩, rfl⟩
    exact hunit.mul_left_eq_zero.mp h0

/-- Transport of `X ^ n - C μ` under `skewPolyScaleAlgEquiv σ α` when `lam * N_n(α) = μ`. -/
theorem skewPolyScaleAlgEquiv_X_pow_sub_C (σ : F ≃+* F) (α : Fˣ)
    (n : ℕ) {lam μ : F} (h : lam * skewNorm σ (α : F) n = μ) :
    skewPolyScaleAlgEquiv σ α (X ^ n - C μ) =
      C (skewNorm σ (α : F) n) * (X ^ n - C lam) := by
  rw [map_sub, skewPolyScaleAlgEquiv_X_pow, skewPolyScaleAlgEquiv_C, mul_sub, ← C_mul,
    mul_comm (skewNorm σ (α : F) n) lam, h]

end ScaleAutomorphism

end Papers.arxiv_2311_17527
