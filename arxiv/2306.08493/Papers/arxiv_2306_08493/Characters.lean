module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. C. Andrade, J. MacMillan, "A Note on
   Twisted Moments of Dirichlet $L$-functions", arXiv:2306.08493 (v1),
   https://arxiv.org/abs/2306.08493v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MulChar.Orthogonality
public import Papers.arxiv_2306_08493.Defs

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative

/-!
# Primitive Dirichlet Characters, Orthogonality, and $L$-Functions over $\mathbb{F}_q[T]$

Foundational definitions and identities under standard Lean axioms for Dirichlet characters
modulo a monic polynomial over $\mathbb{F}_q[T]$, even and odd character counts, modulus lifting,
minimal monic conductors, primitive character orthogonality, primitive character counts
$\phi^*(R)$, and polynomial Dirichlet $L$-functions $L(s, \chi)$.

## Main declarations

* `Papers.arxiv_2306_08493.DirichletCharMod`, `Papers.arxiv_2306_08493.evalChar`,
  `Papers.arxiv_2306_08493.IsDirichletCharFunc`, `Papers.arxiv_2306_08493.IsEvenChar`,
  `Papers.arxiv_2306_08493.IsOddChar`, `Papers.arxiv_2306_08493.evenChars`,
  `Papers.arxiv_2306_08493.oddChars`, `Papers.arxiv_2306_08493.evenCharCount`,
  `Papers.arxiv_2306_08493.oddCharCount`: Dirichlet characters modulo $R$, parity classes, and
  closed-form counts $\phi^{\mathrm{ev}}(R) = \phi(R) / (q - 1)$.
* `Papers.arxiv_2306_08493.changeModulus`, `Papers.arxiv_2306_08493.IsInducedModulus`,
  `Papers.arxiv_2306_08493.conductorPoly`, `Papers.arxiv_2306_08493.IsPrimitiveChar`,
  `Papers.arxiv_2306_08493.primitiveChars`, `Papers.arxiv_2306_08493.polyPrimitiveTotient`:
  modulus lifting, minimal monic conductor, and primitive character sets.
* `Papers.arxiv_2306_08493.sum_primitiveChars_evalChar_mul_conj_ite`,
  `Papers.arxiv_2306_08493.sum_primitiveChars_evalChar_mul_conj_divisors_ite`,
  `Papers.arxiv_2306_08493.sum_primitiveChars_evalChar_mul_conj_eq_zero_of_not_isCoprime`,
  `Papers.arxiv_2306_08493.sum_primitiveChars_evalChar_mul_conj`,
  `Papers.arxiv_2306_08493.sum_primitiveChars_evalChar_mul_conj_divisors`,
  `Papers.arxiv_2306_08493.polyPrimitiveTotient_eq_sum_moebius_mul_totient`,
  `Papers.arxiv_2306_08493.polyPrimitiveTotient_mul_of_isCoprime`,
  `Papers.arxiv_2306_08493.polyPrimitiveTotient_prime_pow`,
  `Papers.arxiv_2306_08493.polyPrimitiveTotient_pos`: primitive character orthogonality and
  Möbius-totient evaluation and positivity of $\phi^*(R)$.
* `Papers.arxiv_2306_08493.dirichletL`,
  `Papers.arxiv_2306_08493.dirichletL_eq_sum_monicPolysLt`,
  `Papers.arxiv_2306_08493.sum_monicPolysOfNatDegree_evalChar_eq_zero`,
  `Papers.arxiv_2306_08493.summable_dirichletL_term`,
  `Papers.arxiv_2306_08493.tsum_dirichletL_term`: polynomial Dirichlet $L$-function $L(s, \chi)$,
  degree-slice character cancellation, and Dirichlet series convergence for $\Re(s) > 1$.

## Source correspondence

* `main.tex`, Section 2 (lines 201–298):
  * Definition 2.1 & parity (lines 201–210): `DirichletCharMod`, `evalChar`,
    `IsDirichletCharFunc`, `dirichletCharFuncEquiv`, `IsEvenChar`, `IsOddChar`, `evenChars`,
    `oddChars`, `evenCharCount`, `oddCharCount`, `mul_evenCharCount_eq_polyTotient`,
    `evenCharCount_eq_div`, `oddCharCount_eq_sub`.
  * Definition 2.2 (lines 211–221): `changeModulus`, `IsInducedModulus`, `conductorPoly`,
    `IsPrimitiveChar`, `primitiveChars`, `polyPrimitiveTotient`.
  * Definition 2.3 (lines 223–229): `dirichletL`, `dirichletL_eq_sum_monicPolysLt`,
    `sum_monicPolysOfNatDegree_evalChar_eq_zero`, `summable_dirichletL_term`,
    `tsum_dirichletL_term`.
  * Lemma 2.9 `\thlabel{Rmonicorthogrel}` (lines 280–289):
    `sum_primitiveChars_evalChar_mul_conj_ite`,
    `sum_primitiveChars_evalChar_mul_conj_divisors_ite`,
    `sum_primitiveChars_evalChar_mul_conj_eq_zero_of_not_isCoprime`,
    `sum_primitiveChars_evalChar_mul_conj`, `sum_primitiveChars_evalChar_mul_conj_divisors`.
  * Corollary 2.10 `\thlabel{Rprimmoniccor}` (lines 292–297):
    `polyPrimitiveTotient_eq_sum_moebius_mul_totient`,
    `polyPrimitiveTotient_eq_sum_moebius_mul_totient_divisors`,
    `polyPrimitiveTotient_mul_of_isCoprime`, `polyPrimitiveTotient_prime_pow`,
    `polyPrimitiveTotient_pos`.

## Formalization Notes

None in the definitions and exact identities formalized in this module (in Corollary 2.10,
positivity $\phi^*(R) > 0$ holds away from the single exceptional case $q = 2$ with a degree-$1$
prime dividing $R$ to exact exponent $1$, where $\phi(P) - 1 = 0$, as stated explicitly in
`polyPrimitiveTotient_pos`).
-/

@[expose] public section

namespace Papers.arxiv_2306_08493

open Polynomial

/-! ### 1. Dirichlet Characters, Parity, and Minimal Monic Conductors -/

section DirichletCharacters

variable {Fq : Type*} [Field Fq]

/-- Canonical type of complex-valued Dirichlet characters modulo `R : Fq[X]`:
`MulChar (Fq[X] ⧸ Ideal.span {R}) ℂ`. -/
abbrev DirichletCharMod (R : Fq[X]) : Type _ := MulChar (Fq[X] ⧸ Ideal.span {R}) ℂ

/-- Evaluation of a Dirichlet character `χ : DirichletCharMod R` on `f : Fq[X]`. -/
noncomputable def evalChar {R : Fq[X]} (χ : DirichletCharMod R) (f : Fq[X]) : ℂ :=
  χ (Ideal.Quotient.mk (Ideal.span {R}) f)

/-- Definitional unfolding of `evalChar`. -/
theorem evalChar_def {R : Fq[X]} (χ : DirichletCharMod R) (f : Fq[X]) :
    evalChar χ f = χ (Ideal.Quotient.mk (Ideal.span {R}) f) := rfl

@[simp, grind =] theorem evalChar_one_right {R : Fq[X]} (χ : DirichletCharMod R) :
    evalChar χ 1 = 1 := by simp [evalChar]
@[simp, grind =] theorem evalChar_mul {R : Fq[X]} (χ : DirichletCharMod R) (f g : Fq[X]) :
    evalChar χ (f * g) = evalChar χ f * evalChar χ g := by simp [evalChar]
@[simp, grind =] theorem evalChar_pow {R : Fq[X]} (χ : DirichletCharMod R) (f : Fq[X]) (n : ℕ) :
    evalChar χ (f ^ n) = evalChar χ f ^ n := by simp [evalChar]
@[simp, grind =] theorem evalChar_mul_char {R : Fq[X]} (χ ψ : DirichletCharMod R) (f : Fq[X]) :
    evalChar (χ * ψ) f = evalChar χ f * evalChar ψ f := rfl
@[simp, grind =] theorem evalChar_inv {R : Fq[X]} (χ : DirichletCharMod R) (f : Fq[X]) :
    evalChar χ⁻¹ f = (evalChar χ f)⁻¹ := by simp [evalChar, MulChar.inv_apply_eq_inv']

private theorem isUnit_quotient_mk_iff_isCoprime (R f : Fq[X]) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {R}) f) ↔ IsCoprime R f := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨a, b, hab⟩ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (Fq[X] ⧸ Ideal.span {R})ˣ).val
    have hmem : f * v - 1 ∈ Ideal.span {R} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ← hu, hv,
        Units.mul_inv, sub_self]
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨-a, v, by calc -a * R + v * f = (f * v - 1) - R * a + 1 := by ring
      _ = 1 := by rw [ha]; ring⟩
  · refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (Ideal.span {R}) b, ?_⟩
    have hz : Ideal.Quotient.mk (Ideal.span {R}) (a * R) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨a, mul_comm _ _⟩)
    rw [← map_mul, mul_comm, ← zero_add (Ideal.Quotient.mk _ (b * f)), ← hz, ← map_add, hab,
      map_one]

/-- Principal character modulo `R` evaluates to `1` when `IsCoprime R f` and `0` otherwise. -/
theorem evalChar_one_char {R : Fq[X]} (f : Fq[X]) [Decidable (IsCoprime R f)] :
    evalChar (1 : DirichletCharMod R) f = if IsCoprime R f then 1 else 0 := by
  rw [evalChar_def]
  by_cases hcop : IsCoprime R f
  · rw [ite_eq_left hcop, MulChar.one_apply ((isUnit_quotient_mk_iff_isCoprime R f).mpr hcop)]
  · rw [ite_eq_right hcop,
      MulChar.map_nonunit _ (mt (isUnit_quotient_mk_iff_isCoprime R f).mp hcop)]

@[simp, grind =] theorem evalChar_eq_zero_iff {R : Fq[X]} (χ : DirichletCharMod R) (f : Fq[X]) :
    evalChar χ f = 0 ↔ ¬ IsCoprime R f := by
  rw [evalChar_def, MulChar.apply_eq_zero_iff, isUnit_quotient_mk_iff_isCoprime]

theorem evalChar_congr_of_dvd_sub {R f g : Fq[X]} (χ : DirichletCharMod R) (h : R ∣ f - g) :
    evalChar χ f = evalChar χ g := by
  rw [evalChar_def, evalChar_def, Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h)]

theorem evalChar_ext {R : Fq[X]} {χ ψ : DirichletCharMod R}
    (h : ∀ f : Fq[X], evalChar χ f = evalChar ψ f) : χ = ψ := by
  refine MulChar.ext' fun x ↦ ?_; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x; exact h f

/-- Function-level predicate for a Dirichlet character modulo `R : Fq[X]`. -/
structure IsDirichletCharFunc (R : Fq[X]) (ψ : Fq[X] → ℂ) : Prop where
  periodic : ∀ f g : Fq[X], ψ (f + g * R) = ψ f
  map_one : ψ 1 = 1
  map_mul : ∀ f g : Fq[X], ψ (f * g) = ψ f * ψ g
  eq_zero_iff : ∀ f : Fq[X], ψ f = 0 ↔ ¬ IsCoprime R f

/-- Every `χ : DirichletCharMod R` satisfies `IsDirichletCharFunc R (evalChar χ)`. -/
theorem isDirichletCharFunc_evalChar {R : Fq[X]} (χ : DirichletCharMod R) :
    IsDirichletCharFunc R (evalChar χ) :=
  ⟨fun _ g ↦ evalChar_congr_of_dvd_sub χ ⟨g, by ring⟩, evalChar_one_right χ, evalChar_mul χ,
    evalChar_eq_zero_iff χ⟩

/-- Bijection between `DirichletCharMod R` and `{ψ // IsDirichletCharFunc R ψ}`. -/
noncomputable def dirichletCharFuncEquiv (R : Fq[X]) :
    DirichletCharMod R ≃ {ψ : Fq[X] → ℂ // IsDirichletCharFunc R ψ} where
  toFun χ := ⟨evalChar χ, isDirichletCharFunc_evalChar χ⟩
  invFun ψ :=
    { toFun := fun x ↦ Quotient.liftOn' x ψ.1 fun f g hfg ↦ by
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp
          ((Ideal.Quotient.eq (I := Ideal.span {R})).mp (Quotient.sound' hfg))
        have hfg' : f = g + q * R := by linear_combination hq
        rw [hfg', ψ.2.periodic]
      map_one' := ψ.2.map_one
      map_mul' := fun x y ↦ by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y; exact ψ.2.map_mul f g
      map_nonunit' := fun x hx ↦ by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact (ψ.2.eq_zero_iff f).mpr (mt (isUnit_quotient_mk_iff_isCoprime R f).mpr hx) }
  left_inv _ := evalChar_ext fun _ ↦ rfl
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)

/-- A Dirichlet character `χ` modulo `R` is **even** if `χ(c) = 1` for every `c ∈ Fqˣ`. -/
def IsEvenChar {R : Fq[X]} (χ : DirichletCharMod R) : Prop :=
  ∀ c : Fq, c ≠ 0 → evalChar χ (C c) = 1

/-- Definitional unfolding of `IsEvenChar`. -/
theorem isEvenChar_def {R : Fq[X]} (χ : DirichletCharMod R) :
    IsEvenChar χ ↔ ∀ c : Fq, c ≠ 0 → evalChar χ (C c) = 1 := Iff.rfl

/-- A Dirichlet character `χ` modulo `R` is **odd** if it is not even. -/
def IsOddChar {R : Fq[X]} (χ : DirichletCharMod R) : Prop := ¬ IsEvenChar χ

/-- Definitional unfolding of `IsOddChar`. -/
theorem isOddChar_def {R : Fq[X]} (χ : DirichletCharMod R) :
    IsOddChar χ ↔ ¬ IsEvenChar χ := Iff.rfl

/-- Canonical quotient ring homomorphism `(Fq[X] ⧸ (R)) →+* (Fq[X] ⧸ (F))` for `F ∣ R`. -/
noncomputable def factorModulus {F R : Fq[X]} (hFR : F ∣ R) :
    (Fq[X] ⧸ Ideal.span {R}) →+* (Fq[X] ⧸ Ideal.span {F}) :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hFR)

@[simp, grind =]
theorem factorModulus_mk {F R : Fq[X]} (hFR : F ∣ R) (f : Fq[X]) :
    factorModulus hFR (Ideal.Quotient.mk (Ideal.span {R}) f) =
      Ideal.Quotient.mk (Ideal.span {F}) f := rfl

/-- Unit-group homomorphism `(Fq[X] ⧸ (R))ˣ →* (Fq[X] ⧸ (F))ˣ` induced by `F ∣ R`. -/
noncomputable def unitsMapModulus {F R : Fq[X]} (hFR : F ∣ R) :
    (Fq[X] ⧸ Ideal.span {R})ˣ →* (Fq[X] ⧸ Ideal.span {F})ˣ :=
  Units.map (factorModulus hFR).toMonoidHom

private theorem unitsMapModulus_surjective {F R : Fq[X]} (hR : R ≠ 0) (hFR : F ∣ R) :
    Function.Surjective (unitsMapModulus hFR) := by
  classical
  have hcop_lift : ∀ x : Fq[X], IsCoprime F x → ∃ k : Fq[X], IsCoprime R (x + k * F) :=
    fun x hx ↦ by
      let ps : Finset Fq[X] := (monicIrredDivisors R).filter (fun P ↦ ¬ P ∣ x)
      refine ⟨∏ Q ∈ ps, Q,
        isCoprime_of_prime_dvd (fun ⟨hR0, _⟩ ↦ hR hR0) fun P hPp hPR hPsum ↦ ?_⟩
      obtain ⟨hP₀m, hassoc⟩ := monicAssociate_spec hPp.ne_zero
      let P₀ := C P.leadingCoeff⁻¹ * P
      have hP₀i : Irreducible P₀ := hassoc.irreducible_iff.mp hPp.irreducible
      have hP₀R : P₀ ∣ R := hassoc.dvd_iff_dvd_left.mp hPR
      have hP₀sum : P₀ ∣ x + (∏ Q ∈ ps, Q) * F := hassoc.dvd_iff_dvd_left.mp hPsum
      by_cases hP₀x : P₀ ∣ x
      · rcases hP₀i.prime.dvd_or_dvd ((dvd_add_right hP₀x).mp hP₀sum) with hprod | hPF
        · obtain ⟨Q, hQps, hP₀Q⟩ := hP₀i.prime.exists_mem_finset_dvd hprod
          obtain ⟨hQR, hnQx⟩ := Finset.mem_filter.mp hQps
          obtain ⟨_, hQm, hQi, _⟩ := mem_monicIrredDivisors_iff.mp hQR
          exact hnQx (Polynomial.eq_of_monic_of_associated hP₀m hQm
            (hP₀i.associated_of_dvd hQi hP₀Q) ▸ hP₀x)
        · exact hP₀i.not_isUnit (isCoprime_self.mp (isCoprime_of_dvd_of_dvd hx hPF hP₀x))
      · have hmem : P₀ ∈ ps := Finset.mem_filter.mpr
          ⟨(mem_monicIrredDivisors hR).mpr ⟨hP₀m, hP₀i, hP₀R⟩, hP₀x⟩
        exact hP₀x
          ((dvd_add_left (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hmem) F)).mp hP₀sum)
  intro u
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective u.val
  obtain ⟨k, hcopR⟩ := hcop_lift x ((isUnit_quotient_mk_iff_isCoprime F x).mp (hx.symm ▸ u.isUnit))
  refine ⟨((isUnit_quotient_mk_iff_isCoprime R (x + k * F)).mpr hcopR).unit, Units.ext ?_⟩
  change factorModulus hFR (((isUnit_quotient_mk_iff_isCoprime R (x + k * F)).mpr hcopR).unit : _) =
    u.val
  rw [IsUnit.unit_spec, factorModulus, Ideal.Quotient.factor_mk, map_add, map_mul,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl F)), mul_zero,
    add_zero, hx]

/-- Lifting homomorphism `DirichletCharMod F →* DirichletCharMod R` for `F ∣ R`. -/
noncomputable def changeModulus {F R : Fq[X]} (hFR : F ∣ R) :
    DirichletCharMod F →* DirichletCharMod R where
  toFun ψ := MulChar.ofUnitHom (ψ.toUnitHom.comp (unitsMapModulus hFR))
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [MulChar.mul_apply]

/-- Definitional unfolding of `changeModulus`. -/
theorem changeModulus_def {F R : Fq[X]} (hFR : F ∣ R) (ψ : DirichletCharMod F) :
    changeModulus hFR ψ = MulChar.ofUnitHom (ψ.toUnitHom.comp (unitsMapModulus hFR)) := rfl

/-- Unit-group homomorphism induced by `changeModulus`. -/
@[grind =] theorem changeModulus_toUnitHom {F R : Fq[X]} (hFR : F ∣ R)
    (ψ : DirichletCharMod F) :
    (changeModulus hFR ψ).toUnitHom = ψ.toUnitHom.comp (unitsMapModulus hFR) := by
  ext; simp [changeModulus_def]

/-- Pointwise evaluation of `changeModulus hFR ψ` on polynomials. -/
theorem evalChar_changeModulus {F R : Fq[X]} (hFR : F ∣ R) (ψ : DirichletCharMod F) (f : Fq[X])
    [Decidable (IsCoprime R f)] :
    evalChar (changeModulus hFR ψ) f = if IsCoprime R f then evalChar ψ f else 0 := by
  by_cases hcop : IsCoprime R f
  · rw [ite_eq_left hcop]
    let uR := ((isUnit_quotient_mk_iff_isCoprime R f).mpr hcop).unit
    have huR : (uR : Fq[X] ⧸ Ideal.span {R}) = Ideal.Quotient.mk (Ideal.span {R}) f :=
      IsUnit.unit_spec _
    rw [evalChar_def, ← huR, changeModulus_def, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
      MulChar.coe_toUnitHom]
    change ψ (factorModulus hFR (uR : _)) = evalChar ψ f
    rw [huR, factorModulus, Ideal.Quotient.factor_mk, evalChar_def]
  · rw [ite_eq_right hcop, (evalChar_eq_zero_iff _ _).mpr hcop]

theorem evalChar_changeModulus_of_isCoprime {F R : Fq[X]} (hFR : F ∣ R) (ψ : DirichletCharMod F)
    {f : Fq[X]} (hcop : IsCoprime R f) : evalChar (changeModulus hFR ψ) f = evalChar ψ f := by
  classical rw [evalChar_changeModulus, ite_eq_left hcop]

/-- Injectivity of `changeModulus hFR` when `R ≠ 0`. -/
theorem changeModulus_injective {F R : Fq[X]} (hR : R ≠ 0) (hFR : F ∣ R) :
    Function.Injective (changeModulus hFR) := by
  intro ψ₁ ψ₂ h; ext u; obtain ⟨v, rfl⟩ := unitsMapModulus_surjective hR hFR u
  simpa only [changeModulus_def, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
    MulChar.coe_toUnitHom] using congrArg (fun χ : DirichletCharMod R ↦ χ (v : _)) h

@[simp, grind =] theorem changeModulus_self {R : Fq[X]} (χ : DirichletCharMod R) :
    changeModulus (dvd_refl R) χ = χ := by
  ext u; rw [changeModulus_def, MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MulChar.coe_toUnitHom]
  congr 1; obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective u.val
  change factorModulus _ u.val = u.val; rw [← hf, factorModulus, Ideal.Quotient.factor_mk]

theorem changeModulus_trans {D F R : Fq[X]} (hDF : D ∣ F) (hFR : F ∣ R) (ψ : DirichletCharMod D) :
    changeModulus (hDF.trans hFR) ψ = changeModulus hFR (changeModulus hDF ψ) := by
  ext u
  rw [changeModulus_def, MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MulChar.coe_toUnitHom,
    changeModulus_def, MulChar.ofUnitHom_coe, MonoidHom.comp_apply, changeModulus_toUnitHom,
    MonoidHom.comp_apply, MulChar.coe_toUnitHom]
  congr 1; obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective u.val
  change factorModulus (hDF.trans hFR) u.val = factorModulus hDF (factorModulus hFR u.val)
  rw [← hf, factorModulus, factorModulus, factorModulus, Ideal.Quotient.factor_mk,
    Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk]

/-- `IsInducedModulus χ F` states `F ∣ R` and `χ = changeModulus hFR ψ` for some `ψ` mod `F`. -/
def IsInducedModulus {R : Fq[X]} (χ : DirichletCharMod R) (F : Fq[X]) : Prop :=
  ∃ (hFR : F ∣ R) (ψ : DirichletCharMod F), χ = changeModulus hFR ψ

/-- Definitional unfolding of `IsInducedModulus`. -/
theorem isInducedModulus_def {R : Fq[X]} (χ : DirichletCharMod R) (F : Fq[X]) :
    IsInducedModulus χ F ↔ ∃ (hFR : F ∣ R) (ψ : DirichletCharMod F), χ = changeModulus hFR ψ :=
  Iff.rfl

theorem isInducedModulus_self {R : Fq[X]} (χ : DirichletCharMod R) : IsInducedModulus χ R :=
  ⟨dvd_refl R, χ, (changeModulus_self χ).symm⟩

theorem isInducedModulus_iff_ker_le {F R : Fq[X]} (hR : R ≠ 0) (hFR : F ∣ R)
    (χ : DirichletCharMod R) :
    IsInducedModulus χ F ↔ (unitsMapModulus hFR).ker ≤ χ.toUnitHom.ker := by
  refine ⟨fun ⟨_, ψ, hψ⟩ u hu ↦ ?_, fun hker ↦ ?_⟩
  · rw [MonoidHom.mem_ker, hψ, changeModulus_toUnitHom, MonoidHom.comp_apply, hu, map_one]
  · let E := MonoidHom.liftOfSurjective _ (unitsMapModulus_surjective hR hFR) ⟨_, hker⟩
    have hE : E.comp (unitsMapModulus hFR) = χ.toUnitHom := MonoidHom.liftOfRightInverse_comp ..
    refine ⟨hFR, MulChar.ofUnitHom E, ?_⟩
    ext u
    rw [changeModulus_def, MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MulChar.coe_toUnitHom,
      MulChar.ofUnitHom_coe, ← MonoidHom.comp_apply, hE, MulChar.coe_toUnitHom]

theorem isInducedModulus_mono {D F R : Fq[X]} {χ : DirichletCharMod R}
    (hD : IsInducedModulus χ D) (hDF : D ∣ F) (hFR : F ∣ R) : IsInducedModulus χ F := by
  obtain ⟨_, ψ, rfl⟩ := hD; exact ⟨hFR, changeModulus hDF ψ, changeModulus_trans hDF hFR ψ⟩

private theorem isInducedModulus_gcd {F₁ F₂ R : Fq[X]} (hR : R ≠ 0) {χ : DirichletCharMod R}
    (h₁ : IsInducedModulus χ F₁) (h₂ : IsInducedModulus χ F₂) :
    ∃ G : Fq[X], G.Monic ∧ G ∣ F₁ ∧ G ∣ F₂ ∧ IsInducedModulus χ G := by
  classical
  obtain ⟨hF₁R, ψ₁, hχ₁⟩ := h₁; obtain ⟨hF₂R, ψ₂, hχ₂⟩ := h₂
  have hF₁0 : F₁ ≠ 0 := fun h0 ↦ hR (zero_dvd_iff.mp (h0 ▸ hF₁R))
  have hg₀_ne : EuclideanDomain.gcd F₁ F₂ ≠ 0 :=
    fun h0 ↦ hF₁0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  obtain ⟨hGm, hassoc⟩ := monicAssociate_spec hg₀_ne
  let G := C (EuclideanDomain.gcd F₁ F₂).leadingCoeff⁻¹ * EuclideanDomain.gcd F₁ F₂
  have hGF₁ : G ∣ F₁ := hassoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_left F₁ F₂)
  have hGF₂ : G ∣ F₂ := hassoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_right F₁ F₂)
  have hGR : G ∣ R := hGF₁.trans hF₁R
  refine ⟨G, hGm, hGF₁, hGF₂, (isInducedModulus_iff_ker_le hR hGR χ).mpr fun u hu ↦ ?_⟩
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective u.val
  have hx1_G : G ∣ x - 1 := by
    rw [MonoidHom.mem_ker, Units.ext_iff] at hu
    change factorModulus hGR u.val = 1 at hu
    rwa [← hx, factorModulus, Ideal.Quotient.factor_mk, ← map_one (Ideal.Quotient.mk _),
      Ideal.Quotient.eq, Ideal.mem_span_singleton] at hu
  obtain ⟨c, hc⟩ := hassoc.dvd_iff_dvd_left.mpr hx1_G
  have hab := EuclideanDomain.gcd_eq_gcd_ab F₁ F₂
  let y₀ : Fq[X] := 1 + F₂ * (EuclideanDomain.gcdB F₁ F₂ * c)
  have hy₀_F₁ : F₁ ∣ x - y₀ := ⟨EuclideanDomain.gcdA F₁ F₂ * c, by
    dsimp only [y₀]; linear_combination hc + c * hab⟩
  have hy₀_F₂ : F₂ ∣ y₀ - 1 := ⟨EuclideanDomain.gcdB F₁ F₂ * c, by dsimp only [y₀]; ring⟩
  have hcop_xR : IsCoprime R x := (isUnit_quotient_mk_iff_isCoprime R x).mp (hx.symm ▸ u.isUnit)
  have hcop_y₀F₁ : IsCoprime F₁ y₀ := by
    obtain ⟨q, hq⟩ := hy₀_F₁
    obtain ⟨a, b, hbez⟩ := isCoprime_of_dvd_of_dvd hcop_xR hF₁R (dvd_refl x)
    exact ⟨a + b * q, b, by linear_combination hbez - b * hq⟩
  have hcop_y₀_prod : IsCoprime (F₁ * F₂) y₀ :=
    hcop_y₀F₁.mul_left ⟨-(EuclideanDomain.gcdB F₁ F₂ * c), 1, by dsimp only [y₀]; ring⟩
  have hM0 : R * (F₁ * F₂) ≠ 0 :=
    mul_ne_zero hR (mul_ne_zero hF₁0 fun h0 ↦ hR (zero_dvd_iff.mp (h0 ▸ hF₂R)))
  have hdvd_M : F₁ * F₂ ∣ R * (F₁ * F₂) := dvd_mul_left _ _
  obtain ⟨w, hw⟩ := unitsMapModulus_surjective hM0 hdvd_M
    ((isUnit_quotient_mk_iff_isCoprime (F₁ * F₂) y₀).mpr hcop_y₀_prod).unit
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective w.val
  have hcop_zR : IsCoprime R z := isCoprime_of_dvd_of_dvd
    ((isUnit_quotient_mk_iff_isCoprime _ z).mp (hz.symm ▸ w.isUnit))
    (dvd_mul_right R (F₁ * F₂)) (dvd_refl z)
  have hz_y₀ : F₁ * F₂ ∣ z - y₀ := by
    have hval := congrArg Units.val hw
    change factorModulus hdvd_M w.val = Ideal.Quotient.mk _ y₀ at hval
    rwa [← hz, factorModulus, Ideal.Quotient.factor_mk, Ideal.Quotient.eq,
      Ideal.mem_span_singleton] at hval
  have hz_x_F₁ : F₁ ∣ z - x := by
    simpa [sub_sub_sub_cancel_right] using dvd_sub ((dvd_mul_right F₁ F₂).trans hz_y₀) hy₀_F₁
  have hz_1_F₂ : F₂ ∣ z - 1 := by
    simpa [sub_add_sub_cancel] using dvd_add ((dvd_mul_left F₂ F₁).trans hz_y₀) hy₀_F₂
  rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one, ← hx, ← evalChar_def]
  calc evalChar χ x
    _ = evalChar (changeModulus hF₁R ψ₁) x := by rw [← hχ₁]
    _ = evalChar ψ₁ x := evalChar_changeModulus_of_isCoprime hF₁R ψ₁ hcop_xR
    _ = evalChar ψ₁ z := (evalChar_congr_of_dvd_sub ψ₁ hz_x_F₁).symm
    _ = evalChar (changeModulus hF₁R ψ₁) z :=
        (evalChar_changeModulus_of_isCoprime hF₁R ψ₁ hcop_zR).symm
    _ = evalChar (changeModulus hF₂R ψ₂) z := by rw [← hχ₁, ← hχ₂]
    _ = evalChar ψ₂ z := evalChar_changeModulus_of_isCoprime hF₂R ψ₂ hcop_zR
    _ = evalChar ψ₂ 1 := evalChar_congr_of_dvd_sub ψ₂ hz_1_F₂
    _ = 1 := evalChar_one_right ψ₂

/-- Set of monic divisors `F` of `R` inducing `χ` (`∅` at `R = 0`). -/
noncomputable def inducedMonicDivisors {R : Fq[X]} (χ : DirichletCharMod R) : Finset Fq[X] := by
  classical exact (Polynomial.monicDivisors R).filter (IsInducedModulus χ)

/-- Definitional unfolding of `inducedMonicDivisors`. -/
theorem inducedMonicDivisors_def {R : Fq[X]} (χ : DirichletCharMod R)
    [DecidablePred (IsInducedModulus χ)] :
    inducedMonicDivisors χ = (Polynomial.monicDivisors R).filter (IsInducedModulus χ) := by
  ext F; simp [inducedMonicDivisors]

theorem self_mem_inducedMonicDivisors {R : Fq[X]} (hR : R.Monic) (χ : DirichletCharMod R) :
    R ∈ inducedMonicDivisors χ := by
  classical
  rw [inducedMonicDivisors_def, Finset.mem_filter, mem_monicDivisors_of_ne_zero hR.ne_zero]
  exact ⟨⟨hR, dvd_refl R⟩, isInducedModulus_self χ⟩

/-- **Conductor polynomial** of `χ : DirichletCharMod R`: the unique monic divisor of `R` of
minimal degree that induces `χ` (totalized to `0` at `R = 0`). -/
noncomputable def conductorPoly {R : Fq[X]} (χ : DirichletCharMod R) : Fq[X] := by
  classical
  exact if hne : ((inducedMonicDivisors χ : Set Fq[X])).Nonempty then
    Function.argminOn Polynomial.natDegree (inducedMonicDivisors χ : Set Fq[X]) hne
  else 0

private theorem conductorPoly_mem_inducedMonicDivisors {R : Fq[X]} (hR : R.Monic)
    (χ : DirichletCharMod R) : conductorPoly χ ∈ inducedMonicDivisors χ := by
  classical
  have hne : ((inducedMonicDivisors χ : Set Fq[X])).Nonempty :=
    ⟨R, self_mem_inducedMonicDivisors hR χ⟩
  unfold conductorPoly; rw [dite_eq_left hne]
  exact Function.argminOn_mem Polynomial.natDegree (inducedMonicDivisors χ : Set Fq[X]) hne

private theorem conductorPoly_natDegree_le {R F : Fq[X]} (hR : R.Monic)
    {χ : DirichletCharMod R} (hF : F ∈ inducedMonicDivisors χ) :
    (conductorPoly χ).natDegree ≤ F.natDegree := by
  classical
  have hne : ((inducedMonicDivisors χ : Set Fq[X])).Nonempty :=
    ⟨R, self_mem_inducedMonicDivisors hR χ⟩
  unfold conductorPoly; rw [dite_eq_left hne]
  exact Function.argminOn_le Polynomial.natDegree (inducedMonicDivisors χ : Set Fq[X]) hF

/-- For monic `R`, `conductorPoly χ` is monic, divides `R`, and induces `χ`. -/
theorem conductorPoly_spec {R : Fq[X]} (hR : R.Monic) (χ : DirichletCharMod R) :
    (conductorPoly χ).Monic ∧ conductorPoly χ ∣ R ∧ IsInducedModulus χ (conductorPoly χ) := by
  classical
  have hmem := conductorPoly_mem_inducedMonicDivisors hR χ
  rw [inducedMonicDivisors_def, Finset.mem_filter, mem_monicDivisors_of_ne_zero hR.ne_zero] at hmem
  exact ⟨hmem.1.1, hmem.1.2, hmem.2⟩

/-- **Universal divisibility property of `conductorPoly`**: for monic `R` and any divisor `F ∣ R`,
`IsInducedModulus χ F ↔ conductorPoly χ ∣ F`. -/
theorem isInducedModulus_iff_conductorPoly_dvd {R F : Fq[X]} (hR : R.Monic) (hFR : F ∣ R)
    (χ : DirichletCharMod R) : IsInducedModulus χ F ↔ conductorPoly χ ∣ F := by
  classical
  obtain ⟨hCm, hCR, hCind⟩ := conductorPoly_spec hR χ
  refine ⟨fun hFind ↦ ?_, fun hCF ↦ isInducedModulus_mono hCind hCF hFR⟩
  obtain ⟨G, hGm, hGC, hGF, hGind⟩ := isInducedModulus_gcd hR.ne_zero hCind hFind
  have hGmem : G ∈ inducedMonicDivisors χ := by
    rw [inducedMonicDivisors_def, Finset.mem_filter, mem_monicDivisors_of_ne_zero hR.ne_zero]
    exact ⟨⟨hGm, hGC.trans hCR⟩, hGind⟩
  have hdeg_le := conductorPoly_natDegree_le hR hGmem
  obtain ⟨q, hq⟩ := hGC
  have hqm : q.Monic := monic_of_mul_monic_left hGm (hq ▸ hCm)
  have hqdeg : q.natDegree = 0 := by have := hGm.natDegree_mul hqm; rw [← hq] at this; omega
  have hc := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
  rw [hc] at hqm hq; rw [Monic.def, leadingCoeff_C] at hqm; rw [hqm, C_1, mul_one] at hq
  exact hq ▸ hGF

/-- Invariance of `conductorPoly` under `changeModulus` between monic moduli. -/
theorem conductorPoly_changeModulus {F R : Fq[X]} (hF : F.Monic) (hR : R.Monic) (hFR : F ∣ R)
    (ψ : DirichletCharMod F) : conductorPoly (changeModulus hFR ψ) = conductorPoly ψ := by
  obtain ⟨hC₁m, _, hC₁ind⟩ := conductorPoly_spec hR (changeModulus hFR ψ)
  obtain ⟨hC₂m, hC₂F, hC₂ind⟩ := conductorPoly_spec hF ψ
  have h12 : conductorPoly (changeModulus hFR ψ) ∣ conductorPoly ψ := by
    refine (isInducedModulus_iff_conductorPoly_dvd hR (hC₂F.trans hFR) _).mp ?_
    obtain ⟨hCF, ψ₀, hψ₀⟩ := hC₂ind
    exact ⟨hCF.trans hFR, ψ₀, by rw [changeModulus_trans hCF hFR ψ₀, ← hψ₀]⟩
  have h21 : conductorPoly ψ ∣ conductorPoly (changeModulus hFR ψ) := by
    have hC₁F : conductorPoly (changeModulus hFR ψ) ∣ F :=
      (isInducedModulus_iff_conductorPoly_dvd hR hFR _).mp ⟨hFR, ψ, rfl⟩
    refine (isInducedModulus_iff_conductorPoly_dvd hF hC₁F ψ).mp ?_
    obtain ⟨_, ψ₀, hψ₀⟩ := hC₁ind
    exact ⟨hC₁F, ψ₀, changeModulus_injective hR.ne_zero hFR
      (by rw [← changeModulus_trans hC₁F hFR ψ₀, ← hψ₀])⟩
  exact Polynomial.eq_of_monic_of_associated hC₁m hC₂m (associated_of_dvd_dvd h12 h21)

/-- A Dirichlet character `χ : DirichletCharMod R` is **primitive** if `conductorPoly χ = R`. -/
def IsPrimitiveChar {R : Fq[X]} (χ : DirichletCharMod R) : Prop := conductorPoly χ = R

/-- Definitional unfolding of `IsPrimitiveChar`. -/
theorem isPrimitiveChar_def {R : Fq[X]} (χ : DirichletCharMod R) :
    IsPrimitiveChar χ ↔ conductorPoly χ = R := Iff.rfl

/-- Proper-divisor characterization of `IsPrimitiveChar` for monic `R`. -/
theorem isPrimitiveChar_iff_forall_proper_monic_divisor {R : Fq[X]} (hR : R.Monic)
    (χ : DirichletCharMod R) :
    IsPrimitiveChar χ ↔ ∀ F : Fq[X], F.Monic → F ∣ R → F ≠ R → ¬ IsInducedModulus χ F := by
  obtain ⟨hCm, hCR, hCind⟩ := conductorPoly_spec hR χ
  refine ⟨fun hprim F hFm hFR hFne hFind ↦ hFne ?_, fun hall ↦ ?_⟩
  · have hRF : R ∣ F := hprim ▸ (isInducedModulus_iff_conductorPoly_dvd hR hFR χ).mp hFind
    exact Polynomial.eq_of_monic_of_associated hFm hR (associated_of_dvd_dvd hFR hRF)
  · rw [isPrimitiveChar_def]; by_contra hne; exact hall (conductorPoly χ) hCm hCR hne hCind

/-- At modulus `1`, the trivial character is primitive. -/
theorem isPrimitiveChar_one_mod_one : IsPrimitiveChar (1 : DirichletCharMod (1 : Fq[X])) := by
  obtain ⟨hCm, hC1, _⟩ := conductorPoly_spec monic_one (1 : DirichletCharMod (1 : Fq[X]))
  exact monic_eq_one_of_isUnit hCm (isUnit_of_dvd_one hC1)

/-- For monic `R ≠ 1`, the principal character `1 : DirichletCharMod R` is not primitive. -/
theorem not_isPrimitiveChar_one_of_ne_one {R : Fq[X]} (hR : R.Monic) (hR1 : R ≠ 1) :
    ¬ IsPrimitiveChar (1 : DirichletCharMod R) := by
  rw [isPrimitiveChar_iff_forall_proper_monic_divisor hR]; intro hall
  exact hall 1 monic_one (one_dvd R) hR1.symm
    ⟨one_dvd R, 1, (map_one (changeModulus (one_dvd R))).symm⟩

/-- Every nontrivial character modulo a monic irreducible polynomial `P` is primitive. -/
theorem isPrimitiveChar_of_irreducible {P : Fq[X]} (hPm : P.Monic) (hPi : Irreducible P)
    {χ : DirichletCharMod P} (hχ : χ ≠ 1) : IsPrimitiveChar χ := by
  rw [isPrimitiveChar_iff_forall_proper_monic_divisor hPm]
  rintro F hFm hFP hFne ⟨_, ψ, rfl⟩
  rcases hPi.dvd_iff.mp hFP with hu | hassoc
  · have hF1 : F = 1 := monic_eq_one_of_isUnit hFm hu
    subst hF1
    have hψ1 : ψ = 1 := by
      ext u
      have : Subsingleton (Fq[X] ⧸ Ideal.span {(1 : Fq[X])}) :=
        Ideal.span_singleton_one (α := Fq[X]) ▸ Submodule.Quotient.subsingleton_iff.mpr rfl
      rw [Subsingleton.elim u 1, Units.val_one, MulChar.map_one, MulChar.map_one]
    exact hχ (by rw [hψ1, map_one])
  · exact hFne (Polynomial.eq_of_monic_of_associated hFm hPm hassoc.symm)

theorem isPrimitiveChar_inv {R : Fq[X]} (hR : R.Monic) {χ : DirichletCharMod R}
    (hχ : IsPrimitiveChar χ) : IsPrimitiveChar χ⁻¹ := by
  rw [isPrimitiveChar_iff_forall_proper_monic_divisor hR] at hχ ⊢
  rintro F hFm hFR hFne ⟨_, ψ, hψ⟩
  exact hχ F hFm hFR hFne ⟨hFR, ψ⁻¹, by rw [map_inv, ← hψ, inv_inv]⟩

end DirichletCharacters

/-! ### 2. Finite Character Sets, Even/Odd Counts, and Primitive Orthogonality -/

section FiniteDirichletCharacters

variable {Fq : Type*} [Field Fq] [Finite Fq]

private theorem finite_quotient_span {R : Fq[X]} (hR : R ≠ 0) : Finite (Fq[X] ⧸ Ideal.span {R}) :=
  Nat.finite_of_card_ne_zero ((Polynomial.natCard_quotient_span_eq_polyNorm hR).trans_ne
    (Polynomial.polyNorm_pos_iff.mpr hR).ne')

private theorem hasEnoughRootsOfUnity_quotient {R : Fq[X]} (hR : R ≠ 0) :
    HasEnoughRootsOfUnity ℂ (Monoid.exponent (Fq[X] ⧸ Ideal.span {R})ˣ) := by
  have _ : Finite (Fq[X] ⧸ Ideal.span {R}) := finite_quotient_span hR
  have _ : NeZero (Monoid.exponent (Fq[X] ⧸ Ideal.span {R})ˣ) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  exact MulChar.hasEnoughRootsOfUnity_complex _

/-- For nonzero `R : Fq[X]`, `DirichletCharMod R` is finite. -/
theorem finite_dirichletCharMod {R : Fq[X]} (hR : R ≠ 0) : Finite (DirichletCharMod R) := by
  have _ := finite_quotient_span hR
  have _ := hasEnoughRootsOfUnity_quotient hR
  exact Finite.of_equiv _
    (MulChar.nonempty_mulEquiv_units (M := Fq[X] ⧸ Ideal.span {R}) (R := ℂ)).some.symm.toEquiv

/-- Finite set of all Dirichlet characters modulo `R` (`∅` at `R = 0`). -/
noncomputable def allChars (R : Fq[X]) : Finset (DirichletCharMod R) := by
  classical
  exact if hR : R = 0 then ∅ else
    have _ : Finite (DirichletCharMod R) := finite_dirichletCharMod hR
    (Set.univ : Set (DirichletCharMod R)).toFinite.toFinset

theorem mem_allChars {R : Fq[X]} (hR : R ≠ 0) (χ : DirichletCharMod R) : χ ∈ allChars R := by
  classical unfold allChars; rw [dite_eq_right hR]; simp

@[simp, grind =] theorem allChars_zero : allChars (0 : Fq[X]) = ∅ := by
  classical unfold allChars; rw [dite_eq_left rfl]

/-- Cardinality of `allChars R` equals `Polynomial.polyTotient R`. -/
@[simp, grind =] theorem card_allChars (R : Fq[X]) :
    (allChars R).card = Polynomial.polyTotient R := by
  classical
  by_cases hR : R = 0
  · subst hR; simp
  · unfold allChars; rw [dite_eq_right hR]
    have _ := finite_quotient_span hR
    have _ := finite_dirichletCharMod hR
    have _ := hasEnoughRootsOfUnity_quotient hR
    let _ : Fintype (DirichletCharMod R) := Fintype.ofFinite _
    rw [Set.Finite.toFinset_univ, Finset.card_univ, ← Nat.card_eq_fintype_card,
      MulChar.natCard_eq_natCard_units, Polynomial.polyTotient_of_ne_zero hR]

/-- Finite set of **primitive** Dirichlet characters modulo `R` (`∅` at `R = 0`). -/
noncomputable def primitiveChars (R : Fq[X]) : Finset (DirichletCharMod R) := by
  classical exact (allChars R).filter IsPrimitiveChar

/-- Definitional unfolding of `primitiveChars`. -/
theorem primitiveChars_def (R : Fq[X])
    [DecidablePred (IsPrimitiveChar : DirichletCharMod R → Prop)] :
    primitiveChars R = (allChars R).filter IsPrimitiveChar := by ext χ; simp [primitiveChars]

@[simp, grind =] theorem mem_primitiveChars_iff {R : Fq[X]} {χ : DirichletCharMod R} :
    χ ∈ primitiveChars R ↔ R ≠ 0 ∧ IsPrimitiveChar χ := by
  classical
  by_cases hR : R = 0
  · subst hR; simp [primitiveChars_def]
  · rw [primitiveChars_def, Finset.mem_filter, and_iff_right (mem_allChars hR χ), and_iff_right hR]

theorem mem_primitiveChars {R : Fq[X]} (hR : R ≠ 0) {χ : DirichletCharMod R} :
    χ ∈ primitiveChars R ↔ IsPrimitiveChar χ := by simp [hR]

/-- Number $\phi^*(R)$ of primitive Dirichlet characters modulo `R` (`0` at `R = 0`). -/
noncomputable def polyPrimitiveTotient (R : Fq[X]) : ℕ := (primitiveChars R).card

/-- Definitional unfolding of `polyPrimitiveTotient`. -/
theorem polyPrimitiveTotient_def (R : Fq[X]) :
    polyPrimitiveTotient R = (primitiveChars R).card := rfl

@[simp, grind =] theorem polyPrimitiveTotient_zero : polyPrimitiveTotient (0 : Fq[X]) = 0 := by
  classical simp [polyPrimitiveTotient_def, primitiveChars_def]

/-- Finite set of **even** Dirichlet characters modulo `R`. -/
noncomputable def evenChars (R : Fq[X]) : Finset (DirichletCharMod R) := by
  classical exact (allChars R).filter IsEvenChar

/-- Finite set of **odd** Dirichlet characters modulo `R`. -/
noncomputable def oddChars (R : Fq[X]) : Finset (DirichletCharMod R) := by
  classical exact (allChars R).filter IsOddChar

/-- Number $\phi^{\mathrm{ev}}(R)$ of even Dirichlet characters modulo `R`. -/
noncomputable def evenCharCount (R : Fq[X]) : ℕ := (evenChars R).card

/-- Number $\phi^{\mathrm{od}}(R)$ of odd Dirichlet characters modulo `R`. -/
noncomputable def oddCharCount (R : Fq[X]) : ℕ := (oddChars R).card

/-- `evenCharCount R + oddCharCount R = Polynomial.polyTotient R`. -/
theorem evenCharCount_add_oddCharCount (R : Fq[X]) :
    evenCharCount R + oddCharCount R = Polynomial.polyTotient R := by
  classical
  dsimp only [evenCharCount, oddCharCount, evenChars, oddChars]
  have hnot : (allChars R).filter IsOddChar = (allChars R).filter (fun χ ↦ ¬ IsEvenChar χ) :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [hnot, Finset.card_filter_add_card_filter_not, card_allChars]

/-- Closed-form count of even Dirichlet characters for `1 ≤ R.natDegree`:
`(Nat.card Fq - 1) * evenCharCount R = Polynomial.polyTotient R`. -/
theorem mul_evenCharCount_eq_polyTotient {R : Fq[X]} (hd : 1 ≤ R.natDegree) :
    (Nat.card Fq - 1) * evenCharCount R = Polynomial.polyTotient R := by
  classical
  have hR0 : R ≠ 0 := by intro h; simp [h] at hd
  have _ := finite_quotient_span hR0
  have _ := finite_dirichletCharMod hR0
  have _ := hasEnoughRootsOfUnity_quotient hR0
  let ιC : Fqˣ →* (Fq[X] ⧸ Ideal.span {R})ˣ :=
    Units.map ((Ideal.Quotient.mk (Ideal.span {R})).comp C).toMonoidHom
  have hιC_inj : Function.Injective ιC := fun u₁ u₂ heq ↦ by
    have hval := congrArg Units.val heq
    change Ideal.Quotient.mk (Ideal.span {R}) (C u₁.val) =
      Ideal.Quotient.mk (Ideal.span {R}) (C u₂.val) at hval
    rw [Ideal.Quotient.eq, ← C_sub, Ideal.mem_span_singleton] at hval
    apply Units.ext; by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hval (C_ne_zero.mpr (sub_ne_zero.mpr hne))
    rw [natDegree_C] at hle; omega
  have heven_iff : ∀ χ : DirichletCharMod R,
      IsEvenChar χ ↔ χ ∈ MulChar.annihilatorSubgroup ℂ ιC.range := fun χ ↦ by
    rw [MulChar.mem_annihilatorSubgroup_iff]
    refine ⟨fun hev u ⟨c, hc⟩ ↦ ?_,
      fun hann c hc0 ↦ hann (ιC (Units.mk0 c hc0)) ⟨Units.mk0 c hc0, rfl⟩⟩
    rw [← hc]; exact hev c.val c.ne_zero
  have hcard_even : evenCharCount R = Nat.card (MulChar.annihilatorSubgroup ℂ ιC.range) := by
    let _ : Fintype (DirichletCharMod R) := Fintype.ofFinite _
    dsimp only [evenCharCount, evenChars]; unfold allChars; rw [dite_eq_right hR0]
    have h1 : ((Set.univ : Set (DirichletCharMod R)).toFinite.toFinset.filter IsEvenChar).card =
        (Finset.univ.filter IsEvenChar : Finset (DirichletCharMod R)).card := by
      rw [Set.Finite.toFinset_univ]
    rw [h1, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight heven_iff)
  have hcard_range : Nat.card ιC.range = Nat.card Fq - 1 := by
    have heq1 : Nat.card ιC.range = Nat.card Fqˣ :=
      (Nat.card_congr (Equiv.ofInjective ιC hιC_inj)).symm
    have hsum : Nat.card {x : Fq // x = 0} + Nat.card {x : Fq // ¬ x = 0} = Nat.card Fq := by
      rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl (· = (0 : Fq)))]
    have hzero : Nat.card {x : Fq // x = 0} = 1 := Nat.card_unique
    have hunits : Nat.card Fqˣ = Nat.card {x : Fq // ¬ x = 0} := Nat.card_congr unitsEquivNeZero
    omega
  rw [hcard_even, MulChar.natCard_annihilatorSubgroup, ← hcard_range,
    Subgroup.card_mul_index, Polynomial.polyTotient_of_ne_zero hR0]

/-- `evenCharCount R = Polynomial.polyTotient R / (Nat.card Fq - 1)` when `1 ≤ R.natDegree`. -/
theorem evenCharCount_eq_div {R : Fq[X]} (hd : 1 ≤ R.natDegree) :
    evenCharCount R = Polynomial.polyTotient R / (Nat.card Fq - 1) := by
  have hq2 : 2 ≤ Nat.card Fq := Finite.one_lt_card
  rw [← mul_evenCharCount_eq_polyTotient hd, Nat.mul_div_cancel_left _ (by omega)]

/-- `oddCharCount R = Polynomial.polyTotient R - Polynomial.polyTotient R / (Nat.card Fq - 1)` when
`1 ≤ R.natDegree`. -/
theorem oddCharCount_eq_sub {R : Fq[X]} (hd : 1 ≤ R.natDegree) :
    oddCharCount R = Polynomial.polyTotient R - Polynomial.polyTotient R / (Nat.card Fq - 1) := by
  have h := evenCharCount_add_oddCharCount R; rw [evenCharCount_eq_div hd] at h; omega

/-- Full orthogonality over all Dirichlet characters modulo `R` (`R ≠ 0`). -/
theorem sum_allChars_evalChar_mul_conj {R : Fq[X]} (hR : R ≠ 0) (A B : Fq[X])
    [Decidable (IsCoprime R (A * B) ∧ R ∣ A - B)] :
    ∑ χ ∈ allChars R, evalChar χ A * star (evalChar χ B) =
      if IsCoprime R (A * B) ∧ R ∣ A - B then (Polynomial.polyTotient R : ℂ) else 0 := by
  classical
  have _ := finite_quotient_span hR
  have _ := finite_dirichletCharMod hR
  have _ := hasEnoughRootsOfUnity_quotient hR
  let _ : Fintype (DirichletCharMod R) := Fintype.ofFinite _
  have hall : allChars R = Finset.univ := by
    unfold allChars; rw [dite_eq_right hR, Set.Finite.toFinset_univ]
  rw [hall]; simp_rw [evalChar_def, MulChar.star_apply_complex]
  by_cases hB : IsCoprime R B
  · let uB := ((isUnit_quotient_mk_iff_isCoprime R B).mpr hB).unit
    have huB : (uB : Fq[X] ⧸ Ideal.span {R}) = Ideal.Quotient.mk (Ideal.span {R}) B :=
      IsUnit.unit_spec _
    simp_rw [← huB]
    rw [MulChar.sum_mul_inv_apply_unit, Polynomial.polyTotient_of_ne_zero hR, huB]
    have heq_iff : (Ideal.Quotient.mk (Ideal.span {R}) A = Ideal.Quotient.mk (Ideal.span {R}) B) ↔
        (IsCoprime R (A * B) ∧ R ∣ A - B) := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨fun hdvd ↦ ⟨?_, hdvd⟩, fun h ↦ h.2⟩
      have huA : IsUnit (Ideal.Quotient.mk (Ideal.span {R}) A) := by
        rw [Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hdvd)]; exact uB.isUnit
      exact ((isUnit_quotient_mk_iff_isCoprime R A).mp huA).mul_right hB
    by_cases hmk : Ideal.Quotient.mk (Ideal.span {R}) A = Ideal.Quotient.mk (Ideal.span {R}) B
    · rw [ite_eq_left hmk, ite_eq_left (heq_iff.mp hmk)]
    · rw [ite_eq_right hmk, ite_eq_right (mt heq_iff.mpr hmk)]
  · rw [MulChar.sum_mul_inv_apply_of_not_isUnit (mt (isUnit_quotient_mk_iff_isCoprime R B).mp hB),
      ite_eq_right (fun h ↦ hB h.1.of_mul_right_right)]

private theorem sum_allChars_eq_sum_monicDivisors_primitiveChars {R : Fq[X]} (hR : R.Monic)
    {β : Type*} [AddCommMonoid β] (Φ : DirichletCharMod R → β) :
    ∑ χ ∈ allChars R, Φ χ =
      ∑ F ∈ (Polynomial.monicDivisors R).attach,
        ∑ ψ ∈ primitiveChars F.1,
          Φ (changeModulus ((mem_monicDivisors_of_ne_zero hR.ne_zero).mp F.2).2 ψ) := by
  classical
  have hmaps : ∀ χ ∈ allChars R, conductorPoly χ ∈ Polynomial.monicDivisors R := fun χ _ ↦ by
    obtain ⟨hCm, hCR, _⟩ := conductorPoly_spec hR χ
    exact (mem_monicDivisors_of_ne_zero hR.ne_zero).mpr ⟨hCm, hCR⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_attach (Polynomial.monicDivisors R)]
  refine Finset.sum_congr rfl fun ⟨F, hF⟩ _ ↦ ?_
  obtain ⟨hFm, hFR⟩ := (mem_monicDivisors_of_ne_zero hR.ne_zero).mp hF
  symm
  refine Finset.sum_bij (fun ψ _ ↦ changeModulus hFR ψ) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ψ hψ
    rw [Finset.mem_filter]
    refine ⟨mem_allChars hR.ne_zero _, ?_⟩
    rw [conductorPoly_changeModulus hFm hR hFR ψ]
    exact (mem_primitiveChars hFm.ne_zero).mp hψ
  · exact fun _ _ _ _ heq ↦ changeModulus_injective hR.ne_zero hFR heq
  · intro χ hχ
    obtain ⟨_, hcond⟩ := Finset.mem_filter.mp hχ
    have hFind : IsInducedModulus χ F := by
      rw [isInducedModulus_iff_conductorPoly_dvd hR hFR χ, hcond]
    obtain ⟨_, ψ, rfl⟩ := hFind
    refine ⟨ψ, (mem_primitiveChars hFm.ne_zero).mpr ?_, rfl⟩
    rw [isPrimitiveChar_def, ← conductorPoly_changeModulus hFm hR hFR ψ]; exact hcond

omit [Finite Fq] in
private theorem divByMonic_mul_self_of_dvd {R E : Fq[X]} (hEm : E.Monic) (hdvd : E ∣ R) :
    E * (R /ₘ E) = R := by
  have hm := Polynomial.modByMonic_add_div R E
  rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hEm).mpr hdvd, zero_add] at hm

omit [Finite Fq] in
private theorem moebius_inversion_monicDivisors {A : Type*} [CommRing A] {R : Fq[X]} (hR : R.Monic)
    (G H : Fq[X] → A)
    (hGH : ∀ D : Fq[X], D.Monic → D ∣ R → G D = ∑ F ∈ Polynomial.monicDivisors D, H F) :
    H R = ∑ E ∈ Polynomial.monicDivisors R, (polyMoebius E : A) * G (R /ₘ E) := by
  classical
  have hdiv_spec : ∀ E ∈ Polynomial.monicDivisors R,
      (R /ₘ E).Monic ∧ R = E * (R /ₘ E) ∧ (R /ₘ E) ∣ R := fun E hE ↦ by
    obtain ⟨hEm, hdvd⟩ := (mem_monicDivisors_of_ne_zero hR.ne_zero).mp hE
    have hRE := (divByMonic_mul_self_of_dvd hEm hdvd).symm
    exact ⟨monic_of_mul_monic_left hEm (hRE ▸ hR), hRE, ⟨E, hRE.trans (mul_comm _ _)⟩⟩
  have hrhs : ∑ E ∈ Polynomial.monicDivisors R, (polyMoebius E : A) * G (R /ₘ E) =
      ∑ E ∈ Polynomial.monicDivisors R,
        ∑ F ∈ Polynomial.monicDivisors (R /ₘ E), (polyMoebius E : A) * H F :=
    Finset.sum_congr rfl fun E hE ↦ by
      obtain ⟨hQm, _, hQR⟩ := hdiv_spec E hE
      rw [hGH (R /ₘ E) hQm hQR, Finset.mul_sum]
  rw [hrhs]
  have hswap :
      ∑ E ∈ Polynomial.monicDivisors R,
        ∑ F ∈ Polynomial.monicDivisors (R /ₘ E), (polyMoebius E : A) * H F =
      ∑ F ∈ Polynomial.monicDivisors R,
        H F * ∑ E ∈ Polynomial.monicDivisors (R /ₘ F), (polyMoebius E : A) := by
    rw [Finset.sum_sigma']
    conv_rhs => rw [Finset.sum_congr rfl fun F _ ↦ Finset.mul_sum _ _ _, Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
      (fun p _ ↦ mul_comm (polyMoebius p.1 : A) _)
    · rintro ⟨E, F⟩ hp; simp only [Finset.mem_sigma] at hp ⊢
      obtain ⟨hEm, _⟩ := (mem_monicDivisors_of_ne_zero hR.ne_zero).mp hp.1
      obtain ⟨hQm, hRE, _⟩ := hdiv_spec E hp.1
      obtain ⟨hFm, c, hc⟩ := (mem_monicDivisors_of_ne_zero hQm.ne_zero).mp hp.2
      have hFR : F ∈ Polynomial.monicDivisors R :=
        (mem_monicDivisors_of_ne_zero hR.ne_zero).mpr ⟨hFm, ⟨E * c, by rw [hRE, hc]; ring⟩⟩
      obtain ⟨hQ'm, hRF, _⟩ := hdiv_spec F hFR
      have hEc : R /ₘ F = E * c :=
        mul_left_cancel₀ hFm.ne_zero (by rw [← hRF, hRE, hc]; ring)
      exact ⟨hFR, (mem_monicDivisors_of_ne_zero hQ'm.ne_zero).mpr ⟨hEm, ⟨c, hEc⟩⟩⟩
    · rintro ⟨E₁, F₁⟩ _ ⟨E₂, F₂⟩ _ h; injection h with hF hE; subst hF hE; rfl
    · rintro ⟨F, E⟩ hp; simp only [Finset.mem_sigma] at hp
      obtain ⟨hFm, _⟩ := (mem_monicDivisors_of_ne_zero hR.ne_zero).mp hp.1
      obtain ⟨hQ'm, hRF, _⟩ := hdiv_spec F hp.1
      obtain ⟨hEm, c, hc⟩ := (mem_monicDivisors_of_ne_zero hQ'm.ne_zero).mp hp.2
      have hER : E ∈ Polynomial.monicDivisors R :=
        (mem_monicDivisors_of_ne_zero hR.ne_zero).mpr ⟨hEm, ⟨F * c, by rw [hRF, hc]; ring⟩⟩
      obtain ⟨hQm, hRE, _⟩ := hdiv_spec E hER
      have hFc : R /ₘ E = F * c :=
        mul_left_cancel₀ hEm.ne_zero (by rw [← hRE, hRF, hc]; ring)
      exact ⟨⟨E, F⟩, Finset.mem_sigma.mpr
        ⟨hER, (mem_monicDivisors_of_ne_zero hQm.ne_zero).mpr ⟨hFm, ⟨c, hFc⟩⟩⟩, rfl⟩
  rw [hswap]
  have hsingle : ∀ F ∈ Polynomial.monicDivisors R,
      H F * ∑ E ∈ Polynomial.monicDivisors (R /ₘ F), (polyMoebius E : A) =
        if F = R then H R else 0 := fun F hF ↦ by
    obtain ⟨hFm, _⟩ := (mem_monicDivisors_of_ne_zero hR.ne_zero).mp hF
    obtain ⟨hQ'm, hRF, _⟩ := hdiv_spec F hF
    have hmoeb := congrArg (Int.cast : ℤ → A) (sum_monicDivisors_polyMoebius hQ'm)
    push_cast at hmoeb; rw [hmoeb]
    have heq_iff : (R /ₘ F = 1) ↔ F = R :=
      ⟨fun h1 ↦ by rw [hRF, h1, mul_one],
        fun hFR_eq ↦ by subst hFR_eq; exact mul_left_cancel₀ hFm.ne_zero (by rw [← hRF, mul_one])⟩
    by_cases h1 : R /ₘ F = 1
    · rw [ite_eq_left h1, ite_eq_left (heq_iff.mp h1), heq_iff.mp h1, mul_one]
    · rw [ite_eq_right h1, ite_eq_right (mt heq_iff.mpr h1), mul_zero]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq',
    ite_eq_left ((mem_monicDivisors_of_ne_zero hR.ne_zero).mpr ⟨hR, dvd_refl R⟩)]

private theorem sum_primitiveChars_moebius_aux {R : Fq[X]} (hR : R.Monic) {A B : Fq[X]}
    (hcop : IsCoprime R (A * B)) [DecidablePred (· ∣ A - B)] :
    ∑ χ ∈ primitiveChars R, evalChar χ A * star (evalChar χ B) =
      ∑ E ∈ Polynomial.monicDivisors R,
        (polyMoebius E : ℂ) *
          if R /ₘ E ∣ A - B then (Polynomial.polyTotient (R /ₘ E) : ℂ) else 0 := by
  classical
  let H : Fq[X] → ℂ := fun F ↦ ∑ ψ ∈ primitiveChars F, evalChar ψ A * star (evalChar ψ B)
  let G : Fq[X] → ℂ := fun D ↦ if D ∣ A - B then (Polynomial.polyTotient D : ℂ) else 0
  have hGH : ∀ D : Fq[X], D.Monic → D ∣ R → G D = ∑ F ∈ Polynomial.monicDivisors D, H F :=
    fun D hDm hDR ↦ by
      have hcopD : IsCoprime D (A * B) := isCoprime_of_dvd_of_dvd hcop hDR (dvd_refl _)
      have hGD : G D = ∑ χ ∈ allChars D, evalChar χ A * star (evalChar χ B) := by
        rw [sum_allChars_evalChar_mul_conj hDm.ne_zero A B]; dsimp only [G]
        by_cases hdvd : D ∣ A - B
        · rw [ite_eq_left hdvd, ite_eq_left ⟨hcopD, hdvd⟩]
        · rw [ite_eq_right hdvd, ite_eq_right (fun h ↦ hdvd h.2)]
      rw [hGD, sum_allChars_eq_sum_monicDivisors_primitiveChars hDm,
        ← Finset.sum_attach (Polynomial.monicDivisors D)]
      refine Finset.sum_congr rfl fun ⟨F, hF⟩ _ ↦ Finset.sum_congr rfl fun ψ _ ↦ ?_
      obtain ⟨_, hFD⟩ := (mem_monicDivisors_of_ne_zero hDm.ne_zero).mp hF
      rw [evalChar_changeModulus_of_isCoprime hFD ψ hcopD.of_mul_right_left,
        evalChar_changeModulus_of_isCoprime hFD ψ hcopD.of_mul_right_right]
  change H R = _
  rw [moebius_inversion_monicDivisors hR G H hGH]

/-- **Primitive character orthogonality** (coprime quotient-divisor form): for monic `R : Fq[X]`
and polynomials `A, B : Fq[X]` with `IsCoprime R (A * B)`,
`∑ χ ∈ primitiveChars R, evalChar χ A * star (evalChar χ B)` equals
`∑ E ∈ (monicDivisors R).filter (· ∣ A - B), μ(R /ₘ E) * φ(E)`. -/
theorem sum_primitiveChars_evalChar_mul_conj {R : Fq[X]} (hR : R.Monic) {A B : Fq[X]}
    (hcop : IsCoprime R (A * B)) [DecidablePred (· ∣ A - B)] :
    ∑ χ ∈ primitiveChars R, evalChar χ A * star (evalChar χ B) =
      ∑ E ∈ (Polynomial.monicDivisors R).filter (· ∣ A - B),
        (polyMoebius (R /ₘ E) : ℂ) * (Polynomial.polyTotient E : ℂ) := by
  classical
  rw [sum_primitiveChars_moebius_aux hR hcop]
  have hdiv_inv : ∀ E ∈ Polynomial.monicDivisors R,
      (R /ₘ E) ∈ Polynomial.monicDivisors R ∧ R /ₘ (R /ₘ E) = E := fun E hE ↦ by
    obtain ⟨hEm, hdvd⟩ := (mem_monicDivisors_of_ne_zero hR.ne_zero).mp hE
    have hRE := (divByMonic_mul_self_of_dvd hEm hdvd).symm
    have hqm : (R /ₘ E).Monic := monic_of_mul_monic_left hEm (hRE ▸ hR)
    have hQdvd : (R /ₘ E) ∣ R := ⟨E, hRE.trans (mul_comm _ _)⟩
    refine ⟨(mem_monicDivisors_of_ne_zero hR.ne_zero).mpr ⟨hqm, hQdvd⟩,
      mul_left_cancel₀ hqm.ne_zero
        ((divByMonic_mul_self_of_dvd hqm hQdvd).trans (hRE.trans (mul_comm _ _)))⟩
  have hbij : ∑ E ∈ Polynomial.monicDivisors R,
      (polyMoebius E : ℂ) * (if R /ₘ E ∣ A - B then (Polynomial.polyTotient (R /ₘ E) : ℂ) else 0) =
      ∑ E ∈ Polynomial.monicDivisors R,
        if E ∣ A - B then (polyMoebius (R /ₘ E) : ℂ) * (Polynomial.polyTotient E : ℂ) else 0 :=
    Finset.sum_bij (fun E _ ↦ R /ₘ E) (fun E hE ↦ (hdiv_inv E hE).1)
      (fun E₁ hE₁ E₂ hE₂ heq ↦ by rw [← (hdiv_inv E₁ hE₁).2, heq, (hdiv_inv E₂ hE₂).2])
      (fun E hE ↦ ⟨R /ₘ E, (hdiv_inv E hE).1, (hdiv_inv E hE).2⟩)
      (fun E hE ↦ by rw [(hdiv_inv E hE).2]; split_ifs <;> ring)
  rw [hbij, ← Finset.sum_filter]

/-- Complementary divisor form of primitive character orthogonality under `IsCoprime R (A * B)`. -/
theorem sum_primitiveChars_evalChar_mul_conj_divisors {R : Fq[X]} (hR : R.Monic) {A B : Fq[X]}
    (hcop : IsCoprime R (A * B)) [DecidablePred (R ∣ · * (A - B))] :
    ∑ χ ∈ primitiveChars R, evalChar χ A * star (evalChar χ B) =
      ∑ E ∈ Polynomial.monicDivisors R,
        if R ∣ E * (A - B) then
          (polyMoebius E : ℂ) * (Polynomial.polyTotient (R /ₘ E) : ℂ)
        else 0 := by
  classical
  rw [sum_primitiveChars_moebius_aux hR hcop]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  obtain ⟨hEm, hdvdE⟩ := (mem_monicDivisors_of_ne_zero hR.ne_zero).mp hE
  have hdvd_iff : (R /ₘ E ∣ A - B) ↔ R ∣ E * (A - B) := by
    conv_rhs => rw [(divByMonic_mul_self_of_dvd hEm hdvdE).symm]
    exact (mul_dvd_mul_iff_left hEm.ne_zero).symm
  by_cases hdvd : R /ₘ E ∣ A - B
  · rw [ite_eq_left hdvd, ite_eq_left (hdvd_iff.mp hdvd)]
  · rw [ite_eq_right hdvd, ite_eq_right (mt hdvd_iff.mpr hdvd), mul_zero]

/-- Non-coprime vanishing branch of Lemma 2.9: when `¬ IsCoprime R (A * B)`, every term in
`∑ χ ∈ primitiveChars R, evalChar χ A * star (evalChar χ B)` vanishes. -/
theorem sum_primitiveChars_evalChar_mul_conj_eq_zero_of_not_isCoprime {R A B : Fq[X]}
    (hncop : ¬ IsCoprime R (A * B)) :
    ∑ χ ∈ primitiveChars R, evalChar χ A * star (evalChar χ B) = 0 :=
  Finset.sum_eq_zero fun χ _ ↦ by
    rcases not_and_or.mp (mt (fun h : IsCoprime R A ∧ IsCoprime R B ↦ h.1.mul_right h.2) hncop) with
      hA | hB
    · rw [(evalChar_eq_zero_iff χ A).mpr hA, zero_mul]
    · rw [(evalChar_eq_zero_iff χ B).mpr hB, star_zero, mul_zero]

/-- **Lemma 2.9** (`\thlabel{Rmonicorthogrel}`, full unconditional piecewise quotient-divisor
form): for monic `R : Fq[X]` and arbitrary `A, B : Fq[X]`,
`∑ χ ∈ primitiveChars R, evalChar χ A * star (evalChar χ B)` equals
`∑ E ∈ (monicDivisors R).filter (· ∣ A - B), μ(R /ₘ E) * φ(E)` if `IsCoprime R (A * B)` and `0`
otherwise. -/
theorem sum_primitiveChars_evalChar_mul_conj_ite {R : Fq[X]} (hR : R.Monic) (A B : Fq[X])
    [Decidable (IsCoprime R (A * B))] [DecidablePred (· ∣ A - B)] :
    ∑ χ ∈ primitiveChars R, evalChar χ A * star (evalChar χ B) =
      if IsCoprime R (A * B) then
        ∑ E ∈ (Polynomial.monicDivisors R).filter (· ∣ A - B),
          (polyMoebius (R /ₘ E) : ℂ) * (Polynomial.polyTotient E : ℂ)
      else 0 := by
  by_cases hcop : IsCoprime R (A * B)
  · rw [ite_eq_left hcop, sum_primitiveChars_evalChar_mul_conj hR hcop]
  · rw [ite_eq_right hcop, sum_primitiveChars_evalChar_mul_conj_eq_zero_of_not_isCoprime hcop]

/-- **Lemma 2.9** (`\thlabel{Rmonicorthogrel}`, full unconditional piecewise complementary-divisor
form): for monic `R : Fq[X]` and arbitrary `A, B : Fq[X]`,
`∑ χ ∈ primitiveChars R, evalChar χ A * star (evalChar χ B)` equals
`∑_{E ∣ R, (R /ₘ E) ∣ (A - B)} μ(E) * φ(R /ₘ E)` if `IsCoprime R (A * B)` and `0` otherwise. -/
theorem sum_primitiveChars_evalChar_mul_conj_divisors_ite {R : Fq[X]} (hR : R.Monic) (A B : Fq[X])
    [Decidable (IsCoprime R (A * B))] [DecidablePred (R ∣ · * (A - B))] :
    ∑ χ ∈ primitiveChars R, evalChar χ A * star (evalChar χ B) =
      if IsCoprime R (A * B) then
        ∑ E ∈ Polynomial.monicDivisors R,
          if R ∣ E * (A - B) then
            (polyMoebius E : ℂ) * (Polynomial.polyTotient (R /ₘ E) : ℂ)
          else 0
      else 0 := by
  by_cases hcop : IsCoprime R (A * B)
  · rw [ite_eq_left hcop, sum_primitiveChars_evalChar_mul_conj_divisors hR hcop]
  · rw [ite_eq_right hcop, sum_primitiveChars_evalChar_mul_conj_eq_zero_of_not_isCoprime hcop]

/-- **Möbius-totient formula for $\phi^*(R)$** (`ℤ`-valued): for monic `R : Fq[X]`,
`(polyPrimitiveTotient R : ℤ) = ∑ E ∈ monicDivisors R, μ(E) * φ(R /ₘ E)`. -/
theorem polyPrimitiveTotient_eq_sum_moebius_mul_totient {R : Fq[X]} (hR : R.Monic) :
    (polyPrimitiveTotient R : ℤ) =
      ∑ E ∈ Polynomial.monicDivisors R, polyMoebius E * (Polynomial.polyTotient (R /ₘ E) : ℤ) := by
  classical
  have horth := sum_primitiveChars_evalChar_mul_conj_divisors hR (A := 1) (B := 1)
    (by simp [isCoprime_one_right])
  have hlhs : ∑ χ ∈ primitiveChars R, evalChar χ 1 * star (evalChar χ 1) =
      (polyPrimitiveTotient R : ℂ) := by simp [polyPrimitiveTotient_def]
  simp only [sub_self, mul_zero, dvd_zero, ite_true] at horth; rw [hlhs] at horth
  exact Int.cast_injective (by push_cast; exact horth : ((polyPrimitiveTotient R : ℤ) : ℂ) = _)

/-- Symmetrized Möbius-totient formula:
`(polyPrimitiveTotient R : ℤ) = ∑ E ∈ monicDivisors R, μ(R /ₘ E) * φ(E)`. -/
theorem polyPrimitiveTotient_eq_sum_moebius_mul_totient_divisors {R : Fq[X]} (hR : R.Monic) :
    (polyPrimitiveTotient R : ℤ) =
      ∑ E ∈ Polynomial.monicDivisors R, polyMoebius (R /ₘ E) * (Polynomial.polyTotient E : ℤ) := by
  classical
  have horth := sum_primitiveChars_evalChar_mul_conj hR (A := 1) (B := 1)
    (by simp [isCoprime_one_right])
  have hlhs : ∑ χ ∈ primitiveChars R, evalChar χ 1 * star (evalChar χ 1) =
      (polyPrimitiveTotient R : ℂ) := by simp [polyPrimitiveTotient_def]
  have hfilt : (Polynomial.monicDivisors R).filter (· ∣ (1 : Fq[X]) - 1) =
      Polynomial.monicDivisors R := by ext E; simp
  rw [hlhs, hfilt] at horth
  exact Int.cast_injective (by push_cast; exact horth : ((polyPrimitiveTotient R : ℤ) : ℂ) = _)

@[simp, grind =]
theorem polyPrimitiveTotient_one : polyPrimitiveTotient (1 : Fq[X]) = 1 := by
  have h := polyPrimitiveTotient_eq_sum_moebius_mul_totient (Fq := Fq) monic_one
  have hdiv : (1 : Fq[X]) /ₘ 1 = 1 := by
    simpa only [one_mul] using divByMonic_mul_self_of_dvd (monic_one (R := Fq)) (dvd_refl 1)
  rw [Polynomial.monicDivisors_one, Finset.sum_singleton, polyMoebius_one, hdiv,
    Polynomial.polyTotient_one, one_mul] at h
  exact_mod_cast h

/-- Prime-power evaluation of `polyPrimitiveTotient`: for monic irreducible `P`,
`polyPrimitiveTotient (P ^ k)` equals `polyNorm P - 2` when `k = 1`, and
`polyNorm P ^ (k - 2) * (polyNorm P - 1) ^ 2` when `k ≥ 2`. -/
theorem polyPrimitiveTotient_prime_pow {P : Fq[X]} (hPm : P.Monic) (hPi : Irreducible P)
    {k : ℕ} (hk : 1 ≤ k) :
    polyPrimitiveTotient (P ^ k) =
      if k = 1 then Polynomial.polyNorm P - 2
      else Polynomial.polyNorm P ^ (k - 2) * (Polynomial.polyNorm P - 1) ^ 2 := by
  classical
  have hdivs : Polynomial.monicDivisors (P ^ k) = (Finset.range (k + 1)).image (fun j ↦ P ^ j) := by
    ext g; rw [mem_monicDivisors_of_ne_zero (pow_ne_zero k hPm.ne_zero), Finset.mem_image]
    refine ⟨fun ⟨hgm, hdvd⟩ ↦ ?_, fun ⟨j, hj, heq⟩ ↦
      heq ▸ ⟨hPm.pow j, pow_dvd_pow P (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩⟩
    obtain ⟨j, _, hassoc⟩ := (dvd_prime_pow hPi.prime k).mp hdvd
    exact ⟨j, Finset.mem_range.mpr (by omega),
      Polynomial.eq_of_monic_of_associated (hPm.pow j) hgm hassoc.symm⟩
  have hinj : Set.InjOn (fun j : ℕ ↦ P ^ j) ↑(Finset.range (k + 1)) := fun i _ j _ hij ↦ by
    have hdeg := congrArg natDegree hij
    rw [hPm.natDegree_pow, hPm.natDegree_pow] at hdeg
    exact Nat.eq_of_mul_eq_mul_right hPi.natDegree_pos hdeg
  have hdiv_pow : ∀ j ≤ k, P ^ k /ₘ P ^ j = P ^ (k - j) := fun j hj ↦ by
    have hpow_eq : P ^ k = P ^ j * P ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hj]
    exact mul_left_cancel₀ (pow_ne_zero j hPm.ne_zero)
      ((divByMonic_mul_self_of_dvd (hPm.pow j) ⟨P ^ (k - j), hpow_eq⟩).trans hpow_eq)
  have hform := polyPrimitiveTotient_eq_sum_moebius_mul_totient (hPm.pow k)
  rw [hdivs, Finset.sum_image hinj] at hform
  have hN2 := Polynomial.two_le_polyNorm_of_natDegree_pos hPi.natDegree_pos
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hd0 : P ^ 1 /ₘ P ^ 0 = P ^ 1 := hdiv_pow 0 (by omega)
    have hd1 : P ^ 1 /ₘ P ^ 1 = 1 := hdiv_pow 1 (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hd0, hd1, pow_zero, pow_one, polyMoebius_one, polyMoebius_of_irreducible hPi,
      Polynomial.polyTotient_one, Polynomial.polyTotient_irreducible hPi, one_mul, neg_one_mul,
      Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ Polynomial.polyNorm P)] at hform
    rw [ite_eq_left rfl, pow_one]; omega
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hsum_split : ∑ x ∈ Finset.range (m + 2 + 1),
        polyMoebius (P ^ x) * (Polynomial.polyTotient (P ^ (m + 2) /ₘ P ^ x) : ℤ) =
        (Polynomial.polyTotient (P ^ (m + 2)) : ℤ) -
          (Polynomial.polyTotient (P ^ (m + 1)) : ℤ) := by
      rw [Finset.sum_range_succ' _ (m + 2), Finset.sum_range_succ' _ (m + 1)]
      have hzero : ∑ i ∈ Finset.range (m + 1),
          polyMoebius (P ^ (i + 1 + 1)) *
            (Polynomial.polyTotient (P ^ (m + 2) /ₘ P ^ (i + 1 + 1)) : ℤ) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [polyMoebius_pow_of_irreducible hPi (i + 2)]; simp
      have hd0 : P ^ (m + 2) /ₘ P ^ 0 = P ^ (m + 2) := hdiv_pow 0 (by omega)
      have hd1 : P ^ (m + 2) /ₘ P ^ (0 + 1) = P ^ (m + 1) := hdiv_pow 1 (by omega)
      rw [hzero, zero_add, hd0, hd1, pow_zero, zero_add, pow_one,
        polyMoebius_one, polyMoebius_of_irreducible hPi, one_mul, neg_one_mul]; ring
    rw [hsum_split, Polynomial.polyTotient_prime_pow hPi (by omega),
      Polynomial.polyTotient_prime_pow hPi (by omega)] at hform
    rw [ite_eq_right (by omega : m + 2 ≠ 1), Nat.add_sub_cancel]
    have hsub_idx : m + 2 - 1 = m + 1 := rfl
    rw [hsub_idx, Nat.add_sub_cancel,
      Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by omega : m + 1 ≤ m + 2)),
      Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by omega : m ≤ m + 1))] at hform
    have hrhs_cast : ((Polynomial.polyNorm P ^ m * (Polynomial.polyNorm P - 1) ^ 2 : ℕ) : ℤ) =
        (Polynomial.polyNorm P : ℤ) ^ m * ((Polynomial.polyNorm P : ℤ) - 1) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
    have hring : ((Polynomial.polyNorm P ^ (m + 2) : ℕ) : ℤ) -
        ((Polynomial.polyNorm P ^ (m + 1) : ℕ) : ℤ) -
        (((Polynomial.polyNorm P ^ (m + 1) : ℕ) : ℤ) - ((Polynomial.polyNorm P ^ m : ℕ) : ℤ)) =
        (Polynomial.polyNorm P : ℤ) ^ m * ((Polynomial.polyNorm P : ℤ) - 1) ^ 2 := by
      push_cast; ring
    rw [hring, ← hrhs_cast] at hform
    exact_mod_cast hform

/-- Multiplicativity of `polyPrimitiveTotient` on coprime monic polynomials. -/
theorem polyPrimitiveTotient_mul_of_isCoprime {R₁ R₂ : Fq[X]} (hR₁ : R₁.Monic) (hR₂ : R₂.Monic)
    (hcop : IsCoprime R₁ R₂) :
    polyPrimitiveTotient (R₁ * R₂) = polyPrimitiveTotient R₁ * polyPrimitiveTotient R₂ := by
  classical
  have hdiv_prod : Polynomial.monicDivisors (R₁ * R₂) =
      (Polynomial.monicDivisors R₁ ×ˢ Polynomial.monicDivisors R₂).image (fun p ↦ p.1 * p.2) := by
    ext d
    simp only [mem_monicDivisors_of_ne_zero (mul_ne_zero hR₁.ne_zero hR₂.ne_zero),
      Finset.mem_image, Finset.mem_product, mem_monicDivisors_of_ne_zero hR₁.ne_zero,
      mem_monicDivisors_of_ne_zero hR₂.ne_zero, Prod.exists]
    refine ⟨fun ⟨hdm, q, hq⟩ ↦ ?_, fun ⟨a, b, ⟨⟨ham, ha⟩, ⟨hbm, hb⟩⟩, heq⟩ ↦
      heq ▸ ⟨ham.mul hbm, mul_dvd_mul ha hb⟩⟩
    let a₀ := EuclideanDomain.gcd d R₁; let b₀ := EuclideanDomain.gcd d R₂
    obtain ⟨ham, ha_as⟩ := monicAssociate_spec (f := a₀)
      fun h0 ↦ hdm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    obtain ⟨hbm, hb_as⟩ := monicAssociate_spec (f := b₀)
      fun h0 ↦ hdm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    have ha_d := ha_as.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_left d R₁)
    have ha_R₁ := ha_as.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_right d R₁)
    have hb_d := hb_as.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_left d R₂)
    have hb_R₂ := hb_as.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_right d R₂)
    have hab_d := (isCoprime_of_dvd_of_dvd hcop ha_R₁ hb_R₂).mul_dvd ha_d hb_d
    have hd_ab : d ∣ a₀ * b₀ := by
      have hab₁ : a₀ = d * EuclideanDomain.gcdA d R₁ + R₁ * EuclideanDomain.gcdB d R₁ :=
        EuclideanDomain.gcd_eq_gcd_ab d R₁
      have hab₂ : b₀ = d * EuclideanDomain.gcdA d R₂ + R₂ * EuclideanDomain.gcdB d R₂ :=
        EuclideanDomain.gcd_eq_gcd_ab d R₂
      refine ⟨d * EuclideanDomain.gcdA d R₁ * EuclideanDomain.gcdA d R₂ +
        EuclideanDomain.gcdA d R₁ * R₂ * EuclideanDomain.gcdB d R₂ +
        R₁ * EuclideanDomain.gcdB d R₁ * EuclideanDomain.gcdA d R₂ +
        q * EuclideanDomain.gcdB d R₁ * EuclideanDomain.gcdB d R₂, ?_⟩
      calc a₀ * b₀ = d * (d * EuclideanDomain.gcdA d R₁ * EuclideanDomain.gcdA d R₂ +
          EuclideanDomain.gcdA d R₁ * R₂ * EuclideanDomain.gcdB d R₂ +
          R₁ * EuclideanDomain.gcdB d R₁ * EuclideanDomain.gcdA d R₂) +
          (R₁ * R₂) * (EuclideanDomain.gcdB d R₁ * EuclideanDomain.gcdB d R₂) := by
            rw [hab₁, hab₂]; ring
        _ = _ := by rw [hq]; ring
    exact ⟨_, _, ⟨⟨ham, ha_R₁⟩, ⟨hbm, hb_R₂⟩⟩,
      Polynomial.eq_of_monic_of_associated (ham.mul hbm) hdm
        (associated_of_dvd_dvd hab_d ((ha_as.mul_mul hb_as).dvd_iff_dvd_right.mp hd_ab))⟩
  have hinj : Set.InjOn (fun p : Fq[X] × Fq[X] ↦ p.1 * p.2)
      ↑(Polynomial.monicDivisors R₁ ×ˢ Polynomial.monicDivisors R₂) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (heq : a₁ * b₁ = a₂ * b₂)
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_monicDivisors_iff] at h₁ h₂
    have ha₁₂ := (isCoprime_of_dvd_of_dvd hcop h₁.1.2.2 h₂.2.2.2).dvd_of_dvd_mul_right
      (heq ▸ dvd_mul_right a₁ b₁)
    have ha₂₁ := (isCoprime_of_dvd_of_dvd hcop h₂.1.2.2 h₁.2.2.2).dvd_of_dvd_mul_right
      (heq.symm ▸ dvd_mul_right a₂ b₂)
    obtain rfl : a₁ = a₂ :=
      Polynomial.eq_of_monic_of_associated h₁.1.2.1 h₂.1.2.1 (associated_of_dvd_dvd ha₁₂ ha₂₁)
    exact Prod.ext rfl (mul_left_cancel₀ h₁.1.2.1.ne_zero heq)
  have hcast : ((polyPrimitiveTotient (R₁ * R₂) : ℕ) : ℤ) =
      ((polyPrimitiveTotient R₁ * polyPrimitiveTotient R₂ : ℕ) : ℤ) := by
    rw [Nat.cast_mul, polyPrimitiveTotient_eq_sum_moebius_mul_totient (hR₁.mul hR₂),
      polyPrimitiveTotient_eq_sum_moebius_mul_totient hR₁,
      polyPrimitiveTotient_eq_sum_moebius_mul_totient hR₂, hdiv_prod,
      Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun E₁ hE₁ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E₂ hE₂ ↦ ?_
    obtain ⟨hE₁m, hdvd₁⟩ := (mem_monicDivisors_of_ne_zero hR₁.ne_zero).mp hE₁
    obtain ⟨hE₂m, hdvd₂⟩ := (mem_monicDivisors_of_ne_zero hR₂.ne_zero).mp hE₂
    have hm₁ := divByMonic_mul_self_of_dvd hE₁m hdvd₁
    have hm₂ := divByMonic_mul_self_of_dvd hE₂m hdvd₂
    have hm₁₂ := divByMonic_mul_self_of_dvd (hE₁m.mul hE₂m) (mul_dvd_mul hdvd₁ hdvd₂)
    have hdiv_mul : (R₁ * R₂) /ₘ (E₁ * E₂) = (R₁ /ₘ E₁) * (R₂ /ₘ E₂) := by
      refine mul_left_cancel₀ (mul_ne_zero hE₁m.ne_zero hE₂m.ne_zero) ?_
      calc (E₁ * E₂) * ((R₁ * R₂) /ₘ (E₁ * E₂)) = R₁ * R₂ := hm₁₂
        _ = (E₁ * (R₁ /ₘ E₁)) * (E₂ * (R₂ /ₘ E₂)) := by rw [hm₁, hm₂]
        _ = (E₁ * E₂) * ((R₁ /ₘ E₁) * (R₂ /ₘ E₂)) := by ring
    have hcopE : IsCoprime E₁ E₂ := isCoprime_of_dvd_of_dvd hcop hdvd₁ hdvd₂
    have hcopQ : IsCoprime (R₁ /ₘ E₁) (R₂ /ₘ E₂) :=
      isCoprime_of_dvd_of_dvd hcop
        ⟨E₁, hm₁.symm.trans (mul_comm _ _)⟩ ⟨E₂, hm₂.symm.trans (mul_comm _ _)⟩
    rw [polyMoebius_mul_of_isCoprime hcopE, hdiv_mul,
      Polynomial.polyTotient_mul_of_isCoprime hcopQ, Nat.cast_mul]; ring
  exact_mod_cast hcast

/-- Strict positivity $\phi^*(R) > 0$ of the primitive character count for monic `R : Fq[X]`
whenever `2 < Nat.card Fq` or `∀ P ∈ monicIrredDivisors R, 2 ≤ P.natDegree ∨ P ^ 2 ∣ R`. -/
theorem polyPrimitiveTotient_pos {R : Fq[X]} (hR : R.Monic)
    (hq : 2 < Nat.card Fq ∨ ∀ P ∈ monicIrredDivisors R, 2 ≤ P.natDegree ∨ P ^ 2 ∣ R) :
    0 < polyPrimitiveTotient R := by
  classical
  suffices ∀ n : ℕ, ∀ M : Fq[X], M.Monic → M.natDegree = n →
      (2 < Nat.card Fq ∨ ∀ P ∈ monicIrredDivisors M, 2 ≤ P.natDegree ∨ P ^ 2 ∣ M) →
      0 < polyPrimitiveTotient M from this R.natDegree R hR rfl hq
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M hMm hdeg hcond
    by_cases hM1 : M = 1
    · subst hM1; simp
    · obtain ⟨P, hPm, hPi, hPM⟩ :=
        M.exists_monic_irreducible_factor fun hu ↦ hM1 (monic_eq_one_of_isUnit hMm hu)
      have hex_pow : ∀ d : ℕ, ∀ N : Fq[X], N.Monic → N.natDegree = d →
          ∃ (k : ℕ) (Q : Fq[X]), Q.Monic ∧ ¬ P ∣ Q ∧ N = P ^ k * Q := by
        intro d; induction d using Nat.strongRecOn with
        | ind d ihd =>
          intro N hNm hdN
          by_cases hdvd : P ∣ N
          · obtain ⟨N', rfl⟩ := hdvd
            have hN'm : N'.Monic := monic_of_mul_monic_left hPm hNm
            have hd_lt : N'.natDegree < d := by
              rw [← hdN, hPm.natDegree_mul hN'm]; have := hPi.natDegree_pos; omega
            obtain ⟨k, Q, hQm, hnPQ, rfl⟩ := ihd N'.natDegree hd_lt N' hN'm rfl
            exact ⟨k + 1, Q, hQm, hnPQ, by rw [pow_succ']; ring⟩
          · exact ⟨0, N, hNm, hdvd, by simp⟩
      obtain ⟨k, Q, hQm, hnPQ, rfl⟩ := hex_pow M.natDegree M hMm rfl
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · rw [pow_zero, one_mul] at hPM; exact (hnPQ hPM).elim
        · exact hkpos
      have hcop : IsCoprime (P ^ k) Q :=
        ((Irreducible.coprime_iff_not_dvd hPi).mpr hnPQ).pow_left
      rw [polyPrimitiveTotient_mul_of_isCoprime (hPm.pow k) hQm hcop]
      have hPk_pos : 0 < polyPrimitiveTotient (P ^ k) := by
        rw [polyPrimitiveTotient_prime_pow hPm hPi hk1]
        have hq2 : 2 ≤ Nat.card Fq := Finite.one_lt_card
        rcases eq_or_lt_of_le hk1 with rfl | hk2
        · rw [ite_eq_left rfl, hPm.polyNorm]
          rcases hcond with hq3 | hall
          · have hgt2 : 2 < Nat.card Fq ^ P.natDegree :=
              lt_of_lt_of_le (by simpa using hq3)
                (Nat.pow_le_pow_right (by omega) hPi.natDegree_pos)
            omega
          · have hPmem : P ∈ monicIrredDivisors (P ^ 1 * Q) :=
              (mem_monicIrredDivisors (mul_ne_zero (pow_ne_zero 1 hPm.ne_zero) hQm.ne_zero)).mpr
                ⟨hPm, hPi, dvd_mul_of_dvd_left (by simp) Q⟩
            rcases hall P hPmem with hdeg2 | hsq
            · have hgt2 : 2 < Nat.card Fq ^ P.natDegree := by
                calc 2 < 2 ^ 2 := by decide
                  _ ≤ Nat.card Fq ^ 2 := Nat.pow_le_pow_left hq2 2
                  _ ≤ Nat.card Fq ^ P.natDegree := Nat.pow_le_pow_right (by omega) hdeg2
              omega
            · exfalso; apply hnPQ
              have hPPQ : P * P ∣ P * Q := by simpa [sq] using hsq
              exact (mul_dvd_mul_iff_left hPm.ne_zero).mp hPPQ
        · rw [ite_eq_right (by omega : k ≠ 1)]
          have hPN2 := Polynomial.two_le_polyNorm_of_natDegree_pos hPi.natDegree_pos
          exact mul_pos (pow_pos (by omega) _) (pow_pos (by omega) 2)
      have hQ_lt : Q.natDegree < n := by
        rw [← hdeg, (hPm.pow k).natDegree_mul hQm, hPm.natDegree_pow]
        have := Nat.mul_pos hk1 hPi.natDegree_pos; omega
      have hQ_cond :
          2 < Nat.card Fq ∨ ∀ P' ∈ monicIrredDivisors Q, 2 ≤ P'.natDegree ∨ P' ^ 2 ∣ Q := by
        rcases hcond with hq3 | hall
        · exact Or.inl hq3
        · refine Or.inr fun P' hP'Q ↦ ?_
          obtain ⟨hP'm, hP'i, hP'dvdQ⟩ := (mem_monicIrredDivisors hQm.ne_zero).mp hP'Q
          have hP'mem : P' ∈ monicIrredDivisors (P ^ k * Q) :=
            (mem_monicIrredDivisors (mul_ne_zero (pow_ne_zero k hPm.ne_zero) hQm.ne_zero)).mpr
              ⟨hP'm, hP'i, dvd_mul_of_dvd_right hP'dvdQ (P ^ k)⟩
          rcases hall P' hP'mem with hdeg2 | hsq
          · exact Or.inl hdeg2
          · refine Or.inr ?_
            have hP'neP : P' ≠ P := fun heq ↦ hnPQ (heq ▸ hP'dvdQ)
            have hcopP' : IsCoprime (P' ^ 2) (P ^ k) :=
              ((Irreducible.coprime_iff_not_dvd hP'i).mpr fun hdvd ↦ hP'neP <|
                Polynomial.eq_of_monic_of_associated hP'm hPm
                  (hP'i.associated_of_dvd hPi hdvd)).pow
            exact hcopP'.dvd_of_dvd_mul_left hsq
      exact mul_pos hPk_pos (ih Q.natDegree hQ_lt Q hQm rfl hQ_cond)

/-! ### 3. Polynomial Dirichlet $L$-Functions -/

/-- Degree-slice cancellation for nontrivial Dirichlet characters: for `R ≠ 0`, `χ ≠ 1`, and
`R.natDegree ≤ n`, `∑ f ∈ Polynomial.monicPolysOfNatDegree Fq n, evalChar χ f = 0`. -/
theorem sum_monicPolysOfNatDegree_evalChar_eq_zero {R : Fq[X]} (hR : R ≠ 0)
    {χ : DirichletCharMod R} (hχ : χ ≠ 1) {n : ℕ} (hn : R.natDegree ≤ n) :
    ∑ f ∈ Polynomial.monicPolysOfNatDegree Fq n, evalChar χ f = 0 := by
  classical
  obtain ⟨hMm, hassoc⟩ := monicAssociate_spec hR
  let M := C R.leadingCoeff⁻¹ * R
  have hMdeg : M.natDegree = R.natDegree :=
    Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_eq_degree_of_associated hassoc).symm
  have hspan : Ideal.span {R} = Ideal.span {M} := Ideal.span_singleton_eq_span_singleton.mpr hassoc
  have _ : Finite (Fq[X] ⧸ Ideal.span {R}) := finite_quotient_span hR
  let _ : Fintype (Fq[X] ⧸ Ideal.span {R}) := Fintype.ofFinite _
  let π : Fq[X] → (Fq[X] ⧸ Ideal.span {R}) := Ideal.Quotient.mk (Ideal.span {R})
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  let k := n - R.natDegree
  let _ : Fintype Fq := Fintype.ofFinite Fq
  let degLtSet : Finset Fq[X] :=
    (Finset.univ : Finset (Fin k → Fq)).map
      ⟨fun v ↦ ((Polynomial.degreeLTEquiv Fq k).symm v).1, fun v₁ v₂ heq ↦
        (Polynomial.degreeLTEquiv Fq k).symm.injective (Subtype.ext heq)⟩
  have hdegLt_card : degLtSet.card = Nat.card Fq ^ k := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Nat.card_eq_fintype_card]
  have hmem_degLtSet : ∀ h : Fq[X], h ∈ degLtSet ↔ h.degree < (k : WithBot ℕ) := fun h ↦ by
    simp only [degLtSet, Finset.mem_map, Finset.mem_univ, true_and]
    refine ⟨fun ⟨v, hv⟩ ↦ hv ▸ Polynomial.mem_degreeLT.mp
      ((Polynomial.degreeLTEquiv Fq k).symm v).2, fun hh ↦ ?_⟩
    exact ⟨Polynomial.degreeLTEquiv Fq k ⟨h, Polynomial.mem_degreeLT.mpr hh⟩,
      congrArg Subtype.val ((Polynomial.degreeLTEquiv Fq k).symm_apply_apply _)⟩
  have hfiber_card : ∀ x : Fq[X] ⧸ Ideal.span {R},
      ((Polynomial.monicPolysOfNatDegree Fq n).filter (fun f ↦ π f = x)).card =
        Nat.card Fq ^ k := fun x ↦ by
    obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective x
    let r₀ := a₀ %ₘ M
    have hr₀_deg : r₀.degree < M.degree := Polynomial.degree_modByMonic_lt a₀ hMm
    have hπ_r₀ : π r₀ = π a₀ := by
      dsimp only [π]; rw [hspan, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      have hm := Polynomial.modByMonic_add_div a₀ M
      exact ⟨-(a₀ /ₘ M), by linear_combination hm⟩
    let b₀ : Fq[X] := X ^ n + r₀ - (X ^ n) %ₘ M
    have hb₀_deg : (r₀ - (X ^ n) %ₘ M).degree < (n : WithBot ℕ) :=
      (Polynomial.degree_sub_le r₀ ((X ^ n) %ₘ M)).trans_lt
        ((max_lt hr₀_deg (Polynomial.degree_modByMonic_lt (X ^ n) hMm)).trans_le
          (by rw [Polynomial.degree_eq_natDegree hMm.ne_zero, Nat.cast_le, hMdeg]; exact hn))
    rw [← hdegLt_card]; symm
    refine Finset.card_bij (fun h _ ↦ b₀ + h * M) ?_
      (fun _ _ _ _ heq ↦ mul_right_cancel₀ hMm.ne_zero (add_left_cancel heq)) ?_
    · intro h hh
      have hh_deg := (hmem_degLtSet h).mp hh
      have hrest_deg : ((r₀ - (X ^ n) %ₘ M) + h * M).degree < (X ^ n : Fq[X]).degree := by
        rw [Polynomial.degree_X_pow]
        refine (Polynomial.degree_add_le _ _).trans_lt (max_lt hb₀_deg ?_)
        by_cases hh0 : h = 0
        · simp [hh0]
        · rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hh0,
            Polynomial.degree_eq_natDegree hMm.ne_zero]
          rw [Polynomial.degree_eq_natDegree hh0] at hh_deg
          have hlt_k : h.natDegree < k := WithBot.coe_lt_coe.mp hh_deg
          exact WithBot.coe_lt_coe.mpr (show h.natDegree + M.natDegree < n by rw [hMdeg]; omega)
      have heq_b : b₀ + h * M = ((r₀ - (X ^ n) %ₘ M) + h * M) + X ^ n := by dsimp [b₀]; ring
      rw [Finset.mem_filter, mem_monicPolysOfNatDegree, heq_b]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Monic.def, Polynomial.leadingCoeff_add_of_degree_lt hrest_deg,
          (monic_X_pow n).leadingCoeff]
      · rw [add_comm, Polynomial.natDegree_add_eq_left_of_degree_lt hrest_deg, natDegree_X_pow]
      · change π (((r₀ - (X ^ n) %ₘ M) + h * M) + X ^ n) = π a₀
        rw [← hπ_r₀]; dsimp only [π]; rw [hspan, Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact ⟨(X ^ n) /ₘ M + h, by linear_combination -Polynomial.modByMonic_add_div (X ^ n) M⟩
    · intro f hf
      obtain ⟨hf_deg, hf_π⟩ := Finset.mem_filter.mp hf
      obtain ⟨hfm, hf_nat⟩ := (mem_monicPolysOfNatDegree n).mp hf_deg
      change π f = π a₀ at hf_π; rw [← hπ_r₀] at hf_π; dsimp only [π] at hf_π
      rw [hspan, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hf_π
      obtain ⟨q, hq⟩ := hf_π
      let h : Fq[X] := q - (X ^ n) /ₘ M
      have hfh : f = b₀ + h * M := by
        dsimp only [b₀, h]; linear_combination hq + Polynomial.modByMonic_add_div (X ^ n) M
      refine ⟨h, (hmem_degLtSet h).mpr ?_, hfh.symm⟩
      by_cases hh0 : h = 0
      · simp [hh0]
      · have hdiff_deg : (f - X ^ n).degree < (n : WithBot ℕ) :=
          (Polynomial.degree_sub_lt_left
            (by rw [Polynomial.degree_eq_natDegree hfm.ne_zero, Polynomial.degree_X_pow, hf_nat])
            hfm.ne_zero (hfm.leadingCoeff.trans (monic_X_pow n).leadingCoeff.symm)).trans_eq
            (by rw [Polynomial.degree_eq_natDegree hfm.ne_zero, hf_nat])
        have hhM_eq : h * M = (f - X ^ n) - (r₀ - (X ^ n) %ₘ M) := by
          dsimp only [b₀] at hfh; linear_combination -hfh
        have hhM_deg : (h * M).degree < (n : WithBot ℕ) :=
          hhM_eq ▸ (Polynomial.degree_sub_le _ _).trans_lt (max_lt hdiff_deg hb₀_deg)
        rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hh0,
          Polynomial.degree_eq_natDegree hMm.ne_zero] at hhM_deg
        have hlt_n : h.natDegree + M.natDegree < n := WithBot.coe_lt_coe.mp hhM_deg
        rw [Polynomial.degree_eq_natDegree hh0]
        exact WithBot.coe_lt_coe.mpr
          (show h.natDegree < k by dsimp only [k]; rw [hMdeg] at hlt_n; omega)
  have hterm : ∀ x ∈ (Finset.univ : Finset (Fq[X] ⧸ Ideal.span {R})),
      (∑ f ∈ (Polynomial.monicPolysOfNatDegree Fq n).filter (fun f ↦ π f = x), evalChar χ f) =
        ((Nat.card Fq : ℂ) ^ k) * χ x := fun x _ ↦ by
    have hcongr : ∀ f ∈ (Polynomial.monicPolysOfNatDegree Fq n).filter (fun f ↦ π f = x),
        evalChar χ f = χ x := fun f hf ↦ congrArg χ (Finset.mem_filter.mp hf).2
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hfiber_card x, nsmul_eq_mul, Nat.cast_pow]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, MulChar.sum_eq_zero_of_ne_one hχ, mul_zero]

/-- **Polynomial Dirichlet $L$-function** $L(s, \chi)$ (`zetaPoly` Euler-modified for `χ = 1`, and
finite degree-`< R.natDegree` sum for `χ ≠ 1`). -/
noncomputable def dirichletL {R : Fq[X]} (χ : DirichletCharMod R) (s : ℂ) : ℂ := by
  classical
  exact if χ = 1 then
    zetaPoly Fq s * ∏ P ∈ monicIrredDivisors R, (1 - (1 : ℂ) / (Polynomial.polyNorm P : ℂ) ^ s)
  else
    ∑ f ∈ monicPolysLt Fq R.natDegree, evalChar χ f / (Polynomial.polyNorm f : ℂ) ^ s

/-- Definitional unfolding of `dirichletL`. -/
theorem dirichletL_def {R : Fq[X]} (χ : DirichletCharMod R) (s : ℂ) [Decidable (χ = 1)] :
    dirichletL χ s = if χ = 1 then
      zetaPoly Fq s * ∏ P ∈ monicIrredDivisors R, (1 - (1 : ℂ) / (Polynomial.polyNorm P : ℂ) ^ s)
    else
      ∑ f ∈ monicPolysLt Fq R.natDegree, evalChar χ f / (Polynomial.polyNorm f : ℂ) ^ s := by
  unfold dirichletL; split_ifs <;> rfl

/-- Exact polynomial formula for `dirichletL χ s` when `χ ≠ 1`. -/
theorem dirichletL_eq_sum_monicPolysLt {R : Fq[X]} {χ : DirichletCharMod R} (hχ : χ ≠ 1) (s : ℂ) :
    dirichletL χ s =
      ∑ f ∈ monicPolysLt Fq R.natDegree, evalChar χ f / (Polynomial.polyNorm f : ℂ) ^ s := by
  classical rw [dirichletL_def, ite_eq_right hχ]

/-- Absolute summability of `evalChar χ f.1 / |f.1|^s` over monic polynomials for `1 < s.re`. -/
theorem summable_norm_dirichletL_term {R : Fq[X]} (hR : R ≠ 0) (χ : DirichletCharMod R)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun f : {f : Fq[X] // f.Monic} ↦
      ‖evalChar χ f.1 / (Polynomial.polyNorm f.1 : ℂ) ^ s‖) := by
  have _ : Finite (Fq[X] ⧸ Ideal.span {R}) := finite_quotient_span hR
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun f ↦ ?_)
    (summable_norm_zetaPoly_term Fq hs)
  rw [norm_div, one_div, norm_inv, div_eq_mul_inv]
  refine mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg _)) ?_
  rw [evalChar_def]
  by_cases hu : IsUnit (Ideal.Quotient.mk (Ideal.span {R}) f.1)
  · obtain ⟨u, hu_eq⟩ := hu; rw [← hu_eq]; exact le_of_eq (MulChar.norm_apply_unit χ u)
  · rw [χ.map_nonunit hu, norm_zero]; exact zero_le_one

/-- Summability of `f ↦ evalChar χ f.1 / |f.1|^s` over monic polynomials for `1 < s.re`. -/
theorem summable_dirichletL_term {R : Fq[X]} (hR : R ≠ 0) (χ : DirichletCharMod R)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun f : {f : Fq[X] // f.Monic} ↦
      evalChar χ f.1 / (Polynomial.polyNorm f.1 : ℂ) ^ s) :=
  (summable_norm_dirichletL_term hR χ hs).of_norm

/-- **Dirichlet series evaluation of `dirichletL`**: for monic `R : Fq[X]`, any
`χ : DirichletCharMod R`, and `1 < s.re`,
`(∑' f : {f : Fq[X] // f.Monic}, evalChar χ f.1 / |f.1|^s) = dirichletL χ s`. -/
theorem tsum_dirichletL_term {R : Fq[X]} (hR : R.Monic) (χ : DirichletCharMod R)
    {s : ℂ} (hs : 1 < s.re) :
    (∑' f : {f : Fq[X] // f.Monic},
      evalChar χ f.1 / (Polynomial.polyNorm f.1 : ℂ) ^ s) = dirichletL χ s := by
  classical
  have hsum := summable_dirichletL_term hR.ne_zero χ hs
  by_cases hχ : χ = 1
  · subst hχ
    rw [dirichletL_def, ite_eq_left rfl, ← sum_monicDivisors_polyMoebius_div_cpow hR s,
      ← tsum_zetaPoly_term Fq hs, mul_comm, Finset.sum_mul]
    let w : Fq[X] → ℂ := fun g ↦ (1 : ℂ) / (Polynomial.polyNorm g : ℂ) ^ s
    have hw_mul : ∀ a b : Fq[X], w (a * b) = w a * w b := fun a b ↦ by
      dsimp only [w]
      rw [Polynomial.polyNorm_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
        one_div_mul_one_div]
    have hsieve : ∀ f : {f : Fq[X] // f.Monic},
        evalChar (1 : DirichletCharMod R) f.1 / (Polynomial.polyNorm f.1 : ℂ) ^ s =
          ∑ E ∈ Polynomial.monicDivisors R,
            if E ∣ f.1 then (polyMoebius E : ℂ) * w f.1 else 0 := by
      rintro ⟨f, _⟩
      let g₀ := EuclideanDomain.gcd R f
      obtain ⟨hGm, hassoc⟩ := monicAssociate_spec (f := g₀)
        fun h0 ↦ hR.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
      let G := C g₀.leadingCoeff⁻¹ * g₀
      have hGR := hassoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_left R f)
      have hGf := hassoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_right R f)
      have hdiv_eq : (Polynomial.monicDivisors R).filter (· ∣ f) = Polynomial.monicDivisors G := by
        ext E
        rw [Finset.mem_filter, mem_monicDivisors_of_ne_zero hR.ne_zero,
          mem_monicDivisors_of_ne_zero hGm.ne_zero]
        exact ⟨fun ⟨⟨hEm, hER⟩, hEf⟩ ↦ ⟨hEm, hassoc.dvd_iff_dvd_right.mp
          (EuclideanDomain.dvd_gcd hER hEf)⟩,
          fun ⟨hEm, hEG⟩ ↦ ⟨⟨hEm, hEG.trans hGR⟩, hEG.trans hGf⟩⟩
      rw [← Finset.sum_filter, hdiv_eq, ← Finset.sum_mul]
      have hmoeb := congrArg (Int.cast : ℤ → ℂ) (sum_monicDivisors_polyMoebius hGm)
      push_cast at hmoeb; rw [hmoeb, evalChar_one_char]
      have hG1_iff : (G = 1) ↔ IsCoprime R f := ⟨fun hG1 ↦ by
        obtain ⟨c, hc⟩ : g₀ ∣ 1 := (associated_one_iff_isUnit.mp (hG1 ▸ hassoc)).dvd
        exact ⟨EuclideanDomain.gcdA R f * c, EuclideanDomain.gcdB R f * c,
          by linear_combination -c * EuclideanDomain.gcd_eq_gcd_ab R f + hc.symm⟩,
        fun ⟨a, b, hab⟩ ↦ monic_eq_one_of_isUnit hGm
          (isUnit_of_dvd_one (hab ▸ dvd_add (dvd_mul_of_dvd_right hGR a)
            (dvd_mul_of_dvd_right hGf b)))⟩
      by_cases hcop : IsCoprime R f
      · rw [ite_eq_left hcop, ite_eq_left (hG1_iff.mpr hcop)]; dsimp only [w]; ring
      · rw [ite_eq_right hcop, ite_eq_right (mt hG1_iff.mp hcop), zero_div, zero_mul]
    simp_rw [hsieve]
    have hterm_sum : ∀ E ∈ Polynomial.monicDivisors R,
        Summable (fun f : {f : Fq[X] // f.Monic} ↦
          if E ∣ f.1 then (polyMoebius E : ℂ) * w f.1 else 0) := fun E _ ↦
      Summable.of_norm_bounded ((summable_norm_zetaPoly_term Fq hs).mul_left ‖(polyMoebius E : ℂ)‖)
        fun f ↦ by
          split_ifs
          · rw [norm_mul]
          · rw [norm_zero]; positivity
    rw [Summable.tsum_finsetSum fun E hE ↦ hterm_sum E hE]
    refine Finset.sum_congr rfl fun E hE ↦ ?_
    obtain ⟨hEm, _⟩ := (mem_monicDivisors_of_ne_zero hR.ne_zero).mp hE
    let mulE : {g : Fq[X] // g.Monic} ↪ {f : Fq[X] // f.Monic} :=
      ⟨fun g ↦ ⟨E * g.1, hEm.mul g.2⟩, fun _ _ heq ↦
        Subtype.ext (mul_left_cancel₀ hEm.ne_zero (congrArg Subtype.val heq))⟩
    have hsupp : Function.support
        (fun f : {f : Fq[X] // f.Monic} ↦
          if E ∣ f.1 then (polyMoebius E : ℂ) * w f.1 else 0) ⊆ Set.range mulE := by
      rintro ⟨f, hfm⟩ hf_supp; rw [Function.mem_support] at hf_supp; by_contra hnot
      exact hf_supp (ite_eq_right fun ⟨q, hq⟩ ↦
        hnot ⟨⟨q, monic_of_mul_monic_left hEm (hq ▸ hfm)⟩, Subtype.ext hq.symm⟩)
    rw [← Function.Injective.tsum_eq mulE.injective hsupp]
    have hcongr_g : ∀ g : {g : Fq[X] // g.Monic},
        (if E ∣ (mulE g).1 then (polyMoebius E : ℂ) * w (mulE g).1 else 0) =
          ((polyMoebius E : ℂ) / (Polynomial.polyNorm E : ℂ) ^ s) * w g.1 := fun g ↦ by
      change (if E ∣ E * g.1 then (polyMoebius E : ℂ) * w (E * g.1) else 0) = _
      rw [ite_eq_left ⟨g.1, rfl⟩, hw_mul]; dsimp only [w]; ring
    simp_rw [hcongr_g, tsum_mul_left]; rfl
  · rw [dirichletL_eq_sum_monicPolysLt hχ, ← (monicSigmaEquiv Fq).tsum_eq]
    have hsum_sig : Summable
        (fun p : Σ n : ℕ, Polynomial.monicPolysOfNatDegree Fq n ↦
          evalChar χ ((monicSigmaEquiv Fq) p).1 /
            (Polynomial.polyNorm ((monicSigmaEquiv Fq) p).1 : ℂ) ^ s) :=
      (monicSigmaEquiv Fq).summable_iff.mpr hsum
    rw [hsum_sig.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
    have hslice_eq : ∀ n : ℕ,
        (∑' c : Polynomial.monicPolysOfNatDegree Fq n,
          evalChar χ ((monicSigmaEquiv Fq) ⟨n, c⟩).1 /
            (Polynomial.polyNorm ((monicSigmaEquiv Fq) ⟨n, c⟩).1 : ℂ) ^ s) =
          ∑ f ∈ Polynomial.monicPolysOfNatDegree Fq n,
            evalChar χ f / (Polynomial.polyNorm f : ℂ) ^ s := fun n ↦ by
      change (∑' c : Polynomial.monicPolysOfNatDegree Fq n,
        evalChar χ c.1 / (Polynomial.polyNorm c.1 : ℂ) ^ s) = _
      rw [tsum_fintype, Finset.sum_coe_sort (Polynomial.monicPolysOfNatDegree Fq n)
        (fun f ↦ evalChar χ f / (Polynomial.polyNorm f : ℂ) ^ s)]
    simp_rw [hslice_eq]
    have htail : ∀ n : ℕ, n ∉ Finset.range R.natDegree →
        ∑ f ∈ Polynomial.monicPolysOfNatDegree Fq n,
          evalChar χ f / (Polynomial.polyNorm f : ℂ) ^ s = 0 := fun n hn ↦ by
      have hcongr : ∀ f ∈ Polynomial.monicPolysOfNatDegree Fq n,
          evalChar χ f / (Polynomial.polyNorm f : ℂ) ^ s =
            evalChar χ f * ((Nat.card Fq ^ n : ℕ) : ℂ) ^ (-s) := fun f hf ↦ by
        obtain ⟨hfm, hdeg⟩ := (mem_monicPolysOfNatDegree n).mp hf
        rw [hfm.polyNorm, hdeg, div_eq_mul_inv, Complex.cpow_neg]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul,
        sum_monicPolysOfNatDegree_evalChar_eq_zero hR.ne_zero hχ
          (not_lt.mp (Finset.mem_range.not.mp hn)), zero_mul]
    rw [tsum_eq_sum htail, monicPolysLt_def,
      Finset.sum_biUnion fun _ _ _ _ hij ↦ disjoint_monicPolysOfNatDegree hij]

end FiniteDirichletCharacters

end Papers.arxiv_2306_08493
