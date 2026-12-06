module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakhyt Aitzhanova, Leonid Makar-Limanov,
   Ualbai Umirbaev, "Automorphisms of Veronese subalgebras of polynomial algebras and free
   Poisson algebras", arXiv:2307.07823, https://arxiv.org/abs/2307.07823, DOI:
   https://doi.org/10.1142/s0219498825500951. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LocallyNilpotent
public import PaperLib.RingTheory.Poisson.Free

/-!
# Free Poisson Fields and Derivation Extensions to Quotient Fields

This module formalizes the free Poisson field `Q(P) = P(x_1, ..., x_n)` from Section 2 and the
unique extension of Poisson derivations to `Q(P)` from Section 3 of Aitzhanova, Makar-Limanov,
and Umirbaev (`arXiv:2307.07823v1`), together with
derivation transport along algebra equivalences:

1. **Free Poisson field and four-term quotient bracket formula** (`FreePoissonField`):
   over any field `K` and generator type `σ`, `FreePoissonAlgebra K σ` is an integral domain whose
   fraction field `FreePoissonField K σ` inherits a unique Poisson bracket
   `FreePoissonField.bracket K σ` satisfying
   `{a / b, c / d} = ({a, c} b d - {a, d} b c - {b, c} a d + {b, d} a c) / (b ^ 2 * d ^ 2)`
   (`FreePoissonField.bracket_div`).
2. **Derivation transport across algebra equivalences** (`derivationEquivCongr`):
   conjugation of `R`-derivations along `e : A ≃ₐ[R] B`, commuting with iteration and preserving
   `Derivation.IsLocallyNilpotent`.
3. **Unique extension of Poisson derivations to the free Poisson field**:
   over any field `K` (of arbitrary characteristic), every Poisson derivation of
   `FreePoissonAlgebra K σ` extends uniquely to a Poisson derivation of `FreePoissonField K σ`
   (`existsUnique_field_poissonDerivation_extension`).
4. **Non-vacuity witness (`Fin 2`, `ℚ`)**:
   `FreePoissonField.bracket_div_rat_fin_two_ne_zero` verifies `{x_0 / x_1, x_1} ≠ 0` in
   `FreePoissonField ℚ (Fin 2)`.

## Main declarations

- `FreePoissonField`, `FreePoissonField.bracket`, `FreePoissonField.bracket_def`,
  `FreePoissonField.isPoissonBracket_bracket`, `FreePoissonField.bracket_algebraMap`,
  `FreePoissonField.isPoissonAlgHom_algebraMap`, `FreePoissonField.eq_bracket_of_isPoissonAlgHom`,
  `FreePoissonField.bracket_div`.
- `derivationEquivCongr`, `derivationEquivCongr_def`, `derivationEquivCongr_apply`,
  `derivationEquivCongr_symm_equivCongr`, `iterate_derivationEquivCongr_apply`,
  `isLocallyNilpotent_derivationEquivCongr_iff`.
- `existsUnique_field_poissonDerivation_extension`.
- `FreePoissonField.bracket_div_rat_fin_two_ne_zero`.

## Source correspondence

Cites `main.tex` (`arXiv:2307.07823v1`):

- Equation (6) (`main.tex:233`): `FreePoissonField`, `FreePoissonField.bracket`,
  `FreePoissonField.bracket_div`.
- Lemma 1 (`main.tex:281`): `existsUnique_field_poissonDerivation_extension`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_07823

open scoped nonZeroDivisors

/-! ### 1. Free Poisson field and quotient bracket formula -/

/-- The free Poisson field over a field `K` on generators `σ`, defined as the fraction field
`FractionRing (FreePoissonAlgebra K σ)`. -/
abbrev FreePoissonField (K σ : Type*) [Field K] : Type _ :=
  FractionRing (FreePoissonAlgebra K σ)

namespace FreePoissonField

section Basic

variable (K σ : Type*) [Field K]

/-- The canonical Lie-Poisson bracket on `FreePoissonField K σ`, uniquely extending
`FreePoissonAlgebra.bracket K σ` to the fraction field. -/
noncomputable def bracket :
    FreePoissonField K σ →ₗ[K] FreePoissonField K σ →ₗ[K] FreePoissonField K σ :=
  (FreePoissonAlgebra.isPoissonBracket_bracket K σ).localization
    (FreePoissonAlgebra K σ)⁰ (FreePoissonField K σ)

/-- Definitional characterization of `FreePoissonField.bracket`. -/
theorem bracket_def :
    bracket K σ = (FreePoissonAlgebra.isPoissonBracket_bracket K σ).localization
      (FreePoissonAlgebra K σ)⁰ (FreePoissonField K σ) := by
  rfl

/-- `FreePoissonField.bracket K σ` is an algebraic Poisson bracket on `FreePoissonField K σ`. -/
theorem isPoissonBracket_bracket : (bracket K σ).IsPoissonBracket :=
  (FreePoissonAlgebra.isPoissonBracket_bracket K σ).isPoissonBracket_localization
    (FreePoissonAlgebra K σ)⁰ (FreePoissonField K σ)

/-- Evaluating `FreePoissonField.bracket K σ` on images of `FreePoissonAlgebra K σ` recovers
`FreePoissonAlgebra.bracket K σ`. -/
@[simp, grind =]
theorem bracket_algebraMap (a b : FreePoissonAlgebra K σ) :
    bracket K σ (algebraMap (FreePoissonAlgebra K σ) (FreePoissonField K σ) a)
        (algebraMap (FreePoissonAlgebra K σ) (FreePoissonField K σ) b) =
      algebraMap (FreePoissonAlgebra K σ) (FreePoissonField K σ)
        (FreePoissonAlgebra.bracket K σ a b) :=
  (FreePoissonAlgebra.isPoissonBracket_bracket K σ).localization_algebraMap
    (FreePoissonAlgebra K σ)⁰ (FreePoissonField K σ) a b

/-- The canonical localization map `FreePoissonAlgebra K σ →ₐ[K] FreePoissonField K σ` is a
Poisson `K`-algebra morphism. -/
theorem isPoissonAlgHom_algebraMap :
    LinearMap.IsPoissonAlgHom (FreePoissonAlgebra.bracket K σ) (bracket K σ)
      (IsScalarTower.toAlgHom K (FreePoissonAlgebra K σ) (FreePoissonField K σ)) :=
  (FreePoissonAlgebra.isPoissonBracket_bracket K σ).isPoissonAlgHom_toAlgHom
    (FreePoissonAlgebra K σ)⁰ (FreePoissonField K σ)

/-- Uniqueness of the localized Poisson bracket on `FreePoissonField K σ`. -/
theorem eq_bracket_of_isPoissonAlgHom
    {B' : FreePoissonField K σ →ₗ[K] FreePoissonField K σ →ₗ[K] FreePoissonField K σ}
    (hB' : B'.IsPoissonBracket)
    (hφ : LinearMap.IsPoissonAlgHom (FreePoissonAlgebra.bracket K σ) B'
      (IsScalarTower.toAlgHom K (FreePoissonAlgebra K σ) (FreePoissonField K σ))) :
    B' = bracket K σ :=
  (FreePoissonAlgebra.isPoissonBracket_bracket K σ).eq_localization_of_isPoissonAlgHom
    (FreePoissonAlgebra K σ)⁰ (FreePoissonField K σ) hB' hφ

variable {K σ}

/-- Explicit four-term quotient formula for the Poisson bracket in `FreePoissonField K σ`:
`{a / b, c / d} = ({a, c} b d - {a, d} b c - {b, c} a d + {b, d} a c) / (b ^ 2 * d ^ 2)`. -/
theorem bracket_div (a : FreePoissonAlgebra K σ) {b : FreePoissonAlgebra K σ} (hb : b ≠ 0)
    (c : FreePoissonAlgebra K σ) {d : FreePoissonAlgebra K σ} (hd : d ≠ 0) :
    bracket K σ
        (algebraMap (FreePoissonAlgebra K σ) (FreePoissonField K σ) a /
          algebraMap (FreePoissonAlgebra K σ) (FreePoissonField K σ) b)
        (algebraMap (FreePoissonAlgebra K σ) (FreePoissonField K σ) c /
          algebraMap (FreePoissonAlgebra K σ) (FreePoissonField K σ) d) =
      algebraMap (FreePoissonAlgebra K σ) (FreePoissonField K σ)
        (FreePoissonAlgebra.bracket K σ a c * b * d -
          FreePoissonAlgebra.bracket K σ a d * b * c -
          FreePoissonAlgebra.bracket K σ b c * a * d +
          FreePoissonAlgebra.bracket K σ b d * a * c) /
      (algebraMap (FreePoissonAlgebra K σ) (FreePoissonField K σ) b ^ 2 *
        algebraMap (FreePoissonAlgebra K σ) (FreePoissonField K σ) d ^ 2) := by
  let P := FreePoissonAlgebra K σ
  let Q := FreePoissonField K σ
  let sb : P⁰ := ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩
  let sd : P⁰ := ⟨d, mem_nonZeroDivisors_of_ne_zero hd⟩
  have hmk₁ : algebraMap P Q a / algebraMap P Q b = IsLocalization.mk' Q a sb :=
    (IsFractionRing.mk'_eq_div (A := P) (K := Q) (r := a) (s := sb)).symm
  have hmk₂ : algebraMap P Q c / algebraMap P Q d = IsLocalization.mk' Q c sd :=
    (IsFractionRing.mk'_eq_div (A := P) (K := Q) (r := c) (s := sd)).symm
  rw [hmk₁, hmk₂, bracket_def,
    (FreePoissonAlgebra.isPoissonBracket_bracket K σ).localization_mk' P⁰ Q a c sb sd,
    IsFractionRing.mk'_eq_div]
  simp only [sb, sd, Submonoid.coe_mul, SubmonoidClass.coe_pow, map_pow, map_mul]
  congr 1
  · congr 1; ring
  · ring

end Basic

end FreePoissonField

/-! ### 2. Derivation transport across algebra equivalences -/

section EquivCongr

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- Transport of an `R`-derivation `D : Derivation R A A` along an `R`-algebra equivalence
`e : A ≃ₐ[R] B`, sending `b` to `e (D (e.symm b))`. -/
@[expose]
def derivationEquivCongr (e : A ≃ₐ[R] B) (D : Derivation R A A) : Derivation R B B where
  toLinearMap := e.toLinearMap.comp (D.toLinearMap.comp e.symm.toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change e (D (e.symm (x * y))) = x • e (D (e.symm y)) + y • e (D (e.symm x))
    rw [map_mul, D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      e.apply_symm_apply, e.apply_symm_apply, smul_eq_mul, smul_eq_mul]

/-- Definitional characterization of `derivationEquivCongr` via its underlying linear map. -/
theorem derivationEquivCongr_def (e : A ≃ₐ[R] B) (D : Derivation R A A) :
    (derivationEquivCongr e D).toLinearMap =
      e.toLinearMap.comp (D.toLinearMap.comp e.symm.toLinearMap) := by
  rfl

/-- Pointwise evaluation of `derivationEquivCongr e D`. -/
@[simp, grind =]
theorem derivationEquivCongr_apply (e : A ≃ₐ[R] B) (D : Derivation R A A) (b : B) :
    derivationEquivCongr e D b = e (D (e.symm b)) := by
  rfl

/-- Transporting along `e` and then `e.symm` recovers the original derivation. -/
@[simp, grind =]
theorem derivationEquivCongr_symm_equivCongr (e : A ≃ₐ[R] B) (D : Derivation R A A) :
    derivationEquivCongr e.symm (derivationEquivCongr e D) = D := by
  ext a; simp

/-- Iterates of `derivationEquivCongr e D` satisfy
`(derivationEquivCongr e D)^[n] b = e (D^[n] (e.symm b))`. -/
theorem iterate_derivationEquivCongr_apply (e : A ≃ₐ[R] B) (D : Derivation R A A)
    (n : ℕ) (b : B) :
    (⇑(derivationEquivCongr e D))^[n] b = e ((⇑D)^[n] (e.symm b)) := by
  induction n with
  | zero => exact (e.apply_symm_apply b).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivationEquivCongr_apply,
      e.symm_apply_apply]

/-- Transporting along an `R`-algebra equivalence preserves `Derivation.IsLocallyNilpotent`. -/
theorem isLocallyNilpotent_derivationEquivCongr_iff (e : A ≃ₐ[R] B) (D : Derivation R A A) :
    (derivationEquivCongr e D).IsLocallyNilpotent ↔ D.IsLocallyNilpotent := by
  refine ⟨fun h a ↦ ?_, fun h b ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h (e a)
    rw [iterate_derivationEquivCongr_apply, e.symm_apply_apply] at hn
    exact ⟨n, e.injective (hn.trans (map_zero e).symm)⟩
  · obtain ⟨n, hn⟩ := h (e.symm b)
    exact ⟨n, by rw [iterate_derivationEquivCongr_apply, hn, map_zero]⟩

end EquivCongr

/-! ### 3. Extension of Poisson derivations to the free Poisson field -/

/-- **Lemma 1**: over any field `K` (of arbitrary characteristic), every Poisson
derivation `D` of `FreePoissonAlgebra K σ` extends uniquely to a Poisson derivation of the free
Poisson field `FreePoissonField K σ`. -/
theorem existsUnique_field_poissonDerivation_extension {K σ : Type*} [Field K]
    (D : Derivation K (FreePoissonAlgebra K σ) (FreePoissonAlgebra K σ))
    (hD : D.IsPoissonDerivation (FreePoissonAlgebra.bracket K σ)) :
    ∃! S : Derivation K (FreePoissonField K σ) (FreePoissonField K σ),
      S.IsPoissonDerivation (FreePoissonField.bracket K σ) ∧
        ∀ f : FreePoissonAlgebra K σ, S (algebraMap _ _ f) = algebraMap _ _ (D f) :=
  Derivation.existsUnique_localization_isPoissonDerivation
    (FreePoissonAlgebra.isPoissonBracket_bracket K σ) (FreePoissonAlgebra K σ)⁰
    (FreePoissonField K σ) hD

/-! ### 4. Non-vacuity witness on `FreePoissonField ℚ (Fin 2)` -/

namespace FreePoissonField

/-- Non-degeneracy witness for `FreePoissonField.bracket`: in `FreePoissonField ℚ (Fin 2)`,
`{of ℚ 0 / of ℚ 1, of ℚ 1}` is nonzero. -/
theorem bracket_div_rat_fin_two_ne_zero :
    bracket ℚ (Fin 2)
        (algebraMap (FreePoissonAlgebra ℚ (Fin 2)) (FreePoissonField ℚ (Fin 2))
            (FreePoissonAlgebra.of ℚ (0 : Fin 2)) /
          algebraMap (FreePoissonAlgebra ℚ (Fin 2)) (FreePoissonField ℚ (Fin 2))
            (FreePoissonAlgebra.of ℚ (1 : Fin 2)))
        (algebraMap (FreePoissonAlgebra ℚ (Fin 2)) (FreePoissonField ℚ (Fin 2))
            (FreePoissonAlgebra.of ℚ (1 : Fin 2))) ≠ 0 := by
  let P := FreePoissonAlgebra ℚ (Fin 2)
  let Q := FreePoissonField ℚ (Fin 2)
  have hx1_ne : FreePoissonAlgebra.of ℚ (1 : Fin 2) ≠ 0 := fun h0 ↦ by
    have hX := congrArg (FreePoissonAlgebra.equivMvPolynomial ℚ (Fin 2)) h0
    rw [FreePoissonAlgebra.equivMvPolynomial_of, map_zero] at hX
    exact MvPolynomial.X_ne_zero (Sum.inl (1 : Fin 2)) hX
  have h1_ne : algebraMap P Q (1 : P) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective P Q)).mpr one_ne_zero
  have hdiv : algebraMap P Q (FreePoissonAlgebra.of ℚ (1 : Fin 2)) =
      algebraMap P Q (FreePoissonAlgebra.of ℚ (1 : Fin 2)) / algebraMap P Q (1 : P) := by
    rw [map_one, div_one]
  conv_lhs => arg 2; rw [hdiv]
  rw [bracket_div (FreePoissonAlgebra.of ℚ (0 : Fin 2)) hx1_ne
    (FreePoissonAlgebra.of ℚ (1 : Fin 2)) one_ne_zero]
  simp only [(FreePoissonAlgebra.isPoissonBracket_bracket ℚ (Fin 2)).apply_one_right,
    (FreePoissonAlgebra.isPoissonBracket_bracket ℚ (Fin 2)).apply_self,
    zero_mul, sub_zero, add_zero, mul_one, map_one, one_pow,
    div_ne_zero_iff, pow_ne_zero_iff (by decide : 2 ≠ 0)]
  refine ⟨?_, ?_⟩
  · have hmul : FreePoissonAlgebra.bracket ℚ (Fin 2)
        (FreePoissonAlgebra.of ℚ 0) (FreePoissonAlgebra.of ℚ 1) *
        FreePoissonAlgebra.of ℚ 1 ≠ 0 :=
      mul_ne_zero FreePoissonAlgebra.bracket_of_zero_one_rat_ne_zero hx1_ne
    exact (map_ne_zero_iff _ (IsFractionRing.injective P Q)).mpr hmul
  · exact (map_ne_zero_iff _ (IsFractionRing.injective P Q)).mpr hx1_ne

end FreePoissonField

end Papers.arxiv_2307_07823
