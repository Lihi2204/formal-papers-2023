module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei K. Svinin, "Somos-4 equation and
   related equations", arXiv:2307.05866, https://arxiv.org/abs/2307.05866. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Papers.arxiv_2307_05866.Basic

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Universal Laurent Property of the Somos-4 Recurrence

Formalization of the Laurent property of the autonomous Somos-4 recurrence (Section 1 of Andrei K.
Svinin, *Somos-4 equation and related equations*, `arXiv:2307.05866`,
`main.tex` lines 90–95), together with universal positive-real
specialization and polynomial vanishing on open boxes:

1. The six universal Somos-4 parameters (`SomosFourParam`: $\alpha, \beta, t_0, t_1, t_2, t_3$),
   the universal polynomial ring `SomosFourPolyRing := MvPolynomial SomosFourParam ℤ`, the initial
   monomial `somosFourInitMonomial`, the Laurent ring `SomosFourLaurentRing` (a UFD), and the
   subalgebra `somosFourLaurentSubalgebra` inside `FractionRing SomosFourPolyRing` identified with
   $\mathbb{Z}[\alpha, \beta, t_0^{\pm 1}, t_1^{\pm 1}, t_2^{\pm 1}, t_3^{\pm 1}]$.
2. The universal bi-infinite Somos-4 sequence `somosFourUniversal` in
   `FractionRing SomosFourPolyRing`, its global nonvanishing (`somosFourUniversal_ne_zero`) via
   specialization to `classicalSomosFour`, and `somosFourUniversal_isSomosFour`.
3. The Fomin--Zelevinsky / Malouf four-step coprimality proof of the Laurent property
   (`somosFourUniversal_mem_laurent`, `somosFourUniversal_mem_adjoin`,
   `somosFourUniversal_eval_unit`), yielding global integrality of `classicalSomosFour` as a
   corollary.
4. Universal positive-real specialization `somosFourRealPos`, the open-box polynomial vanishing
   lemma `mvPolynomial_eq_zero_of_eval_on_box`, and non-vacuity and sharpness witnesses at
   `n = 4, 5, 7`.

## Main declarations

* `Papers.arxiv_2307_05866.SomosFourParam`, `Papers.arxiv_2307_05866.somosFourParamEquivFin`,
  `Papers.arxiv_2307_05866.somosFourInitVar`, `Papers.arxiv_2307_05866.somosFourCoeffVar`,
  `Papers.arxiv_2307_05866.SomosFourPolyRing`, `Papers.arxiv_2307_05866.somosFourInitMonomial`,
  `Papers.arxiv_2307_05866.SomosFourLaurentRing`,
  `Papers.arxiv_2307_05866.somosFourLaurentToFraction`,
  `Papers.arxiv_2307_05866.somosFourLaurentSubalgebra`,
  `Papers.arxiv_2307_05866.somosFourLaurentSubalgebra_eq_adjoin_int`,
  `Papers.arxiv_2307_05866.somosFourLaurentSubalgebra_eq_adjoin_coeff`: universal parameters,
  Laurent ring, and subalgebra characterizations.
* `Papers.arxiv_2307_05866.somosFourPolyRev`, `Papers.arxiv_2307_05866.somosFourLaurentRev`,
  `Papers.arxiv_2307_05866.somosFourFracRev`, `Papers.arxiv_2307_05866.somosFourUniversalNat`,
  `Papers.arxiv_2307_05866.somosFourUniversal`, `Papers.arxiv_2307_05866.somosFourUniversal_rev`,
  `Papers.arxiv_2307_05866.somosFourUniversal_ne_zero`,
  `Papers.arxiv_2307_05866.somosFourUniversal_isSomosFour`: time-reversal symmetries, universal
  sequence, global nonvanishing, and Somos-4 recurrence.
* `Papers.arxiv_2307_05866.somosFourUniversal_mem_laurent`,
  `Papers.arxiv_2307_05866.somosFourLaurent`, `Papers.arxiv_2307_05866.somosFourLaurent_spec`,
  `Papers.arxiv_2307_05866.somosFourUniversal_mem_adjoin`,
  `Papers.arxiv_2307_05866.somosFourUniversal_mem_adjoin_coeff`,
  `Papers.arxiv_2307_05866.somosFourLaurentEval`,
  `Papers.arxiv_2307_05866.somosFourUniversal_eval_unit`,
  `Papers.arxiv_2307_05866.somosFourUniversal_eval_eq_of_domain`,
  `Papers.arxiv_2307_05866.classicalSomosFour_mem_range_intCast`: Laurent property,
  specialization to arbitrary commutative rings with invertible initial terms, and integrality of
  `classicalSomosFour`.
* `Papers.arxiv_2307_05866.somosFourRealNat`, `Papers.arxiv_2307_05866.somosFourRealPos`,
  `Papers.arxiv_2307_05866.somosFourRealPos_pos`,
  `Papers.arxiv_2307_05866.somosFourRealPos_isSomosFour`,
  `Papers.arxiv_2307_05866.somosFourUniversal_eval_realPos`,
  `Papers.arxiv_2307_05866.mvPolynomial_eq_zero_of_eval_on_box_of_charZero`,
  `Papers.arxiv_2307_05866.mvPolynomial_eq_zero_of_eval_on_box`,
  `Papers.arxiv_2307_05866.somosFourPoly_eq_zero_of_eval_on_box`: positive-real specialization
  and open-box polynomial vanishing lemmas.
* `Papers.arxiv_2307_05866.somosFourUniversal_four`,
  `Papers.arxiv_2307_05866.somosFourUniversal_five`,
  `Papers.arxiv_2307_05866.somosFourUniversal_four_not_mem_poly`,
  `Papers.arxiv_2307_05866.classicalSomosFour_seven`: explicit non-vacuity and negative witnesses.

## Source correspondence

* `main.tex` (`arXiv:2307.05866`):
  * Section 1, lines 90–95 (Theorem on the Laurent property of equation `\label{5907784}`):
    `somosFourUniversal_mem_laurent`, `somosFourUniversal_mem_adjoin`,
    `somosFourUniversal_mem_adjoin_coeff`, and `somosFourUniversal_eval_unit`.
-/

@[expose] public section

namespace Papers.arxiv_2307_05866

/-! ### Universal Somos-4 parameters and Laurent ring -/

section UniversalRing

/-- The six universal indeterminates of the autonomous Somos-4 recurrence: coefficients `alpha`,
`beta` and initial values `t0`, `t1`, `t2`, `t3`. -/
inductive SomosFourParam : Type
  | alpha | beta | t0 | t1 | t2 | t3
  deriving DecidableEq

/-- Equivalence between `Somos.SomosFourParam` and `Fin 6`. -/
def somosFourParamEquivFin : SomosFourParam ≃ Fin 6 where
  toFun | .alpha => 0 | .beta => 1 | .t0 => 2 | .t1 => 3 | .t2 => 4 | .t3 => 5
  invFun | 0 => .alpha | 1 => .beta | 2 => .t0 | 3 => .t1 | 4 => .t2 | 5 => .t3
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite type instance for `Somos.SomosFourParam`. -/
instance : Fintype SomosFourParam :=
  Fintype.ofEquiv (Fin 6) somosFourParamEquivFin.symm

/-- Indexing of the four initial variables `t0, t1, t2, t3` by `Fin 4`. -/
def somosFourInitVar : Fin 4 → SomosFourParam
  | ⟨0, _⟩ => .t0 | ⟨1, _⟩ => .t1 | ⟨2, _⟩ => .t2 | ⟨3, _⟩ => .t3

@[simp] theorem somosFourInitVar_zero : somosFourInitVar 0 = .t0 := rfl
@[simp] theorem somosFourInitVar_one : somosFourInitVar 1 = .t1 := rfl
@[simp] theorem somosFourInitVar_two : somosFourInitVar 2 = .t2 := rfl
@[simp] theorem somosFourInitVar_three : somosFourInitVar 3 = .t3 := rfl

/-- Indexing of the two parameter variables `alpha, beta` by `Fin 2`. -/
def somosFourCoeffVar : Fin 2 → SomosFourParam
  | 0 => .alpha | 1 => .beta

@[simp] theorem somosFourCoeffVar_zero : somosFourCoeffVar 0 = .alpha := rfl
@[simp] theorem somosFourCoeffVar_one : somosFourCoeffVar 1 = .beta := rfl

/-- The universal polynomial ring `ℤ[α, β, t₀, t₁, t₂, t₃]`. -/
abbrev SomosFourPolyRing : Type := MvPolynomial SomosFourParam ℤ

/-- The initial monomial `t₀ * t₁ * t₂ * t₃` in `Somos.SomosFourPolyRing`. -/
noncomputable def somosFourInitMonomial : SomosFourPolyRing :=
  MvPolynomial.X .t0 * MvPolynomial.X .t1 * MvPolynomial.X .t2 * MvPolynomial.X .t3

/-- Definitional formula for `Somos.somosFourInitMonomial`. -/
theorem somosFourInitMonomial_def :
    somosFourInitMonomial =
      MvPolynomial.X .t0 * MvPolynomial.X .t1 * MvPolynomial.X .t2 * MvPolynomial.X .t3 :=
  rfl

private lemma poly_X_ne_zero (p : SomosFourParam) :
    (MvPolynomial.X p : SomosFourPolyRing) ≠ 0 :=
  MvPolynomial.X_ne_zero (R := ℤ) p

/-- `Somos.somosFourInitMonomial` is nonzero in `Somos.SomosFourPolyRing`. -/
theorem somosFourInitMonomial_ne_zero : somosFourInitMonomial ≠ 0 := by
  intro h0
  let ev : SomosFourPolyRing →+* ℤ := MvPolynomial.eval₂Hom (RingHom.id ℤ) (fun _ ↦ 1)
  have hev := congr_arg ev h0
  simp [ev, somosFourInitMonomial_def] at hev

/-- The universal Laurent polynomial ring `ℤ[α, β, t₀±¹, t₁±¹, t₂±¹, t₃±¹]` obtained by
localizing `Somos.SomosFourPolyRing` away from `Somos.somosFourInitMonomial`. -/
abbrev SomosFourLaurentRing : Type := Localization.Away somosFourInitMonomial

/-- `Somos.SomosFourLaurentRing` is an integral domain. -/
instance instIsDomainSomosFourLaurentRing : IsDomain SomosFourLaurentRing :=
  Localization.Away.isDomain somosFourInitMonomial_ne_zero

/-- `FractionRing SomosFourPolyRing` is an algebra over `Somos.SomosFourLaurentRing`. -/
noncomputable instance instAlgebraLaurentFraction :
    Algebra SomosFourLaurentRing (FractionRing SomosFourPolyRing) :=
  IsLocalization.localizationAlgebraOfSubmonoidLe
    SomosFourLaurentRing (FractionRing SomosFourPolyRing)
    (Submonoid.powers somosFourInitMonomial) (nonZeroDivisors SomosFourPolyRing)
    (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_of_ne_zero somosFourInitMonomial_ne_zero))

/-- Scalar tower `SomosFourPolyRing → SomosFourLaurentRing → FractionRing SomosFourPolyRing`. -/
instance instIsScalarTowerPolyLaurentFraction :
    IsScalarTower SomosFourPolyRing SomosFourLaurentRing (FractionRing SomosFourPolyRing) :=
  ⟨fun p l x ↦ by
    have hmap : algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing)
        (algebraMap SomosFourPolyRing SomosFourLaurentRing p) =
        algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) p :=
      IsLocalization.lift_eq _ p
    simp only [Algebra.smul_def, map_mul, hmap, mul_assoc]⟩

/-- Scalar tower `ℤ → SomosFourLaurentRing → FractionRing SomosFourPolyRing`. -/
instance instIsScalarTowerIntLaurentFraction :
    IsScalarTower ℤ SomosFourLaurentRing (FractionRing SomosFourPolyRing) :=
  ⟨fun z l x ↦ by simp [zsmul_eq_mul, Algebra.smul_def, mul_assoc]⟩

/-- Coefficient algebra `MvPolynomial (Fin 2) ℤ → FractionRing SomosFourPolyRing` sending
`X 0 ↦ α` and `X 1 ↦ β`. -/
noncomputable instance instAlgebraCoeffFraction :
    Algebra (MvPolynomial (Fin 2) ℤ) (FractionRing SomosFourPolyRing) :=
  ((algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing)).comp
    (MvPolynomial.rename somosFourCoeffVar).toRingHom).toAlgebra

/-- Scalar tower `ℤ → MvPolynomial (Fin 2) ℤ → FractionRing SomosFourPolyRing`. -/
instance instIsScalarTowerIntCoeffFraction :
    @IsScalarTower ℤ (MvPolynomial (Fin 2) ℤ) (FractionRing SomosFourPolyRing)
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun z ↦ by
    simp [RingHom.algebraMap_toAlgebra]

private lemma frac_map_ne_zero {p : SomosFourPolyRing} (hp : p ≠ 0) :
    algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) p ≠ 0 :=
  (IsFractionRing.to_map_eq_zero_iff (R := SomosFourPolyRing)
    (K := FractionRing SomosFourPolyRing)).not.mpr hp

/-- `Somos.SomosFourLaurentRing` injects into `FractionRing SomosFourPolyRing`. -/
theorem algebraMap_laurent_injective :
    Function.Injective (algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing)) := by
  have hfrac : IsFractionRing SomosFourLaurentRing (FractionRing SomosFourPolyRing) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Submonoid.powers somosFourInitMonomial) SomosFourLaurentRing
      (FractionRing SomosFourPolyRing)
  exact IsFractionRing.injective SomosFourLaurentRing (FractionRing SomosFourPolyRing)

/-- Canonical `ℤ`-algebra homomorphism from `Somos.SomosFourLaurentRing` to
`FractionRing SomosFourPolyRing` via `IsLocalization.Away.liftAlgHom`. -/
noncomputable def somosFourLaurentToFraction :
    SomosFourLaurentRing →ₐ[ℤ] FractionRing SomosFourPolyRing :=
  IsLocalization.Away.liftAlgHom (A := ℤ) somosFourInitMonomial
    (f := IsScalarTower.toAlgHom ℤ SomosFourPolyRing (FractionRing SomosFourPolyRing))
    (IsUnit.mk0 _ ((IsFractionRing.to_map_eq_zero_iff (R := SomosFourPolyRing)
      (K := FractionRing SomosFourPolyRing)).not.mpr somosFourInitMonomial_ne_zero))

@[simp]
theorem somosFourLaurentToFraction_apply (l : SomosFourLaurentRing) :
    somosFourLaurentToFraction l =
      algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing) l := by
  have hring :
      (somosFourLaurentToFraction : SomosFourLaurentRing →+* FractionRing SomosFourPolyRing) =
        algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers somosFourInitMonomial)
    apply MvPolynomial.ringHom_ext
    · intro z; simp [somosFourLaurentToFraction]
    · intro p
      simp [somosFourLaurentToFraction, IsScalarTower.algebraMap_apply SomosFourPolyRing
        SomosFourLaurentRing (FractionRing SomosFourPolyRing)]
  exact congr_fun (congr_arg DFunLike.coe hring) l

/-- The universal Laurent polynomial subalgebra inside `FractionRing SomosFourPolyRing`, defined
as the range of `Somos.somosFourLaurentToFraction`. -/
noncomputable def somosFourLaurentSubalgebra : Subalgebra ℤ (FractionRing SomosFourPolyRing) :=
  somosFourLaurentToFraction.range

/-- Definitional formula for `Somos.somosFourLaurentSubalgebra`. -/
theorem somosFourLaurentSubalgebra_def :
    somosFourLaurentSubalgebra = somosFourLaurentToFraction.range :=
  rfl

/-- An element of `FractionRing SomosFourPolyRing` belongs to `Somos.somosFourLaurentSubalgebra`
iff it is the image of an element of `Somos.SomosFourLaurentRing`. -/
@[simp, grind =]
theorem mem_somosFourLaurentSubalgebra_iff (x : FractionRing SomosFourPolyRing) :
    x ∈ somosFourLaurentSubalgebra ↔
      ∃ l : SomosFourLaurentRing,
        algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing) l = x := by
  simp [somosFourLaurentSubalgebra_def, AlgHom.mem_range]

private lemma initVar_dvd_initMonomial (i : Fin 4) :
    MvPolynomial.X (somosFourInitVar i) ∣ somosFourInitMonomial := by
  fin_cases i <;> simp only [somosFourInitVar, somosFourInitMonomial_def]
  · exact ⟨MvPolynomial.X .t1 * MvPolynomial.X .t2 * MvPolynomial.X .t3, by ring⟩
  · exact ⟨MvPolynomial.X .t0 * MvPolynomial.X .t2 * MvPolynomial.X .t3, by ring⟩
  · exact ⟨MvPolynomial.X .t0 * MvPolynomial.X .t1 * MvPolynomial.X .t3, by ring⟩
  · exact ⟨MvPolynomial.X .t0 * MvPolynomial.X .t1 * MvPolynomial.X .t2, by ring⟩

/-- Explicit characterization of `Somos.somosFourLaurentSubalgebra` as the `ℤ`-subalgebra
generated by `α, β, t₀, t₁, t₂, t₃` and `t₀⁻¹, t₁⁻¹, t₂⁻¹, t₃⁻¹`. -/
theorem somosFourLaurentSubalgebra_eq_adjoin_int :
    somosFourLaurentSubalgebra =
      Algebra.adjoin ℤ
        (Set.range (fun p : SomosFourParam ↦
            algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X p)) ∪
          Set.range (fun i : Fin 4 ↦
            (algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing)
              (MvPolynomial.X (somosFourInitVar i)))⁻¹)) := by
  let S : Set (FractionRing SomosFourPolyRing) :=
    Set.range (fun p : SomosFourParam ↦
        algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X p)) ∪
      Set.range (fun i : Fin 4 ↦
        (algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing)
          (MvPolynomial.X (somosFourInitVar i)))⁻¹)
  have hpoly : ∀ q : SomosFourPolyRing,
      algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) q ∈ Algebra.adjoin ℤ S := by
    intro q
    have hq : q ∈ Algebra.adjoin ℤ
        (Set.range (MvPolynomial.X : SomosFourParam → SomosFourPolyRing)) :=
      MvPolynomial.adjoin_range_X (R := ℤ) (σ := SomosFourParam) ▸ Algebra.mem_top
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨p, rfl⟩; exact Algebra.subset_adjoin (.inl ⟨p, rfl⟩)
    · intro r; simp
    · intro _ _ _ _ ha hb; simpa [map_add] using add_mem ha hb
    · intro _ _ _ _ ha hb; simpa [map_mul] using mul_mem ha hb
  have hinv : ∀ i : Fin 4,
      (algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing)
        (MvPolynomial.X (somosFourInitVar i)))⁻¹ ∈ Algebra.adjoin ℤ S :=
    fun i ↦ Algebra.subset_adjoin (.inr ⟨i, rfl⟩)
  have hinit_inv :
      (algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) somosFourInitMonomial)⁻¹ ∈
        Algebra.adjoin ℤ S := by
    rw [somosFourInitMonomial_def, map_mul, map_mul, map_mul, mul_inv, mul_inv, mul_inv]
    exact mul_mem (mul_mem (mul_mem (hinv 0) (hinv 1)) (hinv 2)) (hinv 3)
  apply le_antisymm
  · rintro _ ⟨l, rfl⟩
    change algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing) l ∈ Algebra.adjoin ℤ S
    obtain ⟨n, a, hl⟩ := IsLocalization.Away.surj somosFourInitMonomial l
    have hl' := congr_arg (algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing)) hl
    simp only [map_mul, map_pow, ← IsScalarTower.algebraMap_apply SomosFourPolyRing
      SomosFourLaurentRing (FractionRing SomosFourPolyRing)] at hl'
    have hne := frac_map_ne_zero somosFourInitMonomial_ne_zero
    have heq : algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing) l =
        algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) a *
          (algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) somosFourInitMonomial)⁻¹ ^
            n := by
      apply mul_right_cancel₀ (pow_ne_zero n hne)
      rw [hl', mul_assoc, ← mul_pow, inv_mul_cancel₀ hne, one_pow, mul_one]
    rw [heq]
    exact mul_mem (hpoly a) (pow_mem hinit_inv n)
  · rw [Algebra.adjoin_le_iff]
    rintro _ (⟨p, rfl⟩ | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, mem_somosFourLaurentSubalgebra_iff]
      exact ⟨algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X p),
        (IsScalarTower.algebraMap_apply SomosFourPolyRing SomosFourLaurentRing
          (FractionRing SomosFourPolyRing) _).symm⟩
    · rw [SetLike.mem_coe, mem_somosFourLaurentSubalgebra_iff]
      obtain ⟨c, hc⟩ := initVar_dvd_initMonomial i
      let inv : SomosFourLaurentRing :=
        IsLocalization.mk' (M := Submonoid.powers somosFourInitMonomial) SomosFourLaurentRing
          c ⟨somosFourInitMonomial, Submonoid.mem_powers _⟩
      refine ⟨inv, ?_⟩
      have hne := frac_map_ne_zero (poly_X_ne_zero (somosFourInitVar i))
      apply mul_left_cancel₀ hne
      rw [mul_inv_cancel₀ hne, IsScalarTower.algebraMap_apply SomosFourPolyRing
        SomosFourLaurentRing (FractionRing SomosFourPolyRing) (MvPolynomial.X (somosFourInitVar i)),
        ← map_mul]
      have hmul : algebraMap SomosFourPolyRing SomosFourLaurentRing
          (MvPolynomial.X (somosFourInitVar i)) * inv = 1 := by
        dsimp only [inv]
        rw [← IsLocalization.mk'_one (M := Submonoid.powers somosFourInitMonomial)
          SomosFourLaurentRing (MvPolynomial.X (somosFourInitVar i)), ← IsLocalization.mk'_mul,
          one_mul, IsLocalization.mk'_eq_iff_eq_mul, one_mul, ← hc]
      rw [hmul, map_one]

/-- Equivalence between `Somos.somosFourLaurentSubalgebra` and the `MvPolynomial (Fin 2) ℤ`-
subalgebra generated by `t₀±¹, t₁±¹, t₂±¹, t₃±¹`, realizing
`ℤ[α, β, t₀±¹, t₁±¹, t₂±¹, t₃±¹]`. -/
theorem somosFourLaurentSubalgebra_eq_adjoin_coeff :
    somosFourLaurentSubalgebra =
      (Algebra.adjoin (MvPolynomial (Fin 2) ℤ)
        (Set.range (fun i : Fin 4 ↦
            algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing)
              (MvPolynomial.X (somosFourInitVar i))) ∪
          Set.range (fun i : Fin 4 ↦
            (algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing)
              (MvPolynomial.X (somosFourInitVar i)))⁻¹))).restrictScalars ℤ := by
  let S : Set (FractionRing SomosFourPolyRing) :=
    Set.range (fun p : SomosFourParam ↦
        algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X p)) ∪
      Set.range (fun i : Fin 4 ↦
        (algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing)
          (MvPolynomial.X (somosFourInitVar i)))⁻¹)
  let S₀ : Set (FractionRing SomosFourPolyRing) :=
    Set.range (fun i : Fin 4 ↦
        algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing)
          (MvPolynomial.X (somosFourInitVar i))) ∪
      Set.range (fun i : Fin 4 ↦
        (algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing)
          (MvPolynomial.X (somosFourInitVar i)))⁻¹)
  let A₀ : Subalgebra (MvPolynomial (Fin 2) ℤ) (FractionRing SomosFourPolyRing) :=
    Algebra.adjoin (MvPolynomial (Fin 2) ℤ) S₀
  rw [somosFourLaurentSubalgebra_eq_adjoin_int]
  change Algebra.adjoin ℤ S = A₀.restrictScalars ℤ
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ (⟨p, rfl⟩ | ⟨i, rfl⟩)
    · change algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X p) ∈ A₀
      cases p with
      | alpha =>
        have ha : algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing SomosFourPolyRing)
            (MvPolynomial.X 0) =
            algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .alpha) :=
          by simp [RingHom.algebraMap_toAlgebra]
        rw [← ha]; exact A₀.algebraMap_mem (MvPolynomial.X 0)
      | beta =>
        have hb : algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing SomosFourPolyRing)
            (MvPolynomial.X 1) =
            algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .beta) :=
          by simp [RingHom.algebraMap_toAlgebra]
        rw [← hb]; exact A₀.algebraMap_mem (MvPolynomial.X 1)
      | t0 => exact Algebra.subset_adjoin (.inl ⟨0, rfl⟩)
      | t1 => exact Algebra.subset_adjoin (.inl ⟨1, rfl⟩)
      | t2 => exact Algebra.subset_adjoin (.inl ⟨2, rfl⟩)
      | t3 => exact Algebra.subset_adjoin (.inl ⟨3, rfl⟩)
    · change ((algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing))
        (MvPolynomial.X (somosFourInitVar i)))⁻¹ ∈ A₀
      exact Algebra.subset_adjoin (.inr ⟨i, rfl⟩)
  · intro x hx
    change x ∈ A₀ at hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Algebra.subset_adjoin (.inl ⟨somosFourInitVar i, rfl⟩)
      · exact Algebra.subset_adjoin (.inr ⟨i, rfl⟩)
    · intro c
      have hc : c ∈ Algebra.adjoin ℤ
          (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤ)) :=
        MvPolynomial.adjoin_range_X (R := ℤ) (σ := Fin 2) ▸ Algebra.mem_top
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hc
      · rintro _ ⟨j, rfl⟩
        have hj : algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing SomosFourPolyRing)
            (MvPolynomial.X j) = algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing)
              (MvPolynomial.X (somosFourCoeffVar j)) := by simp [RingHom.algebraMap_toAlgebra]
        rw [hj]; exact Algebra.subset_adjoin (.inl ⟨somosFourCoeffVar j, rfl⟩)
      · intro r; simp [RingHom.algebraMap_toAlgebra]
      · intro _ _ _ _ ha hb; simpa [map_add] using add_mem ha hb
      · intro _ _ _ _ ha hb; simpa [map_mul] using mul_mem ha hb
    · intro _ _ _ _ ha hb; exact add_mem ha hb
    · intro _ _ _ _ ha hb; exact mul_mem ha hb

/-- Membership in `Somos.somosFourLaurentSubalgebra` is equivalent to membership in
`ℤ[α, β][t₀±¹, t₁±¹, t₂±¹, t₃±¹]`. -/
theorem mem_somosFourLaurentSubalgebra_iff_mem_adjoin (x : FractionRing SomosFourPolyRing) :
    x ∈ somosFourLaurentSubalgebra ↔
      x ∈ Algebra.adjoin (MvPolynomial (Fin 2) ℤ)
        (Set.range (fun i : Fin 4 ↦
            algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing)
              (MvPolynomial.X (somosFourInitVar i))) ∪
          Set.range (fun i : Fin 4 ↦
            (algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing)
              (MvPolynomial.X (somosFourInitVar i)))⁻¹)) := by
  rw [somosFourLaurentSubalgebra_eq_adjoin_coeff]
  rfl

end UniversalRing

/-! ### Time-reversal involution and universal Somos-4 sequence -/

section UniversalSequence

/-- Parameter involution swapping `t0 ↔ t3` and `t1 ↔ t2` while fixing `alpha` and `beta`. -/
def somosFourParamRev : SomosFourParam → SomosFourParam
  | .alpha => .alpha | .beta => .beta | .t0 => .t3 | .t1 => .t2 | .t2 => .t1 | .t3 => .t0

@[simp]
theorem somosFourParamRev_involutive : Function.Involutive somosFourParamRev := by
  intro p; cases p <;> rfl

/-- The time-reversal `ℤ`-algebra automorphism of `Somos.SomosFourPolyRing`. -/
noncomputable def somosFourPolyRev : SomosFourPolyRing ≃ₐ[ℤ] SomosFourPolyRing :=
  MvPolynomial.renameEquiv ℤ
    ⟨somosFourParamRev, somosFourParamRev, somosFourParamRev_involutive,
      somosFourParamRev_involutive⟩

@[simp]
theorem somosFourPolyRev_X (p : SomosFourParam) :
    somosFourPolyRev (MvPolynomial.X p) = MvPolynomial.X (somosFourParamRev p) := by
  rw [somosFourPolyRev, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  rfl

@[simp]
theorem somosFourPolyRev_involutive (p : SomosFourPolyRing) :
    somosFourPolyRev (somosFourPolyRev p) = p := by
  have h : somosFourPolyRev.toAlgHom.comp somosFourPolyRev.toAlgHom =
      AlgHom.id ℤ SomosFourPolyRing := by
    apply MvPolynomial.algHom_ext
    intro q; simp [somosFourParamRev_involutive q]
  exact DFunLike.congr_fun h p

/-- `Somos.somosFourPolyRev` fixes the initial monomial `Somos.somosFourInitMonomial`. -/
theorem somosFourPolyRev_initMonomial :
    somosFourPolyRev somosFourInitMonomial = somosFourInitMonomial := by
  simp only [somosFourInitMonomial_def, map_mul, somosFourPolyRev_X, somosFourParamRev]
  ring

/-- The time-reversal ring automorphism of `Somos.SomosFourLaurentRing`. -/
noncomputable def somosFourLaurentRev : SomosFourLaurentRing ≃+* SomosFourLaurentRing :=
  IsLocalization.ringEquivOfRingEquiv SomosFourLaurentRing SomosFourLaurentRing
    somosFourPolyRev.toRingEquiv
    (M := Submonoid.powers somosFourInitMonomial)
    (T := Submonoid.powers somosFourInitMonomial) (by
      ext x
      simp only [Submonoid.mem_map, Submonoid.mem_powers_iff]
      constructor
      · rintro ⟨y, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, by simp [map_pow, somosFourPolyRev_initMonomial]⟩
      · rintro ⟨n, rfl⟩
        exact ⟨somosFourInitMonomial ^ n, ⟨n, rfl⟩,
          by simp [map_pow, somosFourPolyRev_initMonomial]⟩)

@[simp]
theorem somosFourLaurentRev_algebraMap (p : SomosFourPolyRing) :
    somosFourLaurentRev (algebraMap SomosFourPolyRing SomosFourLaurentRing p) =
      algebraMap SomosFourPolyRing SomosFourLaurentRing (somosFourPolyRev p) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ p

/-- The time-reversal field automorphism of `FractionRing SomosFourPolyRing`. -/
noncomputable def somosFourFracRev :
    FractionRing SomosFourPolyRing ≃+* FractionRing SomosFourPolyRing :=
  IsFractionRing.ringEquivOfRingEquiv (A := SomosFourPolyRing) (B := SomosFourPolyRing)
    (K := FractionRing SomosFourPolyRing) (L := FractionRing SomosFourPolyRing)
    somosFourPolyRev.toRingEquiv

@[simp]
theorem somosFourFracRev_algebraMap (p : SomosFourPolyRing) :
    somosFourFracRev (algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) p) =
      algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (somosFourPolyRev p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

@[simp]
theorem somosFourFracRev_involutive (x : FractionRing SomosFourPolyRing) :
    somosFourFracRev (somosFourFracRev x) = x := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective SomosFourPolyRing x
  simp

/-- Compatibility of time reversal between `Somos.SomosFourLaurentRing` and
`FractionRing SomosFourPolyRing`. -/
theorem somosFourFracRev_algebraMap_laurent (l : SomosFourLaurentRing) :
    somosFourFracRev (algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing) l) =
      algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing)
        (somosFourLaurentRev l) := by
  let f : SomosFourLaurentRing →+* FractionRing SomosFourPolyRing :=
    somosFourFracRev.toRingHom.comp
      (algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing))
  let g : SomosFourLaurentRing →+* FractionRing SomosFourPolyRing :=
    (algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing)).comp
      somosFourLaurentRev.toRingHom
  suffices hfg : f = g from congr_fun (congr_arg DFunLike.coe hfg) l
  apply IsLocalization.ringHom_ext (Submonoid.powers somosFourInitMonomial)
  apply MvPolynomial.ringHom_ext
  · intro z
    simp [f, g]
  · intro p
    change somosFourFracRev (algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing)
        (algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X p))) =
      algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing)
        (somosFourLaurentRev (algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X p)))
    rw [← IsScalarTower.algebraMap_apply SomosFourPolyRing SomosFourLaurentRing
      (FractionRing SomosFourPolyRing), somosFourFracRev_algebraMap,
      somosFourLaurentRev_algebraMap, ← IsScalarTower.algebraMap_apply SomosFourPolyRing
      SomosFourLaurentRing (FractionRing SomosFourPolyRing)]

/-- Forward `ℕ`-indexed universal Somos-4 sequence in `FractionRing SomosFourPolyRing`. -/
noncomputable def somosFourUniversalNat : ℕ → FractionRing SomosFourPolyRing
  | 0 => algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .t0)
  | 1 => algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .t1)
  | 2 => algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .t2)
  | 3 => algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .t3)
  | n + 4 =>
    (algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .alpha) *
        somosFourUniversalNat (n + 1) * somosFourUniversalNat (n + 3) +
      algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .beta) *
        somosFourUniversalNat (n + 2) ^ 2) /
      somosFourUniversalNat n

@[simp] theorem somosFourUniversalNat_zero : somosFourUniversalNat 0 =
    algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .t0) := rfl
@[simp] theorem somosFourUniversalNat_one : somosFourUniversalNat 1 =
    algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .t1) := rfl
@[simp] theorem somosFourUniversalNat_two : somosFourUniversalNat 2 =
    algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .t2) := rfl
@[simp] theorem somosFourUniversalNat_three : somosFourUniversalNat 3 =
    algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .t3) := rfl

/-- Recurrence equation for `Somos.somosFourUniversalNat` at `n + 4`. -/
theorem somosFourUniversalNat_add_four (n : ℕ) :
    somosFourUniversalNat (n + 4) =
      (algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .alpha) *
          somosFourUniversalNat (n + 1) * somosFourUniversalNat (n + 3) +
        algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .beta) *
          somosFourUniversalNat (n + 2) ^ 2) /
        somosFourUniversalNat n :=
  rfl

/-- Bi-infinite universal Somos-4 sequence in `FractionRing SomosFourPolyRing`. -/
noncomputable def somosFourUniversal (n : ℤ) : FractionRing SomosFourPolyRing :=
  if 0 ≤ n then somosFourUniversalNat n.toNat
  else somosFourFracRev (somosFourUniversalNat (3 - n).toNat)

/-- Definitional formula for `Somos.somosFourUniversal`. -/
theorem somosFourUniversal_def (n : ℤ) :
    somosFourUniversal n =
      if 0 ≤ n then somosFourUniversalNat n.toNat
      else somosFourFracRev (somosFourUniversalNat (3 - n).toNat) :=
  rfl

@[simp]
theorem somosFourUniversal_ofNat (n : ℕ) :
    somosFourUniversal n = somosFourUniversalNat n := by
  simp [somosFourUniversal_def]

@[simp] theorem somosFourUniversal_zero : somosFourUniversal 0 =
    algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .t0) := rfl
@[simp] theorem somosFourUniversal_one : somosFourUniversal 1 =
    algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .t1) := rfl
@[simp] theorem somosFourUniversal_two : somosFourUniversal 2 =
    algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .t2) := rfl
@[simp] theorem somosFourUniversal_three : somosFourUniversal 3 =
    algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .t3) := rfl

/-- Time-reversal identity `somosFourUniversal (3 - n) = somosFourFracRev (somosFourUniversal n)`
for all `n : ℤ`. -/
theorem somosFourUniversal_rev (n : ℤ) :
    somosFourUniversal (3 - n) = somosFourFracRev (somosFourUniversal n) := by
  rw [somosFourUniversal_def, somosFourUniversal_def]
  split_ifs with h1 h2 h2
  · have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hn with rfl | rfl | rfl | rfl <;> simp [somosFourParamRev]
  · exact (somosFourFracRev_involutive _).symm
  · congr 2; omega
  · omega

private noncomputable def evalAllOnePoly : SomosFourPolyRing →+* ℚ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℚ) (fun _ ↦ 1)

private lemma evalAllOnePoly_X (p : SomosFourParam) : evalAllOnePoly (MvPolynomial.X p) = 1 := by
  simp [evalAllOnePoly]

private lemma somosFourUniversalNat_ne_zero (n : ℕ) : somosFourUniversalNat n ≠ 0 := by
  let P : Ideal SomosFourPolyRing := RingHom.ker evalAllOnePoly
  have hP : P.IsPrime := RingHom.ker_isPrime evalAllOnePoly
  let S := Localization.AtPrime P
  have hfrac : IsFractionRing S (FractionRing SomosFourPolyRing) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl S
      (FractionRing SomosFourPolyRing)
  let evS : S →+* ℚ := IsLocalization.lift (M := P.primeCompl) (g := evalAllOnePoly)
    (fun y ↦ IsUnit.mk0 (evalAllOnePoly y.1)
      (fun hy ↦ y.2 (by simpa [P, RingHom.mem_ker] using hy)))
  have hevS_map : ∀ p, evS (algebraMap SomosFourPolyRing S p) = evalAllOnePoly p :=
    IsLocalization.lift_eq _
  suffices h : ∃ s : S,
      algebraMap S (FractionRing SomosFourPolyRing) s = somosFourUniversalNat n ∧
        evS s = classicalSomosFourNat n by
    obtain ⟨s, hs_eq, hs_ev⟩ := h
    have hs_ne : s ≠ 0 := fun h0 ↦
      (classicalSomosFour_pos n).ne' (by simpa [h0, classicalSomosFour_ofNat] using hs_ev.symm)
    rw [← hs_eq]
    exact (map_ne_zero_iff (algebraMap S (FractionRing SomosFourPolyRing))
      (IsFractionRing.injective S (FractionRing SomosFourPolyRing))).mpr hs_ne
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.lt_or_ge n 4 with hn | hn
    · have hci : classicalSomosFourNat n = 1 := by
        have hv := classicalSomosFour_values
        interval_cases n
        · rw [← classicalSomosFour_ofNat]; exact hv.1
        · rw [← classicalSomosFour_ofNat]; exact hv.2.1
        · rw [← classicalSomosFour_ofNat]; exact hv.2.2.1
        · rw [← classicalSomosFour_ofNat]; exact hv.2.2.2.1
      refine ⟨algebraMap SomosFourPolyRing S (MvPolynomial.X (somosFourInitVar ⟨n, hn⟩)), ?_,
        by rw [hevS_map, evalAllOnePoly_X, hci]⟩
      rw [← IsScalarTower.algebraMap_apply]
      interval_cases n <;> rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      obtain ⟨s0, hs0_eq, hs0_ev⟩ := ih m (by omega)
      obtain ⟨s1, hs1_eq, hs1_ev⟩ := ih (m + 1) (by omega)
      obtain ⟨s2, hs2_eq, hs2_ev⟩ := ih (m + 2) (by omega)
      obtain ⟨s3, hs3_eq, hs3_ev⟩ := ih (m + 3) (by omega)
      obtain ⟨⟨a0, b0⟩, hb0⟩ := IsLocalization.surj P.primeCompl s0
      dsimp only at hb0
      have ha0_ne : evalAllOnePoly a0 ≠ 0 := by
        have hmul := congr_arg evS hb0
        rw [map_mul, hevS_map, hevS_map, hs0_ev] at hmul
        have hc_pos : 0 < classicalSomosFourNat m := by
          simpa [classicalSomosFour_ofNat] using classicalSomosFour_pos m
        have hb0_ne : evalAllOnePoly b0.1 ≠ 0 :=
          fun h ↦ b0.2 (by simpa [P, RingHom.mem_ker] using h)
        intro ha0
        rw [ha0] at hmul
        exact mul_ne_zero hc_pos.ne' hb0_ne hmul
      have ha0_mem : a0 ∈ P.primeCompl :=
        fun h ↦ ha0_ne (by simpa [P, RingHom.mem_ker] using h)
      let u0 : Sˣ := IsUnit.unit (IsUnit.mul_iff.mp (by
        rw [hb0]
        exact IsLocalization.map_units S ⟨a0, ha0_mem⟩)).1
      let s4 : S := (algebraMap SomosFourPolyRing S (MvPolynomial.X .alpha) * s1 * s3 +
          algebraMap SomosFourPolyRing S (MvPolynomial.X .beta) * s2 ^ 2) * ((u0⁻¹ : Sˣ) : S)
      have hs0_frac_ne : somosFourUniversalNat m ≠ 0 := by
        rw [← hs0_eq]
        exact (map_ne_zero_iff _ (IsFractionRing.injective S _)).mpr u0.ne_zero
      have hmul_S : s0 * s4 =
          algebraMap SomosFourPolyRing S (MvPolynomial.X .alpha) * s1 * s3 +
            algebraMap SomosFourPolyRing S (MvPolynomial.X .beta) * s2 ^ 2 := by
        change (u0 : S) * (_ * ((u0⁻¹ : Sˣ) : S)) = _
        rw [mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      have hmul_frac := congr_arg (algebraMap S (FractionRing SomosFourPolyRing)) hmul_S
      simp only [map_mul, map_add, map_pow, ← IsScalarTower.algebraMap_apply SomosFourPolyRing S
        (FractionRing SomosFourPolyRing), hs0_eq, hs1_eq, hs2_eq, hs3_eq] at hmul_frac
      refine ⟨s4, ?_, ?_⟩
      · rw [somosFourUniversalNat_add_four]
        exact eq_div_of_mul_eq hs0_frac_ne (by rw [mul_comm, hmul_frac])
      · have hs0_ev_ne : evS s0 ≠ 0 := by
          rw [hs0_ev]; simpa [classicalSomosFour_ofNat] using (classicalSomosFour_pos m).ne'
        have hinv_ev : evS ((u0⁻¹ : Sˣ) : S) = (evS s0)⁻¹ := by
          apply mul_left_cancel₀ hs0_ev_ne
          rw [mul_inv_cancel₀ hs0_ev_ne, ← map_mul]
          change evS ((u0 : S) * ((u0⁻¹ : Sˣ) : S)) = 1
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
        simp only [s4, map_mul, map_add, map_pow, hevS_map, evalAllOnePoly_X, one_mul,
          hs1_ev, hs2_ev, hs3_ev, hinv_ev, hs0_ev, classicalSomosFourNat_add_four, div_eq_mul_inv]

/-- Every term of `Somos.somosFourUniversal` is nonzero in `FractionRing SomosFourPolyRing`. -/
theorem somosFourUniversal_ne_zero (n : ℤ) : somosFourUniversal n ≠ 0 := by
  rw [somosFourUniversal_def]
  split_ifs
  · exact somosFourUniversalNat_ne_zero _
  · exact (map_ne_zero_iff somosFourFracRev somosFourFracRev.injective).mpr
      (somosFourUniversalNat_ne_zero _)

private lemma somosFourUniversal_rec_nonneg (n : ℤ) (hn : 0 ≤ n) :
    somosFourUniversal n * somosFourUniversal (n + 4) =
      algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .alpha) *
          somosFourUniversal (n + 1) * somosFourUniversal (n + 3) +
        algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .beta) *
          somosFourUniversal (n + 2) ^ 2 := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
    show (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) by push_cast; ring,
    show (m : ℤ) + 3 = ((m + 3 : ℕ) : ℤ) by push_cast; ring,
    show (m : ℤ) + 4 = ((m + 4 : ℕ) : ℤ) by push_cast; ring]
  simp only [somosFourUniversal_ofNat, somosFourUniversalNat_add_four]
  field_simp [somosFourUniversalNat_ne_zero m]

/-- The universal sequence `Somos.somosFourUniversal` satisfies the autonomous Somos-4 recurrence
over `FractionRing SomosFourPolyRing`. -/
theorem somosFourUniversal_isSomosFour :
    IsSomosFour
      (algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .alpha))
      (algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .beta))
      somosFourUniversal := by
  rw [isSomosFour_iff]
  intro n
  rcases le_or_gt 0 n with hn | hn
  · exact somosFourUniversal_rec_nonneg n hn
  · have hrec := congr_arg somosFourFracRev (somosFourUniversal_rec_nonneg (-1 - n) (by omega))
    simp only [map_mul, map_add, map_pow, somosFourFracRev_algebraMap, somosFourPolyRev_X,
      somosFourParamRev, ← somosFourUniversal_rev] at hrec
    rw [show 3 - (-1 - n) = n + 4 by ring, show 3 - (-1 - n + 1) = n + 3 by ring,
      show 3 - (-1 - n + 2) = n + 2 by ring, show 3 - (-1 - n + 3) = n + 1 by ring,
      show 3 - (-1 - n + 4) = n by ring] at hrec
    linear_combination hrec

end UniversalSequence

/-! ### Laurent property of Somos-4 -/

section LaurentProperty

private noncomputable def evalAlphaZeroLaurent : SomosFourLaurentRing →+* ℤ :=
  IsLocalization.Away.lift somosFourInitMonomial
    (g := MvPolynomial.eval₂Hom (RingHom.id ℤ) fun p ↦ match p with | .alpha => 0 | _ => 1)
    (by simp [somosFourInitMonomial_def])

private lemma evalAlphaZeroLaurent_X (p : SomosFourParam) :
    evalAlphaZeroLaurent (algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X p)) =
      match p with | .alpha => 0 | _ => 1 := by
  rw [evalAlphaZeroLaurent, IsLocalization.Away.lift_eq]; cases p <;> simp

private noncomputable def evalBetaZeroLaurent : SomosFourLaurentRing →+* ℤ :=
  IsLocalization.Away.lift somosFourInitMonomial
    (g := MvPolynomial.eval₂Hom (RingHom.id ℤ) fun p ↦ match p with | .beta => 0 | _ => 1)
    (by simp [somosFourInitMonomial_def])

private lemma evalBetaZeroLaurent_X (p : SomosFourParam) :
    evalBetaZeroLaurent (algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X p)) =
      match p with | .beta => 0 | _ => 1 := by
  rw [evalBetaZeroLaurent, IsLocalization.Away.lift_eq]; cases p <;> simp

private lemma prime_laurent_alpha :
    Prime (algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X .alpha)) := by
  refine (IsLocalization.toLocalizationMap (Submonoid.powers somosFourInitMonomial)
    SomosFourLaurentRing).map_prime (MvPolynomial.prime_X) ?_ ?_
  · exact IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors SomosFourLaurentRing
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero somosFourInitMonomial_ne_zero))
      (mem_nonZeroDivisors_of_ne_zero (poly_X_ne_zero .alpha))
  · intro hu
    have h0 := hu.map evalAlphaZeroLaurent
    change IsUnit (evalAlphaZeroLaurent
      (algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X .alpha))) at h0
    rw [evalAlphaZeroLaurent_X] at h0
    rcases Int.isUnit_iff.mp h0 with h | h <;> norm_num at h

private lemma prime_laurent_beta :
    Prime (algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X .beta)) := by
  refine (IsLocalization.toLocalizationMap (Submonoid.powers somosFourInitMonomial)
    SomosFourLaurentRing).map_prime (MvPolynomial.prime_X) ?_ ?_
  · exact IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors SomosFourLaurentRing
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero somosFourInitMonomial_ne_zero))
      (mem_nonZeroDivisors_of_ne_zero (poly_X_ne_zero .beta))
  · intro hu
    have h0 := hu.map evalBetaZeroLaurent
    change IsUnit (evalBetaZeroLaurent
      (algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X .beta))) at h0
    rw [evalBetaZeroLaurent_X] at h0
    rcases Int.isUnit_iff.mp h0 with h | h <;> norm_num at h

private lemma not_dvd_of_prime_dvd_param {x p u : SomosFourLaurentRing}
    (hx : Prime x) (hp : Prime p) (hpx : p ∣ x) (hpu : p ∣ u)
    (ev : SomosFourLaurentRing →+* ℤ) (hevx : ev x = 0) (hevu : ev u = 1) : False := by
  obtain ⟨c, hc⟩ := hpx
  have hunit : IsUnit c := (hx.irreducible.isUnit_or_isUnit hc).resolve_left hp.not_isUnit
  have hxp : x ∣ p := ⟨↑hunit.unit⁻¹, by rw [hc, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
  obtain ⟨q, hq⟩ := hxp.trans hpu
  have hev := congr_arg ev hq
  rw [map_mul, hevx, zero_mul, hevu] at hev
  exact one_ne_zero hev

private lemma dvd_somosFour_congruence {L : Type*} [CommRing L]
    {α β u0 u1 u2 u3 u4 u5 u6 u7 : L}
    (h0 : u0 * u4 = α * u1 * u3 + β * u2 ^ 2)
    (h1 : u1 * u5 = α * u2 * u4 + β * u3 ^ 2)
    (h2 : u2 * u6 = α * u3 * u5 + β * u4 ^ 2)
    (h3 : u3 * u7 = α * u4 * u6 + β * u5 ^ 2) :
    u4 ∣ u1 ^ 3 * u2 ^ 2 * u3 * (α * u5 * u7 + β * u6 ^ 2) := by
  let q := Ideal.Quotient.mk (Ideal.span {u4})
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  have q4 : q u4 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self u4)
  have q0 : q α * q u1 * q u3 + q β * q u2 ^ 2 = 0 := by
    have := congr_arg q h0
    simp only [map_mul, map_add, map_pow, q4, mul_zero] at this; exact this.symm
  have q1 : q u1 * q u5 = q β * q u3 ^ 2 := by
    have := congr_arg q h1
    simp only [map_mul, map_add, map_pow, q4, mul_zero, zero_add] at this; exact this
  have q2 : q u2 * q u6 = q α * q u3 * q u5 := by
    have := congr_arg q h2
    simp only [map_mul, map_add, map_pow, q4, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero] at this; exact this
  have q3 : q u3 * q u7 = q β * q u5 ^ 2 := by
    have := congr_arg q h3
    simp only [map_mul, map_add, map_pow, q4, mul_zero, zero_mul, zero_add] at this; exact this
  have h12 : q u1 * q u2 * q u6 = q α * q β * q u3 ^ 3 := by
    rw [mul_assoc, q2, show q u1 * (q α * q u3 * q u5) = q α * q u3 * (q u1 * q u5) by ring, q1]
    ring
  have h13 : q u1 ^ 2 * q u3 * q u7 = q β ^ 3 * q u3 ^ 4 := by
    rw [mul_assoc, q3, show q u1 ^ 2 * (q β * q u5 ^ 2) = q β * (q u1 * q u5) ^ 2 by ring, q1]
    ring
  have hmain : q (u1 ^ 3 * u2 ^ 2 * u3 * (α * u5 * u7 + β * u6 ^ 2)) =
      q α * q β ^ 3 * q u3 ^ 6 * (q α * q u1 * q u3 + q β * q u2 ^ 2) := by
    simp only [map_mul, map_add, map_pow]
    linear_combination q α * q u2 ^ 2 * (q1 * (q u1 ^ 2 * q u3 * q u7) +
      q β * q u3 ^ 2 * h13) +
      q β * q u1 * q u3 * (q u1 * q u2 * q u6 + q α * q β * q u3 ^ 3) * h12
  rw [hmain, q0, mul_zero]

private lemma laurent_init_unit (i : Fin 4) :
    IsUnit (algebraMap SomosFourPolyRing SomosFourLaurentRing
      (MvPolynomial.X (somosFourInitVar i))) :=
  IsLocalization.Away.isUnit_of_dvd somosFourInitMonomial (initVar_dvd_initMonomial i)

private lemma laurent_step_eq {a : ℕ} {ua ua1 ua2 ua3 ua4 : SomosFourLaurentRing}
    (e0 : algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing) ua =
      somosFourUniversalNat a)
    (e1 : algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing) ua1 =
      somosFourUniversalNat (a + 1))
    (e2 : algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing) ua2 =
      somosFourUniversalNat (a + 2))
    (e3 : algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing) ua3 =
      somosFourUniversalNat (a + 3))
    (e4 : algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing) ua4 =
      somosFourUniversalNat (a + 4)) :
    ua * ua4 =
      algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X .alpha) * ua1 * ua3 +
        algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X .beta) * ua2 ^ 2 := by
  apply algebraMap_laurent_injective
  simp only [map_mul, map_add, map_pow, ← IsScalarTower.algebraMap_apply SomosFourPolyRing
    SomosFourLaurentRing (FractionRing SomosFourPolyRing), e0, e1, e2, e3, e4,
    somosFourUniversalNat_add_four]
  exact mul_div_cancel₀ _ (somosFourUniversalNat_ne_zero a)

private lemma laurent_nat_property (n : ℕ) :
    ∃ u : SomosFourLaurentRing,
      algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing) u =
        somosFourUniversalNat n ∧
      evalAlphaZeroLaurent u = 1 ∧
      evalBetaZeroLaurent u = 1 ∧
      (∀ j < n, n - j ≤ 3 → ∀ v : SomosFourLaurentRing,
        algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing) v =
          somosFourUniversalNat j →
        IsRelPrime u v) := by
  let αL := algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X .alpha)
  let βL := algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X .beta)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.lt_or_ge n 4 with hn | hn
    · refine ⟨algebraMap SomosFourPolyRing SomosFourLaurentRing
          (MvPolynomial.X (somosFourInitVar ⟨n, hn⟩)), ?_, ?_, ?_, fun j hj _ _ _ ↦ ?_⟩
      · rw [← IsScalarTower.algebraMap_apply SomosFourPolyRing SomosFourLaurentRing
          (FractionRing SomosFourPolyRing)]
        interval_cases n <;> rfl
      · interval_cases n <;> exact evalAlphaZeroLaurent_X _
      · interval_cases n <;> exact evalBetaZeroLaurent_X _
      · exact (laurent_init_unit ⟨n, hn⟩).isRelPrime_left
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      obtain ⟨um, hum_eq, hum_α, hum_β, hum_rel⟩ := ih m (by omega)
      obtain ⟨um1, hum1_eq, hum1_α, hum1_β, hum1_rel⟩ := ih (m + 1) (by omega)
      obtain ⟨um2, hum2_eq, hum2_α, hum2_β, hum2_rel⟩ := ih (m + 2) (by omega)
      obtain ⟨um3, hum3_eq, hum3_α, hum3_β, hum3_rel⟩ := ih (m + 3) (by omega)
      have hdvd : um ∣ αL * um1 * um3 + βL * um2 ^ 2 := by
        rcases Nat.lt_or_ge m 4 with hm | hm
        · have hum_unit : IsUnit um := by
            have hum_id : um = algebraMap SomosFourPolyRing SomosFourLaurentRing
                (MvPolynomial.X (somosFourInitVar ⟨m, hm⟩)) :=
              algebraMap_laurent_injective (by
                rw [hum_eq, ← IsScalarTower.algebraMap_apply SomosFourPolyRing
                  SomosFourLaurentRing (FractionRing SomosFourPolyRing)]
                interval_cases m <;> rfl)
            exact hum_id ▸ laurent_init_unit ⟨m, hm⟩
          exact hum_unit.dvd
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
          obtain ⟨uk, huk_eq, _, _, _⟩ := ih k (by omega)
          obtain ⟨uk1, huk1_eq, _, _, _⟩ := ih (k + 1) (by omega)
          obtain ⟨uk2, huk2_eq, _, _, _⟩ := ih (k + 2) (by omega)
          obtain ⟨uk3, huk3_eq, _, _, _⟩ := ih (k + 3) (by omega)
          have hcong := dvd_somosFour_congruence
            (laurent_step_eq huk_eq huk1_eq huk2_eq huk3_eq hum_eq)
            (laurent_step_eq huk1_eq huk2_eq huk3_eq hum_eq hum1_eq)
            (laurent_step_eq huk2_eq huk3_eq hum_eq hum1_eq hum2_eq)
            (laurent_step_eq huk3_eq hum_eq hum1_eq hum2_eq hum3_eq)
          have hr1 := hum_rel (k + 1) (by omega) (by omega) uk1 huk1_eq
          have hr2 := hum_rel (k + 2) (by omega) (by omega) uk2 huk2_eq
          have hr3 := hum_rel (k + 3) (by omega) (by omega) uk3 huk3_eq
          have hr_prod : IsRelPrime um (uk1 ^ 3 * uk2 ^ 2 * uk3) := by
            rw [pow_succ, pow_two, pow_two]
            exact (((hr1.mul_right hr1).mul_right hr1).mul_right (hr2.mul_right hr2)).mul_right hr3
          exact hr_prod.dvd_of_dvd_mul_left hcong
      obtain ⟨un, hun_rec⟩ := hdvd
      have hun_eq : algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing) un =
          somosFourUniversalNat (m + 4) := by
        apply mul_left_cancel₀ (somosFourUniversalNat_ne_zero m)
        calc
          somosFourUniversalNat m *
              algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing) un
              = algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing) (um * un) := by
                rw [← hum_eq, map_mul]
          _ = algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing)
                (αL * um1 * um3 + βL * um2 ^ 2) := by rw [← hun_rec]
          _ = somosFourUniversalNat m * somosFourUniversalNat (m + 4) := by
                simp only [map_mul, map_add, map_pow, αL, βL, ← IsScalarTower.algebraMap_apply
                  SomosFourPolyRing SomosFourLaurentRing (FractionRing SomosFourPolyRing),
                  hum1_eq, hum2_eq, hum3_eq, somosFourUniversalNat_add_four]
                exact (mul_div_cancel₀ _ (somosFourUniversalNat_ne_zero m)).symm
      have hun_α : evalAlphaZeroLaurent un = 1 := by
        have h := congr_arg evalAlphaZeroLaurent hun_rec
        simp only [map_mul, map_add, map_pow, hum_α, αL, βL, evalAlphaZeroLaurent_X,
          hum2_α, zero_mul, one_pow, mul_one, zero_add, one_mul] at h
        exact h.symm
      have hun_β : evalBetaZeroLaurent un = 1 := by
        have h := congr_arg evalBetaZeroLaurent hun_rec
        simp only [map_mul, map_add, map_pow, hum_β, αL, βL, evalBetaZeroLaurent_X,
          hum1_β, hum3_β, one_mul, zero_mul, add_zero] at h
        exact h.symm
      refine ⟨un, hun_eq, hun_α, hun_β, fun j hj hdiff v hv_eq => ?_⟩
      have hun_ne : un ≠ 0 := fun h0 ↦
        somosFourUniversalNat_ne_zero (m + 4) (by rw [← hun_eq, h0, map_zero])
      rw [UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hun_ne]
      intro p hpu hpv hp_prime
      have hp_not_α : ¬ p ∣ αL := fun hpa ↦
        not_dvd_of_prime_dvd_param prime_laurent_alpha hp_prime hpa hpu
          evalAlphaZeroLaurent (evalAlphaZeroLaurent_X .alpha) hun_α
      have hp_not_β : ¬ p ∣ βL := fun hpb ↦
        not_dvd_of_prime_dvd_param prime_laurent_beta hp_prime hpb hpu
          evalBetaZeroLaurent (evalBetaZeroLaurent_X .beta) hun_β
      have hpm : p ∣ αL * um1 * um3 + βL * um2 ^ 2 := by
        rw [hun_rec]; exact dvd_mul_of_dvd_right hpu um
      have hj_cases : j = m + 3 ∨ j = m + 2 ∨ j = m + 1 := by omega
      rcases hj_cases with rfl | rfl | rfl
      · rw [algebraMap_laurent_injective (hv_eq.trans hum3_eq.symm)] at hpv
        have hp_u2 : p ∣ um2 := (hp_prime.dvd_or_dvd
          ((dvd_add_right (dvd_mul_of_dvd_right hpv (αL * um1))).mp hpm)).elim
          (fun h ↦ (hp_not_β h).elim) hp_prime.dvd_of_dvd_pow
        exact hp_prime.not_isUnit (hum3_rel (m + 2) (by omega) (by omega) um2 hum2_eq hpv hp_u2)
      · rw [algebraMap_laurent_injective (hv_eq.trans hum2_eq.symm)] at hpv
        rcases hp_prime.dvd_or_dvd
            ((dvd_add_left (dvd_mul_of_dvd_right (hpv.pow (by norm_num)) βL)).mp hpm) with
          hp_αu1 | hp_u3
        · rcases hp_prime.dvd_or_dvd hp_αu1 with h | hp_u1
          · exact hp_not_α h
          · exact hp_prime.not_isUnit (hum2_rel (m + 1) (by omega) (by omega) um1 hum1_eq hpv hp_u1)
        · exact hp_prime.not_isUnit (hum3_rel (m + 2) (by omega) (by omega) um2 hum2_eq hp_u3 hpv)
      · rw [algebraMap_laurent_injective (hv_eq.trans hum1_eq.symm)] at hpv
        have hp_u2 : p ∣ um2 := (hp_prime.dvd_or_dvd
          ((dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpv αL) um3)).mp hpm)).elim
          (fun h ↦ (hp_not_β h).elim) hp_prime.dvd_of_dvd_pow
        exact hp_prime.not_isUnit (hum2_rel (m + 1) (by omega) (by omega) um1 hum1_eq hp_u2 hpv)

/-- **Laurent property of the autonomous Somos-4 recurrence**: every term
`Somos.somosFourUniversal n` (`n : ℤ`) lies in the image of `Somos.SomosFourLaurentRing`
inside `FractionRing SomosFourPolyRing`. -/
theorem somosFourUniversal_mem_laurent (n : ℤ) :
    ∃ l : SomosFourLaurentRing,
      algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing) l =
        somosFourUniversal n := by
  rw [somosFourUniversal_def]
  split_ifs
  · obtain ⟨u, hu, -, -, -⟩ := laurent_nat_property n.toNat
    exact ⟨u, hu⟩
  · obtain ⟨u, hu, -, -, -⟩ := laurent_nat_property (3 - n).toNat
    exact ⟨somosFourLaurentRev u, by rw [← somosFourFracRev_algebraMap_laurent, hu]⟩

/-- Canonical element of `Somos.SomosFourLaurentRing` representing `Somos.somosFourUniversal n`. -/
noncomputable def somosFourLaurent (n : ℤ) : SomosFourLaurentRing :=
  Classical.choose (somosFourUniversal_mem_laurent n)

/-- Defining specification of `Somos.somosFourLaurent`: its image in
`FractionRing SomosFourPolyRing` equals `Somos.somosFourUniversal n`. -/
@[simp]
theorem somosFourLaurent_spec (n : ℤ) :
    algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing) (somosFourLaurent n) =
      somosFourUniversal n :=
  Classical.choose_spec (somosFourUniversal_mem_laurent n)

/-- Uniqueness characterization of `Somos.somosFourLaurent n` from its image in
`FractionRing SomosFourPolyRing`. -/
theorem somosFourLaurent_eq_of_algebraMap {n : ℤ} {l : SomosFourLaurentRing}
    (hl : algebraMap SomosFourLaurentRing (FractionRing SomosFourPolyRing) l =
      somosFourUniversal n) :
    l = somosFourLaurent n :=
  algebraMap_laurent_injective (hl.trans (somosFourLaurent_spec n).symm)

@[simp] theorem somosFourLaurent_zero :
    somosFourLaurent 0 = algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X .t0) :=
  (somosFourLaurent_eq_of_algebraMap
    (by rw [← IsScalarTower.algebraMap_apply]; exact somosFourUniversal_zero.symm)).symm

@[simp] theorem somosFourLaurent_one :
    somosFourLaurent 1 = algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X .t1) :=
  (somosFourLaurent_eq_of_algebraMap
    (by rw [← IsScalarTower.algebraMap_apply]; exact somosFourUniversal_one.symm)).symm

@[simp] theorem somosFourLaurent_two :
    somosFourLaurent 2 = algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X .t2) :=
  (somosFourLaurent_eq_of_algebraMap
    (by rw [← IsScalarTower.algebraMap_apply]; exact somosFourUniversal_two.symm)).symm

@[simp] theorem somosFourLaurent_three :
    somosFourLaurent 3 = algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X .t3) :=
  (somosFourLaurent_eq_of_algebraMap
    (by rw [← IsScalarTower.algebraMap_apply]; exact somosFourUniversal_three.symm)).symm

/-- `Somos.somosFourLaurent` satisfies the autonomous Somos-4 recurrence in
`Somos.SomosFourLaurentRing`. -/
theorem somosFourLaurent_isSomosFour :
    IsSomosFour
      (algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X .alpha))
      (algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X .beta))
      somosFourLaurent := by
  rw [isSomosFour_iff]
  intro n
  apply algebraMap_laurent_injective
  simp only [map_mul, map_add, map_pow, ← IsScalarTower.algebraMap_apply SomosFourPolyRing
    SomosFourLaurentRing (FractionRing SomosFourPolyRing), somosFourLaurent_spec]
  exact (isSomosFour_iff _ _ _).mp somosFourUniversal_isSomosFour n

/-- Every term `Somos.somosFourUniversal n` lies in `Somos.somosFourLaurentSubalgebra`. -/
theorem somosFourUniversal_mem_adjoin (n : ℤ) :
    somosFourUniversal n ∈ somosFourLaurentSubalgebra :=
  (mem_somosFourLaurentSubalgebra_iff (somosFourUniversal n)).mpr (somosFourUniversal_mem_laurent n)

/-- Every term `Somos.somosFourUniversal n` lies in
`ℤ[α, β][t₀±¹, t₁±¹, t₂±¹, t₃±¹]`. -/
theorem somosFourUniversal_mem_adjoin_coeff (n : ℤ) :
    somosFourUniversal n ∈
      Algebra.adjoin (MvPolynomial (Fin 2) ℤ)
        (Set.range (fun i : Fin 4 ↦
            algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing)
              (MvPolynomial.X (somosFourInitVar i))) ∪
          Set.range (fun i : Fin 4 ↦
            (algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing)
              (MvPolynomial.X (somosFourInitVar i)))⁻¹)) :=
  (mem_somosFourLaurentSubalgebra_iff_mem_adjoin (somosFourUniversal n)).mp
    (somosFourUniversal_mem_adjoin n)

/-- Specialization ring homomorphism from `Somos.SomosFourLaurentRing` to any commutative ring `R`
sending `(α, β, t₀, t₁, t₂, t₃)` to `(α, β, t₀, t₁, t₂, t₃)` whenever `t₀, t₁, t₂, t₃` are units
in `R`. -/
noncomputable def somosFourLaurentEval {R : Type*} [CommRing R] (α β : R) {t₀ t₁ t₂ t₃ : R}
    (h0 : IsUnit t₀) (h1 : IsUnit t₁) (h2 : IsUnit t₂) (h3 : IsUnit t₃) :
    SomosFourLaurentRing →+* R :=
  IsLocalization.Away.lift somosFourInitMonomial
    (g := MvPolynomial.eval₂Hom (Int.castRingHom R) fun p ↦
      match p with
      | .alpha => α | .beta => β | .t0 => t₀ | .t1 => t₁ | .t2 => t₂ | .t3 => t₃)
    (by
      simp only [somosFourInitMonomial_def, map_mul, MvPolynomial.eval₂Hom_X']
      exact ((h0.mul h1).mul h2).mul h3)

@[simp]
theorem somosFourLaurentEval_X {R : Type*} [CommRing R] (α β : R) {t₀ t₁ t₂ t₃ : R}
    (h0 : IsUnit t₀) (h1 : IsUnit t₁) (h2 : IsUnit t₂) (h3 : IsUnit t₃)
    (p : SomosFourParam) :
    somosFourLaurentEval α β h0 h1 h2 h3
      (algebraMap SomosFourPolyRing SomosFourLaurentRing (MvPolynomial.X p)) =
      match p with
      | .alpha => α | .beta => β | .t0 => t₀ | .t1 => t₁ | .t2 => t₂ | .t3 => t₃ := by
  simp [somosFourLaurentEval]

/-- Universal specialization theorem: for any commutative ring `R`, parameters `α β : R`, and
invertible initial values `t₀, t₁, t₂, t₃ : R`, evaluating the universal Laurent polynomials
`Somos.somosFourLaurent` via `Somos.somosFourLaurentEval` produces a canonical bi-infinite
Somos-4 sequence `t : ℤ → R` with those initial values. -/
theorem somosFourUniversal_eval_unit {R : Type*} [CommRing R] (α β : R) {t₀ t₁ t₂ t₃ : R}
    (h0 : IsUnit t₀) (h1 : IsUnit t₁) (h2 : IsUnit t₂) (h3 : IsUnit t₃) :
    let t : ℤ → R := fun n ↦ somosFourLaurentEval α β h0 h1 h2 h3 (somosFourLaurent n)
    t 0 = t₀ ∧ t 1 = t₁ ∧ t 2 = t₂ ∧ t 3 = t₃ ∧ IsSomosFour α β t := by
  refine ⟨by simp, by simp, by simp, by simp, ?_⟩
  rw [isSomosFour_iff]
  intro n
  have hrec := congr_arg (somosFourLaurentEval α β h0 h1 h2 h3)
    ((isSomosFour_iff _ _ _).mp somosFourLaurent_isSomosFour n)
  simpa [map_mul, map_add, map_pow] using hrec

/-- Any everywhere nonzero Somos-4 sequence `t : ℤ → R` over an integral domain `R` with
invertible initial values `(t 0, t 1, t 2, t 3)` coincides everywhere with the specialization of
`Somos.somosFourLaurent`. -/
theorem somosFourUniversal_eval_eq_of_domain {R : Type*} [CommRing R] [IsDomain R] {α β : R}
    {t : ℤ → R} (ht : IsSomosFour α β t) (ht_ne : ∀ n : ℤ, t n ≠ 0)
    (h0 : IsUnit (t 0)) (h1 : IsUnit (t 1)) (h2 : IsUnit (t 2)) (h3 : IsUnit (t 3)) (n : ℤ) :
    t n = somosFourLaurentEval α β h0 h1 h2 h3 (somosFourLaurent n) := by
  obtain ⟨e0, e1, e2, e3, hrec⟩ := somosFourUniversal_eval_unit α β h0 h1 h2 h3
  exact congr_fun (isSomosFour_eq_of_four ht hrec ht_ne e0.symm e1.symm e2.symm e3.symm) n

/-- Every term of the classical Somos-4 sequence `(1, 1, 1, 1)` is an integer. -/
theorem classicalSomosFour_mem_range_intCast (n : ℤ) :
    classicalSomosFour n ∈ Set.range (Int.cast : ℤ → ℚ) := by
  obtain ⟨h0, h1, h2, h3, hrec⟩ :=
    somosFourUniversal_eval_unit (1 : ℤ) 1 isUnit_one isUnit_one isUnit_one isUnit_one
  let t : ℤ → ℤ := fun k ↦ somosFourLaurentEval (1 : ℤ) 1
    isUnit_one isUnit_one isUnit_one isUnit_one (somosFourLaurent k)
  let tQ : ℤ → ℚ := fun k ↦ (t k : ℚ)
  have htQ_rec : IsSomosFour (1 : ℚ) 1 tQ := by
    rw [isSomosFour_iff]
    intro k
    have hk := congr_arg (Int.cast : ℤ → ℚ) ((isSomosFour_iff _ _ _).mp hrec k)
    simpa [tQ, t] using hk
  have hc_vals := classicalSomosFour_values
  have heq : classicalSomosFour = tQ :=
    isSomosFour_eq_of_four isSomosFour_classicalSomosFour htQ_rec classicalSomosFour_ne_zero
      (by simp [tQ, t, hc_vals.1]) (by simp [tQ, t, hc_vals.2.1])
      (by simp [tQ, t, hc_vals.2.2.1]) (by simp [tQ, t, hc_vals.2.2.2.1])
  exact ⟨t n, by simp [heq, tQ]⟩

end LaurentProperty

/-! ### Positive-real specialization and open-box polynomial vanishing -/

section RealSpecialization

/-- Forward `ℕ`-indexed Somos-4 sequence over `ℝ` with parameters `(α, β)` and initial data
`(t₀, t₁, t₂, t₃)`. -/
noncomputable def somosFourRealNat (α β t₀ t₁ t₂ t₃ : ℝ) : ℕ → ℝ
  | 0 => t₀
  | 1 => t₁
  | 2 => t₂
  | 3 => t₃
  | n + 4 =>
    (α * somosFourRealNat α β t₀ t₁ t₂ t₃ (n + 1) * somosFourRealNat α β t₀ t₁ t₂ t₃ (n + 3) +
        β * somosFourRealNat α β t₀ t₁ t₂ t₃ (n + 2) ^ 2) /
      somosFourRealNat α β t₀ t₁ t₂ t₃ n

@[simp] theorem somosFourRealNat_zero (α β t₀ t₁ t₂ t₃ : ℝ) :
    somosFourRealNat α β t₀ t₁ t₂ t₃ 0 = t₀ := rfl
@[simp] theorem somosFourRealNat_one (α β t₀ t₁ t₂ t₃ : ℝ) :
    somosFourRealNat α β t₀ t₁ t₂ t₃ 1 = t₁ := rfl
@[simp] theorem somosFourRealNat_two (α β t₀ t₁ t₂ t₃ : ℝ) :
    somosFourRealNat α β t₀ t₁ t₂ t₃ 2 = t₂ := rfl
@[simp] theorem somosFourRealNat_three (α β t₀ t₁ t₂ t₃ : ℝ) :
    somosFourRealNat α β t₀ t₁ t₂ t₃ 3 = t₃ := rfl

/-- Recurrence equation for `Somos.somosFourRealNat` at `n + 4`. -/
theorem somosFourRealNat_add_four (α β t₀ t₁ t₂ t₃ : ℝ) (n : ℕ) :
    somosFourRealNat α β t₀ t₁ t₂ t₃ (n + 4) =
      (α * somosFourRealNat α β t₀ t₁ t₂ t₃ (n + 1) * somosFourRealNat α β t₀ t₁ t₂ t₃ (n + 3) +
          β * somosFourRealNat α β t₀ t₁ t₂ t₃ (n + 2) ^ 2) /
        somosFourRealNat α β t₀ t₁ t₂ t₃ n :=
  rfl

private lemma somosFourRealNat_pos {α β t₀ t₁ t₂ t₃ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (h0 : 0 < t₀) (h1 : 0 < t₁) (h2 : 0 < t₂) (h3 : 0 < t₃)
    (n : ℕ) : 0 < somosFourRealNat α β t₀ t₁ t₂ t₃ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.lt_or_ge n 4 with hn | hn
    · interval_cases n <;> simp [h0, h1, h2, h3]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [somosFourRealNat_add_four]
      have hm0 := ih m (by omega)
      have hm1 := ih (m + 1) (by omega)
      have hm2 := ih (m + 2) (by omega)
      have hm3 := ih (m + 3) (by omega)
      positivity

/-- Bi-infinite positive-real Somos-4 sequence with parameters `(b ^ 2, β)` and initial values
`(t₀, t₁, t₂, t₃)`. -/
noncomputable def somosFourRealPos (b β t₀ t₁ t₂ t₃ : ℝ) (n : ℤ) : ℝ :=
  if 0 ≤ n then somosFourRealNat (b ^ 2) β t₀ t₁ t₂ t₃ n.toNat
  else somosFourRealNat (b ^ 2) β t₃ t₂ t₁ t₀ (3 - n).toNat

/-- Definitional formula for `Somos.somosFourRealPos`. -/
theorem somosFourRealPos_def (b β t₀ t₁ t₂ t₃ : ℝ) (n : ℤ) :
    somosFourRealPos b β t₀ t₁ t₂ t₃ n =
      if 0 ≤ n then somosFourRealNat (b ^ 2) β t₀ t₁ t₂ t₃ n.toNat
      else somosFourRealNat (b ^ 2) β t₃ t₂ t₁ t₀ (3 - n).toNat :=
  rfl

@[simp] theorem somosFourRealPos_ofNat (b β t₀ t₁ t₂ t₃ : ℝ) (n : ℕ) :
    somosFourRealPos b β t₀ t₁ t₂ t₃ n = somosFourRealNat (b ^ 2) β t₀ t₁ t₂ t₃ n := by
  simp [somosFourRealPos_def]

@[simp] theorem somosFourRealPos_zero (b β t₀ t₁ t₂ t₃ : ℝ) :
    somosFourRealPos b β t₀ t₁ t₂ t₃ 0 = t₀ := rfl
@[simp] theorem somosFourRealPos_one (b β t₀ t₁ t₂ t₃ : ℝ) :
    somosFourRealPos b β t₀ t₁ t₂ t₃ 1 = t₁ := rfl
@[simp] theorem somosFourRealPos_two (b β t₀ t₁ t₂ t₃ : ℝ) :
    somosFourRealPos b β t₀ t₁ t₂ t₃ 2 = t₂ := rfl
@[simp] theorem somosFourRealPos_three (b β t₀ t₁ t₂ t₃ : ℝ) :
    somosFourRealPos b β t₀ t₁ t₂ t₃ 3 = t₃ := rfl

/-- Every term of `Somos.somosFourRealPos` is strictly positive whenever all six arguments are
strictly positive. -/
theorem somosFourRealPos_pos {b β t₀ t₁ t₂ t₃ : ℝ}
    (hb : 0 < b) (hβ : 0 < β) (h0 : 0 < t₀) (h1 : 0 < t₁) (h2 : 0 < t₂) (h3 : 0 < t₃)
    (n : ℤ) : 0 < somosFourRealPos b β t₀ t₁ t₂ t₃ n := by
  rw [somosFourRealPos_def]
  split_ifs
  · exact somosFourRealNat_pos (sq_pos_of_pos hb) hβ h0 h1 h2 h3 _
  · exact somosFourRealNat_pos (sq_pos_of_pos hb) hβ h3 h2 h1 h0 _

private lemma somosFourRealPos_rec_nonneg {α β t₀ t₁ t₂ t₃ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (h0 : 0 < t₀) (h1 : 0 < t₁) (h2 : 0 < t₂) (h3 : 0 < t₃)
    (m : ℕ) :
    somosFourRealNat α β t₀ t₁ t₂ t₃ m * somosFourRealNat α β t₀ t₁ t₂ t₃ (m + 4) =
      α * somosFourRealNat α β t₀ t₁ t₂ t₃ (m + 1) * somosFourRealNat α β t₀ t₁ t₂ t₃ (m + 3) +
        β * somosFourRealNat α β t₀ t₁ t₂ t₃ (m + 2) ^ 2 := by
  rw [somosFourRealNat_add_four]
  field_simp [(somosFourRealNat_pos hα hβ h0 h1 h2 h3 m).ne']

/-- For strictly positive parameters `(b, β, t₀, t₁, t₂, t₃)`, `Somos.somosFourRealPos` satisfies
the autonomous Somos-4 recurrence `IsSomosFour (b ^ 2) β`. -/
theorem somosFourRealPos_isSomosFour {b β t₀ t₁ t₂ t₃ : ℝ}
    (hb : 0 < b) (hβ : 0 < β) (h0 : 0 < t₀) (h1 : 0 < t₁) (h2 : 0 < t₂) (h3 : 0 < t₃) :
    IsSomosFour (b ^ 2) β (somosFourRealPos b β t₀ t₁ t₂ t₃) := by
  rw [isSomosFour_iff]
  intro n
  have hα : 0 < b ^ 2 := sq_pos_of_pos hb
  have hrev_symm : ∀ k : ℤ,
      somosFourRealPos b β t₀ t₁ t₂ t₃ k = somosFourRealPos b β t₃ t₂ t₁ t₀ (3 - k) := by
    intro k
    rw [somosFourRealPos_def, somosFourRealPos_def]
    split_ifs with hk1 hk2 hk2
    · have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk with rfl | rfl | rfl | rfl <;> simp
    · congr 1; omega
    · rfl
    · omega
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      show (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) by push_cast; ring,
      show (m : ℤ) + 3 = ((m + 3 : ℕ) : ℤ) by push_cast; ring,
      show (m : ℤ) + 4 = ((m + 4 : ℕ) : ℤ) by push_cast; ring]
    simp only [somosFourRealPos_ofNat]
    exact somosFourRealPos_rec_nonneg hα hβ h0 h1 h2 h3 m
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -1 - n by omega)
    have hrec := somosFourRealPos_rec_nonneg hα hβ h3 h2 h1 h0 m
    have hidx : ∀ a : ℕ, ∀ k : ℤ, 3 - k = a →
        somosFourRealPos b β t₀ t₁ t₂ t₃ k = somosFourRealNat (b ^ 2) β t₃ t₂ t₁ t₀ a := by
      intro a k hk; rw [hrev_symm, hk, somosFourRealPos_ofNat]
    rw [hidx m (n + 4) (by omega), hidx (m + 1) (n + 3) (by push_cast; omega),
      hidx (m + 2) (n + 2) (by push_cast; omega), hidx (m + 3) (n + 1) (by push_cast; omega),
      hidx (m + 4) n (by push_cast; omega)]
    linear_combination hrec

/-- Specialization of the universal Laurent sequence `Somos.somosFourLaurent` at positive real
numbers `(b ^ 2, β, t₀, t₁, t₂, t₃)` agrees everywhere with `Somos.somosFourRealPos`. -/
theorem somosFourUniversal_eval_realPos {b β t₀ t₁ t₂ t₃ : ℝ}
    (hb : 0 < b) (hβ : 0 < β) (h0 : 0 < t₀) (h1 : 0 < t₁) (h2 : 0 < t₂) (h3 : 0 < t₃)
    (n : ℤ) :
    somosFourLaurentEval (b ^ 2) β h0.ne'.isUnit h1.ne'.isUnit h2.ne'.isUnit h3.ne'.isUnit
        (somosFourLaurent n) =
      somosFourRealPos b β t₀ t₁ t₂ t₃ n := by
  exact (somosFourUniversal_eval_eq_of_domain (somosFourRealPos_isSomosFour hb hβ h0 h1 h2 h3)
    (fun k ↦ (somosFourRealPos_pos hb hβ h0 h1 h2 h3 k).ne')
    h0.ne'.isUnit h1.ne'.isUnit h2.ne'.isUnit h3.ne'.isUnit n).symm

private lemma aeval_finSuccEquiv {m : ℕ} {R : Type*} [CommRing R] (y : R) (w : Fin m → R)
    (P : MvPolynomial (Fin (m + 1)) ℤ) :
    MvPolynomial.aeval (Fin.cons y w) P =
      Polynomial.eval y
        (Polynomial.map (MvPolynomial.aeval w : MvPolynomial (Fin m) ℤ →ₐ[ℤ] R).toRingHom
          (MvPolynomial.finSuccEquiv ℤ m P)) := by
  let φ : Polynomial (MvPolynomial (Fin m) ℤ) →ₐ[ℤ] Polynomial R :=
    { Polynomial.mapRingHom (MvPolynomial.aeval w : MvPolynomial (Fin m) ℤ →ₐ[ℤ] R).toRingHom with
      commutes' := fun r ↦ by
        change Polynomial.map _ (Polynomial.C (MvPolynomial.C r)) = Polynomial.C ((r : ℤ) : R)
        simp }
  let evY : Polynomial R →ₐ[ℤ] R :=
    (Polynomial.aeval y).restrictScalars ℤ
  change MvPolynomial.aeval (Fin.cons y w) P =
    (evY.comp (φ.comp (MvPolynomial.finSuccEquiv ℤ m).toAlgHom)) P
  refine congr_fun (congr_arg DFunLike.coe ?_) P
  apply MvPolynomial.algHom_ext
  rw [Fin.forall_iff_succ]
  simp only [MvPolynomial.aeval_X, Fin.cons_zero, AlgHom.coe_comp,
    AlgHom.coe_restrictScalars', Polynomial.coe_aeval_eq_eval, AlgHom.coe_mk,
    Polynomial.coe_mapRingHom, AlgEquiv.coe_toAlgHom, Function.comp_apply,
    MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval_X, Fin.cons_succ,
    MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.eval_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ, evY]
  exact ⟨trivial, fun _ ↦ trivial⟩

/-- Open-box polynomial vanishing lemma over any characteristic-zero integral domain: if a
multivariate integer polynomial `P` in `m` variables vanishes on `S ^ m` for an infinite set `S`,
then `P = 0`. -/
theorem mvPolynomial_eq_zero_of_eval_on_box_of_charZero {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {m : ℕ} {S : Set R} (hS : S.Infinite) (P : MvPolynomial (Fin m) ℤ)
    (hP : ∀ v : Fin m → R, (∀ i, v i ∈ S) → MvPolynomial.aeval v P = 0) :
    P = 0 := by
  classical
  induction m with
  | zero =>
    have h0 := hP Fin.elim0 fun i ↦ Fin.elim0 i
    let c := MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0) P
    have hc : P = MvPolynomial.C c :=
      (MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)).injective (by simp [c])
    rw [hc, MvPolynomial.aeval_C, eq_intCast, Int.cast_eq_zero] at h0
    rw [hc, h0, map_zero]
  | succ m ih =>
    let Q := MvPolynomial.finSuccEquiv ℤ m P
    suffices hQ : Q = 0 from (MvPolynomial.finSuccEquiv ℤ m).injective (by simpa [Q] using hQ)
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    rw [Polynomial.coeff_zero]
    apply ih (Q.coeff k)
    intro w hw
    let qw : Polynomial R :=
      Q.map (MvPolynomial.aeval w : MvPolynomial (Fin m) ℤ →ₐ[ℤ] R).toRingHom
    have hqw_zero : qw = 0 := by
      by_contra hne
      have hsub : S ⊆ (qw.roots.toFinset : Set R) := by
        intro y hy
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
        have hev := hP (Fin.cons y w) (Fin.cases hy hw)
        rwa [aeval_finSuccEquiv] at hev
      exact hS (qw.roots.toFinset.finite_toSet.subset hsub)
    simpa [qw, Polynomial.coeff_map] using congr_arg (fun f : Polynomial R ↦ f.coeff k) hqw_zero

/-- Open-box polynomial vanishing lemma over `ℝ`: if `P : MvPolynomial (Fin m) ℤ` vanishes on
`S ^ m` for an infinite set `S : Set ℝ`, then `P = 0`. -/
theorem mvPolynomial_eq_zero_of_eval_on_box {m : ℕ} {S : Set ℝ} (hS : S.Infinite)
    (P : MvPolynomial (Fin m) ℤ)
    (hP : ∀ v : Fin m → ℝ, (∀ i, v i ∈ S) → MvPolynomial.aeval v P = 0) :
    P = 0 :=
  mvPolynomial_eq_zero_of_eval_on_box_of_charZero hS P hP

/-- Open-box polynomial vanishing lemma for `Somos.SomosFourPolyRing`. -/
theorem somosFourPoly_eq_zero_of_eval_on_box {S : Set ℝ} (hS : S.Infinite)
    (P : SomosFourPolyRing)
    (hP : ∀ v : SomosFourParam → ℝ, (∀ p, v p ∈ S) → MvPolynomial.aeval v P = 0) :
    P = 0 := by
  let P' : MvPolynomial (Fin 6) ℤ := MvPolynomial.rename somosFourParamEquivFin P
  have hP' : P' = 0 := mvPolynomial_eq_zero_of_eval_on_box hS P' fun w hw ↦ by
    simpa [P', MvPolynomial.aeval_rename] using hP (w ∘ somosFourParamEquivFin) fun p ↦ hw _
  have hP'' : MvPolynomial.rename somosFourParamEquivFin.symm P' = 0 := by rw [hP', map_zero]
  simpa [P', MvPolynomial.rename_rename] using hP''

end RealSpecialization

/-! ### Non-vacuity and sharpness witnesses -/

section Witness

/-- Explicit formula for `Somos.somosFourUniversal 4` in `FractionRing SomosFourPolyRing`. -/
theorem somosFourUniversal_four :
    let toF := algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing)
    somosFourUniversal 4 =
      (toF (MvPolynomial.X .alpha) * toF (MvPolynomial.X .t1) * toF (MvPolynomial.X .t3) +
        toF (MvPolynomial.X .beta) * toF (MvPolynomial.X .t2) ^ 2) /
        toF (MvPolynomial.X .t0) := by
  change somosFourUniversal ((4 : ℕ) : ℤ) = _
  rw [somosFourUniversal_ofNat, somosFourUniversalNat_add_four]
  rfl

/-- Explicit fraction and Laurent-polynomial formula for `Somos.somosFourUniversal 5`. -/
theorem somosFourUniversal_five :
    let toF := algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing)
    let α := toF (MvPolynomial.X .alpha)
    let β := toF (MvPolynomial.X .beta)
    let t0 := toF (MvPolynomial.X .t0)
    let t1 := toF (MvPolynomial.X .t1)
    let t2 := toF (MvPolynomial.X .t2)
    let t3 := toF (MvPolynomial.X .t3)
    somosFourUniversal 5 =
      (α ^ 2 * t1 * t2 * t3 + α * β * t2 ^ 3 + β * t0 * t3 ^ 2) / (t0 * t1) ∧
      somosFourUniversal 5 =
        α ^ 2 * t2 * t3 * t0⁻¹ + α * β * t2 ^ 3 * t0⁻¹ * t1⁻¹ + β * t3 ^ 2 * t1⁻¹ := by
  have h0 :
      algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .t0) ≠ 0 :=
    frac_map_ne_zero (poly_X_ne_zero .t0)
  have h1 :
      algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .t1) ≠ 0 :=
    frac_map_ne_zero (poly_X_ne_zero .t1)
  have h5 : somosFourUniversal 5 =
      (algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .alpha) *
          somosFourUniversal 2 * somosFourUniversal 4 +
        algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .beta) *
          somosFourUniversal 3 ^ 2) /
        somosFourUniversal 1 := by
    change somosFourUniversal ((5 : ℕ) : ℤ) = _
    rw [somosFourUniversal_ofNat, somosFourUniversalNat_add_four, ← somosFourUniversal_ofNat 1,
      ← somosFourUniversal_ofNat 2, ← somosFourUniversal_ofNat 3, ← somosFourUniversal_ofNat 4]
    rfl
  rw [h5, somosFourUniversal_four, somosFourUniversal_one, somosFourUniversal_two,
    somosFourUniversal_three]
  constructor
  · field_simp [h0, h1]
  · field_simp [h0, h1]

/-- Negative witness: `Somos.somosFourUniversal 4` is genuinely a Laurent polynomial and does not
belong to `Somos.SomosFourPolyRing`. -/
theorem somosFourUniversal_four_not_mem_poly :
    somosFourUniversal 4 ∉
      Set.range (algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing)) := by
  rintro ⟨p, hp⟩
  have h4 := somosFourUniversal_four
  rw [← hp] at h4
  have h0_ne := frac_map_ne_zero (poly_X_ne_zero .t0)
  have hmul :
      algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing) (MvPolynomial.X .t0 * p) =
        algebraMap SomosFourPolyRing (FractionRing SomosFourPolyRing)
          (MvPolynomial.X .alpha * MvPolynomial.X .t1 * MvPolynomial.X .t3 +
            MvPolynomial.X .beta * MvPolynomial.X .t2 ^ 2) := by
    simp only [map_mul, map_add, map_pow, h4, mul_div_cancel₀ _ h0_ne]
  have hpoly : MvPolynomial.X .t0 * p =
      MvPolynomial.X .alpha * MvPolynomial.X .t1 * MvPolynomial.X .t3 +
        MvPolynomial.X .beta * MvPolynomial.X .t2 ^ 2 :=
    IsFractionRing.injective SomosFourPolyRing (FractionRing SomosFourPolyRing) hmul
  let ev0 : SomosFourPolyRing →+* ℤ :=
    MvPolynomial.eval₂Hom (RingHom.id ℤ) fun q ↦ match q with | .t0 => 0 | _ => 1
  have hev := congr_arg ev0 hpoly
  simp [ev0] at hev

/-- Integrality witness for `Somos.classicalSomosFour` at `n = 7`: `classicalSomosFour 7 = 23`. -/
theorem classicalSomosFour_seven : classicalSomosFour 7 = 23 := by
  obtain ⟨-, -, -, h3, h4, h5, h6⟩ := classicalSomosFour_values
  change classicalSomosFour ((7 : ℕ) : ℤ) = 23
  rw [classicalSomosFour_ofNat, classicalSomosFourNat_add_four]
  simp only [← classicalSomosFour_ofNat, Nat.cast_add, Nat.cast_ofNat]
  norm_num [h3, h4, h5, h6]

end Witness

end Papers.arxiv_2307_05866
