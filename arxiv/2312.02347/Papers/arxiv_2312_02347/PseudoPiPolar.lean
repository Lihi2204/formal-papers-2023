module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Cui, Peter Danchev, Yuedi Zeng, "Some
   New Results on Pseudo n-Strong Drazin Inverses in Rings", arXiv:2312.02347,
   https://arxiv.org/abs/2312.02347, DOI: https://doi.org/10.1142/s0219498826502725. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Artinian.PeriodicRing
public import PaperLib.RingTheory.Jacobson.DeltaRadical.Matrix
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Papers.arxiv_2312_02347.PseudoPolarBridge
import PaperLib.RingTheory.LocalRing.Noncommutative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Int.Basic
import TauCeti.RingTheory.Idempotents.Corner.Jacobson
import TauCeti.RingTheory.Idempotents.Matrix
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.MulOpposite

/-!
# Pseudo $\pi$-Polar Rings, Special Local Rings, and Matrix Permanence

This module formalizes Section 4 of Jian Cui, Peter Danchev, and Yuedi Zeng's *Some New Results
on Pseudo $n$-Strong Drazin Inverses in Rings* (`arXiv:2312.02347v1`, *J. Algebra Appl.*, 2025),
strictly inside `namespace Papers.arxiv_2312_02347` and proved under standard Lean axioms.

A ring $R$ is *pseudo $\pi$-polar* (`IsPseudoPiPolarRing R` from `Defs.lean`) if every element
$a \in R$ is $pns$-Drazin invertible for some $n \ge 1$ depending on $a$. Every pseudo $\pi$-polar
ring is pseudo-polar and hence strongly clean, satisfies $\sqrt{J(R)} = R^{\mathrm{qnil}}$, and is
periodic if and only if its Jacobson radical $J(R)$ is nil. Corner rings $e R e$ inherit pseudo
$\pi$-polarity, and upper-triangular matrix rings $T_n(R)$ over a commutative local ring $R$ are
pseudo $\pi$-polar precisely when $R$ is a *special local ring* (`IsSpecialLocalRing R` from
`Defs.lean`). By contrast, $M_2(\mathbb{Z}_{(2)})$ is neither strongly clean nor pseudo
$\pi$-polar, whereas over any commutative ring $R$ with $a - a^m \in R^{\mathrm{nil}}$ for a
fixed $m > 1$, every matrix ring $M_n(R)$ is pseudo $\pi$-polar and periodic.

## Main declarations

* `isPseudoPiPolarRing_iff_exists_idempotent`, `IsPseudoPiPolarRing.isPseudoPolarRing`,
  `IsPseudoPiPolarRing.isStronglyCleanRing`,
  `isPseudoPiPolarRing_iff_isPseudoPolarRing_and_forall_sub_pow`,
  `isPseudoPiPolarRing_iff_isPseudoPolarRing_and_forall_isUnit_pow_sub_one`,
  `isPseudoPiPolarRing_op_iff`, `ringEquiv_isPseudoPiPolarRing_iff`: characterizations,
  implications, opposite symmetry, and isomorphism invariance of pseudo $\pi$-polar rings.
* `isPeriodicRing_iff_isPseudoPiPolarRing_and_jacobson_nil`,
  `IsPeriodicRing.isPseudoPiPolarRing`, `IsPseudoPiPolarRing.sqrtJacobson_eq_quasinilpotentSet`,
  `isPeriodicRing_tfae`: periodicity characterization, radical equality
  $\sqrt{J(R)} = R^{\mathrm{qnil}}$, and three-way equivalence.
* `isMaximal_span_natCast_of_prime`, `isPrime_span_natCast_of_prime`,
  `localization_int_atPrime_isSpecialLocalRing`, `localization_int_atPrime_isPseudoPiPolarRing`,
  `localization_int_atPrime_not_isPiUURing`: $\mathbb{Z}_{(p)}$ is a special local (hence
  pseudo $\pi$-polar) ring that is not $\pi$-UU.
* `isStronglyPiRegular_and_isPeriodicRing_of_isPseudoPiPolarRing_of_jacobson_nil`,
  `pseudoPiPolarPiUUConjecture_of_forall_jacobson_nil`: nil-radical resolution of
  `PseudoPiPolarPiUUConjecture.{u}` from `Defs.lean`.
* `IsIdempotentElem.isPseudoPiPolarRing_corner`: corner hereditariness.
* `isSpecialLocalRing_iff_exists_add_jacobson`,
  `isLocalRing_isPseudoPiPolarRing_iff_isSpecialLocalRing`, `ringEquiv_isSpecialLocalRing_iff`,
  `not_isPseudoPiPolarRing_of_charZero`, `rat_not_isPseudoPiPolarRing`: special local rings and
  characteristic-zero field non-examples.
* `isSpecialLocalRing_tfae_upperTriangularSubring`: upper-triangular matrix equivalence over
  commutative local rings.
* `not_isStronglyCleanRing_two_localization_int_two`,
  `not_isPseudoPiPolarRing_two_localization_int_two`,
  `matrix_isPseudoPiPolarRing_of_forall_isNilpotent_sub_pow`,
  `matrix_isPeriodicRing_of_forall_isNilpotent_sub_pow`: the $M_2(\mathbb{Z}_{(2)})$
  counterexample and matrix permanence under $a - a^m \in R^{\mathrm{nil}}$.

## Source correspondence

* `main.tex` (`arXiv:2312.02347v1`, Section 4, lines 997–1108):
  - Opening characterizations and strong cleanness (lines 999–1001): `IsPseudoPiPolarRing`
    (`Defs.lean`), `isPseudoPiPolarRing_iff_exists_idempotent`,
    `IsPseudoPiPolarRing.isPseudoPolarRing`, `IsPseudoPiPolarRing.isStronglyCleanRing`,
    `isPseudoPiPolarRing_iff_isPseudoPolarRing_and_forall_sub_pow`,
    `isPseudoPiPolarRing_iff_isPseudoPolarRing_and_forall_isUnit_pow_sub_one`,
    `isPseudoPiPolarRing_op_iff`, `ringEquiv_isPseudoPiPolarRing_iff`.
  - Theorem 4.1 (`\label{2-2}`, lines 1010–1012):
    `isPeriodicRing_iff_isPseudoPiPolarRing_and_jacobson_nil`,
    `IsPeriodicRing.isPseudoPiPolarRing`.
  - Unlabelled Proposition (lines 1027–1029):
    `IsPseudoPiPolarRing.sqrtJacobson_eq_quasinilpotentSet`.
  - Displayed three-way equivalence (line 1044): `isPeriodicRing_tfae`.
  - Unlabelled Example on $\mathbb{Z}_{(p)}$ (lines 1048–1050, 1072):
    `isMaximal_span_natCast_of_prime`, `isPrime_span_natCast_of_prime`,
    `localization_int_atPrime_isSpecialLocalRing`,
    `localization_int_atPrime_isPseudoPiPolarRing`,
    `localization_int_atPrime_not_isPiUURing`.
  - Conjecture 4.3 and nil-radical remark (lines 1053–1056): `PseudoPiPolarPiUUConjecture.{u}`
    (`Defs.lean`),
    `isStronglyPiRegular_and_isPeriodicRing_of_isPseudoPiPolarRing_of_jacobson_nil`,
    `pseudoPiPolarPiUUConjecture_of_forall_jacobson_nil`.
  - Proposition 4.4 (`\label{corner}`, lines 1062–1064):
    `IsIdempotentElem.isPseudoPiPolarRing_corner`.
  - Special local rings and non-examples (lines 1071–1073): `IsSpecialLocalRing` (`Defs.lean`),
    `isSpecialLocalRing_iff_exists_add_jacobson`,
    `isLocalRing_isPseudoPiPolarRing_iff_isSpecialLocalRing`,
    `ringEquiv_isSpecialLocalRing_iff`, `not_isPseudoPiPolarRing_of_charZero`,
    `rat_not_isPseudoPiPolarRing`.
  - Unlabelled Proposition on $T_n(R)$ (lines 1078–1083):
    `isSpecialLocalRing_tfae_upperTriangularSubring`.
  - Non-permanence counterexample on $M_2(\mathbb{Z}_{(2)})$ (line 1094):
    `not_isStronglyCleanRing_two_localization_int_two`,
    `not_isPseudoPiPolarRing_two_localization_int_two`.
  - Unlabelled Proposition on $M_n(R)$ (lines 1098–1100):
    `matrix_isPseudoPiPolarRing_of_forall_isNilpotent_sub_pow`,
    `matrix_isPeriodicRing_of_forall_isNilpotent_sub_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_02347

/-! ### Part 1: Pseudo $\pi$-Polar Rings and Characterizations -/

section PseudoPiPolarCharacterizations
variable {R : Type*} [Ring R]

/-- Idempotent characterization of `IsPseudoPiPolarRing`: every $a \in R$ admits $n \ge 1$ and an
idempotent $e \in \mathrm{comm}^2(a)$ such that $a^n - e \in \sqrt{J(R)}$. -/
theorem isPseudoPiPolarRing_iff_exists_idempotent :
    IsPseudoPiPolarRing R ↔
      ∀ a : R, ∃ n : ℕ, 1 ≤ n ∧
        ∃ e : R, IsIdempotentElem e ∧ e ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧
          a ^ n - e ∈ Ring.sqrtJacobson R := by
  rw [isPseudoPiPolarRing_iff]
  exact forall_congr' fun a ↦ exists_congr fun n ↦ and_congr_right fun hn ↦
    isPnsDrazinInvertible_iff_exists_idempotent hn

/-- Every pseudo $\pi$-polar ring is pseudo-polar. -/
theorem IsPseudoPiPolarRing.isPseudoPolarRing (h : IsPseudoPiPolarRing R) :
    Ring.IsPseudoPolarRing R :=
  Ring.isPseudoPolarRing_iff_forall_isPseudoDrazinInvertible.mpr fun a ↦ by
    obtain ⟨n, _, ha⟩ := h.exists_isPnsDrazinInvertible a
    exact ha.isPseudoDrazinInvertible

/-- Every pseudo $\pi$-polar ring is strongly clean. -/
theorem IsPseudoPiPolarRing.isStronglyCleanRing (h : IsPseudoPiPolarRing R) :
    Ring.IsStronglyCleanRing R :=
  have _ : Ring.IsPseudoPolarRing R := h.isPseudoPolarRing
  inferInstance

/-- A ring $R$ is pseudo $\pi$-polar if and only if $R$ is pseudo-polar and for every $a \in R$
there exists $n \ge 1$ with $a - a^{n + 1} \in \sqrt{J(R)}$. -/
theorem isPseudoPiPolarRing_iff_isPseudoPolarRing_and_forall_sub_pow :
    IsPseudoPiPolarRing R ↔
      Ring.IsPseudoPolarRing R ∧
        ∀ a : R, ∃ n : ℕ, 1 ≤ n ∧ a - a ^ (n + 1) ∈ Ring.sqrtJacobson R := by
  rw [isPseudoPiPolarRing_iff, Ring.isPseudoPolarRing_iff_forall_isPseudoDrazinInvertible]
  refine ⟨fun h ↦ ⟨fun a ↦ (h a).choose_spec.2.isPseudoDrazinInvertible, fun a ↦ ?_⟩,
    fun ⟨hpd, hpow⟩ a ↦ ?_⟩
  · obtain ⟨n, hn, ha⟩ := h a
    exact ⟨n, hn, ((isPnsDrazinInvertible_iff_isPseudoDrazinInvertible_and_sub_pow hn).mp ha).2⟩
  · obtain ⟨n, hn, ha⟩ := hpow a
    exact ⟨n, hn,
      (isPnsDrazinInvertible_iff_isPseudoDrazinInvertible_and_sub_pow hn).mpr ⟨hpd a, ha⟩⟩

/-- Unit-power characterization of `IsPseudoPiPolarRing`: $R$ is pseudo $\pi$-polar if and only if
$R$ is pseudo-polar and every unit $u \in R^\times$ satisfies $1 - u^n \in \sqrt{J(R)}$ for some
$n \ge 1$. -/
theorem isPseudoPiPolarRing_iff_isPseudoPolarRing_and_forall_isUnit_pow_sub_one :
    IsPseudoPiPolarRing R ↔
      Ring.IsPseudoPolarRing R ∧
        ∀ u : R, IsUnit u → ∃ n : ℕ, 1 ≤ n ∧ 1 - u ^ n ∈ Ring.sqrtJacobson R := by
  rw [isPseudoPiPolarRing_iff_isPseudoPolarRing_and_forall_sub_pow]
  refine and_congr_right fun hpolar ↦ ⟨fun hpow u hu ↦ ?_, fun hunit a ↦ ?_⟩
  · obtain ⟨n, hn, hsub⟩ := hpow u
    have hcomm : Commute (1 - u ^ n) u :=
      (Commute.one_left u).sub_left ((Commute.refl u).pow_left n)
    have hmul : (1 - u ^ n) * u = u - u ^ (n + 1) := by rw [sub_mul, one_mul, pow_succ]
    exact ⟨n, hn, (Ring.mem_sqrtJacobson_mul_unit_iff hu hcomm).mpr (hmul ▸ hsub)⟩
  · obtain ⟨p, hp, hp_bic, hu, hap⟩ :=
      Ring.isPseudoPolarElem_iff.mp (hpolar.isPseudoPolarElem a)
    obtain ⟨n, hn, hpow⟩ := hunit (a + p) hu
    have ha : IsPnsDrazinInvertible n a :=
      (isPnsDrazinInvertible_iff_exists_pseudoPolar_pow hn).mpr ⟨p, hp, hp_bic, hap, hpow⟩
    exact ⟨n, hn, ((isPnsDrazinInvertible_iff_isPseudoDrazinInvertible_and_sub_pow hn).mp ha).2⟩

/-- Left--right symmetry of `IsPseudoPiPolarRing`. -/
@[simp] theorem isPseudoPiPolarRing_op_iff :
    IsPseudoPiPolarRing Rᵐᵒᵖ ↔ IsPseudoPiPolarRing R := by
  rw [isPseudoPiPolarRing_iff, isPseudoPiPolarRing_iff, MulOpposite.op_surjective.forall]
  simp only [isPnsDrazinInvertible_op_iff]

end PseudoPiPolarCharacterizations

section EquivPseudoPiPolar
variable {R S : Type*} [Ring R] [Ring S]

/-- Ring isomorphisms preserve and reflect `IsPseudoPiPolarRing`. -/
theorem ringEquiv_isPseudoPiPolarRing_iff (e : R ≃+* S) :
    IsPseudoPiPolarRing R ↔ IsPseudoPiPolarRing S := by
  rw [isPseudoPiPolarRing_iff, isPseudoPiPolarRing_iff, e.surjective.forall]
  simp only [ringEquiv_isPnsDrazinInvertible_iff e]

end EquivPseudoPiPolar

/-! ### Part 2: Periodic Rings, Quasinilpotents, and Conjecture 4.3 -/

section PeriodicAndQuasinilpotent
open PaperLib
variable {R : Type*} [Ring R]

/-- **Characterization of periodic rings via pseudo $\pi$-polarity**: a ring $R$ is periodic if
and only if $R$ is pseudo $\pi$-polar and every element of `Ring.jacobson R` is nilpotent. -/
theorem isPeriodicRing_iff_isPseudoPiPolarRing_and_jacobson_nil :
    Ring.IsPeriodicRing R ↔ IsPseudoPiPolarRing R ∧ ∀ x ∈ Ring.jacobson R, IsNilpotent x := by
  refine ⟨fun hper ↦ ?_, fun ⟨hpp, hJ⟩ ↦ ?_⟩
  · have hspr : IsStronglyPiRegular R := hper.toIsStronglyPiRegular
    have hpuu : Ring.IsPiUURing R := hper.toIsPiUURing
    refine ⟨isPseudoPiPolarRing_iff_isPseudoPolarRing_and_forall_isUnit_pow_sub_one.mpr
      ⟨hspr.toIsPseudoPolarRing, fun u hu ↦ ?_⟩,
      fun _ hx ↦ hspr.isNilpotent_of_mem_jacobson hx⟩
    obtain ⟨n, hn, hnil⟩ := hpuu.exists_pow_sub_one_isNilpotent u hu
    exact ⟨n, hn, (neg_sub (u ^ n) 1 ▸ hnil.neg).mem_sqrtJacobson⟩
  · refine Ring.isPeriodicRing_of_forall_isNilpotent_sub_pow fun a ↦ ?_
    obtain ⟨n, hn, hmem⟩ :=
      (isPseudoPiPolarRing_iff_isPseudoPolarRing_and_forall_sub_pow.mp hpp).2 a
    exact ⟨n, hn, (Ring.sqrtJacobson_eq_nilpotents_of_forall_isNilpotent_jacobson hJ).mp hmem⟩

/-- Every periodic ring is pseudo $\pi$-polar. -/
theorem IsPeriodicRing.isPseudoPiPolarRing [Ring.IsPeriodicRing R] : IsPseudoPiPolarRing R :=
  (isPeriodicRing_iff_isPseudoPiPolarRing_and_jacobson_nil.mp inferInstance).1

/-- In any pseudo $\pi$-polar ring $R$, the radical of the Jacobson radical coincides with the set
of algebraically quasinilpotent elements: $\sqrt{J(R)} = R^{\mathrm{qnil}}$. -/
theorem IsPseudoPiPolarRing.sqrtJacobson_eq_quasinilpotentSet (h : IsPseudoPiPolarRing R) :
    Ring.sqrtJacobson R = Ring.quasinilpotentSet R := by
  refine Set.Subset.antisymm Ring.sqrtJacobson_subset_quasinilpotentSet fun q hq ↦ ?_
  obtain ⟨n, hn, hsub⟩ :=
    (isPseudoPiPolarRing_iff_isPseudoPolarRing_and_forall_sub_pow.mp h).2 q
  have hcent : q ^ (n - 1) ∈ Ring.commutant q :=
    Ring.mem_commutant_iff.mpr ((Commute.refl q).pow_right (n - 1)).eq
  have hu : IsUnit (1 - q ^ n) := by
    have hu' :=
      (Ring.isQuasinilpotent_iff_one_sub.mp (Ring.mem_quasinilpotentSet_iff.mp hq))
        (q ^ (n - 1)) hcent
    rwa [← pow_succ', Nat.sub_add_cancel hn] at hu'
  have hcomm : Commute q (1 - q ^ n) :=
    (Commute.one_right q).sub_right ((Commute.refl q).pow_right n)
  have hmul : q * (1 - q ^ n) = q - q ^ (n + 1) := by rw [mul_sub, mul_one, ← pow_succ']
  exact (Ring.mem_sqrtJacobson_mul_unit_iff hu hcomm).mpr (hmul.symm ▸ hsub)

variable (R) in
/-- Displayed three-way equivalence linking strongly $\pi$-regular pseudo $\pi$-polar rings,
periodic rings, and strongly $\pi$-regular $\pi$-UU rings. -/
theorem isPeriodicRing_tfae :
    List.TFAE
      [IsStronglyPiRegular R ∧ IsPseudoPiPolarRing R,
       Ring.IsPeriodicRing R,
       IsStronglyPiRegular R ∧ Ring.IsPiUURing R] := by
  tfae_have 1 → 2 := fun ⟨hspr, hpp⟩ ↦
    isPeriodicRing_iff_isPseudoPiPolarRing_and_jacobson_nil.mpr
      ⟨hpp, fun _ hx ↦ hspr.isNilpotent_of_mem_jacobson hx⟩
  tfae_have 2 → 1 := fun hper ↦
    ⟨hper.toIsStronglyPiRegular, have _ := hper; IsPeriodicRing.isPseudoPiPolarRing⟩
  tfae_have 2 ↔ 3 := Ring.isPeriodicRing_iff_isStronglyPiRegular_and_isPiUURing
  tfae_finish

/-- If $R$ is a pseudo $\pi$-polar ring whose Jacobson radical `Ring.jacobson R` is nil, then $R$
is both strongly $\pi$-regular and periodic. -/
theorem isStronglyPiRegular_and_isPeriodicRing_of_isPseudoPiPolarRing_of_jacobson_nil
    (hJ : ∀ x ∈ Ring.jacobson R, IsNilpotent x) [hpp : IsPseudoPiPolarRing R] :
    IsStronglyPiRegular R ∧ Ring.IsPeriodicRing R := by
  have hper : Ring.IsPeriodicRing R :=
    isPeriodicRing_iff_isPseudoPiPolarRing_and_jacobson_nil.mpr ⟨hpp, hJ⟩
  exact ⟨hper.toIsStronglyPiRegular, hper⟩

end PeriodicAndQuasinilpotent

universe u

/-- If every pseudo $\pi$-polar $\pi$-UU ring has nil Jacobson radical, then
`PseudoPiPolarPiUUConjecture.{u}` holds. -/
theorem pseudoPiPolarPiUUConjecture_of_forall_jacobson_nil :
    (∀ (R : Type u) [Ring R], IsPseudoPiPolarRing R → Ring.IsPiUURing R →
      ∀ x ∈ Ring.jacobson R, IsNilpotent x) →
    PseudoPiPolarPiUUConjecture.{u} := by
  rw [pseudoPiPolarPiUUConjecture_def]
  intro h R _ hpp hpuu
  have _ := hpp
  exact isStronglyPiRegular_and_isPeriodicRing_of_isPseudoPiPolarRing_of_jacobson_nil
    (h R hpp hpuu)

/-! ### Part 3: Corner Hereditariness -/

section CornerRing

private lemma corner_val_pow_pos {R : Type*} [Ring R] {e : R} {he : IsIdempotentElem e}
    (a : he.Corner) {k : ℕ} (hk : 1 ≤ k) : (a ^ k).1 = a.1 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ a (m + 1), IsIdempotentElem.Corner.val_mul, ih (Nat.succ_pos m), ← pow_succ]

/-- **Corner hereditariness of pseudo $\pi$-polar rings**: if $R$ is pseudo $\pi$-polar and
$e \in R$ is idempotent, then the corner subring $e R e$ (`he.Corner`) is pseudo $\pi$-polar. -/
theorem IsIdempotentElem.isPseudoPiPolarRing_corner {R : Type*} [Ring R]
    {e : R} (he : IsIdempotentElem e) [hpp : IsPseudoPiPolarRing R] :
    IsPseudoPiPolarRing he.Corner := by
  have _ : Ring.IsPseudoPolarRing R := hpp.isPseudoPolarRing
  rw [isPseudoPiPolarRing_iff_isPseudoPolarRing_and_forall_sub_pow]
  refine ⟨he.isPseudoPolarRing_corner, fun a ↦ ?_⟩
  obtain ⟨n, hn, hmem⟩ :=
    (isPseudoPiPolarRing_iff_isPseudoPolarRing_and_forall_sub_pow.mp hpp).2 a.1
  refine ⟨n, hn, he.mem_sqrtJacobson_corner_iff.mpr ?_⟩
  rw [IsIdempotentElem.Corner.val_sub, corner_val_pow_pos a (Nat.succ_pos n)]
  exact hmem

end CornerRing

/-! ### Part 4: Special Local Rings and Separation Examples -/

section SpecialLocalRings

/-- Coset characterization of `IsSpecialLocalRing` matching $u^n \in 1 + J(R)$ for some
$n \ge 1$. -/
theorem isSpecialLocalRing_iff_exists_add_jacobson {R : Type*} [Ring R] [IsLocalRing R] :
    IsSpecialLocalRing R ↔
      ∀ u : R, IsUnit u → ∃ n : ℕ, 1 ≤ n ∧ ∃ j ∈ Ring.jacobson R, u ^ n = 1 + j := by
  rw [isSpecialLocalRing_iff]
  refine forall₂_congr fun u _ ↦ exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h ↦ ⟨u ^ n - 1, h, (add_sub_cancel 1 (u ^ n)).symm⟩, fun ⟨j, hj, heq⟩ ↦ ?_⟩
  rwa [heq, add_sub_cancel_left]

/-- A (possibly noncommutative) local ring $R$ is pseudo $\pi$-polar if and only if it is a
special local ring. -/
theorem isLocalRing_isPseudoPiPolarRing_iff_isSpecialLocalRing {R : Type*} [Ring R]
    [IsLocalRing R] :
    IsPseudoPiPolarRing R ↔ IsSpecialLocalRing R := by
  rw [isPseudoPiPolarRing_iff_isPseudoPolarRing_and_forall_isUnit_pow_sub_one,
    isSpecialLocalRing_iff]
  refine ⟨fun ⟨_, h⟩ u hu ↦ ?_, fun h ↦ ⟨inferInstance, fun u hu ↦ ?_⟩⟩
  · obtain ⟨n, hn, hmem⟩ := h u hu
    rw [IsLocalRing.sqrtJacobson_eq_jacobson] at hmem
    exact ⟨n, hn, (show -(1 - u ^ n) = u ^ n - 1 by abel) ▸ neg_mem hmem⟩
  · obtain ⟨n, hn, hmem⟩ := h u hu
    exact ⟨n, hn, Ring.mem_sqrtJacobson_of_mem_jacobson
      ((show -(u ^ n - 1) = 1 - u ^ n by abel) ▸ neg_mem hmem)⟩

/-- Ring isomorphisms between local rings preserve and reflect `IsSpecialLocalRing`. -/
theorem ringEquiv_isSpecialLocalRing_iff {R S : Type*} [Ring R] [IsLocalRing R] [Ring S]
    [IsLocalRing S] (e : R ≃+* S) :
    IsSpecialLocalRing R ↔ IsSpecialLocalRing S := by
  rw [← isLocalRing_isPseudoPiPolarRing_iff_isSpecialLocalRing,
    ← isLocalRing_isPseudoPiPolarRing_iff_isSpecialLocalRing, ringEquiv_isPseudoPiPolarRing_iff e]

end SpecialLocalRings

section LocalizationAtPrimeAndFields

/-- For every prime natural number $p$, the principal ideal $(p) \subseteq \mathbb{Z}$ is maximal.
-/
theorem isMaximal_span_natCast_of_prime (p : ℕ) [hp : Fact p.Prime] :
    (Ideal.span {(p : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp.out).irreducible

/-- For every prime natural number $p$, the principal ideal $(p) \subseteq \mathbb{Z}$ is
prime. -/
theorem isPrime_span_natCast_of_prime (p : ℕ) [hp : Fact p.Prime] :
    (Ideal.span {(p : ℤ)}).IsPrime :=
  (isMaximal_span_natCast_of_prime p).isPrime

/-- For every prime $p$, the localization $\mathbb{Z}_{(p)}$ of $\mathbb{Z}$ at $(p)$ is a special
local ring: its residue quotient modulo $(p)$ maps onto $\mathbb{Z}/p\mathbb{Z}$, where every unit
satisfies $u^{p - 1} = 1$ by Fermat's little theorem. -/
theorem localization_int_atPrime_isSpecialLocalRing (p : ℕ) [hp : Fact p.Prime] :
    let _ : (Ideal.span {(p : ℤ)}).IsPrime := isPrime_span_natCast_of_prime p
    IsSpecialLocalRing (Localization.AtPrime (Ideal.span {(p : ℤ)})) := by
  let _ : (Ideal.span {(p : ℤ)}).IsPrime := isPrime_span_natCast_of_prime p
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  let S := Localization.AtPrime P
  have hmap_units : ∀ y : P.primeCompl, IsUnit (Int.castRingHom (ZMod p) y) := by
    rintro ⟨y, hy⟩
    have hy0 : Int.castRingHom (ZMod p) y ≠ 0 := by
      intro h0
      change (y : ZMod p) = 0 at h0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      exact hy (Ideal.mem_span_singleton.mpr h0)
    exact IsUnit.mk0 _ hy0
  let φ : S →+* ZMod p := IsLocalization.lift (M := P.primeCompl) hmap_units
  refine isSpecialLocalRing_iff.mpr fun u hu ↦ ⟨p - 1, ?_, ?_⟩
  · have hp2 := hp.out.two_le; omega
  · have hφu : φ u ≠ 0 := (hu.map φ).ne_zero
    have hfermat : (φ u) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hφu
    have hker : φ (u ^ (p - 1) - 1) = 0 := by rw [map_sub, map_pow, map_one, hfermat, sub_self]
    refine TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr fun hunit ↦ ?_
    exact not_isUnit_zero (hker ▸ hunit.map φ)

/-- For every prime $p$, the localization $\mathbb{Z}_{(p)}$ is pseudo $\pi$-polar. -/
theorem localization_int_atPrime_isPseudoPiPolarRing (p : ℕ) [Fact p.Prime] :
    let _ : (Ideal.span {(p : ℤ)}).IsPrime := isPrime_span_natCast_of_prime p
    IsPseudoPiPolarRing (Localization.AtPrime (Ideal.span {(p : ℤ)})) := by
  let _ : (Ideal.span {(p : ℤ)}).IsPrime := isPrime_span_natCast_of_prime p
  exact isLocalRing_isPseudoPiPolarRing_iff_isSpecialLocalRing.mpr
    (localization_int_atPrime_isSpecialLocalRing p)

/-- For every prime $p$, the localization $\mathbb{Z}_{(p)}$ is *not* a $\pi$-UU ring,
witnessed by the unit $1 + p \in \mathbb{Z}_{(p)}^\times$. -/
theorem localization_int_atPrime_not_isPiUURing (p : ℕ) [hp : Fact p.Prime] :
    let _ : (Ideal.span {(p : ℤ)}).IsPrime := isPrime_span_natCast_of_prime p
    ¬ Ring.IsPiUURing (Localization.AtPrime (Ideal.span {(p : ℤ)})) := by
  intro _ hpuu
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  let S := Localization.AtPrime P
  have hp2 : 2 ≤ p := hp.out.two_le
  have hnotmem : (1 + (p : ℤ)) ∉ P := by
    rw [Ideal.mem_span_singleton]
    rintro ⟨k, hk⟩
    have hdvd : (p : ℤ) ∣ 1 := ⟨k - 1, by linarith⟩
    have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.mp hdvd
    exact Nat.not_dvd_of_pos_of_lt Nat.one_pos (by omega) hp1
  have hu : IsUnit (algebraMap ℤ S (1 + (p : ℤ))) :=
    IsLocalization.map_units S (⟨1 + (p : ℤ), hnotmem⟩ : P.primeCompl)
  obtain ⟨n, hn, hnil⟩ := hpuu.exists_pow_sub_one_isNilpotent _ hu
  have hzero : (algebraMap ℤ S (1 + (p : ℤ))) ^ n - 1 = 0 := hnil.eq_zero
  rw [← map_pow, ← map_one (algebraMap ℤ S), ← map_sub] at hzero
  have hint : (1 + (p : ℤ)) ^ n - 1 = 0 :=
    (FaithfulSMul.algebraMap_injective ℤ S) (by rwa [map_zero])
  have hgt : (1 : ℤ) < (1 + (p : ℤ)) ^ n := by
    have hbase : (1 : ℤ) < 1 + (p : ℤ) := by omega
    simpa only [pow_zero] using pow_lt_pow_right₀ hbase (by omega : 0 < n)
  omega

/-- Every field $F$ of characteristic zero (i.e., containing $\mathbb{Q}$) is a local ring that is
not pseudo $\pi$-polar, since the unit $2 \in F^\times$ satisfies $2^n - 1 \ne 0$ for all
$n \ge 1$. -/
theorem not_isPseudoPiPolarRing_of_charZero {F : Type*} [Field F] [CharZero F] :
    ¬ IsPseudoPiPolarRing F := by
  intro hpp
  have hspec : IsSpecialLocalRing F :=
    isLocalRing_isPseudoPiPolarRing_iff_isSpecialLocalRing.mp hpp
  obtain ⟨n, hn, hmem⟩ := hspec.exists_pow_sub_one_mem_jacobson (2 : F) (IsUnit.mk0 2 two_ne_zero)
  have hnu : ¬ IsUnit ((2 : F) ^ n - 1) :=
    TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mp hmem
  have hzero : (2 : F) ^ n - 1 = 0 := by
    by_contra hne
    exact hnu (IsUnit.mk0 _ hne)
  have hnat : ((2 ^ n : ℕ) : F) = ((1 : ℕ) : F) := by
    push_cast
    exact sub_eq_zero.mp hzero
  have heq : 2 ^ n = 1 := Nat.cast_injective hnat
  have hgt : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
  omega

/-- The field of rational numbers $\mathbb{Q}$ is not pseudo $\pi$-polar. -/
theorem rat_not_isPseudoPiPolarRing : ¬ IsPseudoPiPolarRing ℚ :=
  not_isPseudoPiPolarRing_of_charZero

end LocalizationAtPrimeAndFields

/-! ### Part 5: Upper-Triangular and Full Matrix Rings -/

section UpperTriangular

/-- Over a commutative local ring $R$, $R$ is a special local ring if and only if the
upper-triangular matrix ring $T_n(R)$ is pseudo $\pi$-polar for every $n \ge 1$, if and only if
$T_n(R)$ is pseudo $\pi$-polar for some $n \ge 1$. -/
theorem isSpecialLocalRing_tfae_upperTriangularSubring (R : Type*) [CommRing R] [IsLocalRing R] :
    List.TFAE
      [IsSpecialLocalRing R,
       ∀ n : ℕ, 1 ≤ n → IsPseudoPiPolarRing (Matrix.upperTriangularSubring (Fin n) R),
       ∃ n : ℕ, 1 ≤ n ∧ IsPseudoPiPolarRing (Matrix.upperTriangularSubring (Fin n) R)] := by
  tfae_have 1 → 2 := by
    intro hspec n _
    refine isPseudoPiPolarRing_iff_isPseudoPolarRing_and_forall_isUnit_pow_sub_one.mpr
      ⟨Matrix.isPseudoPolarRing_upperTriangularSubring_of_commLocalRing n, fun V hV ↦ ?_⟩
    have hdiag : ∀ i : Fin n, IsUnit (V.1 i i) :=
      PaperLib.Matrix.isUnit_upperTriangularSubring_iff_forall_diag.mp hV
    choose k hk1 hkJ using
      fun i : Fin n ↦ hspec.exists_pow_sub_one_mem_jacobson (V.1 i i) (hdiag i)
    let K : ℕ := ∏ i : Fin n, k i
    have hK1 : 1 ≤ K := Finset.one_le_prod fun i _ ↦ hk1 i
    refine ⟨K, hK1, Ring.mem_sqrtJacobson_of_mem_jacobson
      (PaperLib.Ring.mem_jacobson_upperTriangularSubring_iff_forall_diag.mpr fun i ↦ ?_)⟩
    have hpow : (1 - V ^ K).1 i i = 1 - (V.1 i i) ^ K := by
      rw [AddSubgroupClass.coe_sub, OneMemClass.coe_one, SubmonoidClass.coe_pow,
        Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.pow_apply_diag_of_isUpperTriangular (Matrix.mem_upperTriangularSubring.mp V.2) K i]
    rw [hpow]
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem k (Finset.mem_univ i)
    have hK_eq : K = k i * m := hm
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow ((V.1 i i) ^ (k i)) 1 m
    have hmem : (V.1 i i) ^ K - 1 ∈ Ring.jacobson R := by
      rw [hK_eq, pow_mul]
      rw [one_pow] at hc
      rw [hc]
      exact (Ring.jacobson R).mul_mem_right c (hkJ i)
    exact (show -((V.1 i i) ^ K - 1) = 1 - (V.1 i i) ^ K by abel) ▸ neg_mem hmem
  tfae_have 2 → 3 := fun h2 ↦ ⟨1, le_rfl, h2 1 le_rfl⟩
  tfae_have 3 → 1 := by
    rintro ⟨n, hn, hpp⟩
    let i₀ : Fin n := ⟨0, hn⟩
    let e : Matrix.upperTriangularSubring (Fin n) R :=
      ⟨Matrix.single i₀ i₀ 1, Matrix.single_mem_upperTriangularSubring le_rfl 1⟩
    have he : IsIdempotentElem e := Subtype.ext (Matrix.isIdempotentElem_single_one i₀)
    have _ : IsPseudoPiPolarRing (Matrix.upperTriangularSubring (Fin n) R) := hpp
    have hcorner : IsPseudoPiPolarRing he.Corner :=
      IsIdempotentElem.isPseudoPiPolarRing_corner he
    let φ : he.Corner ≃+* R :=
      { toFun x := x.1.1 i₀ i₀
        invFun r := ⟨⟨Matrix.single i₀ i₀ r, Matrix.single_mem_upperTriangularSubring le_rfl r⟩,
          (Subsemigroup.mem_corner_iff he).mpr
            ⟨Subtype.ext (by dsimp only [e]; simp), Subtype.ext (by dsimp only [e]; simp)⟩⟩
        left_inv x := by
          obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff he).mp x.2
          have hmem : x.1.1 ∈ Subsemigroup.corner (Matrix.single i₀ i₀ (1 : R)) :=
            (Subsemigroup.mem_corner_iff (Matrix.isIdempotentElem_single_one i₀)).mpr
              ⟨congrArg Subtype.val hl, congrArg Subtype.val hr⟩
          exact Subtype.ext (Subtype.ext (Matrix.single_apply_eq_of_mem_corner hmem))
        right_inv r := by simp
        map_mul' x y := Matrix.mul_apply_diag_of_isUpperTriangular
          (Matrix.mem_upperTriangularSubring.mp x.1.2)
          (Matrix.mem_upperTriangularSubring.mp y.1.2) i₀
        map_add' _ _ := rfl }
    exact isLocalRing_isPseudoPiPolarRing_iff_isSpecialLocalRing.mp
      ((ringEquiv_isPseudoPiPolarRing_iff φ).mp hcorner)
  tfae_finish

end UpperTriangular

section CounterexampleSpecialLocal

private def locTwoCounterexampleMatrix
    (hp : (Ideal.span {(2 : ℤ)}).IsPrime) :
    Matrix (Fin 2) (Fin 2) (Localization.AtPrime (Ideal.span {(2 : ℤ)})) :=
  let _ := hp
  Matrix.of fun | 0, 0 => 0 | 0, 1 => 2 | 1, 0 => -1 | 1, 1 => 1

private lemma not_isStronglyCleanElem_locTwoCounterexampleMatrix
    (hp : (Ideal.span {(2 : ℤ)}).IsPrime) :
    ¬ Ring.IsStronglyCleanElem (locTwoCounterexampleMatrix hp) := by
  let _ := hp
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let S := Localization.AtPrime P
  let A : Matrix (Fin 2) (Fin 2) S := locTwoCounterexampleMatrix hp
  rintro ⟨E, U, hE, hU, hcomm, hsum⟩
  have hEA : E * A = A * E := by
    change E * locTwoCounterexampleMatrix hp = locTwoCounterexampleMatrix hp * E
    rw [hsum, mul_add, add_mul, hE.eq, hcomm.eq]
  have hA00 : A 0 0 = 0 := rfl
  have hA01 : A 0 1 = 2 := rfl
  have hA10 : A 1 0 = -1 := rfl
  have hA11 : A 1 1 = 1 := rfl
  let a : S := E 0 0
  let b : S := E 0 1
  let c : S := E 1 0
  let d : S := E 1 1
  have hb : b = -2 * c := by
    have h := congrFun (congrFun hEA 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hA00, hA01, hA10] at h
    dsimp only [b, c]; linear_combination -h
  have hd : d = a - c := by
    have h := congrFun (congrFun hEA 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hA00, hA10, hA11] at h
    dsimp only [a, c, d]; linear_combination -h
  have hE10 : c * (2 * a - c - 1) = 0 := by
    have h := congrFun (congrFun hE.eq 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
    change c * a + d * c = c at h
    rw [hd] at h; linear_combination h
  have hE00 : a ^ 2 - 2 * c ^ 2 = a := by
    have h := congrFun (congrFun hE.eq 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
    change a * a + b * c = a at h
    rw [hb] at h; linear_combination h
  by_cases hc0 : c = 0
  · have hb0 : b = 0 := by rw [hb, hc0, mul_zero]
    have hd_eq : d = a := by rw [hd, hc0, sub_zero]
    have ha_quad : a * (a - 1) = 0 := by
      rw [hc0] at hE00; linear_combination hE00
    have hUdet_unit : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
    have hU_eq : U = A - E := eq_sub_of_add_eq' hsum.symm
    have hdet_eq : U.det = (2 : S) := by
      rw [hU_eq, Matrix.det_fin_two]
      simp only [Matrix.sub_apply, hA00, hA01, hA10, hA11]
      change (0 - a) * (1 - d) - (2 - b) * (-1 - c) = 2
      rw [hc0, hb0, hd_eq]
      rcases mul_eq_zero.mp ha_quad with ha0 | ha1
      · rw [ha0]; ring
      · rw [sub_eq_zero.mp ha1]; ring
    have h2_max : algebraMap ℤ S 2 ∈ IsLocalRing.maximalIdeal S :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff S P 2).mpr (Ideal.mem_span_singleton_self 2)
    have h2_not_unit : ¬ IsUnit (2 : S) := by
      have h2_mem : (2 : S) ∈ nonunits S := by
        simpa only [map_ofNat, IsLocalRing.mem_maximalIdeal] using h2_max
      exact h2_mem
    exact h2_not_unit (hdet_eq ▸ hUdet_unit)
  · have hc_eq : c = 2 * a - 1 := by
      have hsub := (mul_eq_zero.mp hE10).resolve_left hc0
      linear_combination -hsub
    have hsq : (14 * a - 7) ^ 2 + 7 = 0 := by
      rw [hc_eq] at hE00
      linear_combination -28 * hE00
    have hmap_rat : ∀ y : P.primeCompl, IsUnit (algebraMap ℤ ℚ y) := by
      rintro ⟨y, hy⟩
      have hy0 : algebraMap ℤ ℚ y ≠ 0 :=
        Int.cast_ne_zero.mpr (fun h0 ↦ hy (h0 ▸ P.zero_mem))
      exact IsUnit.mk0 _ hy0
    let ψ : S →+* ℚ := IsLocalization.lift (M := P.primeCompl) hmap_rat
    have hrat : (14 * ψ a - 7) ^ 2 + 7 = 0 := by
      simpa only [map_add, map_pow, map_sub, map_mul, map_ofNat, map_zero] using congrArg ψ hsq
    linarith [sq_nonneg (14 * ψ a - 7)]

/-- The $2 \times 2$ matrix ring $M_2(\mathbb{Z}_{(2)})$ over the special local ring
$\mathbb{Z}_{(2)}$ is *not* strongly clean (Chen--Yang--Zhou). -/
theorem not_isStronglyCleanRing_two_localization_int_two :
    let _ : (Ideal.span {(2 : ℤ)}).IsPrime := isPrime_span_natCast_of_prime 2
    ¬ Ring.IsStronglyCleanRing
      (Matrix (Fin 2) (Fin 2) (Localization.AtPrime (Ideal.span {(2 : ℤ)}))) := by
  let _ : (Ideal.span {(2 : ℤ)}).IsPrime := isPrime_span_natCast_of_prime 2
  exact fun h ↦ not_isStronglyCleanElem_locTwoCounterexampleMatrix
    (isPrime_span_natCast_of_prime 2)
    (h.isStronglyCleanElem (locTwoCounterexampleMatrix (isPrime_span_natCast_of_prime 2)))

/-- The $2 \times 2$ matrix ring $M_2(\mathbb{Z}_{(2)})$ over the pseudo $\pi$-polar special local
ring $\mathbb{Z}_{(2)}$ is *not* pseudo $\pi$-polar, demonstrating that full matrix rings over
pseudo $\pi$-polar rings need not be pseudo $\pi$-polar. -/
theorem not_isPseudoPiPolarRing_two_localization_int_two :
    let _ : (Ideal.span {(2 : ℤ)}).IsPrime := isPrime_span_natCast_of_prime 2
    ¬ IsPseudoPiPolarRing
      (Matrix (Fin 2) (Fin 2) (Localization.AtPrime (Ideal.span {(2 : ℤ)}))) :=
  fun h ↦ not_isStronglyCleanRing_two_localization_int_two h.isStronglyCleanRing

end CounterexampleSpecialLocal

section NilpotentPowerDefectMatrices

open scoped Polynomial in
private lemma card_matrix_units_dvd_factorial_of_field_pow_eq {F : Type*} [Field F] {m : ℕ}
    (hm : 1 < m) (hF : ∀ x : F, x ^ m = x) (n : ℕ) {U : Matrix (Fin n) (Fin n) F}
    (hU : IsUnit U) : U ^ (m ^ (n ^ 2)).factorial = 1 := by
  classical
  let p : F[X] := Polynomial.X ^ m - Polynomial.X
  have hp_ne : p ≠ 0 := by
    intro h0
    have hm_coeff : p.coeff m = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
      Polynomial.coeff_X_of_ne_one (by omega : m ≠ 1), sub_zero] at hm_coeff
    exact one_ne_zero hm_coeff
  have hp_deg : p.natDegree ≤ m := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · rw [Polynomial.natDegree_X_pow]
    · exact le_trans Polynomial.natDegree_X_le (by omega)
  have hmem_roots : ∀ x : F, x ∈ p.roots.toFinset := fun x ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hF x, sub_self]
  let finF : Fintype F := ⟨p.roots.toFinset, hmem_roots⟩
  have hcardF : @Fintype.card F finF ≤ m :=
    le_trans (Multiset.toFinset_card_le p.roots) (le_trans (Polynomial.card_roots' p) hp_deg)
  let finFun : Fintype (Fin n → Fin n → F) :=
    @Pi.instFintype _ _ _ _ fun _ ↦ @Pi.instFintype _ _ _ _ fun _ ↦ finF
  let finMat : Fintype (Matrix (Fin n) (Fin n) F) :=
    @Fintype.ofEquiv (Fin n → Fin n → F) (Matrix (Fin n) (Fin n) F) finFun (Equiv.refl _)
  have hcardMat : @Fintype.card (Matrix (Fin n) (Fin n) F) finMat ≤ m ^ (n ^ 2) := by
    have h1 : @Fintype.card (Matrix (Fin n) (Fin n) F) finMat =
        @Fintype.card (Fin n → Fin n → F) finFun :=
      @Fintype.card_congr _ _ finMat finFun (Equiv.refl _)
    have h2 : @Fintype.card (Fin n → Fin n → F) finFun = (@Fintype.card F finF) ^ (n ^ 2) := by
      calc @Fintype.card (Fin n → Fin n → F) finFun
          = (@Fintype.card (Fin n → F)
              (@Pi.instFintype _ _ _ _ fun _ ↦ finF)) ^ Fintype.card (Fin n) := by
              exact @Fintype.card_fun (Fin n) (Fin n → F) _ _
                (@Pi.instFintype _ _ _ _ fun _ ↦ finF)
        _ = ((@Fintype.card F finF) ^ Fintype.card (Fin n)) ^ Fintype.card (Fin n) := by
              rw [@Fintype.card_fun (Fin n) F _ _ finF]
        _ = (@Fintype.card F finF) ^ (n ^ 2) := by rw [Fintype.card_fin, ← pow_mul, sq]
    rw [h1, h2]
    exact Nat.pow_le_pow_left hcardF (n ^ 2)
  let finUnits : Fintype (Matrix (Fin n) (Fin n) F)ˣ :=
    @Fintype.ofInjective _ _ finMat
      (Units.val : (Matrix (Fin n) (Fin n) F)ˣ → Matrix (Fin n) (Fin n) F) Units.val_injective
  have hcardUnits : @Fintype.card (Matrix (Fin n) (Fin n) F)ˣ finUnits ≤ m ^ (n ^ 2) :=
    le_trans (@Fintype.card_le_of_injective _ _ finUnits finMat _ Units.val_injective) hcardMat
  have hdvd : @Fintype.card (Matrix (Fin n) (Fin n) F)ˣ finUnits ∣ (m ^ (n ^ 2)).factorial :=
    Nat.dvd_factorial (@Fintype.card_pos _ finUnits _) hcardUnits
  obtain ⟨u, rfl⟩ := hU
  obtain ⟨q, hq⟩ := hdvd
  have hu_pow : u ^ (m ^ (n ^ 2)).factorial = 1 := by
    rw [hq, pow_mul, @pow_card_eq_one _ _ finUnits u, one_pow]
  rw [← Units.val_pow_eq_pow_val, hu_pow, Units.val_one]

/-- If $R$ is a commutative ring and $m > 1$ is a fixed integer such that
$a - a^m \in R^{\mathrm{nil}}$ for every $a \in R$, then the matrix ring $M_n(R)$ is pseudo
$\pi$-polar for every $n \in \mathbb{N}$ (in particular for all $n \ge 1$). -/
theorem matrix_isPseudoPiPolarRing_of_forall_isNilpotent_sub_pow {R : Type*} [CommRing R] {m : ℕ}
    (hm : 1 < m) (hR : ∀ a : R, IsNilpotent (a - a ^ m)) (n : ℕ) :
    IsPseudoPiPolarRing (Matrix (Fin n) (Fin n) R) := by
  obtain ⟨hsprR, _, _, _⟩ :=
    CommRing.pow_eq_self_quotient_jacobson_of_forall_isNilpotent_sub_pow hm hR
  have _ : IsStronglyPiRegular R := hsprR
  have hsprM : IsStronglyPiRegular (Matrix (Fin n) (Fin n) R) :=
    CommRing.isStronglyPiRegular_matrix n
  refine isPseudoPiPolarRing_iff_isPseudoPolarRing_and_forall_isUnit_pow_sub_one.mpr
    ⟨hsprM.toIsPseudoPolarRing, fun V hV ↦ ?_⟩
  let k : ℕ := (m ^ (n ^ 2)).factorial
  refine ⟨k, Nat.factorial_pos _, Ring.mem_sqrtJacobson_of_mem_jacobson
    (PaperLib.Ring.mem_jacobson_matrix_iff.mpr fun i j ↦ ?_)⟩
  rw [← Ideal.jacobson_bot, Ideal.jacobson, Submodule.mem_sInf]
  rintro M ⟨_, hM⟩
  let _ : Field (R ⧸ M) := Ideal.Quotient.field M
  have hF : ∀ x : R ⧸ M, x ^ m = x := fun x ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hnil : IsNilpotent (Ideal.Quotient.mk M a - (Ideal.Quotient.mk M a) ^ m) := by
      rw [← map_pow, ← map_sub]
      exact (hR a).map (Ideal.Quotient.mk M)
    exact (sub_eq_zero.mp hnil.eq_zero).symm
  let φ : Matrix (Fin n) (Fin n) R →+* Matrix (Fin n) (Fin n) (R ⧸ M) :=
    (Ideal.Quotient.mk M).mapMatrix
  have hφV : (φ V) ^ k = 1 :=
    card_matrix_units_dvd_factorial_of_field_pow_eq hm hF n (hV.map φ)
  have h0 : φ (1 - V ^ k) = 0 := by rw [map_sub, map_one, map_pow, hφV, sub_self]
  have hentry : Ideal.Quotient.mk M ((1 - V ^ k) i j) = 0 := by
    simpa only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply] using
      congrFun (congrFun h0 i) j
  exact Ideal.Quotient.eq_zero_iff_mem.mp hentry

/-- Under the same hypothesis ($R$ commutative, $m > 1$ fixed, and $a - a^m \in R^{\mathrm{nil}}$
for all $a \in R$), every matrix ring $M_n(R)$ is periodic (since $M_n(R)$ is both strongly
$\pi$-regular and pseudo $\pi$-polar). -/
theorem matrix_isPeriodicRing_of_forall_isNilpotent_sub_pow {R : Type*} [CommRing R] {m : ℕ}
    (hm : 1 < m) (hR : ∀ a : R, IsNilpotent (a - a ^ m)) (n : ℕ) :
    Ring.IsPeriodicRing (Matrix (Fin n) (Fin n) R) := by
  obtain ⟨hsprR, _, _, _⟩ :=
    CommRing.pow_eq_self_quotient_jacobson_of_forall_isNilpotent_sub_pow hm hR
  have _ : IsStronglyPiRegular R := hsprR
  have hsprM : IsStronglyPiRegular (Matrix (Fin n) (Fin n) R) :=
    CommRing.isStronglyPiRegular_matrix n
  have hppM : IsPseudoPiPolarRing (Matrix (Fin n) (Fin n) R) :=
    matrix_isPseudoPiPolarRing_of_forall_isNilpotent_sub_pow hm hR n
  have htfae :
      (IsStronglyPiRegular (Matrix (Fin n) (Fin n) R) ∧
          IsPseudoPiPolarRing (Matrix (Fin n) (Fin n) R)) ↔
        Ring.IsPeriodicRing (Matrix (Fin n) (Fin n) R) :=
    (isPeriodicRing_tfae (Matrix (Fin n) (Fin n) R)).out 1 2
  exact htfae.mp ⟨hsprM, hppM⟩

end NilpotentPowerDefectMatrices

end Papers.arxiv_2312_02347
