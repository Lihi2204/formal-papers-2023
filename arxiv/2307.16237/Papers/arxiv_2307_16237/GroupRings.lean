module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jian Cui, Peter Danchev, and Danya Jin, "Rings whose Nil-Clean and Clean Elements are Uniquely
Nil-Clean", arXiv:2307.16237 (v1), https://arxiv.org/abs/2307.16237. Original paper copyright (c)
2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.RingTheory.Idempotents.UniquelyClean.UnipotentUnits
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2307_16237.CUNC

import Mathlib.Tactic.NoncommRing

/-!
# CUNC Group Rings

This module formalizes Section 4 ("CUNC group rings") of Jian Cui, Peter Danchev, and Danya Jin,
*Rings whose Nil-Clean and Clean Elements are Uniquely Nil-Clean*, `arXiv:2307.16237v1`
(`main.tex`, lines 549–628).

Over an associative unital ring `R` and a group `G`, we show that every CUNC-ring has nilpotent `2`
and passes to quotients modulo nil two-sided ideals, prove that if `MonoidAlgebra R G` is a
CUNC-ring then `R` is a CUNC-ring and (whenever `R` is nontrivial) `G` is a `2`-group, establish
surjectivity and `{1 - single g 1 | g : G}` ideal generation of the augmentation ideal, prove
that every idempotent of `MonoidAlgebra R G` over a CUNC-ring and locally finite `2`-group lies in
`R` and is central, deduce that `MonoidAlgebra R G` is a CUNC-ring whenever `R` is a CUNC-ring and
`G` is a locally finite `2`-group, and combine these into the complete characterization for locally
finite group rings.

## Main declarations

* `Ring.IsCUNCRing.isNilpotent_two`, `Ring.IsCUNCRing.quotient_of_isNil`,
  `Ring.IsCUNCRing.isNilpotent_two_and_quotient_of_isNil`: in a CUNC-ring `R`, `2` is nilpotent and
  `R ⧸ I` is a CUNC-ring for every nil two-sided ideal `I`.
* `MonoidAlgebra.isCUNCRing_and_subsingleton_or_isPGroup_two_of_isCUNCRing`,
  `MonoidAlgebra.isCUNCRing_and_isPGroup_two_of_isCUNCRing`: if `MonoidAlgebra R G` is a CUNC-ring,
  then `R` is a CUNC-ring and (under `[Nontrivial R]`, or outside `Subsingleton R`) `G` is a
  `2`-group.
* `MonoidAlgebra.augmentation_surjective`, `MonoidAlgebra.ker_augmentation_eq_span_one_sub`:
  surjectivity of `TauCeti.MonoidAlgebra.augmentation R G` and generation of its kernel by
  `{1 - MonoidAlgebra.single g 1 | g : G}`.
* `MonoidAlgebra.eq_single_one_augmentation_of_isIdempotentElem`,
  `MonoidAlgebra.isIdempotentCentral_of_isCUNCRing_of_isLocallyFinite_of_isPGroup_two`,
  `MonoidAlgebra.isCUNCRing_of_isCUNCRing_of_isLocallyFinite_of_isPGroup_two`: centrality of
  idempotents and the CUNC property of `MonoidAlgebra R G` for a CUNC-ring `R` and locally finite
  `2`-group `G`.
* `MonoidAlgebra.isCUNCRing_iff_of_isLocallyFinite`,
  `MonoidAlgebra.isCUNCRing_iff_of_isLocallyFinite_unconditional`: complete criterion for
  `MonoidAlgebra R G` to be a CUNC-ring when `G` is locally finite.
* `MonoidAlgebra.isCUNCRing_zmod_four_dihedral_four`,
  `MonoidAlgebra.isCUNCRing_polynomial_zmod_four_dihedral_four`,
  `MonoidAlgebra.not_isCUNCRing_zmod_two_multiplicative_zmod_three`,
  `MonoidAlgebra.isCUNCRing_punit_multiplicative_zmod_three_and_not_isPGroup_two`: noncommutative
  nontrivial CUNC group ring witnesses and sharpness examples.

## Source correspondence

Corresponds to Section 4 of `main.tex` (`arXiv:2307.16237v1`,
`lines 549–628`):
* Lemma 4.1 (`lines 559–563`): `Ring.IsCUNCRing.isNilpotent_two`,
  `Ring.IsCUNCRing.quotient_of_isNil`, `Ring.IsCUNCRing.isNilpotent_two_and_quotient_of_isNil`.
* Lemma 4.2 (`lines 575–577`):
  `MonoidAlgebra.isCUNCRing_and_subsingleton_or_isPGroup_two_of_isCUNCRing`,
  `MonoidAlgebra.isCUNCRing_and_isPGroup_two_of_isCUNCRing`,
  `MonoidAlgebra.isCUNCRing_punit_multiplicative_zmod_three_and_not_isPGroup_two`.
* Augmentation ideal properties (`lines 592–597`): `MonoidAlgebra.augmentation_surjective`,
  `MonoidAlgebra.ker_augmentation_eq_span_one_sub`.
* Lemma 4.3 (`lines 603–605`):
  `MonoidAlgebra.eq_single_one_augmentation_of_isIdempotentElem`,
  `MonoidAlgebra.isIdempotentCentral_of_isCUNCRing_of_isLocallyFinite_of_isPGroup_two`,
  `MonoidAlgebra.isCUNCRing_of_isCUNCRing_of_isLocallyFinite_of_isPGroup_two`.
* Theorem 4.4 (`lines 623–625`):
  `MonoidAlgebra.isCUNCRing_iff_of_isLocallyFinite`,
  `MonoidAlgebra.isCUNCRing_iff_of_isLocallyFinite_unconditional`.

## Formalization Notes

* **Tacit `1 ≠ 0` (`[Nontrivial R]`, `main.tex` lines 174, 575–577, 623–625)**: Over the zero ring
  `R = {0}` (`Subsingleton R`), `MonoidAlgebra R G` is a zero ring and hence CUNC for every group
  `G` (witnessed by
  `MonoidAlgebra.isCUNCRing_punit_multiplicative_zmod_three_and_not_isPGroup_two`).
  Accordingly, Lemma 4.2 and Theorem 4.4 are formalized both with explicit `[Nontrivial R]`
  (`MonoidAlgebra.isCUNCRing_and_isPGroup_two_of_isCUNCRing`,
  `MonoidAlgebra.isCUNCRing_iff_of_isLocallyFinite`) and unconditionally with
  `Subsingleton R ∨ IsPGroup 2 G`
  (`MonoidAlgebra.isCUNCRing_and_subsingleton_or_isPGroup_two_of_isCUNCRing`,
  `MonoidAlgebra.isCUNCRing_iff_of_isLocallyFinite_unconditional`).
-/

public section

open PaperLib MonoidAlgebra
open scoped Polynomial

namespace Papers.arxiv_2307_16237

/-! ### 1. Basic Properties of CUNC-Rings Modulo Nil Ideals -/

namespace Ring

section CUNCQuotient

variable {R : Type*} [Ring R]

/-- In every CUNC-ring `R`, `2` is nilpotent. -/
theorem IsCUNCRing.isNilpotent_two [Ring.IsCUNCRing R] : IsNilpotent (2 : R) :=
  @PaperLib.Ring.IsUURing.isNilpotent_two R _ inferInstance

/-- If `R` is a CUNC-ring and `I` is a nil two-sided ideal of `R`, then `R ⧸ I` is a CUNC-ring. -/
theorem IsCUNCRing.quotient_of_isNil [Ring.IsCUNCRing R] (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ x ∈ I, IsNilpotent x) : Ring.IsCUNCRing (R ⧸ I) := by
  have hab : Ring.IsIdempotentCentral (R ⧸ I) :=
    ((Ring.isIdempotentCentral_iff_quotient_and_existsUnique_lift_of_isNil I hI).mp inferInstance).1
  have huu : PaperLib.Ring.IsUURing (R ⧸ I) :=
    (PaperLib.Ring.isUURing_quotient_iff_of_isNil I hI).mpr inferInstance
  exact Ring.isCUNCRing_of_isIdempotentCentral_of_isUURing

/-- Combined statement of Lemma 4.1: in a CUNC-ring `R`, `2` is nilpotent and `R ⧸ I` is a
CUNC-ring for every nil two-sided ideal `I`. -/
theorem IsCUNCRing.isNilpotent_two_and_quotient_of_isNil [Ring.IsCUNCRing R] :
    IsNilpotent (2 : R) ∧
      ∀ (I : Ideal R) [I.IsTwoSided], (∀ x ∈ I, IsNilpotent x) → Ring.IsCUNCRing (R ⧸ I) :=
  ⟨IsCUNCRing.isNilpotent_two, fun I _ hI ↦ IsCUNCRing.quotient_of_isNil I hI⟩

end CUNCQuotient

end Ring

/-! ### 2. Necessary Conditions and Augmentation Ideal for CUNC Group Rings -/

namespace MonoidAlgebra

section Necessary

private lemma sub_one_pow_two_pow_of_two_eq_zero {A : Type*} [Ring A] (h2 : (2 : A) = 0)
    (x : A) : ∀ m : ℕ, (x - 1) ^ (2 ^ m) = x ^ (2 ^ m) - 1
  | 0 => by simp
  | m + 1 => by
    have hneg1 : (-1 : A) = 1 :=
      neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, mul_one]; exact h2)
    have hsq : ∀ y : A, (y - 1) ^ 2 = y ^ 2 - 1 := fun y ↦ by
      calc (y - 1) ^ 2 = y ^ 2 - 2 * y + 1 := by noncomm_ring
        _ = y ^ 2 - 0 * y + 1 := by rw [h2]
        _ = y ^ 2 - 1 := by rw [zero_mul, sub_zero, sub_eq_add_neg, hneg1]
    rw [pow_succ, pow_mul, sub_one_pow_two_pow_of_two_eq_zero h2 x m, hsq, ← pow_mul, ← pow_succ]

private lemma isPGroup_two_of_isCUNCRing_of_two_eq_zero {S G : Type*} [Ring S] [Nontrivial S]
    [Group G] (h2 : (2 : S) = 0) (hc : Ring.IsCUNCRing (_root_.MonoidAlgebra S G)) :
    IsPGroup 2 G := by
  have h2A : (2 : _root_.MonoidAlgebra S G) = 0 := by
    rw [← Nat.cast_two, _root_.MonoidAlgebra.natCast_def, show ((2 : ℕ) : S) = 0 from h2,
      single_zero]
  intro g
  let u : _root_.MonoidAlgebra S G := single g (1 : S)
  have hu : IsUnit u :=
    ⟨⟨u, single g⁻¹ (1 : S),
      by simp [u, single_mul_single, ← _root_.MonoidAlgebra.one_def],
      by simp [u, single_mul_single, ← _root_.MonoidAlgebra.one_def]⟩, rfl⟩
  obtain ⟨k, hk⟩ := @PaperLib.Ring.IsUURing.isNilpotent_sub_one_of_isUnit _ _ hc.toIsUURing u hu
  have hk_pow : (u - 1) ^ (2 ^ k) = 0 :=
    pow_eq_zero_of_le Nat.lt_two_pow_self.le hk
  rw [sub_one_pow_two_pow_of_two_eq_zero h2A u k, sub_eq_zero] at hk_pow
  have hsingle : single (g ^ (2 ^ k)) (1 : S) = single (1 : G) (1 : S) := by
    simpa only [u, single_pow, one_pow, _root_.MonoidAlgebra.one_def] using hk_pow
  have hcoeff := congrArg (fun f : _root_.MonoidAlgebra S G ↦ f.coeff (1 : G)) hsingle
  simp only [coeff_single] at hcoeff
  by_cases hgk : g ^ (2 ^ k) = 1
  · exact ⟨k, hgk⟩
  · rw [Finsupp.single_eq_of_ne (Ne.symm hgk), Finsupp.single_eq_same] at hcoeff
    exact absurd hcoeff zero_ne_one

/-- Unconditional necessity for `MonoidAlgebra R G` to be a CUNC-ring: `R` is a CUNC-ring, and
either `R` is a subsingleton (`R = {0}`) or `G` is a `2`-group. -/
theorem isCUNCRing_and_subsingleton_or_isPGroup_two_of_isCUNCRing {R G : Type*} [Ring R] [Group G]
    (hc : Ring.IsCUNCRing (_root_.MonoidAlgebra R G)) :
    Ring.IsCUNCRing R ∧ (Subsingleton R ∨ IsPGroup 2 G) := by
  have hR : Ring.IsCUNCRing R :=
    @Ring.IsCUNCRing.of_nonUnitalRingHom_injective R (_root_.MonoidAlgebra R G) _ _ hc
      _root_.MonoidAlgebra.singleOneRingHom.toNonUnitalRingHom
      fun r₁ r₂ h ↦ by
        have h1 := congrArg (fun f : _root_.MonoidAlgebra R G ↦ f.coeff 1) h
        change (single (1 : G) r₁).coeff 1 = (single (1 : G) r₂).coeff 1 at h1
        simpa using h1
  refine ⟨hR, ?_⟩
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Or.inl hsub
  · refine Or.inr ?_
    let P : Ideal R := Ideal.span ({(2 : R)} : Set R)
    have hP_two : P.IsTwoSided :=
      ⟨fun {a} b ha ↦ by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
        refine Ideal.mem_span_singleton'.mpr ⟨c * b, ?_⟩
        have hc2 : Commute (2 : R) b := Nat.cast_commute 2 b
        rw [mul_assoc, ← hc2.eq, ← mul_assoc]⟩
    obtain ⟨k, hk⟩ := @Ring.IsCUNCRing.isNilpotent_two R _ hR
    have h1_not_P : (1 : R) ∉ P := by
      intro h1
      obtain ⟨c, hc1⟩ := Ideal.mem_span_singleton'.mp h1
      have hcomm : Commute c (2 : R) := (Nat.cast_commute 2 c).symm
      have hpow : (1 : R) = 0 := by
        calc (1 : R) = (c * (2 : R)) ^ k := by rw [hc1, one_pow]
          _ = c ^ k * (2 : R) ^ k := hcomm.mul_pow k
          _ = 0 := by rw [hk, mul_zero]
      exact one_ne_zero hpow
    have hP_ne_top : P ≠ ⊤ := fun htop ↦ h1_not_P (htop ▸ Submodule.mem_top)
    have _ : Nontrivial (R ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP_ne_top
    let φ : _root_.MonoidAlgebra R G →+* _root_.MonoidAlgebra (R ⧸ P) G :=
      _root_.MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk P)
    have hker_nil : ∀ z ∈ RingHom.ker φ, IsNilpotent z := by
      intro z hz
      have hcoeff_mem (g : G) : z.coeff g ∈ P := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have hc0 : (φ z).coeff g = 0 := by
          rw [RingHom.mem_ker.mp hz, coeff_zero, Finsupp.zero_apply]
        simpa only [φ, coeff_mapRingHom] using hc0
      choose wcoeff hwcoeff using fun g ↦ Ideal.mem_span_singleton'.mp (hcoeff_mem g)
      classical
      let w : _root_.MonoidAlgebra R G := ∑ g ∈ z.coeff.support, single g (wcoeff g)
      have hfactor : z = w * (2 : _root_.MonoidAlgebra R G) := by
        conv_lhs => rw [← z.sum_coeff_single]
        change z.coeff.sum single =
          (∑ g ∈ z.coeff.support, single g (wcoeff g)) * (2 : _root_.MonoidAlgebra R G)
        rw [Finsupp.sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [← Nat.cast_two, _root_.MonoidAlgebra.natCast_def, single_mul_single, mul_one,
          Nat.cast_two, hwcoeff g]
      have h2G_pow : (2 : _root_.MonoidAlgebra R G) ^ k = 0 := by
        rw [← Nat.cast_two, _root_.MonoidAlgebra.natCast_def, single_pow, one_pow,
          show ((2 : ℕ) : R) ^ k = 0 from hk, single_zero]
      have hw_comm : Commute w (2 : _root_.MonoidAlgebra R G) := (Nat.cast_commute 2 w).symm
      exact ⟨k, by rw [hfactor, hw_comm.mul_pow, h2G_pow, mul_zero]⟩
    have hquot_cunc : Ring.IsCUNCRing (_root_.MonoidAlgebra R G ⧸ RingHom.ker φ) :=
      @Ring.IsCUNCRing.quotient_of_isNil (_root_.MonoidAlgebra R G) _ hc (RingHom.ker φ) _ hker_nil
    have hφ_surj : Function.Surjective φ := by
      intro y
      induction y using _root_.MonoidAlgebra.induction_linear with
      | zero => exact ⟨0, map_zero φ⟩
      | add a b ha hb =>
        obtain ⟨a', rfl⟩ := ha
        obtain ⟨b', rfl⟩ := hb
        exact ⟨a' + b', map_add φ a' b'⟩
      | single g rbar =>
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective rbar
        exact ⟨single g r, by simp [φ]⟩
    have hSG_cunc : Ring.IsCUNCRing (_root_.MonoidAlgebra (R ⧸ P) G) :=
      (RingEquiv.isCUNCRing_iff (RingHom.quotientKerEquivOfSurjective hφ_surj)).mp hquot_cunc
    have h2S : (2 : R ⧸ P) = 0 := by
      rw [← Nat.cast_two, ← map_natCast (Ideal.Quotient.mk P) 2, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self ((2 : ℕ) : R)
    exact isPGroup_two_of_isCUNCRing_of_two_eq_zero h2S hSG_cunc

/-- Over any nontrivial ring `R` and group `G`, if `MonoidAlgebra R G` is a CUNC-ring, then `R` is
a CUNC-ring and `G` is a `2`-group. -/
theorem isCUNCRing_and_isPGroup_two_of_isCUNCRing {R G : Type*} [Ring R] [Nontrivial R] [Group G]
    (hc : Ring.IsCUNCRing (_root_.MonoidAlgebra R G)) : Ring.IsCUNCRing R ∧ IsPGroup 2 G := by
  obtain ⟨hR, hG⟩ := isCUNCRing_and_subsingleton_or_isPGroup_two_of_isCUNCRing hc
  exact ⟨hR, hG.resolve_left (not_subsingleton R)⟩

/-- The augmentation homomorphism `TauCeti.MonoidAlgebra.augmentation R G : MonoidAlgebra R G →+* R`
is surjective. -/
theorem augmentation_surjective (R G : Type*) [Ring R] [Group G] :
    Function.Surjective (MonoidAlgebra.augmentation R G) :=
  fun r ↦ ⟨single (1 : G) r, MonoidAlgebra.augmentation_single R (1 : G) r⟩

/-- The augmentation ideal `RingHom.ker (TauCeti.MonoidAlgebra.augmentation R G)` is generated as a
two-sided ideal by `{1 - MonoidAlgebra.single g 1 | g : G}`. -/
theorem ker_augmentation_eq_span_one_sub (R G : Type*) [Ring R] [Group G] :
    RingHom.ker (MonoidAlgebra.augmentation R G) =
      Ideal.span {x : _root_.MonoidAlgebra R G | ∃ g : G, x = 1 - single g 1} := by
  rw [TauCeti.MonoidAlgebra.ker_augmentation_eq_span R G]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨g, rfl⟩
    have hmem : 1 - single g (1 : R) ∈
        Ideal.span {x : _root_.MonoidAlgebra R G | ∃ g : G, x = 1 - single g 1} :=
      Ideal.subset_span ⟨g, rfl⟩
    dsimp only
    rw [← neg_sub]
    exact Submodule.neg_mem _ hmem
  · rintro _ ⟨g, rfl⟩
    have hmem : single g (1 : R) - 1 ∈
        Ideal.span (Set.range fun k : G ↦ single k (1 : R) - 1) :=
      Ideal.subset_span ⟨g, rfl⟩
    rw [← neg_sub]
    exact Submodule.neg_mem _ hmem

end Necessary

/-! ### 3. Sufficiency for Locally Finite $2$-Groups and Full Characterization -/

section LocallyFinite

private lemma single_sub_one_mem_span_zpowers {R H : Type*} [Ring R] [Group H] (z : H)
    {x : H} (hx : x ∈ Subgroup.zpowers z) :
    single x (1 : R) - 1 ∈
      Ideal.span ({single z (1 : R) - 1} : Set (_root_.MonoidAlgebra R H)) := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hcl : z ^ k ∈ Subgroup.closure ({z} : Set H) :=
    Subgroup.mem_closure_singleton.mpr ⟨k, rfl⟩
  have h1 := TauCeti.MonoidAlgebra.single_sub_one_mem_span_of_mem_closure R hcl
  rwa [Set.image_singleton] at h1

private lemma commute_single_sub_one_of_mem_center {R H : Type*} [Ring R] [Group H] {z : H}
    (hz : z ∈ Subgroup.center H) (y : _root_.MonoidAlgebra R H) :
    Commute (single z (1 : R) - 1) y := by
  refine Commute.sub_left ?_ (Commute.one_left y)
  induction y using _root_.MonoidAlgebra.induction_linear with
  | zero => exact Commute.zero_right _
  | add a b ha hb => exact ha.add_right hb
  | single g r =>
    change single z (1 : R) * single g r = single g r * single z (1 : R)
    rw [single_mul_single, single_mul_single, one_mul, mul_one,
      (Subgroup.mem_center_iff.mp hz g).symm]

private lemma single_sub_one_pow_two_mul_eq_zero {R H : Type*} [Ring R] [Group H] {k : ℕ}
    (h2k : (2 : R) ^ k = 0) {z : H} (hz : z ^ 2 = 1) :
    (single z (1 : R) - 1) ^ (2 * k) = 0 := by
  have hsq : (single z (1 : R) - 1) ^ 2 =
      (2 : _root_.MonoidAlgebra R H) * (1 - single z (1 : R)) := by
    have hzsq : single z (1 : R) ^ 2 = 1 := by
      rw [single_pow, one_pow, hz, ← _root_.MonoidAlgebra.one_def]
    calc (single z (1 : R) - 1) ^ 2
        = single z (1 : R) ^ 2 - (2 : _root_.MonoidAlgebra R H) * single z (1 : R) + 1 := by
            noncomm_ring
      _ = 1 - (2 : _root_.MonoidAlgebra R H) * single z (1 : R) + 1 := by rw [hzsq]
      _ = (2 : _root_.MonoidAlgebra R H) * (1 - single z (1 : R)) := by noncomm_ring
  have h2H_pow : (2 : _root_.MonoidAlgebra R H) ^ k = 0 := by
    rw [← Nat.cast_two, _root_.MonoidAlgebra.natCast_def, single_pow, one_pow,
      show ((2 : ℕ) : R) ^ k = 0 from h2k, single_zero]
  have hcomm : Commute (2 : _root_.MonoidAlgebra R H) (1 - single z (1 : R)) :=
    Nat.cast_commute 2 (1 - single z (1 : R))
  rw [pow_mul, hsq, hcomm.mul_pow, h2H_pow, zero_mul]

private lemma isNilpotent_of_coeff_mem_jacobson_card :
    ∀ (n : ℕ) {R H : Type*} [Ring R] [Group H] [Finite H],
      Nat.card H = n → IsNilpotent (2 : R) → (∀ x ∈ Ring.jacobson R, IsNilpotent x) →
      IsPGroup 2 H → ∀ {d : _root_.MonoidAlgebra R H},
        (∀ g : H, d.coeff g ∈ Ring.jacobson R) → IsNilpotent d := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R H _ _ _ hcard h2nil hJ hH d hd
    by_cases hle : n ≤ 1
    · have hsub : Subsingleton H := by
        rw [← Finite.card_le_one_iff_subsingleton, hcard]
        exact hle
      have hd_eq : d = single (1 : H) (d.coeff 1) := by
        ext g
        have hg1 : g = 1 := Subsingleton.elim g 1
        subst hg1
        simp
      obtain ⟨m, hm⟩ := hJ (d.coeff 1) (hd 1)
      exact ⟨m, by rw [hd_eq, single_pow, hm, single_zero]⟩
    · have hgt : 1 < Nat.card H := by omega
      have hnt : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp hgt
      have hcent_nt : Nontrivial (Subgroup.center H) := hH.center_nontrivial
      have hHcent : IsPGroup 2 (Subgroup.center H) := hH.to_subgroup (Subgroup.center H)
      obtain ⟨r, hr_pos, hr_card⟩ := hHcent.nontrivial_iff_card.mp hcent_nt
      have h2_dvd : 2 ∣ Nat.card (Subgroup.center H) := by
        rw [hr_card]
        exact dvd_pow_self 2 hr_pos.ne'
      obtain ⟨z₀, hz₀_ord⟩ := exists_prime_orderOf_dvd_card' 2 h2_dvd
      let z : H := z₀.1
      have hz_cent : z ∈ Subgroup.center H := z₀.2
      have hz_ord : orderOf z = 2 := by
        rw [← Subgroup.orderOf_mk z z₀.2]
        exact hz₀_ord
      let N : Subgroup H := Subgroup.zpowers z
      have hN_norm : N.Normal :=
        ⟨fun a ha g ↦ by
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
          have hcomm : Commute g z := Subgroup.mem_center_iff.mp hz_cent g
          have hconj : g * z ^ k * g⁻¹ = z ^ k := by
            rw [(hcomm.zpow_right k).eq, mul_assoc, mul_inv_cancel, mul_one]
          rw [hconj]
          exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩
      have hN_card : Nat.card N = 2 := by
        rw [Nat.card_zpowers, hz_ord]
      have hquot_lt : Nat.card (H ⧸ N) < n := by
        have hprod := Subgroup.card_eq_card_quotient_mul_card_subgroup N
        rw [hcard, hN_card] at hprod
        have hq_pos : 0 < Nat.card (H ⧸ N) := Nat.card_pos
        nlinarith
      let π : _root_.MonoidAlgebra R H →+* _root_.MonoidAlgebra R (H ⧸ N) :=
        _root_.MonoidAlgebra.mapDomainRingHom R (QuotientGroup.mk' N)
      have hπd_coeff : ∀ q : H ⧸ N, (π d).coeff q ∈ Ring.jacobson R := by
        intro q
        have hπd_eq : π d =
            ∑ g ∈ d.coeff.support, single (QuotientGroup.mk' N g) (d.coeff g) := by
          conv_lhs => rw [← d.sum_coeff_single]
          simp [π, Finsupp.sum]
        have hsum_mem : ∀ s : Finset H,
            (∑ g ∈ s, single (QuotientGroup.mk' N g) (d.coeff g)).coeff q ∈ Ring.jacobson R := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert g s hg ihs =>
            rw [Finset.sum_insert hg, coeff_add, Finsupp.add_apply]
            refine (Ring.jacobson R).add_mem ?_ ihs
            simp only [coeff_single, Finsupp.single_apply]
            split_ifs
            · exact hd g
            · exact (Ring.jacobson R).zero_mem
        rw [hπd_eq]
        exact hsum_mem d.coeff.support
      obtain ⟨m, hm⟩ := ih (Nat.card (H ⧸ N)) hquot_lt rfl h2nil hJ (hH.to_quotient N) hπd_coeff
      have hdm_ker : d ^ m ∈ RingHom.ker π := by
        rw [RingHom.mem_ker, map_pow, hm]
      have hker_le : RingHom.ker π ≤
          Ideal.span ({single z (1 : R) - 1} : Set (_root_.MonoidAlgebra R H)) := by
        rw [TauCeti.MonoidAlgebra.ker_mapDomainRingHom_eq_span R (QuotientGroup.mk' N),
          Ideal.span_le]
        rintro _ ⟨⟨k, hk⟩, rfl⟩
        rw [QuotientGroup.ker_mk' N] at hk
        exact single_sub_one_mem_span_zpowers z hk
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (hker_le hdm_ker)
      obtain ⟨k, hk⟩ := h2nil
      have hz2 : z ^ 2 = 1 := by
        rw [← hz_ord]
        exact pow_orderOf_eq_one z
      have hcomm_zy : Commute y (single z (1 : R) - 1) :=
        (commute_single_sub_one_of_mem_center hz_cent y).symm
      refine ⟨m * (2 * k), ?_⟩
      rw [pow_mul, ← hy, hcomm_zy.mul_pow, single_sub_one_pow_two_mul_eq_zero hk hz2, mul_zero]

private lemma isNilpotent_of_coeff_mem_jacobson_of_isLocallyFinite
    {R G : Type*} [Ring R] [Group G] [TauCeti.Group.IsLocallyFinite G]
    (h2nil : IsNilpotent (2 : R)) (hJ : ∀ x ∈ Ring.jacobson R, IsNilpotent x)
    (hG : IsPGroup 2 G) {d : _root_.MonoidAlgebra R G}
    (hd : ∀ g : G, d.coeff g ∈ Ring.jacobson R) : IsNilpotent d := by
  classical
  let H : Subgroup G := Subgroup.closure (d.coeff.support : Set G)
  have hH_fin : Finite H := TauCeti.Group.IsLocallyFinite.finite_closure_finset d.coeff.support
  have hH_p : IsPGroup 2 H := hG.to_subgroup H
  let ι : _root_.MonoidAlgebra R H →+* _root_.MonoidAlgebra R G :=
    _root_.MonoidAlgebra.mapDomainRingHom R H.subtype
  let dH : _root_.MonoidAlgebra R H :=
    ∑ g ∈ d.coeff.support.attach,
      single ⟨g.1, Subgroup.subset_closure (Finset.mem_coe.mpr g.2)⟩ (d.coeff g.1)
  have hdH_eq : ι dH = d := by
    simp only [ι, dH, map_sum, mapDomainRingHom_apply, mapDomain_single]
    conv_rhs => rw [← d.sum_coeff_single]
    exact Finset.sum_attach d.coeff.support fun g ↦ single g (d.coeff g)
  have hdH_coeff : ∀ h : H, dH.coeff h ∈ Ring.jacobson R := by
    intro h
    have hcoeff_eq : dH.coeff h = d.coeff h.1 := by
      have h1 : (ι dH).coeff h.1 = dH.coeff h := by
        change (Finsupp.mapDomain H.subtype dH.coeff) h.1 = dH.coeff h
        rw [Finsupp.mapDomain_apply, Finsupp.sum]
        by_cases hmem : h ∈ dH.coeff.support
        · rw [Finset.sum_eq_single h]
          · exact Finsupp.single_eq_same
          · intro a _ hne
            exact Finsupp.single_eq_of_ne (fun heq ↦ hne (Subtype.ext heq.symm))
          · intro hnot
            exact absurd hmem hnot
        · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hmem]
          intro a ha
          exact Finsupp.single_eq_of_ne (fun heq ↦ hmem (Subtype.ext heq ▸ ha))
      rw [← h1, hdH_eq]
    rw [hcoeff_eq]
    exact hd h.1
  obtain ⟨N, hN⟩ := isNilpotent_of_coeff_mem_jacobson_card (Nat.card H) rfl h2nil hJ hH_p hdH_coeff
  exact ⟨N, by rw [← hdH_eq, ← map_pow, hN, map_zero]⟩

private lemma single_one_mem_center_of_mem_center {R G : Type*} [Ring R] [Group G] {c : R}
    (hc : c ∈ Subring.center R) : single (1 : G) c ∈ Subring.center (_root_.MonoidAlgebra R G) := by
  refine Subring.mem_center_iff.mpr fun y ↦ ?_
  induction y using _root_.MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]
  | single g r =>
    rw [single_mul_single, single_mul_single, mul_one, one_mul,
      (Subring.mem_center_iff.mp hc r).symm]

/-- Over a CUNC-ring `R` and a locally finite `2`-group `G`, every idempotent `e` of
`MonoidAlgebra R G` equals `MonoidAlgebra.single 1 (TauCeti.MonoidAlgebra.augmentation R G e)`
(i.e. lies in `R`). -/
theorem eq_single_one_augmentation_of_isIdempotentElem {R G : Type*} [Ring R]
    [Ring.IsCUNCRing R] [Group G] [TauCeti.Group.IsLocallyFinite G] (hG : IsPGroup 2 G)
    {e : _root_.MonoidAlgebra R G} (he : IsIdempotentElem e) :
    e = single (1 : G) (MonoidAlgebra.augmentation R G e) := by
  let J : Ideal R := Ring.jacobson R
  obtain ⟨hJ, _, _⟩ := Ring.isCUNCRing_iff_jacobson_isNil_and_quotient.mp ‹Ring.IsCUNCRing R›
  have h2nil : IsNilpotent (2 : R) := Ring.IsCUNCRing.isNilpotent_two
  have h2J : (2 : R) ∈ J := @PaperLib.Ring.IsUURing.two_mem_jacobson R _ inferInstance
  have h2_quot : (2 : R ⧸ J) = 0 := by
    rw [← Nat.cast_two, ← map_natCast (Ideal.Quotient.mk J) 2, Ideal.Quotient.eq_zero_iff_mem]
    exact h2J
  let ψ : _root_.MonoidAlgebra R G →+* _root_.MonoidAlgebra (R ⧸ J) G :=
    _root_.MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk J)
  have haug_comm : ∀ z : _root_.MonoidAlgebra R G,
      MonoidAlgebra.augmentation (R ⧸ J) G (ψ z) =
        Ideal.Quotient.mk J (MonoidAlgebra.augmentation R G z) := by
    intro z
    induction z using _root_.MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single g r => simp [ψ]
  let ebar : _root_.MonoidAlgebra (R ⧸ J) G := ψ e
  let a0 : R ⧸ J := MonoidAlgebra.augmentation (R ⧸ J) G ebar
  let e0bar : _root_.MonoidAlgebra (R ⧸ J) G := single (1 : G) a0
  have hebar_idem : IsIdempotentElem ebar := he.map ψ
  have ha0_idem : IsIdempotentElem a0 :=
    hebar_idem.map (MonoidAlgebra.augmentation (R ⧸ J) G)
  have he0bar_idem : IsIdempotentElem e0bar := by
    change single (1 : G) a0 * single (1 : G) a0 = single (1 : G) a0
    rw [single_mul_single, one_mul, ha0_idem.eq]
  have hRJ_ab : Ring.IsIdempotentCentral (R ⧸ J) :=
    (Ring.IsCUNCRing.quotient_of_isNil J hJ).toIsIdempotentCentral
  have he0bar_cent : e0bar ∈ Subring.center (_root_.MonoidAlgebra (R ⧸ J) G) :=
    single_one_mem_center_of_mem_center
      (@Ring.IsIdempotentCentral.mem_subring_center (R ⧸ J) _ hRJ_ab a0 ha0_idem)
  have hdiff_ker : e0bar - ebar ∈
      RingHom.ker (MonoidAlgebra.augmentation (R ⧸ J) G) := by
    rw [RingHom.mem_ker, map_sub]
    have haug_e0bar : MonoidAlgebra.augmentation (R ⧸ J) G e0bar = a0 :=
      MonoidAlgebra.augmentation_single (R ⧸ J) (1 : G) a0
    rw [haug_e0bar, sub_self]
  have h2_quot_nil : IsNilpotent (2 : R ⧸ J) := h2_quot ▸ IsNilpotent.zero
  have hdiff_nil : IsNilpotent (e0bar - ebar) :=
    PaperLib.MonoidAlgebra.isNilpotent_mem_ker_augmentation_of_isLocallyFinite_of_isPGroup
      h2_quot_nil hG hdiff_ker
  have he0bar_unc : PaperLib.Ring.IsUniquelyNilCleanElement e0bar :=
    (PaperLib.IsIdempotentElem.isUniquelyNilCleanElement_iff_mem_center he0bar_idem).mpr
      he0bar_cent
  obtain ⟨u0, _, huniq_bar⟩ := PaperLib.Ring.isUniquelyNilCleanElement_iff.mp he0bar_unc
  have he0bar_u0 : e0bar = u0 :=
    huniq_bar e0bar ⟨he0bar_idem, by rw [sub_self]; exact IsNilpotent.zero⟩
  have hebar_u0 : ebar = u0 := huniq_bar ebar ⟨hebar_idem, hdiff_nil⟩
  have hebar_eq : ebar = e0bar := hebar_u0.trans he0bar_u0.symm
  let e0 : _root_.MonoidAlgebra R G := single (1 : G) (MonoidAlgebra.augmentation R G e)
  have hψ_e0 : ψ e0 = e0bar := by
    change _root_.MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk J)
      (single (1 : G) (MonoidAlgebra.augmentation R G e)) = single (1 : G) a0
    rw [mapRingHom_single]
    congr 1
    exact (haug_comm e).symm
  have hψ_sub : ψ (e - e0) = 0 := by
    rw [map_sub, hψ_e0, sub_eq_zero]
    exact hebar_eq
  have hd_coeff : ∀ g : G, (e - e0).coeff g ∈ J := by
    intro g
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hc0 : (ψ (e - e0)).coeff g = 0 := by
      rw [hψ_sub, coeff_zero, Finsupp.zero_apply]
    simpa only [ψ, coeff_mapRingHom] using hc0
  have hd_nil : IsNilpotent (e - e0) :=
    isNilpotent_of_coeff_mem_jacobson_of_isLocallyFinite h2nil hJ hG hd_coeff
  have ha_idem : IsIdempotentElem (MonoidAlgebra.augmentation R G e) :=
    he.map (MonoidAlgebra.augmentation R G)
  have he0_idem : IsIdempotentElem e0 := by
    change single (1 : G) _ * single (1 : G) _ = single (1 : G) _
    rw [single_mul_single, one_mul, ha_idem.eq]
  have he0_cent : e0 ∈ Subring.center (_root_.MonoidAlgebra R G) :=
    single_one_mem_center_of_mem_center
      (@Ring.IsIdempotentCentral.mem_subring_center R _ inferInstance _ ha_idem)
  have he0_unc : PaperLib.Ring.IsUniquelyNilCleanElement e0 :=
    (PaperLib.IsIdempotentElem.isUniquelyNilCleanElement_iff_mem_center he0_idem).mpr he0_cent
  obtain ⟨v0, _, huniq⟩ := PaperLib.Ring.isUniquelyNilCleanElement_iff.mp he0_unc
  have he0_v0 : e0 = v0 := huniq e0 ⟨he0_idem, by rw [sub_self]; exact IsNilpotent.zero⟩
  have he_v0 : e = v0 := huniq e ⟨he, by simpa only [neg_sub] using hd_nil.neg⟩
  exact he_v0.trans he0_v0.symm

/-- Over a CUNC-ring `R` and a locally finite `2`-group `G`, `MonoidAlgebra R G` is abelian
(`Ring.IsIdempotentCentral`). -/
theorem isIdempotentCentral_of_isCUNCRing_of_isLocallyFinite_of_isPGroup_two
    {R G : Type*} [Ring R] [Ring.IsCUNCRing R] [Group G] [TauCeti.Group.IsLocallyFinite G]
    (hG : IsPGroup 2 G) : Ring.IsIdempotentCentral (_root_.MonoidAlgebra R G) :=
  Ring.isIdempotentCentral_iff.mpr fun e he ↦ by
    rw [eq_single_one_augmentation_of_isIdempotentElem hG he]
    exact single_one_mem_center_of_mem_center
      (@Ring.IsIdempotentCentral.mem_subring_center R _ inferInstance _
        (he.map (MonoidAlgebra.augmentation R G)))

/-- If `R` is a CUNC-ring and `G` is a locally finite `2`-group, then `MonoidAlgebra R G` is a
CUNC-ring. -/
theorem isCUNCRing_of_isCUNCRing_of_isLocallyFinite_of_isPGroup_two
    {R G : Type*} [Ring R] [Ring.IsCUNCRing R] [Group G] [TauCeti.Group.IsLocallyFinite G]
    (hG : IsPGroup 2 G) : Ring.IsCUNCRing (_root_.MonoidAlgebra R G) := by
  have hab : Ring.IsIdempotentCentral (_root_.MonoidAlgebra R G) :=
    isIdempotentCentral_of_isCUNCRing_of_isLocallyFinite_of_isPGroup_two hG
  have huu : PaperLib.Ring.IsUURing (_root_.MonoidAlgebra R G) :=
    PaperLib.MonoidAlgebra.isUURing_of_isLocallyFinite_of_isPGroup_two hG
  exact Ring.isCUNCRing_of_isIdempotentCentral_of_isUURing

/-- **Characterization of Locally Finite CUNC Group Rings**: for any nontrivial associative unital
ring `R` and any locally finite group `G`, `MonoidAlgebra R G` is a CUNC-ring if and only if `R`
is a CUNC-ring and `G` is a `2`-group. -/
theorem isCUNCRing_iff_of_isLocallyFinite {R G : Type*} [Ring R] [Nontrivial R] [Group G]
    [TauCeti.Group.IsLocallyFinite G] :
    Ring.IsCUNCRing (_root_.MonoidAlgebra R G) ↔ Ring.IsCUNCRing R ∧ IsPGroup 2 G :=
  ⟨isCUNCRing_and_isPGroup_two_of_isCUNCRing,
    fun ⟨_, hG⟩ ↦ isCUNCRing_of_isCUNCRing_of_isLocallyFinite_of_isPGroup_two hG⟩

/-- Unconditional characterization of locally finite CUNC group rings over an arbitrary ring `R`
(allowing `Subsingleton R`): `MonoidAlgebra R G` is a CUNC-ring if and only if `R` is a CUNC-ring
and either `R` is a subsingleton or `G` is a `2`-group. -/
theorem isCUNCRing_iff_of_isLocallyFinite_unconditional {R G : Type*} [Ring R] [Group G]
    [TauCeti.Group.IsLocallyFinite G] :
    Ring.IsCUNCRing (_root_.MonoidAlgebra R G) ↔
      Ring.IsCUNCRing R ∧ (Subsingleton R ∨ IsPGroup 2 G) := by
  refine ⟨isCUNCRing_and_subsingleton_or_isPGroup_two_of_isCUNCRing, ?_⟩
  rintro ⟨_, hsub | hG⟩
  · have : Subsingleton (_root_.MonoidAlgebra R G) := inferInstance
    infer_instance
  · exact isCUNCRing_of_isCUNCRing_of_isLocallyFinite_of_isPGroup_two hG

end LocallyFinite

/-! ### 4. Intended-Domain Non-Vacuity Witnesses and Sharpness Examples -/

section Witnesses

/-- Intended-domain witness: over the non-reduced CUNC-ring `ZMod 4` and the non-abelian finite
`2`-group `DihedralGroup 4` (order `8 = 2 ^ 3`), the group ring `MonoidAlgebra (ZMod 4)
(DihedralGroup 4)` is a nontrivial, noncommutative, non-reduced CUNC-ring. -/
theorem isCUNCRing_zmod_four_dihedral_four :
    Nontrivial (_root_.MonoidAlgebra (ZMod 4) (DihedralGroup 4)) ∧
      Ring.IsCUNCRing (_root_.MonoidAlgebra (ZMod 4) (DihedralGroup 4)) ∧
      (∃ x y : _root_.MonoidAlgebra (ZMod 4) (DihedralGroup 4), x * y ≠ y * x) ∧
      ¬ IsReduced (_root_.MonoidAlgebra (ZMod 4) (DihedralGroup 4)) := by
  have _ : Nontrivial (ZMod 4) := Ring.isStronglyNilCleanRing_zmod_four.1
  have _ : Ring.IsCUNCRing (ZMod 4) := ZMod.instIsCUNCRingTwoPow 2
  have h2G : IsPGroup 2 (DihedralGroup 4) := by
    refine IsPGroup.of_card (n := 3) ?_
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    norm_num
  have hc : Ring.IsCUNCRing (_root_.MonoidAlgebra (ZMod 4) (DihedralGroup 4)) :=
    isCUNCRing_of_isCUNCRing_of_isLocallyFinite_of_isPGroup_two h2G
  have hnoncomm : ∃ x y : _root_.MonoidAlgebra (ZMod 4) (DihedralGroup 4), x * y ≠ y * x := by
    refine ⟨single (DihedralGroup.r 1) 1, single (DihedralGroup.sr 0) 1, fun h ↦ ?_⟩
    rw [single_mul_single, single_mul_single, one_mul] at h
    have hg : DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr 0 =
        DihedralGroup.sr 0 * DihedralGroup.r 1 := by
      have hcoeff := congrArg
        (fun f : _root_.MonoidAlgebra (ZMod 4) (DihedralGroup 4) ↦
          f.coeff (DihedralGroup.r 1 * DihedralGroup.sr 0)) h
      simp only [coeff_single] at hcoeff
      by_cases h1 : DihedralGroup.sr 0 * DihedralGroup.r 1 =
          DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr 0
      · exact h1.symm
      · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm h1)] at hcoeff
        exact absurd hcoeff one_ne_zero
    have hval := congrArg (fun x : DihedralGroup 4 ↦ match x with
      | DihedralGroup.r i => i
      | DihedralGroup.sr i => i) hg
    simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, zero_sub] at hval
    exact absurd hval (by decide)
  have hnotred : ¬ IsReduced (_root_.MonoidAlgebra (ZMod 4) (DihedralGroup 4)) := by
    intro hred
    have hq : IsNilpotent (single (1 : DihedralGroup 4) (2 : ZMod 4)) :=
      ⟨2, by
        rw [single_pow, one_pow, show (2 : ZMod 4) ^ 2 = 0 by decide, single_zero]⟩
    have h0 := hred.eq_zero _ hq
    have hc0 := congrArg (fun f : _root_.MonoidAlgebra (ZMod 4) (DihedralGroup 4) ↦ f.coeff 1) h0
    simp only [coeff_single, Finsupp.single_eq_same, coeff_zero, Finsupp.zero_apply] at hc0
    exact absurd hc0 (by decide)
  exact ⟨inferInstance, hc, hnoncomm, hnotred⟩

/-- Infinite-dimensional intended-domain witness: over the commutative CUNC polynomial ring
`(ZMod 4)[X]` and `DihedralGroup 4`, `MonoidAlgebra (ZMod 4)[X] (DihedralGroup 4)` is a CUNC-ring
with infinitely many linearly independent elements. -/
theorem isCUNCRing_polynomial_zmod_four_dihedral_four :
    Nontrivial (_root_.MonoidAlgebra (ZMod 4)[X] (DihedralGroup 4)) ∧
      Ring.IsCUNCRing (_root_.MonoidAlgebra (ZMod 4)[X] (DihedralGroup 4)) := by
  have _ : Nontrivial (ZMod 4) := Ring.isStronglyNilCleanRing_zmod_four.1
  have _ : Ring.IsCUNCRing (ZMod 4) := ZMod.instIsCUNCRingTwoPow 2
  have h2G : IsPGroup 2 (DihedralGroup 4) := by
    refine IsPGroup.of_card (n := 3) ?_
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    norm_num
  exact ⟨inferInstance, isCUNCRing_of_isCUNCRing_of_isLocallyFinite_of_isPGroup_two h2G⟩

/-- Sharpness of the `2`-group hypothesis in Theorem 4.4: over `ZMod 2` and the locally finite
group `Multiplicative (ZMod 3)` of order `3`, `MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 3))`
is not a CUNC-ring. -/
theorem not_isCUNCRing_zmod_two_multiplicative_zmod_three :
    ¬ Ring.IsCUNCRing (_root_.MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 3))) := by
  intro hc
  obtain ⟨_, h2⟩ := isCUNCRing_and_isPGroup_two_of_isCUNCRing hc
  exact PaperLib.MonoidAlgebra.exists_not_isNilpotent_mem_ker_augmentation_zmod_two_zmod_three.2.1
    h2

/-- Sharpness of `[Nontrivial R]` in Lemma 4.2 and Theorem 4.4: over the trivial ring `PUnit`,
`MonoidAlgebra PUnit (Multiplicative (ZMod 3))` is a CUNC-ring even though
`Multiplicative (ZMod 3)` is not a `2`-group. -/
theorem isCUNCRing_punit_multiplicative_zmod_three_and_not_isPGroup_two :
    Ring.IsCUNCRing (_root_.MonoidAlgebra PUnit (Multiplicative (ZMod 3))) ∧
      ¬ IsPGroup 2 (Multiplicative (ZMod 3)) :=
  ⟨inferInstance,
    PaperLib.MonoidAlgebra.exists_not_isNilpotent_mem_ker_augmentation_zmod_two_zmod_three.2.1⟩

end Witnesses

end MonoidAlgebra

end arxiv_2307_16237

end Papers
