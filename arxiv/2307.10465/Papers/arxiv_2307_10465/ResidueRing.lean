module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paola D'Aquino, Angus Macintyre,
   "Commutative unital rings elementarily equivalent to prescribed product rings",
   arXiv:2307.10465, https://arxiv.org/abs/2307.10465, DOI:
   https://doi.org/10.4064/fm232-8-2023. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.Basic
public import Papers.arxiv_2307_10465.ArithmeticBasic
public import Papers.arxiv_2307_10465.Defs
public import TauCeti.RingTheory.GrothendieckRing

/-!
# Residue Rings `M / nM` of Models of Peano Arithmetic

This module formalizes the algebraic structure of residue rings `M / nM` of a compatible model
`M ⊨ peanoTheory` from D'Aquino–Macintyre (*Commutative unital rings elementarily equivalent to
prescribed product rings*, `arXiv:2307.10465`):

1. The associated ring `PAIntRing M := Algebra.GrothendieckAddGroup M`, the residue ring
   `PAQuotRing M n := PAIntRing M ⧸ Ideal.span {ofRingHom n}`, canonical quotient map `paQuotMk`,
   and canonical representatives `paQuotRep` in `[0, n - 1]`.
2. The modular arithmetic commutative ring `IntervalResidue M n` on `{a : M // a < n}` and the
   canonical ring isomorphism `paQuotRingEquivInterval : PAQuotRing M n ≃+* IntervalResidue M n`.
3. Canonical reduction homomorphisms `paQuotProj : PAQuotRing M n →+* PAQuotRing M q` for `q ∣ n`,
   characterization of units, and proof that `PAQuotRing M q` is a local ring (hence has connected
   prime spectrum) whenever `q` is a prime power.
4. Complete characterization of idempotents `IdemBool (PAQuotRing M n)`, the bijection
   `atomIdemEquivMaxPrimePowers : AtomIdem (PAQuotRing M n) ≃ maxPrimePowers n`, atomicity
   (`hasAxiom1_paQuotRing`), and the stalk isomorphism
   `paQuotStalkEquiv : Stalk (PAQuotRing M n) e.1 ≃+* PAQuotRing M q_e` compatible with
   `stalkMap` and `paQuotProj`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_10465

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula FirstOrder.Arithmetic
open Algebra (GrothendieckAddGroup)

/-! ### 1. Associated Ring `M•`, Quotient Ring `M• / nM•`, and Canonical Representatives -/

section QuotientBasic

/-- The associated commutative ring `M•` obtained by adjoining additive inverses to a commutative
semiring `M`. -/
abbrev PAIntRing (M : Type*) [CommSemiring M] := GrothendieckAddGroup M

/-- The residue ring `M• / nM•` of a commutative semiring `M` modulo `n`. -/
abbrev PAQuotRing (M : Type*) [CommSemiring M] (n : M) :=
  PAIntRing M ⧸ Ideal.span {(GrothendieckAddGroup.ofRingHom n : PAIntRing M)}

/-- The canonical semiring homomorphism from `M` into `PAQuotRing M n`. -/
noncomputable def paQuotMk {M : Type*} [CommSemiring M] (n : M) : M →+* PAQuotRing M n :=
  (Ideal.Quotient.mk _).comp GrothendieckAddGroup.ofRingHom

/-- Unfolding identity for `paQuotMk`. -/
theorem paQuotMk_def {M : Type*} [CommSemiring M] (n : M) :
    paQuotMk n = (Ideal.Quotient.mk _).comp GrothendieckAddGroup.ofRingHom := by rfl

/-- Evaluation of `paQuotMk` on an element of `M`. -/
theorem paQuotMk_apply {M : Type*} [CommSemiring M] (n a : M) :
    paQuotMk n a = Ideal.Quotient.mk _ (GrothendieckAddGroup.of a) := by
  rw [paQuotMk_def, RingHom.comp_apply]
  exact congrArg (Ideal.Quotient.mk _) (GrothendieckAddGroup.ofRingHom_apply a)

/-- Canonical reduction homomorphism `PAQuotRing M n →+* PAQuotRing M q` whenever `q ∣ n`. -/
noncomputable def paQuotProj {M : Type*} [CommSemiring M] {q n : M} (hqn : q ∣ n) :
    PAQuotRing M n →+* PAQuotRing M q :=
  Ideal.Quotient.factor <| by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    rcases hqn with ⟨k, rfl⟩
    exact ⟨GrothendieckAddGroup.ofRingHom k, by rw [map_mul]⟩

/-- Unfolding identity for `paQuotProj` on quotient classes. -/
theorem paQuotProj_mk {M : Type*} [CommSemiring M] {q n : M} (hqn : q ∣ n) (x : PAIntRing M) :
    paQuotProj hqn (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x :=
  Ideal.Quotient.factor_mk _ x

/-- Compatibility of `paQuotProj` with `paQuotMk`. -/
@[simp]
theorem paQuotProj_paQuotMk {M : Type*} [CommSemiring M] {q n : M} (hqn : q ∣ n) (a : M) :
    paQuotProj hqn (paQuotMk n a) = paQuotMk q a := by
  rw [paQuotMk_apply, paQuotProj_mk, paQuotMk_apply]

/-- Every canonical reduction homomorphism `paQuotProj` is surjective. -/
theorem paQuotProj_surjective {M : Type*} [CommSemiring M] {q n : M} (hqn : q ∣ n) :
    Function.Surjective (paQuotProj hqn) :=
  Ideal.Quotient.factor_surjective _

/-- Composition of two canonical reduction homomorphisms is the composite reduction. -/
theorem paQuotProj_comp {M : Type*} [CommSemiring M] {q₁ q₂ n : M}
    (h12 : q₁ ∣ q₂) (h2n : q₂ ∣ n) (x : PAQuotRing M n) :
    paQuotProj h12 (paQuotProj h2n x) = paQuotProj (dvd_trans h12 h2n) x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [paQuotProj_mk, paQuotProj_mk, paQuotProj_mk]

end QuotientBasic

section PAQuotRingTheory

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
  [M ⊨ FirstOrder.Arithmetic.peanoTheory]

omit [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Every prime power is strictly greater than `1`. -/
theorem IsPrimePowerM.one_lt {q : M} (hq : IsPrimePowerM q) : 1 < q :=
  (isPrimePowerM_iff.mp hq).1

/-- Every prime power is nonzero. -/
theorem IsPrimePowerM.ne_zero {q : M} (hq : IsPrimePowerM q) : q ≠ 0 :=
  ne_of_gt (lt_of_le_of_lt (pa_zero_le 1) hq.one_lt)

omit [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- A maximal prime power dividing `n` is in particular a prime power. -/
theorem IsMaxPrimePowerDvd.isPrimePowerM {q n : M} (hq : IsMaxPrimePowerDvd q n) :
    IsPrimePowerM q :=
  (isMaxPrimePowerDvd_iff.mp hq).1

omit [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- A maximal prime power dividing `n` divides `n`. -/
theorem IsMaxPrimePowerDvd.dvd {q n : M} (hq : IsMaxPrimePowerDvd q n) : q ∣ n :=
  (isMaxPrimePowerDvd_iff.mp hq).2.1

omit [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Membership in `maxPrimePowers n` yields `IsMaxPrimePowerDvd`. -/
theorem maxPrimePowers_spec {n : M} (q : maxPrimePowers n) : IsMaxPrimePowerDvd q.1 n :=
  mem_maxPrimePowers_iff.mp q.2

omit [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Every element of `maxPrimePowers n` is a prime power. -/
theorem maxPrimePowers_isPrimePowerM {n : M} (q : maxPrimePowers n) : IsPrimePowerM q.1 :=
  (maxPrimePowers_spec q).isPrimePowerM

omit [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Every element of `maxPrimePowers n` divides `n`. -/
theorem maxPrimePowers_dvd {n : M} (q : maxPrimePowers n) : q.1 ∣ n :=
  (maxPrimePowers_spec q).dvd

/-- Additive cancellation in `M` makes `GrothendieckAddGroup.of : M → PAIntRing M` injective. -/
theorem of_eq_of_iff {a b : M} :
    (GrothendieckAddGroup.of a : PAIntRing M) = GrothendieckAddGroup.of b ↔ a = b := by
  constructor
  · intro h
    have : IsCancelAdd M :=
      { add_left_cancel := fun _ _ _ h' ↦ pa_add_left_cancel h'
        add_right_cancel := fun _ _ _ h' ↦ pa_add_right_cancel h' }
    exact GrothendieckAddGroup.of_injective h
  · rintro rfl; rfl

/-- Membership of a difference `of a - of b` in the ideal generated by `ofRingHom n` is
equivalent to congruence modulo `n`. -/
theorem of_sub_of_mem_span_iff {a b n : M} (hn : n ≠ 0) :
    (GrothendieckAddGroup.of a - GrothendieckAddGroup.of b : PAIntRing M) ∈
      Ideal.span {(GrothendieckAddGroup.ofRingHom n : PAIntRing M)} ↔
      paMod a n = paMod b n := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨c, d, rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of z
    have heq : (GrothendieckAddGroup.of (a + n * d) : PAIntRing M) =
        GrothendieckAddGroup.of (b + n * c) := by
      rw [map_add, map_add, ← GrothendieckAddGroup.of_mul_of, ← GrothendieckAddGroup.of_mul_of]
      rw [GrothendieckAddGroup.ofRingHom_apply, mul_sub] at hz
      have h1 : (GrothendieckAddGroup.of a : PAIntRing M) - GrothendieckAddGroup.of b =
          GrothendieckAddGroup.of n * GrothendieckAddGroup.of c -
          GrothendieckAddGroup.of n * GrothendieckAddGroup.of d := hz
      calc
        (GrothendieckAddGroup.of a : PAIntRing M) +
            GrothendieckAddGroup.of n * GrothendieckAddGroup.of d
          = (GrothendieckAddGroup.of a - GrothendieckAddGroup.of b) +
              GrothendieckAddGroup.of b +
              GrothendieckAddGroup.of n * GrothendieckAddGroup.of d := by abel
        _ = (GrothendieckAddGroup.of n * GrothendieckAddGroup.of c -
              GrothendieckAddGroup.of n * GrothendieckAddGroup.of d) +
              GrothendieckAddGroup.of b +
              GrothendieckAddGroup.of n * GrothendieckAddGroup.of d := by rw [h1]
        _ = GrothendieckAddGroup.of b +
              GrothendieckAddGroup.of n * GrothendieckAddGroup.of c := by abel
    have hab : a + n * d = b + n * c := of_eq_of_iff.mp heq
    have hmod := congrArg (fun t ↦ paMod t n) hab
    simpa only [paMod_add_mul] using hmod
  · intro hmod
    refine ⟨GrothendieckAddGroup.of (paDiv a n) - GrothendieckAddGroup.of (paDiv b n), ?_⟩
    have ha : n * paDiv a n + paMod a n = a := paDiv_add_paMod a hn
    have hb : n * paDiv b n + paMod b n = b := paDiv_add_paMod b hn
    have hab : a + n * paDiv b n = b + n * paDiv a n := by
      calc
        a + n * paDiv b n = (n * paDiv a n + paMod a n) + n * paDiv b n := by rw [ha]
        _ = (n * paDiv b n + paMod b n) + n * paDiv a n := by rw [hmod]; ac_rfl
        _ = b + n * paDiv a n := by rw [hb]
    have hof : (GrothendieckAddGroup.of a : PAIntRing M) +
        GrothendieckAddGroup.of n * GrothendieckAddGroup.of (paDiv b n) =
        GrothendieckAddGroup.of b +
        GrothendieckAddGroup.of n * GrothendieckAddGroup.of (paDiv a n) := by
      rw [GrothendieckAddGroup.of_mul_of, GrothendieckAddGroup.of_mul_of,
        ← map_add, ← map_add, hab]
    rw [GrothendieckAddGroup.ofRingHom_apply, mul_sub, sub_eq_sub_iff_add_eq_add, hof, add_comm]

/-- Equality in `PAQuotRing M n` corresponds to equality of remainders modulo `n`. -/
theorem paQuotMk_eq_iff {n : M} (hn : n ≠ 0) {a b : M} :
    paQuotMk n a = paQuotMk n b ↔ paMod a n = paMod b n := by
  rw [paQuotMk_apply, paQuotMk_apply, Ideal.Quotient.eq, of_sub_of_mem_span_iff hn]

/-- Reducing modulo `n` does not change the image in `PAQuotRing M n`. -/
@[simp]
theorem paQuotMk_paMod {n : M} (hn : n ≠ 0) (a : M) :
    paQuotMk n (paMod a n) = paQuotMk n a :=
  (paQuotMk_eq_iff hn).mpr (paMod_paMod a n)

/-- An element of `M` vanishes in `PAQuotRing M n` if and only if `n` divides it. -/
theorem paQuotMk_eq_zero_iff {n : M} (hn : n ≠ 0) {a : M} :
    paQuotMk n a = 0 ↔ n ∣ a := by
  rw [← map_zero (paQuotMk n), paQuotMk_eq_iff hn, zero_paMod, dvd_iff_paMod_eq_zero]

/-- Negation of `paQuotMk n b` in `PAQuotRing M n` is represented by `paSub n (paMod b n)`. -/
theorem neg_paQuotMk {n : M} (hn : n ≠ 0) (b : M) :
    -paQuotMk n b = paQuotMk n (paSub n (paMod b n)) := by
  apply neg_eq_of_add_eq_zero_right
  rw [← paQuotMk_paMod hn b, ← map_add, paSub_add_cancel (le_of_lt (paMod_lt b hn)),
    paQuotMk_eq_zero_iff hn]

/-- Every element of `PAQuotRing M n` has a unique representative in `M` strictly less than `n`. -/
theorem existsUnique_lt_paQuotMk_eq {n : M} (hn : n ≠ 0) (x : PAQuotRing M n) :
    ∃! a : M, a < n ∧ paQuotMk n a = x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a, b, rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of y
  have hmk : Ideal.Quotient.mk _
      ((GrothendieckAddGroup.of a : PAIntRing M) - GrothendieckAddGroup.of b) =
      paQuotMk n (paMod (a + paSub n (paMod b n)) n) := by
    rw [map_sub, ← paQuotMk_apply, ← paQuotMk_apply, sub_eq_add_neg, neg_paQuotMk hn b,
      ← map_add, paQuotMk_paMod hn]
  refine ⟨paMod (a + paSub n (paMod b n)) n, ⟨paMod_lt _ hn, hmk.symm⟩, ?_⟩
  rintro a' ⟨ha', hmk'⟩
  have hmod : paMod a' n = paMod (paMod (a + paSub n (paMod b n)) n) n :=
    (paQuotMk_eq_iff hn).mp (hmk'.trans hmk)
  rwa [paMod_eq_self_of_lt ha', paMod_paMod] at hmod

/-- The canonical representative in `[0, n - 1]` of an element of `PAQuotRing M n`. -/
noncomputable def paQuotRep {n : M} (hn : n ≠ 0) (x : PAQuotRing M n) : M :=
  (existsUnique_lt_paQuotMk_eq hn x).choose

/-- The canonical representative `paQuotRep hn x` is strictly less than `n`. -/
@[simp]
theorem paQuotRep_lt {n : M} (hn : n ≠ 0) (x : PAQuotRing M n) :
    paQuotRep hn x < n :=
  (existsUnique_lt_paQuotMk_eq hn x).choose_spec.1.1

/-- Mapping `paQuotRep hn x` back to `PAQuotRing M n` recovers `x`. -/
@[simp]
theorem paQuotMk_paQuotRep {n : M} (hn : n ≠ 0) (x : PAQuotRing M n) :
    paQuotMk n (paQuotRep hn x) = x :=
  (existsUnique_lt_paQuotMk_eq hn x).choose_spec.1.2

/-- The canonical representative of `paQuotMk n a` is `paMod a n`. -/
@[simp]
theorem paQuotRep_paQuotMk {n : M} (hn : n ≠ 0) (a : M) :
    paQuotRep hn (paQuotMk n a) = paMod a n :=
  (existsUnique_lt_paQuotMk_eq hn (paQuotMk n a)).unique
    ⟨paQuotRep_lt hn _, paQuotMk_paQuotRep hn _⟩
    ⟨paMod_lt a hn, paQuotMk_paMod hn a⟩

/-- If `a < n`, then `paQuotRep hn (paQuotMk n a) = a`. -/
theorem paQuotRep_paQuotMk_of_lt {n : M} (hn : n ≠ 0) {a : M} (ha : a < n) :
    paQuotRep hn (paQuotMk n a) = a := by
  rw [paQuotRep_paQuotMk hn a, paMod_eq_self_of_lt ha]

/-- The canonical representative of `0` is `0`. -/
@[simp]
theorem paQuotRep_zero {n : M} (hn : n ≠ 0) :
    paQuotRep hn (0 : PAQuotRing M n) = 0 := by
  rw [← map_zero (paQuotMk n), paQuotRep_paQuotMk hn, zero_paMod]

/-- The canonical representative of `1` is `paMod 1 n`. -/
@[simp]
theorem paQuotRep_one {n : M} (hn : n ≠ 0) :
    paQuotRep hn (1 : PAQuotRing M n) = paMod 1 n := by
  rw [← map_one (paQuotMk n), paQuotRep_paQuotMk hn]

/-- Addition of canonical representatives is modular addition. -/
theorem paQuotRep_add {n : M} (hn : n ≠ 0) (x y : PAQuotRing M n) :
    paQuotRep hn (x + y) = paMod (paQuotRep hn x + paQuotRep hn y) n := by
  rw [← paQuotMk_paQuotRep hn x, ← paQuotMk_paQuotRep hn y, ← map_add,
    paQuotRep_paQuotMk hn, paQuotRep_paQuotMk hn, paQuotRep_paQuotMk hn, paMod_add_paMod]

/-- Multiplication of canonical representatives is modular multiplication. -/
theorem paQuotRep_mul {n : M} (hn : n ≠ 0) (x y : PAQuotRing M n) :
    paQuotRep hn (x * y) = paMod (paQuotRep hn x * paQuotRep hn y) n := by
  rw [← paQuotMk_paQuotRep hn x, ← paQuotMk_paQuotRep hn y, ← map_mul,
    paQuotRep_paQuotMk hn, paQuotRep_paQuotMk hn, paQuotRep_paQuotMk hn, paMod_mul_paMod]

/-- Negation of a canonical representative is modular subtraction from `n`. -/
theorem paQuotRep_neg {n : M} (hn : n ≠ 0) (x : PAQuotRing M n) :
    paQuotRep hn (-x) = paMod (paSub n (paQuotRep hn x)) n := by
  conv_lhs => rw [← paQuotMk_paQuotRep hn x]
  rw [neg_paQuotMk hn, paQuotRep_paQuotMk hn, paMod_eq_self_of_lt (paQuotRep_lt hn x)]

/-- Taking canonical representatives is injective. -/
theorem paQuotRep_injective {n : M} (hn : n ≠ 0) :
    Function.Injective (paQuotRep hn) := by
  intro x y h
  rw [← paQuotMk_paQuotRep hn x, ← paQuotMk_paQuotRep hn y, h]

end PAQuotRingTheory

/-! ### 2. Modular Ring Structure on `[0, n - 1]` and Isomorphism -/

/-- The bounded interval `[0, n - 1]` in `M`, carrying modular arithmetic modulo `n`. -/
@[ext]
structure IntervalResidue (M : Type*) [LinearOrder M] (n : M) where
  /-- The underlying element of `M`. -/
  val : M
  /-- The strict upper bound `val < n`. -/
  lt : val < n

section PAQuotRingTheory

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
  [M ⊨ FirstOrder.Arithmetic.peanoTheory]

/-- The canonical map `x ↦ paQuotMk n x.val` on `IntervalResidue M n` is injective. -/
theorem intervalResidue_mk_injective {n : M} (hn : n ≠ 0) :
    Function.Injective (fun x : IntervalResidue M n ↦ paQuotMk n x.val) := by
  intro x y h
  have hmod := (paQuotMk_eq_iff hn).mp h
  rw [paMod_eq_self_of_lt x.lt, paMod_eq_self_of_lt y.lt] at hmod
  exact IntervalResidue.ext hmod

/-- The modular commutative ring structure on `IntervalResidue M n` for `n ≠ 0`. -/
noncomputable instance instCommRingIntervalResidue {n : M} [Fact (n ≠ 0)] :
    CommRing (IntervalResidue M n) :=
  let hn : n ≠ 0 := Fact.out
  let _ : Zero (IntervalResidue M n) := ⟨⟨0, pa_pos_of_ne_zero hn⟩⟩
  let _ : One (IntervalResidue M n) := ⟨⟨paMod 1 n, paMod_lt 1 hn⟩⟩
  let _ : Add (IntervalResidue M n) := ⟨fun x y ↦ ⟨paMod (x.val + y.val) n, paMod_lt _ hn⟩⟩
  let _ : Mul (IntervalResidue M n) := ⟨fun x y ↦ ⟨paMod (x.val * y.val) n, paMod_lt _ hn⟩⟩
  let _ : Neg (IntervalResidue M n) := ⟨fun x ↦ ⟨paMod (paSub n x.val) n, paMod_lt _ hn⟩⟩
  have hzero : paQuotMk n (0 : IntervalResidue M n).val = 0 := map_zero (paQuotMk n)
  have hone : paQuotMk n (1 : IntervalResidue M n).val = 1 := by
    change paQuotMk n (paMod 1 n) = 1
    rw [paQuotMk_paMod hn, map_one]
  have hadd : ∀ x y : IntervalResidue M n,
      paQuotMk n (x + y).val = paQuotMk n x.val + paQuotMk n y.val :=
    fun x y ↦ by
      change paQuotMk n (paMod (x.val + y.val) n) = paQuotMk n x.val + paQuotMk n y.val
      rw [paQuotMk_paMod hn, map_add]
  have hmul : ∀ x y : IntervalResidue M n,
      paQuotMk n (x * y).val = paQuotMk n x.val * paQuotMk n y.val :=
    fun x y ↦ by
      change paQuotMk n (paMod (x.val * y.val) n) = paQuotMk n x.val * paQuotMk n y.val
      rw [paQuotMk_paMod hn, map_mul]
  have hneg : ∀ x : IntervalResidue M n, paQuotMk n (-x).val = -paQuotMk n x.val := fun x ↦ by
    change paQuotMk n (paMod (paSub n x.val) n) = -paQuotMk n x.val
    rw [paQuotMk_paMod hn, neg_paQuotMk hn, paMod_eq_self_of_lt x.lt]
  { zero := 0
    one := 1
    add := (· + ·)
    mul := (· * ·)
    neg := (- ·)
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := fun a b c ↦ intervalResidue_mk_injective hn <| by
      simp only [hadd, add_assoc]
    zero_add := fun a ↦ intervalResidue_mk_injective hn <| by
      simp only [hadd, hzero, zero_add]
    add_zero := fun a ↦ intervalResidue_mk_injective hn <| by
      simp only [hadd, hzero, add_zero]
    add_comm := fun a b ↦ intervalResidue_mk_injective hn <| by
      simp only [hadd, add_comm]
    neg_add_cancel := fun a ↦ intervalResidue_mk_injective hn <| by
      simp only [hadd, hneg, hzero, neg_add_cancel]
    mul_assoc := fun a b c ↦ intervalResidue_mk_injective hn <| by
      simp only [hmul, mul_assoc]
    zero_mul := fun a ↦ intervalResidue_mk_injective hn <| by
      simp only [hmul, hzero, zero_mul]
    mul_zero := fun a ↦ intervalResidue_mk_injective hn <| by
      simp only [hmul, hzero, mul_zero]
    one_mul := fun a ↦ intervalResidue_mk_injective hn <| by
      simp only [hmul, hone, one_mul]
    mul_one := fun a ↦ intervalResidue_mk_injective hn <| by
      simp only [hmul, hone, mul_one]
    left_distrib := fun a b c ↦ intervalResidue_mk_injective hn <| by
      simp only [hmul, hadd, left_distrib]
    right_distrib := fun a b c ↦ intervalResidue_mk_injective hn <| by
      simp only [hmul, hadd, right_distrib]
    mul_comm := fun a b ↦ intervalResidue_mk_injective hn <| by
      simp only [hmul, mul_comm] }

/-- Underlying value of `0` in `IntervalResidue M n`. -/
@[simp]
theorem intervalResidue_val_zero {n : M} [Fact (n ≠ 0)] :
    (0 : IntervalResidue M n).val = 0 := by rfl

/-- Underlying value of `1` in `IntervalResidue M n`. -/
@[simp]
theorem intervalResidue_val_one {n : M} [Fact (n ≠ 0)] :
    (1 : IntervalResidue M n).val = paMod 1 n := by rfl

/-- Underlying value of a sum in `IntervalResidue M n`. -/
@[simp]
theorem intervalResidue_val_add {n : M} [Fact (n ≠ 0)] (x y : IntervalResidue M n) :
    (x + y).val = paMod (x.val + y.val) n := by rfl

/-- Underlying value of a product in `IntervalResidue M n`. -/
@[simp]
theorem intervalResidue_val_mul {n : M} [Fact (n ≠ 0)] (x y : IntervalResidue M n) :
    (x * y).val = paMod (x.val * y.val) n := by rfl

/-- Underlying value of a negation in `IntervalResidue M n`. -/
@[simp]
theorem intervalResidue_val_neg {n : M} [Fact (n ≠ 0)] (x : IntervalResidue M n) :
    (-x).val = paMod (paSub n x.val) n := by rfl

/-- The canonical ring isomorphism between `PAQuotRing M n` and the modular arithmetic ring
`IntervalResidue M n` on `[0, n - 1]`. -/
noncomputable def paQuotRingEquivInterval (n : M) [Fact (n ≠ 0)] :
    PAQuotRing M n ≃+* IntervalResidue M n where
  toFun x := ⟨paQuotRep Fact.out x, paQuotRep_lt Fact.out x⟩
  invFun y := paQuotMk n y.val
  left_inv x := paQuotMk_paQuotRep Fact.out x
  right_inv y := IntervalResidue.ext (paQuotRep_paQuotMk_of_lt Fact.out y.lt)
  map_mul' x y := IntervalResidue.ext (paQuotRep_mul Fact.out x y)
  map_add' x y := IntervalResidue.ext (paQuotRep_add Fact.out x y)

/-- Underlying value of `paQuotRingEquivInterval n x`. -/
@[simp]
theorem paQuotRingEquivInterval_apply_val (n : M) [Fact (n ≠ 0)] (x : PAQuotRing M n) :
    (paQuotRingEquivInterval n x).val = paQuotRep Fact.out x := by rfl

/-- Evaluation of `(paQuotRingEquivInterval n).symm`. -/
@[simp]
theorem paQuotRingEquivInterval_symm_apply (n : M) [Fact (n ≠ 0)] (y : IntervalResidue M n) :
    (paQuotRingEquivInterval n).symm y = paQuotMk n y.val := by rfl

/-! ### 3. Units, Prime-Power Local Rings, and Connectedness -/

/-- For `1 < q`, the residue ring `PAQuotRing M q` is nontrivial. -/
theorem paQuotRing_nontrivial_of_one_lt {q : M} (hq : 1 < q) :
    Nontrivial (PAQuotRing M q) := by
  have hq0 : q ≠ 0 := ne_of_gt (lt_of_le_of_lt (pa_zero_le 1) hq)
  refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
  rw [← map_one (paQuotMk q), paQuotMk_eq_zero_iff hq0] at h10
  exact ne_of_gt hq (pa_eq_one_of_dvd_one h10)

/-- For `1 < q`, an element `paQuotMk q a` is a unit in `PAQuotRing M q` if and only if `a` and `q`
are coprime in `M`. -/
theorem isUnit_paQuotMk_iff_isCoprimeM {q : M} (hq : 1 < q) (a : M) :
    IsUnit (paQuotMk q a) ↔ IsCoprimeM a q := by
  have hq0 : q ≠ 0 := ne_of_gt (lt_of_le_of_lt (pa_zero_le 1) hq)
  constructor
  · rintro ⟨u, hu⟩
    rw [isCoprimeM_iff]
    intro d hda hdq
    let b : M := paQuotRep hq0 (u⁻¹ : (PAQuotRing M q)ˣ).1
    have hab : paQuotMk q (a * b) = paQuotMk q 1 := by
      rw [map_mul, ← hu, paQuotMk_paQuotRep hq0, Units.mul_inv, map_one]
    have hmod : paMod (a * b) q = 1 := by
      have h := (paQuotMk_eq_iff hq0).mp hab
      rwa [paMod_eq_self_of_lt hq] at h
    have hdiv : q * paDiv (a * b) q + 1 = a * b := by
      simpa [hmod] using paDiv_add_paMod (a * b) hq0
    have hd1 : d ∣ 1 :=
      pa_dvd_of_add_dvd (dvd_mul_of_dvd_left hdq _) (hdiv ▸ dvd_mul_of_dvd_left hda _)
    exact pa_eq_one_of_dvd_one hd1
  · intro hcop
    obtain ⟨b, _, hb⟩ := exists_mul_paMod_eq_one_of_isCoprimeM hq hcop
    have hmul : paQuotMk q a * paQuotMk q b = 1 := by
      rw [← map_mul, ← map_one (paQuotMk q), paQuotMk_eq_iff hq0, mul_comm a b, hb,
        paMod_eq_self_of_lt hq]
    exact ⟨⟨paQuotMk q a, paQuotMk q b, hmul, by rw [mul_comm, hmul]⟩, rfl⟩

private lemma isCoprimeM_primePower_iff_not_dvd {p q a : M}
    (hq : IsPrimePowerM q) (hp : IsPrimeM p) (hpq : p ∣ q) :
    IsCoprimeM a q ↔ ¬ p ∣ a := by
  have hq0 : q ≠ 0 := hq.ne_zero
  constructor
  · intro hcop hpa
    exact ne_of_gt (isPrimeM_iff.mp hp).1 ((isCoprimeM_iff.mp hcop) p hpa hpq)
  · intro hnd
    rw [isCoprimeM_iff]
    intro d hda hdq
    by_contra hd1
    have hd0 : d ≠ 0 := fun h0 ↦ hq0 (zero_dvd_iff.mp (h0 ▸ hdq))
    have hd_gt : 1 < d := lt_of_le_of_ne (pa_one_le_of_pos (pa_pos_of_ne_zero hd0)) (Ne.symm hd1)
    obtain ⟨r, hr, hrd⟩ := exists_prime_dvd hd_gt
    obtain ⟨_, p', _, _, huniq⟩ := isPrimePowerM_iff.mp hq
    have hrp : r = p := (huniq r hr (dvd_trans hrd hdq)).trans (huniq p hp hpq).symm
    exact hnd (hrp ▸ dvd_trans hrd hda)

/-- For every prime power `q` in `M`, the residue ring `PAQuotRing M q` is a local ring. -/
theorem isLocalRing_paQuotRing_of_isPrimePowerM {q : M} (hq : IsPrimePowerM q) :
    IsLocalRing (PAQuotRing M q) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have : Nontrivial (PAQuotRing M q) := paQuotRing_nontrivial_of_one_lt hq.one_lt
  obtain ⟨_, p, hp, hpq, _⟩ := isPrimePowerM_iff.mp hq
  refine IsLocalRing.of_nonunits_add ?_
  intro x y hx hy hxy
  have hpx : p ∣ paQuotRep hq0 x := by
    by_contra hnd
    exact hx <| by
      rw [← paQuotMk_paQuotRep hq0 x, isUnit_paQuotMk_iff_isCoprimeM hq.one_lt,
        isCoprimeM_primePower_iff_not_dvd hq hp hpq]
      exact hnd
  have hpy : p ∣ paQuotRep hq0 y := by
    by_contra hnd
    exact hy <| by
      rw [← paQuotMk_paQuotRep hq0 y, isUnit_paQuotMk_iff_isCoprimeM hq.one_lt,
        isCoprimeM_primePower_iff_not_dvd hq hp hpq]
      exact hnd
  have hsum : ¬ IsUnit (paQuotMk q (paQuotRep hq0 x + paQuotRep hq0 y)) := by
    rw [isUnit_paQuotMk_iff_isCoprimeM hq.one_lt, isCoprimeM_primePower_iff_not_dvd hq hp hpq,
      not_not]
    exact dvd_add hpx hpy
  rw [map_add, paQuotMk_paQuotRep hq0, paQuotMk_paQuotRep hq0] at hsum
  exact hsum hxy

/-- For every prime power `q` in `M`, the prime spectrum of `PAQuotRing M q` is connected. -/
theorem connectedSpace_primeSpectrum_paQuotRing_of_isPrimePowerM {q : M} (hq : IsPrimePowerM q) :
    ConnectedSpace (PrimeSpectrum (PAQuotRing M q)) := by
  have : IsLocalRing (PAQuotRing M q) := isLocalRing_paQuotRing_of_isPrimePowerM hq
  exact connectedSpace_primeSpectrum_of_isLocalRing' (PAQuotRing M q)

/-! ### 4. Idempotents, Atoms, Atomicity, and Stalk Isomorphism -/

/-- Two elements of `PAQuotRing M n` are equal if and only if they have the same image under
`paQuotProj` at every maximal prime power dividing `n`. -/
theorem paQuotRing_eq_iff_forall_paQuotProj {n : M} (hn : n ≠ 0) {x y : PAQuotRing M n} :
    x = y ↔ ∀ q : M, (hq : IsMaxPrimePowerDvd q n) →
      paQuotProj hq.dvd x = paQuotProj hq.dvd y := by
  constructor
  · rintro rfl _ _; rfl
  · intro h
    rw [← paQuotMk_paQuotRep hn x, ← paQuotMk_paQuotRep hn y, paQuotMk_eq_iff hn,
      paMod_eq_iff_forall_isMaxPrimePowerDvd hn]
    intro q hq
    have hq0 : q ≠ 0 := hq.isPrimePowerM.ne_zero
    have hproj := h q hq
    rw [← paQuotMk_paQuotRep hn x, ← paQuotMk_paQuotRep hn y,
      paQuotProj_paQuotMk, paQuotProj_paQuotMk, paQuotMk_eq_iff hq0] at hproj
    exact hproj

/-- An element of `PAQuotRing M n` is idempotent if and only if its reduction modulo every maximal
prime power dividing `n` is `0` or `1`. -/
theorem isIdempotentElem_paQuotRing_iff {n : M} (hn : n ≠ 0) (x : PAQuotRing M n) :
    IsIdempotentElem x ↔ ∀ q : M, (hq : IsMaxPrimePowerDvd q n) →
      paQuotProj hq.dvd x = 0 ∨ paQuotProj hq.dvd x = 1 := by
  constructor
  · intro hx q hq
    have : IsLocalRing (PAQuotRing M q) := isLocalRing_paQuotRing_of_isPrimePowerM hq.isPrimePowerM
    exact isIdempotentElem_eq_zero_or_one_of_isLocalRing (hx.map (paQuotProj hq.dvd))
  · intro h
    rw [IsIdempotentElem, paQuotRing_eq_iff_forall_paQuotProj hn]
    intro q hq
    rw [map_mul]
    rcases h q hq with h0 | h1
    · rw [h0, mul_zero]
    · rw [h1, mul_one]

/-- An element `paQuotMk n r` is idempotent in `PAQuotRing M n` if and only if `paMod r q` is `0`
or `1` for every maximal prime power `q` dividing `n`. -/
theorem isIdempotentElem_paQuotMk_iff {n : M} (hn : n ≠ 0) (r : M) :
    IsIdempotentElem (paQuotMk n r) ↔
      ∀ q : M, IsMaxPrimePowerDvd q n → paMod r q = 0 ∨ paMod r q = 1 := by
  rw [isIdempotentElem_paQuotRing_iff hn]
  refine forall_congr' fun q ↦ forall_congr' fun hq ↦ ?_
  have hq0 : q ≠ 0 := hq.isPrimePowerM.ne_zero
  rw [paQuotProj_paQuotMk, paQuotMk_eq_zero_iff hq0, dvd_iff_paMod_eq_zero,
    ← map_one (paQuotMk q), paQuotMk_eq_iff hq0, paMod_eq_self_of_lt hq.isPrimePowerM.one_lt]

omit [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- For a fixed `q : M`, the indicator function `x ↦ if x = q then 1 else 0` has a definable graph
over `{q}`. -/
private lemma definable₂_indicator_eq (q : M) :
    ({q} : Set M).Definable₂ Language.arithmetic
      {p : M × M | (if p.1 = q then (1 : M) else 0) = p.2} := by
  rw [Set.Definable₂, Set.definable_iff_exists_formula_sum]
  let tq : Language.arithmetic.Term ((({q} : Set M) ⊕ Fin 2) ⊕ Fin 0) :=
    Term.var (.inl (.inl ⟨q, Set.mem_singleton q⟩))
  let t0 : Language.arithmetic.Term ((({q} : Set M) ⊕ Fin 2) ⊕ Fin 0) :=
    Term.var (.inl (.inr 0))
  let t1 : Language.arithmetic.Term ((({q} : Set M) ⊕ Fin 2) ⊕ Fin 0) :=
    Term.var (.inl (.inr 1))
  refine ⟨((t0 =' tq) ⊓ (t1 =' 1)) ⊔ ((∼(t0 =' tq)) ⊓ (t1 =' 0)), ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.Realize, BoundedFormula.realize_sup,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, realize_one, realize_zero, tq, t0, t1]
  by_cases hv : v 0 = q
  · simp [hv, eq_comm]
  · simp [hv, eq_comm]

private lemma existsUnique_atomRep {n : M} (hn : n ≠ 0) (q : maxPrimePowers n) :
    ∃! u : M, u < n ∧ ∀ q' : M, IsMaxPrimePowerDvd q' n →
      paMod u q' = if q' = q.1 then 1 else 0 := by
  refine crt_maxPrimePowers (S := {q.1}) hn (definable₂_indicator_eq q.1) ?_
  intro q' hq'
  split_ifs
  · exact hq'.isPrimePowerM.one_lt
  · exact lt_of_le_of_lt (pa_zero_le 1) hq'.isPrimePowerM.one_lt

/-- The canonical atom idempotent of `PAQuotRing M n` supported at a maximal prime power
`q ∈ maxPrimePowers n`. -/
noncomputable def atomOfMaxPrimePower {n : M} (hn : n ≠ 0) (q : maxPrimePowers n) :
    IdemBool (PAQuotRing M n) :=
  mkIdem (paQuotMk n (existsUnique_atomRep hn q).choose) <|
    (isIdempotentElem_paQuotMk_iff hn _).mpr fun q' hq' ↦ by
      rw [(existsUnique_atomRep hn q).choose_spec.1.2 q' hq']
      split_ifs <;> simp

/-- `atomOfMaxPrimePower hn q` projects to `1` modulo `q`. -/
theorem paQuotProj_atomOfMaxPrimePower_self {n : M} (hn : n ≠ 0) (q : maxPrimePowers n) :
    paQuotProj (maxPrimePowers_dvd q) (atomOfMaxPrimePower hn q : PAQuotRing M n) = 1 := by
  have hq0 : q.1 ≠ 0 := (maxPrimePowers_isPrimePowerM q).ne_zero
  rw [atomOfMaxPrimePower, coe_mkIdem, paQuotProj_paQuotMk, ← map_one (paQuotMk q.1),
    paQuotMk_eq_iff hq0,
    (existsUnique_atomRep hn q).choose_spec.1.2 q.1 (maxPrimePowers_spec q),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    paMod_eq_self_of_lt (maxPrimePowers_isPrimePowerM q).one_lt]

/-- `atomOfMaxPrimePower hn q` projects to `0` modulo every other maximal prime power `q' ≠ q`. -/
theorem paQuotProj_atomOfMaxPrimePower_ne {n : M} (hn : n ≠ 0) {q q' : maxPrimePowers n}
    (hne : q' ≠ q) :
    paQuotProj (maxPrimePowers_dvd q') (atomOfMaxPrimePower hn q : PAQuotRing M n) = 0 := by
  have hq0 : q'.1 ≠ 0 := (maxPrimePowers_isPrimePowerM q').ne_zero
  have hne' : q'.1 ≠ q.1 := fun h ↦ hne (Subtype.ext h)
  rw [atomOfMaxPrimePower, coe_mkIdem, paQuotProj_paQuotMk, paQuotMk_eq_zero_iff hq0,
    dvd_iff_paMod_eq_zero,
    (existsUnique_atomRep hn q).choose_spec.1.2 q'.1 (maxPrimePowers_spec q'),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne')]

/-- Characterization of the Boolean order on `IdemBool (PAQuotRing M n)` via projections to
maximal prime powers. -/
theorem idemBool_le_iff_forall_paQuotProj {n : M} (hn : n ≠ 0)
    {e f : IdemBool (PAQuotRing M n)} :
    e ≤ f ↔ ∀ q : maxPrimePowers n,
      paQuotProj (maxPrimePowers_dvd q) (e : PAQuotRing M n) = 1 →
      paQuotProj (maxPrimePowers_dvd q) (f : PAQuotRing M n) = 1 := by
  have hle_mul : e ≤ f ↔ (e : PAQuotRing M n) * (f : PAQuotRing M n) = (e : PAQuotRing M n) := by
    rw [← inf_eq_left, Subtype.ext_iff, TauCeti.coe_centralIdempotents_inf]
  rw [hle_mul, paQuotRing_eq_iff_forall_paQuotProj hn]
  constructor
  · intro h q he1
    have hq := h q.1 (maxPrimePowers_spec q)
    rw [map_mul, he1, one_mul] at hq
    exact hq
  · intro h q hq
    rw [map_mul]
    rcases (isIdempotentElem_paQuotRing_iff hn (e : PAQuotRing M n)).mp
        (isIdempotentElem_coe e) q hq with he0 | he1
    · rw [he0, zero_mul]
    · rw [he1, h ⟨q, mem_maxPrimePowers_iff.mpr hq⟩ he1, mul_one]

/-- Every `atomOfMaxPrimePower hn q` is an atom of `IdemBool (PAQuotRing M n)`. -/
theorem isAtom_atomOfMaxPrimePower {n : M} (hn : n ≠ 0) (q : maxPrimePowers n) :
    IsAtom (atomOfMaxPrimePower hn q) := by
  have : Nontrivial (PAQuotRing M q.1) :=
    paQuotRing_nontrivial_of_one_lt (maxPrimePowers_isPrimePowerM q).one_lt
  constructor
  · intro hbot
    have h := congrArg (fun e : IdemBool (PAQuotRing M n) ↦
      paQuotProj (maxPrimePowers_dvd q) (e : PAQuotRing M n)) hbot
    rw [paQuotProj_atomOfMaxPrimePower_self hn q, TauCeti.coe_centralIdempotents_bot,
      map_zero] at h
    exact one_ne_zero h
  · intro b hb
    have hle := (idemBool_le_iff_forall_paQuotProj hn).mp hb.le
    have hproj_zero : ∀ q' : maxPrimePowers n,
        paQuotProj (maxPrimePowers_dvd q') (b : PAQuotRing M n) = 0 := by
      intro q'
      rcases (isIdempotentElem_paQuotRing_iff hn (b : PAQuotRing M n)).mp
          (isIdempotentElem_coe b) q'.1 (maxPrimePowers_spec q') with hb0 | hb1
      · exact hb0
      · by_cases hqq' : q' = q
        · subst hqq'
          have hge : atomOfMaxPrimePower hn q' ≤ b :=
            (idemBool_le_iff_forall_paQuotProj hn).mpr fun q'' h1 ↦ by
              by_cases hne : q'' = q'
              · exact hne ▸ hb1
              · have : Nontrivial (PAQuotRing M q''.1) :=
                  paQuotRing_nontrivial_of_one_lt (maxPrimePowers_isPrimePowerM q'').one_lt
                rw [paQuotProj_atomOfMaxPrimePower_ne hn hne] at h1
                exact absurd h1 zero_ne_one
          exact absurd hge hb.not_ge
        · have h1 := hle q' hb1
          have : Nontrivial (PAQuotRing M q'.1) :=
            paQuotRing_nontrivial_of_one_lt (maxPrimePowers_isPrimePowerM q').one_lt
          rw [paQuotProj_atomOfMaxPrimePower_ne hn hqq'] at h1
          exact absurd h1 zero_ne_one
    apply Subtype.ext
    rw [TauCeti.coe_centralIdempotents_bot, paQuotRing_eq_iff_forall_paQuotProj hn]
    intro q' hq'
    rw [map_zero]
    exact hproj_zero ⟨q', mem_maxPrimePowers_iff.mpr hq'⟩

private lemma atomOfMaxPrimePower_bijective {n : M} (hn : n ≠ 0) :
    Function.Bijective (fun q : maxPrimePowers n ↦
      (⟨atomOfMaxPrimePower hn q, isAtom_atomOfMaxPrimePower hn q⟩ :
        AtomIdem (PAQuotRing M n))) := by
  constructor
  · intro q₁ q₂ h
    by_contra hne
    have : Nontrivial (PAQuotRing M q₁.1) :=
      paQuotRing_nontrivial_of_one_lt (maxPrimePowers_isPrimePowerM q₁).one_lt
    have hval := congrArg (fun e : AtomIdem (PAQuotRing M n) ↦
      paQuotProj (maxPrimePowers_dvd q₁) (e.1 : PAQuotRing M n)) h
    rw [paQuotProj_atomOfMaxPrimePower_self hn q₁,
      paQuotProj_atomOfMaxPrimePower_ne hn hne] at hval
    exact one_ne_zero hval
  · intro e
    have hne_bot : (e.1 : PAQuotRing M n) ≠ 0 := by
      intro h0
      exact e.2.1 (Subtype.ext (by rw [TauCeti.coe_centralIdempotents_bot]; exact h0))
    have hex : ∃ q : maxPrimePowers n,
        paQuotProj (maxPrimePowers_dvd q) (e.1 : PAQuotRing M n) = 1 := by
      by_contra hall
      push Not at hall
      apply hne_bot
      rw [paQuotRing_eq_iff_forall_paQuotProj hn]
      intro q hq
      rw [map_zero]
      rcases (isIdempotentElem_paQuotRing_iff hn (e.1 : PAQuotRing M n)).mp
          (isIdempotentElem_coe e.1) q hq with h0 | h1
      · exact h0
      · exact absurd h1 (hall ⟨q, mem_maxPrimePowers_iff.mpr hq⟩)
    obtain ⟨q, hq1⟩ := hex
    refine ⟨q, Subtype.ext ?_⟩
    have hle : atomOfMaxPrimePower hn q ≤ e.1 :=
      (idemBool_le_iff_forall_paQuotProj hn).mpr fun q' h1 ↦ by
        by_cases hqq' : q' = q
        · exact hqq' ▸ hq1
        · have : Nontrivial (PAQuotRing M q'.1) :=
            paQuotRing_nontrivial_of_one_lt (maxPrimePowers_isPrimePowerM q').one_lt
          rw [paQuotProj_atomOfMaxPrimePower_ne hn hqq'] at h1
          exact absurd h1 zero_ne_one
    exact (e.2.le_iff.mp hle).resolve_left (isAtom_atomOfMaxPrimePower hn q).1

/-- The canonical bijection between the atoms of `IdemBool (PAQuotRing M n)` and the maximal
prime powers dividing `n`. -/
noncomputable def atomIdemEquivMaxPrimePowers {n : M} (hn : n ≠ 0) :
    AtomIdem (PAQuotRing M n) ≃ maxPrimePowers n :=
  (Equiv.ofBijective _ (atomOfMaxPrimePower_bijective hn)).symm

/-- The inverse of `atomIdemEquivMaxPrimePowers` sends `q` to `atomOfMaxPrimePower hn q`. -/
@[simp]
theorem atomIdemEquivMaxPrimePowers_symm_val {n : M} (hn : n ≠ 0) (q : maxPrimePowers n) :
    ((atomIdemEquivMaxPrimePowers hn).symm q).1 = atomOfMaxPrimePower hn q := by rfl

/-- Every atom `e` of `PAQuotRing M n` projects to `1` modulo its associated maximal prime power
`q_e`. -/
theorem paQuotProj_atom_self {n : M} (hn : n ≠ 0) (e : AtomIdem (PAQuotRing M n)) :
    paQuotProj (maxPrimePowers_dvd (atomIdemEquivMaxPrimePowers hn e)) (e.1 : PAQuotRing M n) =
      1 := by
  obtain ⟨q, rfl⟩ := (atomIdemEquivMaxPrimePowers hn).symm.surjective e
  rw [Equiv.apply_symm_apply, atomIdemEquivMaxPrimePowers_symm_val]
  exact paQuotProj_atomOfMaxPrimePower_self hn q

/-- Every atom `e` of `PAQuotRing M n` projects to `0` modulo every maximal prime power
`q' ≠ q_e`. -/
theorem paQuotProj_atom_ne {n : M} (hn : n ≠ 0) (e : AtomIdem (PAQuotRing M n))
    {q' : maxPrimePowers n} (hne : q' ≠ atomIdemEquivMaxPrimePowers hn e) :
    paQuotProj (maxPrimePowers_dvd q') (e.1 : PAQuotRing M n) = 0 := by
  obtain ⟨q, rfl⟩ := (atomIdemEquivMaxPrimePowers hn).symm.surjective e
  rw [Equiv.apply_symm_apply] at hne
  rw [atomIdemEquivMaxPrimePowers_symm_val]
  exact paQuotProj_atomOfMaxPrimePower_ne hn hne

/-- An atom `e` lies below an idempotent `r` if and only if `r` projects to `1` modulo `q_e`. -/
theorem atom_le_idem_iff_paQuotProj_eq_one {n : M} (hn : n ≠ 0)
    (e : AtomIdem (PAQuotRing M n)) (r : IdemBool (PAQuotRing M n)) :
    e.1 ≤ r ↔
      paQuotProj (maxPrimePowers_dvd (atomIdemEquivMaxPrimePowers hn e))
        (r : PAQuotRing M n) = 1 := by
  rw [idemBool_le_iff_forall_paQuotProj hn]
  constructor
  · intro h
    exact h (atomIdemEquivMaxPrimePowers hn e) (paQuotProj_atom_self hn e)
  · intro hr q' h1
    by_cases hqq' : q' = atomIdemEquivMaxPrimePowers hn e
    · exact hqq' ▸ hr
    · have : Nontrivial (PAQuotRing M q'.1) :=
        paQuotRing_nontrivial_of_one_lt (maxPrimePowers_isPrimePowerM q').one_lt
      rw [paQuotProj_atom_ne hn e hqq'] at h1
      exact absurd h1 zero_ne_one

/-- An atom `e` lies below an idempotent `r` if and only if `paMod (paQuotRep hn r) q_e = 1`. -/
theorem atom_le_idem_iff_paMod_rep_eq_one {n : M} (hn : n ≠ 0)
    (e : AtomIdem (PAQuotRing M n)) (r : IdemBool (PAQuotRing M n)) :
    e.1 ≤ r ↔
      paMod (paQuotRep hn (r : PAQuotRing M n)) (atomIdemEquivMaxPrimePowers hn e).1 = 1 := by
  rw [atom_le_idem_iff_paQuotProj_eq_one hn e r]
  let q := atomIdemEquivMaxPrimePowers hn e
  have hq0 : q.1 ≠ 0 := (maxPrimePowers_isPrimePowerM q).ne_zero
  conv_lhs => rw [← paQuotMk_paQuotRep hn (r : PAQuotRing M n)]
  rw [paQuotProj_paQuotMk, ← map_one (paQuotMk q.1), paQuotMk_eq_iff hq0,
    paMod_eq_self_of_lt (maxPrimePowers_isPrimePowerM q).one_lt]

/-- **Axiom 1 for `PAQuotRing M n`**: the Boolean algebra of idempotents of `PAQuotRing M n` is
atomic for every `n ≠ 0`. -/
theorem hasAxiom1_paQuotRing {n : M} (hn : n ≠ 0) : HasAxiom1 (PAQuotRing M n) := by
  rw [hasAxiom1_iff]
  refine ⟨fun r ↦ ?_⟩
  by_cases hr : r = ⊥
  · exact Or.inl hr
  · right
    have hr0 : (r : PAQuotRing M n) ≠ 0 := fun h0 ↦
      hr (Subtype.ext (by rw [TauCeti.coe_centralIdempotents_bot]; exact h0))
    have hex : ∃ q : maxPrimePowers n,
        paQuotProj (maxPrimePowers_dvd q) (r : PAQuotRing M n) = 1 := by
      by_contra hall
      push Not at hall
      apply hr0
      rw [paQuotRing_eq_iff_forall_paQuotProj hn]
      intro q hq
      rw [map_zero]
      rcases (isIdempotentElem_paQuotRing_iff hn (r : PAQuotRing M n)).mp
          (isIdempotentElem_coe r) q hq with h0 | h1
      · exact h0
      · exact absurd h1 (hall ⟨q, mem_maxPrimePowers_iff.mpr hq⟩)
    obtain ⟨q, hq1⟩ := hex
    refine ⟨atomOfMaxPrimePower hn q, isAtom_atomOfMaxPrimePower hn q, ?_⟩
    exact (idemBool_le_iff_forall_paQuotProj hn).mpr fun q' h1 ↦ by
      by_cases hqq' : q' = q
      · exact hqq' ▸ hq1
      · have : Nontrivial (PAQuotRing M q'.1) :=
          paQuotRing_nontrivial_of_one_lt (maxPrimePowers_isPrimePowerM q').one_lt
        rw [paQuotProj_atomOfMaxPrimePower_ne hn hqq'] at h1
        exact absurd h1 zero_ne_one

private lemma stalkMap_surjective {R : Type*} [CommRing R] (e : IdemBool R) :
    Function.Surjective (stalkMap e) := by
  intro z
  obtain ⟨q, rfl⟩ := (quotStalkEquivStalk e).surjective z
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨r, (quotStalkEquivStalk_mk e r).symm⟩

private noncomputable def paQuotStalkEquivAux {n : M} (hn : n ≠ 0)
    (e : IdemBool (PAQuotRing M n)) (q : maxPrimePowers n)
    (hself : paQuotProj (maxPrimePowers_dvd q) (e : PAQuotRing M n) = 1)
    (hne : ∀ q' : maxPrimePowers n, q' ≠ q →
      paQuotProj (maxPrimePowers_dvd q') (e : PAQuotRing M n) = 0) :
    Stalk (PAQuotRing M n) e ≃+* PAQuotRing M q.1 := by
  have hu : IsUnit (paQuotProj (maxPrimePowers_dvd q) (e : PAQuotRing M n)) := by
    rw [hself]; exact isUnit_one
  let f : Stalk (PAQuotRing M n) e →+* PAQuotRing M q.1 :=
    IsLocalization.Away.lift (x := (e : PAQuotRing M n)) (g := paQuotProj (maxPrimePowers_dvd q)) hu
  have hf : ∀ x : PAQuotRing M n, f (stalkMap e x) = paQuotProj (maxPrimePowers_dvd q) x :=
    fun x ↦ by
      rw [stalkMap_def]
      exact IsLocalization.Away.lift_eq (x := (e : PAQuotRing M n)) hu x
  refine RingEquiv.ofBijective f ⟨?_, ?_⟩
  · intro z₁ z₂ hz
    obtain ⟨x₁, rfl⟩ := stalkMap_surjective e z₁
    obtain ⟨x₂, rfl⟩ := stalkMap_surjective e z₂
    rw [hf, hf] at hz
    have hmul : (e : PAQuotRing M n) * x₁ = (e : PAQuotRing M n) * x₂ := by
      rw [paQuotRing_eq_iff_forall_paQuotProj hn]
      intro q' hq'
      rw [map_mul, map_mul]
      by_cases hqq' : (⟨q', mem_maxPrimePowers_iff.mpr hq'⟩ : maxPrimePowers n) = q
      · cases hqq'
        rw [hself, one_mul, one_mul, hz]
      · rw [hne ⟨q', mem_maxPrimePowers_iff.mpr hq'⟩ hqq', zero_mul, zero_mul]
    have hst := congrArg (stalkMap e) hmul
    simpa only [map_mul, stalkMap_self, one_mul] using hst
  · intro y
    obtain ⟨x, rfl⟩ := paQuotProj_surjective (maxPrimePowers_dvd q) y
    exact ⟨stalkMap e x, hf x⟩

private lemma paQuotStalkEquivAux_stalkMap {n : M} (hn : n ≠ 0)
    (e : IdemBool (PAQuotRing M n)) (q : maxPrimePowers n)
    (hself : paQuotProj (maxPrimePowers_dvd q) (e : PAQuotRing M n) = 1)
    (hne : ∀ q' : maxPrimePowers n, q' ≠ q →
      paQuotProj (maxPrimePowers_dvd q') (e : PAQuotRing M n) = 0)
    (x : PAQuotRing M n) :
    paQuotStalkEquivAux hn e q hself hne (stalkMap e x) = paQuotProj (maxPrimePowers_dvd q) x := by
  have hu : IsUnit (paQuotProj (maxPrimePowers_dvd q) (e : PAQuotRing M n)) := by
    rw [hself]; exact isUnit_one
  change IsLocalization.Away.lift (x := (e : PAQuotRing M n))
    (g := paQuotProj (maxPrimePowers_dvd q)) hu (stalkMap e x) =
    paQuotProj (maxPrimePowers_dvd q) x
  rw [stalkMap_def]
  exact IsLocalization.Away.lift_eq (x := (e : PAQuotRing M n)) hu x

/-- The canonical stalk ring isomorphism `(M / nM)_e ≃+* M / q_e M` for an atom `e` of
`PAQuotRing M n`. -/
noncomputable def paQuotStalkEquiv {n : M} (hn : n ≠ 0) (e : AtomIdem (PAQuotRing M n)) :
    Stalk (PAQuotRing M n) e.1 ≃+* PAQuotRing M (atomIdemEquivMaxPrimePowers hn e).1 :=
  paQuotStalkEquivAux hn e.1 (atomIdemEquivMaxPrimePowers hn e)
    (paQuotProj_atom_self hn e) (fun _ h ↦ paQuotProj_atom_ne hn e h)

/-- Compatibility of `paQuotStalkEquiv` with `stalkMap` and `paQuotProj`. -/
@[simp]
theorem paQuotStalkEquiv_stalkMap {n : M} (hn : n ≠ 0) (e : AtomIdem (PAQuotRing M n))
    (x : PAQuotRing M n) :
    paQuotStalkEquiv hn e (stalkMap e.1 x) =
      paQuotProj (maxPrimePowers_dvd (atomIdemEquivMaxPrimePowers hn e)) x :=
  paQuotStalkEquivAux_stalkMap hn e.1 (atomIdemEquivMaxPrimePowers hn e)
    (paQuotProj_atom_self hn e) (fun _ h ↦ paQuotProj_atom_ne hn e h) x

/-- The canonical stalk ring isomorphism `(M / nM)_{e_q} ≃+* M / qM` for a maximal prime power
`q ∈ maxPrimePowers n`. -/
noncomputable def paQuotStalkEquiv_of_maxPrimePower {n : M} (hn : n ≠ 0)
    (q : maxPrimePowers n) :
    Stalk (PAQuotRing M n) (atomOfMaxPrimePower hn q) ≃+* PAQuotRing M q.1 :=
  paQuotStalkEquivAux hn (atomOfMaxPrimePower hn q) q
    (paQuotProj_atomOfMaxPrimePower_self hn q)
    (fun _ h ↦ paQuotProj_atomOfMaxPrimePower_ne hn h)

/-- Compatibility of `paQuotStalkEquiv_of_maxPrimePower` with `stalkMap` and `paQuotProj`. -/
@[simp]
theorem paQuotStalkEquiv_of_maxPrimePower_stalkMap {n : M} (hn : n ≠ 0)
    (q : maxPrimePowers n) (x : PAQuotRing M n) :
    paQuotStalkEquiv_of_maxPrimePower hn q (stalkMap (atomOfMaxPrimePower hn q) x) =
      paQuotProj (maxPrimePowers_dvd q) x :=
  paQuotStalkEquivAux_stalkMap hn (atomOfMaxPrimePower hn q) q
    (paQuotProj_atomOfMaxPrimePower_self hn q)
    (fun _ h ↦ paQuotProj_atomOfMaxPrimePower_ne hn h) x

end PAQuotRingTheory

end Papers.arxiv_2307_10465
