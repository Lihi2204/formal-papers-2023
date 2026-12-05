module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suk-Geun Hwang, Woo Jeon, Ki-Bong Nam, Tung
   T. Nguyen, "A Note on Finite Number Rings", arXiv:2312.01019,
   https://arxiv.org/abs/2312.01019v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Suk-Geun Hwang, Woo Jeon, Ki-Bong Nam,
and Tung T. Nguyen, "A Note on Finite Number Rings", arXiv:2312.01019 (v1),
https://arxiv.org/abs/2312.01019v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2312_01019/README.md.
-/

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2312_01019.Defs

import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Field.ULift
import Mathlib.Data.Nat.Squarefree
import TauCeti.FieldTheory.Finite.RootsOfUnity
import TauCeti.FieldTheory.Kummer.Capelli

/-!
# Radical Extensions and Binomial Polynomials over Finite Fields

Formalization of Section 3 of Hwang, Jeon, Nam, and Nguyen,
*A Note on Finite Number Rings* (`arXiv:2312.01019v1`, lines 600–680), studying Galois theory of
finite fields, equal-degree factorization of `X ^ m - C r`, product decompositions of radical
extensions `F[r^{1/m}]`, irreducibility criteria via power maps, enumeration of irreducible
binomials, and the squarefree reduction when roots of unity are absent.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2312_01019`:

- **Frobenius automorphism and finite-field Galois groups**:
  `frobeniusAut`, `frobeniusAut_def`, `frobeniusAut_apply`,
  `frobeniusAut_eq_powMap`, `frobeniusAut_pow_apply`,
  `orderOf_frobeniusAut`, `zpowers_frobeniusAut_eq_top`,
  `galoisGroup_generated_by_frobeniusAut`.
- **Multiplicative order modulo `b` and in algebraic extensions**:
  `natOrdMod`, `natOrdMod_def`, `intOrdMod`, `intOrdMod_def`, `intOrdMod_natCast`,
  `isLeast_natOrdMod`, `isLeast_intOrdMod`,
  `isLeast_orderOf_of_isAlgebraic`, `isLeast_orderOf`.
- **Equal-degree factorization of `X ^ m - C r`**:
  `isLeast_natOrdMod_orderOf_mul`,
  `equal_degree_factorization_X_pow_sub_C`,
  `exists_prod_irreducible_X_pow_sub_C`.
- **Isomorphism of `RadicalExtension F m r` with a product of finite fields**:
  `RadicalExtension.nonempty_algEquiv_pi_of_finrank`,
  `RadicalExtension.nonempty_ringEquiv_pi_of_finrank`,
  `RadicalExtension.exists_finiteField_algEquiv_pi`.
- **Power-map irreducibility criteria**:
  `irreducible_X_pow_sub_C_iff_forall_dvd_notMem_range_powMap`,
  `irreducible_X_pow_sub_C_of_isPrimitiveRoot`,
  `irreducible_X_pow_sub_C_of_zpowers_eq_top`,
  `irreducible_X_pow_sub_C_iff_of_prime`.
- **Counting irreducible binomials and squarefree non-root-of-unity collapse**:
  `existsUnique_radical_part_natCard_sub_one`,
  `natCard_units_irreducible_X_pow_sub_C`,
  `natCard_irreducible_X_pow_sub_C`,
  `counterexample_counting_m_eq_one`,
  `not_irreducible_X_pow_sub_C_of_squarefree_of_not_exists_isPrimitiveRoot`,
  `natCard_irreducible_eq_zero_of_squarefree_of_not_exists_isPrimitiveRoot`.
- **Concrete joint witness over `ZMod 13`**:
  `benchmark_zmod13_quartic`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.01019v1`, Section 3,
lines 600–680):

- Proposition 8 (`\label{prop:galois_finite_field}`, lines 604–606):
  `frobeniusAut`, `frobeniusAut_eq_powMap`,
  `orderOf_frobeniusAut`, `zpowers_frobeniusAut_eq_top`,
  `galoisGroup_generated_by_frobeniusAut`.
- Definitions 1 & 2 (lines 607–613):
  `natOrdMod`, `intOrdMod`, `isLeast_natOrdMod`, `isLeast_intOrdMod`,
  `isLeast_orderOf_of_isAlgebraic`, `isLeast_orderOf`.
- Theorem 7 (`\label{thm:equal_degree}`, lines 616–625):
  `isLeast_natOrdMod_orderOf_mul`,
  `equal_degree_factorization_X_pow_sub_C`,
  `exists_prod_irreducible_X_pow_sub_C`.
- Corollary 8 (lines 627–629):
  `RadicalExtension.nonempty_algEquiv_pi_of_finrank`,
  `RadicalExtension.nonempty_ringEquiv_pi_of_finrank`,
  `RadicalExtension.exists_finiteField_algEquiv_pi`.
- Theorem 9 (`\label{thm: k_power}`, lines 634–649):
  `irreducible_X_pow_sub_C_iff_forall_dvd_notMem_range_powMap`.
- Corollaries 10 & 11 (lines 652–660):
  `irreducible_X_pow_sub_C_of_isPrimitiveRoot`,
  `irreducible_X_pow_sub_C_of_zpowers_eq_top`,
  `irreducible_X_pow_sub_C_iff_of_prime`.
- Corollary 12 (`\label{cor:counting}`, lines 662–677; with exact integer division `M ∣ q - 1` made
  explicit for `(q - 1) / M`):
  `existsUnique_radical_part_natCard_sub_one`,
  `natCard_units_irreducible_X_pow_sub_C`,
  `natCard_irreducible_X_pow_sub_C`,
  `counterexample_counting_m_eq_one`.
- Remark 3.1 (lines 678–680):
  `not_irreducible_X_pow_sub_C_of_squarefree_of_not_exists_isPrimitiveRoot`,
  `natCard_irreducible_eq_zero_of_squarefree_of_not_exists_isPrimitiveRoot`.

## Formalization Notes

In Section 3 of `main.tex` (`arXiv:2312.01019v1`), under the
paper's standing assumption that `m` is a positive integer, Corollary 12 (`\label{cor:counting}`,
lines 662–677) omits the boundary hypothesis `2 ≤ m` when counting over all `r ∈ F_q`: for
`m = 1` (with `M = 1`), `F_q` contains a primitive `1`-st root of unity, `1 ∣ 1`,
`\mathrm{rad}(1) = \mathrm{rad}(1)`, and `\gcd(1, q - 1) = 1`, yet `X ^ 1 - C r = X - C r` is
irreducible for every `r ∈ F_q` including `r = 0`, giving `q` elements rather than
`\varphi(1) (q - 1) = q - 1`. Restricting the count to units `Fˣ`
(`natCard_units_irreducible_X_pow_sub_C`) holds for all `0 < m`, while the full field
count (`natCard_irreducible_X_pow_sub_C`) holds for `2 ≤ m`
(`counterexample_counting_m_eq_one` exhibits `F = ZMod 3`, `m = 1`, `M = 1`).
-/

@[expose] public section

namespace Papers.arxiv_2312_01019

open Polynomial

/-! ### Galois Theory of Finite Fields -/

section GaloisExplicit

variable (F E : Type*) [Field F] [Finite F] [Field E] [Algebra F E] [Finite E]

/-- The Frobenius `F`-algebra automorphism `x ↦ x ^ Nat.card F` of a finite extension `E / F` of
finite fields. -/
noncomputable def frobeniusAut : Gal(E/F) :=
  let _ := Fintype.ofFinite F
  FiniteField.frobeniusAlgEquivOfAlgebraic F E

/-- Definitional characterization of `frobeniusAut` as the `(Nat.card F)`-power map.
-/
theorem frobeniusAut_def :
    (frobeniusAut F E : E → E) = fun x ↦ x ^ Nat.card F := by
  let _ := Fintype.ofFinite F
  ext x
  change (FiniteField.frobeniusAlgEquivOfAlgebraic F E) x = x ^ Nat.card F
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, Nat.card_eq_fintype_card]

/-- The order of `frobeniusAut F E` equals `Module.finrank F E`. -/
theorem orderOf_frobeniusAut : orderOf (frobeniusAut F E) = Module.finrank F E := by
  let _ := Fintype.ofFinite F
  exact FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F E

/-- `frobeniusAut F E` generates `Gal(E/F)`. -/
theorem zpowers_frobeniusAut_eq_top : Subgroup.zpowers (frobeniusAut F E) = ⊤ := by
  let _ := Fintype.ofFinite F
  rw [eq_top_iff]
  intro g _
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F E).2 g
  refine Subgroup.mem_zpowers_iff.mpr ⟨(n.1 : ℤ), ?_⟩
  rw [zpow_natCast]
  exact hn

/-- Any finite extension `E / F` of finite fields is Galois, and its Galois group `Gal(E/F)` is
cyclic of order `Module.finrank F E`, generated by `frobeniusAut F E`. -/
theorem galoisGroup_generated_by_frobeniusAut :
    IsGalois F E ∧ IsCyclic Gal(E/F) ∧ Nat.card Gal(E/F) = Module.finrank F E ∧
      orderOf (frobeniusAut F E) = Module.finrank F E ∧
      Subgroup.zpowers (frobeniusAut F E) = ⊤ :=
  ⟨inferInstance, inferInstance, IsGalois.card_aut_eq_finrank F E,
    orderOf_frobeniusAut F E, zpowers_frobeniusAut_eq_top F E⟩

end GaloisExplicit

section GaloisSimp

variable {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E] [Finite E]

/-- Evaluation of `frobeniusAut F E` at `x : E`. -/
@[simp, grind =]
theorem frobeniusAut_apply (x : E) : frobeniusAut F E x = x ^ Nat.card F :=
  congrFun (frobeniusAut_def F E) x

/-- `frobeniusAut F E` coincides pointwise with `powMap E (Nat.card F)`. -/
theorem frobeniusAut_eq_powMap (x : E) : frobeniusAut F E x = powMap E (Nat.card F) x := by
  simp [powMap_apply]

/-- Evaluation of the `k`-th iterate `(frobeniusAut F E) ^ k` at `x : E`. -/
@[simp, grind =]
theorem frobeniusAut_pow_apply (k : ℕ) (x : E) :
    (frobeniusAut F E ^ k) x = x ^ (Nat.card F ^ k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, AlgEquiv.mul_apply, ih, frobeniusAut_apply, ← pow_mul, ← pow_succ']

end GaloisSimp

/-! ### Multiplicative Order Modulo `b` and in Algebraic Extensions -/

/-- The multiplicative order of `a : ℕ` modulo `b`, defined as `orderOf (a : ZMod b)`. -/
noncomputable def natOrdMod (b a : ℕ) : ℕ :=
  orderOf (a : ZMod b)

/-- Definitional expansion of `natOrdMod`. -/
theorem natOrdMod_def (b a : ℕ) : natOrdMod b a = orderOf (a : ZMod b) := rfl

private theorem natOrdMod_dvd_iff_pow_modEq {a b h : ℕ} :
    natOrdMod b a ∣ h ↔ a ^ h ≡ 1 [MOD b] := by
  rw [natOrdMod_def, orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow,
    Nat.cast_one]

/-- For `0 < b` and `Nat.Coprime a b`, `natOrdMod b a` is the least positive natural number `h`
such that `a ^ h ≡ 1 [MOD b]`. -/
theorem isLeast_natOrdMod {a b : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a b) :
    IsLeast {h : ℕ | 0 < h ∧ a ^ h ≡ 1 [MOD b]} (natOrdMod b a) := by
  have hne : NeZero b := ⟨hb.ne'⟩
  let u : (ZMod b)ˣ := ZMod.unitOfCoprime a hcop
  have hu_fin : IsOfFinOrder u := isOfFinOrder_of_finite u
  have hord_pos : 0 < natOrdMod b a := by
    rw [natOrdMod_def, ← ZMod.coe_unitOfCoprime a hcop, orderOf_units]
    exact hu_fin.orderOf_pos
  have hpow : a ^ natOrdMod b a ≡ 1 [MOD b] := natOrdMod_dvd_iff_pow_modEq.mp dvd_rfl
  refine ⟨⟨hord_pos, hpow⟩, fun h hh ↦ ?_⟩
  exact Nat.le_of_dvd hh.1 (natOrdMod_dvd_iff_pow_modEq.mpr hh.2)

/-- The multiplicative order of an integer `a` modulo `b`, defined as `orderOf (a : ZMod b)`. -/
noncomputable def intOrdMod (b : ℕ) (a : ℤ) : ℕ :=
  orderOf (a : ZMod b)

/-- Definitional expansion of `intOrdMod`. -/
theorem intOrdMod_def (b : ℕ) (a : ℤ) : intOrdMod b a = orderOf (a : ZMod b) := rfl

/-- On natural-number casts, `intOrdMod b (a : ℤ)` agrees with `natOrdMod b a`. -/
@[simp, grind =]
theorem intOrdMod_natCast (b a : ℕ) : intOrdMod b (a : ℤ) = natOrdMod b a := by
  simp [intOrdMod_def, natOrdMod_def]

/-- For `0 < b` and `IsCoprime a (b : ℤ)`, `intOrdMod b a` is the least positive natural number
`h` such that `a ^ h ≡ 1 [ZMOD (b : ℤ)]`. -/
theorem isLeast_intOrdMod {a : ℤ} {b : ℕ} (hb : 0 < b) (hcop : IsCoprime a (b : ℤ)) :
    IsLeast {h : ℕ | 0 < h ∧ a ^ h ≡ 1 [ZMOD (b : ℤ)]} (intOrdMod b a) := by
  have hne : NeZero b := ⟨hb.ne'⟩
  have hunit : IsUnit (a : ZMod b) := by
    obtain ⟨u, v, huv⟩ := hcop
    refine IsUnit.of_mul_eq_one (u : ZMod b) ?_
    have hcast := congrArg (Int.cast (R := ZMod b)) huv
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd, mul_comm] using hcast
  obtain ⟨u, hu⟩ := hunit
  have hu_fin : IsOfFinOrder u := isOfFinOrder_of_finite u
  have hord_pos : 0 < intOrdMod b a := by
    rw [intOrdMod_def, ← hu, orderOf_units]
    exact hu_fin.orderOf_pos
  have hdvd_iff : ∀ h : ℕ, intOrdMod b a ∣ h ↔ a ^ h ≡ 1 [ZMOD (b : ℤ)] := fun h ↦ by
    rw [intOrdMod_def, orderOf_dvd_iff_pow_eq_one, ← ZMod.intCast_eq_intCast_iff, Int.cast_pow,
      Int.cast_one]
  refine ⟨⟨hord_pos, (hdvd_iff _).mp dvd_rfl⟩, fun h hh ↦ ?_⟩
  exact Nat.le_of_dvd hh.1 ((hdvd_iff h).mpr hh.2)

/-- For `r ≠ 0` in an algebraic extension `K` of `ZMod p`, `orderOf r` is the least positive
natural number `h` such that `r ^ h = 1`. -/
theorem isLeast_orderOf_of_isAlgebraic {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K] {r : K} (hr : r ≠ 0) :
    IsLeast {h : ℕ | 0 < h ∧ r ^ h = 1} (orderOf r) := by
  let L := IntermediateField.adjoin (ZMod p) ({r} : Set K)
  have hfin_dim : Module.Finite (ZMod p) L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral r)
  have hfin_L : Finite L := Module.finite_of_finite (ZMod p)
  let rL : L := ⟨r, IntermediateField.subset_adjoin (ZMod p) _ (Set.mem_singleton r)⟩
  have hrL_ne : rL ≠ 0 := fun h ↦ hr (congrArg Subtype.val h)
  let u : Lˣ := Units.mk0 rL hrL_ne
  have hu_fin : IsOfFinOrder u := isOfFinOrder_of_finite u
  have hr_fin : IsOfFinOrder r := by
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨orderOf u, hu_fin.orderOf_pos, ?_⟩
    have h1 := congrArg (fun x : Lˣ ↦ ((x : L) : K)) (pow_orderOf_eq_one u)
    change ((u ^ orderOf u : Lˣ) : L).1 = (1 : K) at h1
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, SubmonoidClass.coe_pow] at h1
    exact h1
  refine ⟨⟨hr_fin.orderOf_pos, pow_orderOf_eq_one r⟩, fun h hh ↦ ?_⟩
  exact Nat.le_of_dvd hh.1 (orderOf_dvd_of_pow_eq_one hh.2)

/-- For `r ≠ 0` in a finite field `F`, `orderOf r` is the least positive natural number `h` such
that `r ^ h = 1`. -/
theorem isLeast_orderOf {F : Type*} [Field F] [Finite F] {r : F} (hr : r ≠ 0) :
    IsLeast {h : ℕ | 0 < h ∧ r ^ h = 1} (orderOf r) := by
  let u : Fˣ := Units.mk0 r hr
  have hu_fin : IsOfFinOrder u := isOfFinOrder_of_finite u
  have hord_pos : 0 < orderOf r := by
    have heq : (u : F) = r := rfl
    rw [← heq, orderOf_units]
    exact hu_fin.orderOf_pos
  refine ⟨⟨hord_pos, pow_orderOf_eq_one r⟩, fun h hh ↦ ?_⟩
  exact Nat.le_of_dvd hh.1 (orderOf_dvd_of_pow_eq_one hh.2)

/-! ### Equal-Degree Factorization and Product Decomposition -/

private theorem dvd_natCard_sub_one_of_isPrimitiveRoot {F : Type*} [Field F]
    {m : ℕ} [NeZero m] (hζ : ∃ ζ : F, IsPrimitiveRoot ζ m) : m ∣ Nat.card F - 1 := by
  obtain ⟨ζ, hζ⟩ := hζ
  let u : Fˣ := Units.mk0 ζ (hζ.ne_zero (NeZero.ne m))
  have hu_ord : orderOf u = m := by
    rw [← orderOf_units]
    exact hζ.eq_orderOf.symm
  have hdvd : orderOf u ∣ Nat.card Fˣ := orderOf_dvd_natCard u
  rwa [hu_ord, Nat.card_units] at hdvd

private theorem orderOf_dvd_natCard_sub_one {F : Type*} [Field F]
    {r : F} (hr : r ≠ 0) : orderOf r ∣ Nat.card F - 1 := by
  let u : Fˣ := Units.mk0 r hr
  have hu : orderOf (u : F) = orderOf u := orderOf_units
  have hdvd : orderOf u ∣ Nat.card Fˣ := orderOf_dvd_natCard u
  rw [← hu, Nat.card_units] at hdvd
  exact hdvd

private theorem natOrdMod_orderOf_mul_dvd_iff {F : Type*} [Field F] [Finite F]
    {m : ℕ} {r : F} (s : ℕ) :
    natOrdMod (orderOf r * m) (Nat.card F) ∣ s ↔
      orderOf r * m ∣ Nat.card F ^ s - 1 := by
  rw [natOrdMod_dvd_iff_pow_modEq, Nat.ModEq.comm,
    Nat.modEq_iff_dvd' (Nat.one_le_pow s (Nat.card F) Finite.card_pos)]

private theorem coprime_natCard_sub_one (F : Type*) [Field F] [Finite F] :
    Nat.Coprime (Nat.card F) (Nat.card F - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Finite.card_pos (α := F)).ne' with ⟨k, hk⟩
  rw [hk, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left k)

/-- When a finite field `F` of cardinality `q` contains a primitive `m`-th root of unity and
`r : F` is nonzero, `natOrdMod (orderOf r * m) q` is the least positive `s` such that
`orderOf r * m ∣ q ^ s - 1`, and this number is positive and divides `m`. -/
theorem isLeast_natOrdMod_orderOf_mul {F : Type*} [Field F] [Finite F] {m : ℕ} [NeZero m]
    (hζ : ∃ ζ : F, IsPrimitiveRoot ζ m) {r : F} (hr : r ≠ 0) :
    IsLeast {s : ℕ | 0 < s ∧ orderOf r * m ∣ Nat.card F ^ s - 1}
        (natOrdMod (orderOf r * m) (Nat.card F)) ∧
      0 < natOrdMod (orderOf r * m) (Nat.card F) ∧
      natOrdMod (orderOf r * m) (Nat.card F) ∣ m := by
  have hm_dvd : m ∣ Nat.card F - 1 := dvd_natCard_sub_one_of_isPrimitiveRoot hζ
  have hr_dvd : orderOf r ∣ Nat.card F - 1 := orderOf_dvd_natCard_sub_one hr
  have hord_pos : 0 < orderOf r := (isLeast_orderOf hr).1.1
  have hmul_pos : 0 < orderOf r * m := Nat.mul_pos hord_pos (NeZero.pos m)
  have hq_pos : 0 < Nat.card F := Finite.card_pos
  have hcop_q : Nat.Coprime (Nat.card F) (Nat.card F - 1) := coprime_natCard_sub_one F
  have hcop_mul : Nat.Coprime (Nat.card F) (orderOf r * m) :=
    (hcop_q.coprime_dvd_right hr_dvd).mul_right (hcop_q.coprime_dvd_right hm_dvd)
  have hleast_mod := isLeast_natOrdMod hmul_pos hcop_mul
  have hleast :
      IsLeast {s : ℕ | 0 < s ∧ orderOf r * m ∣ Nat.card F ^ s - 1}
        (natOrdMod (orderOf r * m) (Nat.card F)) := by
    refine ⟨⟨hleast_mod.1.1, ?_⟩, fun s hs ↦ hleast_mod.2 ⟨hs.1, ?_⟩⟩
    · exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ (Nat.card F) hq_pos)).mp hleast_mod.1.2.symm
    · exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow s (Nat.card F) hq_pos)).mpr hs.2).symm
  have hm_dvd_pow : orderOf r * m ∣ Nat.card F ^ m - 1 := by
    have hgeom :
        (Nat.card F - 1) * (∑ i ∈ Finset.range m, Nat.card F ^ i) = Nat.card F ^ m - 1 := by
      rw [Nat.geomSum_eq Finite.one_lt_card m,
        Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one (Nat.card F) m)]
    have hsum_dvd : m ∣ ∑ i ∈ Finset.range m, Nat.card F ^ i := by
      have hmod : ∑ i ∈ Finset.range m, Nat.card F ^ i ≡ ∑ _i ∈ Finset.range m, 1 [MOD m] := by
        refine Nat.ModEq.sum fun i _ ↦ ?_
        have hq1 : Nat.card F ≡ 1 [MOD m] := by
          rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hq_pos]
          exact hm_dvd
        simpa using hq1.pow i
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hmod
      exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
    rw [← hgeom]
    exact mul_dvd_mul hr_dvd hsum_dvd
  exact ⟨hleast, hleast.1.1, (natOrdMod_orderOf_mul_dvd_iff m).mpr hm_dvd_pow⟩

private theorem cast_nat_ne_zero_of_isPrimitiveRoot {F : Type*} [Field F] [Finite F]
    {m : ℕ} [NeZero m] (hζ : ∃ ζ : F, IsPrimitiveRoot ζ m) : (m : F) ≠ 0 := by
  have hm_dvd : m ∣ Nat.card F - 1 := dvd_natCard_sub_one_of_isPrimitiveRoot hζ
  let _ := Fintype.ofFinite F
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' F
  have hp_dvd_q : p ∣ Nat.card F := by
    rw [Nat.card_eq_fintype_card, hcard]
    exact dvd_pow_self p n.prop.ne'
  have hcop_q : Nat.Coprime (Nat.card F) (Nat.card F - 1) := coprime_natCard_sub_one F
  have hp_ndvd_m : ¬ p ∣ m := fun hpm ↦
    hp.not_dvd_one (hcop_q.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_q (hpm.trans hm_dvd))
  exact mt (CharP.cast_eq_zero_iff F p m).mp hp_ndvd_m

private theorem natDegree_factor_X_pow_sub_C {F : Type*} [Field F] [Finite F]
    {m : ℕ} [NeZero m] (hζ : ∃ ζ : F, IsPrimitiveRoot ζ m) {r : F} (hr : r ≠ 0)
    {f : F[X]} (hf_irr : Irreducible f) (hf_dvd : f ∣ Polynomial.X ^ m - Polynomial.C r) :
    f.natDegree = natOrdMod (orderOf r * m) (Nat.card F) := by
  have hfact : Fact (Irreducible f) := ⟨hf_irr⟩
  let K := AdjoinRoot f
  let pb : PowerBasis F K := AdjoinRoot.powerBasis hf_irr.ne_zero
  have hfin_FK : Module.Finite F K := pb.finite
  have hfin_K : Finite K := Module.finite_of_finite F
  have hfinrank : Module.finrank F K = f.natDegree := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim hf_irr.ne_zero]
  let α : K := AdjoinRoot.root f
  have hfa : aeval α f = 0 := by
    rw [aeval_def, AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.eval₂_root f
  have hα_pow : α ^ m = algebraMap F K r := by
    have h0 : aeval α (Polynomial.X ^ m - Polynomial.C r) = 0 :=
      aeval_eq_zero_of_dvd_aeval_eq_zero hf_dvd hfa
    simpa [α, sub_eq_zero] using h0
  have hα_ne : α ≠ 0 := by
    intro h0
    have hr0 : algebraMap F K r = 0 := by
      rw [← hα_pow, h0, zero_pow (NeZero.ne m)]
    exact hr ((algebraMap F K).injective (hr0.trans (map_zero _).symm))
  have hm_dvd_q1 : m ∣ Nat.card F - 1 := dvd_natCard_sub_one_of_isPrimitiveRoot hζ
  have hm_pos : 0 < m := NeZero.pos m
  have hpow_equiv : ∀ s : ℕ,
      frobeniusAut F K ^ s = 1 ↔ natOrdMod (orderOf r * m) (Nat.card F) ∣ s := by
    intro s
    have hq_pow_ge : 1 ≤ Nat.card F ^ s := Nat.one_le_pow s (Nat.card F) Finite.card_pos
    have hsub_dvd : m ∣ Nat.card F ^ s - 1 :=
      hm_dvd_q1.trans (Nat.sub_one_dvd_pow_sub_one (Nat.card F) s)
    calc frobeniusAut F K ^ s = 1
        ↔ (frobeniusAut F K ^ s) α = α := by
          refine ⟨fun h ↦ by rw [h]; rfl, fun h ↦ ?_⟩
          apply AlgEquiv.coe_toAlgHom_injective
          refine pb.algHom_ext ?_
          rw [AdjoinRoot.powerBasis_gen hf_irr.ne_zero]
          simpa [α] using h
      _ ↔ α ^ (Nat.card F ^ s) = α := by rw [frobeniusAut_pow_apply]
      _ ↔ α ^ (Nat.card F ^ s - 1) = 1 := by
          have hsplit : α ^ (Nat.card F ^ s) = α ^ (Nat.card F ^ s - 1) * α := by
            conv_lhs => rw [← Nat.sub_add_cancel hq_pow_ge, pow_add, pow_one]
          rw [hsplit]
          exact ⟨fun h ↦ mul_right_cancel₀ hα_ne (h.trans (one_mul α).symm),
            fun h ↦ by rw [h, one_mul]⟩
      _ ↔ r ^ ((Nat.card F ^ s - 1) / m) = 1 := by
          have hmul : α ^ (Nat.card F ^ s - 1) =
              algebraMap F K (r ^ ((Nat.card F ^ s - 1) / m)) := by
            conv_lhs => rw [← Nat.mul_div_cancel' hsub_dvd, pow_mul, hα_pow, ← map_pow]
          rw [hmul, ← (algebraMap F K).map_one, (algebraMap F K).injective.eq_iff]
      _ ↔ orderOf r ∣ (Nat.card F ^ s - 1) / m := orderOf_dvd_iff_pow_eq_one.symm
      _ ↔ orderOf r * m ∣ Nat.card F ^ s - 1 := by
          conv_rhs => rw [← Nat.mul_div_cancel' hsub_dvd, mul_comm m]
          exact (Nat.mul_dvd_mul_iff_right hm_pos).symm
      _ ↔ natOrdMod (orderOf r * m) (Nat.card F) ∣ s := (natOrdMod_orderOf_mul_dvd_iff s).symm
  let t := natOrdMod (orderOf r * m) (Nat.card F)
  have ht_pos : 0 < t := (isLeast_natOrdMod_orderOf_mul hζ hr).2.1
  have hord_frob : orderOf (frobeniusAut F K) = f.natDegree := by
    rw [orderOf_frobeniusAut, hfinrank]
  have h1 : t ∣ f.natDegree := by
    rw [← hord_frob]
    exact (hpow_equiv (orderOf (frobeniusAut F K))).mp (pow_orderOf_eq_one _)
  have h2 : f.natDegree ∣ t := by
    rw [← hord_frob, orderOf_dvd_iff_pow_eq_one]
    exact (hpow_equiv t).mpr dvd_rfl
  exact Nat.dvd_antisymm h2 h1

/-- Equal-degree factorization of `X ^ m - C r` over a finite field containing a primitive `m`-th
root of unity: when `r ≠ 0`, `X ^ m - C r` is squarefree and splits in `F[X]` into `m / t`
distinct monic irreducible factors, each of degree `t = natOrdMod (orderOf r * m) (Nat.card F)`. -/
theorem equal_degree_factorization_X_pow_sub_C {F : Type*} [Field F] [DecidableEq F] [Finite F]
    {m : ℕ} [NeZero m] (hζ : ∃ ζ : F, IsPrimitiveRoot ζ m) {r : F} (hr : r ≠ 0) :
    Squarefree (Polynomial.X ^ m - Polynomial.C r) ∧
      (UniqueFactorizationMonoid.normalizedFactors (Polynomial.X ^ m - Polynomial.C r)).Nodup ∧
      (UniqueFactorizationMonoid.normalizedFactors (Polynomial.X ^ m - Polynomial.C r)).card =
        m / natOrdMod (orderOf r * m) (Nat.card F) ∧
      (UniqueFactorizationMonoid.normalizedFactors (Polynomial.X ^ m - Polynomial.C r)).prod =
        Polynomial.X ^ m - Polynomial.C r ∧
      ∀ f ∈ UniqueFactorizationMonoid.normalizedFactors (Polynomial.X ^ m - Polynomial.C r),
        Irreducible f ∧ f.Monic ∧ f.natDegree = natOrdMod (orderOf r * m) (Nat.card F) := by
  have hm_ne : (m : F) ≠ 0 := cast_nat_ne_zero_of_isPrimitiveRoot hζ
  have hsep : (Polynomial.X ^ m - Polynomial.C r).Separable :=
    Polynomial.separable_X_pow_sub_C r hm_ne hr
  have hsq : Squarefree (Polynomial.X ^ m - Polynomial.C r) := hsep.squarefree
  have hne : Polynomial.X ^ m - Polynomial.C r ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero (NeZero.pos m) r
  have hnodup :
      (UniqueFactorizationMonoid.normalizedFactors
        (Polynomial.X ^ m - Polynomial.C r)).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hne).mp hsq
  have hprod :
      (UniqueFactorizationMonoid.normalizedFactors
        (Polynomial.X ^ m - Polynomial.C r)).prod = Polynomial.X ^ m - Polynomial.C r := by
    have hmul := Polynomial.leadingCoeff_mul_prod_normalizedFactors
      (Polynomial.X ^ m - Polynomial.C r)
    rw [Polynomial.leadingCoeff_X_pow_sub_C (NeZero.pos m), map_one, one_mul] at hmul
    exact hmul
  have hfactors :
      ∀ f ∈ UniqueFactorizationMonoid.normalizedFactors (Polynomial.X ^ m - Polynomial.C r),
        Irreducible f ∧ f.Monic ∧ f.natDegree = natOrdMod (orderOf r * m) (Nat.card F) := by
    intro f hf
    obtain ⟨hf_irr, hf_monic, hf_dvd⟩ := (Polynomial.mem_normalizedFactors_iff hne).mp hf
    exact ⟨hf_irr, hf_monic, natDegree_factor_X_pow_sub_C hζ hr hf_irr hf_dvd⟩
  have hcard :
      (UniqueFactorizationMonoid.normalizedFactors
        (Polynomial.X ^ m - Polynomial.C r)).card =
          m / natOrdMod (orderOf r * m) (Nat.card F) := by
    let t := natOrdMod (orderOf r * m) (Nat.card F)
    have ht_pos : 0 < t := (isLeast_natOrdMod_orderOf_mul hζ hr).2.1
    have hdeg :
        (UniqueFactorizationMonoid.normalizedFactors
          (Polynomial.X ^ m - Polynomial.C r)).prod.natDegree = m := by
      rw [hprod, Polynomial.natDegree_X_pow_sub_C]
    rw [Polynomial.natDegree_multiset_prod _
      (UniqueFactorizationMonoid.zero_notMem_normalizedFactors _)] at hdeg
    have hsum_deg :
        ((UniqueFactorizationMonoid.normalizedFactors
          (Polynomial.X ^ m - Polynomial.C r)).map Polynomial.natDegree).sum =
          (UniqueFactorizationMonoid.normalizedFactors
            (Polynomial.X ^ m - Polynomial.C r)).card * t := by
      have hconst :
          (UniqueFactorizationMonoid.normalizedFactors
            (Polynomial.X ^ m - Polynomial.C r)).map Polynomial.natDegree =
          Multiset.replicate
            (UniqueFactorizationMonoid.normalizedFactors
              (Polynomial.X ^ m - Polynomial.C r)).card t := by
        rw [Multiset.eq_replicate]
        refine ⟨by simp, fun d hd ↦ ?_⟩
        obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.mp hd
        exact (hfactors f hf).2.2
      rw [hconst, Multiset.sum_replicate, smul_eq_mul]
    rw [hsum_deg] at hdeg
    exact Nat.eq_div_of_mul_eq_left ht_pos.ne' hdeg
  exact ⟨hsq, hnodup, hcard, hprod, hfactors⟩

/-- Indexed form of the equal-degree factorization of `X ^ m - C r` into `m / t` pairwise
distinct monic irreducible polynomials of degree `t = natOrdMod (orderOf r * m) (Nat.card F)`. -/
theorem exists_prod_irreducible_X_pow_sub_C {F : Type*} [Field F] [Finite F]
    {m : ℕ} [NeZero m] (hζ : ∃ ζ : F, IsPrimitiveRoot ζ m) {r : F} (hr : r ≠ 0) :
    ∃ P : Fin (m / natOrdMod (orderOf r * m) (Nat.card F)) → Polynomial F,
      Function.Injective P ∧
      (∀ i, Irreducible (P i) ∧ (P i).Monic ∧
        (P i).natDegree = natOrdMod (orderOf r * m) (Nat.card F)) ∧
      ∏ i, P i = Polynomial.X ^ m - Polynomial.C r := by
  classical
  obtain ⟨_, hnodup, hcard, hprod, hfactors⟩ := equal_degree_factorization_X_pow_sub_C hζ hr
  let S := UniqueFactorizationMonoid.normalizedFactors (Polynomial.X ^ m - Polynomial.C r)
  have hfin_card : S.toFinset.card = m / natOrdMod (orderOf r * m) (Nat.card F) := by
    rw [← hcard, Multiset.toFinset_card_of_nodup hnodup]
  let e : Fin (m / natOrdMod (orderOf r * m) (Nat.card F)) ≃ S.toFinset :=
    (finCongr hfin_card.symm).trans S.toFinset.equivFin.symm
  refine ⟨fun i ↦ (e i).1, Subtype.val_injective.comp e.injective, fun i ↦ ?_, ?_⟩
  · exact hfactors (e i).1 (Multiset.mem_toFinset.mp (e i).2)
  · calc ∏ i, (e i).1
        = ∏ s ∈ S.toFinset, s :=
          Finset.prod_bij (fun i _ ↦ (e i).1) (fun i _ ↦ (e i).2)
            (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
            (fun f hf ↦ ⟨e.symm ⟨f, hf⟩, Finset.mem_univ _, by simp⟩)
            (fun _ _ ↦ rfl)
      _ = S.prod := by
          rw [Finset.prod_eq_multiset_prod, Multiset.map_id', Multiset.toFinset_val,
            Multiset.dedup_eq_self.mpr hnodup]
      _ = Polynomial.X ^ m - Polynomial.C r := hprod

namespace RadicalExtension

universe u

/-- Any radical extension `RadicalExtension F m r` (with `F` finite, `r ≠ 0`, and `F` containing
a primitive `m`-th root of unity) is `F`-algebra isomorphic to `(Fin (m / t) → E)` for any field
extension `E / F` of degree `t = natOrdMod (orderOf r * m) (Nat.card F)`. -/
theorem nonempty_algEquiv_pi_of_finrank {F : Type*} [Field F] [Finite F] {m : ℕ} [NeZero m]
    (hζ : ∃ ζ : F, IsPrimitiveRoot ζ m) {r : F} (hr : r ≠ 0) {E : Type*} [Field E]
    [Algebra F E] (hE : Module.finrank F E = natOrdMod (orderOf r * m) (Nat.card F)) :
    Nonempty (RadicalExtension F m r ≃ₐ[F]
      (Fin (m / natOrdMod (orderOf r * m) (Nat.card F)) → E)) := by
  classical
  let t := natOrdMod (orderOf r * m) (Nat.card F)
  have ht_pos : 0 < t := (isLeast_natOrdMod_orderOf_mul hζ hr).2.1
  have ht_ne : NeZero t := ⟨ht_pos.ne'⟩
  obtain ⟨P, hP_inj, hP_spec, hP_prod⟩ := exists_prod_irreducible_X_pow_sub_C hζ hr
  have hP_cop : Pairwise (Function.onFun IsCoprime P) := by
    intro i j hij
    have hirr_i : Irreducible (P i) := (hP_spec i).1
    have hirr_j : Irreducible (P j) := (hP_spec j).1
    refine hirr_i.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have hassoc : Associated (P i) (P j) := hirr_i.associated_of_dvd hirr_j hdvd
    have heq : P i = P j := eq_of_monic_of_associated (hP_spec i).2.1 (hP_spec j).2.1 hassoc
    exact hij (hP_inj heq)
  let I : Fin (m / t) → Ideal F[X] := fun i ↦ Ideal.span {P i}
  have hI_cop : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    exact (Ideal.isCoprime_span_singleton_iff (P i) (P j)).mpr (hP_cop hij)
  have hI_inf : (⨅ i, I i) = Ideal.span {Polynomial.X ^ m - Polynomial.C r} := by
    rw [← hP_prod]
    exact Ideal.iInf_span_singleton fun i j hij ↦ hP_cop hij
  let eQuotRing := Ideal.quotEquivOfEq hI_inf.symm
  let eQuotAlg :
      (F[X] ⧸ Ideal.span {Polynomial.X ^ m - Polynomial.C r}) ≃ₐ[F] (F[X] ⧸ ⨅ i, I i) :=
    { eQuotRing with
      commutes' _ := rfl }
  let eCRTRing := Ideal.quotientInfRingEquivPiQuotient I hI_cop
  let eCRTAlg : (F[X] ⧸ ⨅ i, I i) ≃ₐ[F] (∀ i, F[X] ⧸ I i) :=
    { eCRTRing with
      commutes' c := by
        ext i
        change eCRTRing (Ideal.Quotient.mk _ (Polynomial.C c)) i =
          Ideal.Quotient.mk (I i) (Polynomial.C c)
        exact Ideal.quotientInfRingEquivPiQuotient_mk_apply hI_cop (Polynomial.C c) i }
  let p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let eFactor : ∀ i, (F[X] ⧸ I i) ≃ₐ[F] E := fun i ↦ by
    have hfact : Fact (Irreducible (P i)) := ⟨(hP_spec i).1⟩
    let pb := AdjoinRoot.powerBasis (hP_spec i).1.ne_zero
    have hfinrank_i : Module.finrank F (AdjoinRoot (P i)) = t := by
      rw [pb.finrank, AdjoinRoot.powerBasis_dim (hP_spec i).1.ne_zero, (hP_spec i).2.2]
    let eAdjoin : (F[X] ⧸ I i) ≃ₐ[F] AdjoinRoot (P i) :=
      { RingEquiv.refl (AdjoinRoot (P i)) with
        commutes' _ := rfl }
    exact eAdjoin.trans ((FiniteField.algEquivExtension F p t (AdjoinRoot (P i)) hfinrank_i).trans
      (FiniteField.algEquivExtension F p t E hE).symm)
  exact ⟨(algEquivQuotient (R := F) (m := m) (r := r)).trans
    (eQuotAlg.trans (eCRTAlg.trans (AlgEquiv.piCongrRight eFactor)))⟩

/-- Ring-isomorphism counterpart of `RadicalExtension.nonempty_algEquiv_pi_of_finrank`. -/
theorem nonempty_ringEquiv_pi_of_finrank {F : Type*} [Field F] [Finite F] {m : ℕ} [NeZero m]
    (hζ : ∃ ζ : F, IsPrimitiveRoot ζ m) {r : F} (hr : r ≠ 0) {E : Type*} [Field E]
    [Algebra F E] (hE : Module.finrank F E = natOrdMod (orderOf r * m) (Nat.card F)) :
    Nonempty (RadicalExtension F m r ≃+*
      (Fin (m / natOrdMod (orderOf r * m) (Nat.card F)) → E)) :=
  ⟨(nonempty_algEquiv_pi_of_finrank hζ hr hE).some.toRingEquiv⟩

/-- Existence of a finite field extension `E / F` of cardinality `(Nat.card F) ^ t` and degree
`t = natOrdMod (orderOf r * m) (Nat.card F)` such that `RadicalExtension F m r` is `F`-algebra
isomorphic to `Fin (m / t) → E`. -/
theorem exists_finiteField_algEquiv_pi {F : Type u} [Field F] [Finite F] {m : ℕ} [NeZero m]
    (hζ : ∃ ζ : F, IsPrimitiveRoot ζ m) {r : F} (hr : r ≠ 0) :
    ∃ (E : Type u) (_ : Field E) (_ : Finite E) (_ : Algebra F E),
      Nat.card E = Nat.card F ^ natOrdMod (orderOf r * m) (Nat.card F) ∧
        Module.finrank F E = natOrdMod (orderOf r * m) (Nat.card F) ∧
        Nonempty (RadicalExtension F m r ≃ₐ[F]
          (Fin (m / natOrdMod (orderOf r * m) (Nat.card F)) → E)) := by
  let t := natOrdMod (orderOf r * m) (Nat.card F)
  have ht_pos : 0 < t := (isLeast_natOrdMod_orderOf_mul hζ hr).2.1
  have ht_ne : NeZero t := ⟨ht_pos.ne'⟩
  let p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let E₀ := FiniteField.Extension F p t
  let E : Type u := ULift.{u} E₀
  have hcard : Nat.card E = Nat.card F ^ t := by
    rw [Nat.card_congr Equiv.ulift, FiniteField.natCard_extension]
  have hfinrank : Module.finrank F E = t := by
    let eLin : E ≃ₗ[F] E₀ :=
      { toFun := ULift.down
        invFun := ULift.up
        left_inv := fun ⟨_⟩ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [eLin.finrank_eq, FiniteField.finrank_extension]
  exact ⟨E, inferInstance, Finite.of_equiv E₀ Equiv.ulift.symm, inferInstance,
    hcard, hfinrank, nonempty_algEquiv_pi_of_finrank hζ hr hfinrank⟩

end RadicalExtension

/-! ### Power-Map Irreducibility Criteria -/

/-- Over a field `F` containing a primitive `m`-th root of unity (`0 < m`), `X ^ m - C r`
is irreducible if and only if `r` does not lie in the image of `powMap F k` for any divisor
`k ∣ m` with `1 < k`. -/
theorem irreducible_X_pow_sub_C_iff_forall_dvd_notMem_range_powMap {F : Type*} [Field F]
    {m : ℕ} [NeZero m] (hζ : ∃ ζ : F, IsPrimitiveRoot ζ m) {r : F} :
    Irreducible (Polynomial.X ^ m - Polynomial.C r) ↔
      ∀ k : ℕ, k ∣ m → 1 < k → r ∉ Set.range (powMap F k) := by
  constructor
  · intro hirr k hkm hk1 ⟨b, hb⟩
    rw [powMap_apply] at hb
    exact _root_.pow_ne_of_irreducible_X_pow_sub_C hirr hkm hk1.ne' b hb
  · intro hnot
    refine (TauCeti.X_pow_sub_C_irreducible_iff_forall_prime (NeZero.ne m)).mpr ⟨?_, ?_⟩
    · intro p hp hpm b hb
      exact hnot p hpm hp.one_lt ⟨b, by simpa [powMap_apply] using hb⟩
    · intro h4 b hb
      obtain ⟨ζ, hζ_prim⟩ := hζ
      obtain ⟨l, rfl⟩ := h4
      have hm_ne : 4 * l ≠ 0 := NeZero.ne (4 * l)
      have hl_ne : l ≠ 0 := by
        intro hl0
        subst hl0
        exact hm_ne rfl
      let i : F := ζ ^ l
      have hi4 : i ^ 4 = 1 := by
        dsimp [i]
        rw [← pow_mul, mul_comm l 4, hζ_prim.pow_eq_one]
      have hi2_ne : i ^ 2 ≠ 1 := by
        intro h1
        dsimp [i] at h1
        rw [← pow_mul] at h1
        have hdvd := hζ_prim.dvd_of_pow_eq_one (l * 2) h1
        have hle : 4 * l ≤ l * 2 :=
          Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hl_ne) (by omega)) hdvd
        omega
      have hi2_sq : (i ^ 2) ^ 2 = 1 := by
        rw [← pow_mul]
        exact hi4
      have hi2_eq : i ^ 2 = -1 := (sq_eq_one_iff.mp hi2_sq).resolve_left hi2_ne
      have h2_dvd : 2 ∣ 4 * l := ⟨2 * l, by ring⟩
      refine hnot 2 h2_dvd (by omega) ⟨2 * i * b ^ 2, ?_⟩
      calc powMap F 2 (2 * i * b ^ 2)
          = (2 * i * b ^ 2) ^ 2 := powMap_apply F 2 _
        _ = 4 * i ^ 2 * b ^ 4 := by ring
        _ = 4 * (-1) * b ^ 4 := by rw [hi2_eq]
        _ = -4 * b ^ 4 := by ring
        _ = r := hb

/-- If `r : F` is a primitive `(Nat.card F - 1)`-th root of unity and `F` contains a primitive
`m`-th root of unity (`0 < m`), then `X ^ m - C r` is irreducible over `F`. -/
theorem irreducible_X_pow_sub_C_of_isPrimitiveRoot {F : Type*} [Field F] [Finite F]
    {m : ℕ} [NeZero m] (hζ : ∃ ζ : F, IsPrimitiveRoot ζ m) {r : F}
    (hr : IsPrimitiveRoot r (Nat.card F - 1)) :
    Irreducible (Polynomial.X ^ m - Polynomial.C r) := by
  rw [irreducible_X_pow_sub_C_iff_forall_dvd_notMem_range_powMap hζ]
  intro k hkm hk1 ⟨a, ha⟩
  rw [powMap_apply] at ha
  have hm_dvd : m ∣ Nat.card F - 1 := dvd_natCard_sub_one_of_isPrimitiveRoot hζ
  have hk_dvd : k ∣ Nat.card F - 1 := hkm.trans hm_dvd
  have hq1_pos : 0 < Nat.card F - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0, zero_pow (by omega : k ≠ 0)] at ha
    exact hr.ne_zero hq1_pos.ne' ha.symm
  have ha_pow : a ^ (Nat.card F - 1) = 1 := by
    let _ := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one a ha_ne
  have hr_pow : r ^ ((Nat.card F - 1) / k) = 1 := by
    rw [← ha, ← pow_mul, Nat.mul_div_cancel' hk_dvd, ha_pow]
  have hdiv_dvd : Nat.card F - 1 ∣ (Nat.card F - 1) / k := hr.dvd_of_pow_eq_one _ hr_pow
  have hdiv_pos : 0 < (Nat.card F - 1) / k :=
    Nat.div_pos (Nat.le_of_dvd hq1_pos hk_dvd) (by omega)
  have hle : Nat.card F - 1 ≤ (Nat.card F - 1) / k := Nat.le_of_dvd hdiv_pos hdiv_dvd
  have hmul_le : (Nat.card F - 1) * k ≤ Nat.card F - 1 := by
    calc (Nat.card F - 1) * k ≤ ((Nat.card F - 1) / k) * k := Nat.mul_le_mul_right k hle
      _ = Nat.card F - 1 := Nat.div_mul_cancel hk_dvd
  nlinarith

/-- If `u : Fˣ` generates `Fˣ` and `F` contains a primitive `m`-th root of unity (`0 < m`), then
`X ^ m - C (u : F)` is irreducible over `F`. -/
theorem irreducible_X_pow_sub_C_of_zpowers_eq_top {F : Type*} [Field F] [Finite F]
    {m : ℕ} [NeZero m] (hζ : ∃ ζ : F, IsPrimitiveRoot ζ m) {u : Fˣ}
    (hu : Subgroup.zpowers u = ⊤) :
    Irreducible (Polynomial.X ^ m - Polynomial.C (u : F)) := by
  refine irreducible_X_pow_sub_C_of_isPrimitiveRoot hζ ?_
  have hord : orderOf (u : F) = Nat.card F - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers (fun x ↦ hu ▸ Subgroup.mem_top x),
      Nat.card_units]
  rw [← hord, IsPrimitiveRoot.iff_def]
  exact ⟨pow_orderOf_eq_one (u : F), fun _ hl ↦ orderOf_dvd_of_pow_eq_one hl⟩

/-- When `m` is prime and `F` contains a primitive `m`-th root of unity, `X ^ m - C r` is
irreducible over `F` if and only if `r ∉ Set.range (powMap F m)`. -/
theorem irreducible_X_pow_sub_C_iff_of_prime {F : Type*} [Field F] {m : ℕ}
    (hm : m.Prime) (hζ : ∃ ζ : F, IsPrimitiveRoot ζ m) {r : F} :
    Irreducible (Polynomial.X ^ m - Polynomial.C r) ↔ r ∉ Set.range (powMap F m) := by
  have hne : NeZero m := ⟨hm.ne_zero⟩
  rw [irreducible_X_pow_sub_C_iff_forall_dvd_notMem_range_powMap hζ]
  constructor
  · intro h
    exact h m dvd_rfl hm.one_lt
  · intro hm_not k hkm hk1
    have hkm_eq : k = m := (hm.eq_one_or_self_of_dvd k hkm).resolve_left hk1.ne'
    simpa [hkm_eq] using hm_not

/-! ### Counting Irreducible Binomials and the Squarefree Non-Root Case -/

/-- Given a finite field `F` containing a primitive `m`-th root of unity (`0 < m`), there exists a
unique positive divisor `M ∣ Nat.card F - 1` such that `m ∣ M`, `natRadical M = natRadical m`,
and `Nat.gcd M ((Nat.card F - 1) / M) = 1`. -/
theorem existsUnique_radical_part_natCard_sub_one {F : Type*} [Field F] [Finite F]
    {m : ℕ} [NeZero m] (hζ : ∃ ζ : F, IsPrimitiveRoot ζ m) :
    ∃! M : ℕ, 0 < M ∧ M ∣ Nat.card F - 1 ∧ m ∣ M ∧ natRadical M = natRadical m ∧
      Nat.gcd M ((Nat.card F - 1) / M) = 1 := by
  let n := Nat.card F - 1
  have hn_pos : 0 < n := Nat.sub_pos_of_lt Finite.one_lt_card
  have hm_dvd : m ∣ n := dvd_natCard_sub_one_of_isPrimitiveRoot hζ
  let s₁ := n.primeFactors.filter (· ∣ m)
  let s₂ := n.primeFactors.filter fun p ↦ ¬ (p ∣ m)
  let M : ℕ := ∏ p ∈ s₁, p ^ n.factorization p
  let M' : ℕ := ∏ p ∈ s₂, p ^ n.factorization p
  have hprod_eq : M * M' = n := by
    calc M * M'
        = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
          simpa [M, M', s₁, s₂] using
            Finset.prod_filter_mul_prod_filter_not n.primeFactors (· ∣ m)
              fun p ↦ p ^ n.factorization p
      _ = n := Nat.prod_factorization_pow_eq_self hn_pos.ne'
  have hM_pos : 0 < M := by
    refine Finset.prod_pos fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    exact pow_pos hp_prime.pos _
  have hM'_pos : 0 < M' := by
    refine Finset.prod_pos fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    exact pow_pos hp_prime.pos _
  have hM_dvd : M ∣ n := ⟨M', hprod_eq.symm⟩
  have hdiv_eq : n / M = M' := by
    rw [← hprod_eq, Nat.mul_div_cancel_left _ hM_pos]
  have hcop_MM' : Nat.Coprime M M' := by
    refine Nat.Coprime.prod_left fun p hp ↦ Nat.Coprime.prod_right fun q hq ↦ ?_
    have hp_mem := Finset.mem_filter.mp hp
    have hq_mem := Finset.mem_filter.mp hq
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem.1
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
    have hpq : p ≠ q := fun h ↦ hq_mem.2 (h ▸ hp_mem.2)
    exact ((Nat.coprime_primes hp_prime hq_prime).mpr hpq).pow _ _
  have hcop : Nat.gcd M (n / M) = 1 := by
    rw [hdiv_eq]
    exact hcop_MM'.gcd_eq_one
  have hm_dvd_M : m ∣ M := by
    have hprime_ndvd_M' : ∀ p : ℕ, p.Prime → p ∣ m → ¬ p ∣ M' := by
      intro p hp hpm hpM'
      obtain ⟨q, hq, hpq⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff _).mp hpM'
      have hq_mem := Finset.mem_filter.mp hq
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp (hp.dvd_of_dvd_pow hpq)
      exact hq_mem.2 (hpeq ▸ hpm)
    refine (Nat.factorization_le_iff_dvd (NeZero.ne m) hM_pos.ne').mp fun p ↦ ?_
    by_cases hp : p.Prime
    · by_cases hpm : p ∣ m
      · have hM'_fac : M'.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (hprime_ndvd_M' p hp hpm)
        have hfac_n : M.factorization p = n.factorization p := by
          have hmul_fac := Nat.factorization_mul hM_pos.ne' hM'_pos.ne'
          rw [hprod_eq] at hmul_fac
          have hadd := congrArg (fun f : ℕ →₀ ℕ ↦ f p) hmul_fac
          simpa [hM'_fac] using hadd.symm
        rw [hfac_n]
        exact (Nat.factorization_le_iff_dvd (NeZero.ne m) hn_pos.ne').mpr hm_dvd p
      · simp [Nat.factorization_eq_zero_of_not_dvd hpm]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hrad : natRadical M = natRadical m := by
    refine (Nat.Squarefree.ext_iff (squarefree_natRadical M) (squarefree_natRadical m)).mpr
      fun p hp ↦ ?_
    rw [prime_dvd_natRadical_iff hM_pos.ne' hp, prime_dvd_natRadical_iff (NeZero.ne m) hp]
    constructor
    · intro hpM
      obtain ⟨q, hq, hpq⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff _).mp hpM
      have hq_mem := Finset.mem_filter.mp hq
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp (hp.dvd_of_dvd_pow hpq)
      exact hpeq ▸ hq_mem.2
    · intro hpm
      exact hpm.trans hm_dvd_M
  refine ⟨M, ⟨hM_pos, hM_dvd, hm_dvd_M, hrad, hcop⟩, ?_⟩
  rintro M₁ ⟨hM₁_pos, hM₁_dvd, _, hrad₁, hcop₁⟩
  have hprime_iff : ∀ p : ℕ, p.Prime → (p ∣ M₁ ↔ p ∣ M) := fun p hp ↦ by
    rw [← prime_dvd_natRadical_iff hM₁_pos.ne' hp, ← prime_dvd_natRadical_iff hM_pos.ne' hp,
      hrad₁, hrad]
  have hdvd_of : ∀ A B : ℕ, 0 < A → 0 < B → A ∣ n → B ∣ n →
      Nat.gcd B (n / B) = 1 → (∀ p : ℕ, p.Prime → p ∣ A → p ∣ B) → A ∣ B := by
    intro A B hA_pos hB_pos hAn hBn hcopB hAB
    refine (Nat.factorization_le_iff_dvd hA_pos.ne' hB_pos.ne').mp fun p ↦ ?_
    by_cases hp : p.Prime
    · by_cases hpA : p ∣ A
      · have hpB : p ∣ B := hAB p hp hpA
        have hnB_pos : 0 < n / B := Nat.div_pos (Nat.le_of_dvd hn_pos hBn) hB_pos
        have hp_ndvd_div : ¬ p ∣ n / B := fun hpd ↦
          hp.not_dvd_one (hcopB ▸ Nat.dvd_gcd hpB hpd)
        have hfac_n : n.factorization p = B.factorization p := by
          have hmul : B * (n / B) = n := Nat.mul_div_cancel' hBn
          have hfac := Nat.factorization_mul hB_pos.ne' hnB_pos.ne'
          rw [hmul] at hfac
          have hadd := congrArg (fun f : ℕ →₀ ℕ ↦ f p) hfac
          simpa [Nat.factorization_eq_zero_of_not_dvd hp_ndvd_div] using hadd
        rw [← hfac_n]
        exact (Nat.factorization_le_iff_dvd hA_pos.ne' hn_pos.ne').mpr hAn p
      · simp [Nat.factorization_eq_zero_of_not_dvd hpA]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.dvd_antisymm
    (hdvd_of M₁ M hM₁_pos hM_pos hM₁_dvd hM_dvd hcop fun p hp h ↦ (hprime_iff p hp).mp h)
    (hdvd_of M M₁ hM_pos hM₁_pos hM_dvd hM₁_dvd hcop₁ fun p hp h ↦ (hprime_iff p hp).mpr h)

private theorem mem_range_powMap_units_iff_orderOf_dvd {F : Type*} [Field F] [Finite F]
    {k : ℕ} (hk_pos : 0 < k) (hk_dvd : k ∣ Nat.card F - 1) (u : Fˣ) :
    (u : F) ∈ Set.range (powMap F k) ↔ orderOf u ∣ (Nat.card F - 1) / k := by
  let n := Nat.card F - 1
  have hn_card : Nat.card Fˣ = n := Nat.card_units F
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hg_ord : orderOf g = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hn_card]
  have hk_mul : k * (n / k) = n := Nat.mul_div_cancel' hk_dvd
  have hdiv_pos : 0 < n / k :=
    Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt Finite.one_lt_card) hk_dvd) hk_pos
  rw [orderOf_dvd_iff_pow_eq_one]
  constructor
  · rintro ⟨b, hb⟩
    rw [powMap_apply] at hb
    have hb_ne : b ≠ 0 := by
      intro hb0
      rw [hb0, zero_pow hk_pos.ne'] at hb
      exact Units.ne_zero u hb.symm
    let v : Fˣ := Units.mk0 b hb_ne
    have hvu : v ^ k = u := Units.ext (by simpa [v] using hb)
    rw [← hvu, ← pow_mul, hk_mul, ← hn_card]
    let _ := Fintype.ofFinite Fˣ
    rw [Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  · intro hu_pow
    obtain ⟨a, ha⟩ := (Submonoid.mem_powers_iff u g).mp (mem_powers_iff_mem_zpowers.mpr (hg u))
    have hga : g ^ (a * (n / k)) = 1 := by
      rw [pow_mul, ha, hu_pow]
    have hdvd_g : n ∣ a * (n / k) := by
      rw [← hg_ord]
      exact orderOf_dvd_of_pow_eq_one (by simpa [hg_ord] using hga)
    have hka : k ∣ a := by
      have hdvd_g' : k * (n / k) ∣ a * (n / k) := by
        rwa [hk_mul]
      exact (Nat.mul_dvd_mul_iff_right hdiv_pos).mp hdvd_g'
    obtain ⟨c, rfl⟩ := hka
    refine ⟨((g ^ c : Fˣ) : F), ?_⟩
    rw [powMap_apply, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm c k, ha]

private theorem irreducible_unit_iff_radical_part_dvd {F : Type*} [Field F] [Finite F]
    {m M : ℕ} [NeZero m] (hζ : ∃ ζ : F, IsPrimitiveRoot ζ m) (hM_pos : 0 < M)
    (hM_dvd : M ∣ Nat.card F - 1) (hmM : m ∣ M) (hrad : natRadical M = natRadical m)
    (hcop : Nat.gcd M ((Nat.card F - 1) / M) = 1) (u : Fˣ) :
    Irreducible (Polynomial.X ^ m - Polynomial.C (u : F)) ↔ M ∣ orderOf u := by
  let n := Nat.card F - 1
  have hm_dvd_n : m ∣ n := dvd_natCard_sub_one_of_isPrimitiveRoot hζ
  have hu_dvd_n : orderOf u ∣ n := by
    change orderOf u ∣ Nat.card F - 1
    rw [← Nat.card_units F]
    exact orderOf_dvd_natCard u
  have hu_pos : 0 < orderOf u := by
    rw [← orderOf_units]
    exact (isLeast_orderOf (Units.ne_zero u)).1.1
  have hord_mul : orderOf u * (n / orderOf u) = n := Nat.mul_div_cancel' hu_dvd_n
  have hstep1 :
      Irreducible (Polynomial.X ^ m - Polynomial.C (u : F)) ↔
        Nat.gcd m (n / orderOf u) = 1 := by
    rw [irreducible_X_pow_sub_C_iff_forall_dvd_notMem_range_powMap hζ]
    have hmem_iff : ∀ k : ℕ, k ∣ m → 1 < k →
        ((u : F) ∈ Set.range (powMap F k) ↔ k ∣ n / orderOf u) := by
      intro k hkm hk1
      rw [mem_range_powMap_units_iff_orderOf_dvd (by omega) (hkm.trans hm_dvd_n)]
      have hk_dvd_n : k ∣ n := hkm.trans hm_dvd_n
      calc orderOf u ∣ n / k
          ↔ orderOf u * k ∣ n := by
            conv_rhs => rw [← Nat.mul_div_cancel' hk_dvd_n, mul_comm k]
            exact (Nat.mul_dvd_mul_iff_right (by omega : 0 < k)).symm
        _ ↔ k ∣ n / orderOf u := by
            conv_lhs => rw [← hord_mul]
            exact Nat.mul_dvd_mul_iff_left hu_pos
    constructor
    · intro h
      by_contra hgcd
      let d := Nat.gcd m (n / orderOf u)
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (NeZero.pos m)
      have hd1 : 1 < d := Nat.lt_of_le_of_ne hd_pos (Ne.symm hgcd)
      exact h d (Nat.gcd_dvd_left _ _) hd1 ((hmem_iff d (Nat.gcd_dvd_left _ _) hd1).mpr
        (Nat.gcd_dvd_right _ _))
    · intro hgcd k hkm hk1 hmem
      have hk_div : k ∣ n / orderOf u := (hmem_iff k hkm hk1).mp hmem
      have hk_gcd : k ∣ Nat.gcd m (n / orderOf u) := Nat.dvd_gcd hkm hk_div
      rw [hgcd] at hk_gcd
      exact absurd (Nat.le_of_dvd zero_lt_one hk_gcd) (by omega)
  rw [hstep1]
  constructor
  · intro hgcd
    have hcop_M : Nat.Coprime M (n / orderOf u) := by
      refine Nat.coprime_of_dvd fun p hp hpM hpdiv ↦ ?_
      have hpm : p ∣ m := by
        rw [← prime_dvd_natRadical_iff (NeZero.ne m) hp, ← hrad,
          prime_dvd_natRadical_iff hM_pos.ne' hp]
        exact hpM
      exact hp.not_dvd_one (hgcd ▸ Nat.dvd_gcd hpm hpdiv)
    have hM_mul : M ∣ orderOf u * (n / orderOf u) := by
      rw [hord_mul]
      exact hM_dvd
    exact hcop_M.dvd_of_dvd_mul_right hM_mul
  · intro hMu
    obtain ⟨h, hh⟩ := hMu
    have hdiv_dvd : n / orderOf u ∣ n / M := by
      have hmul_eq : M * (n / M) = M * (h * (n / orderOf u)) := by
        calc M * (n / M) = n := Nat.mul_div_cancel' hM_dvd
          _ = orderOf u * (n / orderOf u) := hord_mul.symm
          _ = (M * h) * (n / orderOf u) := by rw [hh]
          _ = M * (h * (n / orderOf u)) := by ring
      have hcancel := Nat.mul_left_cancel hM_pos hmul_eq
      exact ⟨h, by rw [hcancel, mul_comm]⟩
    have hcop' : Nat.Coprime M (n / M) := hcop
    have hcop_div : Nat.Coprime M (n / orderOf u) := hcop'.coprime_dvd_right hdiv_dvd
    exact (hcop_div.coprime_dvd_left hmM).gcd_eq_one

/-- For any positive integer `m` such that `F` contains a primitive `m`-th root of unity and
`M` is the `m`-radical part of `Nat.card F - 1`, the number of units `u : Fˣ` for which
`X ^ m - C (u : F)` is irreducible equals `Nat.totient M * ((Nat.card F - 1) / M)`. -/
theorem natCard_units_irreducible_X_pow_sub_C {F : Type*} [Field F] [Finite F]
    {m M : ℕ} [NeZero m] (hζ : ∃ ζ : F, IsPrimitiveRoot ζ m) (hM_pos : 0 < M)
    (hM_dvd : M ∣ Nat.card F - 1) (hmM : m ∣ M) (hrad : natRadical M = natRadical m)
    (hcop : Nat.gcd M ((Nat.card F - 1) / M) = 1) :
    Nat.card {u : Fˣ // Irreducible (Polynomial.X ^ m - Polynomial.C (u : F))} =
      Nat.totient M * ((Nat.card F - 1) / M) := by
  classical
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite Fˣ
  let n := Nat.card F - 1
  have hn_pos : 0 < n := Nat.sub_pos_of_lt Finite.one_lt_card
  have hcard_units : Fintype.card Fˣ = n := by
    rw [Fintype.card_eq_nat_card, Nat.card_units]
  let q := n / M
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hn_pos hM_dvd) hM_pos
  have hMq : M * q = n := Nat.mul_div_cancel' hM_dvd
  have h_equiv :
      {u : Fˣ // Irreducible (Polynomial.X ^ m - Polynomial.C (u : F))} ≃
        {u : Fˣ // M ∣ orderOf u} :=
    Equiv.subtypeEquivRight fun u ↦
      irreducible_unit_iff_radical_part_dvd hζ hM_pos hM_dvd hmM hrad hcop u
  rw [Nat.card_congr h_equiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilter_eq :
      (Finset.univ.filter fun u : Fˣ ↦ M ∣ orderOf u) =
        q.divisors.biUnion fun h ↦ Finset.univ.filter fun u : Fˣ ↦ orderOf u = M * h := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Nat.mem_divisors]
    constructor
    · intro hMu
      obtain ⟨h, hh⟩ := hMu
      have hu_dvd : orderOf u ∣ n := by
        rw [← hcard_units]
        exact orderOf_dvd_card
      have hhq : h ∣ q := by
        rw [hh, ← hMq] at hu_dvd
        exact (Nat.mul_dvd_mul_iff_left hM_pos).mp hu_dvd
      exact ⟨h, ⟨hhq, hq_pos.ne'⟩, hh⟩
    · rintro ⟨h, _, hh⟩
      exact ⟨h, hh⟩
  rw [hfilter_eq, Finset.card_biUnion]
  · have hterm : ∀ h ∈ q.divisors,
        (Finset.univ.filter fun u : Fˣ ↦ orderOf u = M * h).card =
          Nat.totient M * Nat.totient h := by
      intro h hh
      have hhq : h ∣ q := Nat.dvd_of_mem_divisors hh
      have hMh_dvd : M * h ∣ Fintype.card Fˣ := by
        rw [hcard_units, ← hMq]
        exact Nat.mul_dvd_mul_left M hhq
      rw [IsCyclic.card_orderOf_eq_totient hMh_dvd]
      have hcop_q : Nat.Coprime M q := hcop
      exact Nat.totient_mul (hcop_q.coprime_dvd_right hhq)
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Nat.sum_totient]
  · intro h₁ _ h₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    have heq : M * h₁ = M * h₂ := hu₁.symm.trans hu₂
    exact hne (Nat.mul_left_cancel hM_pos heq)

/-- For `2 ≤ m` such that `F` contains a primitive `m`-th root of unity and `M` is the `m`-radical
part of `Nat.card F - 1`, the number of elements `r : F` for which `X ^ m - C r` is irreducible
equals `Nat.totient M * ((Nat.card F - 1) / M)`. -/
theorem natCard_irreducible_X_pow_sub_C {F : Type*} [Field F] [Finite F]
    {m M : ℕ} (hm : 2 ≤ m) (hζ : ∃ ζ : F, IsPrimitiveRoot ζ m) (hM_pos : 0 < M)
    (hM_dvd : M ∣ Nat.card F - 1) (hmM : m ∣ M) (hrad : natRadical M = natRadical m)
    (hcop : Nat.gcd M ((Nat.card F - 1) / M) = 1) :
    Nat.card {r : F // Irreducible (Polynomial.X ^ m - Polynomial.C r)} =
      Nat.totient M * ((Nat.card F - 1) / M) := by
  have hm_ne : NeZero m := ⟨by omega⟩
  have hzero : ¬ Irreducible (Polynomial.X ^ m - Polynomial.C (0 : F)) := by
    rw [irreducible_X_pow_sub_C_iff_forall_dvd_notMem_range_powMap hζ]
    push Not
    exact ⟨m, dvd_rfl, by omega, ⟨0, by simp [powMap_apply, zero_pow (by omega : m ≠ 0)]⟩⟩
  let e : {r : F // Irreducible (Polynomial.X ^ m - Polynomial.C r)} ≃
      {u : Fˣ // Irreducible (Polynomial.X ^ m - Polynomial.C (u : F))} :=
    { toFun := fun ⟨r, hr⟩ ↦
        have hr0 : r ≠ 0 := by
          rintro rfl
          exact hzero hr
        ⟨Units.mk0 r hr0, hr⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨(u : F), hu⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext; rfl
      right_inv := fun ⟨_, _⟩ ↦ by ext; rfl }
  rw [Nat.card_congr e]
  exact natCard_units_irreducible_X_pow_sub_C hζ hM_pos hM_dvd hmM hrad hcop

/-- Boundary counterexample showing that the `2 ≤ m` restriction in
`natCard_irreducible_X_pow_sub_C` cannot be relaxed to `0 < m`: for `F = ZMod 3`,
`m = 1`, and `M = 1`, all hypotheses hold (`F` has a primitive `1`-st root of unity, `1 ∣ 2`,
`1 ∣ 1`, `natRadical 1 = natRadical 1`, `gcd 1 2 = 1`), yet `X ^ 1 - C r` is irreducible for all
`3` elements of `ZMod 3` rather than `Nat.totient 1 * ((3 - 1) / 1) = 2`. -/
theorem counterexample_counting_m_eq_one :
    0 < (1 : ℕ) ∧ (∃ ζ : ZMod 3, IsPrimitiveRoot ζ 1) ∧ 0 < (1 : ℕ) ∧
      1 ∣ Nat.card (ZMod 3) - 1 ∧ 1 ∣ 1 ∧ natRadical 1 = natRadical 1 ∧
      Nat.gcd 1 ((Nat.card (ZMod 3) - 1) / 1) = 1 ∧
      Nat.card {r : ZMod 3 // Irreducible (Polynomial.X ^ (1 : ℕ) - Polynomial.C r)} = 3 ∧
      Nat.totient 1 * ((Nat.card (ZMod 3) - 1) / 1) = 2 := by
  have hirr_all : ∀ r : ZMod 3, Irreducible (Polynomial.X ^ (1 : ℕ) - Polynomial.C r) := fun r ↦ by
    rw [pow_one]
    exact Polynomial.irreducible_X_sub_C r
  have hcard_irr :
      Nat.card {r : ZMod 3 // Irreducible (Polynomial.X ^ (1 : ℕ) - Polynomial.C r)} = 3 := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hirr_all), Nat.card_zmod]
  refine ⟨Nat.one_pos, ⟨1, IsPrimitiveRoot.one⟩, Nat.one_pos, one_dvd _, dvd_rfl, rfl,
    Nat.gcd_one_left _, hcard_irr, ?_⟩
  rw [Nat.card_zmod]
  norm_num

/-- If `m` is squarefree (`0 < m`) and `F` does not contain a primitive `m`-th root of unity, then
`X ^ m - C r` is reducible for every `r : F`. -/
theorem not_irreducible_X_pow_sub_C_of_squarefree_of_not_exists_isPrimitiveRoot {F : Type*}
    [Field F] [Finite F] {m : ℕ} [NeZero m] (hsq : Squarefree m)
    (hζ : ¬ ∃ ζ : F, IsPrimitiveRoot ζ m) (r : F) :
    ¬ Irreducible (Polynomial.X ^ m - Polynomial.C r) := by
  have hm_ndvd : ¬ m ∣ Nat.card F - 1 := fun hdvd ↦
    hζ (TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one hdvd)
  have hex_prime : ∃ d : ℕ, d.Prime ∧ d ∣ m ∧ ¬ d ∣ Nat.card F - 1 := by
    by_contra hnone
    push Not at hnone
    apply hm_ndvd
    have hn_pos : 0 < Nat.card F - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
    refine (Nat.factorization_le_iff_dvd (NeZero.ne m) hn_pos.ne').mp fun d ↦ ?_
    by_cases hd : d.Prime
    · by_cases hdm : d ∣ m
      · have hd_fac : m.factorization d ≤ 1 := hsq.natFactorization_le_one d
        have hdn : d ∣ Nat.card F - 1 := hnone d hd hdm
        have h1 : 1 ≤ (Nat.card F - 1).factorization d :=
          (hd.dvd_iff_one_le_factorization hn_pos.ne').mp hdn
        omega
      · simp [Nat.factorization_eq_zero_of_not_dvd hdm]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hd]
  obtain ⟨d, hd_prime, hd_dvd, hd_ndvd⟩ := hex_prime
  have hcop : Nat.Coprime d (Nat.card F - 1) := hd_prime.coprime_iff_not_dvd.mpr hd_ndvd
  have hpow : ∃ b : F, b ^ d = r := by
    by_cases hr0 : r = 0
    · subst hr0
      exact ⟨0, zero_pow hd_prime.ne_zero⟩
    · let u : Fˣ := Units.mk0 r hr0
      have hu_cop : Nat.Coprime d (orderOf u) :=
        hcop.coprime_dvd_right (Nat.card_units F ▸ orderOf_dvd_natCard u)
      obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime hu_cop
      refine ⟨((u ^ k : Fˣ) : F), ?_⟩
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm k d, pow_mul, hk]
      rfl
  obtain ⟨b, hb⟩ := hpow
  intro hirr
  exact _root_.pow_ne_of_irreducible_X_pow_sub_C hirr hd_dvd hd_prime.ne_one b hb

/-- Under the hypotheses of
`not_irreducible_X_pow_sub_C_of_squarefree_of_not_exists_isPrimitiveRoot`, there are
zero elements `r : F` for which `X ^ m - C r` is irreducible. -/
theorem natCard_irreducible_eq_zero_of_squarefree_of_not_exists_isPrimitiveRoot {F : Type*}
    [Field F] [Finite F] {m : ℕ} [NeZero m] (hsq : Squarefree m)
    (hζ : ¬ ∃ ζ : F, IsPrimitiveRoot ζ m) :
    Nat.card {r : F // Irreducible (Polynomial.X ^ m - Polynomial.C r)} = 0 := by
  have hempty : IsEmpty {r : F // Irreducible (Polynomial.X ^ m - Polynomial.C r)} :=
    ⟨fun ⟨r, hr⟩ ↦
      not_irreducible_X_pow_sub_C_of_squarefree_of_not_exists_isPrimitiveRoot hsq hζ r hr⟩
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

/-! ### Concrete Intended-Domain Benchmark (`ZMod 13`, `m = 4`) -/

section Benchmark

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- Joint intended-domain non-vacuity benchmark over `ZMod 13` for quartic binomials (`m = 4`):
1. `5 : ZMod 13` is a primitive `4`-th root of unity;
2. `2 : ZMod 13` is a primitive `(Nat.card (ZMod 13) - 1)`-th root of unity, so
   `X ^ 4 - C (2 : ZMod 13)` is irreducible;
3. At `r = 12 : ZMod 13`, `t = natOrdMod (orderOf (12 : ZMod 13) * 4) (Nat.card (ZMod 13)) = 2`,
   `X ^ 4 - C (12 : ZMod 13)` has `2` normalized irreducible factors, and
   `FiniteNumberRing 13 4 12 ≃ₐ[ZMod 13] (Fin 2 → GaloisField 13 2)`;
4. With `M = 4`, there are `6` elements `r : ZMod 13` making `X ^ 4 - C r` irreducible. -/
theorem benchmark_zmod13_quartic :
    IsPrimitiveRoot (5 : ZMod 13) 4 ∧
      IsPrimitiveRoot (2 : ZMod 13) (Nat.card (ZMod 13) - 1) ∧
      Irreducible (Polynomial.X ^ 4 - Polynomial.C (2 : ZMod 13)) ∧
      natOrdMod (orderOf (12 : ZMod 13) * 4) (Nat.card (ZMod 13)) = 2 ∧
      (UniqueFactorizationMonoid.normalizedFactors
        (Polynomial.X ^ 4 - Polynomial.C (12 : ZMod 13))).card = 2 ∧
      Nonempty (FiniteNumberRing 13 4 12 ≃ₐ[ZMod 13] (Fin 2 → GaloisField 13 2)) ∧
      Nat.card {r : ZMod 13 // Irreducible (Polynomial.X ^ 4 - Polynomial.C r)} = 6 := by
  have h5_pow4 : (5 : ZMod 13) ^ 4 = 1 := by decide
  have h5_ne : ∀ k : Fin 4, k.1 ≠ 0 → (5 : ZMod 13) ^ k.1 ≠ 1 := by decide
  have hζ5 : IsPrimitiveRoot (5 : ZMod 13) 4 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨h5_pow4, fun l hl ↦ ?_⟩
    have hmod : (5 : ZMod 13) ^ (l % 4) = 1 := by
      have hdiv : (5 : ZMod 13) ^ (4 * (l / 4) + l % 4) = 1 := by
        rwa [Nat.div_add_mod]
      rwa [pow_add, pow_mul, h5_pow4, one_pow, one_mul] at hdiv
    by_contra hndvd
    exact h5_ne ⟨l % 4, Nat.mod_lt l (by decide)⟩ (Nat.dvd_iff_mod_eq_zero.not.mp hndvd) hmod
  have h2_pow12 : (2 : ZMod 13) ^ 12 = 1 := by decide
  have h2_ne : ∀ k : Fin 12, k.1 ≠ 0 → (2 : ZMod 13) ^ k.1 ≠ 1 := by decide
  have hζ2 : IsPrimitiveRoot (2 : ZMod 13) (Nat.card (ZMod 13) - 1) := by
    rw [Nat.card_zmod, IsPrimitiveRoot.iff_def]
    refine ⟨h2_pow12, fun l hl ↦ ?_⟩
    have hmod : (2 : ZMod 13) ^ (l % 12) = 1 := by
      have hdiv : (2 : ZMod 13) ^ (12 * (l / 12) + l % 12) = 1 := by
        rwa [Nat.div_add_mod]
      rwa [pow_add, pow_mul, h2_pow12, one_pow, one_mul] at hdiv
    by_contra hndvd
    exact h2_ne ⟨l % 12, Nat.mod_lt l (by decide)⟩ (Nat.dvd_iff_mod_eq_zero.not.mp hndvd) hmod
  have hirr2 : Irreducible (Polynomial.X ^ 4 - Polynomial.C (2 : ZMod 13)) :=
    irreducible_X_pow_sub_C_of_isPrimitiveRoot ⟨5, hζ5⟩ hζ2
  have h12_sq : (12 : ZMod 13) ^ 2 = 1 := by decide
  have h12_ne1 : (12 : ZMod 13) ^ 1 ≠ 1 := by decide
  have hord12 : orderOf (12 : ZMod 13) = 2 := by
    rw [orderOf_eq_iff (by decide : 0 < 2)]
    refine ⟨h12_sq, fun k hk2 hk0 ↦ ?_⟩
    have hk1 : k = 1 := by omega
    rw [hk1]
    exact h12_ne1
  have h13_sq : (13 : ZMod 8) ^ 2 = 1 := by decide
  have h13_ne1 : (13 : ZMod 8) ^ 1 ≠ 1 := by decide
  have ht : natOrdMod (orderOf (12 : ZMod 13) * 4) (Nat.card (ZMod 13)) = 2 := by
    rw [hord12, Nat.card_zmod, natOrdMod_def, orderOf_eq_iff (by decide : 0 < 2)]
    refine ⟨h13_sq, fun k hk2 hk0 ↦ ?_⟩
    have hk1 : k = 1 := by omega
    rw [hk1]
    exact h13_ne1
  have h12_ne : (12 : ZMod 13) ≠ 0 := by decide
  have hfac12 := equal_degree_factorization_X_pow_sub_C ⟨5, hζ5⟩ h12_ne
  have hcard12 :
      (UniqueFactorizationMonoid.normalizedFactors
        (Polynomial.X ^ 4 - Polynomial.C (12 : ZMod 13))).card = 2 := by
    rw [hfac12.2.2.1, ht]
  have hfinrank : Module.finrank (ZMod 13) (GaloisField 13 2) =
      natOrdMod (orderOf (12 : ZMod 13) * 4) (Nat.card (ZMod 13)) := by
    rw [ht, GaloisField.finrank 13 (by decide : (2 : ℕ) ≠ 0)]
  have hequiv :
      Nonempty (FiniteNumberRing 13 4 12 ≃ₐ[ZMod 13] (Fin 2 → GaloisField 13 2)) := by
    have he := RadicalExtension.nonempty_algEquiv_pi_of_finrank ⟨5, hζ5⟩ h12_ne hfinrank
    rwa [show 4 / natOrdMod (orderOf (12 : ZMod 13) * 4) (Nat.card (ZMod 13)) = 2 from by
      rw [ht]] at he
  have hcount :
      Nat.card {r : ZMod 13 // Irreducible (Polynomial.X ^ 4 - Polynomial.C r)} = 6 := by
    have h4_dvd : 4 ∣ Nat.card (ZMod 13) - 1 := by rw [Nat.card_zmod]; decide
    have hcop : Nat.gcd 4 ((Nat.card (ZMod 13) - 1) / 4) = 1 := by rw [Nat.card_zmod]; decide
    have hc := natCard_irreducible_X_pow_sub_C (by omega : 2 ≤ 4) ⟨5, hζ5⟩ (by omega : 0 < 4)
      h4_dvd dvd_rfl rfl hcop
    rw [Nat.card_zmod] at hc
    rw [hc, show Nat.totient 4 = 2 by decide]
  exact ⟨hζ5, hζ2, hirr2, ht, hcard12, hequiv, hcount⟩

end Benchmark

end Papers.arxiv_2312_01019
