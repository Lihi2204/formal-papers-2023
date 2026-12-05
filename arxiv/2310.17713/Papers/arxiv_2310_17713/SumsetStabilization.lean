module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Tringali, Weihao Yan,
   "A conjecture by Bienvenu and Geroldinger on power monoids", arXiv:2310.17713,
   https://arxiv.org/abs/2310.17713 (DOI: https://doi.org/10.1090/proc/16732).
   Original paper copyright (c) 2023-2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Basic
public import PaperLib.Combinatorics.Additive.NathansonStructure
public import Mathlib.Data.NNRat.Lemmas

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-!
# Section 2 (Part I): Sumset Stabilization in Nonnegative Rationals and Puiseux Monoids

This module formalizes the first part of Section 2 of Tringali and Yan's paper *A conjecture by
Bienvenu and Geroldinger on power monoids* (`sect_2.tex`), through
Lemma `lem:FTAC-decomposition`. It provides:

1. The maximum-element interface `ReducedFinAddPowerMonoid.maxElem` on linearly ordered reduced
   finitary additive power monoids (especially `ℚ≥0` and Puiseux monoids `S : AddSubmonoid ℚ≥0`).
2. Denominator-clearing for finite subsets of `ℚ≥0` containing `0`, expressing `A` and `k • A`
   as `1 / d`-dilates of finite subsets of `ℕ`.
3. Nathanson's sumset structure theorem (`thm:FTAC`) and asymptotic sumset stabilization
   `(k + 1) • A = k • A + {0, max A}` (`lem:FTAC-decomposition`) in both `ℚ≥0` and arbitrary
   Puiseux monoids `S : AddSubmonoid ℚ≥0`.

## Main declarations

- `ReducedFinAddPowerMonoid.maxElem`, `ReducedFinAddPowerMonoid.maxElem_add`,
  `ReducedFinAddPowerMonoid.maxElem_nsmul`, `ReducedFinAddPowerMonoid.maxElem_pair`,
  `ReducedFinAddPowerMonoid.maxElem_eq_zero_iff_of_nonneg`: maximum-element API.
- `NNRat.exists_clear_den_nsmul_eq`: denominator-clearing `1 / d`-dilate correspondence.
- `Nat.nathanson_FTAC`: Nathanson's theorem (`thm:FTAC`).
- `ReducedFinAddPowerMonoid.eventually_succ_nsmul_eq_add_pair_maxElem`: Lemma
  `lem:FTAC-decomposition` on `ℚ≥0`.
- `ReducedFinAddPowerMonoid.eventually_succ_nsmul_eq_add_pair_maxElem_submonoid`: Lemma
  `lem:FTAC-decomposition` inside an arbitrary Puiseux monoid `S : AddSubmonoid ℚ≥0`.

## Source correspondence

- `sect_2.tex`:
  - `\label{thm:FTAC}`: `Nat.nathanson_FTAC`.
  - `\label{lem:FTAC-decomposition}`:
    `ReducedFinAddPowerMonoid.eventually_succ_nsmul_eq_add_pair_maxElem`,
    `ReducedFinAddPowerMonoid.eventually_succ_nsmul_eq_add_pair_maxElem_submonoid`.
-/

@[expose] public section

open scoped Pointwise NNRat

namespace Papers.arxiv_2310_17713

open _root_.ReducedFinAddPowerMonoid

namespace ReducedFinAddPowerMonoid

section MaxElem

/-- The maximum element of a member `X : ReducedFinAddPowerMonoid M` when `M` is linearly
ordered. -/
noncomputable def maxElem {M : Type*} [LinearOrder M] [Zero M]
    (X : ReducedFinAddPowerMonoid M) : M :=
  by
    classical
    exact X.coe_finite.toFinset.max' ⟨0, X.coe_finite.mem_toFinset.mpr X.zero_mem⟩

lemma maxElem_def {M : Type*} [LinearOrder M] [Zero M] (X : ReducedFinAddPowerMonoid M) :
    maxElem X = @Finset.max' M _ X.coe_finite.toFinset
      ⟨0, X.coe_finite.mem_toFinset.mpr X.zero_mem⟩ := by
  classical
  rfl

lemma maxElem_mem {M : Type*} [LinearOrder M] [Zero M] (X : ReducedFinAddPowerMonoid M) :
    maxElem X ∈ X := by
  classical
  exact X.coe_finite.mem_toFinset.mp (Finset.max'_mem _ _)

lemma le_maxElem {M : Type*} [LinearOrder M] [Zero M] {X : ReducedFinAddPowerMonoid M}
    {x : M} (hx : x ∈ X) : x ≤ maxElem X := by
  classical
  exact Finset.le_max' _ x (X.coe_finite.mem_toFinset.mpr hx)

lemma zero_le_maxElem {M : Type*} [LinearOrder M] [Zero M] (X : ReducedFinAddPowerMonoid M) :
    (0 : M) ≤ maxElem X :=
  le_maxElem X.zero_mem

@[simp, grind =]
lemma maxElem_le_iff {M : Type*} [LinearOrder M] [Zero M] {X : ReducedFinAddPowerMonoid M}
    {y : M} : maxElem X ≤ y ↔ ∀ x ∈ X, x ≤ y :=
  ⟨fun h _ hx ↦ (le_maxElem hx).trans h, fun h ↦ h (maxElem X) (maxElem_mem X)⟩

lemma maxElem_eq_iff {M : Type*} [LinearOrder M] [Zero M] {X : ReducedFinAddPowerMonoid M}
    {y : M} : maxElem X = y ↔ y ∈ X ∧ ∀ x ∈ X, x ≤ y :=
  ⟨fun h ↦ h ▸ ⟨maxElem_mem X, fun _ hx ↦ le_maxElem hx⟩,
    fun ⟨hy, hle⟩ ↦ le_antisymm (maxElem_le_iff.mpr hle) (le_maxElem hy)⟩

@[simp, grind =]
lemma maxElem_zero {M : Type*} [LinearOrder M] [Zero M] :
    maxElem (0 : ReducedFinAddPowerMonoid M) = 0 :=
  maxElem_eq_iff.mpr ⟨(0 : ReducedFinAddPowerMonoid M).zero_mem, fun _ hx ↦
    (mem_zero_iff.mp hx).le⟩

@[simp, grind =]
lemma maxElem_pair {M : Type*} [LinearOrder M] [Zero M] {a : M} (ha : 0 ≤ a) :
    maxElem (pair a) = a :=
  maxElem_eq_iff.mpr ⟨mem_pair_iff.mpr (Or.inr rfl), fun x hx ↦ by
    rcases mem_pair_iff.mp hx with rfl | rfl
    · exact ha
    · exact le_rfl⟩

lemma maxElem_eq_zero_iff_of_nonneg {M : Type*} [LinearOrder M] [Zero M]
    (hnonneg : ∀ x : M, 0 ≤ x) {X : ReducedFinAddPowerMonoid M} :
    maxElem X = 0 ↔ X = 0 := by
  constructor
  · intro h
    ext x
    rw [mem_zero_iff]
    exact ⟨fun hx ↦ le_antisymm (h ▸ le_maxElem hx) (hnonneg x), fun hx ↦ hx ▸ X.zero_mem⟩
  · rintro rfl
    exact maxElem_zero

lemma maxElem_add {M : Type*} [AddCommMonoid M] [LinearOrder M] [IsOrderedAddMonoid M]
    (X Y : ReducedFinAddPowerMonoid M) :
    maxElem (X + Y) = maxElem X + maxElem Y := by
  apply maxElem_eq_iff.mpr
  refine ⟨mem_add.mpr ⟨maxElem X, maxElem_mem X, maxElem Y, maxElem_mem Y, rfl⟩, fun z hz ↦ ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
  exact add_le_add (le_maxElem hx) (le_maxElem hy)

@[simp, grind =]
lemma maxElem_nsmul {M : Type*} [AddCommMonoid M] [LinearOrder M] [IsOrderedAddMonoid M]
    (k : ℕ) (X : ReducedFinAddPowerMonoid M) :
    maxElem (k • X) = k • maxElem X := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, maxElem_add, ih, succ_nsmul]

lemma maxElem_map {M N : Type*} [LinearOrder M] [AddZeroClass M] [LinearOrder N]
    [AddZeroClass N] (f : M →+ N) (hf : Monotone f) (X : ReducedFinAddPowerMonoid M) :
    maxElem (map f X) = f (maxElem X) := by
  apply maxElem_eq_iff.mpr
  refine ⟨mem_map.mpr ⟨maxElem X, maxElem_mem X, rfl⟩, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
  exact hf (le_maxElem hx)

lemma coe_maxElem_submonoid {S : AddSubmonoid ℚ≥0} (X : ReducedFinAddPowerMonoid S) :
    ((maxElem X : S) : ℚ≥0) = maxElem (map S.subtype X) :=
  (maxElem_map S.subtype (fun _ _ h ↦ h) X).symm

end MaxElem

end ReducedFinAddPowerMonoid

namespace NNRat

/-- Additive homomorphism `n ↦ n / d` from `ℕ` to `ℚ≥0`. -/
def divNatAddHom (d : ℕ) : ℕ →+ ℚ≥0 where
  toFun n := (n : ℚ≥0) / d
  map_zero' := by simp
  map_add' x y := by
    push_cast
    rw [add_div]

private lemma divNatAddHom_mono (d : ℕ) : Monotone (divNatAddHom d) :=
  fun _ _ h ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg d)

/-- Clearing denominators for a finite subset `A ⊆ ℚ≥0` with `0 ∈ A`: there exist `d > 0` and
`A' : Finset ℕ` with `0 ∈ A'` such that every `k • A` is the `1 / d`-dilate of `k • A'` and
`A.max' _ = (A'.max' _ : ℚ≥0) / d`. -/
theorem exists_clear_den_nsmul_eq (A : Finset ℚ≥0) (h0 : 0 ∈ A) :
    ∃ (d : ℕ), 0 < d ∧ ∃ (A' : Finset ℕ) (h0' : 0 ∈ A'),
      A = A'.image (fun n : ℕ ↦ (n : ℚ≥0) / d) ∧
      (A.max' ⟨0, h0⟩ = (A'.max' ⟨0, h0'⟩ : ℚ≥0) / d) ∧
      ∀ k : ℕ, k • A = (k • A').image (fun n : ℕ ↦ (n : ℚ≥0) / d) := by
  classical
  let d : ℕ := ∏ q ∈ A, q.den
  have hd : 0 < d := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun q _ ↦ q.den_pos.ne')
  let A' : Finset ℕ := A.image (fun q ↦ q.num * (d / q.den))
  have h0' : 0 ∈ A' := Finset.mem_image.mpr ⟨0, h0, by simp⟩
  have hval : ∀ q ∈ A, ((q.num * (d / q.den) : ℕ) : ℚ≥0) / d = q := by
    intro q hq
    have hdvd : q.den ∣ d := Finset.dvd_prod_of_mem NNRat.den hq
    have hd_eq : (d : ℚ≥0) = (q.den : ℚ≥0) * ((d / q.den : ℕ) : ℚ≥0) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    have hdiv_ne : ((d / q.den : ℕ) : ℚ≥0) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hd hdvd) q.den_pos).ne'
    calc ((q.num * (d / q.den) : ℕ) : ℚ≥0) / d
        = ((q.num : ℚ≥0) * ((d / q.den : ℕ) : ℚ≥0)) /
            ((q.den : ℚ≥0) * ((d / q.den : ℕ) : ℚ≥0)) := by
          push_cast [hd_eq]; rfl
      _ = (q.num : ℚ≥0) / q.den := mul_div_mul_right _ _ hdiv_ne
      _ = q := NNRat.num_div_den q
  have hA_eq : A = A'.image (fun n : ℕ ↦ (n : ℚ≥0) / d) := by
    ext q
    simp only [A', Finset.mem_image]
    constructor
    · intro hq
      exact ⟨q.num * (d / q.den), ⟨q, hq, rfl⟩, hval q hq⟩
    · rintro ⟨n, ⟨q₀, hq₀, rfl⟩, rfl⟩
      rwa [hval q₀ hq₀]
  have hmax_eq : A.max' ⟨0, h0⟩ = (A'.max' ⟨0, h0'⟩ : ℚ≥0) / d := by
    apply le_antisymm
    · rw [Finset.max'_le_iff A ⟨0, h0⟩]
      intro q hq
      rw [hA_eq, Finset.mem_image] at hq
      obtain ⟨n, hn, rfl⟩ := hq
      exact divNatAddHom_mono d (Finset.le_max' A' n hn)
    · obtain ⟨q, hq, hqm⟩ := Finset.mem_image.mp (Finset.max'_mem A' ⟨0, h0'⟩)
      rw [← hqm, hval q hq]
      exact Finset.le_max' A q hq
  refine ⟨d, hd, A', h0', hA_eq, hmax_eq, fun k ↦ ?_⟩
  rw [hA_eq]
  change k • (A'.image (divNatAddHom d)) = (k • A').image (divNatAddHom d)
  induction k with
  | zero =>
    rw [zero_nsmul, zero_nsmul]
    ext q
    simp
  | succ k ih => rw [succ_nsmul, succ_nsmul, ih, Finset.image_add]

end NNRat

namespace Nat

/-- **Nathanson's theorem (`thm:FTAC`)**: for a finite subset `A ⊆ ℕ` with `0 ∈ A` and
`A.gcd id = 1`, setting `a := A.max' ⟨0, h0⟩` and `n := #A - 1`, there exist `b, c : ℕ` and
subsets `B ⊆ Finset.Icc 0 ((b : ℤ) - 2)` and `C ⊆ Finset.Icc 0 ((c : ℤ) - 2)` such that
`k • A = B ∪ ⟦b, k * a - c⟧ ∪ (k * a - C)` (in `ℤ`) for all `k ≥ a ^ 2 * n`. -/
theorem nathanson_FTAC {A : Finset ℕ} (h0 : 0 ∈ A) (hgcd : A.gcd id = 1) :
    let a : ℕ := A.max' ⟨0, h0⟩
    let n : ℕ := A.card - 1
    ∃ (b c : ℕ) (B C : Finset ℤ),
      B ⊆ Finset.Icc 0 ((b : ℤ) - 2) ∧
      C ⊆ Finset.Icc 0 ((c : ℤ) - 2) ∧
      ∀ k : ℕ, a ^ 2 * n ≤ k →
        (k • A).image (Nat.cast : ℕ → ℤ) =
          B ∪ Finset.Icc (b : ℤ) (((k * a : ℕ) : ℤ) - (c : ℤ)) ∪
            C.image (fun x ↦ (((k * a : ℕ) : ℤ) - x)) :=
  Finset.exists_nathanson_sumset_decomp h0 hgcd

end Nat

namespace ReducedFinAddPowerMonoid

private lemma coe_nsmul_eq_finset_coe {M : Type*} [AddCommMonoid M] [DecidableEq M]
    (A : ReducedFinAddPowerMonoid M) (Af : Finset M) (hAf : (Af : Set M) = A) (k : ℕ) :
    ((k • A : ReducedFinAddPowerMonoid M) : Set M) = ((k • Af : Finset M) : Set M) := by
  rw [coe_nsmul, Finset.coe_nsmul, hAf]

/-- **Sumset stabilization in `ℚ≥0` (`lem:FTAC-decomposition`)**: for every
`A ∈ P_{fin,0}(ℚ≥0)`, `(k + 1) • A = k • A + {0, A.maxElem}` for all sufficiently large
`k : ℕ`. -/
theorem eventually_succ_nsmul_eq_add_pair_maxElem (A : ReducedFinAddPowerMonoid ℚ≥0) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, (k + 1) • A = k • A + pair (maxElem A) := by
  classical
  let Af : Finset ℚ≥0 := A.coe_finite.toFinset
  have hAf : (Af : Set ℚ≥0) = A := Set.Finite.coe_toFinset A.coe_finite
  have h0 : (0 : ℚ≥0) ∈ Af := A.coe_finite.mem_toFinset.mpr A.zero_mem
  obtain ⟨d, _, A', h0', _, hmax_eq, hnsmul_eq⟩ := NNRat.exists_clear_den_nsmul_eq Af h0
  obtain ⟨k₀, hk₀⟩ := Finset.eventually_succ_nsmul_eq_add_pair_max_nat h0'
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hstab := hk₀ k hk
  apply SetLike.coe_injective
  have hpair_coe : ({(0 : ℚ≥0), maxElem A} : Set ℚ≥0) =
      (({(0 : ℚ≥0), maxElem A} : Finset ℚ≥0) : Set ℚ≥0) := by simp
  rw [coe_nsmul_eq_finset_coe A Af hAf (k + 1), coe_add, coe_nsmul_eq_finset_coe A Af hAf k,
    coe_pair, hpair_coe, ← Finset.coe_add]
  congr 1
  rw [hnsmul_eq (k + 1), hstab, hnsmul_eq k]
  let f : ℕ →+ ℚ≥0 := NNRat.divNatAddHom d
  have hpair_img : ({0, maxElem A} : Finset ℚ≥0) =
      ({0, A'.max' ⟨0, h0'⟩} : Finset ℕ).image (fun n : ℕ ↦ (n : ℚ≥0) / d) := by
    have hAmax : maxElem A = Af.max' ⟨0, h0⟩ := rfl
    rw [hAmax, hmax_eq]
    ext q
    simp
  rw [hpair_img]
  exact Finset.image_add f (s := k • A') (t := {0, A'.max' ⟨0, h0'⟩})

/-- **Sumset stabilization in an arbitrary Puiseux monoid**: for any Puiseux monoid
`S : AddSubmonoid ℚ≥0` and `A ∈ P_{fin,0}(S)`, `(k + 1) • A = k • A + {0, A.maxElem}` for all
sufficiently large `k : ℕ`. -/
theorem eventually_succ_nsmul_eq_add_pair_maxElem_submonoid {S : AddSubmonoid ℚ≥0}
    (A : ReducedFinAddPowerMonoid S) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, (k + 1) • A = k • A + pair (maxElem A) := by
  obtain ⟨k₀, hk₀⟩ := eventually_succ_nsmul_eq_add_pair_maxElem (map S.subtype A)
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hmap_eq := hk₀ k hk
  have hinj : Function.Injective (map S.subtype) := by
    intro X Y hXY
    ext x
    have hx := SetLike.ext_iff.mp hXY (x : ℚ≥0)
    simpa only [mem_map, AddSubmonoid.coe_subtype, Subtype.coe_inj, exists_eq_right] using hx
  apply hinj
  rw [map_nsmul, map_add, map_nsmul, map_pair]
  have hsub : S.subtype (maxElem A) = maxElem (map S.subtype A) := coe_maxElem_submonoid A
  rw [hsub]
  exact hmap_eq

end ReducedFinAddPowerMonoid

end Papers.arxiv_2310_17713
