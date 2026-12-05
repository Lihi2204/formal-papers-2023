module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Param Parekh, Paavan Parekh, Sourav Deb,
   Manish K Gupta, "On the Classification of Weierstrass Elliptic Curves over $\mathbb{Z}_n$",
   arXiv:2310.11768 (v2), https://arxiv.org/abs/2310.11768v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Parity
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Number-Theoretic Power Residue Preliminaries Modulo `n` and Primes

This module formalizes the Section 4 power-residue and primitive-root preliminaries in
`main-25July.tex` (`arXiv:2310.11768v2`), together with the
prime-modulus specializations used downstream, proven under standard Lean axioms from
`ZMod.isCyclic_units_iff`, `ZMod.card_units_eq_totient`, `ZMod.exists_sq_eq_neg_one_iff`, and
`legendreSym.at_neg`.

## Main declarations

- `powerResidueSet`, `isPowerResidue`: the solution set $A^k_u(n) = \{x \in \mathbb{Z}_n \mid
  x^k = u\}$ and the corresponding $k$-th power residue predicate.
- `isPrimitiveRootMod`, `isPrimitiveRootMod_def`, `isPrimitiveRootMod_iff_zpowers_eq_top`,
  `exists_isPrimitiveRootMod_iff_isCyclic`, `exists_isPrimitiveRootMod_iff`: primitive roots
  modulo `n` and their existence iff `IsCyclic (ZMod n)ˣ` (iff `n ∈ {0, 1, 2, 4, p^m, 2p^m}`).
- `exists_pow_eq_iff_pow_div_gcd_eq_one_of_isCyclic`,
  `isPowerResidue_iff_pow_div_gcd_eq_one_of_isCyclic`,
  `card_filter_isUnit_and_isPowerResidue_of_isCyclic`, `natCard_powerResidueSet_of_isCyclic`,
  `card_filter_pow_eq_gcd_of_isCyclic`: general Euler's criterion, residue counts, and unit
  $k$-th power residue multiplicities whenever `(ZMod n)ˣ` is cyclic.
- `exists_pow_eq_iff_pow_div_gcd_eq_one`, `natCard_powerResidueSet_eq_gcd`,
  `card_filter_pow_eq_gcd`, `card_filter_ne_zero_and_isPowerResidue`: prime-modulus
  specializations for $x^k \equiv a \pmod{p}$.
- `card_filter_ne_zero_and_isPowerResidue_three_of_mod_three_eq_one`,
  `card_filter_cube_eq_three_of_mod_three_eq_one`,
  `isPowerResidue_three_of_mod_three_eq_two`,
  `card_filter_ne_zero_and_isPowerResidue_three_of_mod_three_eq_two`,
  `card_filter_cube_eq_one_of_mod_three_eq_two`: cubic residue counts and fiber multiplicities.
- `isSquare_zmod_five_iff`, `isSquare_neg_iff_of_mod_four_eq_one`,
  `isSquare_neg_iff_not_isSquare_of_mod_four_eq_three`: quadratic residues modulo `5` and
  behavior of negation on quadratic residues modulo odd primes.
- `isSquare_and_isPowerResidue_three_iff_six`,
  `card_filter_ne_zero_and_isSquare_and_cube_of_mod_three_eq_two`,
  `card_filter_ne_zero_and_isSquare_and_cube_of_mod_three_eq_one`: counts of simultaneous
  quadratic and cubic residues (sixth power residues) modulo odd primes.
- `card_filter_sq_eq_two`, `card_filter_sq_eq_zero`, `card_filter_ne_zero_and_isSquare`:
  quadratic residue multiplicities and counts modulo odd primes.
- `card_filter_cube_add_sq_eq_zero`, `natCard_cube_add_sq_eq_zero`: exact count of solutions to
  $s^3 + t^2 = 0$ over $\mathbb{Z}_p$ for $p > 3$ via the four-case residue decomposition.

## Source correspondence

- `main-25July.tex` (`arXiv:2310.11768v2`, Section 4):
  - Lines 339-341: `isPrimitiveRootMod`, `exists_isPrimitiveRootMod_iff`.
  - Lines 343-353: `isSquare_zmod_five_iff`, `isPowerResidue`, `powerResidueSet` ($A^k_u(n)$).
  - Lines 433-448: `exists_pow_eq_iff_pow_div_gcd_eq_one_of_isCyclic`,
    `isPowerResidue_iff_pow_div_gcd_eq_one_of_isCyclic`,
    `card_filter_isUnit_and_isPowerResidue_of_isCyclic`.
  - Lines 451-455: `natCard_powerResidueSet_of_isCyclic`,
    `card_filter_pow_eq_gcd_of_isCyclic`.
  - Prime-modulus corollaries: Euler's criterion, cubic, quadratic, and sixth residues, and
    `card_filter_cube_add_sq_eq_zero`.
-/

public section

namespace Papers.arxiv_2310_11768

open Finset

section PowerResidue

/-- The set $A^k_u(n) = \{x \in \mathbb{Z}_n \mid x^k = u\}$ of $k$-th roots of `u` in
`ZMod n`. -/
def powerResidueSet (k n : ℕ) (u : ZMod n) : Set (ZMod n) :=
  {x : ZMod n | x ^ k = u}

/-- Unfolding formula for `powerResidueSet`. -/
theorem powerResidueSet_def (k n : ℕ) (u : ZMod n) :
    powerResidueSet k n u = {x : ZMod n | x ^ k = u} := by
  rfl

/-- Membership characterization for `powerResidueSet`. -/
@[simp, grind =]
theorem mem_powerResidueSet {k n : ℕ} {u x : ZMod n} :
    x ∈ powerResidueSet k n u ↔ x ^ k = u := by
  rfl

/-- Predicate stating that `u : ZMod n` is a $k$-th power residue modulo `n`. -/
def isPowerResidue (k n : ℕ) (u : ZMod n) : Prop :=
  ∃ x : ZMod n, x ^ k = u

/-- Unfolding formula for `isPowerResidue`. -/
theorem isPowerResidue_def (k n : ℕ) (u : ZMod n) :
    isPowerResidue k n u = (∃ x : ZMod n, x ^ k = u) := by
  rfl

/-- Equivalence between `isPowerResidue k n u` and existence of a $k$-th root in `ZMod n`. -/
theorem isPowerResidue_iff {k n : ℕ} {u : ZMod n} :
    isPowerResidue k n u ↔ ∃ x : ZMod n, x ^ k = u := by
  rfl

/-- Decidability of `isPowerResidue` over `ZMod n` when `n ≠ 0`. -/
instance instDecidableIsPowerResidue (k n : ℕ) [NeZero n] (u : ZMod n) :
    Decidable (isPowerResidue k n u) :=
  decidable_of_iff (∃ x : ZMod n, x ^ k = u) isPowerResidue_iff.symm

/-- `u` is a $k$-th power residue iff `powerResidueSet k n u` is nonempty. -/
theorem isPowerResidue_iff_nonempty_powerResidueSet {k n : ℕ} {u : ZMod n} :
    isPowerResidue k n u ↔ (powerResidueSet k n u).Nonempty := by
  rw [isPowerResidue_iff, powerResidueSet_def]
  rfl

/-- Second-power residues in `ZMod n` coincide with squares. -/
theorem isPowerResidue_two_iff_isSquare {n : ℕ} {u : ZMod n} :
    isPowerResidue 2 n u ↔ IsSquare u := by
  simp only [isPowerResidue_iff, isSquare_iff_exists_sq, eq_comm]

/-- Every element of `ZMod n` is a first-power residue. -/
theorem isPowerResidue_one (n : ℕ) (u : ZMod n) : isPowerResidue 1 n u :=
  ⟨u, pow_one u⟩

/-- `0` is a $k$-th power residue for every `k > 0`. -/
theorem isPowerResidue_zero_of_pos {k : ℕ} (hk : 0 < k) (n : ℕ) : isPowerResidue k n 0 :=
  ⟨0, zero_pow hk.ne'⟩

/-- `1` is a $k$-th power residue for every `k`. -/
theorem isPowerResidue_one_right (k n : ℕ) : isPowerResidue k n 1 :=
  ⟨1, one_pow k⟩

/-- The product of two $k$-th power residues is a $k$-th power residue. -/
theorem isPowerResidue_mul {k n : ℕ} {u v : ZMod n}
    (hu : isPowerResidue k n u) (hv : isPowerResidue k n v) :
    isPowerResidue k n (u * v) := by
  rcases hu with ⟨x, rfl⟩
  rcases hv with ⟨y, rfl⟩
  exact ⟨x * y, mul_pow x y k⟩

/-- Relation between `Nat.card (powerResidueSet k n u)` and the filtered `Finset` cardinality
when `n ≠ 0`. -/
theorem natCard_powerResidueSet_eq_card_filter {k n : ℕ} [NeZero n] (u : ZMod n) :
    Nat.card (powerResidueSet k n u) = #{x : ZMod n | x ^ k = u} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext x
  simp [mem_powerResidueSet]

/-- `u` is a $k$-th power residue iff `{x : ZMod n | x ^ k = u}` has positive cardinality. -/
theorem isPowerResidue_iff_card_filter_pos {k n : ℕ} [NeZero n] {u : ZMod n} :
    isPowerResidue k n u ↔ 0 < #{x : ZMod n | x ^ k = u} := by
  rw [Finset.card_pos]
  simp [Finset.Nonempty, isPowerResidue_iff]

/-- If `u` is not a $k$-th power residue, `{x : ZMod n | x ^ k = u}` is empty. -/
theorem card_filter_pow_eq_zero_of_not_isPowerResidue {k n : ℕ} [NeZero n] {u : ZMod n}
    (h : ¬ isPowerResidue k n u) : #{x : ZMod n | x ^ k = u} = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx
  exact h ⟨x, hx⟩

end PowerResidue

section PrimitiveRoots

/-- `g : ZMod n` is a primitive root modulo `n` if `g` is a unit and its nonnegative powers
surject onto the units of `ZMod n`. -/
def isPrimitiveRootMod (n : ℕ) (g : ZMod n) : Prop :=
  IsUnit g ∧ ∀ a : ZMod n, IsUnit a → ∃ k : ℕ, g ^ k = a

/-- Unfolding formula for `isPrimitiveRootMod`. -/
theorem isPrimitiveRootMod_def (n : ℕ) (g : ZMod n) :
    isPrimitiveRootMod n g =
      (IsUnit g ∧ ∀ a : ZMod n, IsUnit a → ∃ k : ℕ, g ^ k = a) := by
  rfl

private theorem zmod_zero_unit_eq (u : (ZMod 0)ˣ) : u = 1 ∨ u = -1 :=
  Int.units_eq_one_or (u : ℤˣ)

/-- A unit `g : ZMod n` is a primitive root modulo `n` iff `hg.unit` generates `(ZMod n)ˣ`. -/
theorem isPrimitiveRootMod_iff_zpowers_eq_top {n : ℕ} {g : ZMod n} (hg : IsUnit g) :
    isPrimitiveRootMod n g ↔ Subgroup.zpowers hg.unit = ⊤ := by
  rw [isPrimitiveRootMod_def, eq_top_iff]
  constructor
  · rintro ⟨_, hgen⟩ u _
    obtain ⟨k, hk⟩ := hgen (u : ZMod n) u.isUnit
    refine Subgroup.mem_zpowers_iff.mpr ⟨(k : ℤ), Units.ext ?_⟩
    simpa using hk
  · intro htop
    refine ⟨hg, fun a ha => ?_⟩
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (htop (Subgroup.mem_top ha.unit))
    rcases eq_or_ne n 0 with rfl | hn
    · rcases zmod_zero_unit_eq hg.unit with h1 | hneg
      · rw [h1, one_zpow] at hz
        exact ⟨0, by simpa using congrArg (Units.val : (ZMod 0)ˣ → ZMod 0) hz⟩
      · rcases zmod_zero_unit_eq ha.unit with ha1 | haneg
        · exact ⟨0, by simpa using congrArg (Units.val : (ZMod 0)ˣ → ZMod 0) ha1.symm⟩
        · have hga : g = a := by
            simpa using congrArg (Units.val : (ZMod 0)ˣ → ZMod 0) (hneg.trans haneg.symm)
          exact ⟨1, by rw [pow_one, hga]⟩
    · have : NeZero n := ⟨hn⟩
      have hd : 0 < orderOf hg.unit := orderOf_pos hg.unit
      have hrem : 0 ≤ z % (orderOf hg.unit : ℤ) :=
        Int.emod_nonneg z (Nat.cast_ne_zero.mpr hd.ne')
      let k : ℕ := (z % (orderOf hg.unit : ℤ)).toNat
      have hk_eq : (k : ℤ) = z % (orderOf hg.unit : ℤ) := Int.toNat_of_nonneg hrem
      have hzpow : hg.unit ^ (k : ℤ) = ha.unit := by
        rw [← hz]
        conv_rhs =>
          rw [← Int.mul_ediv_add_emod z (orderOf hg.unit : ℤ), zpow_add, zpow_mul,
            zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul, ← hk_eq]
      exact ⟨k, by simpa using congrArg (Units.val : (ZMod n)ˣ → ZMod n) hzpow⟩

/-- There exists a primitive root modulo `n` iff `(ZMod n)ˣ` is cyclic. -/
theorem exists_isPrimitiveRootMod_iff_isCyclic (n : ℕ) :
    (∃ g : ZMod n, isPrimitiveRootMod n g) ↔ IsCyclic (ZMod n)ˣ := by
  constructor
  · rintro ⟨g, hg⟩
    have hgu : IsUnit g := (isPrimitiveRootMod_def n g ▸ hg).1
    exact isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨hgu.unit, (isPrimitiveRootMod_iff_zpowers_eq_top hgu).mp hg⟩
  · intro hcyc
    obtain ⟨u, hu⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
    refine ⟨(u : ZMod n), (isPrimitiveRootMod_iff_zpowers_eq_top u.isUnit).mpr ?_⟩
    have hunit : u.isUnit.unit = u := Units.ext rfl
    rwa [hunit]

/-- A primitive root modulo `n` exists iff `n` is `0`, `1`, `2`, `4`, `p ^ m`, or `2 * p ^ m`
for an odd prime `p` and `1 ≤ m`. -/
theorem exists_isPrimitiveRootMod_iff (n : ℕ) :
    (∃ g : ZMod n, isPrimitiveRootMod n g) ↔
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4 ∨
        ∃ p m : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ m ∧ (n = p ^ m ∨ n = 2 * p ^ m) :=
  (exists_isPrimitiveRootMod_iff_isCyclic n).trans (ZMod.isCyclic_units_iff n)

end PrimitiveRoots

section GeneralCyclicResidues

/-- General Euler's criterion: when `n ≠ 0`, `(ZMod n)ˣ` is cyclic, `1 ≤ k`, and `a : ZMod n`
is a unit, `x ^ k = a` has a solution iff
`a ^ (Nat.totient n / Nat.gcd k (Nat.totient n)) = 1`. -/
theorem exists_pow_eq_iff_pow_div_gcd_eq_one_of_isCyclic {n k : ℕ} [NeZero n]
    [IsCyclic (ZMod n)ˣ] (hk : 1 ≤ k) {a : ZMod n} (ha : IsUnit a) :
    (∃ x : ZMod n, x ^ k = a) ↔
      a ^ (Nat.totient n / Nat.gcd k (Nat.totient n)) = 1 := by
  have hk0 : k ≠ 0 := by omega
  let u : (ZMod n)ˣ := ha.unit
  let f : (ZMod n)ˣ →* (ZMod n)ˣ := powMonoidHom k
  let m : ℕ := Nat.totient n / Nat.gcd k (Nat.totient n)
  let g : (ZMod n)ˣ →* (ZMod n)ˣ := powMonoidHom m
  have hcard : Nat.card (ZMod n)ˣ = Nat.totient n := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hrange : (∃ x : ZMod n, x ^ k = a) ↔ u ∈ f.range := by
    constructor
    · rintro ⟨x, hx⟩
      have hxu : IsUnit x := (isUnit_pow_iff hk0).mp (hx ▸ ha)
      refine ⟨hxu.unit, Units.ext ?_⟩
      simpa [f, u] using hx
    · rintro ⟨y, hy⟩
      refine ⟨(y : ZMod n), ?_⟩
      simpa [f, u] using congrArg (Units.val : (ZMod n)ˣ → ZMod n) hy
  have hsub : f.range = g.ker := by
    rw [IsCyclic.subgroup_eq_iff_card_eq, IsCyclic.card_powMonoidHom_range,
      IsCyclic.card_powMonoidHom_ker, hcard, Nat.gcd_comm (Nat.totient n) k]
    have hm : m ∣ Nat.totient n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k (Nat.totient n))
    exact (Nat.gcd_eq_right hm).symm
  rw [hrange, hsub, MonoidHom.mem_ker]
  change u ^ m = 1 ↔ a ^ m = 1
  rw [Units.ext_iff]
  simp [u, m]

/-- `isPowerResidue` form of general Euler's criterion when `(ZMod n)ˣ` is cyclic. -/
theorem isPowerResidue_iff_pow_div_gcd_eq_one_of_isCyclic {n k : ℕ} [NeZero n]
    [IsCyclic (ZMod n)ˣ] (hk : 1 ≤ k) {a : ZMod n} (ha : IsUnit a) :
    isPowerResidue k n a ↔ a ^ (Nat.totient n / Nat.gcd k (Nat.totient n)) = 1 :=
  (isPowerResidue_iff).trans (exists_pow_eq_iff_pow_div_gcd_eq_one_of_isCyclic hk ha)

/-- When `n ≠ 0`, `(ZMod n)ˣ` is cyclic, and `1 ≤ k`, the number of unit $k$-th power residues
in `ZMod n` equals `Nat.totient n / Nat.gcd k (Nat.totient n)`. -/
theorem card_filter_isUnit_and_isPowerResidue_of_isCyclic {n k : ℕ} [NeZero n]
    [IsCyclic (ZMod n)ˣ] (hk : 1 ≤ k) :
    #{a : ZMod n | IsUnit a ∧ isPowerResidue k n a} =
      Nat.totient n / Nat.gcd k (Nat.totient n) := by
  classical
  have hk0 : k ≠ 0 := by omega
  let f : (ZMod n)ˣ →* (ZMod n)ˣ := powMonoidHom k
  let e : f.range ≃ {a : ZMod n // IsUnit a ∧ isPowerResidue k n a} :=
    { toFun := fun u =>
        ⟨(u.1 : ZMod n), u.1.isUnit, by
          obtain ⟨y, hy⟩ := u.2
          refine ⟨(y : ZMod n), ?_⟩
          simpa [f] using congrArg (Units.val : (ZMod n)ˣ → ZMod n) hy⟩
      invFun := fun a =>
        ⟨a.2.1.unit, by
          obtain ⟨x, hx⟩ := a.2.2
          have hxu : IsUnit x := (isUnit_pow_iff hk0).mp (hx ▸ a.2.1)
          refine ⟨hxu.unit, Units.ext ?_⟩
          simpa [f] using hx⟩
      left_inv := fun u => Subtype.ext (Units.ext rfl)
      right_inv := fun a => Subtype.ext rfl }
  have hcard : #{a : ZMod n | IsUnit a ∧ isPowerResidue k n a} =
      Nat.card {a : ZMod n // IsUnit a ∧ isPowerResidue k n a} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard, ← Nat.card_congr e, IsCyclic.card_powMonoidHom_range,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.gcd_comm]

/-- When `n ≠ 0`, `(ZMod n)ˣ` is cyclic, `1 ≤ k`, and `a : ZMod n` is a unit $k$-th power
residue, `powerResidueSet k n a` has cardinality `Nat.gcd k (Nat.totient n)`. -/
theorem natCard_powerResidueSet_of_isCyclic {n k : ℕ} [NeZero n] [IsCyclic (ZMod n)ˣ]
    (hk : 1 ≤ k) {a : ZMod n} (ha : IsUnit a) (hres : isPowerResidue k n a) :
    Nat.card (powerResidueSet k n a) = Nat.gcd k (Nat.totient n) := by
  have hk0 : k ≠ 0 := by omega
  obtain ⟨x₀, hx₀⟩ := hres
  have hx₀u : IsUnit x₀ := (isUnit_pow_iff hk0).mp (hx₀ ▸ ha)
  let u : (ZMod n)ˣ := ha.unit
  let y₀ : (ZMod n)ˣ := hx₀u.unit
  have hy₀ : y₀ ^ k = u := Units.ext (by simpa [y₀, u] using hx₀)
  let f : (ZMod n)ˣ →* (ZMod n)ˣ := powMonoidHom k
  have hunit : ∀ x : powerResidueSet k n a, IsUnit x.1 := by
    intro x
    have hx : x.1 ^ k = a := x.2
    exact (isUnit_pow_iff hk0).mp (by rw [hx]; exact ha)
  let e : powerResidueSet k n a ≃ f.ker :=
    { toFun := fun x =>
        ⟨(hunit x).unit * y₀⁻¹, by
          rw [MonoidHom.mem_ker, powMonoidHom_apply, mul_pow, inv_pow, hy₀]
          have hx2 : (x : ZMod n) ^ k = a := x.2
          have hxk : (hunit x).unit ^ k = u := Units.ext (by simpa [u] using hx2)
          rw [hxk, mul_inv_cancel]⟩
      invFun := fun z =>
        ⟨((z.1 * y₀ : (ZMod n)ˣ) : ZMod n), by
          rw [mem_powerResidueSet]
          have hz : z.1 ^ k = 1 := z.2
          have hmul : (z.1 * y₀) ^ k = u := by rw [mul_pow, hz, one_mul, hy₀]
          simpa [u] using congrArg (Units.val : (ZMod n)ˣ → ZMod n) hmul⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun z => Subtype.ext (Units.ext (by simp)) }
  rw [Nat.card_congr e, IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.gcd_comm]

/-- `Finset` cardinality form of unit $k$-th power residue multiplicity when `(ZMod n)ˣ`
is cyclic. -/
theorem card_filter_pow_eq_gcd_of_isCyclic {n k : ℕ} [NeZero n] [IsCyclic (ZMod n)ˣ]
    (hk : 1 ≤ k) {a : ZMod n} (ha : IsUnit a) (hres : isPowerResidue k n a) :
    #{x : ZMod n | x ^ k = a} = Nat.gcd k (Nat.totient n) := by
  rw [← natCard_powerResidueSet_eq_card_filter, natCard_powerResidueSet_of_isCyclic hk ha hres]

end GeneralCyclicResidues

section GeneralPrimeResidues

/-- General Euler criterion modulo a prime `p`: for nonzero `a : ZMod p`, `x ^ k = a` has a
solution iff `a ^ ((p - 1) / Nat.gcd k (p - 1)) = 1`. -/
theorem exists_pow_eq_iff_pow_div_gcd_eq_one {p k : ℕ} [Fact p.Prime] {a : ZMod p}
    (ha : a ≠ 0) :
    (∃ x : ZMod p, x ^ k = a) ↔ a ^ ((p - 1) / Nat.gcd k (p - 1)) = 1 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have hpos : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
    simp [Nat.gcd_zero_left, Nat.div_self hpos, eq_comm]
  · have : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime Fact.out
    simpa [Nat.totient_prime Fact.out] using
      exists_pow_eq_iff_pow_div_gcd_eq_one_of_isCyclic (Nat.pos_of_ne_zero hk0) ha.isUnit

/-- `isPowerResidue` form of Euler's criterion modulo a prime `p`. -/
theorem isPowerResidue_iff_pow_div_gcd_eq_one {p k : ℕ} [Fact p.Prime] {a : ZMod p}
    (ha : a ≠ 0) :
    isPowerResidue k p a ↔ a ^ ((p - 1) / Nat.gcd k (p - 1)) = 1 :=
  (isPowerResidue_iff).trans (exists_pow_eq_iff_pow_div_gcd_eq_one ha)

/-- When `0 < k` and nonzero `a : ZMod p` is a $k$-th power residue, the solution set
`powerResidueSet k p a` has cardinality `Nat.gcd k (p - 1)`. -/
theorem natCard_powerResidueSet_eq_gcd {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    {a : ZMod p} (ha : a ≠ 0) (h : ∃ x : ZMod p, x ^ k = a) :
    Nat.card (powerResidueSet k p a) = Nat.gcd k (p - 1) := by
  have : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime Fact.out
  simpa [Nat.totient_prime Fact.out] using
    natCard_powerResidueSet_of_isCyclic hk ha.isUnit h

/-- `Finset` cardinality form: when `0 < k`, nonzero `a : ZMod p`, and `∃ x, x ^ k = a`,
`#{x : ZMod p | x ^ k = a} = Nat.gcd k (p - 1)`. -/
theorem card_filter_pow_eq_gcd {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    {a : ZMod p} (ha : a ≠ 0) (h : ∃ x : ZMod p, x ^ k = a) :
    #{x : ZMod p | x ^ k = a} = Nat.gcd k (p - 1) := by
  rw [← natCard_powerResidueSet_eq_card_filter, natCard_powerResidueSet_eq_gcd hk ha h]

/-- In `ZMod p`, `0` is the unique $k$-th root of `0` whenever `0 < k`. -/
theorem card_filter_pow_eq_zero {p k : ℕ} [Fact p.Prime] (hk : 0 < k) :
    #{x : ZMod p | x ^ k = 0} = 1 := by
  have hset : ({x : ZMod p | x ^ k = 0} : Finset (ZMod p)) = ({0} : Finset (ZMod p)) := by
    ext x
    simp [pow_eq_zero_iff hk.ne']
  rw [hset, card_singleton]

/-- Number of nonzero $k$-th power residues in `ZMod p` equals `(p - 1) / Nat.gcd k (p - 1)`. -/
theorem card_filter_ne_zero_and_isPowerResidue {p k : ℕ} [Fact p.Prime] :
    #{a : ZMod p | a ≠ 0 ∧ isPowerResidue k p a} = (p - 1) / Nat.gcd k (p - 1) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have hpos : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
    have hset : ({a : ZMod p | a ≠ 0 ∧ isPowerResidue 0 p a} : Finset (ZMod p)) = {1} := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_singleton, isPowerResidue_iff, pow_zero]
      constructor
      · rintro ⟨_, _, h1⟩
        exact h1.symm
      · rintro rfl
        exact ⟨one_ne_zero, ⟨1, rfl⟩⟩
    rw [hset, card_singleton, Nat.gcd_zero_left, Nat.div_self hpos]
  · have : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime Fact.out
    have hfilter : ({a : ZMod p | a ≠ 0 ∧ isPowerResidue k p a} : Finset (ZMod p)) =
        ({a : ZMod p | IsUnit a ∧ isPowerResidue k p a} : Finset (ZMod p)) := by
      ext a
      simp [isUnit_iff_ne_zero]
    rw [hfilter, card_filter_isUnit_and_isPowerResidue_of_isCyclic (Nat.pos_of_ne_zero hk0),
      Nat.totient_prime Fact.out]

end GeneralPrimeResidues

section CubicResidues

private theorem gcd_three_sub_one_of_mod_three_eq_one {p : ℕ} (hp : p % 3 = 1) :
    Nat.gcd 3 (p - 1) = 3 := by
  have hpos : 1 ≤ p := by omega
  have hdvd : 3 ∣ p - 1 := by omega
  exact Nat.gcd_eq_left hdvd

private theorem gcd_three_sub_one_of_mod_three_eq_two {p : ℕ} (hp : p % 3 = 2) :
    Nat.gcd 3 (p - 1) = 1 := by
  have hnotdvd : ¬ 3 ∣ p - 1 := by omega
  exact (Nat.prime_three.coprime_iff_not_dvd.mpr hnotdvd).gcd_eq_one

/-- When `p % 3 = 1`, there are `(p - 1) / 3` nonzero cubic residues in `ZMod p`. -/
theorem card_filter_ne_zero_and_isPowerResidue_three_of_mod_three_eq_one {p : ℕ} [Fact p.Prime]
    (hp : p % 3 = 1) :
    #{a : ZMod p | a ≠ 0 ∧ isPowerResidue 3 p a} = (p - 1) / 3 := by
  rw [card_filter_ne_zero_and_isPowerResidue, gcd_three_sub_one_of_mod_three_eq_one hp]

/-- When `p % 3 = 1`, every nonzero cubic residue in `ZMod p` has exactly `3` cube roots. -/
theorem card_filter_cube_eq_three_of_mod_three_eq_one {p : ℕ} [Fact p.Prime]
    (hp : p % 3 = 1) {a : ZMod p} (ha : a ≠ 0) (hc : isPowerResidue 3 p a) :
    #{x : ZMod p | x ^ 3 = a} = 3 := by
  rw [card_filter_pow_eq_gcd (by decide) ha hc, gcd_three_sub_one_of_mod_three_eq_one hp]

/-- When `p % 3 = 2`, every element of `ZMod p` is a cubic residue. -/
theorem isPowerResidue_three_of_mod_three_eq_two {p : ℕ} [Fact p.Prime]
    (hp : p % 3 = 2) (a : ZMod p) : isPowerResidue 3 p a := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact isPowerResidue_zero_of_pos (by decide) p
  · rw [isPowerResidue_iff_pow_div_gcd_eq_one ha, gcd_three_sub_one_of_mod_three_eq_two hp,
      Nat.div_one]
    exact ZMod.pow_card_sub_one_eq_one ha

/-- Existential form: when `p % 3 = 2`, every element of `ZMod p` has a cube root. -/
theorem exists_cube_eq_of_mod_three_eq_two {p : ℕ} [Fact p.Prime]
    (hp : p % 3 = 2) (a : ZMod p) : ∃ x : ZMod p, x ^ 3 = a :=
  isPowerResidue_three_of_mod_three_eq_two hp a

/-- When `p % 3 = 2`, all `p - 1` nonzero elements of `ZMod p` are cubic residues. -/
theorem card_filter_ne_zero_and_isPowerResidue_three_of_mod_three_eq_two {p : ℕ} [Fact p.Prime]
    (hp : p % 3 = 2) :
    #{a : ZMod p | a ≠ 0 ∧ isPowerResidue 3 p a} = p - 1 := by
  rw [card_filter_ne_zero_and_isPowerResidue, gcd_three_sub_one_of_mod_three_eq_two hp,
    Nat.div_one]

/-- When `p % 3 = 2`, every element of `ZMod p` has a unique cube root. -/
theorem card_filter_cube_eq_one_of_mod_three_eq_two {p : ℕ} [Fact p.Prime]
    (hp : p % 3 = 2) (a : ZMod p) : #{x : ZMod p | x ^ 3 = a} = 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact card_filter_pow_eq_zero (by decide)
  · rw [card_filter_pow_eq_gcd (by decide) ha (exists_cube_eq_of_mod_three_eq_two hp a),
      gcd_three_sub_one_of_mod_three_eq_two hp]

end CubicResidues

section QuadraticResidues

private theorem odd_mod_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : p % 2 = 1 :=
  (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2

private theorem gcd_two_sub_one_of_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Nat.gcd 2 (p - 1) = 2 := by
  have hodd := odd_mod_two hp2
  exact Nat.gcd_eq_left (by omega)

/-- Over `ZMod 5`, the quadratic residues are `0`, `1`, and `4`. -/
theorem isSquare_zmod_five_iff (a : ZMod 5) : IsSquare a ↔ a = 0 ∨ a = 1 ∨ a = 4 := by
  constructor
  · rintro ⟨r, rfl⟩
    fin_cases r <;> decide
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, by decide⟩

/-- Modulo an odd prime `p`, every nonzero square has `2` square roots. -/
theorem card_filter_sq_eq_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {a : ZMod p} (ha : a ≠ 0) (hsq : IsSquare a) : #{x : ZMod p | x ^ 2 = a} = 2 := by
  have hex : ∃ x : ZMod p, x ^ 2 = a := isPowerResidue_two_iff_isSquare.mpr hsq
  rw [card_filter_pow_eq_gcd (by decide) ha hex, gcd_two_sub_one_of_ne_two hp2]

/-- If `a : ZMod p` is not a square, it has `0` square roots. -/
theorem card_filter_sq_eq_zero {p : ℕ} [Fact p.Prime] {a : ZMod p} (hnsq : ¬ IsSquare a) :
    #{x : ZMod p | x ^ 2 = a} = 0 := by
  apply card_filter_pow_eq_zero_of_not_isPowerResidue
  rwa [isPowerResidue_two_iff_isSquare]

/-- Modulo an odd prime `p`, there are `(p - 1) / 2` nonzero quadratic residues. -/
theorem card_filter_ne_zero_and_isSquare {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    #{a : ZMod p | a ≠ 0 ∧ IsSquare a} = (p - 1) / 2 := by
  have hfilter : ({a : ZMod p | a ≠ 0 ∧ IsSquare a} : Finset (ZMod p)) =
      ({a : ZMod p | a ≠ 0 ∧ isPowerResidue 2 p a} : Finset (ZMod p)) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, isPowerResidue_two_iff_isSquare]
  rw [hfilter, card_filter_ne_zero_and_isPowerResidue, gcd_two_sub_one_of_ne_two hp2]

/-- Modulo an odd prime `p`, there are `(p - 1) / 2` nonzero quadratic nonresidues. -/
theorem card_filter_ne_zero_and_not_isSquare {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    #{a : ZMod p | a ≠ 0 ∧ ¬ IsSquare a} = (p - 1) / 2 := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := ({a : ZMod p | a ≠ 0} : Finset (ZMod p))) (p := fun a => IsSquare a)
  have h0 : #{a : ZMod p | a ≠ 0} = p - 1 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
      (p := fun a : ZMod p => a ≠ 0)
    have hzero : #{a : ZMod p | ¬ a ≠ 0} = 1 := by
      have : ({a : ZMod p | ¬ a ≠ 0} : Finset (ZMod p)) = ({0} : Finset (ZMod p)) := by
        ext a
        simp
      rw [this, card_singleton]
    rw [hzero, Finset.card_univ, ZMod.card] at h1
    omega
  have hsq : {a ∈ ({a : ZMod p | a ≠ 0} : Finset (ZMod p)) | IsSquare a} =
      ({a : ZMod p | a ≠ 0 ∧ IsSquare a} : Finset (ZMod p)) := by
    ext a
    simp
  have hnsq : {a ∈ ({a : ZMod p | a ≠ 0} : Finset (ZMod p)) | ¬ IsSquare a} =
      ({a : ZMod p | a ≠ 0 ∧ ¬ IsSquare a} : Finset (ZMod p)) := by
    ext a
    simp
  have hodd := odd_mod_two hp2
  rw [h0, hsq, hnsq, card_filter_ne_zero_and_isSquare hp2] at hsplit
  omega

/-- When `p % 4 = 1`, `-a` is a square in `ZMod p` iff `a` is a square. -/
theorem isSquare_neg_iff_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    (a : ZMod p) : IsSquare (-a) ↔ IsSquare a := by
  have hneg1 : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  constructor
  · intro hna
    rw [← neg_neg a, neg_eq_neg_one_mul]
    exact hneg1.mul hna
  · intro ha
    rw [neg_eq_neg_one_mul]
    exact hneg1.mul ha

/-- When `p % 4 = 3`, for nonzero `a : ZMod p`, `-a` is a square iff `a` is not a square. -/
theorem isSquare_neg_iff_not_isSquare_of_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 3) {a : ZMod p} (ha : a ≠ 0) :
    IsSquare (-a) ↔ ¬ IsSquare a := by
  have hp2 : p ≠ 2 := by omega
  have hp2m : p % 2 = 1 := by omega
  have haZ : ((a.val : ℤ) : ZMod p) = a := by simp
  have hnegZ : ((- (a.val : ℤ) : ℤ) : ZMod p) = -a := by simp
  have hna0 : ((- (a.val : ℤ) : ℤ) : ZMod p) ≠ 0 := by simpa [hnegZ] using neg_ne_zero.mpr ha
  have hchi : ZMod.χ₄ p = -1 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    simp [hp, hp2m]
  have hleg := legendreSym.at_neg (p := p) hp2 (a.val : ℤ)
  rw [hchi, neg_one_mul] at hleg
  have h1 : legendreSym p (-(a.val : ℤ)) = 1 ↔ IsSquare (-a) := by
    simpa [hnegZ] using legendreSym.eq_one_iff p hna0
  have h2 : legendreSym p (a.val : ℤ) = -1 ↔ ¬ IsSquare a := by
    simpa [haZ] using (legendreSym.eq_neg_one_iff (p := p) (a := (a.val : ℤ)))
  rw [← h1, ← h2, hleg, neg_eq_iff_eq_neg]

end QuadraticResidues

section SixthResidues

/-- An element of `ZMod p` is both a square and a cube iff it is a sixth power. -/
theorem isSquare_and_isPowerResidue_three_iff_six {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    (IsSquare a ∧ isPowerResidue 3 p a) ↔ isPowerResidue 6 p a := by
  constructor
  · rintro ⟨⟨b, hbb⟩, ⟨c, hccc⟩⟩
    rcases eq_or_ne a 0 with rfl | ha
    · exact isPowerResidue_zero_of_pos (by decide) p
    · have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_pow (by decide)] at hccc
        exact ha hccc.symm
      refine ⟨b / c, ?_⟩
      have hb2 : b ^ 2 = a := by rw [pow_two, ← hbb]
      rw [div_pow, show (6 : ℕ) = 2 * 3 from rfl, pow_mul, hb2,
        show (2 * 3 : ℕ) = 3 * 2 from rfl, pow_mul, hccc,
        show a ^ 3 / a ^ 2 = a by
          have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
          field_simp]
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x ^ 3, by ring⟩, ⟨x ^ 2, by ring⟩⟩

private theorem gcd_six_sub_one_of_mod_three_eq_two {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p % 3 = 2) : Nat.gcd 6 (p - 1) = 2 := by
  have hodd := odd_mod_two hp2
  have h2 : 2 ∣ p - 1 := by omega
  have h3 : ¬ 3 ∣ p - 1 := by omega
  have hdiv : Nat.gcd 6 (p - 1) ∣ 6 := Nat.gcd_dvd_left 6 (p - 1)
  have hle : Nat.gcd 6 (p - 1) ≤ 6 := Nat.le_of_dvd (by decide) hdiv
  have h2g : 2 ∣ Nat.gcd 6 (p - 1) := Nat.dvd_gcd (by decide) h2
  have h3g : ¬ 3 ∣ Nat.gcd 6 (p - 1) := fun h => h3 (h.trans (Nat.gcd_dvd_right 6 (p - 1)))
  interval_cases h : Nat.gcd 6 (p - 1) <;> simp_all [Nat.dvd_iff_mod_eq_zero]

private theorem gcd_six_sub_one_of_mod_three_eq_one {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) :
    Nat.gcd 6 (p - 1) = 6 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    simp at hp3
  have hodd := odd_mod_two hp2
  exact Nat.gcd_eq_left (by omega)

/-- When `p ≠ 2` and `p % 3 = 2`, there are `(p - 1) / 2` nonzero sixth power residues
in `ZMod p`. -/
theorem card_filter_ne_zero_and_isPowerResidue_six_of_mod_three_eq_two {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p % 3 = 2) :
    #{a : ZMod p | a ≠ 0 ∧ isPowerResidue 6 p a} = (p - 1) / 2 := by
  rw [card_filter_ne_zero_and_isPowerResidue, gcd_six_sub_one_of_mod_three_eq_two hp2 hp3]

/-- When `p ≠ 2` and `p % 3 = 2`, there are `(p - 1) / 2` nonzero elements in `ZMod p` that
are both quadratic and cubic residues. -/
theorem card_filter_ne_zero_and_isSquare_and_cube_of_mod_three_eq_two {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p % 3 = 2) :
    #{a : ZMod p | a ≠ 0 ∧ IsSquare a ∧ isPowerResidue 3 p a} = (p - 1) / 2 := by
  have hfilter : ({a : ZMod p | a ≠ 0 ∧ IsSquare a ∧ isPowerResidue 3 p a} : Finset (ZMod p)) =
      ({a : ZMod p | a ≠ 0 ∧ isPowerResidue 6 p a} : Finset (ZMod p)) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, isSquare_and_isPowerResidue_three_iff_six]
  rw [hfilter, card_filter_ne_zero_and_isPowerResidue_six_of_mod_three_eq_two hp2 hp3]

/-- When `p % 3 = 1`, there are `(p - 1) / 6` nonzero sixth power residues in `ZMod p`. -/
theorem card_filter_ne_zero_and_isPowerResidue_six_of_mod_three_eq_one {p : ℕ} [Fact p.Prime]
    (hp3 : p % 3 = 1) :
    #{a : ZMod p | a ≠ 0 ∧ isPowerResidue 6 p a} = (p - 1) / 6 := by
  rw [card_filter_ne_zero_and_isPowerResidue, gcd_six_sub_one_of_mod_three_eq_one hp3]

/-- When `p % 3 = 1`, there are `(p - 1) / 6` nonzero elements in `ZMod p` that are both
quadratic and cubic residues. -/
theorem card_filter_ne_zero_and_isSquare_and_cube_of_mod_three_eq_one {p : ℕ} [Fact p.Prime]
    (hp3 : p % 3 = 1) :
    #{a : ZMod p | a ≠ 0 ∧ IsSquare a ∧ isPowerResidue 3 p a} = (p - 1) / 6 := by
  have hfilter : ({a : ZMod p | a ≠ 0 ∧ IsSquare a ∧ isPowerResidue 3 p a} : Finset (ZMod p)) =
      ({a : ZMod p | a ≠ 0 ∧ isPowerResidue 6 p a} : Finset (ZMod p)) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, isSquare_and_isPowerResidue_three_iff_six]
  rw [hfilter, card_filter_ne_zero_and_isPowerResidue_six_of_mod_three_eq_one hp3]

/-- When `p ≠ 2` and `p % 3 = 2`, there are `(p - 1) / 2` nonzero elements in `ZMod p` that
are cubic residues and quadratic nonresidues. -/
theorem card_filter_ne_zero_and_not_isSquare_and_cube_of_mod_three_eq_two {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p % 3 = 2) :
    #{a : ZMod p | a ≠ 0 ∧ ¬ IsSquare a ∧ isPowerResidue 3 p a} = (p - 1) / 2 := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := ({a : ZMod p | a ≠ 0 ∧ isPowerResidue 3 p a} : Finset (ZMod p)))
    (p := fun a => IsSquare a)
  have hs1 : {a ∈ ({a : ZMod p | a ≠ 0 ∧ isPowerResidue 3 p a} : Finset (ZMod p)) | IsSquare a} =
      ({a : ZMod p | a ≠ 0 ∧ IsSquare a ∧ isPowerResidue 3 p a} : Finset (ZMod p)) := by
    ext a; simp only [mem_filter, mem_univ, true_and]; tauto
  have hs2 : {a ∈ ({a : ZMod p | a ≠ 0 ∧ isPowerResidue 3 p a} : Finset (ZMod p)) |
        ¬ IsSquare a} =
      ({a : ZMod p | a ≠ 0 ∧ ¬ IsSquare a ∧ isPowerResidue 3 p a} : Finset (ZMod p)) := by
    ext a; simp only [mem_filter, mem_univ, true_and]; tauto
  rw [hs1, hs2, card_filter_ne_zero_and_isPowerResidue_three_of_mod_three_eq_two hp3,
    card_filter_ne_zero_and_isSquare_and_cube_of_mod_three_eq_two hp2 hp3] at hsplit
  have hodd := odd_mod_two hp2
  omega

/-- When `p % 3 = 1`, there are `(p - 1) / 6` nonzero elements in `ZMod p` that are cubic
residues and quadratic nonresidues. -/
theorem card_filter_ne_zero_and_not_isSquare_and_cube_of_mod_three_eq_one {p : ℕ} [Fact p.Prime]
    (hp3 : p % 3 = 1) :
    #{a : ZMod p | a ≠ 0 ∧ ¬ IsSquare a ∧ isPowerResidue 3 p a} = (p - 1) / 6 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    simp at hp3
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := ({a : ZMod p | a ≠ 0 ∧ isPowerResidue 3 p a} : Finset (ZMod p)))
    (p := fun a => IsSquare a)
  have hs1 : {a ∈ ({a : ZMod p | a ≠ 0 ∧ isPowerResidue 3 p a} : Finset (ZMod p)) | IsSquare a} =
      ({a : ZMod p | a ≠ 0 ∧ IsSquare a ∧ isPowerResidue 3 p a} : Finset (ZMod p)) := by
    ext a; simp only [mem_filter, mem_univ, true_and]; tauto
  have hs2 : {a ∈ ({a : ZMod p | a ≠ 0 ∧ isPowerResidue 3 p a} : Finset (ZMod p)) |
        ¬ IsSquare a} =
      ({a : ZMod p | a ≠ 0 ∧ ¬ IsSquare a ∧ isPowerResidue 3 p a} : Finset (ZMod p)) := by
    ext a; simp only [mem_filter, mem_univ, true_and]; tauto
  rw [hs1, hs2, card_filter_ne_zero_and_isPowerResidue_three_of_mod_three_eq_one hp3,
    card_filter_ne_zero_and_isSquare_and_cube_of_mod_three_eq_one hp3] at hsplit
  have hodd := odd_mod_two hp2
  omega

end SixthResidues

section DiscriminantEquation

/-- For any prime `p > 3`, the equation $s^3 + t^2 = 0$ has exactly `p` solutions in
`ZMod p × ZMod p`. -/
theorem card_filter_cube_add_sq_eq_zero {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    #{x : ZMod p × ZMod p | x.1 ^ 3 + x.2 ^ 2 = 0} = p := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hodd := odd_mod_two hp2
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := ({x : ZMod p × ZMod p | x.1 ^ 3 + x.2 ^ 2 = 0} : Finset (ZMod p × ZMod p)))
    (p := fun x => x.1 = 0)
  have hS0 : {x ∈ ({x : ZMod p × ZMod p | x.1 ^ 3 + x.2 ^ 2 = 0} :
        Finset (ZMod p × ZMod p)) | x.1 = 0} =
      ({(0, 0)} : Finset (ZMod p × ZMod p)) := by
    ext ⟨s, t⟩
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hst, rfl⟩
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        sq_eq_zero_iff] at hst
      exact ⟨rfl, hst⟩
    · rintro ⟨rfl, rfl⟩
      simp
  let S₁ : Finset (ZMod p × ZMod p) :=
    {x : ZMod p × ZMod p | x.1 ^ 3 + x.2 ^ 2 = 0 ∧ x.1 ≠ 0}
  let B : Finset (ZMod p) :=
    {u : ZMod p | u ≠ 0 ∧ isPowerResidue 3 p u ∧ IsSquare (-u)}
  have hmaps : (S₁ : Set (ZMod p × ZMod p)).MapsTo (fun x => x.1 ^ 3) B := by
    rintro ⟨s, t⟩ hst
    simp only [mem_coe, mem_filter, mem_univ, true_and, S₁, B] at hst ⊢
    refine ⟨pow_ne_zero 3 hst.2, ⟨s, rfl⟩, ⟨t, ?_⟩⟩
    exact (eq_neg_of_add_eq_zero_right hst.1).symm.trans (pow_two t)
  have hfib : ∀ u ∈ B, #{x ∈ S₁ | x.1 ^ 3 = u} =
      #{s : ZMod p | s ^ 3 = u} * #{t : ZMod p | t ^ 2 = -u} := by
    intro u hu
    simp only [mem_filter, mem_univ, true_and, B] at hu
    have hprod : {x ∈ S₁ | x.1 ^ 3 = u} =
        ({s : ZMod p | s ^ 3 = u} : Finset (ZMod p)) ×ˢ
          ({t : ZMod p | t ^ 2 = -u} : Finset (ZMod p)) := by
      ext ⟨s, t⟩
      simp only [mem_filter, mem_univ, true_and, mem_product, S₁]
      constructor
      · rintro ⟨⟨hst, _⟩, hsu⟩
        refine ⟨hsu, ?_⟩
        rw [hsu] at hst
        exact eq_neg_of_add_eq_zero_right hst
      · rintro ⟨hsu, htu⟩
        have hs0 : s ≠ 0 := by
          rintro rfl
          rw [zero_pow (by decide)] at hsu
          exact hu.1 hsu.symm
        exact ⟨⟨by rw [hsu, htu, add_neg_cancel], hs0⟩, hsu⟩
    rw [hprod, Finset.card_product]
  have hS1_sum : #S₁ = ∑ u ∈ B, #{s : ZMod p | s ^ 3 = u} * #{t : ZMod p | t ^ 2 = -u} := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    exact Finset.sum_congr rfl hfib
  have hS1_eq : #S₁ = p - 1 := by
    have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
      have hnd : ¬ 3 ∣ p := fun h =>
        hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp_prime).mp h).symm
      omega
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    have hB_card : (p % 3 = 1 → #B = (p - 1) / 6) ∧ (p % 3 = 2 → #B = (p - 1) / 2) := by
      rcases hmod4 with h4 | h4
      · have hB_eq : B = ({u : ZMod p | u ≠ 0 ∧ IsSquare u ∧ isPowerResidue 3 p u} :
            Finset (ZMod p)) := by
          ext u
          simp only [mem_filter, mem_univ, true_and, B, isSquare_neg_iff_of_mod_four_eq_one h4]
          tauto
        rw [hB_eq]
        exact ⟨fun h3 => card_filter_ne_zero_and_isSquare_and_cube_of_mod_three_eq_one h3,
          fun h3 => card_filter_ne_zero_and_isSquare_and_cube_of_mod_three_eq_two hp2 h3⟩
      · have hB_eq : B = ({u : ZMod p | u ≠ 0 ∧ ¬ IsSquare u ∧ isPowerResidue 3 p u} :
            Finset (ZMod p)) := by
          ext u
          simp only [mem_filter, mem_univ, true_and, B]
          constructor
          · rintro ⟨hu0, h3, hneg⟩
            exact ⟨hu0, (isSquare_neg_iff_not_isSquare_of_mod_four_eq_three h4 hu0).mp hneg, h3⟩
          · rintro ⟨hu0, hnsq, h3⟩
            exact ⟨hu0, h3, (isSquare_neg_iff_not_isSquare_of_mod_four_eq_three h4 hu0).mpr hnsq⟩
        rw [hB_eq]
        exact ⟨fun h3 => card_filter_ne_zero_and_not_isSquare_and_cube_of_mod_three_eq_one h3,
          fun h3 => card_filter_ne_zero_and_not_isSquare_and_cube_of_mod_three_eq_two hp2 h3⟩
    rcases hmod3 with h3 | h3
    · have hconst : ∀ u ∈ B, #{s : ZMod p | s ^ 3 = u} * #{t : ZMod p | t ^ 2 = -u} = 6 := by
        intro u hu
        simp only [mem_filter, mem_univ, true_and, B] at hu
        rw [card_filter_cube_eq_three_of_mod_three_eq_one h3 hu.1 hu.2.1,
          card_filter_sq_eq_two hp2 (neg_ne_zero.mpr hu.1) hu.2.2]
      rw [hS1_sum, Finset.sum_const_nat hconst, hB_card.1 h3]
      omega
    · have hconst : ∀ u ∈ B, #{s : ZMod p | s ^ 3 = u} * #{t : ZMod p | t ^ 2 = -u} = 2 := by
        intro u hu
        simp only [mem_filter, mem_univ, true_and, B] at hu
        rw [card_filter_cube_eq_one_of_mod_three_eq_two h3 u,
          card_filter_sq_eq_two hp2 (neg_ne_zero.mpr hu.1) hu.2.2]
      rw [hS1_sum, Finset.sum_const_nat hconst, hB_card.2 h3]
      omega
  have hS1_filter : {x ∈ ({x : ZMod p × ZMod p | x.1 ^ 3 + x.2 ^ 2 = 0} :
        Finset (ZMod p × ZMod p)) | ¬ x.1 = 0} = S₁ := by
    ext x
    simp [S₁]
  rw [hS0, card_singleton, hS1_filter, hS1_eq] at hsplit
  omega

/-- `Nat.card` form: for any prime `p > 3`, `s ^ 3 + t ^ 2 = 0` has `p` solutions in
`ZMod p × ZMod p`. -/
theorem natCard_cube_add_sq_eq_zero {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    Nat.card {x : ZMod p × ZMod p // x.1 ^ 3 + x.2 ^ 2 = 0} = p := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_filter_cube_add_sq_eq_zero hp

end DiscriminantEquation

end Papers.arxiv_2310_11768
