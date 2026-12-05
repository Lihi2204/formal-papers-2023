module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Amartya Goswami, "Terminal spaces of monoids", arXiv:2304.11746,
   https://arxiv.org/abs/2304.11746, Commun. Korean Math. Soc. 39(1) (2024), 259-266.
   Original paper copyright (c) 2023 Amartya Goswami, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.GroupTheory.Semigroup.IdealLattice
public import Mathlib.Algebra.Divisibility.Units
public import Mathlib.Algebra.Group.Ideal
public import Mathlib.Order.Atoms
public import Mathlib.Order.Irreducible

import Mathlib.Order.OrderIsoNat
import Mathlib.Order.Zorn

/-!
# Ideals of Commutative Monoids

This module develops the ideal-theoretic preliminaries for commutative monoids `M` using
Mathlib's canonical `SemigroupIdeal M` (`SubMulAction M M`), covering Section 1 and the radical
definitions of Section 2 in Amartya Goswami, *Terminal spaces of monoids* (`arXiv:2304.11746`).

All declarations are isolated inside `namespace Papers.arxiv_2304_11746`, and all attributes
on Mathlib `SemigroupIdeal` heads are scoped to `Papers.arxiv_2304_11746`.

## Main declarations

- `Papers.arxiv_2304_11746.mul_mem_right`, `Papers.arxiv_2304_11746.eq_top_iff_one_mem`,
  `Papers.arxiv_2304_11746.ne_top_iff_one_notMem`,
  `Papers.arxiv_2304_11746.isUnit_notMem_of_ne_top`,
  `Papers.arxiv_2304_11746.mem_closure_singleton_iff`,
  `Papers.arxiv_2304_11746.closure_singleton_eq_top_iff`: basic membership and proper-ideal API.
- `Papers.arxiv_2304_11746.idealDistribLattice`, `Papers.arxiv_2304_11746.ideal_inf_sup_left`,
  `Papers.arxiv_2304_11746.ideal_sup_inf_left`: distributivity of `SemigroupIdeal M`.
- `Papers.arxiv_2304_11746.IsNoetherianMonoid`,
  `Papers.arxiv_2304_11746.isNoetherianMonoid_iff_monotone_stabilizes`: Noetherian monoids
  via the ascending chain condition on `SemigroupIdeal M`.
- `Papers.arxiv_2304_11746.idealMul`, `Papers.arxiv_2304_11746.idealRadical`,
  `Papers.arxiv_2304_11746.IsRadicalIdeal`: ideal product $IJ$ and radical $\sqrt{I}$.
- `Papers.arxiv_2304_11746.IsPrimeIdeal`, `Papers.arxiv_2304_11746.IsMaximalIdeal`,
  `Papers.arxiv_2304_11746.nonunitsIdeal`, `Papers.arxiv_2304_11746.exists_isMaximalIdeal_ge`:
  prime ideals, maximal ideals, and the unique maximal ideal of non-units.
- `Papers.arxiv_2304_11746.IsIrreducibleIdeal`,
  `Papers.arxiv_2304_11746.IsStronglyIrreducibleIdeal`,
  `Papers.arxiv_2304_11746.eq_sInf_isStronglyIrreducibleIdeal`: irreducible and strongly
  irreducible ideals and representation of every ideal as an intersection of strongly irreducible
  ideals.
- `Papers.arxiv_2304_11746.mRadical`, `Papers.arxiv_2304_11746.pRadical`,
  `Papers.arxiv_2304_11746.sRadical`: the $m$-, $p$-, and $s$-radicals of `M`.

## Source correspondence

- `main.tex` (`arXiv:2304.11746`), Section 1 (lines 72--80) and
  Section 2 (lines 248--249).

## Formalization Notes

None in this module; statement discrepancies in Section 2 of the source are formalized in
`Papers.arxiv_2304_11746.TerminalSpace`, `Papers.arxiv_2304_11746.Topology`, and
`Papers.arxiv_2304_11746.Errata`.
-/

public section

namespace Papers.arxiv_2304_11746

open Set
open scoped Pointwise

section Basic

variable {M : Type*} [CommMonoid M]

/-- Right multiplication closure for ideals of a commutative monoid. -/
theorem mul_mem_right (I : SemigroupIdeal M) {i : M} (hi : i ∈ I) (m : M) : i * m ∈ I := by
  rw [mul_comm]
  exact I.mul_mem m hi

/-- Set product $ST$ expressed as the union $\bigcup_{t \in T} St$. -/
theorem set_mul_eq_biUnion_right (S T : Set M) :
    S * T = ⋃ t ∈ T, S * {t} := by
  ext x
  simp only [Set.mem_mul, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
    exists_eq_left]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs, t, ht, rfl⟩
    exact ⟨t, ht, s, hs, rfl⟩
  · rintro ⟨t, ht, s, hs, rfl⟩
    exact ⟨s, hs, t, ht, rfl⟩

/-- Set product $ST$ expressed as the union $\bigcup_{s \in S} sT$. -/
theorem set_mul_eq_biUnion_left (S T : Set M) :
    S * T = ⋃ s ∈ S, {s} * T := by
  ext x
  simp only [Set.mem_mul, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
    exists_eq_left]

@[scoped simp, scoped grind =]
theorem coe_bot : ((⊥ : SemigroupIdeal M) : Set M) = ∅ := rfl

@[scoped simp, scoped grind =]
theorem coe_top : ((⊤ : SemigroupIdeal M) : Set M) = Set.univ := rfl

@[scoped simp, scoped grind =]
theorem coe_inf (I J : SemigroupIdeal M) :
    ((I ⊓ J : SemigroupIdeal M) : Set M) = (I : Set M) ∩ J := rfl

@[scoped simp, scoped grind =]
theorem coe_sup (I J : SemigroupIdeal M) :
    ((I ⊔ J : SemigroupIdeal M) : Set M) = (I : Set M) ∪ J := rfl

@[scoped simp]
theorem coe_sInf (S : Set (SemigroupIdeal M)) :
    ((sInf S : SemigroupIdeal M) : Set M) = ⋂ I ∈ S, (I : Set M) := rfl

@[scoped simp]
theorem coe_sSup (S : Set (SemigroupIdeal M)) :
    ((sSup S : SemigroupIdeal M) : Set M) = ⋃ I ∈ S, (I : Set M) := rfl

@[scoped simp, scoped grind =]
theorem mem_inf_iff {I J : SemigroupIdeal M} {x : M} : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

@[scoped simp, scoped grind =]
theorem mem_sup_iff {I J : SemigroupIdeal M} {x : M} : x ∈ I ⊔ J ↔ x ∈ I ∨ x ∈ J := Iff.rfl

@[scoped simp]
theorem mem_sInf_iff {S : Set (SemigroupIdeal M)} {x : M} : x ∈ sInf S ↔ ∀ I ∈ S, x ∈ I :=
  Set.mem_iInter₂

@[scoped simp]
theorem mem_sSup_iff {S : Set (SemigroupIdeal M)} {x : M} : x ∈ sSup S ↔ ∃ I ∈ S, x ∈ I := by
  rw [← SetLike.mem_coe, coe_sSup, Set.mem_iUnion₂]
  exact ⟨fun ⟨I, hI, hx⟩ ↦ ⟨I, hI, hx⟩, fun ⟨I, hI, hx⟩ ↦ ⟨I, hI, hx⟩⟩

/-- A `SemigroupIdeal M` equals `⊤` if and only if it contains `1`. -/
theorem eq_top_iff_one_mem {I : SemigroupIdeal M} : I = ⊤ ↔ (1 : M) ∈ I := by
  refine ⟨fun h ↦ h ▸ trivial, fun h1 ↦ eq_top_iff.mpr fun x _ ↦ ?_⟩
  simpa using I.mul_mem x h1

/-- A `SemigroupIdeal M` is proper (`I ≠ ⊤`) if and only if it does not contain `1`. -/
theorem ne_top_iff_one_notMem {I : SemigroupIdeal M} : I ≠ ⊤ ↔ (1 : M) ∉ I :=
  eq_top_iff_one_mem.not

/-- `⊥` is always distinct from `⊤` in `SemigroupIdeal M`. -/
theorem bot_ne_top_ideal : (⊥ : SemigroupIdeal M) ≠ ⊤ :=
  ne_top_iff_one_notMem.mpr fun h ↦ h

/-- No proper ideal contains an invertible element (unit). -/
theorem isUnit_notMem_of_ne_top {I : SemigroupIdeal M} (hI : I ≠ ⊤) {u : M} (hu : IsUnit u) :
    u ∉ I := by
  intro huI
  obtain ⟨v, rfl⟩ := hu
  have h1 : (1 : M) ∈ I := by
    rw [← v.val_inv]
    exact mul_mem_right I huI ↑v⁻¹
  exact (ne_top_iff_one_notMem.mp hI) h1

/-- Membership in the principal ideal `SemigroupIdeal.closure {s}` is divisibility by `s`. -/
@[scoped simp, scoped grind =]
theorem mem_closure_singleton_iff {s x : M} :
    x ∈ SemigroupIdeal.closure ({s} : Set M) ↔ s ∣ x := by
  rw [SemigroupIdeal.mem_closure'']
  refine ⟨?_, ?_⟩
  · rintro ⟨y, z, rfl, rfl⟩
    exact ⟨y, mul_comm y z⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, s, rfl, mul_comm y s⟩

/-- A principal ideal `SemigroupIdeal.closure {m}` equals `⊤` if and only if `m` is a unit. -/
@[scoped simp]
theorem closure_singleton_eq_top_iff {m : M} :
    SemigroupIdeal.closure ({m} : Set M) = ⊤ ↔ IsUnit m := by
  rw [eq_top_iff_one_mem, mem_closure_singleton_iff, ← isUnit_iff_dvd_one]

/-- The distributive lattice structure on `SemigroupIdeal M` inherited from `Set M`. -/
@[instance_reducible]
def idealDistribLattice : DistribLattice (SemigroupIdeal M) where
  le_sup_inf I J K _ hx := by
    rcases hx with ⟨hxIJ, hxIK⟩
    rcases hxIJ with hxI | hxJ
    · exact Or.inl hxI
    · rcases hxIK with hxI | hxK
      · exact Or.inl hxI
      · exact Or.inr ⟨hxJ, hxK⟩

/-- Distributivity of meet over join in `SemigroupIdeal M`. -/
theorem ideal_inf_sup_left (I J K : SemigroupIdeal M) : I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) := by
  let _ : DistribLattice (SemigroupIdeal M) := idealDistribLattice
  exact inf_sup_left I J K

/-- Distributivity of join over meet in `SemigroupIdeal M`. -/
theorem ideal_sup_inf_left (I J K : SemigroupIdeal M) : I ⊔ (J ⊓ K) = (I ⊔ J) ⊓ (I ⊔ K) := by
  let _ : DistribLattice (SemigroupIdeal M) := idealDistribLattice
  exact sup_inf_left I J K

end Basic

section NoetherianMonoid

/-- A commutative monoid `M` is *Noetherian* if it satisfies the ascending chain condition on
ideals (`WellFoundedGT (SemigroupIdeal M)`). -/
def IsNoetherianMonoid (M : Type*) [CommMonoid M] : Prop :=
  WellFoundedGT (SemigroupIdeal M)

/-- Definitional unfolding of `IsNoetherianMonoid`. -/
theorem isNoetherianMonoid_def (M : Type*) [CommMonoid M] :
    IsNoetherianMonoid M = WellFoundedGT (SemigroupIdeal M) := by rfl

/-- Characterization of `IsNoetherianMonoid` via stabilization of monotone sequences of ideals. -/
theorem isNoetherianMonoid_iff_monotone_stabilizes {M : Type*} [CommMonoid M] :
    IsNoetherianMonoid M ↔
      ∀ f : ℕ →o SemigroupIdeal M, ∃ n, ∀ m, n ≤ m → f n = f m := by
  rw [isNoetherianMonoid_def]
  exact wellFoundedGT_iff_monotone_chain_condition

end NoetherianMonoid

section MulAndRadical

variable {M : Type*} [CommMonoid M]

/-- Product of two ideals `I` and `J` of a commutative monoid `M`:
$IJ = \{ij \mid i \in I,\, j \in J\}$. -/
def idealMul (I J : SemigroupIdeal M) : SemigroupIdeal M where
  carrier := (I : Set M) * (J : Set M)
  smul_mem' m _ hx := by
    rcases hx with ⟨i, hi, j, hj, rfl⟩
    exact ⟨m * i, I.mul_mem m hi, j, hj, mul_assoc m i j⟩

/-- Definitional unfolding of `idealMul`. -/
theorem idealMul_def (I J : SemigroupIdeal M) :
    ((idealMul I J : SemigroupIdeal M) : Set M) = (I : Set M) * J := by rfl

/-- Membership characterization for the ideal product `idealMul`. -/
@[simp, grind =]
theorem mem_idealMul_iff {I J : SemigroupIdeal M} {x : M} :
    x ∈ idealMul I J ↔ ∃ i ∈ I, ∃ j ∈ J, i * j = x := by
  rw [← SetLike.mem_coe, idealMul_def, Set.mem_mul]
  exact Iff.rfl

/-- The product of two ideals is contained in their intersection. -/
theorem idealMul_le_inf (I J : SemigroupIdeal M) : idealMul I J ≤ I ⊓ J := by
  intro x hx
  rcases mem_idealMul_iff.mp hx with ⟨i, hi, j, hj, rfl⟩
  exact ⟨mul_mem_right I hi j, J.mul_mem i hj⟩

/-- Radical of an ideal `I` of a commutative monoid `M`:
$\sqrt{I} = \{m \in M \mid m^k \in I \text{ for some } k \in \mathbb{Z}^+\}$. -/
def idealRadical (I : SemigroupIdeal M) : SemigroupIdeal M where
  carrier := {m : M | ∃ k : ℕ, 0 < k ∧ m ^ k ∈ I}
  smul_mem' m _ hx := by
    rcases hx with ⟨k, hk, hxk⟩
    refine ⟨k, hk, ?_⟩
    rw [smul_eq_mul, mul_pow]
    exact I.mul_mem (m ^ k) hxk

/-- Definitional unfolding of `idealRadical`. -/
theorem idealRadical_def (I : SemigroupIdeal M) :
    (idealRadical I : Set M) = {m : M | ∃ k : ℕ, 0 < k ∧ m ^ k ∈ I} := by rfl

/-- Membership characterization for `idealRadical`. -/
@[simp, grind =]
theorem mem_idealRadical_iff {I : SemigroupIdeal M} {m : M} :
    m ∈ idealRadical I ↔ ∃ k : ℕ, 0 < k ∧ m ^ k ∈ I := by
  rw [← SetLike.mem_coe, idealRadical_def, Set.mem_ofPred_eq]

/-- Every ideal is contained in its radical. -/
theorem le_idealRadical (I : SemigroupIdeal M) : I ≤ idealRadical I :=
  fun _ hm ↦ mem_idealRadical_iff.mpr ⟨1, Nat.one_pos, by simpa using hm⟩

/-- The radical operation is monotone with respect to ideal inclusion. -/
theorem idealRadical_mono {I J : SemigroupIdeal M} (h : I ≤ J) :
    idealRadical I ≤ idealRadical J := fun _ hm ↦ by
  obtain ⟨k, hk, hmk⟩ := mem_idealRadical_iff.mp hm
  exact mem_idealRadical_iff.mpr ⟨k, hk, h hmk⟩

/-- Taking the radical twice yields the same ideal: $\sqrt{\sqrt{I}} = \sqrt{I}$. -/
@[simp]
theorem idealRadical_idealRadical (I : SemigroupIdeal M) :
    idealRadical (idealRadical I) = idealRadical I := by
  apply le_antisymm _ (le_idealRadical (idealRadical I))
  intro m hm
  obtain ⟨k, hk, hmk⟩ := mem_idealRadical_iff.mp hm
  obtain ⟨j, hj, hkj⟩ := mem_idealRadical_iff.mp hmk
  refine mem_idealRadical_iff.mpr ⟨k * j, Nat.mul_pos hk hj, ?_⟩
  rwa [pow_mul]

/-- An ideal `I` is a *radical ideal* (or *semiprime*) if $\sqrt{I} = I$. -/
def IsRadicalIdeal (I : SemigroupIdeal M) : Prop :=
  idealRadical I = I

/-- Definitional unfolding of `IsRadicalIdeal`. -/
theorem isRadicalIdeal_def (I : SemigroupIdeal M) :
    IsRadicalIdeal I = (idealRadical I = I) := by rfl

/-- Characterization of radical ideals via closure under taking positive powers. -/
@[grind =]
theorem isRadicalIdeal_iff {I : SemigroupIdeal M} :
    IsRadicalIdeal I ↔ ∀ ⦃m : M⦄ ⦃k : ℕ⦄, 0 < k → m ^ k ∈ I → m ∈ I := by
  rw [isRadicalIdeal_def]
  refine ⟨fun h m k hk hmk ↦ ?_, fun h ↦ le_antisymm (fun m hm ↦ ?_) (le_idealRadical I)⟩
  · rw [← h]
    exact mem_idealRadical_iff.mpr ⟨k, hk, hmk⟩
  · obtain ⟨k, hk, hmk⟩ := mem_idealRadical_iff.mp hm
    exact h hk hmk

/-- The radical of any ideal is a radical ideal. -/
@[simp]
theorem isRadicalIdeal_idealRadical (I : SemigroupIdeal M) : IsRadicalIdeal (idealRadical I) := by
  rw [isRadicalIdeal_def, idealRadical_idealRadical]

end MulAndRadical

section PrimeAndMaximal

variable {M : Type*} [CommMonoid M]

/-- A proper ideal `I` of a commutative monoid `M` is *prime* if `a * b ∈ I` implies
`a ∈ I ∨ b ∈ I`. -/
def IsPrimeIdeal (I : SemigroupIdeal M) : Prop :=
  I ≠ ⊤ ∧ ∀ ⦃a b : M⦄, a * b ∈ I → a ∈ I ∨ b ∈ I

/-- Definitional unfolding of `IsPrimeIdeal`. -/
theorem isPrimeIdeal_def (I : SemigroupIdeal M) :
    IsPrimeIdeal I = (I ≠ ⊤ ∧ ∀ ⦃a b : M⦄, a * b ∈ I → a ∈ I ∨ b ∈ I) := by rfl

/-- Iff characterization of `IsPrimeIdeal`. -/
@[grind =]
theorem isPrimeIdeal_iff {I : SemigroupIdeal M} :
    IsPrimeIdeal I ↔ I ≠ ⊤ ∧ ∀ ⦃a b : M⦄, a * b ∈ I → a ∈ I ∨ b ∈ I := by
  rw [isPrimeIdeal_def]

/-- A prime ideal is proper. -/
theorem IsPrimeIdeal.ne_top {I : SemigroupIdeal M} (hI : IsPrimeIdeal I) : I ≠ ⊤ :=
  (isPrimeIdeal_iff.mp hI).1

/-- Membership of a product in a prime ideal implies membership of a factor. -/
theorem IsPrimeIdeal.mem_or_mem {I : SemigroupIdeal M} (hI : IsPrimeIdeal I) {a b : M}
    (hab : a * b ∈ I) : a ∈ I ∨ b ∈ I :=
  (isPrimeIdeal_iff.mp hI).2 hab

/-- Membership of a power `a ^ k` (`0 < k`) in a prime ideal implies `a ∈ I`. -/
theorem IsPrimeIdeal.mem_of_pow_mem {I : SemigroupIdeal M} (hI : IsPrimeIdeal I) {a : M} {k : ℕ}
    (hk : 0 < k) (hak : a ^ k ∈ I) : a ∈ I := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero 0 hk)
  | succ n ih =>
    rcases n with _ | n
    · simpa using hak
    · rw [pow_succ'] at hak
      rcases hI.mem_or_mem hak with ha | han
      · exact ha
      · exact ih (Nat.succ_pos n) han

/-- Every prime ideal is a radical ideal. -/
theorem IsPrimeIdeal.isRadical {I : SemigroupIdeal M} (hI : IsPrimeIdeal I) : IsRadicalIdeal I :=
  isRadicalIdeal_iff.mpr fun _ _ hk hmk ↦ hI.mem_of_pow_mem hk hmk

/-- The empty ideal `⊥` is always prime in any commutative monoid `M`. -/
@[simp]
theorem isPrimeIdeal_bot : IsPrimeIdeal (⊥ : SemigroupIdeal M) :=
  isPrimeIdeal_iff.mpr ⟨bot_ne_top_ideal, fun _ _ hab ↦ False.elim hab⟩

/-- A *maximal ideal* of a commutative monoid `M` is a coatom in the ideal lattice
`SemigroupIdeal M` (a proper ideal not strictly contained in any other proper ideal). -/
def IsMaximalIdeal (I : SemigroupIdeal M) : Prop :=
  IsCoatom I

/-- Definitional unfolding of `IsMaximalIdeal`. -/
theorem isMaximalIdeal_def (I : SemigroupIdeal M) : IsMaximalIdeal I = IsCoatom I := by rfl

/-- Characterization of maximal ideals as maximal proper ideals. -/
@[grind =]
theorem isMaximalIdeal_iff {I : SemigroupIdeal M} :
    IsMaximalIdeal I ↔ I ≠ ⊤ ∧ ∀ J : SemigroupIdeal M, I < J → J = ⊤ := by
  rw [isMaximalIdeal_def]
  exact Iff.rfl

/-- Maximal ideals are proper. -/
theorem IsMaximalIdeal.ne_top {I : SemigroupIdeal M} (hI : IsMaximalIdeal I) : I ≠ ⊤ :=
  (isMaximalIdeal_iff.mp hI).1

end PrimeAndMaximal

section NonunitsIdeal

/-- The ideal of all non-invertible elements of a commutative monoid `M` (re-exporting
`SemigroupIdeal.nonunitsIdeal`). -/
public abbrev nonunitsIdeal (M : Type*) [CommMonoid M] : SemigroupIdeal M :=
  SemigroupIdeal.nonunitsIdeal M

/-- Definitional unfolding of `nonunitsIdeal`. -/
theorem nonunitsIdeal_def (M : Type*) [CommMonoid M] :
    (nonunitsIdeal M : Set M) = {m : M | ¬ IsUnit m} := by rfl

end NonunitsIdeal

section PrimeAndMaximalCont

variable {M : Type*} [CommMonoid M]

/-- Membership in `nonunitsIdeal M`. -/
@[grind =]
theorem mem_nonunitsIdeal_iff {m : M} : m ∈ nonunitsIdeal M ↔ ¬ IsUnit m :=
  SemigroupIdeal.mem_nonunitsIdeal_iff

/-- Every proper ideal of `M` is contained in `nonunitsIdeal M`. -/
theorem le_nonunitsIdeal_of_ne_top {I : SemigroupIdeal M} (hI : I ≠ ⊤) : I ≤ nonunitsIdeal M :=
  fun _ hx ↦ mem_nonunitsIdeal_iff.mpr fun hu ↦ isUnit_notMem_of_ne_top hI hu hx

/-- `nonunitsIdeal M` is proper (equivalently, `1 ∉ nonunitsIdeal M`). -/
@[simp]
theorem nonunitsIdeal_ne_top : nonunitsIdeal M ≠ ⊤ :=
  ne_top_iff_one_notMem.mpr fun h ↦ (mem_nonunitsIdeal_iff.mp h) isUnit_one

/-- `nonunitsIdeal M` is maximal in any commutative monoid `M`. -/
theorem isMaximalIdeal_nonunitsIdeal : IsMaximalIdeal (nonunitsIdeal M) :=
  isMaximalIdeal_iff.mpr ⟨nonunitsIdeal_ne_top, fun _ hJ ↦
    by_contra fun hJt ↦ hJ.not_ge (le_nonunitsIdeal_of_ne_top hJt)⟩

/-- `nonunitsIdeal M` is the unique maximal ideal of `M`. -/
theorem eq_nonunitsIdeal_of_isMaximalIdeal {I : SemigroupIdeal M} (hI : IsMaximalIdeal I) :
    I = nonunitsIdeal M := by
  have hle := le_nonunitsIdeal_of_ne_top hI.ne_top
  rcases hle.eq_or_lt with heq | hlt
  · exact heq
  · exact False.elim (nonunitsIdeal_ne_top ((isMaximalIdeal_iff.mp hI).2 _ hlt))

/-- Characterization of maximal ideals as equality with `nonunitsIdeal M`. -/
@[simp]
theorem isMaximalIdeal_iff_eq_nonunitsIdeal {I : SemigroupIdeal M} :
    IsMaximalIdeal I ↔ I = nonunitsIdeal M :=
  ⟨eq_nonunitsIdeal_of_isMaximalIdeal, fun h ↦ h ▸ isMaximalIdeal_nonunitsIdeal⟩

/-- When `M` is a group (`∀ m : M, IsUnit m`), `⊥` is maximal (and equals `nonunitsIdeal M`). -/
theorem isMaximalIdeal_bot_iff :
    IsMaximalIdeal (⊥ : SemigroupIdeal M) ↔ ∀ m : M, IsUnit m := by
  rw [isMaximalIdeal_iff_eq_nonunitsIdeal, eq_comm, eq_bot_iff]
  refine ⟨fun h m ↦ by_contra fun hm ↦ ?_, fun h m hm ↦ (mem_nonunitsIdeal_iff.mp hm) (h m)⟩
  exact h (mem_nonunitsIdeal_iff.mpr hm)

/-- Every maximal ideal of a commutative monoid `M` is prime. -/
theorem IsMaximalIdeal.isPrime {I : SemigroupIdeal M} (hI : IsMaximalIdeal I) : IsPrimeIdeal I := by
  rw [eq_nonunitsIdeal_of_isMaximalIdeal hI]
  refine isPrimeIdeal_iff.mpr ⟨nonunitsIdeal_ne_top, fun a b hab ↦ ?_⟩
  rw [mem_nonunitsIdeal_iff, mem_nonunitsIdeal_iff]
  by_contra! h
  exact (mem_nonunitsIdeal_iff.mp hab) (h.1.mul h.2)

/-- Every proper ideal of `M` is contained in a maximal ideal (namely `nonunitsIdeal M`). -/
theorem exists_isMaximalIdeal_ge {I : SemigroupIdeal M} (hI : I ≠ ⊤) :
    ∃ J : SemigroupIdeal M, IsMaximalIdeal J ∧ I ≤ J :=
  ⟨nonunitsIdeal M, isMaximalIdeal_nonunitsIdeal, le_nonunitsIdeal_of_ne_top hI⟩

end PrimeAndMaximalCont

section IrreducibleAndStronglyIrreducible

variable {M : Type*} [CommMonoid M]

/-- A proper ideal `I` of `M` is *irreducible* if `I = J ⊓ K` implies `I = J` or `I = K`. -/
def IsIrreducibleIdeal (I : SemigroupIdeal M) : Prop :=
  InfIrred I

/-- Definitional unfolding of `IsIrreducibleIdeal`. -/
theorem isIrreducibleIdeal_def (I : SemigroupIdeal M) :
    IsIrreducibleIdeal I = InfIrred I := by rfl

/-- Explicit ideal-lattice characterization of irreducible ideals. -/
@[grind =]
theorem isIrreducibleIdeal_iff {I : SemigroupIdeal M} :
    IsIrreducibleIdeal I ↔ I ≠ ⊤ ∧ ∀ ⦃J K : SemigroupIdeal M⦄, J ⊓ K = I → J = I ∨ K = I := by
  rw [isIrreducibleIdeal_def]
  simp only [InfIrred, isMax_iff_eq_top, ne_eq]

/-- A proper ideal `K` of `M` is *strongly irreducible* if `I ⊓ J ≤ K` implies `I ≤ K` or
`J ≤ K`. -/
def IsStronglyIrreducibleIdeal (K : SemigroupIdeal M) : Prop :=
  InfPrime K

/-- Definitional unfolding of `IsStronglyIrreducibleIdeal`. -/
theorem isStronglyIrreducibleIdeal_def (K : SemigroupIdeal M) :
    IsStronglyIrreducibleIdeal K = InfPrime K := by rfl

/-- Explicit ideal-lattice characterization of strongly irreducible ideals. -/
@[grind =]
theorem isStronglyIrreducibleIdeal_iff {K : SemigroupIdeal M} :
    IsStronglyIrreducibleIdeal K ↔
      K ≠ ⊤ ∧ ∀ ⦃I J : SemigroupIdeal M⦄, I ⊓ J ≤ K → I ≤ K ∨ J ≤ K := by
  rw [isStronglyIrreducibleIdeal_def]
  simp only [InfPrime, isMax_iff_eq_top, ne_eq]

/-- Strongly irreducible ideals are proper (`K ≠ ⊤`). -/
theorem IsStronglyIrreducibleIdeal.ne_top {K : SemigroupIdeal M}
    (hK : IsStronglyIrreducibleIdeal K) : K ≠ ⊤ :=
  (isStronglyIrreducibleIdeal_iff.mp hK).1

/-- Strongly irreducible ideal inclusion property: `I ⊓ J ≤ K → I ≤ K ∨ J ≤ K`. -/
theorem IsStronglyIrreducibleIdeal.le_or_le {K : SemigroupIdeal M}
    (hK : IsStronglyIrreducibleIdeal K) {I J : SemigroupIdeal M} (h : I ⊓ J ≤ K) :
    I ≤ K ∨ J ≤ K :=
  (isStronglyIrreducibleIdeal_iff.mp hK).2 h

/-- Because `SemigroupIdeal M` is a distributive lattice, an ideal is strongly irreducible if and
only if it is irreducible. -/
theorem isStronglyIrreducibleIdeal_iff_isIrreducibleIdeal {K : SemigroupIdeal M} :
    IsStronglyIrreducibleIdeal K ↔ IsIrreducibleIdeal K := by
  rw [isStronglyIrreducibleIdeal_def, isIrreducibleIdeal_def]
  let _ : DistribLattice (SemigroupIdeal M) := idealDistribLattice
  exact infPrime_iff_infIrred

/-- Every prime ideal is strongly irreducible. -/
theorem IsPrimeIdeal.isStronglyIrreducible {P : SemigroupIdeal M} (hP : IsPrimeIdeal P) :
    IsStronglyIrreducibleIdeal P := by
  rw [isStronglyIrreducibleIdeal_iff]
  refine ⟨hP.ne_top, fun I J hIJ ↦ ?_⟩
  by_contra! h
  obtain ⟨i, hiI, hiP⟩ := IsConcreteLE.not_le_iff_exists.mp h.1
  obtain ⟨j, hjJ, hjP⟩ := IsConcreteLE.not_le_iff_exists.mp h.2
  have hij : i * j ∈ I ⊓ J := mem_inf_iff.mpr ⟨mul_mem_right I hiI j, J.mul_mem i hjJ⟩
  rcases hP.mem_or_mem (hIJ hij) with hi | hj
  · exact hiP hi
  · exact hjP hj

/-- Every maximal ideal is strongly irreducible. -/
theorem IsMaximalIdeal.isStronglyIrreducible {I : SemigroupIdeal M} (hI : IsMaximalIdeal I) :
    IsStronglyIrreducibleIdeal I :=
  hI.isPrime.isStronglyIrreducible

/-- The empty ideal `⊥` is always strongly irreducible in any commutative monoid `M`. -/
@[simp]
theorem isStronglyIrreducibleIdeal_bot :
    IsStronglyIrreducibleIdeal (⊥ : SemigroupIdeal M) :=
  isPrimeIdeal_bot.isStronglyIrreducible

/-- Every ideal `I` of a commutative monoid `M` equals the intersection of all strongly
irreducible ideals containing `I`. -/
theorem eq_sInf_isStronglyIrreducibleIdeal (I : SemigroupIdeal M) :
    I = sInf {K : SemigroupIdeal M | IsStronglyIrreducibleIdeal K ∧ I ≤ K} := by
  refine le_antisymm (le_sInf fun K hK ↦ hK.2) (fun x hx ↦ ?_)
  by_contra hxI
  let S : Set (SemigroupIdeal M) := {K : SemigroupIdeal M | I ≤ K ∧ x ∉ K}
  have hchain :
      ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ K ∈ c, K ≤ ub := by
    intro c hcS _ K₀ hK₀
    refine ⟨sSup c, ⟨(hcS hK₀).1.trans (le_sSup hK₀), ?_⟩, fun K hK ↦ le_sSup hK⟩
    intro hxsup
    obtain ⟨K, hKc, hxK⟩ := mem_sSup_iff.mp hxsup
    exact (hcS hKc).2 hxK
  obtain ⟨K, _, hKmax⟩ := zorn_le_nonempty₀ S hchain I ⟨le_rfl, hxI⟩
  have hKx : x ∉ K := hKmax.prop.2
  have hKne : K ≠ ⊤ := fun htop ↦ hKx (htop ▸ trivial)
  have hKirr : IsIrreducibleIdeal K := by
    rw [isIrreducibleIdeal_iff]
    refine ⟨hKne, fun A B hAB ↦ ?_⟩
    by_contra! hne
    have hKA : K < A := lt_of_le_of_ne (hAB ▸ inf_le_left) (Ne.symm hne.1)
    have hKB : K < B := lt_of_le_of_ne (hAB ▸ inf_le_right) (Ne.symm hne.2)
    have hxA : x ∈ A := by
      by_contra hxA
      exact hKA.not_ge (hKmax.le_of_ge ⟨hKmax.prop.1.trans hKA.le, hxA⟩ hKA.le)
    have hxB : x ∈ B := by
      by_contra hxB
      exact hKB.not_ge (hKmax.le_of_ge ⟨hKmax.prop.1.trans hKB.le, hxB⟩ hKB.le)
    exact hKx (hAB ▸ mem_inf_iff.mpr ⟨hxA, hxB⟩)
  have hKsi : IsStronglyIrreducibleIdeal K :=
    isStronglyIrreducibleIdeal_iff_isIrreducibleIdeal.mpr hKirr
  exact hKx ((mem_sInf_iff.mp hx) K ⟨hKsi, hKmax.prop.1⟩)

end IrreducibleAndStronglyIrreducible

section Radicals

variable (M : Type*) [CommMonoid M]

/-- The $m$-radical $\sqrt[m]{M}$ of `M`: the intersection of all maximal ideals of `M`. -/
def mRadical : SemigroupIdeal M :=
  ⨅ I ∈ {I : SemigroupIdeal M | IsMaximalIdeal I}, I

/-- The $p$-radical $\sqrt[p]{M}$ of `M`: the intersection of all prime ideals of `M`. -/
def pRadical : SemigroupIdeal M :=
  ⨅ I ∈ {I : SemigroupIdeal M | IsPrimeIdeal I}, I

/-- The $s$-radical $\sqrt[s]{M}$ of `M`: the intersection of all strongly irreducible ideals of
`M`. -/
def sRadical : SemigroupIdeal M :=
  ⨅ I ∈ {I : SemigroupIdeal M | IsStronglyIrreducibleIdeal I}, I

/-- Definitional unfolding of `mRadical`. -/
theorem mRadical_def : mRadical M = ⨅ I ∈ {I : SemigroupIdeal M | IsMaximalIdeal I}, I := by rfl

/-- Definitional unfolding of `pRadical`. -/
theorem pRadical_def : pRadical M = ⨅ I ∈ {I : SemigroupIdeal M | IsPrimeIdeal I}, I := by rfl

/-- Definitional unfolding of `sRadical`. -/
theorem sRadical_def :
    sRadical M = ⨅ I ∈ {I : SemigroupIdeal M | IsStronglyIrreducibleIdeal I}, I := by rfl

variable {M}

/-- Membership characterization for `mRadical M`. -/
@[grind =]
theorem mem_mRadical_iff {x : M} :
    x ∈ mRadical M ↔ ∀ I : SemigroupIdeal M, IsMaximalIdeal I → x ∈ I := by
  rw [mRadical_def]
  simp

/-- Membership characterization for `pRadical M`. -/
@[grind =]
theorem mem_pRadical_iff {x : M} :
    x ∈ pRadical M ↔ ∀ I : SemigroupIdeal M, IsPrimeIdeal I → x ∈ I := by
  rw [pRadical_def]
  simp

/-- Membership characterization for `sRadical M`. -/
@[grind =]
theorem mem_sRadical_iff {x : M} :
    x ∈ sRadical M ↔ ∀ I : SemigroupIdeal M, IsStronglyIrreducibleIdeal I → x ∈ I := by
  rw [sRadical_def]
  simp

variable (M)

/-- Every prime ideal is strongly irreducible, so $\sqrt[s]{M} \subseteq \sqrt[p]{M}$. -/
theorem sRadical_le_pRadical : sRadical M ≤ pRadical M :=
  fun _ hx ↦ mem_pRadical_iff.mpr fun _ hP ↦ mem_sRadical_iff.mp hx _ hP.isStronglyIrreducible

/-- Every maximal ideal is prime, so $\sqrt[p]{M} \subseteq \sqrt[m]{M}$. -/
theorem pRadical_le_mRadical : pRadical M ≤ mRadical M :=
  fun _ hx ↦ mem_mRadical_iff.mpr fun _ hMax ↦ mem_pRadical_iff.mp hx _ hMax.isPrime

/-- Since `⊥` is strongly irreducible, `sRadical M = ⊥`. -/
@[simp]
theorem sRadical_eq_bot : sRadical M = ⊥ :=
  eq_bot_iff.mpr (fun _ hx ↦ mem_sRadical_iff.mp hx ⊥ isStronglyIrreducibleIdeal_bot)

/-- Since `⊥` is prime, `pRadical M = ⊥`. -/
@[simp]
theorem pRadical_eq_bot : pRadical M = ⊥ :=
  eq_bot_iff.mpr (fun _ hx ↦ mem_pRadical_iff.mp hx ⊥ isPrimeIdeal_bot)

/-- Because `nonunitsIdeal M` is the unique maximal ideal of `M`,
`mRadical M = nonunitsIdeal M`. -/
@[simp]
theorem mRadical_eq_nonunitsIdeal : mRadical M = nonunitsIdeal M := by
  ext x
  simp only [mem_mRadical_iff, isMaximalIdeal_iff_eq_nonunitsIdeal, forall_eq,
    mem_nonunitsIdeal_iff]

/-- When every element of `M` is a unit, `mRadical M = ⊥`. -/
theorem mRadical_eq_bot_of_forall_isUnit (h : ∀ m : M, IsUnit m) : mRadical M = ⊥ := by
  rw [mRadical_eq_nonunitsIdeal, eq_bot_iff]
  exact fun _ hm ↦ (mem_nonunitsIdeal_iff.mp hm) (h _)

end Radicals

end Papers.arxiv_2304_11746
