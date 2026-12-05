module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Cossu, "Some applications of a new
   approach to factorization", arXiv:2312.08145, https://arxiv.org/abs/2312.08145. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.Premonoid
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.NNRat.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Data.NNRat.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Rat.Lemmas
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Premonoids and Abstract Factorization Theorems

Formalizes Section 2 (*Premonoids and abstract factorization theorems*) of Laura Cossu,
*Some applications of a new approach to factorization* (`arXiv:2312.08145`), building on
`Semigroup.Premonoid` in `PaperLib.GroupTheory.Semigroup.Premonoid`:

- **Remark 2.1 (`rem:premonoids`)**: discrete intervals (`discreteIcc`), classical atoms and
  irreducibles (`IsClassicalAtom`, `IsClassicalIrreducible`), acyclicity (`IsAcyclic`),
  unit-cancellativity (`IsUnitCancellative`), `ACCPL`/`ACCPR`/`ACCP`, `UnionSet`, unit
  correspondence (`div_isUnit_iff_of_isDedekindFinite`), `AffinePosRat`, `Multiplicative ℚ≥0`,
  and subpremonoid unit characterization (`subpremonoid_isUnit_iff`).
- **Theorem 2.2 (`thm: FTF`)**: `artinian_premonoid_isSFactorable`,
  `artinian_premonoid_isFactorable`.
- **Remark 2.3 (`rem:height`)**: strong Artinianity on finite monoids
  (`finite_premonoid_isStronglyArtinian`), height characterizations
  (`height_eq_one_iff_isQuark`, `height_eq_zero_iff_isUnit`), subpremonoid height monotonicity,
  and the Puiseux monoid `primeReciprocalSubmonoid`.
- **Theorem 2.4 (`thm: strongly Artinian`)**: `strongly_artinian_bounded_quark_factorization`.
- **Proposition 2.5**: `subset_closure_iff_exists_artinian_premonoid`.
-/

public section

namespace Papers.arxiv_2312_08145

open Semigroup

/-! ### 1. Discrete Intervals and Classical Monoid Factorization Predicates -/

/-- The discrete interval `⟦a, b⟧ = {n : ℕ | a ≤ n ≤ b}` for `a, b : ℕ∞`. -/
def discreteIcc (a b : ℕ∞) : Set ℕ :=
  {n : ℕ | a ≤ (n : ℕ∞) ∧ (n : ℕ∞) ≤ b}

/-- Membership characterization for `discreteIcc`. -/
@[simp]
theorem mem_discreteIcc {a b : ℕ∞} {n : ℕ} :
    n ∈ discreteIcc a b ↔ a ≤ (n : ℕ∞) ∧ (n : ℕ∞) ≤ b :=
  Iff.rfl

/-- A discrete interval `⟦a, b⟧` is empty whenever `b < a`. -/
theorem discreteIcc_eq_empty_of_lt {a b : ℕ∞} (h : b < a) :
    discreteIcc a b = ∅ := by
  ext n; simp only [mem_discreteIcc, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun han hnb => not_lt_of_ge (le_trans han hnb) h

/-- A classical atom in a monoid `H`: a non-unit not equal to `x * y` for non-units `x, y`. -/
def IsClassicalAtom {H : Type*} [Monoid H] (a : H) : Prop :=
  ¬ IsUnit a ∧ ∀ x y : H, ¬ IsUnit x → ¬ IsUnit y → a ≠ x * y

/-- A classical irreducible in a monoid `H`: a non-unit `a` such that whenever `a = x * y` with
`x, y` non-units, either `H x H = H a H` or `H y H = H a H`. -/
def IsClassicalIrreducible {H : Type*} [Monoid H] (a : H) : Prop :=
  ¬ IsUnit a ∧
    ∀ x y : H, ¬ IsUnit x → ¬ IsUnit y →
      (∃ u v, x = u * a * v) ∨ (∃ u v, y = u * a * v) ∨ a ≠ x * y

/-- A monoid `H` is acyclic if `u * x * v = x` implies both `u` and `v` are units. -/
def IsAcyclic (H : Type*) [Monoid H] : Prop :=
  ∀ u v x : H, u * x * v = x → IsUnit u ∧ IsUnit v

/-- A monoid `H` is unit-cancellative if `x * y = x` or `y * x = x` implies `y` is a unit. -/
def IsUnitCancellative (H : Type*) [Monoid H] : Prop :=
  ∀ x y : H, (x * y = x → IsUnit y) ∧ (y * x = x → IsUnit y)

/-- Ascending chain condition on principal left ideals (`H c ⊂ H b` is well-founded). -/
def SatisfiesACCPL (H : Type*) [Monoid H] : Prop :=
  WellFounded (fun b c : H => (∃ u : H, c = u * b) ∧ ¬ ∃ u : H, b = u * c)

/-- Ascending chain condition on principal right ideals (`c H ⊂ b H` is well-founded). -/
def SatisfiesACCPR (H : Type*) [Monoid H] : Prop :=
  WellFounded (fun b c : H => (∃ v : H, c = b * v) ∧ ¬ ∃ v : H, b = c * v)

/-- Ascending chain condition on principal two-sided ideals (`Premonoid.div H` is Artinian). -/
def SatisfiesACCP (H : Type*) [Monoid H] : Prop :=
  (Premonoid.div H).IsArtinian

/-- A premonoid `ℋ` is `s`-factorable if every `ℋ`-non-unit is a nonempty product of
`ℋ`-irreducibles of degree `s`. -/
def IsSFactorable {H : Type*} [Monoid H] (ℋ : Premonoid H) (s : ℕ) : Prop :=
  ∀ a : H, ¬ ℋ.IsUnit a →
    ∃ l : List H, l ≠ [] ∧ (∀ x ∈ l, ℋ.IsIrreducibleOfDegree s x) ∧ l.prod = a

/-- A premonoid `ℋ` is factorable if it is `2`-factorable. -/
def IsFactorable {H : Type*} [Monoid H] (ℋ : Premonoid H) : Prop :=
  IsSFactorable ℋ 2

/-! ### 2. Remark 2.1: Quarks, Irreducibles, Atoms, and Subpremonoids -/

/-- Remark 2.1(1): every `ℋ`-atom is `ℋ`-irreducible. -/
theorem atom_isIrreducible {H : Type*} [Monoid H] {ℋ : Premonoid H} {a : H}
    (ha : ℋ.IsAtom a) : ℋ.IsIrreducible a :=
  ha.isIrreducible

/-- Remark 2.1(1): every `ℋ`-quark is `ℋ`-irreducible. -/
theorem quark_isIrreducible {H : Type*} [Monoid H] {ℋ : Premonoid H} {a : H}
    (ha : ℋ.IsQuark a) : ℋ.IsIrreducible a :=
  ha.isIrreducible

/-- Remark 2.1(1): irreducibility of degree `s` implies irreducibility of degree `k` for
`k ∈ ⟦2, s⟧`. -/
theorem isIrreducibleOfDegree_of_mem_discreteIcc {H : Type*} [Monoid H] {ℋ : Premonoid H}
    {s k : ℕ} {a : H} (ha : ℋ.IsIrreducibleOfDegree s a) (hk : k ∈ discreteIcc 2 s) :
    ℋ.IsIrreducibleOfDegree k a :=
  ha.anti (Nat.cast_le.mp hk.2)

/-- Remark 2.1(1): every `ℋ`-quark is `ℋ`-irreducible of every degree `s ≥ 2`. -/
theorem quark_isIrreducibleOfDegree {H : Type*} [Monoid H] {ℋ : Premonoid H} {a : H}
    (ha : ℋ.IsQuark a) {s : ℕ} (_hs : 2 ≤ s) :
    ℋ.IsIrreducibleOfDegree s a :=
  ha.isIrreducibleOfDegree s

/-- Wrapper equipping `Set X` with its commutative monoid structure under union `(𝒫(X), ∪)`. -/
@[ext]
structure UnionSet (X : Type*) where
  /-- The underlying subset of `X`. -/
  val : Set X

instance {X : Type*} : CommMonoid (UnionSet X) where
  mul A B := ⟨A.val ∪ B.val⟩
  mul_assoc A B C := UnionSet.ext (Set.union_assoc A.val B.val C.val)
  one := ⟨∅⟩
  one_mul A := UnionSet.ext (Set.empty_union A.val)
  mul_one A := UnionSet.ext (Set.union_empty A.val)
  mul_comm A B := UnionSet.ext (Set.union_comm A.val B.val)

instance {X : Type*} [Finite X] : Finite (UnionSet X) :=
  Finite.of_injective UnionSet.val fun _ _ h => UnionSet.ext h

/-- The only unit of `(𝒫(X), ∪)` is `∅`. -/
@[simp]
theorem unionSet_isUnit_iff {X : Type*} {A : UnionSet X} :
    IsUnit A ↔ A.val = ∅ := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    have h : u.val ∪ v.val = ∅ := congrArg UnionSet.val huv
    exact Set.eq_empty_of_subset_empty (h ▸ Set.subset_union_left)
  · intro hA
    have h1 : A = 1 := UnionSet.ext hA
    rw [h1]; exact isUnit_one

/-- Divisibility in `(𝒫(X), ∪)` is subset inclusion. -/
theorem unionSet_div_le_iff {X : Type*} {A B : UnionSet X} :
    (Premonoid.div (UnionSet X)).le A B ↔ A.val ⊆ B.val := by
  constructor
  · rintro ⟨U, V, hUV⟩
    have h : B.val = (U.val ∪ A.val) ∪ V.val := congrArg UnionSet.val hUV
    exact fun x hx => h ▸ Or.inl (Or.inr hx)
  · intro hAB
    refine ⟨1, B, UnionSet.ext ?_⟩
    change B.val = (∅ ∪ A.val) ∪ B.val
    rw [Set.empty_union, Set.union_eq_right.mpr hAB]

/-- Remark 2.1(3): `(𝒫(X), ∪)` has no classical atoms because every element is idempotent. -/
theorem unionSet_no_classicalAtom (X : Type*) (A : UnionSet X) :
    ¬ IsClassicalAtom A := fun ⟨hnu, hatom⟩ =>
  hatom A A hnu hnu (UnionSet.ext (Set.union_self A.val).symm)

/-- Remark 2.1(3): every singleton `{x}` in `(𝒫(X), ∪)` is a `div`-quark. -/
theorem unionSet_singleton_isQuark {X : Type*} (x : X) :
    (Premonoid.div (UnionSet X)).IsQuark ⟨{x}⟩ := by
  have hnu : ¬ (Premonoid.div (UnionSet X)).IsUnit ⟨{x}⟩ := by
    rw [Premonoid.div_isUnit_iff_isUnit_of_isDedekindFinite, unionSet_isUnit_iff]
    exact Set.singleton_ne_empty x
  refine ⟨hnu, fun B hB hlt => ?_⟩
  rw [Premonoid.div_isUnit_iff_isUnit_of_isDedekindFinite, unionSet_isUnit_iff] at hB
  rw [Premonoid.lt_iff, unionSet_div_le_iff, unionSet_div_le_iff] at hlt
  rcases Set.subset_singleton_iff_eq.mp hlt.1 with h0 | h1
  · exact hB h0
  · exact hlt.2 (h1 ▸ Set.Subset.rfl)

/-- Remark 2.1(3): every singleton `{x}` in `(𝒫(X), ∪)` is `div`-irreducible. -/
theorem unionSet_singleton_isIrreducible {X : Type*} (x : X) :
    (Premonoid.div (UnionSet X)).IsIrreducible ⟨{x}⟩ :=
  (unionSet_singleton_isQuark x).isIrreducible

/-- Remark 2.1(1) counterexample: in `(𝒫(Bool), ∪)`, `{true}` is a `div`-quark and
`div`-irreducible, yet neither a `div`-atom nor a classical atom. -/
theorem exists_finite_quark_not_classicalAtom :
    ∃ (H : Type) (_ : Monoid H) (_ : Finite H) (a : H),
      (Premonoid.div H).IsQuark a ∧ (Premonoid.div H).IsIrreducible a ∧
        ¬ (Premonoid.div H).IsAtom a ∧ ¬ IsClassicalAtom a := by
  refine ⟨UnionSet Bool, inferInstance, inferInstance, ⟨{true}⟩,
    unionSet_singleton_isQuark true, unionSet_singleton_isIrreducible true, ?_,
    unionSet_no_classicalAtom Bool ⟨{true}⟩⟩
  rintro ⟨hnu, hatom⟩
  exact hatom ⟨{true}⟩ ⟨{true}⟩ hnu hnu (UnionSet.ext (Set.union_self {true}))

/-- Remark 2.1(2): in a Dedekind-finite monoid, `div`-units coincide with ordinary units. -/
theorem div_isUnit_iff_of_isDedekindFinite {H : Type*} [Monoid H] [IsDedekindFiniteMonoid H]
    {u : H} : (Premonoid.div H).IsUnit u ↔ IsUnit u :=
  Premonoid.div_isUnit_iff_isUnit_of_isDedekindFinite

/-- Remark 2.1(2): in a Dedekind-finite monoid, `div`-atoms coincide with classical atoms. -/
theorem div_isAtom_iff_isClassicalAtom {H : Type*} [Monoid H] [IsDedekindFiniteMonoid H]
    {a : H} : (Premonoid.div H).IsAtom a ↔ IsClassicalAtom a := by
  simp only [Premonoid.isAtom_iff, IsClassicalAtom, div_isUnit_iff_of_isDedekindFinite, ne_comm]

/-- Remark 2.1(2): in a Dedekind-finite monoid, `div`-irreducibles coincide with classical
irreducibles. -/
theorem div_isIrreducible_iff_isClassicalIrreducible {H : Type*} [Monoid H]
    [IsDedekindFiniteMonoid H] {a : H} :
    (Premonoid.div H).IsIrreducible a ↔ IsClassicalIrreducible a := by
  rw [Premonoid.div_isIrreducible_iff_of_isDedekindFinite, IsClassicalIrreducible]
  refine and_congr_right fun _ => ⟨fun h x y hx hy => ?_, fun h x y hxy hx hy => ?_⟩
  · by_cases hxy : x * y = a
    · exact (h x y hxy hx hy).elim Or.inl (fun h2 => Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Ne.symm hxy))
  · rcases h x y hx hy with h1 | h2 | hne
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd hxy.symm hne

/-- Remark 2.1(2): every acyclic monoid is unit-cancellative. -/
theorem IsAcyclic.isUnitCancellative {H : Type*} [Monoid H] (h : IsAcyclic H) :
    IsUnitCancellative H := fun _ _ =>
  ⟨fun hxy => (h 1 _ _ (by simpa using hxy)).2, fun hyx => (h _ 1 _ (by simpa using hyx)).1⟩

/-- Remark 2.1(2): every cancellative monoid is unit-cancellative. -/
theorem isUnitCancellative_of_isCancelMul (H : Type*) [Monoid H] [IsCancelMul H] :
    IsUnitCancellative H := fun x _ =>
  ⟨fun hxy => (mul_left_cancel (hxy.trans (mul_one x).symm)) ▸ isUnit_one,
   fun hyx => (mul_right_cancel (hyx.trans (one_mul x).symm)) ▸ isUnit_one⟩

/-- Remark 2.1(2): every unit-cancellative monoid is Dedekind-finite. -/
theorem IsUnitCancellative.isDedekindFiniteMonoid {H : Type*} [Monoid H]
    (h : IsUnitCancellative H) : IsDedekindFiniteMonoid H where
  mul_eq_one_symm {x y} hxy := by
    rcases (h x (y * x)).1 (by rw [← mul_assoc, hxy, one_mul]) with ⟨u, hu⟩
    have hidem : (y * x) * (y * x) = y * x := by
      calc (y * x) * (y * x) = y * (x * y) * x := by simp [mul_assoc]
        _ = y * x := by rw [hxy, mul_one]
    calc y * x = (y * x) * ((u : H) * (u⁻¹ : Hˣ)) := by simp
      _ = ((y * x) * (y * x)) * (u⁻¹ : Hˣ) := by rw [hu, ← mul_assoc]
      _ = (u : H) * (u⁻¹ : Hˣ) := by rw [hidem, ← hu]
      _ = 1 := Units.mul_inv u

/-- Remark 2.1(2): in a commutative monoid, acyclicity and unit-cancellativity coincide. -/
theorem isAcyclic_iff_isUnitCancellative {H : Type*} [CommMonoid H] :
    IsAcyclic H ↔ IsUnitCancellative H := by
  refine ⟨IsAcyclic.isUnitCancellative, fun h u v x huv => ?_⟩
  rcases (h x (u * v)).1 (by calc x * (u * v) = u * x * v := by ac_rfl
    _ = x := huv) with ⟨w, hw⟩
  have hmul : (u * v) * (w⁻¹ : Hˣ) = 1 := by rw [← hw, Units.mul_inv]
  refine ⟨⟨⟨u, v * (w⁻¹ : Hˣ), ?_, ?_⟩, rfl⟩, ⟨⟨v, u * (w⁻¹ : Hˣ), ?_, ?_⟩, rfl⟩⟩
  · calc u * (v * (w⁻¹ : Hˣ)) = (u * v) * (w⁻¹ : Hˣ) := by simp [mul_assoc]
      _ = 1 := hmul
  · calc (v * (w⁻¹ : Hˣ)) * u = (u * v) * (w⁻¹ : Hˣ) := by ac_rfl
      _ = 1 := hmul
  · calc v * (u * (w⁻¹ : Hˣ)) = (u * v) * (w⁻¹ : Hˣ) := by ac_rfl
      _ = 1 := hmul
  · calc (u * (w⁻¹ : Hˣ)) * v = (u * v) * (w⁻¹ : Hˣ) := by ac_rfl
      _ = 1 := hmul

private lemma isUnit_of_isUnit_mul_left_of_dedekind {H : Type*} [Monoid H]
    [IsDedekindFiniteMonoid H] {x y : H} (h : IsUnit (x * y)) : IsUnit y := by
  rcases h with ⟨u, hu⟩
  have h1 : (x * y) * (u⁻¹ : Hˣ) = 1 := by rw [← hu, Units.mul_inv]
  have h2 : (y * (u⁻¹ : Hˣ)) * x = 1 :=
    IsDedekindFiniteMonoid.mul_eq_one_symm (by simpa [mul_assoc] using h1)
  have h3 : ((u⁻¹ : Hˣ) * x) * y = 1 :=
    IsDedekindFiniteMonoid.mul_eq_one_symm (by simpa [mul_assoc] using h2)
  exact ⟨⟨y, (u⁻¹ : Hˣ) * x, by simpa [mul_assoc] using h2, h3⟩, rfl⟩

private lemma isUnit_of_isUnit_mul_right_of_dedekind {H : Type*} [Monoid H]
    [IsDedekindFiniteMonoid H] {x y : H} (h : IsUnit (x * y)) : IsUnit x := by
  rcases h with ⟨u, hu⟩
  have h1 : (x * y) * (u⁻¹ : Hˣ) = 1 := by rw [← hu, Units.mul_inv]
  have h2 : (y * (u⁻¹ : Hˣ)) * x = 1 :=
    IsDedekindFiniteMonoid.mul_eq_one_symm (by simpa [mul_assoc] using h1)
  exact ⟨⟨x, y * (u⁻¹ : Hˣ), by simpa [mul_assoc] using h1, h2⟩, rfl⟩

/-- Remark 2.1(2): in an acyclic monoid `H`, `div`-irreducibles, `div`-atoms, `div`-quarks, and
classical atoms all coincide. -/
theorem div_irreducible_atom_quark_coincide_of_isAcyclic {H : Type*} [Monoid H]
    (hacyc : IsAcyclic H) (a : H) :
    ((Premonoid.div H).IsIrreducible a ↔ (Premonoid.div H).IsAtom a) ∧
      ((Premonoid.div H).IsAtom a ↔ (Premonoid.div H).IsQuark a) ∧
      ((Premonoid.div H).IsQuark a ↔ IsClassicalAtom a) := by
  have hdf : IsDedekindFiniteMonoid H := hacyc.isUnitCancellative.isDedekindFiniteMonoid
  have hirr_to_quark : (Premonoid.div H).IsIrreducible a → (Premonoid.div H).IsQuark a := by
    intro hirr; rw [Premonoid.isIrreducible_iff] at hirr
    refine ⟨hirr.1, fun b hb ⟨⟨u, v, huv⟩, hnot⟩ => ?_⟩
    have hbu : ¬ IsUnit b := mt div_isUnit_iff_of_isDedekindFinite.mpr hb
    by_cases hv : IsUnit v
    · rcases hv with ⟨w, rfl⟩
      by_cases hu : IsUnit u
      · rcases hu with ⟨z, rfl⟩
        refine hnot ⟨(z⁻¹ : Hˣ), (w⁻¹ : Hˣ), ?_⟩
        calc b = (z⁻¹ : Hˣ) * ((z : H) * b * (w : H)) * (w⁻¹ : Hˣ) := by simp [mul_assoc]
          _ = (z⁻¹ : Hˣ) * a * (w⁻¹ : Hˣ) := by rw [huv]
      · have hbw_nu : ¬ (Premonoid.div H).IsUnit (b * (w : H)) := by
          rw [div_isUnit_iff_of_isDedekindFinite]
          exact fun hbw => hbu (isUnit_of_isUnit_mul_right_of_dedekind hbw)
        have hu_nu : ¬ (Premonoid.div H).IsUnit u := mt div_isUnit_iff_of_isDedekindFinite.mp hu
        have ha_eq : u * (b * (w : H)) = a := by simpa [mul_assoc] using huv.symm
        have hlt_u : ¬ (Premonoid.div H).lt u a := by
          intro hltu
          apply fun hltbw => hirr.2 u (b * (w : H)) hu_nu hltu hbw_nu hltbw ha_eq
          refine ⟨⟨u, 1, by simp [ha_eq]⟩, fun ⟨c, d, hcd⟩ => hnot ⟨c, d * (w⁻¹ : Hˣ), ?_⟩⟩
          calc b = (b * (w : H)) * (w⁻¹ : Hˣ) := by simp
            _ = c * a * (d * (w⁻¹ : Hˣ)) := by rw [hcd]; simp [mul_assoc]
        apply hlt_u
        refine ⟨⟨1, b * (w : H), by simp [ha_eq]⟩, fun ⟨c, d, hcd⟩ => ?_⟩
        have hfix : c * a * (d * b * (w : H)) = a := by
          calc c * a * (d * b * (w : H)) = (c * a * d) * b * (w : H) := by simp [mul_assoc]
            _ = a := by rw [← hcd, huv]
        exact hbu (isUnit_of_isUnit_mul_left_of_dedekind
          (isUnit_of_isUnit_mul_right_of_dedekind (hacyc c (d * b * (w : H)) a hfix).2))
    · have hv_nu : ¬ (Premonoid.div H).IsUnit v := mt div_isUnit_iff_of_isDedekindFinite.mp hv
      have hub_nu : ¬ (Premonoid.div H).IsUnit (u * b) := by
        rw [div_isUnit_iff_of_isDedekindFinite]
        exact fun hub => hbu (isUnit_of_isUnit_mul_left_of_dedekind hub)
      have hlt_ub : ¬ (Premonoid.div H).lt (u * b) a := by
        intro hltub
        apply fun hltv => hirr.2 (u * b) v hub_nu hltub hv_nu hltv huv.symm
        refine ⟨⟨u * b, 1, by simp [huv]⟩, fun ⟨c, d, hcd⟩ => ?_⟩
        have hfix : (u * b * c) * a * d = a := by
          calc (u * b * c) * a * d = u * b * (c * a * d) := by simp [mul_assoc]
            _ = a := by rw [← hcd, huv]
        exact hbu (isUnit_of_isUnit_mul_left_of_dedekind
          (isUnit_of_isUnit_mul_right_of_dedekind (hacyc (u * b * c) d a hfix).1))
      apply hlt_ub
      refine ⟨⟨1, v, by simp [huv]⟩, fun ⟨c, d, hcd⟩ => ?_⟩
      have hfix : c * a * (d * v) = a := by
        calc c * a * (d * v) = (c * a * d) * v := by simp [mul_assoc]
          _ = a := by rw [← hcd, huv]
      exact hv (isUnit_of_isUnit_mul_left_of_dedekind (hacyc c (d * v) a hfix).2)
  have hquark_to_atom : (Premonoid.div H).IsQuark a → (Premonoid.div H).IsAtom a := by
    intro hq
    refine ⟨hq.1, fun x y hx hy hxy => ?_⟩
    have ha_le_x : (Premonoid.div H).le a x := by
      by_contra hnot; exact hq.2 x hx ⟨⟨1, y, by simp [hxy]⟩, hnot⟩
    rcases ha_le_x with ⟨c, d, hcd⟩
    have hfix : c * a * (d * y) = a := by
      calc c * a * (d * y) = (c * a * d) * y := by simp [mul_assoc]
        _ = a := by rw [← hcd, hxy]
    exact hy (div_isUnit_iff_of_isDedekindFinite.mpr
      (isUnit_of_isUnit_mul_left_of_dedekind (hacyc c (d * y) a hfix).2))
  refine ⟨⟨fun hirr => hquark_to_atom (hirr_to_quark hirr), Premonoid.IsAtom.isIrreducible⟩,
    ⟨fun hat => hirr_to_quark hat.isIrreducible, hquark_to_atom⟩,
    ⟨fun hq => div_isAtom_iff_isClassicalAtom.mp (hquark_to_atom hq),
     fun hca => hirr_to_quark (div_isAtom_iff_isClassicalAtom.mpr hca).isIrreducible⟩⟩

/-- Non-commutative affine rational monoid
`M := {(a, q) ∈ ℚ × ℚ | (0 < a ∧ 0 < q) ∨ (a = 1 ∧ q = 0)}`
under affine composition `(a₁, q₁) * (a₂, q₂) = (a₁ * a₂, a₁ * q₂ + q₁)` (Remark 2.1(2)). -/
@[expose]
def AffinePosRat : Type :=
  {p : ℚ × ℚ // (0 < p.1 ∧ 0 < p.2) ∨ (p.1 = 1 ∧ p.2 = 0)}

instance : Monoid AffinePosRat where
  mul x y :=
    ⟨(x.1.1 * y.1.1, x.1.1 * y.1.2 + x.1.2), by
      rcases x.2 with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · rcases y.2 with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
        · exact Or.inl ⟨mul_pos hx1 hy1, add_pos (mul_pos hx1 hy2) hx2⟩
        · rw [hy1, hy2, mul_one, mul_zero, zero_add]; exact Or.inl ⟨hx1, hx2⟩
      · rw [hx1, hx2, one_mul, one_mul, add_zero]; exact y.2⟩
  mul_assoc x y z := by
    apply Subtype.ext; apply Prod.ext
    · change (x.1.1 * y.1.1) * z.1.1 = x.1.1 * (y.1.1 * z.1.1); ring
    · change (x.1.1 * y.1.1) * z.1.2 + (x.1.1 * y.1.2 + x.1.2) =
        x.1.1 * (y.1.1 * z.1.2 + y.1.2) + x.1.2; ring
  one := ⟨(1, 0), Or.inr ⟨rfl, rfl⟩⟩
  one_mul x := by
    apply Subtype.ext; apply Prod.ext
    · change (1 : ℚ) * x.1.1 = x.1.1; ring
    · change (1 : ℚ) * x.1.2 + 0 = x.1.2; ring
  mul_one x := by
    apply Subtype.ext; apply Prod.ext
    · change x.1.1 * 1 = x.1.1; ring
    · change x.1.1 * 0 + x.1.2 = x.1.2; ring

private lemma affinePosRat_fst_pos (x : AffinePosRat) : 0 < x.1.1 := by
  rcases x.2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

private lemma affinePosRat_eq_one_of_snd_eq_zero {x : AffinePosRat} (hx : x.1.2 = 0) :
    x = 1 := by
  apply Subtype.ext
  rcases x.2 with ⟨_, h2⟩ | ⟨h1, h2⟩
  · linarith
  · exact Prod.ext h1 h2

/-- Remark 2.1(2): `AffinePosRat` is unit-cancellative yet not acyclic. -/
theorem affinePosRat_isUnitCancellative_and_not_isAcyclic :
    IsUnitCancellative AffinePosRat ∧ ¬ IsAcyclic AffinePosRat := by
  refine ⟨fun x y => ⟨fun hxy => ?_, fun hyx => ?_⟩, fun hacyc => ?_⟩
  · have h2 : x.1.1 * y.1.2 + x.1.2 = x.1.2 := congrArg (fun z : AffinePosRat => z.1.2) hxy
    have hy2 : y.1.2 = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt (affinePosRat_fst_pos x))
    rw [affinePosRat_eq_one_of_snd_eq_zero hy2]; exact isUnit_one
  · have h1 : y.1.1 * x.1.1 = x.1.1 := congrArg (fun z : AffinePosRat => z.1.1) hyx
    have h2 : y.1.1 * x.1.2 + y.1.2 = x.1.2 := congrArg (fun z : AffinePosRat => z.1.2) hyx
    have hy1 : y.1.1 = 1 :=
      mul_right_cancel₀ (ne_of_gt (affinePosRat_fst_pos x)) (h1.trans (one_mul _).symm)
    rw [hy1, one_mul] at h2
    rw [affinePosRat_eq_one_of_snd_eq_zero (by linarith : y.1.2 = 0)]; exact isUnit_one
  · let u : AffinePosRat := ⟨(1 / 2, 1 / 4), Or.inl ⟨by norm_num, by norm_num⟩⟩
    let x : AffinePosRat := ⟨(1, 1), Or.inl ⟨by norm_num, by norm_num⟩⟩
    let v : AffinePosRat := ⟨(2, 1 / 2), Or.inl ⟨by norm_num, by norm_num⟩⟩
    have huxv : u * x * v = x := by
      apply Subtype.ext
      change ((1 / 2 : ℚ) * 1 * 2,
        (1 / 2 : ℚ) * 1 * (1 / 2) + ((1 / 2 : ℚ) * 1 + 1 / 4)) = (1, 1)
      norm_num
    rcases (hacyc u v x huxv).1 with ⟨w, hw⟩
    have h2 := congrArg (fun z : AffinePosRat => z.1.2) (Units.mul_inv w)
    change (w : AffinePosRat).1.1 * ((w⁻¹ : AffinePosRatˣ) : AffinePosRat).1.2 +
      (w : AffinePosRat).1.2 = 0 at h2
    have hw1 : 0 < (w : AffinePosRat).1.1 := affinePosRat_fst_pos _
    have hinv2 : 0 ≤ ((w⁻¹ : AffinePosRatˣ) : AffinePosRat).1.2 := by
      rcases ((w⁻¹ : AffinePosRatˣ) : AffinePosRat).2 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    have hw2 : 0 ≤ (w : AffinePosRat).1.2 := by
      rcases (w : AffinePosRat).2 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    have h1 : (w : AffinePosRat).1.2 = 0 := by nlinarith
    rw [hw] at h1; change (1 / 4 : ℚ) = 0 at h1; norm_num at h1

private def nnratVal (x : Multiplicative ℚ≥0) : ℚ :=
  ((Multiplicative.toAdd x : ℚ≥0) : ℚ)

private lemma nnratVal_injective : Function.Injective nnratVal :=
  fun _ _ h => Multiplicative.toAdd.injective (NNRat.coe_injective h)

/-- Remark 2.1(3): the additive monoid `ℚ≥0` (written multiplicatively as `Multiplicative ℚ≥0`)
is antimatter and has no `div`-irreducibles. -/
theorem multiplicative_nnrat_no_classicalAtom_and_no_div_irreducible :
    (∀ a : Multiplicative ℚ≥0, ¬ IsClassicalAtom a) ∧
      (∀ a : Multiplicative ℚ≥0, ¬ (Premonoid.div (Multiplicative ℚ≥0)).IsIrreducible a) := by
  have hunit_iff : ∀ u : Multiplicative ℚ≥0,
      (Premonoid.div (Multiplicative ℚ≥0)).IsUnit u ↔ u = 1 := by
    intro u; rw [div_isUnit_iff_of_isDedekindFinite]
    refine ⟨?_, fun h => h ▸ isUnit_one⟩
    rintro ⟨w, rfl⟩
    have h := congrArg nnratVal (Units.mul_inv w)
    change nnratVal (w : Multiplicative ℚ≥0) + nnratVal (w⁻¹ : (Multiplicative ℚ≥0)ˣ) = 0 at h
    have hw1 : 0 ≤ nnratVal (w : Multiplicative ℚ≥0) := NNRat.coe_nonneg _
    have hw2 : 0 ≤ nnratVal (w⁻¹ : (Multiplicative ℚ≥0)ˣ) := NNRat.coe_nonneg _
    exact nnratVal_injective (by change nnratVal _ = 0; linarith)
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have ha1 : a ≠ 1 := fun h1 => ha.1 (h1 ▸ isUnit_one)
    let q : ℚ≥0 := Multiplicative.toAdd a
    have hq : (q : ℚ) ≠ 0 := fun h0 => ha1 (nnratVal_injective h0)
    let half : Multiplicative ℚ≥0 := Multiplicative.ofAdd (q / 2)
    have hhalf_nu : ¬ IsUnit half := by
      intro hu
      have hhalf_div : (Premonoid.div (Multiplicative ℚ≥0)).IsUnit half :=
        div_isUnit_iff_of_isDedekindFinite.mpr hu
      have h := congrArg nnratVal ((hunit_iff half).mp hhalf_div)
      change (q : ℚ) / 2 = 0 at h
      exact hq (by linarith)
    have hprod : a = half * half := nnratVal_injective (by
      change (q : ℚ) = (q : ℚ) / 2 + (q : ℚ) / 2; ring)
    exact ha.2 half half hhalf_nu hhalf_nu hprod
  · rw [Premonoid.isIrreducible_iff, hunit_iff] at ha
    let q : ℚ≥0 := Multiplicative.toAdd a
    have hq : (q : ℚ) ≠ 0 := fun h0 => ha.1 (nnratVal_injective h0)
    have hq_pos : 0 < (q : ℚ) := lt_of_le_of_ne (NNRat.coe_nonneg q) (Ne.symm hq)
    let half : Multiplicative ℚ≥0 := Multiplicative.ofAdd (q / 2)
    have hhalf_nu : ¬ (Premonoid.div (Multiplicative ℚ≥0)).IsUnit half := by
      rw [hunit_iff]
      exact fun h1 => hq (by have h := congrArg nnratVal h1; change (q : ℚ) / 2 = 0 at h; linarith)
    have hprod : half * half = a := nnratVal_injective (by
      change (q : ℚ) / 2 + (q : ℚ) / 2 = (q : ℚ); ring)
    have hlt : (Premonoid.div (Multiplicative ℚ≥0)).lt half a := by
      refine ⟨⟨1, half, by simp [hprod]⟩, fun ⟨u, v, huv⟩ => ?_⟩
      have h := congrArg nnratVal huv
      change (q : ℚ) / 2 = nnratVal u + (q : ℚ) + nnratVal v at h
      have hu0 : 0 ≤ nnratVal u := NNRat.coe_nonneg _
      have hv0 : 0 ≤ nnratVal v := NNRat.coe_nonneg _
      linarith
    exact ha.2 half half hhalf_nu hlt hhalf_nu hlt hprod

/-- Remark 2.1(4): units of a subpremonoid `ℋ.subpremonoid K` are `K ∩ ℋ^\times`. -/
theorem subpremonoid_isUnit_iff {H : Type*} [Monoid H] (ℋ : Premonoid H) (K : Submonoid H)
    (u : K) : (ℋ.subpremonoid K).IsUnit u ↔ ℋ.IsUnit (u : H) :=
  Premonoid.subpremonoid_isUnit_iff

/-- Remark 2.1(4): for a divisor-closed submonoid `K ≤ H`, the restriction of `Premonoid.div H`
to `K` coincides with `Premonoid.div K`. -/
theorem div_subpremonoid_eq_div_of_divisor_closed {H : Type*} [Monoid H] (K : Submonoid H)
    (hclosed : ∀ a b : H, a * b ∈ K → a ∈ K ∧ b ∈ K) :
    (Premonoid.div H).subpremonoid K = Premonoid.div K := by
  ext x y; simp only [Premonoid.subpremonoid_le_iff, Premonoid.div_le_iff]
  constructor
  · rintro ⟨u, v, huv⟩
    rcases hclosed u ((x : H) * v) (by rw [← mul_assoc, ← huv]; exact y.2) with ⟨hu, hxv⟩
    rcases hclosed (x : H) v hxv with ⟨_, hv⟩
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, Subtype.ext huv⟩
  · rintro ⟨u, v, huv⟩; exact ⟨u.1, v.1, congrArg Subtype.val huv⟩

/-! ### 3. Theorem 2.2: Abstract Factorization Theorem -/

/-- Theorem 2.2 (`thm: FTF`): every Artinian premonoid is `s`-factorable for every `s ≥ 2`. -/
theorem artinian_premonoid_isSFactorable {H : Type*} [Monoid H] {ℋ : Premonoid H}
    (hArt : ℋ.IsArtinian) {s : ℕ} (hs : 2 ≤ s) : IsSFactorable ℋ s :=
  fun _ ha => hArt.exists_prod_isIrreducibleOfDegree hs ha

/-- Theorem 2.2 (`thm: FTF`), degree-`2` specialization: every Artinian premonoid is
factorable. -/
theorem artinian_premonoid_isFactorable {H : Type*} [Monoid H] {ℋ : Premonoid H}
    (hArt : ℋ.IsArtinian) : IsFactorable ℋ :=
  artinian_premonoid_isSFactorable hArt le_rfl

/-! ### 4. Remark 2.3: Height, Strong Artinianity, and the Puiseux Monoid `⟨1/p | p prime⟩` -/

/-- Remark 2.3(1): every premonoid on a finite monoid is strongly Artinian. -/
theorem finite_premonoid_isStronglyArtinian {H : Type*} [Monoid H] [Finite H]
    (ℋ : Premonoid H) : ℋ.IsStronglyArtinian :=
  Premonoid.IsStronglyArtinian.of_finite ℋ

/-- Remark 2.3(2): an element has height `1` if and only if it is a quark. -/
theorem height_eq_one_iff_isQuark {H : Type*} [Monoid H] (ℋ : Premonoid H) (x : H) :
    ℋ.height x = 1 ↔ ℋ.IsQuark x :=
  Premonoid.height_eq_one_iff

/-- Remark 2.3(2): an element has height `0` if and only if it is a unit. -/
theorem height_eq_zero_iff_isUnit {H : Type*} [Monoid H] (ℋ : Premonoid H) (x : H) :
    ℋ.height x = 0 ↔ ℋ.IsUnit x :=
  Premonoid.height_eq_zero_iff

/-- Remark 2.3(2): height in a subpremonoid is bounded above by height in the ambient
premonoid, and every subpremonoid of a strongly Artinian premonoid is strongly Artinian. -/
theorem height_subpremonoid_le_and_isStronglyArtinian {H : Type*} [Monoid H] (ℋ : Premonoid H)
    (K : Submonoid H) :
    (∀ x : K, (ℋ.subpremonoid K).height x ≤ ℋ.height (x : H)) ∧
      (ℋ.IsStronglyArtinian → (ℋ.subpremonoid K).IsStronglyArtinian) :=
  ⟨fun x => ℋ.height_subpremonoid_le K x, fun h => h.subpremonoid K⟩

/-- Remark 2.3(3): every strongly Artinian premonoid is Artinian, and height is strictly
monotone along `ℋ.lt` on elements of finite height. -/
theorem isStronglyArtinian_isArtinian_and_height_lt {H : Type*} [Monoid H] (ℋ : Premonoid H) :
    (ℋ.IsStronglyArtinian → ℋ.IsArtinian) ∧
      (∀ {x y : H}, ℋ.height y < ⊤ → ¬ ℋ.IsUnit y → ℋ.lt x y → ℋ.height x < ℋ.height y) :=
  ⟨Premonoid.IsStronglyArtinian.isArtinian,
    fun hyfin hy hxy => Premonoid.height_lt_height_of_lt hyfin hy hxy⟩

/-- The Puiseux monoid `⟨1/p | p prime⟩`, i.e., the additive submonoid of `ℚ` generated by
reciprocals of prime numbers (Remark 2.3(4)). -/
def primeReciprocalSubmonoid : AddSubmonoid ℚ :=
  AddSubmonoid.closure {q : ℚ | ∃ p : ℕ, p.Prime ∧ q = (1 : ℚ) / p}

private lemma primeReciprocalSubmonoid_nonneg {q : ℚ} (hq : q ∈ primeReciprocalSubmonoid) :
    0 ≤ q := by
  refine AddSubmonoid.closure_induction (fun x hx => ?_) le_rfl
    (fun _ _ _ _ ha hb => add_nonneg ha hb) hq
  rcases hx with ⟨p, _, rfl⟩; positivity

private lemma primeReciprocalSubmonoid_nat_div_prime_mem {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((k : ℚ) / p) ∈ primeReciprocalSubmonoid := by
  induction k with
  | zero => have h0 : ((0 : ℕ) : ℚ) / p = 0 := by simp
            rw [h0]; exact primeReciprocalSubmonoid.zero_mem
  | succ k ih =>
    have heq : ((k + 1 : ℕ) : ℚ) / p = (k : ℚ) / p + (1 : ℚ) / p := by push_cast; ring
    rw [heq]; exact primeReciprocalSubmonoid.add_mem ih (AddSubmonoid.subset_closure ⟨p, hp, rfl⟩)

private lemma primeReciprocalSubmonoid_one_mem : (1 : ℚ) ∈ primeReciprocalSubmonoid := by
  have h2 := primeReciprocalSubmonoid_nat_div_prime_mem Nat.prime_two 2
  have heq : ((2 : ℕ) : ℚ) / (2 : ℕ) = 1 := by norm_num
  rwa [heq] at h2

private abbrev PuiseuxElem := Multiplicative primeReciprocalSubmonoid

private def puiseuxVal (x : PuiseuxElem) : ℚ :=
  ((Multiplicative.toAdd x : primeReciprocalSubmonoid) : ℚ)

private lemma puiseuxVal_nonneg (x : PuiseuxElem) : 0 ≤ puiseuxVal x :=
  primeReciprocalSubmonoid_nonneg (Multiplicative.toAdd x : primeReciprocalSubmonoid).2

@[simp] private lemma puiseuxVal_one : puiseuxVal 1 = 0 := rfl
@[simp] private lemma puiseuxVal_mul (x y : PuiseuxElem) :
    puiseuxVal (x * y) = puiseuxVal x + puiseuxVal y := rfl
@[simp] private lemma puiseuxVal_ofAdd (w : primeReciprocalSubmonoid) :
    puiseuxVal (Multiplicative.ofAdd w) = (w : ℚ) := rfl

private lemma puiseuxVal_injective : Function.Injective puiseuxVal :=
  fun _ _ h => Multiplicative.toAdd.injective (Subtype.ext h)

private lemma primeReciprocalSubmonoid_div_isUnit_iff {u : PuiseuxElem} :
    (Premonoid.div PuiseuxElem).IsUnit u ↔ u = 1 := by
  rw [div_isUnit_iff_of_isDedekindFinite]
  refine ⟨?_, fun h => h ▸ isUnit_one⟩
  rintro ⟨w, rfl⟩
  have h := congrArg puiseuxVal (Units.mul_inv w)
  rw [puiseuxVal_mul, puiseuxVal_one] at h
  have hw1 : 0 ≤ puiseuxVal (w : PuiseuxElem) := puiseuxVal_nonneg _
  have hw2 : 0 ≤ puiseuxVal (w⁻¹ : PuiseuxElemˣ) := puiseuxVal_nonneg _
  exact puiseuxVal_injective (by rw [puiseuxVal_one]; linarith)

private lemma primeReciprocalSubmonoid_div_le_iff {x y : PuiseuxElem} :
    (Premonoid.div PuiseuxElem).le x y ↔
      ∃ w : primeReciprocalSubmonoid, puiseuxVal y = puiseuxVal x + (w : ℚ) := by
  constructor
  · rintro ⟨u, v, huv⟩
    refine ⟨Multiplicative.toAdd u + Multiplicative.toAdd v, ?_⟩
    have h := congrArg puiseuxVal huv; rw [puiseuxVal_mul, puiseuxVal_mul] at h
    change puiseuxVal y = puiseuxVal u + puiseuxVal x + puiseuxVal v at h
    change puiseuxVal y = puiseuxVal x + (puiseuxVal u + puiseuxVal v); linarith
  · rintro ⟨w, hw⟩
    refine ⟨1, Multiplicative.ofAdd w, puiseuxVal_injective ?_⟩
    rw [puiseuxVal_mul, puiseuxVal_mul, puiseuxVal_one, puiseuxVal_ofAdd, zero_add]; exact hw

private def primeChainDown (p : ℕ) (hp : p.Prime) : ℕ → List PuiseuxElem
  | 0 => []
  | k + 1 =>
    Multiplicative.ofAdd ⟨((k + 1 : ℕ) : ℚ) / p,
      primeReciprocalSubmonoid_nat_div_prime_mem hp (k + 1)⟩ :: primeChainDown p hp k

private lemma primeChainDown_length (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (primeChainDown p hp k).length = k := by
  induction k with | zero => rfl | succ k ih => simp [primeChainDown, ih]

private lemma primeChainDown_nonunit (p : ℕ) (hp : p.Prime) (k : ℕ) :
    ∀ z ∈ primeChainDown p hp k, ¬ (Premonoid.div PuiseuxElem).IsUnit z := by
  induction k with
  | zero => intro _ hz; cases hz
  | succ k ih =>
    intro z hz; simp only [primeChainDown, List.mem_cons] at hz
    rcases hz with rfl | hzk
    · rw [primeReciprocalSubmonoid_div_isUnit_iff]; intro h1
      have h0 := congrArg puiseuxVal h1; rw [puiseuxVal_ofAdd, puiseuxVal_one] at h0
      exact ne_of_gt (div_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) (Nat.cast_pos.mpr hp.pos)) h0
    · exact ih z hzk

private lemma primeChainDown_isChain (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (primeChainDown p hp k).IsChain (fun a b => (Premonoid.div PuiseuxElem).lt b a) := by
  induction k with
  | zero => exact List.isChain_nil
  | succ k ih =>
    cases k with
    | zero => exact List.isChain_singleton _
    | succ m =>
      simp only [primeChainDown]
      refine List.isChain_cons_cons.mpr ⟨?_, ih⟩
      rw [Premonoid.lt_iff, primeReciprocalSubmonoid_div_le_iff,
        primeReciprocalSubmonoid_div_le_iff]
      refine ⟨⟨⟨(1 : ℚ) / p, AddSubmonoid.subset_closure ⟨p, hp, rfl⟩⟩, ?_⟩, ?_⟩
      · rw [puiseuxVal_ofAdd, puiseuxVal_ofAdd]; push_cast; ring
      · rintro ⟨w, hw⟩; rw [puiseuxVal_ofAdd, puiseuxVal_ofAdd] at hw
        have hw0 : 0 ≤ (w : ℚ) := primeReciprocalSubmonoid_nonneg w.2
        have hp0 : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
        have hle : (((m + 1 + 1 : ℕ) : ℚ) / p) ≤ (((m + 1 : ℕ) : ℚ) / p) := by linarith
        rw [div_le_div_iff_of_pos_right hp0] at hle
        exact_mod_cast (not_le_of_gt (Nat.lt_succ_self (m + 1)) (by exact_mod_cast hle))

private lemma natPrime_dvd_finset_prod {p₀ : ℕ} (hp₀ : p₀.Prime) {G : Finset ℕ}
    (hdvd : p₀ ∣ ∏ p ∈ G, p) : ∃ p ∈ G, p₀ ∣ p := by
  classical
  induction G using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at hdvd
             exact absurd (Nat.eq_one_of_dvd_one hdvd) hp₀.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp₀.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨p, hps, hp₀p⟩; exact ⟨p, Finset.mem_insert_of_mem hps, hp₀p⟩

private structure PuiseuxRepr (q : ℚ) where
  m : ℕ
  F : Finset ℕ
  r : ℕ → ℕ
  hF : ∀ p ∈ F, p.Prime ∧ 1 ≤ r p ∧ r p < p
  hr : ∀ p ∉ F, r p = 0
  hq : q = (m : ℚ) + ∑ p ∈ F, (r p : ℚ) / p

private lemma puiseuxRepr_unique {q₁ q₂ : ℚ} (hq : q₁ = q₂)
    (R₁ : PuiseuxRepr q₁) (R₂ : PuiseuxRepr q₂) :
    R₁.m = R₂.m ∧ R₁.F = R₂.F ∧ R₁.r = R₂.r := by
  subst hq
  have hr_eq : ∀ p₀ : ℕ, R₁.r p₀ = R₂.r p₀ := by
    intro p₀
    by_cases hp₀ : p₀.Prime
    · let G : Finset ℕ := (R₁.F ∪ R₂.F).erase p₀
      let D : ℕ := ∏ p ∈ G, p
      have hD_ndvd : ¬ p₀ ∣ D := by
        intro hdvd; rcases natPrime_dvd_finset_prod hp₀ hdvd with ⟨p, hpG, hp₀p⟩
        have hp_ne : p ≠ p₀ := (Finset.mem_erase.mp hpG).1
        have hp_prime : p.Prime := (Finset.mem_union.mp (Finset.mem_erase.mp hpG).2).elim
          (fun h => (R₁.hF p h).1) (fun h => (R₂.hF p h).1)
        rcases (Nat.prime_dvd_prime_iff_eq hp₀ hp_prime).mp hp₀p with rfl; exact hp_ne rfl
      have hscale : ∀ (R : PuiseuxRepr q₁), (∀ p ∈ R.F.erase p₀, p ∣ D) →
          ∃ N : ℕ, (D : ℚ) * q₁ = (N : ℚ) + ((R.r p₀ * D : ℕ) : ℚ) / p₀ := by
        intro R hdiv_sum
        have hsum_split : ∑ p ∈ R.F, (R.r p : ℚ) / p =
            (R.r p₀ : ℚ) / p₀ + ∑ p ∈ R.F.erase p₀, (R.r p : ℚ) / p :=
          if hpF : p₀ ∈ R.F then (Finset.add_sum_erase R.F (fun p => (R.r p : ℚ) / p) hpF).symm
          else by rw [R.hr p₀ hpF, Finset.erase_eq_of_notMem hpF]; simp
        refine ⟨R.m * D + ∑ p ∈ R.F.erase p₀, R.r p * (D / p), ?_⟩
        conv_lhs => rw [R.hq]
        rw [hsum_split, mul_add, mul_add]
        have hterm : (D : ℚ) * ((R.r p₀ : ℚ) / p₀) = ((R.r p₀ * D : ℕ) : ℚ) / p₀ := by
          push_cast; ring
        have hrest : (D : ℚ) * ∑ p ∈ R.F.erase p₀, (R.r p : ℚ) / p =
            ((∑ p ∈ R.F.erase p₀, R.r p * (D / p) : ℕ) : ℚ) := by
          rw [Finset.mul_sum, Nat.cast_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr (R.hF p (Finset.mem_of_mem_erase hp)).1.pos
          have hdvd_q : (D : ℚ) = ((D / p : ℕ) : ℚ) * (p : ℚ) := by
            exact_mod_cast (Nat.div_mul_cancel (hdiv_sum p hp)).symm
          rw [hdvd_q, Nat.cast_mul]; field_simp [ne_of_gt hp_pos]
        rw [hterm, hrest]; push_cast; ring
      rcases hscale R₁ (fun p hp => Finset.dvd_prod_of_mem _
        (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hp).1,
          Finset.mem_union_left _ (Finset.mem_erase.mp hp).2⟩)) with ⟨N₁, hN₁⟩
      rcases hscale R₂ (fun p hp => Finset.dvd_prod_of_mem _
        (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hp).1,
          Finset.mem_union_right _ (Finset.mem_erase.mp hp).2⟩)) with ⟨N₂, hN₂⟩
      have hp₀_pos : (0 : ℚ) < p₀ := Nat.cast_pos.mpr hp₀.pos
      have heq_nat : N₁ * p₀ + R₁.r p₀ * D = N₂ * p₀ + R₂.r p₀ * D := by
        have h := congrArg (fun z : ℚ => z * p₀) (hN₁.symm.trans hN₂)
        simp only [add_mul, div_mul_cancel₀ _ (ne_of_gt hp₀_pos)] at h; exact_mod_cast h
      have hb₁ : R₁.r p₀ < p₀ :=
        if hmem : p₀ ∈ R₁.F then (R₁.hF p₀ hmem).2.2 else by rw [R₁.hr p₀ hmem]; exact hp₀.pos
      have hb₂ : R₂.r p₀ < p₀ :=
        if hmem : p₀ ∈ R₂.F then (R₂.hF p₀ hmem).2.2 else by rw [R₂.hr p₀ hmem]; exact hp₀.pos
      have hdvd_diff : ∀ {M₁ M₂ a b : ℕ}, b ≤ a → a < p₀ →
          M₁ * p₀ + a * D = M₂ * p₀ + b * D → a = b := by
        intro M₁ M₂ a b hba ha heq
        have hdvd1 : p₀ ∣ (a - b) * D := ⟨M₂ - M₁, by
          have hsub : (a - b) * D = (M₂ - M₁) * p₀ := by rw [Nat.sub_mul, Nat.sub_mul]; omega
          linarith [Nat.mul_comm p₀ (M₂ - M₁)]⟩
        have hzero : a - b = 0 := Nat.eq_zero_of_dvd_of_lt
          ((hp₀.dvd_mul.mp hdvd1).resolve_right hD_ndvd) (by omega)
        omega
      rcases le_total (R₂.r p₀) (R₁.r p₀) with hle | hle
      · exact hdvd_diff hle hb₁ heq_nat
      · exact (hdvd_diff hle hb₂ heq_nat.symm).symm
    · rw [R₁.hr p₀ (fun h => hp₀ (R₁.hF p₀ h).1), R₂.hr p₀ (fun h => hp₀ (R₂.hF p₀ h).1)]
  have hr_fun : R₁.r = R₂.r := funext hr_eq
  have hF_eq : R₁.F = R₂.F := by
    ext p; refine ⟨fun hp => ?_, fun hp => ?_⟩
    · by_contra hp2; have := (R₁.hF p hp).2.1; have h0 := R₂.hr p hp2; rw [← hr_eq p] at h0; omega
    · by_contra hp1; have := (R₂.hF p hp).2.1; have h0 := R₁.hr p hp1; rw [hr_eq p] at h0; omega
  have hm_eq : R₁.m = R₂.m := by
    have hq := R₁.hq.symm.trans R₂.hq; rw [hF_eq, hr_fun] at hq
    exact_mod_cast add_right_cancel hq
  exact ⟨hm_eq, hF_eq, hr_fun⟩

private def puiseuxReprAdd {q₁ q₂ : ℚ} (R₁ : PuiseuxRepr q₁) (R₂ : PuiseuxRepr q₂) :
    PuiseuxRepr (q₁ + q₂) :=
  let U := R₁.F ∪ R₂.F
  let r : ℕ → ℕ := fun p =>
    if p ≤ R₁.r p + R₂.r p then R₁.r p + R₂.r p - p else R₁.r p + R₂.r p
  let F := U.filter (fun p => r p ≠ 0)
  let m := R₁.m + R₂.m + (U.filter (fun p => p ≤ R₁.r p + R₂.r p)).card
  have hU_prime : ∀ p ∈ U, p.Prime := fun p hp =>
    (Finset.mem_union.mp hp).elim (fun h => (R₁.hF p h).1) (fun h => (R₂.hF p h).1)
  have hsum_bound : ∀ p ∈ U, R₁.r p + R₂.r p < 2 * p := fun p hp => by
    have hb₁ : R₁.r p < p :=
      if h1 : p ∈ R₁.F then (R₁.hF p h1).2.2 else by rw [R₁.hr p h1]; exact (hU_prime p hp).pos
    have hb₂ : R₂.r p < p :=
      if h2 : p ∈ R₂.F then (R₂.hF p h2).2.2 else by rw [R₂.hr p h2]; exact (hU_prime p hp).pos
    omega
  { m := m, F := F, r := r
    hF := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hpU, hrne⟩
      have hb := hsum_bound p hpU
      refine ⟨hU_prime p hpU, Nat.one_le_iff_ne_zero.mpr hrne, ?_⟩
      dsimp [r]; split_ifs with hle <;> omega
    hr := fun p hp => by
      by_cases hpU : p ∈ U
      · by_contra hrne; exact hp (Finset.mem_filter.mpr ⟨hpU, hrne⟩)
      · simp [r, R₁.hr p (fun h => hpU (Finset.mem_union_left _ h)),
          R₂.hr p (fun h => hpU (Finset.mem_union_right _ h))]
    hq := by
      have hs₁ : ∑ p ∈ R₁.F, (R₁.r p : ℚ) / p = ∑ p ∈ U, (R₁.r p : ℚ) / p :=
        Finset.sum_subset Finset.subset_union_left fun p _ hp1 => by simp [R₁.hr p hp1]
      have hs₂ : ∑ p ∈ R₂.F, (R₂.r p : ℚ) / p = ∑ p ∈ U, (R₂.r p : ℚ) / p :=
        Finset.sum_subset Finset.subset_union_right fun p _ hp2 => by simp [R₂.hr p hp2]
      have hsF : ∑ p ∈ F, (r p : ℚ) / p = ∑ p ∈ U, (r p : ℚ) / p :=
        Finset.sum_subset (Finset.filter_subset _ _) fun p hpU hpF => by
          have hr0 : r p = 0 := by by_contra hrne; exact hpF (Finset.mem_filter.mpr ⟨hpU, hrne⟩)
          simp [hr0]
      rw [R₁.hq, R₂.hq, hs₁, hs₂, hsF]
      have hpoint : ∑ p ∈ U, ((R₁.r p : ℚ) / p + (R₂.r p : ℚ) / p) =
          ∑ p ∈ U, ((if p ≤ R₁.r p + R₂.r p then (1 : ℚ) else 0) + (r p : ℚ) / p) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr (hU_prime p hp).pos
        dsimp [r]; split_ifs with hle
        · rw [Nat.cast_sub hle, Nat.cast_add]; field_simp [ne_of_gt hp_pos]; ring
        · rw [Nat.cast_add, zero_add, add_div]
      have hcard : (∑ p ∈ U, if p ≤ R₁.r p + R₂.r p then (1 : ℚ) else 0) =
          ((U.filter (fun p => p ≤ R₁.r p + R₂.r p)).card : ℚ) := by rw [← Finset.sum_filter]; simp
      have hsum_add : ∑ p ∈ U, (R₁.r p : ℚ) / p + ∑ p ∈ U, (R₂.r p : ℚ) / p =
          ∑ p ∈ U, ((R₁.r p : ℚ) / p + (R₂.r p : ℚ) / p) := Finset.sum_add_distrib.symm
      have hsum_split : ∑ p ∈ U, ((if p ≤ R₁.r p + R₂.r p then (1 : ℚ) else 0) + (r p : ℚ) / p) =
          (∑ p ∈ U, if p ≤ R₁.r p + R₂.r p then (1 : ℚ) else 0) + ∑ p ∈ U, (r p : ℚ) / p :=
        Finset.sum_add_distrib
      have hm_cast : (m : ℚ) =
          (R₁.m : ℚ) + (R₂.m : ℚ) + ((U.filter (fun p => p ≤ R₁.r p + R₂.r p)).card : ℚ) := by
        dsimp [m]; push_cast; ring
      linarith }

private lemma primeReciprocalSubmonoid_nonempty_repr {q : ℚ}
    (hq : q ∈ primeReciprocalSubmonoid) : Nonempty (PuiseuxRepr q) := by
  refine AddSubmonoid.closure_induction (fun x hx => ?_) ?_
    (fun _ _ _ _ ⟨R₁⟩ ⟨R₂⟩ => ⟨puiseuxReprAdd R₁ R₂⟩) hq
  · rcases hx with ⟨p, hp, rfl⟩
    exact ⟨{ m := 0, F := {p}, r := fun n => if n = p then 1 else 0
             hF := fun n hn => by
               simp only [Finset.mem_singleton] at hn; subst hn; simp [hp, hp.one_lt]
             hr := fun n hn => by simp only [Finset.mem_singleton] at hn; simp [hn]
             hq := by simp }⟩
  · exact ⟨{ m := 0, F := ∅, r := fun _ => 0
             hF := fun _ h => by simp at h, hr := fun _ _ => rfl, hq := by simp }⟩

/-- Remark 2.3(4): the divisibility premonoid of the Puiseux monoid `⟨1/p | p prime⟩` is
Artinian, yet not strongly Artinian because `ht(1) = ∞`. -/
theorem primeReciprocalSubmonoid_div_isArtinian_and_not_isStronglyArtinian :
    (Premonoid.div (Multiplicative primeReciprocalSubmonoid)).IsArtinian ∧
      ¬ (Premonoid.div (Multiplicative primeReciprocalSubmonoid)).IsStronglyArtinian := by
  let ℋ := Premonoid.div PuiseuxElem
  let oneP : PuiseuxElem := Multiplicative.ofAdd ⟨1, primeReciprocalSubmonoid_one_mem⟩
  have hbound : ∀ n : ℕ, (n : ℕ∞) ≤ ℋ.height oneP := by
    intro n; rcases Nat.exists_infinite_primes (n + 2) with ⟨p, hnp, hp⟩
    have hp2 : 2 ≤ p := by omega
    let l : List PuiseuxElem := oneP :: primeChainDown p hp (p - 1)
    have hnu : ∀ z ∈ l, ¬ ℋ.IsUnit z := by
      intro z hz; simp only [l, List.mem_cons] at hz
      rcases hz with rfl | hzm
      · rw [primeReciprocalSubmonoid_div_isUnit_iff]; intro h1
        have h0 := congrArg puiseuxVal h1
        rw [puiseuxVal_ofAdd, puiseuxVal_one] at h0; norm_num at h0
      · exact primeChainDown_nonunit p hp (p - 1) z hzm
    have hchain : l.IsChain (fun a b => ℋ.lt b a) := by
      rcases (⟨p - 2, by omega⟩ : ∃ m, p - 1 = m + 1) with ⟨m, hm⟩
      have hchain_sub := primeChainDown_isChain p hp (p - 1)
      dsimp [l]; rw [hm] at hchain_sub ⊢; simp only [primeChainDown] at hchain_sub ⊢
      refine List.isChain_cons_cons.mpr ⟨?_, hchain_sub⟩
      rw [Premonoid.lt_iff, primeReciprocalSubmonoid_div_le_iff,
        primeReciprocalSubmonoid_div_le_iff]
      refine ⟨⟨⟨(1 : ℚ) / p, AddSubmonoid.subset_closure ⟨p, hp, rfl⟩⟩, ?_⟩, ?_⟩
      · rw [puiseuxVal_ofAdd, puiseuxVal_ofAdd]
        have hmp : ((m + 1 : ℕ) : ℚ) + 1 = p := by exact_mod_cast (by omega : m + 1 + 1 = p)
        calc (1 : ℚ) = (p : ℚ) / p := (div_self (Nat.cast_ne_zero.mpr hp.ne_zero)).symm
          _ = (((m + 1 : ℕ) : ℚ) + 1) / p := by rw [hmp]
          _ = ((m + 1 : ℕ) : ℚ) / p + (1 : ℚ) / p := add_div _ _ _
      · rintro ⟨w, hw⟩; rw [puiseuxVal_ofAdd, puiseuxVal_ofAdd] at hw
        have hw0 : 0 ≤ (w : ℚ) := primeReciprocalSubmonoid_nonneg w.2
        have hp0 : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
        have hle : (1 : ℚ) ≤ ((m + 1 : ℕ) : ℚ) / p := by linarith
        rw [le_div_iff₀ hp0, one_mul] at hle
        exact_mod_cast (not_le_of_gt (by omega : m + 1 < p) (by exact_mod_cast hle))
    have hlen : l.length = p := by simp only [l, List.length_cons, primeChainDown_length]; omega
    have hle_sup : (l.length : ℕ∞) ≤ ℋ.height oneP := le_sSup ⟨l, rfl, hnu, hchain, rfl⟩
    rw [hlen] at hle_sup; exact le_trans (Nat.cast_le.mpr (by omega : n ≤ p)) hle_sup
  have hheight_top : ℋ.height oneP = ⊤ := by
    by_contra hne; lift ℋ.height oneP to ℕ using hne with m
    exact not_le_of_gt (Nat.cast_lt.mpr (Nat.lt_succ_self m)) (hbound (m + 1))
  refine ⟨?_, fun hSA => ?_⟩
  · classical
    let R (x : PuiseuxElem) : PuiseuxRepr (puiseuxVal x) :=
      Classical.choice (primeReciprocalSubmonoid_nonempty_repr (Multiplicative.toAdd x).2)
    let φ : PuiseuxElem → ℕ × ℕ := fun x => ((R x).m, ∑ p ∈ (R x).F, (R x).r p)
    refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·)) φ) (fun {x y} hxy => ?_)
      (InvImage.wf φ (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf))
    change Prod.Lex (· < ·) (· < ·) (φ x) (φ y)
    rcases primeReciprocalSubmonoid_div_le_iff.mp hxy.1 with ⟨w, hw⟩
    let wP : PuiseuxElem := Multiplicative.ofAdd w
    have hw_ne : w ≠ 0 := fun hw0 => hxy.2
      (primeReciprocalSubmonoid_div_le_iff.mpr ⟨0, by rw [hw, hw0]; simp⟩)
    have huniq := puiseuxRepr_unique hw.symm (puiseuxReprAdd (R x) (R wP)) (R y)
    have hm_eq : (R y).m = (R x).m + (R wP).m +
        (((R x).F ∪ (R wP).F).filter (fun p => p ≤ (R x).r p + (R wP).r p)).card := huniq.1.symm
    by_cases hm_lt : (R x).m < (R y).m
    · exact Prod.Lex.left _ _ hm_lt
    · have hm_same : (R x).m = (R y).m := by omega
      have hcard_zero :
          (((R x).F ∪ (R wP).F).filter (fun p => p ≤ (R x).r p + (R wP).r p)).card = 0 := by omega
      have hno_carry : ∀ p, (if p ≤ (R x).r p + (R wP).r p then
          (R x).r p + (R wP).r p - p else (R x).r p + (R wP).r p) =
          (R x).r p + (R wP).r p := by
        intro p; refine ite_eq_right_iff.mpr fun hp_le => ?_
        by_cases hpU : p ∈ (R x).F ∪ (R wP).F
        · have hpos := Finset.card_pos.mpr
            ⟨p, (Finset.mem_filter (p := fun q => q ≤ (R x).r q + (R wP).r q)).mpr ⟨hpU, hp_le⟩⟩
          omega
        · rw [(R x).hr p (fun h => hpU (Finset.mem_union_left _ h)),
            (R wP).hr p (fun h => hpU (Finset.mem_union_right _ h))] at hp_le ⊢; omega
      have hr_add : ∀ p, (R y).r p = (R x).r p + (R wP).r p := by
        intro p; have h := congrFun huniq.2.2.symm p
        dsimp [puiseuxReprAdd] at h; rw [h, hno_carry p]
      have hF_sub : (R x).F ⊆ (R y).F := by
        intro p hp; rw [huniq.2.1.symm]
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hp, ?_⟩
        dsimp [puiseuxReprAdd]; rw [hno_carry p]; have := (R x).hF p hp; omega
      have hwP_nonempty : (R wP).F.Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hm_w : (R wP).m = 0 := by omega
        exact hw_ne (Subtype.ext (by have := (R wP).hq; simpa [wP, hempty, hm_w] using this))
      rcases hwP_nonempty with ⟨p₀, hp₀⟩
      have hp₀_y : p₀ ∈ (R y).F := by
        rw [huniq.2.1.symm]
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hp₀, ?_⟩
        dsimp [puiseuxReprAdd]; rw [hno_carry p₀]; have := (R wP).hF p₀ hp₀; omega
      have hsum_x : ∑ p ∈ (R x).F, (R x).r p ≤ ∑ p ∈ (R y).F, (R x).r p :=
        Finset.sum_le_sum_of_subset hF_sub
      have hsum_strict : ∑ p ∈ (R y).F, (R x).r p < ∑ p ∈ (R y).F, (R y).r p := by
        refine Finset.sum_lt_sum (fun p _ => by rw [hr_add p]; omega) ⟨p₀, hp₀_y, ?_⟩
        rw [hr_add p₀]; have := (R wP).hF p₀ hp₀; omega
      dsimp [φ]; rw [hm_same]; exact Prod.Lex.right _ (lt_of_le_of_lt hsum_x hsum_strict)
  · have hfin := hSA oneP; rw [hheight_top] at hfin; exact lt_irrefl ⊤ hfin

/-! ### 5. Theorem 2.4: Bounded-Length Quark Factorization in Strongly Artinian Premonoids -/

/-- Theorem 2.4 (`thm: strongly Artinian`): in a strongly Artinian premonoid `ℋ`, if every
non-unit non-quark `x` factors into `k ∈ ⟦2, s⟧` non-units strictly below `x` with total height
at most `ht(x) + k - 2`, then every non-unit `x` factors into at most `(s - 1) ht(x) - (s - 2)`
quarks. -/
theorem strongly_artinian_bounded_quark_factorization {H : Type*} [Monoid H]
    {ℋ : Premonoid H} (hSA : ℋ.IsStronglyArtinian) {s : ℕ} (hs : 2 ≤ s)
    (hstep : ∀ x : H, ¬ ℋ.IsUnit x → ¬ ℋ.IsQuark x →
      ∃ l : List H, l.length ∈ discreteIcc 2 s ∧
        (∀ y ∈ l, ¬ ℋ.IsUnit y ∧ ℋ.lt y x) ∧ l.prod = x ∧
        (l.map fun y => (ℋ.height y).toNat).sum ≤ (ℋ.height x).toNat + l.length - 2)
    {x : H} (hx : ¬ ℋ.IsUnit x) :
    ∃ l : List H, l ≠ [] ∧ (∀ y ∈ l, ℋ.IsQuark y) ∧ l.prod = x ∧
      l.length ≤ (s - 1) * (ℋ.height x).toNat - (s - 2) :=
  hSA.exists_prod_quarks_length_le hs
    (fun z hz hq => by
      rcases hstep z hz hq with ⟨l, hl_icc, hmem, hprod, hsum⟩
      rw [mem_discreteIcc] at hl_icc
      exact ⟨l, Nat.cast_le.mp hl_icc.1, Nat.cast_le.mp hl_icc.2, hmem, hprod, hsum⟩)
    hx

/-! ### 6. Proposition 2.5: Characterization of Factorability via Artinian Premonoids -/

/-- Proposition 2.5 (Cossu–Tringali 2023, Proposition 2.8): for `A, S ⊆ H` with `1 ∉ A ∪ S`,
every element of `S` factors as a nonempty product of elements of `A` if and only if `H` admits
an Artinian premonoid structure `ℋ` for which every element of `S` is a non-unit and every
`ℋ`-irreducible lies in `A`. -/
theorem subset_closure_iff_exists_artinian_premonoid {H : Type*} [Monoid H]
    {A S : Set H} (h1 : (1 : H) ∉ A ∪ S) :
    (∀ x ∈ S, ∃ l : List H, l ≠ [] ∧ (∀ y ∈ l, y ∈ A) ∧ l.prod = x) ↔
      ∃ ℋ : Premonoid H, ℋ.IsArtinian ∧ (∀ x ∈ S, ¬ ℋ.IsUnit x) ∧
        (∀ x : H, ℋ.IsIrreducible x → x ∈ A) :=
  Premonoid.exists_isArtinian_iff_subset_closure h1

end Papers.arxiv_2312_08145
