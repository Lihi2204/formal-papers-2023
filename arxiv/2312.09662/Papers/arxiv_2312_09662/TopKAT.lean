module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Verscht, Benjamin Kaminski,
   "Hoare-Like Triples and Kleene Algebras with Top and Tests: Towards a Holistic Perspective on
   Hoare Logic, Incorrectness Logic, and Beyond", arXiv:2312.09662,
   https://arxiv.org/abs/2312.09662. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.BoundedOrder.Basic
public import Papers.arxiv_2312_09662.Triples

import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Logic.Relation

/-!
# Kleene Algebras with Top and Tests (`KAT` / `TopKAT`) and Triple Equations

This module formalizes Kleene algebras with tests (`KAT`, Kozen 1997), Kleene algebras with top
and tests (`TopKAT`, Zhang–de Amorim–Gaboardi 2022), their concrete relational model `RelTopKAT α`,
and all TopKAT characterizations of triple exegeses from Verscht and Kaminski (`arXiv:2312.09662`,
Sections 4 and 5, `main.tex:356-450`).

## Main definitions

* `KAT K B`: abstract Kleene algebra with tests extending Mathlib's `KleeneAlgebra K` and
  `BooleanAlgebra B`.
* `TopKAT K B`: abstract Kleene algebra with top and tests extending `KAT K B` and `OrderTop K`.
* `RelTopKAT α`: relational TopKAT carrier wrapping `SetRel α α` with union as `+`, relational
  composition as `*`, reflexive-transitive closure as `∗`, the universal relation as `⊤`, and
  sub-identity test filters `RelTopKAT.test b`.

## Main results

* `RelTopKAT.instKleeneAlgebra`, `RelTopKAT.instTopKAT`: full `KleeneAlgebra` and `TopKAT`
  instances on `RelTopKAT α`.
* `top_bpc_eq_top_bp_iff_partialCorrectness` (`main.tex:375, 421`):
  `⊤ * test b * p * test c = ⊤ * test b * p ↔ PartialCorrectness b p.toRel c`.
* `top_bpc_eq_top_c_iff_incorrectness` (`main.tex:381, 423`):
  `⊤ * test b * p * test c = ⊤ * test c ↔ Incorrectness b p.toRel c`.
* `bpc_top_eq_b_top_iff_angelicTotalCorrectness` (boxed novel theorem, `main.tex:399-410, 419`):
  `test b * p * test c * ⊤ = test b * ⊤ ↔ AngelicTotalCorrectness b p.toRel c`.
* `bpc_top_eq_pc_top_iff_partialIncorrectness` (`main.tex:428`):
  `test b * p * test c * ⊤ = p * test c * ⊤ ↔ PartialIncorrectness b p.toRel c`.
* `compl_b_p_compl_c_top_eq_compl_b_top_iff_exegesisV` and
  `top_compl_b_p_compl_c_eq_top_compl_c_iff_exegesisVI` (`main.tex:427`): TopKAT encodings of
  Exegeses V and VI via contrapositives.
* `top_bpc_eq_top_pc_iff_angelicPartialIncorrectness` and
  `bpc_top_eq_bp_top_iff_angelicPartialCorrectness` (`main.tex:429-430`), together with
  counterexamples `exists_top_bpc_eq_top_pc_not_angelicPartialCorrectness` and
  `exists_bpc_top_eq_bp_top_not_incorrectness` resolving the swapped "respectively" pairing in
  `main.tex:429-430`.
* `bpc_ne_zero_iff_awp_inter_nonempty` (`main.tex:446-448`):
  `test b * p * test c ≠ 0 ↔ (awp p.toRel c ∩ b).Nonempty`.
-/

public section

namespace Papers.arxiv_2312_09662

open Set
open scoped Computability SetRel

universe u v

section AbstractTopKAT

/-- A Kleene algebra with tests (`KAT`, Kozen 1997, `main.tex:358-367`): a `KleeneAlgebra K`
together with an injective embedding `test : B → K` of a `BooleanAlgebra B` mapping `⊥ ↦ 0`,
`⊤ ↦ 1`, `⊔ ↦ +`, and `⊓ ↦ *`. -/
class KAT (K : Type u) (B : Type v) [KleeneAlgebra K] [BooleanAlgebra B] where
  /-- Embedding of Boolean tests into the Kleene algebra. -/
  test : B → K
  /-- The test embedding is injective. -/
  test_injective : Function.Injective test
  /-- Bottom test embeds as `0`. -/
  test_bot : test ⊥ = 0
  /-- Top test embeds as `1`. -/
  test_top : test ⊤ = 1
  /-- Test disjunction embeds as Kleene addition. -/
  test_sup (b c : B) : test (b ⊔ c) = test b + test c
  /-- Test conjunction embeds as Kleene multiplication. -/
  test_inf (b c : B) : test (b ⊓ c) = test b * test c

/-- A Kleene algebra with top and tests (`TopKAT`, Zhang–de Amorim–Gaboardi 2022,
`main.tex:368-369`): a `KAT K B` whose underlying Kleene algebra has a greatest element `⊤`. -/
class TopKAT (K : Type u) (B : Type v) [KleeneAlgebra K] [BooleanAlgebra B] [OrderTop K]
    extends KAT K B

section KATLaws

variable {K : Type u} {B : Type v} [KleeneAlgebra K] [BooleanAlgebra B] [KAT K B]

/-- Every test lies below `1`. -/
theorem KAT.test_le_one (b : B) : KAT.test (K := K) b ≤ 1 := by
  rw [← KAT.test_top (K := K) (B := B), ← add_eq_right_iff_le, ← KAT.test_sup, sup_top_eq]

/-- Test embedding is monotone. -/
theorem KAT.test_mono : Monotone (KAT.test (K := K) (B := B)) := by
  intro b c hbc
  rw [← add_eq_right_iff_le, ← KAT.test_sup, sup_eq_right.mpr hbc]

/-- Test multiplication is commutative. -/
theorem KAT.test_mul_comm (b c : B) :
    KAT.test (K := K) b * KAT.test c = KAT.test c * KAT.test b := by
  rw [← KAT.test_inf, inf_comm, KAT.test_inf]

/-- Test multiplication is idempotent. -/
@[simp]
theorem KAT.test_mul_self (b : B) :
    KAT.test (K := K) b * KAT.test b = KAT.test b := by
  rw [← KAT.test_inf, inf_idem]

/-- A test times its complement is `0`. -/
@[simp]
theorem KAT.test_mul_compl (b : B) :
    KAT.test (K := K) b * KAT.test bᶜ = 0 := by
  rw [← KAT.test_inf, inf_compl_eq_bot, KAT.test_bot]

/-- A test's complement times the test is `0`. -/
@[simp]
theorem KAT.compl_mul_test (b : B) :
    KAT.test (K := K) bᶜ * KAT.test b = 0 := by
  rw [KAT.test_mul_comm, KAT.test_mul_compl]

/-- A test plus its complement is `1`. -/
@[simp]
theorem KAT.test_add_compl (b : B) :
    KAT.test (K := K) b + KAT.test bᶜ = 1 := by
  rw [← KAT.test_sup, sup_compl_eq_top, KAT.test_top]

/-- A test's complement plus the test is `1`. -/
@[simp]
theorem KAT.compl_add_test (b : B) :
    KAT.test (K := K) bᶜ + KAT.test b = 1 := by
  rw [add_comm, KAT.test_add_compl]

/-- Left-filtering by a test decreases an element. -/
theorem KAT.test_mul_le (b : B) (p : K) : KAT.test b * p ≤ p := by
  calc
    KAT.test b * p ≤ 1 * p := mul_left_mono (KAT.test_le_one b)
    _ = p := one_mul p

/-- Right-filtering by a test decreases an element. -/
theorem KAT.mul_test_le (p : K) (c : B) : p * KAT.test c ≤ p := by
  calc
    p * KAT.test c ≤ p * 1 := mul_right_mono (KAT.test_le_one c)
    _ = p := mul_one p

/-- Abstract KAT equivalence for partial correctness (Kozen 1997):
`b * p * cᶜ = 0 ↔ b * p * c = b * p`. -/
theorem KAT.mul_compl_eq_zero_iff (b c : B) (p : K) :
    KAT.test b * p * KAT.test cᶜ = 0 ↔ KAT.test b * p * KAT.test c = KAT.test b * p := by
  constructor
  · intro h
    calc
      KAT.test b * p * KAT.test c
          = KAT.test b * p * KAT.test c + 0 := (add_zero _).symm
      _ = KAT.test b * p * KAT.test c + KAT.test b * p * KAT.test cᶜ := by rw [h]
      _ = KAT.test b * p * (KAT.test c + KAT.test cᶜ) := (mul_add _ _ _).symm
      _ = KAT.test b * p * 1 := by rw [KAT.test_add_compl]
      _ = KAT.test b * p := mul_one _
  · intro h
    calc
      KAT.test b * p * KAT.test cᶜ
          = KAT.test b * p * KAT.test c * KAT.test cᶜ := by rw [h]
      _ = KAT.test b * p * (KAT.test c * KAT.test cᶜ) := mul_assoc _ _ _
      _ = KAT.test b * p * 0 := by rw [KAT.test_mul_compl]
      _ = 0 := mul_zero _

/-- Dual abstract KAT equivalence for partial incorrectness:
`bᶜ * p * c = 0 ↔ b * p * c = p * c`. -/
theorem KAT.compl_mul_eq_zero_iff (b c : B) (p : K) :
    KAT.test bᶜ * p * KAT.test c = 0 ↔ KAT.test b * p * KAT.test c = p * KAT.test c := by
  constructor
  · intro h
    calc
      KAT.test b * p * KAT.test c
          = KAT.test b * p * KAT.test c + 0 := (add_zero _).symm
      _ = KAT.test b * p * KAT.test c + KAT.test bᶜ * p * KAT.test c := by rw [h]
      _ = (KAT.test b + KAT.test bᶜ) * (p * KAT.test c) := by
            rw [add_mul, mul_assoc, mul_assoc]
      _ = 1 * (p * KAT.test c) := by rw [KAT.test_add_compl]
      _ = p * KAT.test c := one_mul _
  · intro h
    calc
      KAT.test bᶜ * p * KAT.test c
          = KAT.test bᶜ * (p * KAT.test c) := mul_assoc _ _ _
      _ = KAT.test bᶜ * (KAT.test b * p * KAT.test c) := by rw [h]
      _ = (KAT.test bᶜ * KAT.test b) * (p * KAT.test c) := by simp only [mul_assoc]
      _ = 0 * (p * KAT.test c) := by rw [KAT.compl_mul_test]
      _ = 0 := zero_mul _

end KATLaws

section TopKATLaws

variable {K : Type u} {B : Type v} [KleeneAlgebra K] [BooleanAlgebra B] [OrderTop K] [TopKAT K B]

/-- In any `TopKAT`, `⊤ * ⊤ = ⊤`. -/
@[simp]
theorem TopKAT.top_mul_top : (⊤ : K) * ⊤ = ⊤ :=
  le_antisymm le_top <| by
    calc
      (⊤ : K) = ⊤ * 1 := (mul_one _).symm
      _ ≤ ⊤ * ⊤ := mul_right_mono le_top

/-- In any `TopKAT`, `⊤∗ = ⊤`. -/
@[simp]
theorem TopKAT.kstar_top : (⊤ : K)∗ = ⊤ :=
  le_antisymm le_top le_kstar

end TopKATLaws

end AbstractTopKAT

section RelationalTopKAT

/-- Concrete relational TopKAT carrier (`main.tex:360-373`) wrapping `SetRel α α`. -/
@[ext]
structure RelTopKAT (α : Type u) where
  /-- Underlying binary relation on states `α`. -/
  toRel : SetRel α α

namespace RelTopKAT

variable {α : Type u}

/-- Test filter relation `{(s, s') | s = s' ∧ s ∈ b}` (`main.tex:363-364`). -/
def test (b : Set α) : RelTopKAT α :=
  ⟨{(s, s') | s = s' ∧ s ∈ b}⟩

instance instKleeneAlgebra : KleeneAlgebra (RelTopKAT α) where
  zero := ⟨∅⟩
  one := ⟨SetRel.id⟩
  add p q := ⟨p.toRel ∪ q.toRel⟩
  mul p q := ⟨p.toRel ○ q.toRel⟩
  sup p q := ⟨p.toRel ∪ q.toRel⟩
  bot := ⟨∅⟩
  le p q := p.toRel ⊆ q.toRel
  lt p q := p.toRel ⊂ q.toRel
  kstar p := ⟨{(a, b) | Relation.ReflTransGen (fun x y ↦ x ~[p.toRel] y) a b}⟩
  add_assoc p q r := RelTopKAT.ext (union_assoc _ _ _)
  zero_add p := RelTopKAT.ext (empty_union _)
  add_zero p := RelTopKAT.ext (union_empty _)
  add_comm p q := RelTopKAT.ext (union_comm _ _)
  nsmul n p := if n = 0 then ⟨∅⟩ else p
  nsmul_zero _ := rfl
  nsmul_succ n p := by
    cases n with
    | zero => exact RelTopKAT.ext (empty_union _).symm
    | succ _ => exact RelTopKAT.ext (union_self _).symm
  mul_assoc p q r := RelTopKAT.ext (SetRel.comp_assoc _ _ _)
  zero_mul p := RelTopKAT.ext (SetRel.empty_comp _)
  mul_zero p := RelTopKAT.ext (SetRel.comp_empty _)
  one_mul p := RelTopKAT.ext (SetRel.id_comp _)
  mul_one p := RelTopKAT.ext (SetRel.comp_id _)
  left_distrib p q r := by
    ext ⟨a, c⟩
    change (a, c) ∈ p.toRel ○ (q.toRel ∪ r.toRel) ↔
      (a, c) ∈ (p.toRel ○ q.toRel) ∪ (p.toRel ○ r.toRel)
    simp only [SetRel.mem_comp, mem_union]
    constructor
    · rintro ⟨b, hab, hbc | hbc⟩
      · exact Or.inl ⟨b, hab, hbc⟩
      · exact Or.inr ⟨b, hab, hbc⟩
    · rintro (⟨b, hab, hbc⟩ | ⟨b, hab, hbc⟩)
      · exact ⟨b, hab, Or.inl hbc⟩
      · exact ⟨b, hab, Or.inr hbc⟩
  right_distrib p q r := by
    ext ⟨a, c⟩
    change (a, c) ∈ (p.toRel ∪ q.toRel) ○ r.toRel ↔
      (a, c) ∈ (p.toRel ○ r.toRel) ∪ (q.toRel ○ r.toRel)
    simp only [SetRel.mem_comp, mem_union]
    constructor
    · rintro ⟨b, hab | hab, hbc⟩
      · exact Or.inl ⟨b, hab, hbc⟩
      · exact Or.inr ⟨b, hab, hbc⟩
    · rintro (⟨b, hab, hbc⟩ | ⟨b, hab, hbc⟩)
      · exact ⟨b, Or.inl hab, hbc⟩
      · exact ⟨b, Or.inr hab, hbc⟩
  npow n p := Nat.rec ⟨SetRel.id⟩ (fun _ acc ↦ ⟨acc.toRel ○ p.toRel⟩) n
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  natCast n := if n = 0 then ⟨∅⟩ else ⟨SetRel.id⟩
  natCast_zero := rfl
  natCast_succ n := by
    cases n with
    | zero => exact RelTopKAT.ext (empty_union _).symm
    | succ _ => exact RelTopKAT.ext (union_self _).symm
  le_refl _ := Subset.rfl
  le_trans _ _ _ := Subset.trans
  lt_iff_le_not_ge _ _ := ssubset_iff_subset_ne.trans <| by
    constructor
    · rintro ⟨h, hne⟩
      exact ⟨h, fun h' ↦ hne (Subset.antisymm h h')⟩
    · rintro ⟨h, hne⟩
      exact ⟨h, fun heq ↦ hne heq.symm.subset⟩
  le_antisymm _ _ h₁ h₂ := RelTopKAT.ext (Subset.antisymm h₁ h₂)
  le_sup_left _ _ := subset_union_left
  le_sup_right _ _ := subset_union_right
  sup_le _ _ _ := union_subset
  bot_le _ := empty_subset _
  add_eq_sup _ _ := rfl
  one_le_kstar _ := by
    rintro ⟨a, b⟩ hab
    cases hab
    exact Relation.ReflTransGen.refl
  mul_kstar_le_kstar _ := by
    rintro ⟨a, c⟩ ⟨b, hab, hbc⟩
    exact Relation.ReflTransGen.head hab hbc
  kstar_mul_le_kstar _ := by
    rintro ⟨a, c⟩ ⟨b, hab, hbc⟩
    exact Relation.ReflTransGen.tail hab hbc
  mul_kstar_le_self p q hqp := by
    rintro ⟨a, c⟩ ⟨b, hab, hbc⟩
    induction hbc with
    | refl => exact hab
    | tail _ hstep ih => exact hqp ⟨_, ih, hstep⟩
  kstar_mul_le_self p q hpq := by
    rintro ⟨a, c⟩ ⟨b, hab, hbc⟩
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => exact hbc
    | head hstep _ ih => exact hpq ⟨_, hstep, ih⟩

instance instOrderTop : OrderTop (RelTopKAT α) where
  top := ⟨univ⟩
  le_top _ := subset_univ _

/-- Underlying relation of `0` is `∅`. -/
@[simp]
theorem toRel_zero : (0 : RelTopKAT α).toRel = ∅ := by rfl

/-- Underlying relation of `1` is `SetRel.id`. -/
@[simp]
theorem toRel_one : (1 : RelTopKAT α).toRel = SetRel.id := by rfl

/-- Underlying relation of `⊤` is `univ`. -/
@[simp]
theorem toRel_top : (⊤ : RelTopKAT α).toRel = univ := by rfl

/-- Underlying relation of `⊥` is `∅`. -/
@[simp]
theorem toRel_bot : (⊥ : RelTopKAT α).toRel = ∅ := by rfl

/-- Underlying relation of `p + q` is `p.toRel ∪ q.toRel`. -/
@[simp]
theorem toRel_add (p q : RelTopKAT α) : (p + q).toRel = p.toRel ∪ q.toRel := by rfl

/-- Underlying relation of `p * q` is `p.toRel ○ q.toRel`. -/
@[simp]
theorem toRel_mul (p q : RelTopKAT α) : (p * q).toRel = p.toRel ○ q.toRel := by rfl

/-- Underlying relation of `p ⊔ q` is `p.toRel ∪ q.toRel`. -/
@[simp]
theorem toRel_sup (p q : RelTopKAT α) : (p ⊔ q).toRel = p.toRel ∪ q.toRel := by rfl

/-- Order characterization on `RelTopKAT α`. -/
theorem le_iff (p q : RelTopKAT α) : p ≤ q ↔ p.toRel ⊆ q.toRel := Iff.rfl

/-- Membership characterization for `test b`. -/
@[simp]
theorem mem_toRel_test {b : Set α} {s s' : α} :
    s ~[(test b).toRel] s' ↔ s = s' ∧ s ∈ b := by rfl

/-- Membership characterization for `p∗`. -/
theorem mem_toRel_kstar {p : RelTopKAT α} {a b : α} :
    a ~[p∗.toRel] b ↔ Relation.ReflTransGen (fun x y ↦ x ~[p.toRel] y) a b :=
  Iff.rfl

instance instKAT : KAT (RelTopKAT α) (Set α) where
  test := RelTopKAT.test
  test_injective b c h := by
    ext s
    have hmem : (s, s) ∈ (test b).toRel ↔ (s, s) ∈ (test c).toRel := by rw [h]
    simpa only [mem_toRel_test, true_and] using hmem
  test_bot := by
    ext ⟨a, b⟩
    simp only [mem_toRel_test, bot_eq_empty, mem_empty_iff_false, and_false, toRel_zero]
  test_top := by
    ext ⟨a, b⟩
    simp only [mem_toRel_test, top_eq_univ, mem_univ, and_true, toRel_one, SetRel.mem_id]
  test_sup b c := by
    ext ⟨a, a'⟩
    simp only [toRel_add, mem_union, mem_toRel_test, and_or_left]
  test_inf b c := by
    ext ⟨a, a'⟩
    simp only [toRel_mul, SetRel.mem_comp, mem_toRel_test, mem_inter_iff]
    constructor
    · rintro ⟨rfl, hb, hc⟩
      exact ⟨a, ⟨rfl, hb⟩, ⟨rfl, hc⟩⟩
    · rintro ⟨x, ⟨rfl, hb⟩, ⟨rfl, hc⟩⟩
      exact ⟨rfl, hb, hc⟩

instance instTopKAT : TopKAT (RelTopKAT α) (Set α) where

/-- `KAT.test` on `RelTopKAT α` agrees with `RelTopKAT.test`. -/
@[simp]
theorem kat_test_eq (b : Set α) : KAT.test (K := RelTopKAT α) b = RelTopKAT.test b := by rfl

/-- Membership in `test b * p * test c` (`main.tex:371-372`). -/
theorem mem_toRel_test_mul_test {b c : Set α} {p : RelTopKAT α} {s s' : α} :
    s ~[(test b * p * test c).toRel] s' ↔ s ∈ b ∧ s ~[p.toRel] s' ∧ s' ∈ c := by
  simp only [toRel_mul, SetRel.mem_comp, mem_toRel_test]
  constructor
  · rintro ⟨y, ⟨x, ⟨rfl, hsb⟩, hxy⟩, rfl, hyc⟩
    exact ⟨hsb, hxy, hyc⟩
  · rintro ⟨hsb, hss', hs'c⟩
    exact ⟨s', ⟨s, ⟨rfl, hsb⟩, hss'⟩, rfl, hs'c⟩

/-- Membership in `test b * p`. -/
theorem mem_toRel_test_mul {b : Set α} {p : RelTopKAT α} {s s' : α} :
    s ~[(test b * p).toRel] s' ↔ s ∈ b ∧ s ~[p.toRel] s' := by
  simp only [toRel_mul, SetRel.mem_comp, mem_toRel_test]
  constructor
  · rintro ⟨x, ⟨rfl, hsb⟩, hxs'⟩
    exact ⟨hsb, hxs'⟩
  · rintro ⟨hsb, hss'⟩
    exact ⟨s, ⟨rfl, hsb⟩, hss'⟩

/-- Membership in `p * test c`. -/
theorem mem_toRel_mul_test {c : Set α} {p : RelTopKAT α} {s s' : α} :
    s ~[(p * test c).toRel] s' ↔ s ~[p.toRel] s' ∧ s' ∈ c := by
  simp only [toRel_mul, SetRel.mem_comp, mem_toRel_test]
  constructor
  · rintro ⟨x, hsx, rfl, hxc⟩
    exact ⟨hsx, hxc⟩
  · rintro ⟨hss', hs'c⟩
    exact ⟨s', hss', rfl, hs'c⟩

/-- Postpending `⊤` compares domains (`main.tex:396, 405`). Holds unconditionally, even on an
empty state space. -/
theorem mul_top_eq_iff_dom_eq (p q : RelTopKAT α) :
    p * ⊤ = q * ⊤ ↔ p.toRel.dom = q.toRel.dom := by
  constructor
  · intro h
    ext s
    have hmem : (s, s) ∈ (p * ⊤).toRel ↔ (s, s) ∈ (q * ⊤).toRel := by rw [h]
    simpa only [toRel_mul, toRel_top, SetRel.comp_univ, mem_ofPred_eq] using hmem
  · intro h
    ext ⟨s, s'⟩
    simp only [toRel_mul, toRel_top, SetRel.comp_univ, mem_ofPred_eq, h]

/-- Prepending `⊤` compares codomains (`main.tex:376`). Holds unconditionally, even on an empty
state space. -/
theorem top_mul_eq_iff_cod_eq (p q : RelTopKAT α) :
    ⊤ * p = ⊤ * q ↔ p.toRel.cod = q.toRel.cod := by
  constructor
  · intro h
    ext s'
    have hmem : (s', s') ∈ (⊤ * p).toRel ↔ (s', s') ∈ (⊤ * q).toRel := by rw [h]
    simpa only [toRel_mul, toRel_top, SetRel.univ_comp, mem_ofPred_eq] using hmem
  · intro h
    ext ⟨s, s'⟩
    simp only [toRel_mul, toRel_top, SetRel.univ_comp, mem_ofPred_eq, h]

/-- Domain of `test b` is `b`. -/
@[simp]
theorem dom_test (b : Set α) : (test b).toRel.dom = b := by
  ext s
  simp only [SetRel.mem_dom, mem_toRel_test]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨s, rfl, h⟩⟩

/-- Codomain of `test c` is `c`. -/
@[simp]
theorem cod_test (c : Set α) : (test c).toRel.cod = c := by
  ext s'
  simp only [SetRel.mem_cod, mem_toRel_test]
  exact ⟨fun ⟨_, rfl, h⟩ ↦ h, fun h ↦ ⟨s', rfl, h⟩⟩

/-- Domain of `test b * p * test c` is `b ∩ awp p.toRel c`. -/
theorem dom_test_mul_test (b c : Set α) (p : RelTopKAT α) :
    (test b * p * test c).toRel.dom = b ∩ awp p.toRel c := by
  ext s
  simp only [SetRel.mem_dom, mem_toRel_test_mul_test, mem_inter_iff, mem_awp]
  constructor
  · rintro ⟨s', hsb, hss', hs'c⟩
    exact ⟨hsb, s', hs'c, hss'⟩
  · rintro ⟨hsb, s', hs'c, hss'⟩
    exact ⟨s', hsb, hss', hs'c⟩

/-- Codomain of `test b * p * test c` is `c ∩ asp p.toRel b`. -/
theorem cod_test_mul_test (b c : Set α) (p : RelTopKAT α) :
    (test b * p * test c).toRel.cod = c ∩ asp p.toRel b := by
  ext s'
  simp only [SetRel.mem_cod, mem_toRel_test_mul_test, mem_inter_iff, mem_asp]
  constructor
  · rintro ⟨s, hsb, hss', hs'c⟩
    exact ⟨hs'c, s, hsb, hss'⟩
  · rintro ⟨hs'c, s, hsb, hss'⟩
    exact ⟨s, hsb, hss', hs'c⟩

/-- Domain of `test b * p` is `b ∩ p.toRel.dom`. -/
theorem dom_test_mul (b : Set α) (p : RelTopKAT α) :
    (test b * p).toRel.dom = b ∩ p.toRel.dom := by
  ext s
  simp only [SetRel.mem_dom, mem_toRel_test_mul, mem_inter_iff]
  exact ⟨fun ⟨s', hsb, hss'⟩ ↦ ⟨hsb, s', hss'⟩, fun ⟨hsb, s', hss'⟩ ↦ ⟨s', hsb, hss'⟩⟩

/-- Codomain of `test b * p` is `asp p.toRel b`. -/
theorem cod_test_mul (b : Set α) (p : RelTopKAT α) :
    (test b * p).toRel.cod = asp p.toRel b := by
  ext s'
  simp only [SetRel.mem_cod, mem_toRel_test_mul, mem_asp]

/-- Domain of `p * test c` is `awp p.toRel c`. -/
theorem dom_mul_test (c : Set α) (p : RelTopKAT α) :
    (p * test c).toRel.dom = awp p.toRel c := by
  ext s
  simp only [SetRel.mem_dom, mem_toRel_mul_test, mem_awp]
  exact ⟨fun ⟨s', hss', hs'c⟩ ↦ ⟨s', hs'c, hss'⟩, fun ⟨s', hs'c, hss'⟩ ↦ ⟨s', hss', hs'c⟩⟩

/-- Codomain of `p * test c` is `c ∩ p.toRel.cod`. -/
theorem cod_mul_test (c : Set α) (p : RelTopKAT α) :
    (p * test c).toRel.cod = c ∩ p.toRel.cod := by
  ext s'
  simp only [SetRel.mem_cod, mem_toRel_mul_test, mem_inter_iff]
  exact ⟨fun ⟨s, hss', hs'c⟩ ↦ ⟨hs'c, s, hss'⟩, fun ⟨hs'c, s, hss'⟩ ↦ ⟨s, hss', hs'c⟩⟩

end RelTopKAT

end RelationalTopKAT

section TopKATCharacterizations

variable {α : Type u} (b c : Set α) (p : RelTopKAT α)

open RelTopKAT

/-- Partial correctness in TopKAT (`main.tex:375, 421`):
`⊤ * test b * p * test c = ⊤ * test b * p ↔ PartialCorrectness b p.toRel c`. -/
theorem top_bpc_eq_top_bp_iff_partialCorrectness :
    ⊤ * test b * p * test c = ⊤ * test b * p ↔ PartialCorrectness b p.toRel c := by
  have hassoc1 : ⊤ * test b * p * test c = ⊤ * (test b * p * test c) := by
    simp only [mul_assoc]
  have hassoc2 : ⊤ * test b * p = ⊤ * (test b * p) := by
    simp only [mul_assoc]
  rw [hassoc1, hassoc2, top_mul_eq_iff_cod_eq, cod_test_mul_test, cod_test_mul,
    inter_comm, inter_eq_left, partialCorrectness_iff_asp_subset]

/-- Partial correctness in plain KAT (`test b * p * test c = test b * p`). -/
theorem bpc_eq_bp_iff_partialCorrectness :
    test b * p * test c = test b * p ↔ PartialCorrectness b p.toRel c := by
  constructor
  · intro h
    rw [← top_bpc_eq_top_bp_iff_partialCorrectness]
    calc
      ⊤ * test b * p * test c = ⊤ * (test b * p * test c) := by simp only [mul_assoc]
      _ = ⊤ * (test b * p) := by rw [h]
      _ = ⊤ * test b * p := by simp only [mul_assoc]
  · intro h
    rw [partialCorrectness_iff_subset_dwlp] at h
    ext ⟨s, s'⟩
    simp only [mem_toRel_test_mul_test, mem_toRel_test_mul]
    exact ⟨fun ⟨hsb, hss', _⟩ ↦ ⟨hsb, hss'⟩,
      fun ⟨hsb, hss'⟩ ↦ ⟨hsb, hss', mem_dwlp.mp (h hsb) hss'⟩⟩

/-- Partial correctness in plain KAT (`test b * p * test cᶜ = 0`). -/
theorem bp_compl_c_eq_zero_iff_partialCorrectness :
    test b * p * test cᶜ = 0 ↔ PartialCorrectness b p.toRel c := by
  simpa only [kat_test_eq] using
    (KAT.mul_compl_eq_zero_iff (K := RelTopKAT α) b c p).trans
      (bpc_eq_bp_iff_partialCorrectness b c p)

/-- Incorrectness in TopKAT (`main.tex:381, 423`, citing Zhang–de Amorim–Gaboardi 2022):
`⊤ * test b * p * test c = ⊤ * test c ↔ Incorrectness b p.toRel c`. -/
theorem top_bpc_eq_top_c_iff_incorrectness :
    ⊤ * test b * p * test c = ⊤ * test c ↔ Incorrectness b p.toRel c := by
  have hassoc : ⊤ * test b * p * test c = ⊤ * (test b * p * test c) := by
    simp only [mul_assoc]
  rw [hassoc, top_mul_eq_iff_cod_eq, cod_test_mul_test, cod_test, inter_eq_left,
    incorrectness_iff_subset_asp]

/-- Novel boxed theorem (`main.tex:399-410, 419`): angelic total correctness in TopKAT is
characterized by `test b * p * test c * ⊤ = test b * ⊤`. -/
theorem bpc_top_eq_b_top_iff_angelicTotalCorrectness :
    test b * p * test c * ⊤ = test b * ⊤ ↔ AngelicTotalCorrectness b p.toRel c := by
  rw [mul_top_eq_iff_dom_eq, dom_test_mul_test, dom_test, inter_eq_left,
    angelicTotalCorrectness_iff_subset_awp]

/-- Partial incorrectness in TopKAT (`main.tex:428`):
`test b * p * test c * ⊤ = p * test c * ⊤ ↔ PartialIncorrectness b p.toRel c`. -/
theorem bpc_top_eq_pc_top_iff_partialIncorrectness :
    test b * p * test c * ⊤ = p * test c * ⊤ ↔ PartialIncorrectness b p.toRel c := by
  rw [mul_top_eq_iff_dom_eq, dom_test_mul_test, dom_mul_test, inter_comm, inter_eq_left,
    partialIncorrectness_iff_awp_subset]

/-- Partial incorrectness via contrapositive of partial correctness (`main.tex:427`):
`⊤ * test bᶜ * p * test cᶜ = ⊤ * test bᶜ * p ↔ PartialIncorrectness b p.toRel c`. -/
theorem top_compl_b_p_compl_c_eq_top_compl_b_p_iff_partialIncorrectness :
    ⊤ * test bᶜ * p * test cᶜ = ⊤ * test bᶜ * p ↔ PartialIncorrectness b p.toRel c := by
  rw [top_bpc_eq_top_bp_iff_partialCorrectness, partialCorrectness_iff_partialIncorrectness_compl,
    compl_compl, compl_compl]

/-- Partial incorrectness in plain KAT (`test b * p * test c = p * test c`). -/
theorem bpc_eq_pc_iff_partialIncorrectness :
    test b * p * test c = p * test c ↔ PartialIncorrectness b p.toRel c := by
  constructor
  · intro h
    rw [← bpc_top_eq_pc_top_iff_partialIncorrectness, h]
  · intro h
    rw [partialIncorrectness_iff_subset_dslp] at h
    ext ⟨s, s'⟩
    rw [mem_toRel_test_mul_test, mem_toRel_mul_test]
    exact ⟨fun ⟨_, hss', hs'c⟩ ↦ ⟨hss', hs'c⟩,
      fun ⟨hss', hs'c⟩ ↦ ⟨mem_dslp.mp (h hs'c) hss', hss', hs'c⟩⟩

/-- Partial incorrectness in plain KAT (`test bᶜ * p * test c = 0`). -/
theorem compl_b_pc_eq_zero_iff_partialIncorrectness :
    test bᶜ * p * test c = 0 ↔ PartialIncorrectness b p.toRel c := by
  simpa only [kat_test_eq] using
    (KAT.compl_mul_eq_zero_iff (K := RelTopKAT α) b c p).trans
      (bpc_eq_pc_iff_partialIncorrectness b c p)

/-- Exegesis V (`dwlp p c ⊆ b`, Figure 1 `???`) in TopKAT via contrapositive (`main.tex:427`):
`test bᶜ * p * test cᶜ * ⊤ = test bᶜ * ⊤ ↔ ExegesisV b p.toRel c`. -/
theorem compl_b_p_compl_c_top_eq_compl_b_top_iff_exegesisV :
    test bᶜ * p * test cᶜ * ⊤ = test bᶜ * ⊤ ↔ ExegesisV b p.toRel c := by
  rw [bpc_top_eq_b_top_iff_angelicTotalCorrectness, angelicTotalCorrectness_iff_exegesisV_compl,
    compl_compl, compl_compl]

/-- Exegesis VI (`dslp p b ⊆ c`, Figure 1 `¿¿¿`) in TopKAT via contrapositive (`main.tex:427`):
`⊤ * test bᶜ * p * test cᶜ = ⊤ * test cᶜ ↔ ExegesisVI b p.toRel c`. -/
theorem top_compl_b_p_compl_c_eq_top_compl_c_iff_exegesisVI :
    ⊤ * test bᶜ * p * test cᶜ = ⊤ * test cᶜ ↔ ExegesisVI b p.toRel c := by
  rw [top_bpc_eq_top_c_iff_incorrectness, incorrectness_iff_exegesisVI_compl,
    compl_compl, compl_compl]

/-- Repaired characterization for the first equation in `main.tex:429-430`:
`⊤ * test b * p * test c = ⊤ * p * test c` expresses *angelic partial incorrectness*
(`c ⊆ aslp p.toRel b`), not angelic partial correctness. -/
theorem top_bpc_eq_top_pc_iff_angelicPartialIncorrectness :
    ⊤ * test b * p * test c = ⊤ * p * test c ↔ AngelicPartialIncorrectness b p.toRel c := by
  have hassoc1 : ⊤ * test b * p * test c = ⊤ * (test b * p * test c) := by
    simp only [mul_assoc]
  have hassoc2 : ⊤ * p * test c = ⊤ * (p * test c) := by
    simp only [mul_assoc]
  rw [hassoc1, hassoc2, top_mul_eq_iff_cod_eq, cod_test_mul_test, cod_mul_test,
    angelicPartialIncorrectness_iff_subset_aslp]
  constructor
  · intro h s' hs'c
    rw [mem_aslp_iff_imp]
    intro hcod
    have hmem : s' ∈ c ∩ asp p.toRel b := h.symm ▸ ⟨hs'c, hcod⟩
    exact mem_asp.mp hmem.2
  · intro h
    apply subset_antisymm
    · rintro s' ⟨hs'c, hs'asp⟩
      obtain ⟨s, _, hss'⟩ := mem_asp.mp hs'asp
      exact ⟨hs'c, s, hss'⟩
    · rintro s' ⟨hs'c, hcod⟩
      exact ⟨hs'c, mem_asp.mpr ((mem_aslp_iff_imp.mp (h hs'c)) hcod)⟩

/-- Repaired characterization for the second equation in `main.tex:429-430`:
`test b * p * test c * ⊤ = test b * p * ⊤` expresses *angelic partial correctness*
(`b ⊆ awlp p.toRel c`), not (angelic) incorrectness. -/
theorem bpc_top_eq_bp_top_iff_angelicPartialCorrectness :
    test b * p * test c * ⊤ = test b * p * ⊤ ↔ AngelicPartialCorrectness b p.toRel c := by
  rw [mul_top_eq_iff_dom_eq, dom_test_mul_test, dom_test_mul,
    angelicPartialCorrectness_iff_subset_awlp]
  constructor
  · intro h s hsb
    rw [mem_awlp_iff_imp]
    intro hdom
    have hmem : s ∈ b ∩ awp p.toRel c := h.symm ▸ ⟨hsb, hdom⟩
    exact mem_awp.mp hmem.2
  · intro h
    apply subset_antisymm
    · rintro s ⟨hsb, hsawp⟩
      obtain ⟨s', _, hss'⟩ := mem_awp.mp hsawp
      exact ⟨hsb, s', hss'⟩
    · rintro s ⟨hsb, hdom⟩
      exact ⟨hsb, mem_awp.mpr ((mem_awlp_iff_imp.mp (h hsb)) hdom)⟩

/-- Counterexample for the swapped pairing in `main.tex:429-430`:
`⊤ * test b * p * test c = ⊤ * p * test c` holds on `Bool` for `p = {(false, true)}`,
`b = {false}`, `c = {false}`, whereas angelic partial correctness fails. -/
theorem exists_top_bpc_eq_top_pc_not_angelicPartialCorrectness :
    ∃ (b c : Set Bool) (p : RelTopKAT Bool),
      ⊤ * test b * p * test c = ⊤ * p * test c ∧ ¬ AngelicPartialCorrectness b p.toRel c := by
  refine ⟨{false}, {false}, ⟨{(false, true)}⟩, ?_, ?_⟩
  · rw [top_bpc_eq_top_pc_iff_angelicPartialIncorrectness,
      angelicPartialIncorrectness_iff_subset_aslp]
    rintro s' rfl
    rw [mem_aslp]
    left
    rintro s h
    cases h
  · rw [angelicPartialCorrectness_iff_subset_awlp]
    intro h
    have hf : false ∈ awlp ({(false, true)} : SetRel Bool Bool) {false} := h rfl
    rw [mem_awlp] at hf
    rcases hf with hdiv | ⟨s', hs'c, hrel⟩
    · exact hdiv true rfl
    · cases hrel; cases hs'c

/-- Counterexample for the swapped pairing in `main.tex:429-430`:
`test b * p * test c * ⊤ = test b * p * ⊤` holds on `Bool` for `p = {(false, true)}`,
`b = {true}`, `c = {true}`, whereas both incorrectness and angelic partial incorrectness fail. -/
theorem exists_bpc_top_eq_bp_top_not_incorrectness :
    ∃ (b c : Set Bool) (p : RelTopKAT Bool),
      test b * p * test c * ⊤ = test b * p * ⊤ ∧
      ¬ Incorrectness b p.toRel c ∧ ¬ AngelicPartialIncorrectness b p.toRel c := by
  refine ⟨{true}, {true}, ⟨{(false, true)}⟩, ?_, ?_, ?_⟩
  · rw [bpc_top_eq_bp_top_iff_angelicPartialCorrectness, angelicPartialCorrectness_iff_subset_awlp]
    rintro s rfl
    rw [mem_awlp]
    left
    rintro s' h
    cases h
  · rw [incorrectness_iff_subset_asp]
    intro h
    obtain ⟨s, hsb, hrel⟩ := mem_asp.mp (h rfl)
    cases hrel; cases hsb
  · rw [angelicPartialIncorrectness_iff_subset_aslp]
    intro h
    have ht : true ∈ aslp ({(false, true)} : SetRel Bool Bool) {true} := h rfl
    rw [mem_aslp] at ht
    rcases ht with hunreach | ⟨s, hsb, hrel⟩
    · exact hunreach false rfl
    · cases hrel; cases hsb

/-- Contrapositive of angelic partial correctness in TopKAT:
`test bᶜ * p * test cᶜ * ⊤ = test bᶜ * p * ⊤ ↔ dwp p.toRel c ⊆ b`. -/
theorem compl_b_p_compl_c_top_eq_compl_b_p_top_iff_dwp_subset :
    test bᶜ * p * test cᶜ * ⊤ = test bᶜ * p * ⊤ ↔ dwp p.toRel c ⊆ b := by
  rw [bpc_top_eq_bp_top_iff_angelicPartialCorrectness, angelicPartialCorrectness_iff_subset_awlp,
    contrapositive_awlpLB_dwpUB, compl_compl, compl_compl]

/-- Contrapositive of angelic partial incorrectness in TopKAT:
`⊤ * test bᶜ * p * test cᶜ = ⊤ * p * test cᶜ ↔ dsp p.toRel b ⊆ c`. -/
theorem top_compl_b_p_compl_c_eq_top_p_compl_c_iff_dsp_subset :
    ⊤ * test bᶜ * p * test cᶜ = ⊤ * p * test cᶜ ↔ dsp p.toRel b ⊆ c := by
  rw [top_bpc_eq_top_pc_iff_angelicPartialIncorrectness,
    angelicPartialIncorrectness_iff_subset_aslp, contrapositive_aslpLB_dspUB,
    compl_compl, compl_compl]

/-- On pure relational semantics, demonic total correctness is the conjunction of the TopKAT
equations for angelic total correctness and partial correctness. -/
theorem demonicTotalCorrectness_iff_topKAT_conj :
    DemonicTotalCorrectness b p.toRel c ↔
      test b * p * test c * ⊤ = test b * ⊤ ∧ ⊤ * test b * p * test c = ⊤ * test b * p := by
  rw [demonicTotalCorrectness_iff_angelic_and_partial,
    bpc_top_eq_b_top_iff_angelicTotalCorrectness, top_bpc_eq_top_bp_iff_partialCorrectness]

/-- Section 5 displayed equivalence (`main.tex:447`):
`test b * p * test c ≠ 0 ↔ (awp p.toRel c ∩ b).Nonempty`. -/
theorem bpc_ne_zero_iff_awp_inter_nonempty :
    test b * p * test c ≠ 0 ↔ (awp p.toRel c ∩ b).Nonempty := by
  rw [ne_eq, RelTopKAT.ext_iff, toRel_zero, Set.eq_empty_iff_forall_notMem]
  simp only [Prod.forall, mem_toRel_test_mul_test, not_forall, not_not, Set.Nonempty,
    mem_inter_iff, mem_awp]
  constructor
  · rintro ⟨s, s', hsb, hss', hs'c⟩
    exact ⟨s, ⟨s', hs'c, hss'⟩, hsb⟩
  · rintro ⟨s, ⟨s', hs'c, hss'⟩, hsb⟩
    exact ⟨s, s', hsb, hss', hs'c⟩

/-- Existence of a path from `b` to `c` in KAT/TopKAT (`main.tex:446-448`):
`test b * p * test c ≠ 0 ↔ PathExists b p.toRel c`. -/
theorem bpc_ne_zero_iff_pathExists :
    test b * p * test c ≠ 0 ↔ PathExists b p.toRel c :=
  (bpc_ne_zero_iff_awp_inter_nonempty b c p).trans pathExists_iff_awp_inter_nonempty.symm

end TopKATCharacterizations

end Papers.arxiv_2312_09662
