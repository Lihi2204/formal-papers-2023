module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. Anbarloei,
"A more general framework than the delta-primary hyperideals",
arXiv:2304.13526 (v1), https://arxiv.org/abs/2304.13526.
Original paper copyright (c) 2023 M. Anbarloei, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author(s) is implied.
See README.md. -/

public import Papers.arxiv_2304_13526.MorphismsAndProducts
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Shared-Carrier Counterexamples to Source Edge Cases and Missing Hypotheses

This module provides self-contained, compiled shared-carrier counterexamples on commutative Krasner
$(m, n)$-hyperrings (`CommKrasnerMNHyperring m n G`) paired with the sharp repaired theorems proved
in `BasicProperties.lean`, `StronglyAndZero.lean`, and `MorphismsAndProducts.lean`
(with the characteristic-$2$ counterexamples at $t = 3$ placed in `CharTwoCounterexamples.lean`):

1. **Binary Cartesian products at $n \ge 3$ (`main.tex:195-198`, paired with
   `theorem_2_8_repaired`)**:
   `Counterexamples.counterexample_theorem_2_8` on $\mathbb{Z}/4\mathbb{Z} \times
   \mathbb{Z}/2\mathbb{Z}$ (`m = 2, n = 3, t = 1`, $\delta_0$).
2. **Finite Cartesian products at $t \ge 2$ (`main.tex:202-204`, paired with
   `theorem_2_9_repaired`)**:
   `Counterexamples.counterexample_theorem_2_9` on $(\mathbb{Z}/2\mathbb{Z})^3$ (`m = 2, n = 2,
   t = 2`, $\delta_0$).
3. **Reduced weak-to-strong upgrade at $Q = \bot$ (`main.tex:392-394` & `main.tex:465-467`, paired
   with `corollary_2_32_repaired` and `theorem_2_38_repaired`)**:
   `Counterexamples.counterexample_corollary_2_32` and `Counterexamples.counterexample_theorem_2_38`
   on $(\mathbb{Z}/2\mathbb{Z})^3$.
4. **Upward arity bound `v > n` vs `v ≥ t` (`main.tex:230-232`, paired with
   `theorem_2_12_repaired` and `theorem_2_12_weakly_repaired`)**:
   `Counterexamples.counterexample_theorem_2_12` and
   `Counterexamples.counterexample_theorem_2_12_weakly` on $(\mathbb{Z}/2\mathbb{Z})^5$ (`m = 2,
   n = 2, t = 5, v = 3 > n`, $\delta_0$).
5. **Setwise $(t, n)$-absorption missing $Q_i$-free non-membership (`main.tex:295-297`, paired with
   `theorem_2_23_repaired_t_one` and `theorem_2_23_repaired_principal`)**:
   `Counterexamples.counterexample_theorem_2_23_missing_free_subprod` on $\mathbb{Z}$.
6. **Subhyperring restriction without expansion compatibility (`main.tex:451-453`, paired with
   `theorem_2_36_repaired`)**:
   `Counterexamples.counterexample_theorem_2_36` on the diagonal subhyperring of $\mathbb{Z} \times
   \mathbb{Z}$ (`δ = delta1`, `δS = delta0`).
7. **Weak product decomposition on two factors (`main.tex:471-473`, paired with
   `theorem_2_39_repaired` and `theorem_2_39_repaired_two_factors`)**:
   `Counterexamples.counterexample_theorem_2_39` on $\mathbb{Z}/3\mathbb{Z} \times
   (\mathbb{F}_2 \ltimes \mathbb{F}_2^2)$ with nonzero product hyperideal $Q_1 \times Q_2 \neq
   \bot$.
-/

@[expose] public section

namespace Papers.arxiv_2304_13526
namespace Counterexamples

open Hyperstructure
open Hyperstructure.CanonicalMAryHypergroup
open Hyperstructure.CommKrasnerMNHyperring
open scoped Subhyperring

/-! ### Section 0: Shared Ring-Lift Helpers and Square-Zero Trivial Extension `SqZeroExt` -/

local instance instNoZeroDivisorsZMod2 : NoZeroDivisors (ZMod 2) :=
  ⟨fun {a b} h ↦ by revert a b h; decide⟩

local instance instNoZeroDivisorsZMod3 : NoZeroDivisors (ZMod 3) :=
  ⟨fun {a b} h ↦ by revert a b h; decide⟩

/-- Canonical hyperideal of `ofCommRing m n hm hn R` induced by a classical `Ideal R`. -/
def idealHyperideal (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (I : Ideal R) : @Hyperideal m n R (ofCommRing m n hm hn R) :=
  @Hyperideal.mk m n R (ofCommRing m n hm hn R) I
    (by
      change @OfNat.ofNat R 0 (@Zero.toOfNat0 R (ofCommRing m n hm hn R).toZero) ∈ (I : Set R)
      rw [ofCommRing_zero hm hn]
      exact I.zero_mem)
    (fun hx ↦ by
      rw [SetLike.mem_coe, ofCommRing_neg hm hn]
      exact I.neg_mem hx)
    (fun ha z hz ↦ by
      rw [ofCommRing_hadd hm hn, Set.mem_singleton_iff] at hz
      rw [hz]
      exact I.sum_mem fun i _ ↦ ha i)
    (fun {a} i hi ↦ by
      rw [SetLike.mem_coe, ofCommRing_hmul hm hn,
        ← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i), mul_comm]
      exact I.mul_mem_left _ hi)

@[simp]
theorem mem_idealHyperideal {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*} [CommRing R]
    {I : Ideal R} {x : R} :
    @Membership.mem R (@Hyperideal m n R (ofCommRing m n hm hn R))
      SetLike.instMembership (idealHyperideal m n hm hn I) x ↔ x ∈ I := Iff.rfl

/-- Evaluation of `@Zero.zero` on `ofCommRing` as standard commutative-ring `0`. -/
theorem ofCommRing_zero_eq {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*} [CommRing R] :
    @Zero.zero R (ofCommRing m n hm hn R).toZero = 0 :=
  ofCommRing_zero hm hn

/-- Evaluation of `finsetProd` on `ofCommRing` as a standard commutative-ring `Finset.prod`. -/
theorem ofCommRing_finsetProd {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*} [CommRing R]
    {ι : Type*} (s : Finset ι) (f : ι → R) :
    @finsetProd m n R (ofCommRing m n hm hn R) ι s f = ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [@finsetProd_empty m n R (ofCommRing m n hm hn R), Finset.prod_empty,
      ofCommRing_one hm hn]
  | insert a s ha ih =>
    rw [@finsetProd_insert m n R (ofCommRing m n hm hn R) _ _ a s ha,
      Finset.prod_insert ha, ofCommRing_binMul hm hn, ih]

/-- Nagata's square-zero trivial extension $R \ltimes M$ of a commutative ring `R` by an
`R`-module `M`, with multiplication `(r₁, m₁) * (r₂, m₂) = (r₁ * r₂, r₁ • m₂ + r₂ • m₁)`. -/
structure SqZeroExt (R M : Type*) where
  /-- Ring component in `R`. -/
  fst : R
  /-- Square-zero module component in `M`. -/
  snd : M
  deriving DecidableEq

namespace SqZeroExt

/-- Extensionality for `SqZeroExt`. -/
theorem ext {R M : Type*} {x y : SqZeroExt R M} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) :
    x = y := by
  cases x
  cases y
  simp_all

section RingInst
variable {R M : Type*} [CommRing R] [AddCommGroup M]

instance instZero : Zero (SqZeroExt R M) := ⟨⟨0, 0⟩⟩
instance instOne : One (SqZeroExt R M) := ⟨⟨1, 0⟩⟩
instance instAdd : Add (SqZeroExt R M) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance instNeg : Neg (SqZeroExt R M) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance instSub : Sub (SqZeroExt R M) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance instSMulNat : SMul ℕ (SqZeroExt R M) := ⟨fun k x ↦ ⟨k • x.fst, k • x.snd⟩⟩
instance instSMulInt : SMul ℤ (SqZeroExt R M) := ⟨fun k x ↦ ⟨k • x.fst, k • x.snd⟩⟩
instance instNatCast : NatCast (SqZeroExt R M) := ⟨fun k ↦ ⟨k, 0⟩⟩
instance instIntCast : IntCast (SqZeroExt R M) := ⟨fun k ↦ ⟨k, 0⟩⟩

@[simp] theorem zero_fst : (0 : SqZeroExt R M).fst = 0 := rfl
@[simp] theorem zero_snd : (0 : SqZeroExt R M).snd = 0 := rfl
@[simp] theorem one_fst : (1 : SqZeroExt R M).fst = 1 := rfl
@[simp] theorem one_snd : (1 : SqZeroExt R M).snd = 0 := rfl
@[simp] theorem add_fst (x y : SqZeroExt R M) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem add_snd (x y : SqZeroExt R M) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem neg_fst (x : SqZeroExt R M) : (-x).fst = -x.fst := rfl
@[simp] theorem neg_snd (x : SqZeroExt R M) : (-x).snd = -x.snd := rfl

variable [Module R M]

instance instMul : Mul (SqZeroExt R M) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst, x.fst • y.snd + y.fst • x.snd⟩⟩

@[simp] theorem mul_fst (x y : SqZeroExt R M) : (x * y).fst = x.fst * y.fst := rfl
@[simp] theorem mul_snd (x y : SqZeroExt R M) :
    (x * y).snd = x.fst • y.snd + y.fst • x.snd := rfl

instance instCommRing : CommRing (SqZeroExt R M) where
  add_assoc x y z := ext (add_assoc x.fst y.fst z.fst) (add_assoc x.snd y.snd z.snd)
  zero_add x := ext (zero_add x.fst) (zero_add x.snd)
  add_zero x := ext (add_zero x.fst) (add_zero x.snd)
  nsmul := (· • ·)
  nsmul_zero x := ext (zero_nsmul x.fst) (zero_nsmul x.snd)
  nsmul_succ k x := ext (succ_nsmul x.fst k) (succ_nsmul x.snd k)
  zsmul := (· • ·)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.fst y.fst) (sub_eq_add_neg x.snd y.snd)
  zsmul_zero' x := ext (zero_zsmul x.fst) (zero_zsmul x.snd)
  zsmul_succ' k x := ext (SubNegMonoid.zsmul_succ' k x.fst) (SubNegMonoid.zsmul_succ' k x.snd)
  zsmul_neg' k x := ext (SubNegMonoid.zsmul_neg' k x.fst) (SubNegMonoid.zsmul_neg' k x.snd)
  neg_add_cancel x := ext (neg_add_cancel x.fst) (neg_add_cancel x.snd)
  add_comm x y := ext (add_comm x.fst y.fst) (add_comm x.snd y.snd)
  left_distrib x y z := ext (mul_add x.fst y.fst z.fst) (by
    change x.fst • (y.snd + z.snd) + (y.fst + z.fst) • x.snd =
      (x.fst • y.snd + y.fst • x.snd) + (x.fst • z.snd + z.fst • x.snd)
    simp only [smul_add, add_smul]
    abel)
  right_distrib x y z := ext (add_mul x.fst y.fst z.fst) (by
    change (x.fst + y.fst) • z.snd + z.fst • (x.snd + y.snd) =
      (x.fst • z.snd + z.fst • x.snd) + (y.fst • z.snd + z.fst • y.snd)
    simp only [smul_add, add_smul]
    abel)
  zero_mul x := ext (zero_mul x.fst) (by
    change (0 : R) • x.snd + x.fst • (0 : M) = 0
    simp)
  mul_zero x := ext (mul_zero x.fst) (by
    change x.fst • (0 : M) + (0 : R) • x.snd = 0
    simp)
  mul_assoc x y z := ext (mul_assoc x.fst y.fst z.fst) (by
    change (x.fst * y.fst) • z.snd + z.fst • (x.fst • y.snd + y.fst • x.snd) =
      x.fst • (y.fst • z.snd + z.fst • y.snd) + (y.fst * z.fst) • x.snd
    simp only [smul_add, ← mul_smul, mul_comm z.fst]
    abel)
  one_mul x := ext (one_mul x.fst) (by
    change (1 : R) • x.snd + x.fst • (0 : M) = x.snd
    simp)
  mul_one x := ext (mul_one x.fst) (by
    change x.fst • (0 : M) + (1 : R) • x.snd = x.snd
    simp)
  natCast := Nat.cast
  natCast_zero := ext Nat.cast_zero rfl
  natCast_succ k := ext (Nat.cast_succ k) (zero_add (0 : M)).symm
  intCast := Int.cast
  intCast_ofNat k := ext (Int.cast_natCast k) rfl
  intCast_negSucc k := ext (Int.cast_negSucc k) neg_zero.symm
  mul_comm x y := ext (mul_comm x.fst y.fst) (add_comm (x.fst • y.snd) (y.fst • x.snd))

theorem finset_prod_fst {ι : Type*} (s : Finset ι) (f : ι → SqZeroExt R M) :
    (∏ i ∈ s, f i).fst = ∏ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_fst, ih]

/-- Every `R`-submodule `N` of `M` defines an ideal `{0} × N` of `SqZeroExt R M`. -/
def zeroIdeal (N : Submodule R M) : Ideal (SqZeroExt R M) where
  carrier := {x | x.fst = 0 ∧ x.snd ∈ N}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], N.add_mem ha.2 hb.2⟩
  zero_mem' := ⟨rfl, N.zero_mem⟩
  smul_mem' c x hx := by
    change (c * x).fst = 0 ∧ (c * x).snd ∈ N
    refine ⟨by simp [hx.1], ?_⟩
    simp only [mul_snd, hx.1, zero_smul, add_zero]
    exact N.smul_mem c.fst hx.2

@[simp]
theorem mem_zeroIdeal {N : Submodule R M} {x : SqZeroExt R M} :
    x ∈ zeroIdeal N ↔ x.fst = 0 ∧ x.snd ∈ N := Iff.rfl

end RingInst

/-- Concrete inhabitant witness for `SqZeroExt` (`(1, 0)` in `SqZeroExt ℤ ℤ`). -/
def intExample : SqZeroExt ℤ ℤ := ⟨1, 0⟩

end SqZeroExt

/-! ### Section 1: Binary Cartesian Product Counterexample at $n = 3$ (`main.tex:195-198`) -/

section Counterexample28

private lemma zmod2_prod_zero {ι : Type*} [Fintype ι] (v : ι → ZMod 2) (h : ∏ i, v i = 0) :
    ∃ k : ι, v k = 0 := by
  simpa using Finset.prod_eq_zero_iff.mp h

private lemma zmod4_five_mul_zero (u0 u1 u2 u3 u4 : ZMod 4)
    (h : u0 * u1 * u2 * u3 * u4 = 0) :
    (u0 = 0 ∨ u1 = 0 ∨ u2 = 0 ∨ u3 = 0 ∨ u4 = 0) ∨
    (u0 * u1 = 0 ∨ u0 * u2 = 0 ∨ u0 * u3 = 0 ∨ u0 * u4 = 0 ∨
     u1 * u2 = 0 ∨ u1 * u3 = 0 ∨ u1 * u4 = 0 ∨
     u2 * u3 = 0 ∨ u2 * u4 = 0 ∨ u3 * u4 = 0) := by
  revert u0 u1 u2 u3 u4 h
  decide

private lemma zmod4_prod5_zero (u : Fin 5 → ZMod 4) (h : ∏ i, u i = 0) :
    (∃ i : Fin 5, u i = 0) ∨ (∃ i j : Fin 5, i ≠ j ∧ u i * u j = 0) := by
  have hp : ∏ i : Fin 5, u i = u 0 * u 1 * u 2 * u 3 * u 4 := by
    simp [Fin.prod_univ_five, mul_assoc]
  rw [hp] at h
  rcases zmod4_five_mul_zero (u 0) (u 1) (u 2) (u 3) (u 4) h with
    (h0 | h1 | h2 | h3 | h4) |
    (h01 | h02 | h03 | h04 | h12 | h13 | h14 | h23 | h24 | h34)
  · exact Or.inl ⟨0, h0⟩
  · exact Or.inl ⟨1, h1⟩
  · exact Or.inl ⟨2, h2⟩
  · exact Or.inl ⟨3, h3⟩
  · exact Or.inl ⟨4, h4⟩
  · exact Or.inr ⟨0, 1, by decide, h01⟩
  · exact Or.inr ⟨0, 2, by decide, h02⟩
  · exact Or.inr ⟨0, 3, by decide, h03⟩
  · exact Or.inr ⟨0, 4, by decide, h04⟩
  · exact Or.inr ⟨1, 2, by decide, h12⟩
  · exact Or.inr ⟨1, 3, by decide, h13⟩
  · exact Or.inr ⟨1, 4, by decide, h14⟩
  · exact Or.inr ⟨2, 3, by decide, h23⟩
  · exact Or.inr ⟨2, 4, by decide, h24⟩
  · exact Or.inr ⟨3, 4, by decide, h34⟩

/-- Ring-induced `(2, 3)`-hyperring instance on `ZMod 4` for `counterexample_theorem_2_8`. -/
local instance instHyper28₁ : CommKrasnerMNHyperring 2 3 (ZMod 4) :=
  CommKrasnerMNHyperring.ofCommRing 2 3 (by decide) (by decide) (ZMod 4)

/-- Ring-induced `(2, 3)`-hyperring instance on `ZMod 2` for `counterexample_theorem_2_8`. -/
local instance instHyper28₂ : CommKrasnerMNHyperring 2 3 (ZMod 2) :=
  CommKrasnerMNHyperring.ofCommRing 2 3 (by decide) (by decide) (ZMod 2)

/-- Counterexample on $\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ (`m = 2, n = 3,
t = 1`) showing that `prodHyperideal ⊥ ⊥` is $(2, 3)$-absorbing $\delta_0$-semiprimary while
neither factor expansion is `⊤` and `⊥` in $\mathbb{Z}/4\mathbb{Z}$ is not $(1, 3)$-absorbing. -/
theorem counterexample_theorem_2_8 :
    ∃ (Q₁ : Hyperideal 2 3 (ZMod 4)) (Q₂ : Hyperideal 2 3 (ZMod 2)),
      IsTNAbsorbingDeltaSemiprimary
        (prodExpansion (delta0 : HyperidealExpansion 2 3 (ZMod 4))
          (delta0 : HyperidealExpansion 2 3 (ZMod 2)))
        (1 + 1) (prodHyperideal Q₁ Q₂) ∧
      ¬ (IsTNAbsorbingDeltaSemiprimary delta0 (1 + 1) Q₁ ∧ delta0 Q₂ = ⊤) ∧
      ¬ (IsTNAbsorbingDeltaSemiprimary delta0 (1 + 1) Q₂ ∧ delta0 Q₁ = ⊤) ∧
      ¬ (IsTNAbsorbingDeltaSemiprimary delta0 1 Q₁ ∧
          IsTNAbsorbingDeltaSemiprimary delta0 1 Q₂) := by
  have hbot4_ne_top : (⊥ : Hyperideal 2 3 (ZMod 4)) ≠ ⊤ := by
    rw [Hyperideal.ne_top_iff_one_not_mem, Hyperideal.mem_bot,
      ofCommRing_one (m := 2) (n := 3) (by decide) (by decide),
      ofCommRing_zero (m := 2) (n := 3) (by decide) (by decide)]
    decide
  have hbot2_ne_top : (⊥ : Hyperideal 2 3 (ZMod 2)) ≠ ⊤ := by
    rw [Hyperideal.ne_top_iff_one_not_mem, Hyperideal.mem_bot,
      ofCommRing_one (m := 2) (n := 3) (by decide) (by decide),
      ofCommRing_zero (m := 2) (n := 3) (by decide) (by decide)]
    decide
  refine ⟨⊥, ⊥, ?_, ?_, ?_, ?_⟩
  · rw [isTNAbsorbingDeltaSemiprimary_iff_finsetProd]
    refine ⟨by decide, prodHyperideal_ne_top_iff.mpr (Or.inl hbot4_ne_top), fun a ha ↦ ?_⟩
    rw [prod_finsetProd, mem_prodHyperideal, Hyperideal.mem_bot, Hyperideal.mem_bot,
      ofCommRing_finsetProd (m := 2) (n := 3) (by decide) (by decide),
      ofCommRing_finsetProd (m := 2) (n := 3) (by decide) (by decide),
      ofCommRing_zero (m := 2) (n := 3) (by decide) (by decide),
      ofCommRing_zero (m := 2) (n := 3) (by decide) (by decide)] at ha
    rcases zmod2_prod_zero (fun i ↦ (a i).2) ha.2 with ⟨k, hk⟩
    rcases zmod4_prod5_zero (fun i ↦ (a i).1) ha.1 with ⟨i, hi⟩ | ⟨i, j, hij, hij0⟩
    · let S₀ : Finset (Fin 5) := {k, i}
      have hcard₀ : S₀.card ≤ 3 :=
        (Finset.card_insert_le k ({i} : Finset (Fin 5))).trans (by simp)
      rcases Finset.exists_superset_card_eq hcard₀ (by decide) with ⟨S, hS₀, hcardS⟩
      refine ⟨S, hcardS, ?_⟩
      rw [prodExpansion_prodHyperideal, delta0_apply, delta0_apply, prod_finsetProd,
        mem_prodHyperideal, Hyperideal.mem_bot, Hyperideal.mem_bot,
        ofCommRing_finsetProd (m := 2) (n := 3) (by decide) (by decide),
        ofCommRing_finsetProd (m := 2) (n := 3) (by decide) (by decide),
        ofCommRing_zero (m := 2) (n := 3) (by decide) (by decide),
        ofCommRing_zero (m := 2) (n := 3) (by decide) (by decide)]
      exact ⟨Finset.prod_eq_zero (hS₀ (by simp [S₀])) hi,
        Finset.prod_eq_zero (hS₀ (by simp [S₀])) hk⟩
    · let S₀ : Finset (Fin 5) := insert k {i, j}
      have hcard₀ : S₀.card ≤ 3 :=
        (Finset.card_insert_le k ({i, j} : Finset (Fin 5))).trans
          (Nat.add_le_add_right
            ((Finset.card_insert_le i ({j} : Finset (Fin 5))).trans (by simp)) 1)
      rcases Finset.exists_superset_card_eq hcard₀ (by decide) with ⟨S, hS₀, hcardS⟩
      refine ⟨S, hcardS, ?_⟩
      rw [prodExpansion_prodHyperideal, delta0_apply, delta0_apply, prod_finsetProd,
        mem_prodHyperideal, Hyperideal.mem_bot, Hyperideal.mem_bot,
        ofCommRing_finsetProd (m := 2) (n := 3) (by decide) (by decide),
        ofCommRing_finsetProd (m := 2) (n := 3) (by decide) (by decide),
        ofCommRing_zero (m := 2) (n := 3) (by decide) (by decide),
        ofCommRing_zero (m := 2) (n := 3) (by decide) (by decide)]
      refine ⟨?_, Finset.prod_eq_zero (hS₀ (by simp [S₀])) hk⟩
      have hiS : i ∈ S := hS₀ (by simp [S₀])
      have hj_er : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hS₀ (by simp [S₀])⟩
      rw [← Finset.mul_prod_erase S (fun r ↦ (a r).1) hiS,
        ← Finset.mul_prod_erase (S.erase i) (fun r ↦ (a r).1) hj_er,
        ← mul_assoc, hij0, zero_mul]
  · rintro ⟨_, htop₂⟩
    exact hbot2_ne_top htop₂
  · rintro ⟨_, htop₁⟩
    exact hbot4_ne_top htop₁
  · rintro ⟨hQ₁, _⟩
    let a : Fin (1 * (3 - 1) + 1) → ZMod 4 := ![2, 2, 3]
    have ha : gIter (m := 2) (n := 3) 1 a ∈ (⊥ : Hyperideal 2 3 (ZMod 4)) := by
      rw [Hyperideal.mem_bot, ofCommRing_gIter (m := 2) (n := 3) (by decide) (by decide),
        ofCommRing_zero (m := 2) (n := 3) (by decide) (by decide), Fin.prod_univ_three]
      decide
    rcases hQ₁.2.2.2 a ha with ⟨e, he⟩
    rw [delta0_apply, Hyperideal.mem_bot, gIter_zero,
      ofCommRing_zero (m := 2) (n := 3) (by decide) (by decide)] at he
    have hfin3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases hfin3 (e ⟨0, by decide⟩) with h0 | h1 | h2
    · simp only [Function.comp_apply, h0, a] at he
      exact absurd he (by decide)
    · simp only [Function.comp_apply, h1, a] at he
      exact absurd he (by decide)
    · simp only [Function.comp_apply, h2, a] at he
      exact absurd he (by decide)

end Counterexample28

/-! ### Section 2: Finite Product & Reduced Zero-Hyperideal Counterexamples on $(\mathbb{Z}_2)^3$ -/

section ZMod2CubeCounterexamples

private lemma zmod2_pow_eq_zero {x : ZMod 2} {k : ℕ} (_hk : 0 < k) (h : x ^ k = 0) : x = 0 := by
  have hall : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hall x with rfl | rfl
  · rfl
  · simp at h

private lemma zmod2_prod_eq_zero_exists {ι : Type*} [Fintype ι] (u : ι → ZMod 2)
    (h : ∏ i, u i = 0) : ∃ k : ι, u k = 0 := by
  simpa using Finset.prod_eq_zero_iff.mp h

/-- Ring-induced `(2, 2)`-hyperring instance on `ZMod 2` for finite-product counterexamples. -/
local instance instHyperZMod2 : CommKrasnerMNHyperring 2 2 (ZMod 2) :=
  CommKrasnerMNHyperring.ofCommRing 2 2 (by decide) (by decide) (ZMod 2)

/-- Counterexample on $(\mathbb{Z}/2\mathbb{Z})^3$ (`m = 2, n = 2, t = 2`) showing that
`piHyperideal (fun _ ↦ ⊥)` is $(3, 2)$-absorbing $\delta_0$-semiprimary while every coordinate has
`delta0 (Q i) ≠ ⊤`. -/
theorem counterexample_theorem_2_9 :
    let Q : Fin (2 * (2 - 1) + 1) → Hyperideal 2 2 (ZMod 2) := fun _ ↦ ⊥
    let δ : Fin (2 * (2 - 1) + 1) → HyperidealExpansion 2 2 (ZMod 2) := fun _ ↦ delta0
    IsTNAbsorbingDeltaSemiprimary (piExpansion δ) (2 + 1) (piHyperideal Q) ∧
      ∀ i : Fin (2 * (2 - 1) + 1), δ i (Q i) ≠ ⊤ := by
  intro Q δ
  have hbot_ne_top : (⊥ : Hyperideal 2 2 (ZMod 2)) ≠ ⊤ := by
    rw [Hyperideal.ne_top_iff_one_not_mem, Hyperideal.mem_bot,
      ofCommRing_one (m := 2) (n := 2) (by decide) (by decide),
      ofCommRing_zero (m := 2) (n := 2) (by decide) (by decide)]
    decide
  refine ⟨?_, fun _ htop ↦ hbot_ne_top htop⟩
  rw [isTNAbsorbingDeltaSemiprimary_iff_finsetProd]
  refine ⟨by decide, piHyperideal_ne_top_iff.mpr ⟨0, hbot_ne_top⟩, fun a ha ↦ ?_⟩
  have hcoord := fun j : Fin 3 ↦ zmod2_prod_eq_zero_exists (fun r : Fin 4 ↦ a r j) (by
    have hj := (mem_piHyperideal.mp ha) j
    rwa [Pi.finsetProd_apply, Hyperideal.mem_bot,
      ofCommRing_finsetProd (m := 2) (n := 2) (by decide) (by decide),
      ofCommRing_zero (m := 2) (n := 2) (by decide) (by decide)] at hj)
  choose r hr using hcoord
  let S₀ : Finset (Fin 4) := Finset.univ.image r
  have hcard₀ : S₀.card ≤ 3 :=
    (Finset.card_image_le).trans (by decide)
  rcases Finset.exists_superset_card_eq hcard₀ (by decide) with ⟨S, hS₀, hcardS⟩
  refine ⟨S, hcardS, ?_⟩
  rw [piExpansion_piHyperideal, mem_piHyperideal]
  intro j
  rw [Pi.finsetProd_apply]
  change finsetProd (m := 2) (n := 2) S (fun k ↦ a k j) ∈ (⊥ : Hyperideal 2 2 (ZMod 2))
  rw [Hyperideal.mem_bot,
    ofCommRing_finsetProd (m := 2) (n := 2) (by decide) (by decide),
    ofCommRing_zero (m := 2) (n := 2) (by decide) (by decide)]
  exact Finset.prod_eq_zero (hS₀ (Finset.mem_image_of_mem r (Finset.mem_univ j))) (hr j)

/-- Helper: `piHyperideal (fun _ : Fin 3 ↦ ⊥)` on $(\mathbb{Z}/2\mathbb{Z})^3$ is not
$(2, 2)$-absorbing $\delta_0$-semiprimary. -/
private theorem not_isTwoTwoAbsorbing_zmod2Cube_bot :
    ¬ IsTNAbsorbingDeltaSemiprimary
        (piExpansion (fun _ : Fin 3 ↦ (delta0 : HyperidealExpansion 2 2 (ZMod 2))))
        2 (piHyperideal (fun _ : Fin 3 ↦ (⊥ : Hyperideal 2 2 (ZMod 2)))) := by
  rw [isTNAbsorbingDeltaSemiprimary_iff_finsetProd]
  rintro ⟨_, _, habs⟩
  let r0 : ZMod 2 := Nat.cast 0
  let r1 : ZMod 2 := Nat.cast 1
  let x₀ : Fin 3 → ZMod 2 := ![r0, r1, r1]
  let x₁ : Fin 3 → ZMod 2 := ![r1, r0, r1]
  let x₂ : Fin 3 → ZMod 2 := ![r1, r1, r0]
  have hx : finsetProd (m := 2) (n := 2) Finset.univ ![x₀, x₁, x₂] ∈
      piHyperideal (fun _ : Fin 3 ↦ (⊥ : Hyperideal 2 2 (ZMod 2))) := by
    rw [mem_piHyperideal]
    intro j
    rw [Pi.finsetProd_apply, Hyperideal.mem_bot,
      ofCommRing_finsetProd (m := 2) (n := 2) (by decide) (by decide),
      ofCommRing_zero (m := 2) (n := 2) (by decide) (by decide), Fin.prod_univ_three]
    fin_cases j
    · decide
    · decide
    · decide
  rcases habs ![x₀, x₁, x₂] hx with ⟨S, hcardS, hS⟩
  rw [piExpansion_piHyperideal, mem_piHyperideal] at hS
  have hcompl : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
    simp [hcardS]
  rcases Finset.card_eq_one.mp hcompl with ⟨k, hk⟩
  have hS_eq : S = Finset.univ.erase k := by
    ext r
    have hr : r ∈ Finset.univ \ S ↔ r = k := by rw [hk, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hr
    simp [Finset.mem_erase, not_iff_comm.mp hr]
  rw [hS_eq] at hS
  have hfin3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases hfin3 k with rfl | rfl | rfl
  · have h0 := hS 0
    have her : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by
      ext r
      fin_cases r <;> simp
    rw [Pi.finsetProd_apply, delta0_apply, Hyperideal.mem_bot,
      ofCommRing_finsetProd (m := 2) (n := 2) (by decide) (by decide),
      ofCommRing_zero (m := 2) (n := 2) (by decide) (by decide),
      her, Finset.prod_insert (by decide), Finset.prod_singleton] at h0
    exact absurd h0 (by decide)
  · have h1 := hS 1
    have her : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by
      ext r
      fin_cases r <;> simp
    rw [Pi.finsetProd_apply, delta0_apply, Hyperideal.mem_bot,
      ofCommRing_finsetProd (m := 2) (n := 2) (by decide) (by decide),
      ofCommRing_zero (m := 2) (n := 2) (by decide) (by decide),
      her, Finset.prod_insert (by decide), Finset.prod_singleton] at h1
    exact absurd h1 (by decide)
  · have h2 := hS 2
    have her : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by
      ext r
      fin_cases r <;> simp
    rw [Pi.finsetProd_apply, delta0_apply, Hyperideal.mem_bot,
      ofCommRing_finsetProd (m := 2) (n := 2) (by decide) (by decide),
      ofCommRing_zero (m := 2) (n := 2) (by decide) (by decide),
      her, Finset.prod_insert (by decide), Finset.prod_singleton] at h2
    exact absurd h2 (by decide)

private lemma piHyperideal_bot_zmod2Cube :
    piHyperideal (fun _ : Fin 3 ↦ (⊥ : Hyperideal 2 2 (ZMod 2))) =
      (⊥ : Hyperideal 2 2 (Fin 3 → ZMod 2)) := by
  ext x
  rw [mem_piHyperideal, Hyperideal.mem_bot]
  constructor
  · intro hx
    funext i
    change x i = (0 : Fin 3 → ZMod 2) i
    exact Hyperideal.mem_bot.mp (hx i)
  · rintro rfl i
    exact Hyperideal.zero_mem _

/-- Counterexample on the reduced hyperring $(\mathbb{Z}/2\mathbb{Z})^3$ showing that `Q = ⊥` is
weakly $(2, 2)$-absorbing $\delta_0$-semiprimary without being $(2, 2)$-absorbing
$\delta_0$-semiprimary (`Q ≠ ⊥` is required in `corollary_2_32_repaired`). -/
theorem counterexample_corollary_2_32 :
    let G := Fin 3 → ZMod 2
    let δ : HyperidealExpansion 2 2 G :=
      piExpansion (fun _ : Fin 3 ↦ (delta0 : HyperidealExpansion 2 2 (ZMod 2)))
    (∀ x : G, (∃ k : ℕ, 0 < k ∧ binPow (m := 2) (n := 2) x k = 0) → x = 0) ∧
      IsWeaklyTNAbsorbingDeltaSemiprimary δ 2 (⊥ : Hyperideal 2 2 G) ∧
      ¬ IsTNAbsorbingDeltaSemiprimary δ 2 (⊥ : Hyperideal 2 2 G) := by
  intro G δ
  refine ⟨?_, isWeaklyTNAbsorbingDeltaSemiprimary_bot δ (by decide), ?_⟩
  · rintro x ⟨k, hk, hpow⟩
    funext j
    have hj := congrFun hpow j
    rw [Pi.binPow_apply, Pi.zero_apply,
      ofCommRing_binPow (m := 2) (n := 2) (by decide) (by decide),
      ofCommRing_zero (m := 2) (n := 2) (by decide) (by decide)] at hj
    exact (zmod2_pow_eq_zero hk hj).trans
      (ofCommRing_zero (m := 2) (n := 2) (by decide) (by decide)).symm
  · rw [← piHyperideal_bot_zmod2Cube]
    exact not_isTwoTwoAbsorbing_zmod2Cube_bot

/-- Counterexample on $(\mathbb{Z}/2\mathbb{Z})^3$ (`t = 2, n = 2`) showing that
`piHyperideal (fun _ ↦ ⊥) = ⊥` is weakly $(2, 2)$-absorbing `(piExpansion delta0)`-semiprimary with
`HasPropertyP` on every coordinate, yet fails to be $(2, 2)$-absorbing (`piHyperideal Q ≠ ⊥` is
required in `theorem_2_38_repaired`). -/
theorem counterexample_theorem_2_38 :
    let δ : Fin (2 * (2 - 1) + 1) → HyperidealExpansion 2 2 (ZMod 2) := fun _ ↦ delta0
    let Q : Fin (2 * (2 - 1) + 1) → Hyperideal 2 2 (ZMod 2) := fun _ ↦ ⊥
    (∀ i, (δ i).HasPropertyP) ∧
      IsWeaklyTNAbsorbingDeltaSemiprimary (piExpansion δ) 2 (piHyperideal Q) ∧
      ¬ IsTNAbsorbingDeltaSemiprimary (piExpansion δ) 2 (piHyperideal Q) := by
  intro δ Q
  refine ⟨fun _ ↦ hasPropertyP_delta0, ?_, not_isTwoTwoAbsorbing_zmod2Cube_bot⟩
  change IsWeaklyTNAbsorbingDeltaSemiprimary (piExpansion δ) 2
    (piHyperideal (fun _ : Fin 3 ↦ (⊥ : Hyperideal 2 2 (ZMod 2))))
  rw [piHyperideal_bot_zmod2Cube]
  exact isWeaklyTNAbsorbingDeltaSemiprimary_bot (piExpansion δ) (by decide)

end ZMod2CubeCounterexamples

/-! ### Section 3: Upward Arity Bound Counterexample (`v > n` vs `v ≥ t`, `main.tex:230-232`) -/

section Counterexample212

private lemma zmod2_prod6_zero (u : Fin 6 → ZMod 2) (h : ∏ i, u i = 0) :
    ∃ k : Fin 6, u k = 0 := by
  simpa using Finset.prod_eq_zero_iff.mp h

private lemma pi_finset_prod_apply {ι α β : Type*} [CommMonoid β] (s : Finset ι)
    (f : ι → α → β) (x : α) : (∏ i ∈ s, f i) x = ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.prod_insert ha, ih]

/-- Ring-induced `(2, 2)`-hyperring instance on `Fin 5 → ZMod 2` for `Counterexample212`. -/
local instance instHyper212 : CommKrasnerMNHyperring 2 2 (Fin 5 → ZMod 2) :=
  CommKrasnerMNHyperring.ofCommRing 2 2 (by decide) (by decide) (Fin 5 → ZMod 2)

private def ideal212 : Ideal (Fin 5 → ZMod 2) where
  carrier := {x | ∀ c : Fin 4, x c.castSucc = 0}
  add_mem' ha hb c := by simp [ha c, hb c]
  zero_mem' _ := rfl
  smul_mem' _ _ hx c := by simp [hx c]

/-- Counterexample on $(\mathbb{Z}/2\mathbb{Z})^5$ (`m = 2, n = 2, t = 5, v = 3 > n`) showing that
a $(5, 2)$-absorbing $\delta_0$-semiprimary hyperideal `Q ≠ ⊥` need not be weakly $(3, 2)$-absorbing
$\delta_0$-semiprimary when `n < v < t`. -/
theorem counterexample_theorem_2_12_weakly :
    ∃ Q : Hyperideal 2 2 (Fin 5 → ZMod 2),
      3 > 2 ∧
      IsTNAbsorbingDeltaSemiprimary delta0 5 Q ∧
      ¬ IsWeaklyTNAbsorbingDeltaSemiprimary delta0 3 Q := by
  let Q : Hyperideal 2 2 (Fin 5 → ZMod 2) :=
    idealHyperideal 2 2 (by decide) (by decide) ideal212
  refine ⟨Q, by decide, ?_, ?_⟩
  · rw [isTNAbsorbingDeltaSemiprimary_iff_finsetProd]
    refine ⟨by decide, ?_, fun a ha ↦ ?_⟩
    · rw [Hyperideal.ne_top_iff_one_not_mem, mem_idealHyperideal]
      intro h1
      have h0 := h1 0
      rw [ofCommRing_one (m := 2) (n := 2) (by decide) (by decide)] at h0
      exact one_ne_zero h0
    · rw [mem_idealHyperideal] at ha
      have hcoord : ∀ c : Fin 4, ∃ r : Fin 6, a r c.castSucc = 0 := by
        intro c
        have hc := ha c
        rw [ofCommRing_finsetProd (m := 2) (n := 2) (by decide) (by decide),
          pi_finset_prod_apply] at hc
        exact zmod2_prod6_zero (fun r ↦ a r c.castSucc) hc
      choose r hr using hcoord
      let S₀ : Finset (Fin 6) := Finset.univ.image r
      have hcard₀ : S₀.card ≤ 5 :=
        (Finset.card_image_le).trans (by decide)
      rcases Finset.exists_superset_card_eq hcard₀ (by decide) with ⟨S, hS₀, hcardS⟩
      refine ⟨S, hcardS, ?_⟩
      rw [delta0_apply, mem_idealHyperideal]
      intro c
      rw [ofCommRing_finsetProd (m := 2) (n := 2) (by decide) (by decide), pi_finset_prod_apply]
      exact Finset.prod_eq_zero (hS₀ (Finset.mem_image_of_mem r (Finset.mem_univ c))) (hr c)
  · rw [isWeaklyTNAbsorbingDeltaSemiprimary_iff_finsetProd]
    rintro ⟨_, _, habs⟩
    let b : Fin 4 → Fin 5 → ZMod 2 := fun k j ↦ if j = k.castSucc then 0 else 1
    have hb_ne0 : finsetProd (m := 2) (n := 2) Finset.univ b ≠
        @Zero.zero (Fin 5 → ZMod 2) instHyper212.toZero := by
      rw [ofCommRing_finsetProd (m := 2) (n := 2) (by decide) (by decide),
        ofCommRing_zero_eq (m := 2) (n := 2) (by decide) (by decide)]
      intro h0
      have h4 : (∏ x : Fin 4, b x) 4 = 0 := congrFun h0 4
      rw [pi_finset_prod_apply] at h4
      have hone4 : (∏ x : Fin 4, b x 4) = 1 :=
        Finset.prod_eq_one fun k _ ↦ by
          have hne : (4 : Fin 5) ≠ k.castSucc := by
            fin_cases k <;> decide
          simp [b, hne]
      rw [hone4] at h4
      exact one_ne_zero h4
    have hb_mem : finsetProd (m := 2) (n := 2) Finset.univ b ∈ Q := by
      rw [mem_idealHyperideal]
      intro c
      rw [ofCommRing_finsetProd (m := 2) (n := 2) (by decide) (by decide), pi_finset_prod_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [b])
    rcases habs b hb_ne0 hb_mem with ⟨S, hcardS, hS⟩
    rw [delta0_apply, mem_idealHyperideal] at hS
    have hcompl : (Finset.univ \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
      simp [hcardS]
    rcases Finset.card_eq_one.mp hcompl with ⟨c₀, hc₀⟩
    have hc₀_not : c₀ ∉ S := by
      have : c₀ ∈ Finset.univ \ S := by rw [hc₀]; exact Finset.mem_singleton_self c₀
      exact (Finset.mem_sdiff.mp this).2
    have hval := hS c₀
    rw [ofCommRing_finsetProd (m := 2) (n := 2) (by decide) (by decide),
      pi_finset_prod_apply] at hval
    have hone : (∏ k ∈ S, b k c₀.castSucc) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hne : c₀.castSucc ≠ k.castSucc :=
        fun h ↦ hc₀_not ((Fin.castSucc_injective 4 h) ▸ hk)
      simp [b, hne]
    rw [hone] at hval
    exact one_ne_zero hval

/-- Counterexample on $(\mathbb{Z}/2\mathbb{Z})^5$ (`m = 2, n = 2, t = 5, v = 3 > n`) showing that
a $(5, 2)$-absorbing $\delta_0$-semiprimary hyperideal need not be $(3, 2)$-absorbing
$\delta_0$-semiprimary (`v ≥ t` is required in `theorem_2_12_repaired`). -/
theorem counterexample_theorem_2_12 :
    ∃ Q : Hyperideal 2 2 (Fin 5 → ZMod 2),
      3 > 2 ∧
      IsTNAbsorbingDeltaSemiprimary delta0 5 Q ∧
      ¬ IsTNAbsorbingDeltaSemiprimary delta0 3 Q := by
  rcases counterexample_theorem_2_12_weakly with ⟨Q, hgt, hQ5, hnot3w⟩
  exact ⟨Q, hgt, hQ5, fun h3 ↦ hnot3w h3.isWeakly⟩

end Counterexample212

/-! ### Section 4: Missing Free-Subproduct Hypothesis in Mixed Setwise Absorption -/

section Counterexample223MissingHyp

private lemma int_dvd_two_mul_three {a b c : ℤ} (h : (6 : ℤ) ∣ a * b * c) :
    (6 : ℤ) ∣ a * b ∨ (6 : ℤ) ∣ b * c ∨ (6 : ℤ) ∣ a * c := by
  have h2 : (2 : ℤ) ∣ a ∨ (2 : ℤ) ∣ b ∨ (2 : ℤ) ∣ c := by
    by_contra hnot
    push Not at hnot
    rcases h with ⟨k, hk⟩
    have hm : (a * b * c) % 2 = 0 := by omega
    rw [Int.mul_emod, Int.mul_emod (a := a)] at hm
    have ha0 : a % 2 ≠ 0 := fun h0 ↦ hnot.1 (Int.dvd_of_emod_eq_zero h0)
    have hb0 : b % 2 ≠ 0 := fun h0 ↦ hnot.2.1 (Int.dvd_of_emod_eq_zero h0)
    have hc0 : c % 2 ≠ 0 := fun h0 ↦ hnot.2.2 (Int.dvd_of_emod_eq_zero h0)
    have ha2 : a % 2 = 1 := by omega
    have hb2 : b % 2 = 1 := by omega
    have hc2 : c % 2 = 1 := by omega
    rw [ha2, hb2, hc2] at hm
    omega
  have h3 : (3 : ℤ) ∣ a ∨ (3 : ℤ) ∣ b ∨ (3 : ℤ) ∣ c := by
    by_contra hnot
    push Not at hnot
    rcases h with ⟨k, hk⟩
    have hm : (a * b * c) % 3 = 0 := by omega
    rw [Int.mul_emod, Int.mul_emod (a := a)] at hm
    have ha0 : a % 3 ≠ 0 := fun h0 ↦ hnot.1 (Int.dvd_of_emod_eq_zero h0)
    have hb0 : b % 3 ≠ 0 := fun h0 ↦ hnot.2.1 (Int.dvd_of_emod_eq_zero h0)
    have hc0 : c % 3 ≠ 0 := fun h0 ↦ hnot.2.2 (Int.dvd_of_emod_eq_zero h0)
    have ha3 : a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hb3 : b % 3 = 1 ∨ b % 3 = 2 := by omega
    have hc3 : c % 3 = 1 ∨ c % 3 = 2 := by omega
    rcases ha3 with ha' | ha'
    · rcases hb3 with hb' | hb'
      · rcases hc3 with hc' | hc' <;> (rw [ha', hb', hc'] at hm; omega)
      · rcases hc3 with hc' | hc' <;> (rw [ha', hb', hc'] at hm; omega)
    · rcases hb3 with hb' | hb'
      · rcases hc3 with hc' | hc' <;> (rw [ha', hb', hc'] at hm; omega)
      · rcases hc3 with hc' | hc' <;> (rw [ha', hb', hc'] at hm; omega)
  have h6 : ∀ u v : ℤ, (2 : ℤ) ∣ u → (3 : ℤ) ∣ v → (6 : ℤ) ∣ u * v := by
    rintro u v ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r * s, by ring⟩
  have h6_self : ∀ u w : ℤ, (2 : ℤ) ∣ u → (3 : ℤ) ∣ u → (6 : ℤ) ∣ u * w := by
    rintro u w ⟨r, hr⟩ ⟨s, hs⟩
    exact ⟨(r - s) * w, by linear_combination 3 * w * hr - 2 * w * hs⟩
  rcases h2 with h2a | h2b | h2c
  · rcases h3 with h3a | h3b | h3c
    · exact Or.inl (h6_self a b h2a h3a)
    · exact Or.inl (h6 a b h2a h3b)
    · exact Or.inr (Or.inr (h6 a c h2a h3c))
  · rcases h3 with h3a | h3b | h3c
    · exact Or.inl (by rw [mul_comm]; exact h6 b a h2b h3a)
    · exact Or.inl (by rw [mul_comm]; exact h6_self b a h2b h3b)
    · exact Or.inr (Or.inl (h6 b c h2b h3c))
  · rcases h3 with h3a | h3b | h3c
    · exact Or.inr (Or.inr (by rw [mul_comm]; exact h6 c a h2c h3a))
    · exact Or.inr (Or.inl (by rw [mul_comm]; exact h6 c b h2c h3b))
    · exact Or.inr (Or.inl (by rw [mul_comm]; exact h6_self c b h2c h3c))

/-- Ring-induced `(2, 2)`-hyperring instance on `ℤ` for `Counterexample223MissingHyp`. -/
local instance instHyperInt22 : CommKrasnerMNHyperring 2 2 ℤ :=
  CommKrasnerMNHyperring.ofCommRing 2 2 (by decide) (by decide) ℤ

/-- Counterexample on $\mathbb{Z}$ (`Q = (6)`, `Q₁ = (5)`, `x = 2, y = 3`, `m = 2, n = 2, t = 2`)
showing that without excluding $Q_i$-free subproducts in $\delta(Q)$ (`2 * 3 = 6 ∈ Q`),
`gIterSet 2 ![Q₁, {2}, {3}] ⊆ Q` with `gIterSet 2 ![Q₁, {2}, {3}] ≠ {0}` and no $\delta_0$-zeros
does not force `Q₁ * 2 ⊆ Q` or `Q₁ * 3 ⊆ Q`. -/
theorem counterexample_theorem_2_23_missing_free_subprod :
    ∃ (Q Q₁ : Hyperideal 2 2 ℤ) (x y : ℤ),
      IsWeaklyTNAbsorbingDeltaSemiprimary delta0 2 Q ∧
      gIterSet (m := 2) (n := 2) 2 ![(Q₁ : Set ℤ), {x}, {y}] ≠ {(0 : ℤ)} ∧
      gIterSet (m := 2) (n := 2) 2 ![(Q₁ : Set ℤ), {x}, {y}] ⊆ (Q : Set ℤ) ∧
      (∀ q ∈ Q₁, ¬ IsDelta22Zero delta0 Q q x y) ∧
      ¬ (hmulSet (m := 2) ![(Q₁ : Set ℤ), {x}] ⊆ (delta0 Q : Set ℤ)) ∧
      ¬ (hmulSet (m := 2) ![(Q₁ : Set ℤ), {y}] ⊆ (delta0 Q : Set ℤ)) := by
  let Q : Hyperideal 2 2 ℤ := idealHyperideal 2 2 (by decide) (by decide) (Ideal.span {(6 : ℤ)})
  let Q₁ : Hyperideal 2 2 ℤ := idealHyperideal 2 2 (by decide) (by decide) (Ideal.span {(5 : ℤ)})
  have hQ_strong : IsTNAbsorbingDeltaSemiprimary delta0 2 Q := by
    refine ⟨by decide, by decide, ?_, fun a ha ↦ ?_⟩
    · rw [Hyperideal.ne_top_iff_one_not_mem, mem_idealHyperideal, Ideal.mem_span_singleton,
        ofCommRing_one (m := 2) (n := 2) (by decide) (by decide)]
      rintro ⟨k, hk⟩
      have hmod : (6 * k) % 6 = 0 := Int.mul_emod_right 6 k
      rw [← hk] at hmod
      exact absurd hmod (by decide)
    · rw [mem_idealHyperideal, Ideal.mem_span_singleton,
        ofCommRing_gIter (m := 2) (n := 2) (by decide) (by decide)] at ha
      have hprod3 : ∏ i : Fin 3, a i = a 0 * a 1 * a 2 := by
        rw [Fin.prod_univ_three]
      rw [hprod3] at ha
      rcases int_dvd_two_mul_three ha with h01 | h12 | h02
      · refine ⟨{ toFun := ![0, 1], inj' := by decide }, ?_⟩
        rw [delta0_apply, mem_idealHyperideal, Ideal.mem_span_singleton,
          ofCommRing_gIter (m := 2) (n := 2) (by decide) (by decide), Fin.prod_univ_two]
        exact h01
      · refine ⟨{ toFun := ![1, 2], inj' := by decide }, ?_⟩
        rw [delta0_apply, mem_idealHyperideal, Ideal.mem_span_singleton,
          ofCommRing_gIter (m := 2) (n := 2) (by decide) (by decide), Fin.prod_univ_two]
        exact h12
      · refine ⟨{ toFun := ![0, 2], inj' := by decide }, ?_⟩
        rw [delta0_apply, mem_idealHyperideal, Ideal.mem_span_singleton,
          ofCommRing_gIter (m := 2) (n := 2) (by decide) (by decide), Fin.prod_univ_two]
        exact h02
  refine ⟨Q, Q₁, 2, 3, hQ_strong.isWeakly, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have h30 : (30 : ℤ) ∈ gIterSet (m := 2) (n := 2) 2 ![(Q₁ : Set ℤ), {2}, {3}] := by
      rw [mem_gIterSet]
      refine ⟨![5, 2, 3], fun i ↦ ?_, ?_⟩
      · fin_cases i
        · change (5 : ℤ) ∈ Q₁
          rw [mem_idealHyperideal, Ideal.mem_span_singleton]
        · simp
        · simp
      · rw [ofCommRing_gIter (m := 2) (n := 2) (by decide) (by decide), Fin.prod_univ_three]
        decide
    rw [heq, Set.mem_singleton_iff] at h30
    simp at h30
  · intro w hw
    rcases mem_gIterSet.mp hw with ⟨a, ha, rfl⟩
    have ha0_mem : a 0 ∈ Q₁ := ha 0
    rw [mem_idealHyperideal, Ideal.mem_span_singleton] at ha0_mem
    have h1 : a 1 = 2 := Set.mem_singleton_iff.mp (ha 1)
    have h2 : a 2 = 3 := Set.mem_singleton_iff.mp (ha 2)
    change gIter (m := 2) (n := 2) 2 a ∈ Q
    rw [mem_idealHyperideal, Ideal.mem_span_singleton,
      ofCommRing_gIter (m := 2) (n := 2) (by decide) (by decide), Fin.prod_univ_three, h1, h2]
    rcases ha0_mem with ⟨k, hk⟩
    rw [hk]
    exact ⟨5 * k, by ring⟩
  · intro q _ hz
    rcases isDelta22Zero_iff_binMul.mp hz with ⟨_, _, h23, _⟩
    apply h23
    rw [delta0_apply, mem_idealHyperideal, Ideal.mem_span_singleton,
      ofCommRing_binMul (m := 2) (n := 2) (by decide) (by decide)]
    exact ⟨1, rfl⟩
  · intro hsub
    have h10 : (10 : ℤ) ∈ hmulSet (m := 2) ![(Q₁ : Set ℤ), {(2 : ℤ)}] := by
      rw [mem_hmulSet]
      refine ⟨![5, 2], fun i ↦ ?_, ?_⟩
      · fin_cases i
        · change (5 : ℤ) ∈ Q₁
          rw [mem_idealHyperideal, Ideal.mem_span_singleton]
        · simp
      · rw [ofCommRing_hmul (m := 2) (n := 2) (by decide) (by decide), Fin.prod_univ_two]
        decide
    have hmem : (10 : ℤ) ∈ Q := hsub h10
    rw [mem_idealHyperideal, Ideal.mem_span_singleton] at hmem
    omega
  · intro hsub
    have h15 : (15 : ℤ) ∈ hmulSet (m := 2) ![(Q₁ : Set ℤ), {(3 : ℤ)}] := by
      rw [mem_hmulSet]
      refine ⟨![5, 3], fun i ↦ ?_, ?_⟩
      · fin_cases i
        · change (5 : ℤ) ∈ Q₁
          rw [mem_idealHyperideal, Ideal.mem_span_singleton]
        · simp
      · rw [ofCommRing_hmul (m := 2) (n := 2) (by decide) (by decide), Fin.prod_univ_two]
        decide
    have hmem : (15 : ℤ) ∈ Q := hsub h15
    rw [mem_idealHyperideal, Ideal.mem_span_singleton] at hmem
    omega

end Counterexample223MissingHyp

/-! ### Section 5: Subhyperring Expansion-Incompatibility Counterexample (`main.tex:451-453`) -/

section Counterexample236

/-- Ring-induced `(2, 2)`-hyperring instance on `ℤ` for `Counterexample236`. -/
local instance instHyperInt36 : CommKrasnerMNHyperring 2 2 ℤ :=
  CommKrasnerMNHyperring.ofCommRing 2 2 (by decide) (by decide) ℤ

private def diagSubhyperring : Subhyperring 2 2 (ℤ × ℤ) where
  carrier := {p | p.1 = p.2}
  zero_mem' := rfl
  neg_mem' {p} hp := by
    cases p with
    | mk a b =>
      dsimp at hp ⊢
      rw [hp]
  hadd_subset' {x} hx z hz := by
    have hz1 := hz.1
    have hz2 := hz.2
    rw [ofCommRing_hadd (m := 2) (n := 2) (by decide) (by decide),
      Set.mem_singleton_iff] at hz1 hz2
    change z.1 = z.2
    rw [hz1, hz2]
    exact Finset.sum_congr rfl fun i _ ↦ hx i
  hmul_mem' {a} ha := by
    change (KrasnerMNHyperring.hmul 2 (fun k ↦ (a k).1)) =
      KrasnerMNHyperring.hmul 2 (fun k ↦ (a k).2)
    rw [ofCommRing_hmul (m := 2) (n := 2) (by decide) (by decide),
      ofCommRing_hmul (m := 2) (n := 2) (by decide) (by decide)]
    exact Finset.prod_congr rfl fun i _ ↦ ha i
  exists_one' := ⟨1, rfl, fun a _ ↦ CommKrasnerMNHyperring.hmul_one a⟩

private lemma mem_diagSubhyperring {p : ℤ × ℤ} : p ∈ diagSubhyperring ↔ p.1 = p.2 := Iff.rfl

private lemma prod_binPow_two (p : ℤ × ℤ) :
    binPow (m := 2) (n := 2) p 2 =
      (binPow (m := 2) (n := 2) p.1 2, binPow (m := 2) (n := 2) p.2 2) := by
  simp only [binPow_succ, binPow_zero, prod_binMul]
  rfl

/-- Counterexample on $\mathbb{Z} \times \mathbb{Z}$ with diagonal subhyperring $S = \{(z, z)\}$
showing that $Q = (4) \times \mathbb{Z}$ is $(1, 2)$-absorbing `delta1`-semiprimary in
$\mathbb{Z} \times \mathbb{Z}$ with $S \not\subseteq Q$, yet $Q \cap S$ is not $(1, 2)$-absorbing
`delta0`-semiprimary in $S$ when the subhyperring expansion is incompatible with `delta1`. -/
theorem counterexample_theorem_2_36 :
    ∃ (S : Subhyperring 2 2 (ℤ × ℤ)) (Q : Hyperideal 2 2 (ℤ × ℤ))
      (δS : HyperidealExpansion 2 2 ↥S),
      ¬ ((S : Set (ℤ × ℤ)) ⊆ (Q : Set (ℤ × ℤ))) ∧
      IsTNAbsorbingDeltaSemiprimary delta1 1 Q ∧
      ¬ IsTNAbsorbingDeltaSemiprimary δS 1 (S.restrict Q) := by
  let Q₁ : Hyperideal 2 2 ℤ :=
    idealHyperideal 2 2 (by decide) (by decide) (Ideal.span {(4 : ℤ)})
  let Q : Hyperideal 2 2 (ℤ × ℤ) := prodHyperideal Q₁ ⊤
  refine ⟨diagSubhyperring, Q, delta0, ?_, ?_, ?_⟩
  · intro hsub
    have h22 : ((2 : ℤ), (2 : ℤ)) ∈ diagSubhyperring := mem_diagSubhyperring.mpr rfl
    have hQ := hsub h22
    rw [SetLike.mem_coe, mem_prodHyperideal, mem_idealHyperideal, Ideal.mem_span_singleton] at hQ
    rcases hQ.1 with ⟨k, hk⟩
    omega
  · refine ⟨by decide, by decide, ?_, fun a ha ↦ ?_⟩
    · rw [prodHyperideal_ne_top_iff]
      left
      rw [Hyperideal.ne_top_iff_one_not_mem, mem_idealHyperideal, Ideal.mem_span_singleton,
        ofCommRing_one (m := 2) (n := 2) (by decide) (by decide)]
      rintro ⟨k, hk⟩
      have hmod : (4 * k) % 4 = 0 := Int.mul_emod_right 4 k
      rw [← hk] at hmod
      exact absurd hmod (by decide)
    · rw [prod_gIter, mem_prodHyperideal, mem_idealHyperideal, Ideal.mem_span_singleton,
        ofCommRing_gIter (m := 2) (n := 2) (by decide) (by decide), Fin.prod_univ_two] at ha
      have h2 : (2 : ℤ) ∣ (a 0).1 ∨ (2 : ℤ) ∣ (a 1).1 := by
        by_contra hnot
        push Not at hnot
        rcases ha.1 with ⟨k, hk⟩
        have hm : ((a 0).1 * (a 1).1) % 2 = 0 := by omega
        rw [Int.mul_emod] at hm
        have h00 : (a 0).1 % 2 ≠ 0 := fun h0 ↦ hnot.1 (Int.dvd_of_emod_eq_zero h0)
        have h10 : (a 1).1 % 2 ≠ 0 := fun h0 ↦ hnot.2 (Int.dvd_of_emod_eq_zero h0)
        have h0 : (a 0).1 % 2 = 1 := by omega
        have h1 : (a 1).1 % 2 = 1 := by omega
        rw [h0, h1] at hm
        omega
      rcases h2 with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨{ toFun := fun _ ↦ 0, inj' := by decide }, ?_⟩
        rw [delta1_apply, gIter_zero, Hyperideal.mem_radical_iff_binPow]
        refine ⟨2, by decide, ?_⟩
        rw [prod_binPow_two, mem_prodHyperideal]
        refine ⟨?_, Hyperideal.mem_top _⟩
        rw [mem_idealHyperideal, Ideal.mem_span_singleton,
          ofCommRing_binPow (m := 2) (n := 2) (by decide) (by decide)]
        change (4 : ℤ) ∣ (a 0).1 ^ 2
        rw [hk]
        exact ⟨k ^ 2, by ring⟩
      · refine ⟨{ toFun := fun _ ↦ 1, inj' := by decide }, ?_⟩
        rw [delta1_apply, gIter_zero, Hyperideal.mem_radical_iff_binPow]
        refine ⟨2, by decide, ?_⟩
        rw [prod_binPow_two, mem_prodHyperideal]
        refine ⟨?_, Hyperideal.mem_top _⟩
        rw [mem_idealHyperideal, Ideal.mem_span_singleton,
          ofCommRing_binPow (m := 2) (n := 2) (by decide) (by decide)]
        change (4 : ℤ) ∣ (a 1).1 ^ 2
        rw [hk]
        exact ⟨k ^ 2, by ring⟩
  · intro hS
    let s2 : ↥diagSubhyperring := ⟨(2, 2), mem_diagSubhyperring.mpr rfl⟩
    let b : Fin 2 → ↥diagSubhyperring := ![s2, s2]
    have hb : gIter (m := 2) (n := 2) 1 b ∈ diagSubhyperring.restrict Q := by
      rw [Subhyperring.mem_restrict, diagSubhyperring.coe_gIter, prod_gIter, mem_prodHyperideal]
      refine ⟨?_, Hyperideal.mem_top _⟩
      rw [mem_idealHyperideal, Ideal.mem_span_singleton,
        ofCommRing_gIter (m := 2) (n := 2) (by decide) (by decide), Fin.prod_univ_two]
      exact ⟨1, rfl⟩
    rcases hS.2.2.2 b hb with ⟨e, he⟩
    rw [delta0_apply, gIter_zero, Subhyperring.mem_restrict, mem_prodHyperideal] at he
    have he1 := he.1
    rw [mem_idealHyperideal, Ideal.mem_span_singleton] at he1
    have hfin2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    rcases hfin2 (e ⟨0, by decide⟩) with h0 | h1
    · have hb0 : ((b (e ⟨0, by decide⟩) : ↥diagSubhyperring) : ℤ × ℤ).1 = 2 := by
        rw [h0]
        rfl
      rw [Function.comp_apply, hb0] at he1
      rcases he1 with ⟨k, hk⟩
      have hmod : (4 * k) % 4 = 0 := Int.mul_emod_right 4 k
      rw [← hk] at hmod
      exact absurd hmod (by decide)
    · have hb1 : ((b (e ⟨0, by decide⟩) : ↥diagSubhyperring) : ℤ × ℤ).1 = 2 := by
        rw [h1]
        rfl
      rw [Function.comp_apply, hb1] at he1
      rcases he1 with ⟨k, hk⟩
      have hmod : (4 * k) % 4 = 0 := Int.mul_emod_right 4 k
      rw [← hk] at hmod
      exact absurd hmod (by decide)

end Counterexample236

/-! ### Section 6: Weak Two-Factor Product Decomposition Counterexample (`main.tex:471-473`) -/

section Counterexample239

/-- Second-factor ring $\mathbb{F}_2 \ltimes \mathbb{F}_2^2$ for the weak product counterexample. -/
abbrev Ext22 := SqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)

private lemma zmod3_prod3_zero (u : Fin 3 → ZMod 3) (h : ∏ i, u i = 0) :
    ∃ k : Fin 3, u k = 0 := by
  simpa using Finset.prod_eq_zero_iff.mp h

private lemma zmod2_prod3_zero (u : Fin 3 → ZMod 2) (h : ∏ i, u i = 0) :
    ∃ k : Fin 3, u k = 0 := by
  simpa using Finset.prod_eq_zero_iff.mp h

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z
  decide

private def submodLine10 : Submodule (ZMod 2) (ZMod 2 × ZMod 2) where
  carrier := {p | p.2 = 0}
  add_mem' {a b} ha hb := by
    change a.2 + b.2 = 0
    change a.2 = 0 at ha
    change b.2 = 0 at hb
    rw [ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' c p hp := by
    change c * p.2 = 0
    change p.2 = 0 at hp
    rw [hp, mul_zero]

/-- Ring-induced `(2, 2)`-hyperring instance on `ZMod 3` for `counterexample_theorem_2_39`. -/
local instance instHyper39₁ : CommKrasnerMNHyperring 2 2 (ZMod 3) :=
  CommKrasnerMNHyperring.ofCommRing 2 2 (by decide) (by decide) (ZMod 3)

/-- Ring-induced `(2, 2)`-hyperring instance on `Ext22` for `counterexample_theorem_2_39`. -/
local instance instHyper39₂ : CommKrasnerMNHyperring 2 2 Ext22 :=
  CommKrasnerMNHyperring.ofCommRing 2 2 (by decide) (by decide) Ext22

/-- Counterexample on $\mathbb{Z}/3\mathbb{Z} \times (\mathbb{F}_2 \ltimes \mathbb{F}_2^2)$
(`m = 2, n = 2, t = 1`) showing that a nonzero product hyperideal `prodHyperideal Q₁ Q₂ ≠ ⊥` can be
weakly $(2, 2)$-absorbing `(prodExpansion delta0 delta0)`-semiprimary with `HasPropertyP` on both
factors while failing all three branches of the two-factor decomposition (`Q₁ ≠ ⊤`, `Q₂ ≠ ⊤`, and
`Q₂` is not $(1, 2)$-absorbing). -/
theorem counterexample_theorem_2_39 :
    ∃ (Q₁ : Hyperideal 2 2 (ZMod 3)) (Q₂ : Hyperideal 2 2 Ext22),
      (delta0 : HyperidealExpansion 2 2 (ZMod 3)).HasPropertyP ∧
      (delta0 : HyperidealExpansion 2 2 Ext22).HasPropertyP ∧
      prodHyperideal Q₁ Q₂ ≠ ⊥ ∧
      IsWeaklyTNAbsorbingDeltaSemiprimary (prodExpansion delta0 delta0) (1 + 1)
        (prodHyperideal Q₁ Q₂) ∧
      ¬ (IsTNAbsorbingDeltaSemiprimary delta0 (1 + 1) Q₁ ∧ Q₂ = ⊤) ∧
      ¬ (IsTNAbsorbingDeltaSemiprimary delta0 (1 + 1) Q₂ ∧ Q₁ = ⊤) ∧
      ¬ (IsTNAbsorbingDeltaSemiprimary delta0 1 Q₁ ∧
          IsTNAbsorbingDeltaSemiprimary delta0 1 Q₂) := by
  let Q₁ : Hyperideal 2 2 (ZMod 3) := ⊥
  let Q₂ : Hyperideal 2 2 Ext22 :=
    idealHyperideal 2 2 (by decide) (by decide) (SqZeroExt.zeroIdeal submodLine10)
  have hQ₁_ne_top : Q₁ ≠ ⊤ := by
    rw [Hyperideal.ne_top_iff_one_not_mem, Hyperideal.mem_bot,
      ofCommRing_one (m := 2) (n := 2) (by decide) (by decide),
      ofCommRing_zero (m := 2) (n := 2) (by decide) (by decide)]
    decide
  have hQ₂_ne_top : Q₂ ≠ ⊤ := by
    rw [Hyperideal.ne_top_iff_one_not_mem, mem_idealHyperideal, SqZeroExt.mem_zeroIdeal,
      ofCommRing_one (m := 2) (n := 2) (by decide) (by decide)]
    rintro ⟨h1, _⟩
    exact one_ne_zero h1
  refine ⟨Q₁, Q₂, hasPropertyP_delta0, hasPropertyP_delta0, ?_, ?_, ?_, ?_, ?_⟩
  · intro hbot
    let p : ZMod 3 × Ext22 := (0, ⟨0, (1, 0)⟩)
    have hp_mem : p ∈ prodHyperideal Q₁ Q₂ := by
      rw [mem_prodHyperideal]
      refine ⟨Hyperideal.zero_mem _, ?_⟩
      rw [mem_idealHyperideal, SqZeroExt.mem_zeroIdeal]
      exact ⟨rfl, rfl⟩
    rw [hbot, Hyperideal.mem_bot] at hp_mem
    have hp2 : (⟨0, (1, 0)⟩ : Ext22) = @Zero.zero Ext22 instHyper39₂.toZero :=
      congrArg Prod.snd hp_mem
    rw [ofCommRing_zero_eq (m := 2) (n := 2) (by decide) (by decide)] at hp2
    exact one_ne_zero (congrArg (fun q : Ext22 ↦ q.snd.1) hp2)
  · rw [isWeaklyTNAbsorbingDeltaSemiprimary_iff_finsetProd]
    refine ⟨by decide, prodHyperideal_ne_top_iff.mpr (Or.inl hQ₁_ne_top), fun a ha_ne0 ha ↦ ?_⟩
    rw [prod_finsetProd, mem_prodHyperideal, Hyperideal.mem_bot, mem_idealHyperideal,
      SqZeroExt.mem_zeroIdeal,
      ofCommRing_finsetProd (m := 2) (n := 2) (by decide) (by decide),
      ofCommRing_finsetProd (m := 2) (n := 2) (by decide) (by decide),
      ofCommRing_zero (m := 2) (n := 2) (by decide) (by decide)] at ha
    rcases zmod3_prod3_zero (fun i ↦ (a i).1) ha.1 with ⟨k₁, hk₁⟩
    have hf2_zero : ∏ i : Fin 3, ((a i).2).fst = 0 := by
      rw [← SqZeroExt.finset_prod_fst]
      exact ha.2.1
    rcases zmod2_prod3_zero (fun i ↦ ((a i).2).fst) hf2_zero with ⟨k₂, hk₂⟩
    have hprod2_ne0 : (∏ i : Fin 3, (a i).2) ≠ 0 := by
      intro h0
      apply ha_ne0
      rw [prod_finsetProd, Prod.ext_iff,
        ofCommRing_finsetProd (m := 2) (n := 2) (by decide) (by decide),
        ofCommRing_finsetProd (m := 2) (n := 2) (by decide) (by decide)]
      exact ⟨ha.1.trans (ofCommRing_zero_eq (m := 2) (n := 2) (by decide) (by decide)).symm,
        h0.trans (ofCommRing_zero_eq (m := 2) (n := 2) (by decide) (by decide)).symm⟩
    have hother_one : ∀ i : Fin 3, i ≠ k₂ → ((a i).2).fst = 1 := by
      intro i hik
      rcases zmod2_eq_zero_or_one ((a i).2).fst with hi0 | hi1
      · exfalso
        apply hprod2_ne0
        have hk₂_mem : k₂ ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ k₂
        have hi_er : i ∈ (Finset.univ.erase k₂ : Finset (Fin 3)) :=
          Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
        rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ (a r).2) hk₂_mem,
          ← Finset.mul_prod_erase (Finset.univ.erase k₂) (fun r ↦ (a r).2) hi_er,
          ← mul_assoc]
        have hmul0 : (a k₂).2 * (a i).2 = 0 :=
          SqZeroExt.ext (by simp [hk₂]) (by simp [hk₂, hi0])
        rw [hmul0, zero_mul]
      · exact hi1
    have hak₂_mem : (a k₂).2 ∈ SqZeroExt.zeroIdeal submodLine10 := by
      have hprod_eq : (∏ i : Fin 3, (a i).2) = (a k₂).2 := by
        have hfin3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
        rcases hfin3 k₂ with rfl | rfl | rfl
        · have h1 : ((a 1).2).fst = 1 := hother_one 1 (by decide)
          have h2 : ((a 2).2).fst = 1 := hother_one 2 (by decide)
          rw [Fin.prod_univ_three]
          exact SqZeroExt.ext (by simp [hk₂]) (by simp [hk₂, h1, h2])
        · have h0 : ((a 0).2).fst = 1 := hother_one 0 (by decide)
          have h2 : ((a 2).2).fst = 1 := hother_one 2 (by decide)
          rw [Fin.prod_univ_three]
          exact SqZeroExt.ext (by simp [hk₂]) (by simp [hk₂, h0, h2])
        · have h0 : ((a 0).2).fst = 1 := hother_one 0 (by decide)
          have h1 : ((a 1).2).fst = 1 := hother_one 1 (by decide)
          rw [Fin.prod_univ_three]
          exact SqZeroExt.ext (by simp [hk₂]) (by simp [hk₂, h0, h1])
      rw [← hprod_eq]
      exact ⟨ha.2.1, ha.2.2⟩
    let S₀ : Finset (Fin 3) := {k₁, k₂}
    have hcard₀ : S₀.card ≤ 2 :=
      (Finset.card_insert_le k₁ ({k₂} : Finset (Fin 3))).trans (by simp)
    rcases Finset.exists_superset_card_eq hcard₀ (by decide) with ⟨S, hS₀, hcardS⟩
    refine ⟨S, hcardS, ?_⟩
    rw [prodExpansion_prodHyperideal, delta0_apply, delta0_apply, prod_finsetProd,
      mem_prodHyperideal, Hyperideal.mem_bot, mem_idealHyperideal,
      ofCommRing_finsetProd (m := 2) (n := 2) (by decide) (by decide),
      ofCommRing_finsetProd (m := 2) (n := 2) (by decide) (by decide),
      ofCommRing_zero (m := 2) (n := 2) (by decide) (by decide)]
    refine ⟨Finset.prod_eq_zero (hS₀ (by simp [S₀])) hk₁, ?_⟩
    dsimp only
    have hk₂S : k₂ ∈ S := hS₀ (by simp [S₀])
    rw [← Finset.mul_prod_erase S (fun i ↦ (a i).2) hk₂S, mul_comm]
    exact (SqZeroExt.zeroIdeal submodLine10).mul_mem_left _ hak₂_mem
  · exact fun h ↦ hQ₂_ne_top h.2
  · exact fun h ↦ hQ₁_ne_top h.2
  · rintro ⟨_, hQ₂_1⟩
    let z : Ext22 := ⟨0, (0, 1)⟩
    have hz_prod : gIter (m := 2) (n := 2) 1 ![z, z] ∈ Q₂ := by
      rw [mem_idealHyperideal, SqZeroExt.mem_zeroIdeal,
        ofCommRing_gIter (m := 2) (n := 2) (by decide) (by decide), Fin.prod_univ_two]
      exact ⟨rfl, rfl⟩
    rcases hQ₂_1.2.2.2 ![z, z] hz_prod with ⟨e, he⟩
    rw [delta0_apply, gIter_zero, mem_idealHyperideal, SqZeroExt.mem_zeroIdeal] at he
    have hfin2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    rcases hfin2 (e ⟨0, by decide⟩) with h0 | h1
    · simp only [Function.comp_apply, h0, z] at he
      exact one_ne_zero he.2
    · simp only [Function.comp_apply, h1, z] at he
      exact one_ne_zero he.2

end Counterexample239

end Counterexamples
end Papers.arxiv_2304_13526
