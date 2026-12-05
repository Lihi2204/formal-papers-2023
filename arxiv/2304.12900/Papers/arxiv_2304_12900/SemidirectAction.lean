module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Battarbee, Delaram Kahrobaei,
   Ludovic Perret, Siamak F. Shahandashti, "SPDH-Sign: towards Efficient, Post-quantum
   Group-based Signatures", arXiv:2304.12900, https://arxiv.org/abs/2304.12900. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Game
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Find
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic.Ring

/-!
# Semidirect Product Group Actions and SDLP (Sections 1.1, 2, and 4.2)

This module formalizes Section 1.1 (the right-acting semidirect product `G ⋊ Φ` with
`(g, φ) * (g', φ') = (φ'(g) * g', φ' ∘ φ)` and Proposition 1.1), Section 2 (the exponent map
`s_{g, φ} : ℤ → G`, its cycle `𝒳_{g, φ}` and period `n`, the step map `∗`, and Theorems
`thm:addition-in-exps`, `cycle-structure`, `thm:gp-action`, and `thm:n-div`), and the
computational problems SDLP (Section 2.1) and SCDH (Section 4.2) from `arXiv:2304.12900`.

## Main definitions

* `Papers.arxiv_2304_12900.SemidirectAutProd`: the semidirect product `G ⋊ Φ` with multiplication
  `(g, φ) * (g', φ') = (φ' g * g', φ' * φ)`.
* `Papers.arxiv_2304_12900.SemidirectAutProd.mulEquivSemidirectProduct`: canonical isomorphism
  with Mathlib's `SemidirectProduct G Φ (Subgroup.subtype Φ)`.
* `Papers.arxiv_2304_12900.sMap`: the sequence `s_{g, φ} : ℤ → G` defined by
  `(g, φ)^x = (s_{g, φ}(x), φ^x)`.
* `Papers.arxiv_2304_12900.cycleSet`, `Papers.arxiv_2304_12900.CycleElem`,
  `Papers.arxiv_2304_12900.period`: the cycle `𝒳_{g, φ}` and its minimal positive period `n`.
* `Papers.arxiv_2304_12900.step`: the integer step action `i ∗ x = φ^i(x) * s_{g, φ}(i)`.
* `Papers.arxiv_2304_12900.zmodAction`: the free, transitive `ZMod n`-action `⊛` on `𝒳_{g, φ}`.
* `Papers.arxiv_2304_12900.sdlpGame`, `Papers.arxiv_2304_12900.sdlpAdv`,
  `Papers.arxiv_2304_12900.scdhTarget`: SDLP and SCDH problem formulations.

## Main results

* `Papers.arxiv_2304_12900.SemidirectAutProd.card_eq_mul` and `inv_eq`: Proposition 1.1.
* `Papers.arxiv_2304_12900.sMap_add`: Theorem `thm:addition-in-exps`.
* `Papers.arxiv_2304_12900.card_cycleElem_eq_period` and `cycleSet_eq_image_fin`:
  Theorem `cycle-structure`.
* `Papers.arxiv_2304_12900.zmodAction_free`, `zmodAction_transitive`, `cycleAddTorsor`:
  Theorem `thm:gp-action`.
* `Papers.arxiv_2304_12900.period_dvd_orderOf`: Theorem `thm:n-div`.
-/

public section

namespace Papers.arxiv_2304_12900

open Cslib.Crypto Cslib.Probability

/-! ### Section 1.1: The Semidirect Product `G ⋊ Φ` -/

/-- The semidirect product `G ⋊ Φ` for a group `G` and a subgroup `Φ ≤ MulAut G`, endowed with
the paper's multiplication `(g, φ) * (g', φ') = (φ'(g) * g', φ' * φ)` (Section 1.1, Definition,
`main.tex:205-209`). -/
@[ext]
structure SemidirectAutProd (G : Type*) [Group G] (Φ : Subgroup (MulAut G)) where
  /-- The group element component `g ∈ G`. -/
  fst : G
  /-- The automorphism component `φ ∈ Φ`. -/
  snd : Φ

namespace SemidirectAutProd

variable {G : Type*} [Group G] {Φ : Subgroup (MulAut G)}

instance : Mul (SemidirectAutProd G Φ) where
  mul x y := ⟨y.snd.1 x.fst * y.fst, y.snd * x.snd⟩

instance : One (SemidirectAutProd G Φ) where
  one := ⟨1, 1⟩

instance : Inv (SemidirectAutProd G Φ) where
  inv x := ⟨(x.snd⁻¹).1 x.fst⁻¹, x.snd⁻¹⟩

@[simp]
theorem mul_fst (x y : SemidirectAutProd G Φ) :
    (x * y).fst = y.snd.1 x.fst * y.fst := rfl

@[simp]
theorem mul_snd (x y : SemidirectAutProd G Φ) :
    (x * y).snd = y.snd * x.snd := rfl

@[simp]
theorem one_fst : (1 : SemidirectAutProd G Φ).fst = 1 := rfl

@[simp]
theorem one_snd : (1 : SemidirectAutProd G Φ).snd = 1 := rfl

@[simp]
theorem inv_fst (x : SemidirectAutProd G Φ) :
    x⁻¹.fst = (x.snd⁻¹).1 x.fst⁻¹ := rfl

@[simp]
theorem inv_snd (x : SemidirectAutProd G Φ) :
    x⁻¹.snd = x.snd⁻¹ := rfl

instance : Group (SemidirectAutProd G Φ) where
  mul_assoc a b c := by
    ext
    · simp only [mul_fst, mul_snd, Subgroup.coe_mul, MulAut.mul_apply, map_mul, mul_assoc]
    · simp only [mul_snd, mul_assoc]
  one_mul a := by
    ext
    · simp only [mul_fst, one_fst, map_one, one_mul]
    · simp only [mul_snd, one_snd, mul_one]
  mul_one a := by
    ext
    · simp only [mul_fst, one_fst, one_snd, OneMemClass.coe_one, MulAut.one_apply, mul_one]
    · simp only [mul_snd, one_snd, one_mul]
  inv_mul_cancel a := by
    ext
    · simp only [mul_fst, inv_fst, one_fst, Subgroup.coe_inv, MulAut.apply_inv_self,
        inv_mul_cancel]
    · simp only [mul_snd, inv_snd, one_snd, mul_inv_cancel]

instance : Inhabited (SemidirectAutProd G Φ) := ⟨1⟩

/-- Bijection between `SemidirectAutProd G Φ` and the product type `G × Φ`. -/
def equivProd : SemidirectAutProd G Φ ≃ G × Φ where
  toFun x := (x.fst, x.snd)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivProd_apply (x : SemidirectAutProd G Φ) : equivProd x = (x.fst, x.snd) := by rfl

@[simp]
theorem equivProd_symm_apply (x : G × Φ) : equivProd.symm x = ⟨x.1, x.2⟩ := by rfl

instance [DecidableEq G] [DecidableEq Φ] : DecidableEq (SemidirectAutProd G Φ) :=
  Equiv.decidableEq equivProd

instance [Fintype G] [Fintype Φ] : Fintype (SemidirectAutProd G Φ) :=
  Fintype.ofEquiv (G × Φ) equivProd.symm

instance [Finite G] [Finite Φ] : Finite (SemidirectAutProd G Φ) :=
  Finite.of_equiv (G × Φ) equivProd.symm

/-- Canonical group isomorphism between Mathlib's `SemidirectProduct G Φ Φ.subtype` and the
paper's `SemidirectAutProd G Φ`, given by `(g, φ) ↦ (φ⁻¹ g, φ⁻¹)`. -/
def mulEquivSemidirectProduct :
    SemidirectProduct G Φ Φ.subtype ≃* SemidirectAutProd G Φ where
  toFun x := ⟨(x.right⁻¹).1 x.left, x.right⁻¹⟩
  invFun y := ⟨(y.snd⁻¹).1 y.fst, y.snd⁻¹⟩
  left_inv x := by
    ext
    · simp only [inv_inv, Subgroup.coe_inv, MulAut.apply_inv_self]
    · simp only [inv_inv]
  right_inv y := by
    ext
    · simp only [inv_inv, Subgroup.coe_inv, MulAut.apply_inv_self]
    · simp only [inv_inv]
  map_mul' a b := by
    ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, mul_inv_rev,
        Subgroup.coe_mul, MulAut.mul_apply, map_mul, Subgroup.coe_subtype, Subgroup.coe_inv,
        MulAut.inv_apply_self, mul_fst]
    · simp only [SemidirectProduct.mul_right, mul_inv_rev, mul_snd]

/-- **Proposition 1.1(1)** (`main.tex:212-219`): for a finite group `G` and `Φ ≤ Aut(G)`,
the semidirect product `G ⋊ Φ` has cardinality `|G| * |Φ|`. -/
theorem card_eq_mul [Fintype G] [Fintype Φ] :
    Fintype.card (SemidirectAutProd G Φ) = Fintype.card G * Fintype.card Φ := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod]

/-- **Proposition 1.1(2)** (`main.tex:216-218`): for `(g, φ) ∈ G ⋊ Φ`,
`(g, φ)⁻¹ = (φ⁻¹(g⁻¹), φ⁻¹)`. -/
theorem inv_eq (g : G) (φ : Φ) :
    (⟨g, φ⟩ : SemidirectAutProd G Φ)⁻¹ = ⟨(φ⁻¹).1 g⁻¹, φ⁻¹⟩ := rfl

/-- The second coordinate of any natural power `(g, φ)^n` is `φ^n`. -/
@[simp]
theorem pow_snd (x : SemidirectAutProd G Φ) (n : ℕ) : (x ^ n).snd = x.snd ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, mul_snd, ih, pow_succ']

/-- The second coordinate of any integer power `(g, φ)^z` is `φ^z`. -/
@[simp]
theorem zpow_snd (x : SemidirectAutProd G Φ) (z : ℤ) : (x ^ z).snd = x.snd ^ z := by
  cases z with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, pow_snd]
  | negSucc n =>
    simp only [zpow_negSucc, inv_snd, pow_snd]

/-- Natural-power recursion for the first coordinate: `(x^(n+1)).fst = x.snd (x^n).fst * x.fst`. -/
theorem pow_succ_fst (x : SemidirectAutProd G Φ) (n : ℕ) :
    (x ^ (n + 1)).fst = x.snd.1 (x ^ n).fst * x.fst := by
  rw [pow_succ, mul_fst]

end SemidirectAutProd

/-! ### Section 2: The Sequence `s_{g, φ}`, Cycle `𝒳_{g, φ}`, Period `n`, and Group Action -/

/-- The full semidirect product `G ⋊ Aut(G)` (choosing `Φ = ⊤ ≤ MulAut G`). -/
abbrev FullSemidirect (G : Type*) [Group G] := SemidirectAutProd G (⊤ : Subgroup (MulAut G))

/-- Cardinality of `G ⋊ Aut(G)` equals `|G| · |Aut(G)|`. -/
theorem natCard_fullSemidirect (G : Type*) [Group G] :
    Nat.card (FullSemidirect G) = Nat.card G * Nat.card (MulAut G) := by
  rw [FullSemidirect, Nat.card_congr SemidirectAutProd.equivProd, Nat.card_prod,
    Nat.card_congr (Subgroup.topEquiv (G := MulAut G)).toEquiv]

section CycleAndAction

variable {G : Type*} [Group G]

/-- Construct an element `(g, φ)` of `G ⋊ Aut(G)`. -/
@[expose]
def mkFull (g : G) (φ : MulAut G) : FullSemidirect G :=
  ⟨g, ⟨φ, Subgroup.mem_top φ⟩⟩

@[simp]
theorem mkFull_fst (g : G) (φ : MulAut G) : (mkFull g φ).fst = g := rfl

@[simp]
theorem mkFull_snd_val (g : G) (φ : MulAut G) : (mkFull g φ).snd.1 = φ := rfl

/-- The exponent sequence `s_{g, φ} : ℤ → G` defined by `(g, φ)^x = (s_{g, φ}(x), φ^x)`
(Section 2, Definition, `main.tex:482-485`). -/
def sMap (g : G) (φ : MulAut G) (x : ℤ) : G :=
  ((mkFull g φ) ^ x).fst

/-- Fundamental defining property: `(g, φ)^x = (s_{g, φ}(x), φ^x)`. -/
theorem mkFull_zpow (g : G) (φ : MulAut G) (x : ℤ) :
    (mkFull g φ) ^ x = mkFull (sMap g φ x) (φ ^ x) := by
  ext
  · rfl
  · simp only [SemidirectAutProd.zpow_snd, Subgroup.coe_zpow, mkFull_snd_val]

@[simp]
theorem sMap_zero (g : G) (φ : MulAut G) : sMap g φ 0 = 1 := by rfl

@[simp]
theorem sMap_one (g : G) (φ : MulAut G) : sMap g φ 1 = g := by
  simp only [sMap, zpow_one, mkFull_fst]

/-- **Theorem `thm:addition-in-exps`** (`main.tex:496-499`): for all `i, j ∈ ℤ`,
`φ^j(s_{g, φ}(i)) * s_{g, φ}(j) = s_{g, φ}(i + j)`. -/
theorem sMap_add (g : G) (φ : MulAut G) (i j : ℤ) :
    (φ ^ j) (sMap g φ i) * sMap g φ j = sMap g φ (i + j) := by
  have h : (mkFull g φ) ^ (i + j) = (mkFull g φ) ^ i * (mkFull g φ) ^ j := zpow_add _ i j
  have hfst := congrArg SemidirectAutProd.fst h
  simp only [SemidirectAutProd.mul_fst, mkFull_zpow, mkFull_fst, mkFull_snd_val] at hfst
  exact hfst.symm

/-- Commuted addition formula: `φ^i(s_{g, φ}(j)) * s_{g, φ}(i) = s_{g, φ}(i + j)`. -/
theorem sMap_add_comm (g : G) (φ : MulAut G) (i j : ℤ) :
    (φ ^ i) (sMap g φ j) * sMap g φ i = sMap g φ (i + j) := by
  rw [add_comm, sMap_add]

/-- The cycle `𝒳_{g, φ} := { s_{g, φ}(i) : i ∈ ℤ }` as a set in `G`
(Section 2, Definition, `main.tex:489-493`). -/
def cycleSet (g : G) (φ : MulAut G) : Set G :=
  Set.range (sMap g φ)

/-- The subtype of elements of the cycle `𝒳_{g, φ}`. -/
abbrev CycleElem (g : G) (φ : MulAut G) := { x : G // x ∈ cycleSet g φ }

/-- Evaluate `s_{g, φ}(i)` as an element of the cycle `CycleElem g φ`. -/
def cycleOf (g : G) (φ : MulAut G) (i : ℤ) : CycleElem g φ :=
  ⟨sMap g φ i, ⟨i, rfl⟩⟩

@[simp]
theorem cycleOf_val (g : G) (φ : MulAut G) (i : ℤ) :
    (cycleOf g φ i).1 = sMap g φ i := by rfl

instance (g : G) (φ : MulAut G) : Inhabited (CycleElem g φ) :=
  ⟨cycleOf g φ 0⟩

/-- **Definition `def:step`** (`main.tex:512-515`): the integer step function
`∗ : ℤ × 𝒳_{g, φ} → 𝒳_{g, φ}`, given canonically by `i ∗ x = φ^i(x) * s_{g, φ}(i)`,
which satisfies `i ∗ s_{g, φ}(j) = φ^j(s_{g, φ}(i)) * s_{g, φ}(j) = s_{g, φ}(i + j)`. -/
def step (g : G) (φ : MulAut G) (i : ℤ) (x : CycleElem g φ) : CycleElem g φ :=
  ⟨(φ ^ i) x.1 * sMap g φ i, by
    rcases x.2 with ⟨j, hj⟩
    exact ⟨i + j, by rw [← hj, sMap_add_comm]⟩⟩

@[simp]
theorem step_val (g : G) (φ : MulAut G) (i : ℤ) (x : CycleElem g φ) :
    (step g φ i x).1 = (φ ^ i) x.1 * sMap g φ i := by rfl

/-- Step on `s_{g, φ}(j)` agrees verbatim with Definition `def:step`:
`i ∗ s_{g, φ}(j) = φ^j(s_{g, φ}(i)) * s_{g, φ}(j)`. -/
theorem step_cycleOf_val (g : G) (φ : MulAut G) (i j : ℤ) :
    (step g φ i (cycleOf g φ j)).1 = (φ ^ j) (sMap g φ i) * sMap g φ j := by
  rw [step_val, cycleOf_val, sMap_add_comm, sMap_add]

/-- Stepping `s_{g, φ}(j)` by `i` yields `s_{g, φ}(i + j)`. -/
@[simp]
theorem step_cycleOf (g : G) (φ : MulAut G) (i j : ℤ) :
    step g φ i (cycleOf g φ j) = cycleOf g φ (i + j) := by
  apply Subtype.ext
  rw [step_val, cycleOf_val, cycleOf_val, sMap_add_comm]

theorem step_zero (g : G) (φ : MulAut G) (x : CycleElem g φ) :
    step g φ 0 x = x := by
  rcases x with ⟨_, j, rfl⟩
  change step g φ 0 (cycleOf g φ j) = cycleOf g φ j
  rw [step_cycleOf, zero_add]

theorem step_add (g : G) (φ : MulAut G) (i j : ℤ) (x : CycleElem g φ) :
    step g φ (i + j) x = step g φ i (step g φ j x) := by
  rcases x with ⟨_, k, rfl⟩
  change step g φ (i + j) (cycleOf g φ k) = step g φ i (step g φ j (cycleOf g φ k))
  rw [step_cycleOf, step_cycleOf, step_cycleOf, add_assoc]

/-- If `s_{g, φ}(n) = 1`, then `s_{g, φ}(k * n) = 1` for every `k ∈ ℤ`. -/
theorem sMap_mul_eq_one {g : G} {φ : MulAut G} {n : ℤ} (hn : sMap g φ n = 1) (k : ℤ) :
    sMap g φ (k * n) = 1 := by
  have hnat : ∀ m : ℕ, sMap g φ ((m : ℤ) * n) = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← sMap_add, ih, hn, map_one, one_mul]
  cases k with
  | ofNat m => exact hnat m
  | negSucc m =>
    have hpos : sMap g φ (((m + 1 : ℕ) : ℤ) * n) = 1 := hnat (m + 1)
    have hneg : (Int.negSucc m) * n + ((m + 1 : ℕ) : ℤ) * n = 0 := by
      rw [Int.negSucc_eq]
      push_cast
      ring
    have hadd := sMap_add g φ ((Int.negSucc m) * n) (((m + 1 : ℕ) : ℤ) * n)
    rw [hneg, sMap_zero, hpos, mul_one] at hadd
    exact (φ ^ (((m + 1 : ℕ) : ℤ) * n)).injective (hadd.trans (map_one _).symm)

/-- If `s_{g, φ}(n) = 1`, then `s_{g, φ}` is `n`-periodic: `s_{g, φ}(k * n + j) = s_{g, φ}(j)`. -/
theorem sMap_add_mul_eq {g : G} {φ : MulAut G} {n : ℤ} (hn : sMap g φ n = 1) (k j : ℤ) :
    sMap g φ (k * n + j) = sMap g φ j := by
  rw [← sMap_add, sMap_mul_eq_one hn k, map_one, one_mul]

/-- Cancellation for `sMap`: `s_{g, φ}(i) = s_{g, φ}(j)` iff `s_{g, φ}(j - i) = 1`. -/
theorem sMap_eq_iff_sub (g : G) (φ : MulAut G) (i j : ℤ) :
    sMap g φ i = sMap g φ j ↔ sMap g φ (j - i) = 1 := by
  have hadd : (φ ^ i) (sMap g φ (j - i)) * sMap g φ i = sMap g φ j := by
    have := sMap_add g φ (j - i) i
    rwa [sub_add_cancel] at this
  constructor
  · intro hij
    rw [hij] at hadd
    have h1 : (φ ^ i) (sMap g φ (j - i)) = 1 := mul_right_cancel (hadd.trans (one_mul _).symm)
    exact (φ ^ i).injective (h1.trans (map_one _).symm)
  · intro hsub
    rw [hsub, map_one, one_mul] at hadd
    exact hadd

/-- For a finite group `G`, there exists a positive integer `m` with `s_{g, φ}(m) = 1`
(specifically `m = orderOf (g, φ)`). -/
theorem exists_pos_sMap_eq_one [Finite G] (g : G) (φ : MulAut G) :
    ∃ m : ℕ, 0 < m ∧ sMap g φ (m : ℤ) = 1 := by
  have hpos : 0 < orderOf (mkFull g φ) := orderOf_pos (mkFull g φ)
  refine ⟨orderOf (mkFull g φ), hpos, ?_⟩
  rw [sMap, zpow_natCast, pow_orderOf_eq_one, SemidirectAutProd.one_fst]

/-- The period `n` of `(g, φ)`: the smallest positive integer such that `s_{g, φ}(n) = 1`
(Section 2, Theorems `cycle-structure`, `thm:gp-action`, `thm:n-div`). -/
noncomputable def period [Finite G] (g : G) (φ : MulAut G) : ℕ := by
  classical
  exact Nat.find (exists_pos_sMap_eq_one g φ)

/-- Positivity of the period `period g φ > 0`. -/
theorem period_pos [Finite G] (g : G) (φ : MulAut G) : 0 < period g φ := by
  classical
  exact (Nat.find_spec (exists_pos_sMap_eq_one g φ)).1

instance period_neZero [Finite G] (g : G) (φ : MulAut G) : NeZero (period g φ) :=
  ⟨(period_pos g φ).ne'⟩

/-- `s_{g, φ}(period g φ) = 1`. -/
@[simp]
theorem sMap_period [Finite G] (g : G) (φ : MulAut G) :
    sMap g φ (period g φ : ℤ) = 1 := by
  classical
  exact (Nat.find_spec (exists_pos_sMap_eq_one g φ)).2

/-- Minimality of `period g φ`: no positive integer `k < period g φ` satisfies `s_{g, φ}(k) = 1`. -/
theorem period_le_of_sMap_eq_one [Finite G] {g : G} {φ : MulAut G} {k : ℕ}
    (hk : 0 < k) (hs : sMap g φ (k : ℤ) = 1) : period g φ ≤ k := by
  classical
  exact Nat.find_min' (exists_pos_sMap_eq_one g φ) ⟨hk, hs⟩

/-- Divisibility characterization: `s_{g, φ}(z) = 1` iff `(period g φ : ℤ) ∣ z`. -/
theorem sMap_eq_one_iff_dvd [Finite G] (g : G) (φ : MulAut G) (z : ℤ) :
    sMap g φ z = 1 ↔ (period g φ : ℤ) ∣ z := by
  set n := period g φ with hn_def
  have hn_pos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr (period_pos g φ)
  constructor
  · intro hz
    set q := z / (n : ℤ)
    set r := z % (n : ℤ)
    have hqr : z = q * (n : ℤ) + r := by
      have := Int.mul_ediv_add_emod z (n : ℤ)
      linarith [mul_comm (n : ℤ) q]
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg z hn_pos.ne'
    have hr_lt : r < (n : ℤ) := Int.emod_lt_of_pos z hn_pos
    have hsr : sMap g φ r = 1 := by
      rw [← sMap_add_mul_eq (sMap_period g φ) q r, ← hqr, hz]
    have hr_zero : r = 0 := by
      by_contra hne
      have hr_pos : 0 < r.toNat := by omega
      have hr_lt_nat : r.toNat < n := by omega
      have hsr_nat : sMap g φ (r.toNat : ℤ) = 1 := by
        rwa [Int.toNat_of_nonneg hr_nonneg]
      have hle := period_le_of_sMap_eq_one hr_pos hsr_nat
      omega
    exact ⟨q, by linarith⟩
  · rintro ⟨k, rfl⟩
    rw [mul_comm]
    exact sMap_mul_eq_one (sMap_period g φ) k

/-- Congruence characterization: `s_{g, φ}(i) = s_{g, φ}(j)` iff `i ≡ j [ZMOD period g φ]`. -/
theorem sMap_eq_iff_modeq [Finite G] (g : G) (φ : MulAut G) (i j : ℤ) :
    sMap g φ i = sMap g φ j ↔ (i : ZMod (period g φ)) = (j : ZMod (period g φ)) := by
  rw [sMap_eq_iff_sub, sMap_eq_one_iff_dvd, ← sub_eq_zero, ← Int.cast_sub,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ← dvd_neg, neg_sub]

/-- **Theorem `thm:n-div`** (`main.tex:571-573`): the period `n` of `(g, φ)` divides the order
of `(g, φ)` in `G ⋊ Aut(G)`. -/
theorem period_dvd_orderOf [Finite G] (g : G) (φ : MulAut G) :
    period g φ ∣ orderOf (mkFull g φ) := by
  have hs : sMap g φ (orderOf (mkFull g φ) : ℤ) = 1 := by
    rw [sMap, zpow_natCast, pow_orderOf_eq_one, SemidirectAutProd.one_fst]
  have hdvd : (period g φ : ℤ) ∣ (orderOf (mkFull g φ) : ℤ) :=
    (sMap_eq_one_iff_dvd g φ _).mp hs
  exact Int.ofNat_dvd.mp hdvd

/-- Canonical bijection `ZMod (period g φ) ≃ CycleElem g φ` sending `[i]_n ↦ s_{g, φ}(i)`. -/
noncomputable def zmodEquivCycle [Finite G] (g : G) (φ : MulAut G) :
    ZMod (period g φ) ≃ CycleElem g φ :=
  Equiv.ofBijective (fun z => cycleOf g φ (z.val : ℤ))
    ⟨by
      intro a b hab
      have hval : sMap g φ (a.val : ℤ) = sMap g φ (b.val : ℤ) := congrArg Subtype.val hab
      rw [sMap_eq_iff_modeq] at hval
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hval,
    by
      rintro ⟨_, i, rfl⟩
      refine ⟨(i : ZMod (period g φ)), Subtype.ext ?_⟩
      change sMap g φ (((i : ZMod (period g φ)).val : ℤ)) = sMap g φ i
      rw [sMap_eq_iff_modeq]
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]⟩

theorem zmodEquivCycle_intCast [Finite G] (g : G) (φ : MulAut G) (i : ℤ) :
    zmodEquivCycle g φ (i : ZMod (period g φ)) = cycleOf g φ i := by
  apply Subtype.ext
  change sMap g φ (((i : ZMod (period g φ)).val : ℤ)) = sMap g φ i
  rw [sMap_eq_iff_modeq]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

noncomputable instance cycleElemFintype [Finite G] (g : G) (φ : MulAut G) :
    Fintype (CycleElem g φ) :=
  Fintype.ofEquiv (ZMod (period g φ)) (zmodEquivCycle g φ)

/-- **Theorem `cycle-structure` (cardinality)** (`main.tex:526-529`):
`|𝒳_{g, φ}| = n`, where `n` is the smallest positive integer with `s_{g, φ}(n) = 1`. -/
theorem card_cycleElem_eq_period [Finite G] (g : G) (φ : MulAut G) :
    Fintype.card (CycleElem g φ) = period g φ := by
  rw [← Fintype.card_congr (zmodEquivCycle g φ), ZMod.card]

/-- **Theorem `cycle-structure` (explicit listing)** (`main.tex:526-529`):
`𝒳_{g, φ} = { s_{g, φ}(k) : 0 ≤ k < n }`, with all `n` values distinct. -/
theorem cycleSet_eq_image_fin [Finite G] (g : G) (φ : MulAut G) :
    cycleSet g φ = Set.range (fun k : Fin (period g φ) => sMap g φ (k.1 : ℤ)) ∧
      Function.Injective (fun k : Fin (period g φ) => sMap g φ (k.1 : ℤ)) := by
  constructor
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨⟨(i : ZMod (period g φ)).val, ZMod.val_lt _⟩, ?_⟩
      rw [sMap_eq_iff_modeq]
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    · rintro ⟨k, rfl⟩
      exact ⟨(k.1 : ℤ), rfl⟩
  · intro a b hab
    rw [sMap_eq_iff_modeq] at hab
    have hnat : (a.1 : ZMod (period g φ)) = (b.1 : ZMod (period g φ)) := by
      simpa only [Int.cast_natCast] using hab
    have hval := congrArg ZMod.val hnat
    rw [ZMod.val_natCast_of_lt a.2, ZMod.val_natCast_of_lt b.2] at hval
    exact Fin.ext hval

/-- The period `n` is bounded above by `|G|`, since `𝒳_{g, φ} ⊆ G` has cardinality `n`. -/
theorem period_le_card [Fintype G] (g : G) (φ : MulAut G) :
    period g φ ≤ Fintype.card G := by
  rw [← card_cycleElem_eq_period g φ]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

/-- The group action `⊛ : ℤ_n × 𝒳_{g, φ} → 𝒳_{g, φ}` of Theorem `thm:gp-action`
(`main.tex:545-552`), given by `[i]_n ⊛ x = i ∗ x`. -/
noncomputable def zmodAction [Finite G] (g : G) (φ : MulAut G)
    (a : ZMod (period g φ)) (x : CycleElem g φ) : CycleElem g φ :=
  step g φ (a.val : ℤ) x

/-- Compatibility with integer step: `[i]_n ⊛ s_{g, φ}(j) = i ∗ s_{g, φ}(j) = s_{g, φ}(i + j)`. -/
theorem zmodAction_intCast_cycleOf [Finite G] (g : G) (φ : MulAut G) (i j : ℤ) :
    zmodAction g φ (i : ZMod (period g φ)) (cycleOf g φ j) = cycleOf g φ (i + j) := by
  apply Subtype.ext
  change (step g φ ((i : ZMod (period g φ)).val : ℤ) (cycleOf g φ j)).1 = sMap g φ (i + j)
  rw [step_cycleOf, cycleOf_val, sMap_eq_iff_modeq]
  simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Action formula in terms of the bijection `zmodEquivCycle`:
`a ⊛ zmodEquivCycle b = zmodEquivCycle (a + b)`. -/
theorem zmodAction_zmodEquivCycle [Finite G] (g : G) (φ : MulAut G)
    (a b : ZMod (period g φ)) :
    zmodAction g φ a (zmodEquivCycle g φ b) = zmodEquivCycle g φ (a + b) := by
  have ha : ((a.val : ℤ) : ZMod (period g φ)) = a := by simp
  have hb : ((b.val : ℤ) : ZMod (period g φ)) = b := by simp
  conv_lhs => rw [← ha, ← hb, zmodEquivCycle_intCast]
  rw [zmodAction_intCast_cycleOf, ← zmodEquivCycle_intCast, Int.cast_add, ha, hb]

/-- `AddAction` instance realizing `⊛ : ℤ_n × 𝒳_{g, φ} → 𝒳_{g, φ}` (Theorem `thm:gp-action`). -/
noncomputable instance cycleAddAction [Finite G] (g : G) (φ : MulAut G) :
    AddAction (ZMod (period g φ)) (CycleElem g φ) where
  vadd := zmodAction g φ
  zero_vadd x := by
    obtain ⟨b, rfl⟩ := (zmodEquivCycle g φ).surjective x
    change zmodAction g φ 0 (zmodEquivCycle g φ b) = zmodEquivCycle g φ b
    rw [zmodAction_zmodEquivCycle, zero_add]
  add_vadd a b x := by
    obtain ⟨c, rfl⟩ := (zmodEquivCycle g φ).surjective x
    change zmodAction g φ (a + b) (zmodEquivCycle g φ c) =
      zmodAction g φ a (zmodAction g φ b (zmodEquivCycle g φ c))
    rw [zmodAction_zmodEquivCycle, zmodAction_zmodEquivCycle, zmodAction_zmodEquivCycle, add_assoc]

@[simp]
theorem vadd_eq_zmodAction [Finite G] (g : G) (φ : MulAut G)
    (a : ZMod (period g φ)) (x : CycleElem g φ) :
    a +ᵥ x = zmodAction g φ a x := rfl

/-- **Theorem `thm:gp-action` (freeness)** (`main.tex:545-552`):
if `a ⊛ x = b ⊛ x` for some `x ∈ 𝒳_{g, φ}`, then `a = b`. -/
theorem zmodAction_free [Finite G] (g : G) (φ : MulAut G)
    {a b : ZMod (period g φ)} {x : CycleElem g φ}
    (h : a +ᵥ x = b +ᵥ x) : a = b := by
  obtain ⟨c, rfl⟩ := (zmodEquivCycle g φ).surjective x
  simp only [vadd_eq_zmodAction, zmodAction_zmodEquivCycle] at h
  exact add_right_cancel ((zmodEquivCycle g φ).injective h)

/-- Point-stabilizer form of freeness: `a ⊛ x = x → a = 0`. -/
theorem zmodAction_eq_self_iff [Finite G] (g : G) (φ : MulAut G)
    (a : ZMod (period g φ)) (x : CycleElem g φ) :
    a +ᵥ x = x ↔ a = 0 := by
  constructor
  · intro h
    exact zmodAction_free g φ (h.trans (zero_vadd _ x).symm)
  · rintro rfl
    exact zero_vadd _ x

/-- **Theorem `thm:gp-action` (transitivity)** (`main.tex:545-552`):
for any `x, y ∈ 𝒳_{g, φ}`, there exists a unique `a ∈ ℤ_n` with `a ⊛ x = y`. -/
theorem zmodAction_transitive [Finite G] (g : G) (φ : MulAut G) :
    AddAction.IsPretransitive (ZMod (period g φ)) (CycleElem g φ) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := (zmodEquivCycle g φ).surjective x
  obtain ⟨b, rfl⟩ := (zmodEquivCycle g φ).surjective y
  refine ⟨b - a, ?_⟩
  simp only [vadd_eq_zmodAction, zmodAction_zmodEquivCycle, sub_add_cancel]

/-- **Theorem `thm:gp-action` (unique difference / `AddTorsor`)**: the free transitive action
endows `𝒳_{g, φ}` with a canonical `AddTorsor (ZMod (period g φ))` structure. -/
noncomputable instance cycleAddTorsor [Finite G] (g : G) (φ : MulAut G) :
    AddTorsor (ZMod (period g φ)) (CycleElem g φ) where
  vsub x y := (zmodEquivCycle g φ).symm x - (zmodEquivCycle g φ).symm y
  vsub_vadd' x y := by
    obtain ⟨a, rfl⟩ := (zmodEquivCycle g φ).surjective x
    obtain ⟨b, rfl⟩ := (zmodEquivCycle g φ).surjective y
    simp only [Equiv.symm_apply_apply, vadd_eq_zmodAction, zmodAction_zmodEquivCycle,
      sub_add_cancel]
  vadd_vsub' a x := by
    obtain ⟨b, rfl⟩ := (zmodEquivCycle g φ).surjective x
    simp only [vadd_eq_zmodAction, zmodAction_zmodEquivCycle, Equiv.symm_apply_apply,
      add_sub_cancel_right]

/-- Action by `a` on `CycleElem g φ` is bijective. -/
theorem zmodAction_bijective_right [Finite G] (g : G) (φ : MulAut G) (x : CycleElem g φ) :
    Function.Bijective (fun a : ZMod (period g φ) => a +ᵥ x) := by
  refine ⟨fun a b h => zmodAction_free g φ h, fun y => ?_⟩
  exact ⟨y -ᵥ x, vsub_vadd y x⟩

end CycleAndAction

/-! ### Sections 2.1 and 4.2: SDLP and SCDH -/

section ComputationalProblems

variable {G : Type} [Group G] [Finite G]

/-- The Semidirect Discrete Logarithm Problem (SDLP) attack game (Section 2.1, `main.tex:586-590`):
sample a uniform secret `x ∈ ℤ_n`, pass `s_{g, φ}(x) = x ⊛ 1 ∈ 𝒳_{g, φ}` to the adversary `A`,
and win iff `A` outputs `x`. -/
noncomputable def sdlpGame (g : G) (φ : MulAut G)
    (A : CycleElem g φ → PMF (ZMod (period g φ))) : Game := do
  let x ← PMF.uniformOfFintype (ZMod (period g φ))
  let x' ← A (x +ᵥ cycleOf g φ 0)
  return decide (x' = x)

/-- Unfolding equation for `sdlpGame` in terms of `PMF.bind`. -/
theorem sdlpGame_eq_bind (g : G) (φ : MulAut G)
    (A : CycleElem g φ → PMF (ZMod (period g φ))) :
    sdlpGame g φ A = (PMF.uniformOfFintype (ZMod (period g φ))).bind fun x =>
      (A (x +ᵥ cycleOf g φ 0)).bind fun x' => PMF.pure (decide (x' = x)) := by
  rfl

/-- The advantage `sdlp-adv(A, (g, φ))` of an adversary `A` in the SDLP game. -/
noncomputable def sdlpAdv (g : G) (φ : MulAut G)
    (A : CycleElem g φ → PMF (ZMod (period g φ))) : ℝ :=
  Game.succProbability (sdlpGame g φ A)

/-- Real-valued characterization of `sdlpAdv` via `Game.succProbability`. -/
theorem sdlpAdv_eq_succProbability (g : G) (φ : MulAut G)
    (A : CycleElem g φ → PMF (ZMod (period g φ))) :
    sdlpAdv g φ A = (Game.succProbability (sdlpGame g φ A) : ℝ) := by
  rfl

theorem sdlpAdv_nonneg (g : G) (φ : MulAut G)
    (A : CycleElem g φ → PMF (ZMod (period g φ))) :
    0 ≤ sdlpAdv g φ A :=
  NNReal.coe_nonneg _

/-- The target value `s_{g, φ}(x + y)` of the Semidirect Computational Diffie–Hellman problem
(SCDH, Section 4.2, `main.tex:942-944`), expressed via the group action on `𝒳_{g, φ}`. -/
noncomputable def scdhTarget (g : G) (φ : MulAut G) (x y : ZMod (period g φ)) :
    CycleElem g φ :=
  (x + y) +ᵥ cycleOf g φ 0

/-- Given a solution `x` to SDLP for `s_{g, φ}(x)` and the second challenge `s_{g, φ}(y)`,
one immediately computes the SCDH target `s_{g, φ}(x + y) = x ⊛ s_{g, φ}(y)`
(Section 4.2, `main.tex:946`). -/
theorem scdh_of_sdlp (g : G) (φ : MulAut G) (x y : ZMod (period g φ)) :
    x +ᵥ (y +ᵥ cycleOf g φ 0) = scdhTarget g φ x y := by
  rw [scdhTarget, add_vadd]

end ComputationalProblems

end Papers.arxiv_2304_12900
