module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Laakkonen, Konstantinos
   Meichanetzidis, John van de Wetering, "Picturing Counting Reductions with the ZH-Calculus",
   arXiv:2304.02524, https://arxiv.org/abs/2304.02524, DOI: https://doi.org/10.4204/EPTCS.384.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Core Definitions and Tensor Identities for Counting Reductions with the ZH-Calculus

This module establishes the foundational mathematical definitions and core algebraic, cyclotomic,
and tensor identities underlying graphical counting reductions in the ZH- and ZW-calculi.

## Main declarations

- **ZH-calculus tensor semantics**: `zSpiderTensor`, `hBoxTensor`, `xSpiderTensor`, with
  `@[simp, grind =]` evaluation lemmas on `0`, `1`, `2`, and `3` legs.
- **Scalar ZH-diagrams and fragments**: `ZHGenKind`, `ZHNode`, `ZHDiagram`, `ZHDiagram.eval`,
  `ZHDiagram.InFragment`, syntactic fragment diagrams `ZHFragNode`, `ZHFragDiagram`,
  `ZHFragDiagram.toZHDiagram`, `toZHDiagram_inFragment`, and prefix-free encoding
  `encodeZHFragDiagram` (`encodeZHFragDiagram_injective`).
- **Cyclotomic basis representation**: `evalCyclo`, `evalCyclo_injective`, `encodeCyclo`, and
  `encodeCyclo_injective`.
- **Core tensor and gadget identities**: `hbox_pi_split`, `xspider_three_tseytin`,
  `xspider_three_pi_tseytin`, and `hbox_copy_identity`.
- **Fibonacci modular identities**: `fib_coprime_prev`, `exists_fib_dvd`,
  `fib_eq_floor_goldenRatio`, `posChainCount`, and `posChainCount_mod_eq`.
- **ZW-calculus tensors and gadgets**: `wSpiderTensor`, `zwZSpiderTensor`, `zw_z3_gadget_eq`,
  `zw_diag12_gadget_eq`, and `zw_z1_merge_gadget_eq`.
- **Clause-gadget cycle-cover algebra**: `permClauseGadgetMatrix`, `permClauseGadgetWeight`,
  `permClauseGadgetWeight_spec`, `varSlots`, and `monTwoSAT_gadget_prod_spec`.

## Source correspondence

- `zSpiderTensor`, `hBoxTensor`, `xSpiderTensor`: `§1.2` (`arXiv:2304.02524`).
- `ZHDiagram`, `ZHDiagram.InFragment`, `ZHFragDiagram`, `evalCyclo_injective`: `§3`
  (Definitions 1–3).
- `hbox_pi_split`: `Lemma 2`.
- `xspider_three_tseytin`: `Lemma 6`.
- `hbox_copy_identity`: `Lemma 7`.
- `fib_coprime_prev`, `exists_fib_dvd`, `fib_eq_floor_goldenRatio`, `posChainCount_mod_eq`:
  `Appendix B` (`Lemmas 9–12`, , ,
  , ).
- `wSpiderTensor`, `zwZSpiderTensor`, `zw_z3_gadget_eq`, `zw_diag12_gadget_eq`,
  `zw_z1_merge_gadget_eq`: `§5`.
- `permClauseGadgetWeight_spec`, `monTwoSAT_gadget_prod_spec`: `Appendix D` (`Lemma 15`,
  ).
-/

public section

namespace Papers.arxiv_2304_02524

open scoped BigOperators Polynomial

private lemma cexp_I_pi : Complex.exp (Complex.I * Real.pi) = -1 := by
  rw [mul_comm]
  exact Complex.exp_pi_mul_I

/-! ### Section 1: ZH-Calculus Tensor Semantics -/

/-- Tensor semantics of an `n`-legged ZH-calculus Z-spider with real phase `α`. -/
@[expose]
noncomputable def zSpiderTensor (n : ℕ) (α : ℝ) (x : Fin n → Bool) : ℂ :=
  (if ∀ j, x j = false then 1 else 0) +
    (if ∀ j, x j = true then Complex.exp (Complex.I * α) else 0)

theorem zSpiderTensor_eq_ite (n : ℕ) (α : ℝ) (x : Fin n → Bool) :
    zSpiderTensor n α x = (if ∀ j, x j = false then 1 else 0) +
      (if ∀ j, x j = true then Complex.exp (Complex.I * α) else 0) := rfl

@[simp, grind =]
theorem zSpiderTensor_zero (α : ℝ) (x : Fin 0 → Bool) :
    zSpiderTensor 0 α x = 1 + Complex.exp (Complex.I * α) := by
  simp [zSpiderTensor]

@[simp, grind =]
theorem zSpiderTensor_one (α : ℝ) (x : Fin 1 → Bool) :
    zSpiderTensor 1 α x = if x 0 then Complex.exp (Complex.I * α) else 1 := by
  simp only [zSpiderTensor, Fin.forall_fin_one]
  cases x 0 <;> simp

@[simp, grind =]
theorem zSpiderTensor_two (α : ℝ) (x : Fin 2 → Bool) :
    zSpiderTensor 2 α x =
      if x 0 = x 1 then (if x 0 then Complex.exp (Complex.I * α) else 1) else 0 := by
  simp only [zSpiderTensor, Fin.forall_fin_two]
  cases x 0 <;> cases x 1 <;> simp

@[simp, grind =]
theorem zSpiderTensor_three (α : ℝ) (x : Fin 3 → Bool) :
    zSpiderTensor 3 α x =
      if x 0 = x 1 ∧ x 1 = x 2 then
        (if x 0 then Complex.exp (Complex.I * α) else 1)
      else 0 := by
  simp only [zSpiderTensor, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp_all

/-- Tensor semantics of an `n`-legged ZH-calculus H-box with complex label `a`. -/
@[expose]
def hBoxTensor (n : ℕ) (a : ℂ) (x : Fin n → Bool) : ℂ :=
  if ∀ j, x j = true then a else 1

theorem hBoxTensor_eq_ite (n : ℕ) (a : ℂ) (x : Fin n → Bool) :
    hBoxTensor n a x = if ∀ j, x j = true then a else 1 := rfl

@[simp, grind =]
theorem hBoxTensor_zero (a : ℂ) (x : Fin 0 → Bool) :
    hBoxTensor 0 a x = a := by
  simp [hBoxTensor]

@[simp, grind =]
theorem hBoxTensor_one (a : ℂ) (x : Fin 1 → Bool) :
    hBoxTensor 1 a x = if x 0 then a else 1 := by
  simp only [hBoxTensor, Fin.forall_fin_one]

@[simp, grind =]
theorem hBoxTensor_two (a : ℂ) (x : Fin 2 → Bool) :
    hBoxTensor 2 a x = if x 0 && x 1 then a else 1 := by
  simp only [hBoxTensor, Fin.forall_fin_two]
  cases x 0 <;> cases x 1 <;> simp

@[simp, grind =]
theorem hBoxTensor_three (a : ℂ) (x : Fin 3 → Bool) :
    hBoxTensor 3 a x = if x 0 && x 1 && x 2 then a else 1 := by
  simp only [hBoxTensor, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp_all

/-- Tensor semantics of an `n`-legged ZH-calculus X-spider with real phase `α`. -/
@[expose]
noncomputable def xSpiderTensor (n : ℕ) (α : ℝ) (x : Fin n → Bool) : ℂ :=
  (1 / 2 : ℂ) *
    (1 + Complex.exp (Complex.I * α) *
      (-1 : ℂ) ^ (Finset.univ.filter fun j ↦ x j = true).card)

theorem xSpiderTensor_eq_card (n : ℕ) (α : ℝ) (x : Fin n → Bool) :
    xSpiderTensor n α x = (1 / 2 : ℂ) *
      (1 + Complex.exp (Complex.I * α) *
        (-1 : ℂ) ^ (Finset.univ.filter fun j ↦ x j = true).card) := rfl

@[simp, grind =]
theorem xSpiderTensor_zero (α : ℝ) (x : Fin 0 → Bool) :
    xSpiderTensor 0 α x = (1 / 2 : ℂ) * (1 + Complex.exp (Complex.I * α)) := by
  simp [xSpiderTensor]

private lemma filter_fin1_card (x : Fin 1 → Bool) :
    (Finset.univ.filter fun j : Fin 1 ↦ x j = true).card = if x 0 = true then 1 else 0 :=
  by rw [Finset.card_filter, Fin.sum_univ_one]

private lemma filter_fin2_card (x : Fin 2 → Bool) :
    (Finset.univ.filter fun j : Fin 2 ↦ x j = true).card =
      (if x 0 = true then 1 else 0) + (if x 1 = true then 1 else 0) :=
  by rw [Finset.card_filter, Fin.sum_univ_two]

private lemma filter_fin3_card (x : Fin 3 → Bool) :
    (Finset.univ.filter fun j : Fin 3 ↦ x j = true).card =
      (if x 0 = true then 1 else 0) + (if x 1 = true then 1 else 0) +
        (if x 2 = true then 1 else 0) :=
  by rw [Finset.card_filter, Fin.sum_univ_three, add_assoc]

@[simp, grind =]
theorem xSpiderTensor_one_zero (x : Fin 1 → Bool) :
    xSpiderTensor 1 0 x = if x 0 then 0 else 1 := by
  rw [xSpiderTensor, filter_fin1_card]
  cases x 0 <;> simp; norm_num

@[simp, grind =]
theorem xSpiderTensor_one_pi (x : Fin 1 → Bool) :
    xSpiderTensor 1 Real.pi x = if x 0 then 1 else 0 := by
  rw [xSpiderTensor, filter_fin1_card, cexp_I_pi]
  cases x 0 <;> simp; norm_num

@[simp, grind =]
theorem xSpiderTensor_two_zero (x : Fin 2 → Bool) :
    xSpiderTensor 2 0 x = if x 0 = x 1 then 1 else 0 := by
  rw [xSpiderTensor, filter_fin2_card]
  cases x 0 <;> cases x 1 <;> simp <;> norm_num

@[simp, grind =]
theorem xSpiderTensor_two_pi (x : Fin 2 → Bool) :
    xSpiderTensor 2 Real.pi x = if x 0 != x 1 then 1 else 0 := by
  rw [xSpiderTensor, filter_fin2_card, cexp_I_pi]
  cases x 0 <;> cases x 1 <;> simp <;> norm_num

@[simp, grind =]
theorem xSpiderTensor_three_zero (x : Fin 3 → Bool) :
    xSpiderTensor 3 0 x = if (x 0 != (x 1 != x 2)) then 0 else 1 := by
  rw [xSpiderTensor, filter_fin3_card]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> simp <;> norm_num

@[simp, grind =]
theorem xSpiderTensor_three_pi (x : Fin 3 → Bool) :
    xSpiderTensor 3 Real.pi x = if (x 0 != (x 1 != x 2)) then 1 else 0 := by
  rw [xSpiderTensor, filter_fin3_card, cexp_I_pi]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> simp <;> norm_num

/-! ### Section 2: Scalar ZH-Diagrams, Fragments `ZH_{π/2^k}`, and Cyclotomic Basis -/

/-- Generator kind in a ZH-diagram: Z-spider, X-spider, or H-box. -/
inductive ZHGenKind : Type
  | zSpider (phase : ℝ)
  | xSpider (phase : ℝ)
  | hBox (label : ℂ)

/-- Tensor evaluation of a ZH-generator on `n` Boolean wire assignments. -/
@[expose]
noncomputable def ZHGenKind.eval : ZHGenKind → (n : ℕ) → (Fin n → Bool) → ℂ
  | .zSpider α, n, x => zSpiderTensor n α x
  | .xSpider α, n, x => xSpiderTensor n α x
  | .hBox a, n, x => hBoxTensor n a x

@[simp, grind =]
theorem ZHGenKind.eval_zSpider (α : ℝ) (n : ℕ) (x : Fin n → Bool) :
    (ZHGenKind.zSpider α).eval n x = zSpiderTensor n α x :=
  rfl

@[simp, grind =]
theorem ZHGenKind.eval_xSpider (α : ℝ) (n : ℕ) (x : Fin n → Bool) :
    (ZHGenKind.xSpider α).eval n x = xSpiderTensor n α x :=
  rfl

@[simp, grind =]
theorem ZHGenKind.eval_hBox (a : ℂ) (n : ℕ) (x : Fin n → Bool) :
    (ZHGenKind.hBox a).eval n x = hBoxTensor n a x :=
  rfl

/-- A node in a scalar ZH-diagram with `numWires` internal wires. -/
@[ext]
structure ZHNode (numWires : ℕ) : Type where
  /-- The generator type and parameter of this node. -/
  kind : ZHGenKind
  /-- The ordered list of internal wires attached to this node's legs. -/
  legs : List (Fin numWires)

/-- Tensor evaluation of a ZH-node under a global wire assignment `σ`. -/
@[expose]
noncomputable def ZHNode.eval {numWires : ℕ} (nd : ZHNode numWires) (σ : Fin numWires → Bool) : ℂ :=
  nd.kind.eval nd.legs.length (fun i ↦ σ nd.legs[i])

@[simp] theorem ZHNode.eval_mk {W : ℕ} (k : ZHGenKind) (legs : List (Fin W)) (σ : Fin W → Bool) :
    (⟨k, legs⟩ : ZHNode W).eval σ = k.eval legs.length (fun i ↦ σ legs[i]) := rfl

theorem ZHNode.eval_eq_kind {W : ℕ} (nd : ZHNode W) (σ : Fin W → Bool) :
    nd.eval σ = nd.kind.eval nd.legs.length (fun i ↦ σ nd.legs[i]) := rfl

/-- A scalar ZH-diagram represented as a closed tensor network over `numWires` wires. -/
@[ext]
structure ZHDiagram : Type where
  /-- Total number of contracted internal wires in the diagram. -/
  numWires : ℕ
  /-- List of generator nodes in the diagram. -/
  nodes : List (ZHNode numWires)

/-- Scalar complex value obtained by contracting all internal wires of a ZH-diagram. -/
@[expose]
noncomputable def ZHDiagram.eval (D : ZHDiagram) : ℂ :=
  ∑ σ : Fin D.numWires → Bool, (D.nodes.map fun nd ↦ nd.eval σ).prod

theorem ZHDiagram.eval_eq_sum (D : ZHDiagram) :
    D.eval = ∑ σ : Fin D.numWires → Bool, (D.nodes.map fun nd ↦ nd.eval σ).prod := rfl

/-- Membership of a ZH-generator in the fragment `ZH_{π / 2^k}`. -/
@[expose]
def ZHGenKind.InFragment (k : ℕ) : ZHGenKind → Prop
  | .zSpider α => ∃ m : ℤ, α = (m : ℝ) * Real.pi / (2 ^ k : ℝ)
  | .xSpider α => α = 0 ∨ α = Real.pi
  | .hBox a => a = 0 ∨ a = -1

@[simp, grind =]
theorem ZHGenKind.inFragment_zSpider (k : ℕ) (α : ℝ) :
    (ZHGenKind.zSpider α).InFragment k ↔ ∃ m : ℤ, α = (m : ℝ) * Real.pi / (2 ^ k : ℝ) :=
  Iff.rfl

@[simp, grind =]
theorem ZHGenKind.inFragment_xSpider (k : ℕ) (α : ℝ) :
    (ZHGenKind.xSpider α).InFragment k ↔ α = 0 ∨ α = Real.pi :=
  Iff.rfl

@[simp, grind =]
theorem ZHGenKind.inFragment_hBox (k : ℕ) (a : ℂ) :
    (ZHGenKind.hBox a).InFragment k ↔ a = 0 ∨ a = -1 :=
  Iff.rfl

/-- Membership of a scalar ZH-diagram in the fragment `ZH_{π / 2^k}`. -/
@[expose]
def ZHDiagram.InFragment (k : ℕ) (D : ZHDiagram) : Prop :=
  ∀ nd ∈ D.nodes, nd.kind.InFragment k

/-- Syntactic node in the fragment `ZH_{π / 2^k}`. -/
inductive ZHFragNode (k : ℕ) (numWires : ℕ) : Type
  | zSpider (legs : List (Fin numWires)) (m : ℤ)
  | xSpider (legs : List (Fin numWires)) (isPi : Bool)
  | hBox (legs : List (Fin numWires)) (isNegOne : Bool)
  deriving DecidableEq

/-- Syntactic scalar diagram in the fragment `ZH_{π / 2^k}`. -/
@[ext]
structure ZHFragDiagram (k : ℕ) : Type where
  /-- Total number of contracted internal wires in the diagram. -/
  numWires : ℕ
  /-- List of fragment-restricted generator nodes. -/
  nodes : List (ZHFragNode k numWires)
  deriving DecidableEq

/-- Semantic embedding of a syntactic fragment node into `ZHNode`. -/
@[expose]
noncomputable def ZHFragNode.toZHNode {k numWires : ℕ} :
    ZHFragNode k numWires → ZHNode numWires
  | .zSpider legs m => ⟨.zSpider ((m : ℝ) * Real.pi / (2 ^ k : ℝ)), legs⟩
  | .xSpider legs isPi => ⟨.xSpider (if isPi then Real.pi else 0), legs⟩
  | .hBox legs isNegOne => ⟨.hBox (if isNegOne then -1 else 0), legs⟩

@[simp] theorem ZHFragNode.toZHNode_zSpider {k W : ℕ} (legs : List (Fin W)) (m : ℤ) :
    (ZHFragNode.zSpider legs m : ZHFragNode k W).toZHNode =
      ⟨.zSpider ((m : ℝ) * Real.pi / (2 ^ k : ℝ)), legs⟩ := rfl

@[simp] theorem ZHFragNode.toZHNode_xSpider {k W : ℕ} (legs : List (Fin W)) (isPi : Bool) :
    (ZHFragNode.xSpider legs isPi : ZHFragNode k W).toZHNode =
      ⟨.xSpider (if isPi then Real.pi else 0), legs⟩ := rfl

@[simp] theorem ZHFragNode.toZHNode_hBox {k W : ℕ} (legs : List (Fin W)) (isNegOne : Bool) :
    (ZHFragNode.hBox legs isNegOne : ZHFragNode k W).toZHNode =
      ⟨.hBox (if isNegOne then -1 else 0), legs⟩ := rfl

/-- Semantic embedding of a syntactic fragment diagram into `ZHDiagram`. -/
@[expose]
noncomputable def ZHFragDiagram.toZHDiagram {k : ℕ} (D : ZHFragDiagram k) : ZHDiagram :=
  ⟨D.numWires, D.nodes.map ZHFragNode.toZHNode⟩

theorem ZHFragDiagram.toZHDiagram_eq {k : ℕ} (D : ZHFragDiagram k) :
    D.toZHDiagram = ⟨D.numWires, D.nodes.map ZHFragNode.toZHNode⟩ := rfl

@[simp] theorem ZHFragDiagram.toZHDiagram_numWires {k : ℕ} (D : ZHFragDiagram k) :
    D.toZHDiagram.numWires = D.numWires := rfl

@[simp] theorem ZHFragDiagram.toZHDiagram_nodes {k : ℕ} (D : ZHFragDiagram k) :
    D.toZHDiagram.nodes = D.nodes.map ZHFragNode.toZHNode := rfl

/-- Every syntactic diagram in `ZHFragDiagram k` belongs to the fragment `ZH_{π / 2^k}`. -/
theorem toZHDiagram_inFragment (k : ℕ) (D : ZHFragDiagram k) :
    D.toZHDiagram.InFragment k := by
  intro nd hnd
  obtain ⟨fnd, _, hnd'⟩ := List.mem_map.mp hnd
  rw [← hnd']
  cases fnd with
  | zSpider legs m => exact ⟨m, rfl⟩
  | xSpider legs isPi => cases isPi <;> simp [ZHFragNode.toZHNode]
  | hBox legs isNegOne => cases isNegOne <;> simp [ZHFragNode.toZHNode]

private def PrefixFree {α : Type*} (f : α → List Bool) : Prop :=
  ∀ a b r₁ r₂, f a ++ r₁ = f b ++ r₂ → a = b ∧ r₁ = r₂

private def encodeNat (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

private lemma encodeNat_prefixFree : PrefixFree encodeNat := by
  intro a
  induction a with
  | zero =>
    intro b r₁ r₂ h
    cases b with
    | zero =>
      simp only [encodeNat, List.replicate_zero, List.nil_append, List.cons_append,
        List.cons.injEq, true_and] at h
      exact ⟨rfl, h⟩
    | succ m =>
      simp [encodeNat, List.replicate_succ] at h
  | succ n ih =>
    intro b r₁ r₂ h
    cases b with
    | zero =>
      simp [encodeNat, List.replicate_succ] at h
    | succ m =>
      simp only [encodeNat, List.replicate_succ, List.cons_append, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, hr⟩ := ih m r₁ r₂ h
      exact ⟨rfl, hr⟩

private def encodeBool (b : Bool) : List Bool :=
  [b]

private lemma encodeBool_prefixFree : PrefixFree encodeBool := by
  intro a b r₁ r₂ h
  simp only [encodeBool, List.cons_append, List.nil_append, List.cons.injEq] at h
  exact h

private def encodeInt (z : ℤ) : List Bool :=
  if 0 ≤ z then false :: encodeNat z.natAbs else true :: encodeNat z.natAbs

private lemma encodeInt_prefixFree : PrefixFree encodeInt := by
  intro a b r₁ r₂ h
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · simp only [encodeInt, ha, hb, ↓reduceIte, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨habs, hr⟩ := encodeNat_prefixFree a.natAbs b.natAbs r₁ r₂ h
    have ha' : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha
    have hb' : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg hb
    have habs' : (a.natAbs : ℤ) = b.natAbs := congrArg Nat.cast habs
    exact ⟨by linarith, hr⟩
  · simp [encodeInt, ha, hb] at h
  · simp [encodeInt, ha, hb] at h
  · simp only [encodeInt, ha, hb, ↓reduceIte, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨habs, hr⟩ := encodeNat_prefixFree a.natAbs b.natAbs r₁ r₂ h
    have ha' : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos (by omega)
    have hb' : (b.natAbs : ℤ) = -b := Int.ofNat_natAbs_of_nonpos (by omega)
    have habs' : (a.natAbs : ℤ) = b.natAbs := congrArg Nat.cast habs
    exact ⟨by linarith, hr⟩

private def encodeFin {n : ℕ} (i : Fin n) : List Bool :=
  encodeNat i.1

private lemma encodeFin_prefixFree (n : ℕ) : PrefixFree (@encodeFin n) := by
  intro a b r₁ r₂ h
  obtain ⟨hv, hr⟩ := encodeNat_prefixFree a.1 b.1 r₁ r₂ h
  exact ⟨Fin.ext hv, hr⟩

private def encodeList {α : Type*} (f : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: f x ++ encodeList f xs

private lemma encodeList_prefixFree {α : Type*} {f : α → List Bool} (hf : PrefixFree f) :
    PrefixFree (encodeList f) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ r₁ r₂ h
    cases l₂ with
    | nil =>
      simp only [encodeList, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      exact ⟨rfl, h⟩
    | cons y ys =>
      simp [encodeList] at h
  | cons x xs ih =>
    intro l₂ r₁ r₂ h
    cases l₂ with
    | nil =>
      simp [encodeList] at h
    | cons y ys =>
      simp only [encodeList, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h1⟩ := hf x y (encodeList f xs ++ r₁) (encodeList f ys ++ r₂) h
      obtain ⟨rfl, h2⟩ := ih ys r₁ r₂ h1
      exact ⟨rfl, h2⟩

private def encodeZHFragNode {k n : ℕ} : ZHFragNode k n → List Bool
  | .zSpider legs m => false :: encodeList encodeFin legs ++ encodeInt m
  | .xSpider legs isPi => true :: false :: encodeList encodeFin legs ++ encodeBool isPi
  | .hBox legs isNegOne => true :: true :: encodeList encodeFin legs ++ encodeBool isNegOne

private lemma encodeZHFragNode_prefixFree (k n : ℕ) : PrefixFree (@encodeZHFragNode k n) := by
  intro a b r₁ r₂ h
  rcases a with ⟨la, ma⟩ | ⟨la, pa⟩ | ⟨la, na⟩ <;>
    rcases b with ⟨lb, mb⟩ | ⟨lb, pb⟩ | ⟨lb, nb⟩ <;>
    simp only [encodeZHFragNode, List.cons_append, List.append_assoc, List.cons.injEq] at h
  · obtain ⟨rfl, h1⟩ := encodeList_prefixFree (encodeFin_prefixFree n) _ _ _ _ h.2
    obtain ⟨rfl, h2⟩ := encodeInt_prefixFree _ _ r₁ r₂ h1
    exact ⟨rfl, h2⟩
  · exact (Bool.false_ne_true h.1).elim
  · exact (Bool.false_ne_true h.1).elim
  · exact (Bool.false_ne_true h.1.symm).elim
  · obtain ⟨rfl, h1⟩ := encodeList_prefixFree (encodeFin_prefixFree n) _ _ _ _ h.2.2
    obtain ⟨rfl, h2⟩ := encodeBool_prefixFree _ _ r₁ r₂ h1
    exact ⟨rfl, h2⟩
  · exact (Bool.false_ne_true h.2.1).elim
  · exact (Bool.false_ne_true h.1.symm).elim
  · exact (Bool.false_ne_true h.2.1.symm).elim
  · obtain ⟨rfl, h1⟩ := encodeList_prefixFree (encodeFin_prefixFree n) _ _ _ _ h.2.2
    obtain ⟨rfl, h2⟩ := encodeBool_prefixFree _ _ r₁ r₂ h1
    exact ⟨rfl, h2⟩

/-- Canonical prefix-free binary encoding of syntactic diagrams in `ZHFragDiagram k`. -/
def encodeZHFragDiagram (k : ℕ) (D : ZHFragDiagram k) : List Bool :=
  encodeNat D.numWires ++ encodeList encodeZHFragNode D.nodes

/-- Injectivity of the canonical binary encoding `encodeZHFragDiagram k`. -/
theorem encodeZHFragDiagram_injective (k : ℕ) :
    Function.Injective (encodeZHFragDiagram k) := by
  intro D₁ D₂ h
  have h' : encodeZHFragDiagram k D₁ ++ [] = encodeZHFragDiagram k D₂ ++ [] := by simp [h]
  simp only [encodeZHFragDiagram, List.append_assoc] at h'
  obtain ⟨hW, hRest⟩ := encodeNat_prefixFree D₁.numWires D₂.numWires _ _ h'
  cases D₁ with
  | mk n₁ nodes₁ =>
    cases D₂ with
    | mk n₂ nodes₂ =>
      dsimp at hW hRest
      subst hW
      obtain ⟨hN, _⟩ :=
        encodeList_prefixFree (encodeZHFragNode_prefixFree k n₁) nodes₁ nodes₂ [] [] hRest
      rw [hN]

/-- Canonical prefix-free binary encoding of cyclotomic coordinate vectors. -/
def encodeCyclo (k : ℕ) (c : Fin (2 ^ k) → ℤ) : List Bool :=
  encodeList encodeInt (List.ofFn c)

/-- Injectivity of the prefix-free cyclotomic coordinate encoding. -/
theorem encodeCyclo_injective (k : ℕ) : Function.Injective (encodeCyclo k) := by
  intro c₁ c₂ h
  have h' : encodeCyclo k c₁ ++ [] = encodeCyclo k c₂ ++ [] := by simp [h]
  obtain ⟨hL, _⟩ := encodeList_prefixFree encodeInt_prefixFree _ _ [] [] h'
  exact List.ofFn_inj.mp hL

/-- Evaluation of an integer coordinate vector in the `2^k`-th cyclotomic power basis
`{exp(iπ j / 2^k) : 0 ≤ j < 2^k}`. -/
@[expose]
noncomputable def evalCyclo (k : ℕ) (c : Fin (2 ^ k) → ℤ) : ℂ :=
  ∑ j : Fin (2 ^ k), (c j : ℂ) * Complex.exp (Complex.I * Real.pi * (j.1 : ℝ) / (2 ^ k : ℝ))

theorem evalCyclo_eq_sum (k : ℕ) (c : Fin (2 ^ k) → ℤ) : evalCyclo k c =
    ∑ j : Fin (2 ^ k), (c j : ℂ) * Complex.exp (Complex.I * Real.pi * (j.1 : ℝ) / (2 ^ k : ℝ)) :=
  rfl

/-- Linear independence over `ℤ` of the power basis `{exp(iπ j / 2^k) : 0 ≤ j < 2^k}`. -/
theorem evalCyclo_injective (k : ℕ) : Function.Injective (evalCyclo k) := by
  intro c₁ c₂ hEq
  let n : ℕ := 2 ^ (k + 1)
  have hn : n ≠ 0 := by positivity
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℝ))
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn
  have hirr : Irreducible (Polynomial.cyclotomic n ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hn)
  have hmin : minpoly ℚ ζ = Polynomial.cyclotomic n ℚ :=
    (hζ.minpoly_eq_cyclotomic_of_irreducible hirr).symm
  have hdeg : (minpoly ℚ ζ).natDegree = 2 ^ k := by
    rw [hmin, Polynomial.natDegree_cyclotomic]
    simpa [n] using Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos k)
  let P : ℚ[X] :=
    ∑ j : Fin (2 ^ k), Polynomial.C ((c₁ j - c₂ j : ℤ) : ℚ) * Polynomial.X ^ (j : ℕ)
  have hζpow : ∀ j : ℕ,
      Complex.exp (Complex.I * Real.pi * (j : ℝ) / (2 ^ k : ℝ)) = ζ ^ j := by
    intro j
    dsimp [ζ, n]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have haeval : Polynomial.aeval ζ P = 0 := by
    simp only [P, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      eq_ratCast, Rat.cast_intCast]
    have hsum : (∑ j : Fin (2 ^ k), ((c₁ j - c₂ j : ℤ) : ℂ) * ζ ^ (j : ℕ)) =
        evalCyclo k c₁ - evalCyclo k c₂ := by
      simp only [evalCyclo, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hζpow j.1]
      push_cast
      ring
    rw [hsum, hEq, sub_self]
  have hdvd : minpoly ℚ ζ ∣ P := minpoly.dvd ℚ ζ haeval
  have hP : P = 0 := by
    by_contra hPne
    have hlt : P.natDegree < (minpoly ℚ ζ).natDegree := by
      rw [hdeg]
      have hkpos : 0 < 2 ^ k := by positivity
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      exact ⟨hkpos, fun j _ ↦ (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt j.isLt⟩
    exact hPne (Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd hlt)
  ext j
  have hcoeff : Polynomial.lcoeff ℚ j.1 P = 0 := by rw [hP, map_zero]
  simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · simp only [↓reduceIte, Int.cast_eq_zero, sub_eq_zero] at hcoeff
    exact hcoeff
  · intro b _ hb
    simp [Fin.val_ne_of_ne hb.symm]
  · intro hjmem
    exact (hjmem (Finset.mem_univ j)).elim

/-! ### Section 3: Core ZH-Calculus Tensor Identities -/

/-- Decomposition of a negated `0`-labeled `k`-legged H-box into a sum over two branches
connected by `2`-legged `0`-labeled H-boxes. -/
theorem hbox_pi_split (k : ℕ) (x : Fin k → Bool) :
    hBoxTensor k 0 (fun j ↦ !(x j)) =
      ∑ y : Bool, (if y then (-1 : ℂ) else 1) *
        ∏ j : Fin k, hBoxTensor 2 0 (fun i ↦ if i = 0 then x j else y) := by
  rw [Fintype.sum_bool]
  have hfalse : ∀ j : Fin k,
      hBoxTensor 2 0 (fun i ↦ if i = 0 then x j else false) = 1 := by
    intro j
    rw [hBoxTensor_two]
    simp
  have htrue : ∀ j : Fin k,
      hBoxTensor 2 0 (fun i ↦ if i = 0 then x j else true) = if x j then 0 else 1 := by
    intro j
    rw [hBoxTensor_two]
    cases x j <;> simp
  simp only [hfalse, Finset.prod_const_one, mul_one, ↓reduceIte, htrue]
  by_cases hall : ∀ j, x j = false
  · have hlhs : hBoxTensor k 0 (fun j ↦ !(x j)) = 0 := by
      rw [hBoxTensor]
      split_ifs with h
      · rfl
      · exact False.elim (h fun j ↦ by simp [hall j])
    have hprod : (∏ j : Fin k, if x j = true then (0 : ℂ) else 1) = 1 := by
      refine Finset.prod_eq_one fun j _ ↦ ?_
      simp [hall j]
    rw [hlhs, hprod]
    simp
  · have hlhs : hBoxTensor k 0 (fun j ↦ !(x j)) = 1 := by
      rw [hBoxTensor]
      split_ifs with h
      · exfalso
        apply hall
        intro j
        have hj := h j
        cases hxj : x j <;> simp [hxj] at hj ⊢
      · rfl
    obtain ⟨j₀, hj₀⟩ := not_forall.mp hall
    have hj₀' : x j₀ = true := Bool.eq_true_of_not_eq_false hj₀
    have hprod : (∏ j : Fin k, if x j = true then (0 : ℂ) else 1) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      simp [hj₀']
    rw [hlhs, hprod]
    simp

/-- Tseytin transformation of a `3`-legged phase-free X-spider into four `3`-legged
`0`-labeled H-boxes. -/
theorem xspider_three_tseytin (x₁ x₂ x₃ : Bool) :
    xSpiderTensor 3 0
        (fun i ↦ match i with | ⟨0, _⟩ => x₁ | ⟨1, _⟩ => x₂ | ⟨2, _⟩ => x₃) =
      hBoxTensor 3 0 ![x₁, !x₂, !x₃] * hBoxTensor 3 0 ![!x₁, x₂, !x₃] *
        hBoxTensor 3 0 ![!x₁, !x₂, x₃] * hBoxTensor 3 0 ![x₁, x₂, x₃] := by
  cases x₁ <;> cases x₂ <;> cases x₃ <;> simp

/-- Tseytin transformation of a `3`-legged `π`-phase X-spider into four `3`-legged
`0`-labeled H-boxes. -/
theorem xspider_three_pi_tseytin (x₁ x₂ x₃ : Bool) :
    xSpiderTensor 3 Real.pi
        (fun i ↦ match i with | ⟨0, _⟩ => x₁ | ⟨1, _⟩ => x₂ | ⟨2, _⟩ => x₃) =
      hBoxTensor 3 0 ![!x₁, x₂, x₃] * hBoxTensor 3 0 ![x₁, !x₂, x₃] *
        hBoxTensor 3 0 ![x₁, x₂, !x₃] * hBoxTensor 3 0 ![!x₁, !x₂, !x₃] := by
  cases x₁ <;> cases x₂ <;> cases x₃ <;> simp

/-- Magic-state copy identity folding two `1`-legged `a`-labeled H-boxes into one
`a`-labeled H-box and one `a^2`-labeled H-box. -/
theorem hbox_copy_identity (a : ℂ) (x₁ x₂ : Bool) :
    hBoxTensor 1 a (fun _ ↦ x₁) * hBoxTensor 1 a (fun _ ↦ x₂) =
      ∑ u : Bool, ∑ z : Bool,
        xSpiderTensor 3 0 ![x₁, x₂, u] *
          (hBoxTensor 3 0 ![x₁, x₂, !z] * hBoxTensor 2 0 ![!x₁, z] *
            hBoxTensor 2 0 ![!x₂, z]) *
          hBoxTensor 1 a (fun _ ↦ u) * hBoxTensor 1 (a ^ 2) (fun _ ↦ z) := by
  cases x₁ <;> cases x₂ <;> (simp only [Fintype.sum_bool]; simp)
  ring

/-! ### Section 4: Fibonacci Modular Identities and Positive 2-SAT Chains -/

/-- Consecutive Fibonacci numbers `F_n` and `F_{n - 1}` are coprime for `n > 1`. -/
theorem fib_coprime_prev : ∀ n > 1, Nat.Coprime (Nat.fib n) (Nat.fib (n - 1)) := by
  intro n hn
  have hne : n ≠ 0 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
  exact (Nat.fib_coprime_fib_succ m).symm

private lemma fib_modEq_sub_of_lt (M : ℕ) (a b : ℕ) (hab : a < b)
    (h0 : (Nat.fib a : ZMod M) = (Nat.fib b : ZMod M))
    (h1 : (Nat.fib (a + 1) : ZMod M) = (Nat.fib (b + 1) : ZMod M)) :
    M ∣ Nat.fib (b - a) := by
  have hshift : ∀ k : ℕ, k ≤ a →
      (Nat.fib (a - k) : ZMod M) = (Nat.fib (b - k) : ZMod M) ∧
      (Nat.fib (a - k + 1) : ZMod M) = (Nat.fib (b - k + 1) : ZMod M) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      exact ⟨h0, h1⟩
    | succ k ih =>
      intro hk
      obtain ⟨ha1, ha2⟩ := ih (by omega)
      have ha1' : a - k = (a - (k + 1)) + 1 := by omega
      have hb1' : b - k = (b - (k + 1)) + 1 := by omega
      have ha2' : a - k + 1 = (a - (k + 1)) + 2 := by omega
      have hb2' : b - k + 1 = (b - (k + 1)) + 2 := by omega
      rw [ha1'] at ha1
      rw [hb1'] at ha1
      rw [ha2', Nat.fib_add_two] at ha2
      rw [hb2', Nat.fib_add_two] at ha2
      push_cast at ha2
      refine ⟨?_, ha1⟩
      calc
        (Nat.fib (a - (k + 1)) : ZMod M)
            = ((Nat.fib (a - (k + 1)) : ZMod M) + (Nat.fib (a - (k + 1) + 1) : ZMod M)) -
                (Nat.fib (a - (k + 1) + 1) : ZMod M) := by ring
        _ = ((Nat.fib (b - (k + 1)) : ZMod M) + (Nat.fib (b - (k + 1) + 1) : ZMod M)) -
                (Nat.fib (b - (k + 1) + 1) : ZMod M) := by rw [ha2, ha1]
        _ = (Nat.fib (b - (k + 1)) : ZMod M) := by ring
  obtain ⟨hres, _⟩ := hshift a le_rfl
  rw [Nat.sub_self, Nat.fib_zero, Nat.cast_zero, eq_comm, ZMod.natCast_eq_zero_iff] at hres
  exact hres

/-- For every modulus `M ≥ 1`, there exists `0 < n ≤ M^2` such that `M ∣ F_n`. -/
theorem exists_fib_dvd : ∀ M ≥ 1, ∃ n, 0 < n ∧ n ≤ M ^ 2 ∧ M ∣ Nat.fib n := by
  intro M hM
  have : NeZero M := ⟨by omega⟩
  let f : Fin (M ^ 2 + 1) → ZMod M × ZMod M :=
    fun i ↦ ((Nat.fib i.1 : ZMod M), (Nat.fib (i.1 + 1) : ZMod M))
  have hcard : Fintype.card (ZMod M × ZMod M) < Fintype.card (Fin (M ^ 2 + 1)) := by
    simp [ZMod.card, sq]
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  obtain ⟨h0, h1⟩ := Prod.mk.inj hfeq
  rcases lt_trichotomy i.1 j.1 with hij_lt | heq | hji_lt
  · refine ⟨j.1 - i.1, by omega, ?_, fib_modEq_sub_of_lt M i.1 j.1 hij_lt h0 h1⟩
    have hjle : j.1 ≤ M ^ 2 := Nat.lt_succ_iff.mp j.isLt
    omega
  · exact False.elim (hij (Fin.ext heq))
  · refine ⟨i.1 - j.1, by omega, ?_, fib_modEq_sub_of_lt M j.1 i.1 hji_lt h0.symm h1.symm⟩
    have hile : i.1 ≤ M ^ 2 := Nat.lt_succ_iff.mp i.isLt
    omega

/-- Binet floor identity `F_n = ⌊φ^n / √5 + 1/2⌋` for all `n : ℕ`. -/
theorem fib_eq_floor_goldenRatio :
    ∀ n : ℕ, (Nat.fib n : ℝ) = ⌊Real.goldenRatio ^ n / Real.sqrt 5 + 1 / 2⌋ := by
  intro n
  have hbinet := Real.coe_fib_eq n
  have hsqrt_gt2 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt3 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpsi_abs : |Real.goldenConj| ≤ 1 := by
    rw [Real.goldenConj, abs_le]
    constructor <;> linarith
  have hpsi_pow : |Real.goldenConj ^ n| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hpsi_abs
  have hdiv_lt : |Real.goldenConj ^ n / Real.sqrt 5| < 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 5)]
    calc
      |Real.goldenConj ^ n| / Real.sqrt 5 ≤ 1 / Real.sqrt 5 :=
        div_le_div_of_nonneg_right hpsi_pow (by positivity)
      _ < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hsqrt_gt2
  have hbounds := abs_lt.mp hdiv_lt
  have heq : Real.goldenRatio ^ n / Real.sqrt 5 + 1 / 2 =
      ((Nat.fib n : ℤ) : ℝ) + (1 / 2 + Real.goldenConj ^ n / Real.sqrt 5) := by
    rw [Int.cast_natCast, hbinet]
    ring
  have hfloor : ⌊Real.goldenRatio ^ n / Real.sqrt 5 + 1 / 2⌋ = (Nat.fib n : ℤ) := by
    rw [Int.floor_eq_iff, heq]
    constructor <;> linarith [hbounds.1, hbounds.2]
  rw [hfloor, Int.cast_natCast]

private def chainSeq {m : ℕ} (a b : Bool) (u : Fin m → Bool) : Fin (m + 2) → Bool
  | ⟨0, _⟩ => a
  | ⟨i + 1, _⟩ =>
    if h : i < m then u ⟨i, h⟩ else b

private lemma chainSeq_zero {m : ℕ} (a b : Bool) (u : Fin m → Bool) :
    chainSeq a b u 0 = a :=
  rfl

private lemma chainSeq_castSucc_succ {m : ℕ} (a b : Bool) (u : Fin (m + 1) → Bool)
    (i : Fin (m + 2)) :
    chainSeq a b u i.castSucc =
      chainSeq a (u ⟨m, Nat.lt_succ_self m⟩) (fun j ↦ u j.castSucc) i := by
  rcases i with ⟨_ | k, hk⟩
  · rfl
  · simp only [Fin.castSucc_mk, chainSeq]
    by_cases hk0 : k < m
    · have hkm : k ≤ m := Nat.le_of_lt hk0
      simp [hk0, hkm]
    · have hkm : k = m := by omega
      subst hkm
      simp

private lemma chainSeq_castSucc_succ_val {m : ℕ} (a b : Bool) (u : Fin (m + 1) → Bool)
    (i : Fin (m + 1)) :
    chainSeq a b u i.castSucc.succ = u i := by
  rcases i with ⟨k, hk⟩
  simp [chainSeq, hk]

private lemma chainSeq_succ_prefix {m : ℕ} (a : Bool) (u : Fin (m + 1) → Bool)
    (i : Fin (m + 1)) :
    chainSeq a (u ⟨m, Nat.lt_succ_self m⟩) (fun j : Fin m ↦ u j.castSucc) i.succ = u i := by
  rcases i with ⟨k, hk⟩
  rw [Fin.succ_mk]
  simp only [chainSeq]
  split_ifs with h
  · rfl
  · have hkm : k = m := by omega
    subst hkm
    rfl

/-- Number of Boolean assignments to `k - 1` internal variables `u₁, ..., u_{k - 1}`
satisfying the positive 2-SAT chain `(a ∨ u₁) ∧ (u₁ ∨ u₂) ∧ ... ∧ (u_{k - 1} ∨ b)`
for `k ≥ 1` (and `1` for `k = 0`). -/
def posChainCount : ℕ → Bool → Bool → ℕ
  | 0, _, _ => 1
  | m + 1, a, b =>
    (Finset.univ.filter fun u : Fin m → Bool ↦
      ∀ i : Fin (m + 1), (chainSeq a b u i.castSucc || chainSeq a b u i.succ) = true).card

private lemma posChainCount_one (a b : Bool) :
    posChainCount 1 a b = if (a || b) = true then 1 else 0 := by
  simp only [posChainCount]
  have h0 : chainSeq a b (fun x : Fin 0 ↦ x.elim0) (0 : Fin 1).castSucc = a := rfl
  have h1 : chainSeq a b (fun x : Fin 0 ↦ x.elim0) (0 : Fin 1).succ = b := rfl
  have huniq : ∀ u : Fin 0 → Bool, u = (fun x : Fin 0 ↦ x.elim0) := fun u ↦ Subsingleton.elim _ _
  split_ifs with hab
  · rw [Finset.card_eq_one]
    refine ⟨fun x : Fin 0 ↦ x.elim0, ?_⟩
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      exact huniq u
    · rintro rfl
      rw [Fin.forall_fin_one, h0, h1]
      exact hab
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rw [Finset.mem_filter, Fin.forall_fin_one, huniq u, h0, h1] at hu
    exact hab hu.2

private lemma posChainCount_add_two (m : ℕ) (a b : Bool) :
    posChainCount (m + 2) a b =
      ∑ c : Bool, if (c || b) = true then posChainCount (m + 1) a c else 0 := by
  let P : (Fin (m + 1) → Bool) → Prop := fun u ↦
    ∀ i : Fin (m + 2), (chainSeq a b u i.castSucc || chainSeq a b u i.succ) = true
  let Q : Bool → (Fin m → Bool) → Prop := fun c v ↦
    (∀ i : Fin (m + 1), (chainSeq a c v i.castSucc || chainSeq a c v i.succ) = true) ∧
      (c || b) = true
  let e : (Fin (m + 1) → Bool) ≃ Σ c : Bool, (Fin m → Bool) :=
    { toFun := fun u ↦ ⟨u ⟨m, Nat.lt_succ_self m⟩, fun j ↦ u j.castSucc⟩
      invFun := fun ⟨c, v⟩ ↦ Fin.snoc v c
      left_inv := fun u ↦ by
        ext ⟨k, hk⟩
        by_cases hkm : k < m
        · simp [Fin.snoc, hkm]
        · have hk' : k = m := by omega
          subst hk'
          simp [Fin.snoc]
      right_inv := fun ⟨c, v⟩ ↦ by
        ext
        · simp [Fin.snoc]
        · simp [Fin.snoc] }
  have hiff : ∀ u : Fin (m + 1) → Bool, P u ↔ Q (e u).1 (e u).2 := by
    intro u
    dsimp [P, Q, e]
    rw [Fin.forall_fin_succ']
    have hlast' :
        (chainSeq a b u (Fin.last (m + 1)).castSucc ||
          chainSeq a b u (Fin.last (m + 1)).succ) =
        (u ⟨m, Nat.lt_succ_self m⟩ || b) := by
      simp [chainSeq, Fin.last]
    constructor
    · rintro ⟨hhead, hlast⟩
      refine ⟨fun i ↦ ?_, ?_⟩
      · have hi := hhead i
        rw [chainSeq_castSucc_succ, chainSeq_castSucc_succ_val] at hi
        rw [chainSeq_succ_prefix]
        exact hi
      · rw [hlast'] at hlast
        exact hlast
    · rintro ⟨hhead, hlast⟩
      refine ⟨fun i ↦ ?_, ?_⟩
      · have hi := hhead i
        rw [chainSeq_succ_prefix] at hi
        rw [chainSeq_castSucc_succ, chainSeq_castSucc_succ_val]
        exact hi
      · rw [hlast']
        exact hlast
  have hcard0 : posChainCount (m + 2) a b = Fintype.card { x // P x } := by
    rw [posChainCount, Fintype.card_of_subtype (Finset.univ.filter P)
      (fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x)))]
  have hcard1 :
      Fintype.card { x // P x } =
        Fintype.card { p : Σ c : Bool, (Fin m → Bool) // Q p.1 p.2 } :=
    Fintype.card_congr (Equiv.subtypeEquiv e (fun u ↦ hiff u))
  let e2 : { p : Σ c : Bool, (Fin m → Bool) // Q p.1 p.2 } ≃
      Σ c : Bool, { v : Fin m → Bool // Q c v } :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard2 : Fintype.card { p : Σ c : Bool, (Fin m → Bool) // Q p.1 p.2 } =
      Fintype.card (Σ c : Bool, { v : Fin m → Bool // Q c v }) :=
    Fintype.card_congr e2
  rw [hcard0, hcard1, hcard2, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs with hcb
  · simp only [posChainCount]
    let R : (Fin m → Bool) → Prop := fun v ↦
      ∀ i : Fin (m + 1), (chainSeq a c v i.castSucc || chainSeq a c v i.succ) = true
    rw [← Fintype.card_of_subtype (Finset.univ.filter R)
      (fun v ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ v)))]
    refine Fintype.card_congr (Equiv.subtypeEquivRight (p := Q c) (q := R) fun v ↦ ?_)
    simp only [Q, R, hcb, and_true]
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨v, hv⟩ ↦ hcb hv.2⟩

private lemma posChainCount_eq_fib :
    ∀ k : ℕ, k ≥ 1 →
      posChainCount k false false = Nat.fib (k - 1) ∧
      posChainCount k false true = Nat.fib k ∧
      posChainCount k true false = Nat.fib k ∧
      posChainCount k true true = Nat.fib (k + 1) := by
  intro k hk
  have hne : k ≠ 0 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
  clear hk hne
  induction m with
  | zero =>
    simp [posChainCount_one]
  | succ m ih =>
    obtain ⟨hff, hft, htf, htt⟩ := ih
    rw [posChainCount_add_two m false false, posChainCount_add_two m false true,
      posChainCount_add_two m true false, posChainCount_add_two m true true]
    simp only [Fintype.sum_bool, Bool.or_false, Bool.or_true, ↓reduceIte]
    refine ⟨hft, ?_, htt, ?_⟩
    · rw [hff, hft, Nat.succ_sub_one, Nat.add_comm, ← Nat.fib_add_two]
    · rw [htf, htt, Nat.add_comm, ← Nat.fib_add_two]

/-- Modular evaluation of a positive 2-SAT chain of length `k ≥ 1` when `M ∣ F_k`, together
with coprimality of `F_{k - 1}` and `M`. -/
theorem posChainCount_mod_eq (k M : ℕ) (hk : k ≥ 1) (hM : M ∣ Nat.fib k) (a b : Bool) :
    posChainCount k a b ≡ (if a = b then Nat.fib (k - 1) else 0) [MOD M] ∧
      Nat.Coprime (Nat.fib (k - 1)) M := by
  obtain ⟨hff, hft, htf, htt⟩ := posChainCount_eq_fib k hk
  refine ⟨?_, ?_⟩
  · cases a <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    · rw [hff]
    · rw [hft]
      exact Nat.modEq_zero_iff_dvd.mpr hM
    · rw [htf]
      exact Nat.modEq_zero_iff_dvd.mpr hM
    · rw [htt]
      have hfib : Nat.fib (k + 1) = Nat.fib (k - 1) + Nat.fib k := by
        have hne : k ≠ 0 := by omega
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
        rw [Nat.fib_add_two]
        simp [Nat.succ_eq_add_one]
      rw [hfib]
      simpa using (Nat.ModEq.add_left (Nat.fib (k - 1)) (Nat.modEq_zero_iff_dvd.mpr hM))
  · rcases eq_or_lt_of_le hk with rfl | hk1
    · simp only [Nat.sub_self, Nat.fib_zero, Nat.coprime_zero_left]
      simp only [Nat.fib_one, Nat.dvd_one] at hM
      exact hM
    · exact ((fib_coprime_prev k hk1).symm).coprime_dvd_right hM

/-! ### Section 5: ZW-Calculus Tensors and Gadget Identities -/

/-- Tensor semantics of an `n`-legged ZW-calculus W-spider (`1` iff Hamming weight is `1`). -/
@[expose]
def wSpiderTensor (n : ℕ) (x : Fin n → Bool) : ℂ :=
  if (Finset.univ.filter fun j ↦ x j = true).card = 1 then 1 else 0

theorem wSpiderTensor_eq_ite (n : ℕ) (x : Fin n → Bool) :
    wSpiderTensor n x = if (Finset.univ.filter fun j ↦ x j = true).card = 1 then 1 else 0 := rfl

@[simp, grind =]
theorem wSpiderTensor_zero (x : Fin 0 → Bool) :
    wSpiderTensor 0 x = 0 := by
  simp [wSpiderTensor]

@[simp, grind =]
theorem wSpiderTensor_one (x : Fin 1 → Bool) :
    wSpiderTensor 1 x = if x 0 then 1 else 0 := by
  rw [wSpiderTensor, filter_fin1_card]
  cases x 0 <;> simp

@[simp, grind =]
theorem wSpiderTensor_two (x : Fin 2 → Bool) :
    wSpiderTensor 2 x = if x 0 != x 1 then 1 else 0 := by
  rw [wSpiderTensor, filter_fin2_card]
  cases x 0 <;> cases x 1 <;> simp

@[simp, grind =]
theorem wSpiderTensor_three (x : Fin 3 → Bool) :
    wSpiderTensor 3 x =
      if (x 0 && !x 1 && !x 2) || (!x 0 && x 1 && !x 2) || (!x 0 && !x 1 && x 2) then
        1
      else 0 := by
  rw [wSpiderTensor, filter_fin3_card]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> simp

/-- Tensor semantics of an `n`-legged ZW-calculus Z-spider (`1` on all `false`, `-1` on all
`true`, `0` otherwise). -/
@[expose]
def zwZSpiderTensor (n : ℕ) (x : Fin n → Bool) : ℂ :=
  (if ∀ j, x j = false then 1 else 0) +
    (if ∀ j, x j = true then (-1 : ℂ) else 0)

theorem zwZSpiderTensor_eq_ite (n : ℕ) (x : Fin n → Bool) :
    zwZSpiderTensor n x = (if ∀ j, x j = false then 1 else 0) +
      (if ∀ j, x j = true then (-1 : ℂ) else 0) := rfl

@[simp, grind =]
theorem zwZSpiderTensor_zero (x : Fin 0 → Bool) :
    zwZSpiderTensor 0 x = 0 := by
  simp [zwZSpiderTensor]

@[simp, grind =]
theorem zwZSpiderTensor_one (x : Fin 1 → Bool) :
    zwZSpiderTensor 1 x = if x 0 then -1 else 1 := by
  simp only [zwZSpiderTensor, Fin.forall_fin_one]
  cases x 0 <;> simp

@[simp, grind =]
theorem zwZSpiderTensor_two (x : Fin 2 → Bool) :
    zwZSpiderTensor 2 x = if x 0 = x 1 then (if x 0 then -1 else 1) else 0 := by
  simp only [zwZSpiderTensor, Fin.forall_fin_two]
  cases x 0 <;> cases x 1 <;> simp

@[simp, grind =]
theorem zwZSpiderTensor_three (x : Fin 3 → Bool) :
    zwZSpiderTensor 3 x =
      if x 0 = x 1 ∧ x 1 = x 2 then (if x 0 then -1 else 1) else 0 := by
  simp only [zwZSpiderTensor, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp_all

private lemma sum_bool_wSpider2 (x : Bool) (f : Bool → ℂ) :
    (∑ y : Bool, wSpiderTensor 2 ![x, y] * f y) = f (!x) := by
  cases x <;> simp

private lemma sum_bool_zwZSpider2 (x : Bool) (f : Bool → ℂ) :
    (∑ y : Bool, zwZSpiderTensor 2 ![x, y] * f y) = (if x then -1 else 1) * f x := by
  cases x <;> simp

private def zwZ3CycleCore (a b c d e f : Bool) : ℂ :=
  ∑ e₄₅ : Bool, ∑ e₅₆ : Bool, ∑ e₆₇ : Bool, ∑ e₄₇ : Bool,
    wSpiderTensor 3 ![e₄₅, e₄₇, a] *
      wSpiderTensor 3 ![e₅₆, e₆₇, b] *
      wSpiderTensor 4 ![e₄₅, e₅₆, c, d] *
      wSpiderTensor 4 ![e₆₇, e₄₇, e, f]

private def w3Int (a b c : Bool) : ℤ :=
  if (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) == 1 then 1 else 0

private lemma wSpiderTensor_three_eq_int (a b c : Bool) :
    wSpiderTensor 3 ![a, b, c] = (w3Int a b c : ℂ) := by
  cases a <;> cases b <;> cases c <;> simp [w3Int]

private def w4Int (a b c d : Bool) : ℤ :=
  if (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) +
      (if d then 1 else 0) == 1 then 1 else 0

private lemma filter_fin4_card (x : Fin 4 → Bool) :
    (Finset.univ.filter fun j : Fin 4 ↦ x j = true).card =
      (if x 0 = true then 1 else 0) + (if x 1 = true then 1 else 0) +
        (if x 2 = true then 1 else 0) + (if x 3 = true then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_four, add_assoc, add_assoc]

private lemma wSpiderTensor_four_eq_int (a b c d : Bool) :
    wSpiderTensor 4 ![a, b, c, d] = (w4Int a b c d : ℂ) := by
  rw [wSpiderTensor, filter_fin4_card]
  cases a <;> cases b <;> cases c <;> cases d <;> simp [w4Int]

private def zwZ3CoreInt (a b c d e f : Bool) : ℤ :=
  ∑ e₄₅ : Bool, ∑ e₅₆ : Bool, ∑ e₆₇ : Bool, ∑ e₄₇ : Bool,
    w3Int e₄₅ e₄₇ a * w3Int e₅₆ e₆₇ b * w4Int e₄₅ e₅₆ c d * w4Int e₆₇ e₄₇ e f

private lemma zwZ3CycleCore_eq_int (a b c d e f : Bool) :
    zwZ3CycleCore a b c d e f = (zwZ3CoreInt a b c d e f : ℂ) := by
  simp only [zwZ3CycleCore, zwZ3CoreInt, wSpiderTensor_three_eq_int, wSpiderTensor_four_eq_int]
  push_cast
  rfl

private def zwZ3Integrand (x₀ x₁ x₂ z e₀₆ e₂₄ e₁₅ e₁₇ e₁₇' e₃₇ e₃₅ e₃₅' : Bool) : ℂ :=
  wSpiderTensor 2 ![x₀, e₀₆] * wSpiderTensor 2 ![x₂, e₂₄] * wSpiderTensor 3 ![x₁, e₁₅, e₁₇] *
    wSpiderTensor 3 ![z, e₃₇, e₃₅] * zwZSpiderTensor 1 ![z] * zwZSpiderTensor 2 ![e₁₇, e₁₇'] *
    zwZSpiderTensor 2 ![e₃₅, e₃₅'] * zwZ3CycleCore e₂₄ e₀₆ e₁₅ e₃₅' e₁₇' e₃₇

private lemma zwZ3Integrand_sum (x₀ x₁ x₂ z : Bool) :
    (∑ e₀₆ : Bool, ∑ e₂₄ : Bool, ∑ e₁₅ : Bool, ∑ e₁₇ : Bool,
      ∑ e₁₇' : Bool, ∑ e₃₇ : Bool, ∑ e₃₅ : Bool, ∑ e₃₅' : Bool,
        zwZ3Integrand x₀ x₁ x₂ z e₀₆ e₂₄ e₁₅ e₁₇ e₁₇' e₃₇ e₃₅ e₃₅') =
      ∑ e₁₅ : Bool, ∑ e₁₇ : Bool, ∑ e₃₇ : Bool, ∑ e₃₅ : Bool,
        wSpiderTensor 3 ![x₁, e₁₅, e₁₇] * wSpiderTensor 3 ![z, e₃₇, e₃₅] *
          zwZSpiderTensor 1 ![z] * (if e₁₇ then -1 else 1) *
          (if e₃₅ then -1 else 1) * zwZ3CycleCore (!x₂) (!x₀) e₁₅ e₃₅ e₁₇ e₃₇ := by
  simp only [zwZ3Integrand]
  have h0 : ∀ e₀₆ e₂₄ e₁₅ e₁₇ e₁₇' e₃₇ e₃₅ e₃₅' : Bool,
      wSpiderTensor 2 ![x₀, e₀₆] * wSpiderTensor 2 ![x₂, e₂₄] * wSpiderTensor 3 ![x₁, e₁₅, e₁₇] *
        wSpiderTensor 3 ![z, e₃₇, e₃₅] * zwZSpiderTensor 1 ![z] * zwZSpiderTensor 2 ![e₁₇, e₁₇'] *
        zwZSpiderTensor 2 ![e₃₅, e₃₅'] * zwZ3CycleCore e₂₄ e₀₆ e₁₅ e₃₅' e₁₇' e₃₇ =
      wSpiderTensor 2 ![x₀, e₀₆] * (wSpiderTensor 2 ![x₂, e₂₄] * wSpiderTensor 3 ![x₁, e₁₅, e₁₇] *
        wSpiderTensor 3 ![z, e₃₇, e₃₅] * zwZSpiderTensor 1 ![z] * zwZSpiderTensor 2 ![e₁₇, e₁₇'] *
        zwZSpiderTensor 2 ![e₃₅, e₃₅'] *
        zwZ3CycleCore e₂₄ e₀₆ e₁₅ e₃₅' e₁₇' e₃₇) := fun _ _ _ _ _ _ _ _ ↦ by ring
  simp_rw [h0, ← Finset.mul_sum, sum_bool_wSpider2 x₀]
  have h2 : ∀ e₂₄ e₁₅ e₁₇ e₁₇' e₃₇ e₃₅ e₃₅' : Bool,
      wSpiderTensor 2 ![x₂, e₂₄] * wSpiderTensor 3 ![x₁, e₁₅, e₁₇] *
        wSpiderTensor 3 ![z, e₃₇, e₃₅] * zwZSpiderTensor 1 ![z] *
        zwZSpiderTensor 2 ![e₁₇, e₁₇'] * zwZSpiderTensor 2 ![e₃₅, e₃₅'] *
        zwZ3CycleCore e₂₄ (!x₀) e₁₅ e₃₅' e₁₇' e₃₇ =
      wSpiderTensor 2 ![x₂, e₂₄] * (wSpiderTensor 3 ![x₁, e₁₅, e₁₇] *
        wSpiderTensor 3 ![z, e₃₇, e₃₅] * zwZSpiderTensor 1 ![z] *
        zwZSpiderTensor 2 ![e₁₇, e₁₇'] * zwZSpiderTensor 2 ![e₃₅, e₃₅'] *
        zwZ3CycleCore e₂₄ (!x₀) e₁₅ e₃₅' e₁₇' e₃₇) := fun _ _ _ _ _ _ _ ↦ by ring
  simp_rw [h2, ← Finset.mul_sum, sum_bool_wSpider2 x₂]
  refine Finset.sum_congr rfl fun e₁₅ _ ↦ Finset.sum_congr rfl fun e₁₇ _ ↦ ?_
  have h17 : ∀ e₁₇' e₃₇ e₃₅ e₃₅' : Bool,
      wSpiderTensor 3 ![x₁, e₁₅, e₁₇] * wSpiderTensor 3 ![z, e₃₇, e₃₅] * zwZSpiderTensor 1 ![z] *
        zwZSpiderTensor 2 ![e₁₇, e₁₇'] * zwZSpiderTensor 2 ![e₃₅, e₃₅'] *
        zwZ3CycleCore (!x₂) (!x₀) e₁₅ e₃₅' e₁₇' e₃₇ =
      zwZSpiderTensor 2 ![e₁₇, e₁₇'] * (wSpiderTensor 3 ![x₁, e₁₅, e₁₇] *
        wSpiderTensor 3 ![z, e₃₇, e₃₅] * zwZSpiderTensor 1 ![z] * zwZSpiderTensor 2 ![e₃₅, e₃₅'] *
        zwZ3CycleCore (!x₂) (!x₀) e₁₅ e₃₅' e₁₇' e₃₇) := fun _ _ _ _ ↦ by ring
  simp_rw [h17, ← Finset.mul_sum, sum_bool_zwZSpider2 e₁₇]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e₃₇ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e₃₅ _ ↦ ?_
  rw [Finset.mul_sum]
  have h35 : ∀ e₃₅' : Bool,
      (if e₁₇ then (-1 : ℂ) else 1) * (wSpiderTensor 3 ![x₁, e₁₅, e₁₇] *
        wSpiderTensor 3 ![z, e₃₇, e₃₅] * zwZSpiderTensor 1 ![z] * zwZSpiderTensor 2 ![e₃₅, e₃₅'] *
        zwZ3CycleCore (!x₂) (!x₀) e₁₅ e₃₅' e₁₇ e₃₇) =
      zwZSpiderTensor 2 ![e₃₅, e₃₅'] * ((if e₁₇ then (-1 : ℂ) else 1) *
        (wSpiderTensor 3 ![x₁, e₁₅, e₁₇] * wSpiderTensor 3 ![z, e₃₇, e₃₅] *
        zwZSpiderTensor 1 ![z] * zwZ3CycleCore (!x₂) (!x₀) e₁₅ e₃₅' e₁₇ e₃₇)) := fun _ ↦ by ring
  simp_rw [h35]
  rw [sum_bool_zwZSpider2 e₃₅]
  ring

private def zwZ3SumInt (x₀ x₁ x₂ : Bool) : ℤ :=
  ∑ z : Bool, ∑ e₁₅ : Bool, ∑ e₁₇ : Bool, ∑ e₃₇ : Bool, ∑ e₃₅ : Bool,
    w3Int x₁ e₁₅ e₁₇ * w3Int z e₃₇ e₃₅ * (if z then -1 else 1) *
      (if e₁₇ then -1 else 1) * (if e₃₅ then -1 else 1) *
      zwZ3CoreInt (!x₂) (!x₀) e₁₅ e₃₅ e₁₇ e₃₇

private lemma zwZ3SumInt_eq (x₀ x₁ x₂ : Bool) :
    zwZ3SumInt x₀ x₁ x₂ =
      if x₀ = x₁ ∧ x₁ = x₂ then (if x₀ then -2 else 2) else 0 := by
  cases x₀ <;> cases x₁ <;> cases x₂ <;> decide

/-- Decomposition of a `3`-legged ZW Z-spider into W-spiders, a `1`-legged Z-spider,
degree-`2` Z-spiders, and scalar factor `1 / 2`. -/
theorem zw_z3_gadget_eq (x₀ x₁ x₂ : Bool) :
    zwZSpiderTensor 3 ![x₀, x₁, x₂] =
      (1 / 2 : ℂ) *
        ∑ z : Bool, ∑ e₀₆ : Bool, ∑ e₂₄ : Bool, ∑ e₁₅ : Bool,
          ∑ e₁₇ : Bool, ∑ e₁₇' : Bool, ∑ e₃₇ : Bool, ∑ e₃₅ : Bool,
          ∑ e₃₅' : Bool, ∑ e₄₅ : Bool, ∑ e₅₆ : Bool, ∑ e₆₇ : Bool, ∑ e₄₇ : Bool,
            wSpiderTensor 2 ![x₀, e₀₆] * wSpiderTensor 2 ![x₂, e₂₄] *
            wSpiderTensor 3 ![x₁, e₁₅, e₁₇] * wSpiderTensor 3 ![z, e₃₇, e₃₅] *
            wSpiderTensor 3 ![e₄₅, e₄₇, e₂₄] * wSpiderTensor 3 ![e₅₆, e₆₇, e₀₆] *
            wSpiderTensor 4 ![e₄₅, e₅₆, e₁₅, e₃₅'] *
            wSpiderTensor 4 ![e₆₇, e₄₇, e₁₇', e₃₇] *
            zwZSpiderTensor 1 ![z] * zwZSpiderTensor 2 ![e₁₇, e₁₇'] *
            zwZSpiderTensor 2 ![e₃₅, e₃₅'] := by
  have hinner : ∀ z e₀₆ e₂₄ e₁₅ e₁₇ e₁₇' e₃₇ e₃₅ e₃₅' : Bool,
      (∑ e₄₅ : Bool, ∑ e₅₆ : Bool, ∑ e₆₇ : Bool, ∑ e₄₇ : Bool,
        wSpiderTensor 2 ![x₀, e₀₆] * wSpiderTensor 2 ![x₂, e₂₄] *
        wSpiderTensor 3 ![x₁, e₁₅, e₁₇] * wSpiderTensor 3 ![z, e₃₇, e₃₅] *
        wSpiderTensor 3 ![e₄₅, e₄₇, e₂₄] * wSpiderTensor 3 ![e₅₆, e₆₇, e₀₆] *
        wSpiderTensor 4 ![e₄₅, e₅₆, e₁₅, e₃₅'] * wSpiderTensor 4 ![e₆₇, e₄₇, e₁₇', e₃₇] *
        zwZSpiderTensor 1 ![z] * zwZSpiderTensor 2 ![e₁₇, e₁₇'] *
        zwZSpiderTensor 2 ![e₃₅, e₃₅']) =
      zwZ3Integrand x₀ x₁ x₂ z e₀₆ e₂₄ e₁₅ e₁₇ e₁₇' e₃₇ e₃₅ e₃₅' := by
    intro z e₀₆ e₂₄ e₁₅ e₁₇ e₁₇' e₃₇ e₃₅ e₃₅'
    trans ∑ e₄₅ : Bool, ∑ e₅₆ : Bool, ∑ e₆₇ : Bool, ∑ e₄₇ : Bool,
        (wSpiderTensor 2 ![x₀, e₀₆] * wSpiderTensor 2 ![x₂, e₂₄] *
          wSpiderTensor 3 ![x₁, e₁₅, e₁₇] * wSpiderTensor 3 ![z, e₃₇, e₃₅] *
          zwZSpiderTensor 1 ![z] * zwZSpiderTensor 2 ![e₁₇, e₁₇'] *
          zwZSpiderTensor 2 ![e₃₅, e₃₅']) *
          (wSpiderTensor 3 ![e₄₅, e₄₇, e₂₄] * wSpiderTensor 3 ![e₅₆, e₆₇, e₀₆] *
            wSpiderTensor 4 ![e₄₅, e₅₆, e₁₅, e₃₅'] * wSpiderTensor 4 ![e₆₇, e₄₇, e₁₇', e₃₇])
    · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp_rw [← Finset.mul_sum]; rfl
  symm
  trans (1 / 2 : ℂ) * (zwZ3SumInt x₀ x₁ x₂ : ℂ)
  · congr 1
    trans ∑ z : Bool, ∑ e₁₅ : Bool, ∑ e₁₇ : Bool, ∑ e₃₇ : Bool, ∑ e₃₅ : Bool,
        wSpiderTensor 3 ![x₁, e₁₅, e₁₇] * wSpiderTensor 3 ![z, e₃₇, e₃₅] *
          zwZSpiderTensor 1 ![z] * (if e₁₇ then -1 else 1) *
          (if e₃₅ then -1 else 1) * zwZ3CycleCore (!x₂) (!x₀) e₁₅ e₃₅ e₁₇ e₃₇
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← zwZ3Integrand_sum x₀ x₁ x₂ z]
      refine Finset.sum_congr rfl fun e₀₆ _ ↦ Finset.sum_congr rfl fun e₂₄ _ ↦
        Finset.sum_congr rfl fun e₁₅ _ ↦ Finset.sum_congr rfl fun e₁₇ _ ↦
        Finset.sum_congr rfl fun e₁₇' _ ↦ Finset.sum_congr rfl fun e₃₇ _ ↦
        Finset.sum_congr rfl fun e₃₅ _ ↦ Finset.sum_congr rfl fun e₃₅' _ ↦
          hinner z e₀₆ e₂₄ e₁₅ e₁₇ e₁₇' e₃₇ e₃₅ e₃₅'
    · simp only [zwZ3SumInt, wSpiderTensor_three_eq_int, zwZ3CycleCore_eq_int, zwZSpiderTensor_one]
      push_cast; rfl
  · rw [zwZ3SumInt_eq]
    cases x₀ <;> cases x₁ <;> cases x₂ <;> simp

/-- W-spider gadget implementing the diagonal matrix `diag(1, 2)`. -/
theorem zw_diag12_gadget_eq (x₀ x₁ : Bool) :
    (∑ y₀ : Bool, ∑ y₁ : Bool, ∑ e₁₂ : Bool, ∑ e₂₃ : Bool, ∑ e₃₄ : Bool, ∑ e₁₄ : Bool,
      wSpiderTensor 2 ![x₀, y₀] * wSpiderTensor 2 ![x₁, y₁] *
      wSpiderTensor 3 ![y₀, e₁₂, e₁₄] * wSpiderTensor 3 ![y₁, e₁₂, e₂₃] *
      wSpiderTensor 2 ![e₂₃, e₃₄] * wSpiderTensor 2 ![e₃₄, e₁₄]) =
      if x₀ = x₁ then (if x₀ then 2 else 1) else 0 := by
  have h0 :
      (∑ y₀ : Bool, ∑ y₁ : Bool, ∑ e₁₂ : Bool, ∑ e₂₃ : Bool, ∑ e₃₄ : Bool, ∑ e₁₄ : Bool,
        wSpiderTensor 2 ![x₀, y₀] * wSpiderTensor 2 ![x₁, y₁] *
        wSpiderTensor 3 ![y₀, e₁₂, e₁₄] * wSpiderTensor 3 ![y₁, e₁₂, e₂₃] *
        wSpiderTensor 2 ![e₂₃, e₃₄] * wSpiderTensor 2 ![e₃₄, e₁₄]) =
      ∑ e₁₂ : Bool, ∑ e₃₄ : Bool,
        wSpiderTensor 3 ![!x₀, e₁₂, !e₃₄] * wSpiderTensor 3 ![!x₁, e₁₂, !e₃₄] := by
    have hswap1 : ∀ y₀ y₁ e₁₂ e₂₃ e₃₄ e₁₄ : Bool,
        wSpiderTensor 2 ![x₀, y₀] * wSpiderTensor 2 ![x₁, y₁] * wSpiderTensor 3 ![y₀, e₁₂, e₁₄] *
          wSpiderTensor 3 ![y₁, e₁₂, e₂₃] * wSpiderTensor 2 ![e₂₃, e₃₄] *
          wSpiderTensor 2 ![e₃₄, e₁₄] =
        wSpiderTensor 2 ![x₀, y₀] * (wSpiderTensor 2 ![x₁, y₁] * (wSpiderTensor 3 ![y₀, e₁₂, e₁₄] *
          wSpiderTensor 3 ![y₁, e₁₂, e₂₃] * wSpiderTensor 2 ![e₂₃, e₃₄] *
          wSpiderTensor 2 ![e₃₄, e₁₄])) := fun _ _ _ _ _ _ ↦ by ring
    simp_rw [hswap1, ← Finset.mul_sum, sum_bool_wSpider2 x₁, sum_bool_wSpider2 x₀]
    refine Finset.sum_congr rfl fun e₁₂ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₃₄ _ ↦ ?_
    have h23 : ∀ e₂₃ e₁₄ : Bool,
        wSpiderTensor 3 ![!x₀, e₁₂, e₁₄] * wSpiderTensor 3 ![!x₁, e₁₂, e₂₃] *
          wSpiderTensor 2 ![e₂₃, e₃₄] * wSpiderTensor 2 ![e₃₄, e₁₄] =
        wSpiderTensor 2 ![e₃₄, e₂₃] * (wSpiderTensor 2 ![e₃₄, e₁₄] *
          (wSpiderTensor 3 ![!x₀, e₁₂, e₁₄] * wSpiderTensor 3 ![!x₁, e₁₂, e₂₃])) := by
      intro e₂₃ e₁₄
      have hsym : wSpiderTensor 2 ![e₂₃, e₃₄] = wSpiderTensor 2 ![e₃₄, e₂₃] := by
        cases e₂₃ <;> cases e₃₄ <;> simp
      rw [hsym]; ring
    simp_rw [h23, ← Finset.mul_sum, sum_bool_wSpider2 e₃₄]
  rw [h0]
  cases x₀ <;> cases x₁ <;> (simp only [Fintype.sum_bool]; simp)
  norm_num

/-- W-spider gadget merging two `1`-legged ZW Z-spiders into a single `1`-legged Z-spider. -/
theorem zw_z1_merge_gadget_eq (x₀ x₁ : Bool) :
    zwZSpiderTensor 1 ![x₀] * zwZSpiderTensor 1 ![x₁] =
      ∑ u : Bool, ∑ v : Bool, ∑ w : Bool, ∑ y : Bool, ∑ z : Bool,
        wSpiderTensor 3 ![x₀, u, v] * wSpiderTensor 2 ![x₁, y] *
        wSpiderTensor 3 ![y, u, w] * wSpiderTensor 3 ![v, w, z] *
        zwZSpiderTensor 1 ![z] := by
  have hcollapse :
      (∑ u : Bool, ∑ v : Bool, ∑ w : Bool, ∑ y : Bool, ∑ z : Bool,
        wSpiderTensor 3 ![x₀, u, v] * wSpiderTensor 2 ![x₁, y] *
        wSpiderTensor 3 ![y, u, w] * wSpiderTensor 3 ![v, w, z] *
        zwZSpiderTensor 1 ![z]) =
      ∑ u : Bool, ∑ v : Bool, ∑ w : Bool, ∑ z : Bool,
        wSpiderTensor 3 ![x₀, u, v] * wSpiderTensor 3 ![!x₁, u, w] *
        wSpiderTensor 3 ![v, w, z] * zwZSpiderTensor 1 ![z] := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun w _ ↦ ?_
    have hy : ∀ y z : Bool,
        wSpiderTensor 3 ![x₀, u, v] * wSpiderTensor 2 ![x₁, y] * wSpiderTensor 3 ![y, u, w] *
          wSpiderTensor 3 ![v, w, z] * zwZSpiderTensor 1 ![z] =
        wSpiderTensor 2 ![x₁, y] * (wSpiderTensor 3 ![x₀, u, v] * wSpiderTensor 3 ![y, u, w] *
          wSpiderTensor 3 ![v, w, z] * zwZSpiderTensor 1 ![z]) := fun _ _ ↦ by ring
    simp_rw [hy, ← Finset.mul_sum, sum_bool_wSpider2 x₁]
  rw [hcollapse]
  cases x₀ <;> cases x₁ <;> simp only [Fintype.sum_bool] <;> simp

/-! ### Section 6: Clause-Gadget Cycle-Cover Algebra for the Matrix Permanent -/

/-- The symmetric `4 × 4` integer edge-weight matrix of the monotone 2-SAT clause gadget. -/
@[expose]
def permClauseGadgetMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j : Fin 4 ↦
    match i.1, j.1 with
    | 0, 2 | 0, 3 | 1, 2 | 2, 0 | 2, 1 | 3, 0 => 1
    | 1, 3 | 3, 1 => -1
    | 2, 2 | 3, 3 => 2
    | _, _ => 0

theorem permClauseGadgetMatrix_entry (i j : Fin 4) :
    permClauseGadgetMatrix i j =
      match i.1, j.1 with
      | 0, 2 | 0, 3 | 1, 2 | 2, 0 | 2, 1 | 3, 0 => 1
      | 1, 3 | 3, 1 => -1
      | 2, 2 | 3, 3 => 2
      | _, _ => 0 := rfl

private def permClauseGadgetEffectiveMatrix (in₀ out₀ in₁ out₁ : Bool) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j : Fin 4 ↦
    if i = 0 ∧ out₀ then
      if in₀ then (if j = 0 then 1 else 0) else if in₁ ∧ !out₁ then (if j = 1 then 1 else 0) else 0
    else if i = 1 ∧ out₁ then
      if in₁ then (if j = 1 then 1 else 0) else if in₀ ∧ !out₀ then (if j = 0 then 1 else 0) else 0
    else if (j = 0 ∧ in₀) ∨ (j = 1 ∧ in₁) then 0
    else permClauseGadgetMatrix i j

/-- Total cycle-cover completion weight of the `4`-vertex clause gadget given external
incoming/outgoing edge indicators `(in₀, out₀)` at input `0` and `(in₁, out₁)` at input `1`. -/
def permClauseGadgetWeight (in₀ out₀ in₁ out₁ : Bool) : ℤ :=
  if ((in₀ != out₀) != (in₁ != out₁)) ∨ (in₀ && !out₀ && in₁ && !out₁) ∨
      (!in₀ && out₀ && !in₁ && out₁) then 0
  else (permClauseGadgetEffectiveMatrix in₀ out₀ in₁ out₁).permanent

private lemma permanent_fin_succ_two {R : Type*} [CommSemiring R] {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    M.permanent =
      ∑ i : Fin (n + 2), M i 0 * (M.submatrix i.succAbove Fin.succ).permanent := by
  rw [Matrix.permanent]
  have heq :
      (∑ p : Fin (n + 2) × Equiv.Perm (Fin (n + 1)),
        M p.1 0 * ∏ j : Fin (n + 1), M (p.1.succAbove (p.2 j)) j.succ) =
      ∑ σ : Equiv.Perm (Fin (n + 2)), ∏ k : Fin (n + 2), M (σ k) k := by
    refine Fintype.sum_equiv (M := R) (Equiv.Perm.decomposeFin' (n := n)).symm
      (fun p ↦ M p.1 0 * ∏ j : Fin (n + 1), M (p.1.succAbove (p.2 j)) j.succ)
      (fun σ ↦ ∏ k : Fin (n + 2), M (σ k) k)
      fun ⟨i, σ⟩ ↦ ?_
    simp_rw [Fin.prod_univ_succ, Equiv.Perm.decomposeFin'_symm,
      Equiv.Perm.decomposeFin'Symm_zero, Equiv.Perm.decomposeFin'Symm_succ]
  rw [← heq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [← Finset.mul_sum]
  rfl

private lemma permanent_fin4_eq (M : Matrix (Fin 4) (Fin 4) ℤ) :
    M.permanent =
      ∑ i : Fin 4, M i 0 *
        ∑ j : Fin 3, M (i.succAbove j) 1 *
          (M (i.succAbove (j.succAbove 0)) 2 * M (i.succAbove (j.succAbove 1)) 3 +
           M (i.succAbove (j.succAbove 1)) 2 * M (i.succAbove (j.succAbove 0)) 3) := by
  rw [permanent_fin_succ_two M]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [permanent_fin_succ_two (M.submatrix i.succAbove Fin.succ : Matrix (Fin 3) (Fin 3) ℤ)]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [permanent_fin_succ_two
    ((M.submatrix i.succAbove Fin.succ).submatrix j.succAbove Fin.succ : Matrix (Fin 2) (Fin 2) ℤ),
    Fin.sum_univ_two]
  congr 1; simp only [Matrix.permanent, Fin.eq_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove]
  simp

private lemma permanent_fin4_expanded (M : Matrix (Fin 4) (Fin 4) ℤ) :
    M.permanent =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 + M 3 2 * M 2 3) +
        M 2 1 * (M 1 2 * M 3 3 + M 3 2 * M 1 3) + M 3 1 * (M 1 2 * M 2 3 + M 2 2 * M 1 3)) +
      M 1 0 * (M 0 1 * (M 2 2 * M 3 3 + M 3 2 * M 2 3) +
        M 2 1 * (M 0 2 * M 3 3 + M 3 2 * M 0 3) + M 3 1 * (M 0 2 * M 2 3 + M 2 2 * M 0 3)) +
      M 2 0 * (M 0 1 * (M 1 2 * M 3 3 + M 3 2 * M 1 3) +
        M 1 1 * (M 0 2 * M 3 3 + M 3 2 * M 0 3) + M 3 1 * (M 0 2 * M 1 3 + M 1 2 * M 0 3)) +
      M 3 0 * (M 0 1 * (M 1 2 * M 2 3 + M 2 2 * M 1 3) +
        M 1 1 * (M 0 2 * M 2 3 + M 2 2 * M 0 3) + M 2 1 * (M 0 2 * M 1 3 + M 1 2 * M 0 3)) := by
  simp_rw [permanent_fin4_eq, Fin.sum_univ_four, Fin.sum_univ_three]
  simp [Fin.succAbove]

/-- Exact characterization of the `4`-vertex clause-gadget completion weight: it equals `4`
if and only if the external partial cover is consistent with a variable assignment (`in₀ = out₀`
and `in₁ = out₁`) that satisfies the monotone clause (`in₀ ∨ in₁`), and `0` otherwise. -/
theorem permClauseGadgetWeight_spec (in₀ out₀ in₁ out₁ : Bool) :
    permClauseGadgetWeight in₀ out₀ in₁ out₁ =
      if (in₀ == out₀) && (in₁ == out₁) && (in₀ || in₁) then 4 else 0 := by
  cases in₀ <;> cases out₀ <;> cases in₁ <;> cases out₁ <;> simp [permClauseGadgetWeight,
    permanent_fin4_expanded, permClauseGadgetEffectiveMatrix, permClauseGadgetMatrix]

/-- Variable index appearing at slot `(j, isSecond)` of a monotone 2-SAT formula `φ`. -/
@[expose]
def slotVar {n : ℕ} (φ : List (Fin n × Fin n)) : Fin φ.length × Bool → Fin n
  | (j, false) => φ[j].1
  | (j, true) => φ[j].2

@[simp] theorem slotVar_false {n : ℕ} (φ : List (Fin n × Fin n)) (j : Fin φ.length) :
    slotVar φ (j, false) = φ[j].1 := rfl

@[simp] theorem slotVar_true {n : ℕ} (φ : List (Fin n × Fin n)) (j : Fin φ.length) :
    slotVar φ (j, true) = φ[j].2 := rfl

/-- Ordered list of clause-input slots `(j, isSecond)` where variable `v` occurs in `φ`. -/
@[expose]
def varSlots {n : ℕ} (φ : List (Fin n × Fin n)) (v : Fin n) :
    List (Fin φ.length × Bool) :=
  ((List.finRange φ.length).flatMap fun j ↦ [(j, false), (j, true)]).filter
    fun p ↦ slotVar φ p == v

theorem varSlots_eq_filter {n : ℕ} (φ : List (Fin n × Fin n)) (v : Fin n) :
    varSlots φ v = ((List.finRange φ.length).flatMap fun j ↦ [(j, false), (j, true)]).filter
      fun p ↦ slotVar φ p == v := rfl

theorem mem_varSlots {n : ℕ} (φ : List (Fin n × Fin n)) (v : Fin n)
    (j : Fin φ.length) (s : Bool) :
    (j, s) ∈ varSlots φ v ↔ slotVar φ (j, s) = v := by
  simp only [varSlots, List.mem_filter, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq]
  constructor
  · rintro ⟨⟨j', h | h⟩, hv⟩ <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;> exact hv
  · intro hv
    cases s
    · exact ⟨⟨j, Or.inl rfl⟩, hv⟩
    · exact ⟨⟨j, Or.inr rfl⟩, hv⟩

private lemma slot_link_eq {n : ℕ} (φ : List (Fin n × Fin n))
    (cycleEdges : (v : Fin n) → Fin ((varSlots φ v).length + 1) → Bool)
    (in₀ out₀ in₁ out₁ : Fin φ.length → Bool)
    (hlink : ∀ (v : Fin n) (r : Fin (varSlots φ v).length),
      let p := (varSlots φ v)[r]
      (if p.2 then in₁ p.1 else in₀ p.1) = cycleEdges v r.castSucc ∧
      (if p.2 then out₁ p.1 else out₀ p.1) = cycleEdges v r.succ)
    (j : Fin φ.length) :
    (∃ r₀ : Fin (varSlots φ φ[j].1).length,
      in₀ j = cycleEdges φ[j].1 r₀.castSucc ∧ out₀ j = cycleEdges φ[j].1 r₀.succ) ∧
    (∃ r₁ : Fin (varSlots φ φ[j].2).length,
      in₁ j = cycleEdges φ[j].2 r₁.castSucc ∧ out₁ j = cycleEdges φ[j].2 r₁.succ) := by
  constructor
  · obtain ⟨r₀, hr₀, hget₀⟩ := List.mem_iff_getElem.mp ((mem_varSlots φ φ[j].1 j false).mpr rfl)
    have hl := hlink φ[j].1 ⟨r₀, hr₀⟩
    simp only [Fin.getElem_fin] at hl hget₀
    rw [hget₀] at hl
    exact ⟨⟨r₀, hr₀⟩, hl⟩
  · obtain ⟨r₁, hr₁, hget₁⟩ := List.mem_iff_getElem.mp ((mem_varSlots φ φ[j].2 j true).mpr rfl)
    have hl := hlink φ[j].2 ⟨r₁, hr₁⟩
    simp only [Fin.getElem_fin] at hl hget₁
    rw [hget₁] at hl
    exact ⟨⟨r₁, hr₁⟩, hl⟩

/-- Total completion weight across a monotone 2-SAT formula `φ` (a list of variable pairs)
under a partial cover of the variable cycles: each variable `v` has a directed cycle of edges
`cycleEdges v` threading its occurrences `varSlots φ v`. The product of clause-gadget
completion weights equals `4^m` if and only if the partial cover is induced by a satisfying
Boolean assignment `x : Fin n → Bool` of `φ` (uniquely determined as `x v = cycleEdges v 0`),
and `0` otherwise. -/
theorem monTwoSAT_gadget_prod_spec {n : ℕ} (φ : List (Fin n × Fin n))
    (cycleEdges : (v : Fin n) → Fin ((varSlots φ v).length + 1) → Bool)
    (in₀ out₀ in₁ out₁ : Fin φ.length → Bool)
    (hlink : ∀ (v : Fin n) (r : Fin (varSlots φ v).length),
      let p := (varSlots φ v)[r]
      (if p.2 then in₁ p.1 else in₀ p.1) = cycleEdges v r.castSucc ∧
      (if p.2 then out₁ p.1 else out₀ p.1) = cycleEdges v r.succ) :
    (∏ j : Fin φ.length, permClauseGadgetWeight (in₀ j) (out₀ j) (in₁ j) (out₁ j)) =
      if ∃ x : Fin n → Bool,
          (∀ v : Fin n, ∀ r : Fin ((varSlots φ v).length + 1), cycleEdges v r = x v) ∧
          (∀ j : Fin φ.length, (x φ[j].1 || x φ[j].2) = true) then
        (4 : ℤ) ^ φ.length
      else 0 := by
  simp_rw [permClauseGadgetWeight_spec]
  by_cases hsat : ∃ x : Fin n → Bool,
      (∀ v : Fin n, ∀ r : Fin ((varSlots φ v).length + 1), cycleEdges v r = x v) ∧
      (∀ j : Fin φ.length, (x φ[j].1 || x φ[j].2) = true)
  · simp only [hsat, ↓reduceIte]
    obtain ⟨x, hcyc, hcl⟩ := hsat
    have hprod : (∏ j : Fin φ.length,
        if (in₀ j == out₀ j) && (in₁ j == out₁ j) && (in₀ j || in₁ j) then (4 : ℤ) else 0) =
        ∏ _j : Fin φ.length, (4 : ℤ) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      obtain ⟨⟨r₀, hin₀, hout₀⟩, ⟨r₁, hin₁, hout₁⟩⟩ :=
        slot_link_eq φ cycleEdges in₀ out₀ in₁ out₁ hlink j
      have hclj : (x φ[j].1 || x φ[j].2) = true := hcl j
      rw [hin₀, hout₀, hin₁, hout₁, hcyc _ _, hcyc _ _, hcyc _ _, hcyc _ _]
      simp only [Fin.getElem_fin] at hclj ⊢
      cases hx1 : x φ[j.1].1 <;> cases hx2 : x φ[j.1].2 <;> simp_all
    rw [hprod, Finset.prod_const, Finset.card_fin]
  · simp only [hsat, ↓reduceIte]
    by_contra hne
    have hforall : ∀ j : Fin φ.length,
        (in₀ j == out₀ j) && (in₁ j == out₁ j) && (in₀ j || in₁ j) = true := by
      intro j
      by_contra hfj
      have hfj' : ((in₀ j == out₀ j) && (in₁ j == out₁ j) && (in₀ j || in₁ j)) = false := by
        cases h : (in₀ j == out₀ j) && (in₁ j == out₁ j) && (in₀ j || in₁ j)
        · rfl
        · exact False.elim (hfj h)
      apply hne
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [hfj']
    have hconst : ∀ (v : Fin n) (r : Fin ((varSlots φ v).length + 1)),
        cycleEdges v r = cycleEdges v 0 := by
      intro v r
      induction r using Fin.induction with
      | zero => rfl
      | succ r ih =>
        have hl := hlink v r
        set p := (varSlots φ v)[r]
        have hp := hforall p.1
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        cases hp2 : p.2
        · simp only [hp2, Bool.false_eq_true, ↓reduceIte] at hl
          rw [← hl.2, ← hp.1.1, hl.1, ih]
        · simp only [hp2, ↓reduceIte] at hl
          rw [← hl.2, ← hp.1.2, hl.1, ih]
    apply hsat
    refine ⟨fun v ↦ cycleEdges v 0, hconst, fun j ↦ ?_⟩
    obtain ⟨⟨r₀, hin₀, _⟩, ⟨r₁, hin₁, _⟩⟩ := slot_link_eq φ cycleEdges in₀ out₀ in₁ out₁ hlink j
    have hj := hforall j
    simp only [Bool.and_eq_true] at hj
    rw [hin₀, hin₁, hconst φ[j].1 r₀.castSucc, hconst φ[j].2 r₁.castSucc] at hj
    simpa using hj.2

end Papers.arxiv_2304_02524
