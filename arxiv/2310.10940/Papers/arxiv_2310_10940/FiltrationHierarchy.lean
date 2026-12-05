module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Updike, Joshua Burby, "A BBGKY-like
   Hierarchy for Quantum Field Theories", arXiv:2310.10940 (v1),
   https://arxiv.org/abs/2310.10940v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.PNat.Interval
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Papers.arxiv_2310_10940.QuantumPhaseSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.PNat.Basic

/-!
# Operator Filtrations and the Quantum Lie-Poisson Hierarchy

Section 3 Part 2 (`\label{sec:3}`, lines 117-149, Equations 5-10) of Michael H. Updike and
Joshua W. Burby, *A BBGKY-like Hierarchy for Quantum Field Theories*, `arXiv:2310.10940v1`,
formalized under standard Lean axioms over an arbitrary complete complex Hilbert space `H`.
-/

public section
noncomputable section
namespace Papers.arxiv_2310_10940
open ContinuousLinearMap (adjoint)
open InnerProductSpace PaperLib.OperatorIdeal TauCeti
open scoped ComplexOrder DirectSum InnerProductSpace
universe u
/-- Shifted degree addition `(n, m) ↦ n + m - 1` on `ℕ+`. -/
def shiftIndex (n m : ℕ+) : ℕ+ := ⟨(n : ℕ) + (m : ℕ) - 1, by have := n.pos; have := m.pos; omega⟩
@[simp, grind =] theorem coe_shiftIndex (n m : ℕ+) : ((shiftIndex n m : ℕ+) : ℕ) = n + m - 1 :=
  (rfl)
@[simp, grind =] theorem shiftIndex_one_left (m : ℕ+) : shiftIndex 1 m = m := PNat.eq (by simp)
@[simp, grind =] theorem shiftIndex_one_right (n : ℕ+) : shiftIndex n 1 = n := PNat.eq (by simp)
@[grind =] theorem shiftIndex_comm (n m : ℕ+) : shiftIndex n m = shiftIndex m n :=
  PNat.eq (by simp [Nat.add_comm])
@[simp, grind =] theorem shiftIndex_assoc (n m k : ℕ+) :
    shiftIndex (shiftIndex n m) k = shiftIndex n (shiftIndex m k) := by
  apply PNat.eq; have := n.pos; have := m.pos; have := k.pos; simp only [coe_shiftIndex]; omega
@[simp] theorem shiftIndex_eq_one_iff {n m : ℕ+} : shiftIndex n m = 1 ↔ n = 1 ∧ m = 1 := by
  rw [← PNat.coe_inj, ← PNat.coe_inj, ← PNat.coe_inj]
  have := n.pos; have := m.pos; simp only [coe_shiftIndex, PNat.one_coe]; omega
theorem shiftIndex_eq_two_iff {n m : ℕ+} :
    shiftIndex n m = 2 ↔ (n = 2 ∧ m = 1) ∨ (n = 1 ∧ m = 2) := by
  rw [← PNat.coe_inj]; have := n.pos; have := m.pos
  refine ⟨fun h ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl⟩
  rw [coe_shiftIndex, show ((2 : ℕ+) : ℕ) = 2 from rfl] at h
  exact ((by omega : ((n : ℕ) = 2 ∧ (m : ℕ) = 1) ∨ ((n : ℕ) = 1 ∧ (m : ℕ) = 2)).imp
    (fun ⟨h1, h2⟩ ↦ ⟨PNat.eq h1, PNat.eq h2⟩) (fun ⟨h1, h2⟩ ↦ ⟨PNat.eq h1, PNat.eq h2⟩))
theorem le_shiftIndex_left (n m : ℕ+) : n ≤ shiftIndex n m := by
  rw [← PNat.coe_le_coe, coe_shiftIndex]; have := m.pos; omega

/-- Increasing `ℕ+`-indexed Lie filtration `𝔤₁ ⊆ 𝔤₂ ⊆ ⋯ ⊆ 𝔤` with `-i [𝔤_n, 𝔤_m] ⊆ 𝔤_{n+m-1}`. -/
@[ext] structure LieFiltration (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The `n`-th operator subspace `𝔤_n ⊆ HermitianOp H`. -/
  subspace : ℕ+ → Submodule ℝ (HermitianOp H)
  /-- Monotonicity `n ≤ m → 𝔤_n ≤ 𝔤_m`. -/
  mono : Monotone subspace
  /-- Shifted Lie bracket closure `A ∈ 𝔤_n → B ∈ 𝔤_m → ⁅A, B⁆ ∈ 𝔤_{n+m-1}`. -/
  lie_mem : ∀ {n m : ℕ+} {A B : HermitianOp H},
    A ∈ subspace n → B ∈ subspace m → ⁅A, B⁆ ∈ subspace (shiftIndex n m)
/-- Operator filtration of `HermitianOp H`: a `LieFiltration H` with dense union `⋃ 𝔤_n`. -/
@[ext] structure OperatorFiltration (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] extends LieFiltration H where
  /-- Topological density of `⋃ n : ℕ+, 𝔤_n` in `HermitianOp H`. -/
  dense_iUnion : Dense (⋃ n : ℕ+, (subspace n : Set (HermitianOp H)))
/-- Constant full operator filtration `𝔤_n = ⊤` for all `n : ℕ+`. -/
def OperatorFiltration.constTop (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : OperatorFiltration H where
  subspace _ := ⊤
  mono _ _ _ := le_rfl
  lie_mem _ _ := Submodule.mem_top
  dense_iUnion := by
    rw [show (⋃ _ : ℕ+, ((⊤ : Submodule ℝ (HermitianOp H)) : Set (HermitianOp H))) = Set.univ from
      Set.iUnion_const Set.univ]; exact dense_univ
/-- Direct sum `𝔊 = ⨁_{i=1}^∞ 𝔤_i` of a `LieFiltration H`, carrying the shifted Lie bracket. -/
@[ext] structure FiltrationDirectSum {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ℱ : LieFiltration H) where
  /-- Underlying finitely supported family in `⨁ i : ℕ+, ℱ.subspace i`. -/
  toDirectSum : ⨁ i : ℕ+, ℱ.subspace i

section FiltrationTheory
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
@[simp, grind =] theorem OperatorFiltration.constTop_subspace (n : ℕ+) :
    (OperatorFiltration.constTop H).subspace n = ⊤ := (rfl)

namespace FiltrationDirectSum
variable {ℱ : LieFiltration H}
theorem toDirectSum_injective (ℱ : LieFiltration H) :
    Function.Injective (toDirectSum (ℱ := ℱ)) := fun _ _ ↦ FiltrationDirectSum.ext
/-- Zero element of `FiltrationDirectSum ℱ`. -/
instance instZero (ℱ : LieFiltration H) : Zero (FiltrationDirectSum ℱ) := ⟨⟨0⟩⟩
/-- Addition on `FiltrationDirectSum ℱ`. -/
instance instAdd (ℱ : LieFiltration H) : Add (FiltrationDirectSum ℱ) := ⟨fun x y ↦ ⟨x.1 + y.1⟩⟩
/-- Negation on `FiltrationDirectSum ℱ`. -/
instance instNeg (ℱ : LieFiltration H) : Neg (FiltrationDirectSum ℱ) := ⟨fun x ↦ ⟨-x.1⟩⟩
/-- Subtraction on `FiltrationDirectSum ℱ`. -/
instance instSub (ℱ : LieFiltration H) : Sub (FiltrationDirectSum ℱ) := ⟨fun x y ↦ ⟨x.1 - y.1⟩⟩
/-- Natural-number scalar multiplication on `FiltrationDirectSum ℱ`. -/
instance instSMulNat (ℱ : LieFiltration H) : SMul ℕ (FiltrationDirectSum ℱ) :=
  ⟨fun n x ↦ ⟨n • x.1⟩⟩
/-- Integer scalar multiplication on `FiltrationDirectSum ℱ`. -/
instance instSMulInt (ℱ : LieFiltration H) : SMul ℤ (FiltrationDirectSum ℱ) :=
  ⟨fun z x ↦ ⟨z • x.1⟩⟩
/-- Real scalar multiplication on `FiltrationDirectSum ℱ`. -/
instance instSMulReal (ℱ : LieFiltration H) : SMul ℝ (FiltrationDirectSum ℱ) :=
  ⟨fun r x ↦ ⟨r • x.1⟩⟩
@[simp, grind =] theorem toDirectSum_zero (ℱ : LieFiltration H) :
    (0 : FiltrationDirectSum ℱ).toDirectSum = 0 := (rfl)
@[simp, grind =] theorem toDirectSum_add (x y : FiltrationDirectSum ℱ) :
    (x + y).toDirectSum = x.toDirectSum + y.toDirectSum := (rfl)
@[simp, grind =] theorem toDirectSum_smul (r : ℝ) (x : FiltrationDirectSum ℱ) :
    (r • x).toDirectSum = r • x.toDirectSum := (rfl)
/-- Additive commutative group structure on `FiltrationDirectSum ℱ`. -/
instance instAddCommGroup (ℱ : LieFiltration H) : AddCommGroup (FiltrationDirectSum ℱ) :=
  (toDirectSum_injective ℱ).addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Real vector space structure on `FiltrationDirectSum ℱ`. -/
instance instModuleReal (ℱ : LieFiltration H) : Module ℝ (FiltrationDirectSum ℱ) :=
  (toDirectSum_injective ℱ).module ℝ
    { toFun := toDirectSum, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } fun _ _ ↦ rfl
/-- Canonical `ℝ`-linear equivalence `FiltrationDirectSum ℱ ≃ₗ[ℝ] ⨁ i : ℕ+, ℱ.subspace i`. -/
def equivDirectSum (ℱ : LieFiltration H) : FiltrationDirectSum ℱ ≃ₗ[ℝ] ⨁ i : ℕ+, ℱ.subspace i :=
  { toFun := toDirectSum, invFun := fun d ↦ ⟨d⟩, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
@[simp, grind =] theorem equivDirectSum_apply (x : FiltrationDirectSum ℱ) :
    equivDirectSum ℱ x = x.toDirectSum := (rfl)
/-- Projection onto the `i`-th filtration component `x_i ∈ ℱ.subspace i`. -/
def component (x : FiltrationDirectSum ℱ) (i : ℕ+) : ℱ.subspace i :=
  DirectSum.component ℝ ℕ+ (fun j ↦ ℱ.subspace j) i x.toDirectSum
theorem component_def (x : FiltrationDirectSum ℱ) (i : ℕ+) :
    x.component i = DirectSum.component ℝ ℕ+ (fun j ↦ ℱ.subspace j) i x.toDirectSum := (rfl)
/-- Component projection bundled as `FiltrationDirectSum ℱ →ₗ[ℝ] ℱ.subspace i`. -/
def componentLM (ℱ : LieFiltration H) (i : ℕ+) : FiltrationDirectSum ℱ →ₗ[ℝ] ℱ.subspace i :=
  (DirectSum.component ℝ ℕ+ (fun j ↦ ℱ.subspace j) i).comp (equivDirectSum ℱ).toLinearMap
@[simp, grind =] theorem componentLM_apply (ℱ : LieFiltration H) (i : ℕ+)
    (x : FiltrationDirectSum ℱ) : componentLM ℱ i x = x.component i := (rfl)
@[simp, grind =] theorem component_zero (ℱ : LieFiltration H) (i : ℕ+) :
    (0 : FiltrationDirectSum ℱ).component i = 0 := map_zero (componentLM ℱ i)
@[simp, grind =] theorem component_add (x y : FiltrationDirectSum ℱ) (i : ℕ+) :
    (x + y).component i = x.component i + y.component i := map_add (componentLM ℱ i) x y
@[simp, grind =] theorem component_smul (r : ℝ) (x : FiltrationDirectSum ℱ) (i : ℕ+) :
    (r • x).component i = r • x.component i := map_smul (componentLM ℱ i) r x
/-- Finite support `Finset ℕ+` of an element `x : FiltrationDirectSum ℱ`. -/
def support (x : FiltrationDirectSum ℱ) : Finset ℕ+ := by classical exact x.toDirectSum.support
@[simp, grind =] theorem mem_support_iff {x : FiltrationDirectSum ℱ} {i : ℕ+} :
    i ∈ x.support ↔ x.component i ≠ 0 := by
  classical simp [support, component_def, ← DirectSum.apply_eq_component]
theorem component_eq_zero_of_notMem_support {x : FiltrationDirectSum ℱ} {i : ℕ+}
    (hi : i ∉ x.support) : x.component i = 0 := not_ne_iff.1 (mt mem_support_iff.2 hi)
theorem ext_component {x y : FiltrationDirectSum ℱ}
    (h : ∀ i : ℕ+, x.component i = y.component i) : x = y :=
  FiltrationDirectSum.ext (DirectSum.ext_component ℝ h)
theorem ext_coe_component {x y : FiltrationDirectSum ℱ}
    (h : ∀ i : ℕ+, (x.component i : HermitianOp H) = (y.component i : HermitianOp H)) : x = y :=
  ext_component fun i ↦ Subtype.ext (h i)
/-- Single-level `ℝ`-linear inclusion `ℱ.subspace i →ₗ[ℝ] FiltrationDirectSum ℱ`. -/
def single (ℱ : LieFiltration H) (i : ℕ+) : ℱ.subspace i →ₗ[ℝ] FiltrationDirectSum ℱ :=
  (equivDirectSum ℱ).symm.toLinearMap.comp (DirectSum.lof ℝ ℕ+ (fun j ↦ ℱ.subspace j) i)
@[simp, grind =] theorem toDirectSum_single (ℱ : LieFiltration H) (i : ℕ+) (a : ℱ.subspace i) :
    (single ℱ i a).toDirectSum = DirectSum.lof ℝ ℕ+ (fun j ↦ ℱ.subspace j) i a := (rfl)
@[simp, grind =] theorem component_single_self (ℱ : LieFiltration H) (i : ℕ+) (a : ℱ.subspace i) :
    (single ℱ i a).component i = a :=
  DirectSum.component.lof_self ℝ (M := fun j ↦ ℱ.subspace j) i a
@[simp] theorem coe_component_single (ℱ : LieFiltration H) (i j : ℕ+) (a : ℱ.subspace i) :
    ((single ℱ i a).component j : HermitianOp H) = if i = j then (a : HermitianOp H) else 0 := by
  rw [component_def, toDirectSum_single, DirectSum.component.of]
  split_ifs with hij; · subst hij; rfl
  · exact Submodule.coe_zero
/-- Direct-sum induction principle for `FiltrationDirectSum ℱ`. -/
theorem induction_on {motive : FiltrationDirectSum ℱ → Prop}
    (x : FiltrationDirectSum ℱ) (zero : motive 0)
    (single : ∀ (i : ℕ+) (a : ℱ.subspace i), motive (single ℱ i a))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  rcases x with ⟨d⟩; refine DirectSum.induction_on d zero (fun i a ↦ ?_) fun d₁ d₂ h₁ h₂ ↦
    add ⟨d₁⟩ ⟨d₂⟩ h₁ h₂
  rw [← DirectSum.lof_eq_of ℝ]; exact single i a
theorem sum_support_single (x : FiltrationDirectSum ℱ) :
    ∑ i ∈ x.support, single ℱ i (x.component i) = x := by
  classical
  apply (equivDirectSum ℱ).injective; rw [map_sum]
  simpa only [support, equivDirectSum_apply, toDirectSum_single, DirectSum.lof_eq_of,
    component_def, ← DirectSum.apply_eq_component] using DirectSum.sum_support_of x.toDirectSum
end FiltrationDirectSum
section WithFiltration
variable {ℱ : LieFiltration H}
private theorem ext_linearMap_of_single {M : Type*} [AddCommGroup M] [Module ℝ M]
    {f g : FiltrationDirectSum ℱ →ₗ[ℝ] M} (h : ∀ (i : ℕ+) (a : ℱ.subspace i),
      f (FiltrationDirectSum.single ℱ i a) = g (FiltrationDirectSum.single ℱ i a)) : f = g := by
  ext x; induction x using FiltrationDirectSum.induction_on with
  | zero => simp | single i a => exact h i a | add u v hu hv => simp [map_add, hu, hv]
private def singlePairBracketLM (ℱ : LieFiltration H) (n m : ℕ+) :
    ℱ.subspace n →ₗ[ℝ] ℱ.subspace m →ₗ[ℝ] FiltrationDirectSum ℱ :=
  LinearMap.mk₂ ℝ
    (fun A B ↦ FiltrationDirectSum.single ℱ (shiftIndex n m) ⟨⁅A.1, B.1⁆, ℱ.lie_mem A.2 B.2⟩)
    (fun A₁ A₂ B ↦ by rw [← map_add]; exact congrArg _ (Subtype.ext (add_lie A₁.1 A₂.1 B.1)))
    (fun r A B ↦ by rw [← map_smul]; exact congrArg _ (Subtype.ext (smul_lie r A.1 B.1)))
    (fun A B₁ B₂ ↦ by rw [← map_add]; exact congrArg _ (Subtype.ext (lie_add A.1 B₁.1 B₂.1)))
    (fun r A B ↦ by rw [← map_smul]; exact congrArg _ (Subtype.ext (lie_smul r A.1 B.1)))
/-- Shifted `ℝ`-bilinear Lie bracket on `FiltrationDirectSum ℱ`. -/
def filtrationLieBilinear (ℱ : LieFiltration H) :
    FiltrationDirectSum ℱ →ₗ[ℝ] FiltrationDirectSum ℱ →ₗ[ℝ] FiltrationDirectSum ℱ :=
  (DirectSum.toModule ℝ ℕ+ (FiltrationDirectSum ℱ →ₗ[ℝ] FiltrationDirectSum ℱ) fun n ↦
    ((DirectSum.toModule ℝ ℕ+ (ℱ.subspace n →ₗ[ℝ] FiltrationDirectSum ℱ) fun m ↦
      (singlePairBracketLM ℱ n m).flip).comp
      (FiltrationDirectSum.equivDirectSum ℱ).toLinearMap).flip).comp
    (FiltrationDirectSum.equivDirectSum ℱ).toLinearMap
@[simp] theorem filtrationLieBilinear_single (ℱ : LieFiltration H) (n m : ℕ+) (A : ℱ.subspace n)
    (B : ℱ.subspace m) : filtrationLieBilinear ℱ (FiltrationDirectSum.single ℱ n A)
      (FiltrationDirectSum.single ℱ m B) =
      FiltrationDirectSum.single ℱ (shiftIndex n m) ⟨⁅A.1, B.1⁆, ℱ.lie_mem A.2 B.2⟩ := by
  simp [filtrationLieBilinear, singlePairBracketLM, DirectSum.toModule_lof]
/-- Shifted Lie bracket operation `⁅x, y⁆` on `FiltrationDirectSum ℱ`. -/
instance instBracketFiltrationDirectSum (ℱ : LieFiltration H) :
    Bracket (FiltrationDirectSum ℱ) (FiltrationDirectSum ℱ) :=
  ⟨fun x y ↦ filtrationLieBilinear ℱ x y⟩
theorem FiltrationDirectSum.lie_def (x y : FiltrationDirectSum ℱ) :
    ⁅x, y⁆ = filtrationLieBilinear ℱ x y := (rfl)
@[simp, grind =] theorem FiltrationDirectSum.single_lie_single (ℱ : LieFiltration H) (n m : ℕ+)
    (A : ℱ.subspace n) (B : ℱ.subspace m) :
    ⁅FiltrationDirectSum.single ℱ n A, FiltrationDirectSum.single ℱ m B⁆ =
      FiltrationDirectSum.single ℱ (shiftIndex n m) ⟨⁅A.1, B.1⁆, ℱ.lie_mem A.2 B.2⟩ :=
  filtrationLieBilinear_single ℱ n m A B
/-- Lie ring structure on `FiltrationDirectSum ℱ` under the shifted Lie bracket. -/
instance instLieRingFiltrationDirectSum (ℱ : LieFiltration H) :
    LieRing (FiltrationDirectSum ℱ) where
  add_lie _ _ _ := by simp [FiltrationDirectSum.lie_def]
  lie_add _ _ _ := by simp [FiltrationDirectSum.lie_def]
  lie_self x := by
    have hswap : filtrationLieBilinear ℱ + (filtrationLieBilinear ℱ).flip = 0 := by
      refine ext_linearMap_of_single fun n A ↦ ext_linearMap_of_single fun m B ↦ ?_
      apply FiltrationDirectSum.ext_coe_component; intro k
      simp only [LinearMap.add_apply, LinearMap.flip_apply, LinearMap.zero_apply,
        filtrationLieBilinear_single, FiltrationDirectSum.component_add, Submodule.coe_add,
        FiltrationDirectSum.coe_component_single, FiltrationDirectSum.component_zero,
        ZeroMemClass.coe_zero, shiftIndex_comm m n]
      split_ifs; · rw [← lie_skew B.1 A.1, add_neg_cancel]
      · simp
    exact (smul_eq_zero.1 ((two_smul ℝ ⁅x, x⁆).trans
      (DFunLike.congr_fun (DFunLike.congr_fun hswap x) x))).resolve_left two_ne_zero
  leibniz_lie x y z := by
    induction x using FiltrationDirectSum.induction_on with
    | zero => simp [FiltrationDirectSum.lie_def]
    | single n A =>
        induction y using FiltrationDirectSum.induction_on with
        | zero => simp [FiltrationDirectSum.lie_def]
        | single m B =>
            induction z using FiltrationDirectSum.induction_on with
            | zero => simp [FiltrationDirectSum.lie_def]
            | single l C =>
                apply FiltrationDirectSum.ext_coe_component; intro k
                have hidx : shiftIndex m (shiftIndex n l) = shiftIndex n (shiftIndex m l) := by
                  rw [← shiftIndex_assoc, shiftIndex_comm m n, shiftIndex_assoc]
                simp only [FiltrationDirectSum.single_lie_single,
                  FiltrationDirectSum.component_add, Submodule.coe_add,
                  FiltrationDirectSum.coe_component_single, shiftIndex_assoc, hidx]
                split_ifs; · exact leibniz_lie A.1 B.1 C.1
                · simp
            | add u v hu hv =>
                simp only [FiltrationDirectSum.lie_def, map_add] at hu hv ⊢
                rw [hu, hv, add_add_add_comm]
        | add u v hu hv =>
            simp only [FiltrationDirectSum.lie_def, map_add, LinearMap.add_apply] at hu hv ⊢
            rw [hu, hv, add_add_add_comm]
    | add u v hu hv =>
        simp only [FiltrationDirectSum.lie_def, map_add, LinearMap.add_apply] at hu hv ⊢
        rw [hu, hv, add_add_add_comm]
/-- Real Lie algebra structure on `FiltrationDirectSum ℱ`. -/
instance instLieAlgebraRealFiltrationDirectSum (ℱ : LieFiltration H) :
    LieAlgebra ℝ (FiltrationDirectSum ℱ) where
  lie_smul r x y := map_smul (filtrationLieBilinear ℱ x) r y
private theorem sum_lie_finset {ι : Type*} (s : Finset ι) (f : ι → FiltrationDirectSum ℱ)
    (y : FiltrationDirectSum ℱ) : ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ :=
  map_sum ((filtrationLieBilinear ℱ).flip y) f s
private theorem lie_sum_finset {ι : Type*} (x : FiltrationDirectSum ℱ) (s : Finset ι)
    (g : ι → FiltrationDirectSum ℱ) : ⁅x, ∑ j ∈ s, g j⁆ = ∑ j ∈ s, ⁅x, g j⁆ :=
  map_sum (filtrationLieBilinear ℱ x) g s
/-- General level-`k` component formula for the shifted Lie bracket on `FiltrationDirectSum ℱ`. -/
theorem FiltrationDirectSum.coe_component_lie (x y : FiltrationDirectSum ℱ) (k : ℕ+) :
    (⁅x, y⁆.component k : HermitianOp H) = ∑ n ∈ x.support, ∑ m ∈ y.support,
      if shiftIndex n m = k then ⁅(x.component n : HermitianOp H), (y.component m).1⁆ else 0 := by
  let proj : FiltrationDirectSum ℱ →ₗ[ℝ] HermitianOp H :=
    (ℱ.subspace k).subtype.comp (FiltrationDirectSum.componentLM ℱ k)
  change proj ⁅x, y⁆ = _; conv_lhs => rw [← x.sum_support_single, ← y.sum_support_single]
  rw [sum_lie_finset, map_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [lie_sum_finset, map_sum]; exact Finset.sum_congr rfl fun m _ ↦ by
    simp [proj, FiltrationDirectSum.single_lie_single, FiltrationDirectSum.coe_component_single]
/-- Level `k = 1` component of the shifted Lie bracket: `(⁅x, y⁆)_1 = ⁅x_1, y_1⁆`. -/
@[simp] theorem FiltrationDirectSum.coe_component_lie_one (x y : FiltrationDirectSum ℱ) :
    (⁅x, y⁆.component 1 : HermitianOp H) = ⁅(x.component 1).1, (y.component 1).1⁆ := by
  induction x using FiltrationDirectSum.induction_on with
  | zero => simp | add u v hu hv => simp [add_lie, hu, hv]
  | single n A =>
      induction y using FiltrationDirectSum.induction_on with
      | zero => simp | add u v hu hv => simp [lie_add, hu, hv]
      | single m B =>
          simp only [FiltrationDirectSum.single_lie_single,
            FiltrationDirectSum.coe_component_single, shiftIndex_eq_one_iff]
          by_cases hn : n = 1 <;> by_cases hm : m = 1 <;> simp [hn, hm]
/-- Level `k = 2` component: `(⁅x, y⁆)_2 = ⁅x_2, y_1⁆ + ⁅x_1, y_2⁆`. -/
@[simp] theorem FiltrationDirectSum.coe_component_lie_two (x y : FiltrationDirectSum ℱ) :
    (⁅x, y⁆.component 2 : HermitianOp H) =
      ⁅(x.component 2).1, (y.component 1).1⁆ + ⁅(x.component 1).1, (y.component 2).1⁆ := by
  induction x using FiltrationDirectSum.induction_on with
  | zero => simp | add u v hu hv => simp [add_lie, hu, hv, add_add_add_comm]
  | single n A =>
      induction y using FiltrationDirectSum.induction_on with
      | zero => simp | add u v hu hv => simp [lie_add, hu, hv, add_add_add_comm]
      | single m B =>
          simp only [FiltrationDirectSum.single_lie_single,
            FiltrationDirectSum.coe_component_single, shiftIndex_eq_two_iff]
          by_cases h21 : n = 2 ∧ m = 1; · rcases h21 with ⟨rfl, rfl⟩; simp
          · by_cases h12 : n = 1 ∧ m = 2; · rcases h12 with ⟨rfl, rfl⟩; simp
            · simp [h21, h12]; split_ifs <;> simp_all
/-- Counterexample: unshifted index `n + m = k` vanishes at `k = 1` on `ℕ+`. -/
theorem erratum_directSum_bracket_unshifted_index :
    let 𝒪 := OperatorFiltration.constTop (EuclideanSpace ℂ (Fin 2))
    ∃ x y : FiltrationDirectSum 𝒪.toLieFiltration,
      (⁅x, y⁆.component 1 : HermitianOp (EuclideanSpace ℂ (Fin 2))) ≠ 0 ∧
      (∑ n ∈ x.support, ∑ m ∈ y.support, if (n : ℕ) + (m : ℕ) = 1 then
        ⁅(x.component n).1, (y.component m).1⁆ else 0) = 0 := by
  intro 𝒪; obtain ⟨_, A_op, H_op, _, _, hbr_ne, _, _, _⟩ := exists_qubit_quantumPhaseSpace_witness
  refine ⟨FiltrationDirectSum.single 𝒪.toLieFiltration 1 ⟨A_op, Submodule.mem_top⟩,
    FiltrationDirectSum.single 𝒪.toLieFiltration 1 ⟨H_op, Submodule.mem_top⟩, ?_, ?_⟩
  · simpa only [FiltrationDirectSum.coe_component_lie_one,
      FiltrationDirectSum.component_single_self] using hbr_ne
  · refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
    have := n.pos; have := m.pos; exact ite_eq_right_iff.2 fun h ↦ absurd h (by omega)
/-- Product space `∏_{i=1}^∞ 𝔤_i*` of levelwise algebraic duals for `ℱ : LieFiltration H`. -/
abbrev FiltrationDualSeq (ℱ : LieFiltration H) := ∀ i : ℕ+, Module.Dual ℝ (ℱ.subspace i)
/-- Canonical `ℝ`-linear isomorphism `𝔊* ≃ₗ[ℝ] ∏_{i=1}^∞ 𝔤_i*`. -/
def directSumDualEquivPi (ℱ : LieFiltration H) :
    Module.Dual ℝ (FiltrationDirectSum ℱ) ≃ₗ[ℝ] FiltrationDualSeq ℱ where
  toFun φ i := φ.comp (FiltrationDirectSum.single ℱ i)
  invFun μ :=
    (DirectSum.toModule ℝ ℕ+ ℝ μ).comp (FiltrationDirectSum.equivDirectSum ℱ).toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := ext_linearMap_of_single fun _ _ ↦ by simp [DirectSum.toModule_lof]
  right_inv _ := funext fun _ ↦ LinearMap.ext fun _ ↦ by simp [DirectSum.toModule_lof]
@[simp, grind =] theorem directSumDualEquivPi_apply (ℱ : LieFiltration H)
    (φ : Module.Dual ℝ (FiltrationDirectSum ℱ)) (i : ℕ+) (a : ℱ.subspace i) :
    directSumDualEquivPi ℱ φ i a = φ (FiltrationDirectSum.single ℱ i a) := (rfl)
/-- Restriction `ρ|_{𝔤_i}` of `ρ : HermitianTraceClass H` to `ℱ.subspace i` via `tracePairing`. -/
def levelDualMap (ℱ : LieFiltration H) (i : ℕ+) (ρ : HermitianTraceClass H) :
    Module.Dual ℝ (ℱ.subspace i) := (tracePairing ρ).comp (ℱ.subspace i).subtype
@[simp, grind =] theorem levelDualMap_apply (ℱ : LieFiltration H) (i : ℕ+)
    (ρ : HermitianTraceClass H) (A : ℱ.subspace i) :
    levelDualMap ℱ i ρ A = tracePairing ρ A.1 := (rfl)
/-- `levelDualMap` bundled as an `ℝ`-linear map `HermitianTraceClass H →ₗ[ℝ] (ℱ.subspace i)*`. -/
def levelDualMapLM (ℱ : LieFiltration H) (i : ℕ+) :
    HermitianTraceClass H →ₗ[ℝ] Module.Dual ℝ (ℱ.subspace i) :=
  { toFun := levelDualMap ℱ i, map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp,
    map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
@[simp, grind =] theorem levelDualMapLM_apply (ℱ : LieFiltration H) (i : ℕ+)
    (ρ : HermitianTraceClass H) : levelDualMapLM ℱ i ρ = levelDualMap ℱ i ρ := (rfl)
/-- Restricted level-`i` phase-space cone `𝔡_i = {ρ|_{𝔤_i} : ρ ∈ 𝔡} ⊆ 𝔤_i*`. -/
def restrictedPhaseSpace (ℱ : LieFiltration H) (i : ℕ+) : Set (Module.Dual ℝ (ℱ.subspace i)) :=
  {φ | ∃ ρ ∈ phaseSpaceCone H, φ = levelDualMap ℱ i ρ}
@[simp, grind =] theorem mem_restrictedPhaseSpace_iff {i : ℕ+}
    {φ : Module.Dual ℝ (ℱ.subspace i)} :
    φ ∈ restrictedPhaseSpace ℱ i ↔ ∃ ρ ∈ phaseSpaceCone H, φ = levelDualMap ℱ i ρ := Iff.rfl
theorem zero_mem_restrictedPhaseSpace (ℱ : LieFiltration H) (i : ℕ+) :
    (0 : Module.Dual ℝ (ℱ.subspace i)) ∈ restrictedPhaseSpace ℱ i :=
  ⟨0, zero_mem_phaseSpaceCone, by ext A; simp⟩
/-- Product hierarchy phase space `𝔇 = ∏_{i=1}^∞ 𝔡_i ⊆ 𝔊*`. -/
def hierarchyPhaseSpace (ℱ : LieFiltration H) : Set (FiltrationDualSeq ℱ) :=
  {μ | ∀ i : ℕ+, μ i ∈ restrictedPhaseSpace ℱ i}
@[simp, grind =] theorem mem_hierarchyPhaseSpace_iff {μ : FiltrationDualSeq ℱ} :
    μ ∈ hierarchyPhaseSpace ℱ ↔ ∀ i : ℕ+, μ i ∈ restrictedPhaseSpace ℱ i := Iff.rfl
/-- Canonical bilinear pairing `⟨(μ_i), (A_i)⟩ = ∑_i μ_i(A_i)` on `𝔊* × 𝔊`. -/
def hierarchyPairing (ℱ : LieFiltration H) :
    FiltrationDualSeq ℱ →ₗ[ℝ] FiltrationDirectSum ℱ →ₗ[ℝ] ℝ :=
  (directSumDualEquivPi ℱ).symm.toLinearMap
theorem hierarchyPairing_def (ℱ : LieFiltration H) (μ : FiltrationDualSeq ℱ) :
    hierarchyPairing ℱ μ =
      (DirectSum.toModule ℝ ℕ+ ℝ μ).comp (FiltrationDirectSum.equivDirectSum ℱ).toLinearMap :=
  (rfl)
@[simp, grind =] theorem hierarchyPairing_single (ℱ : LieFiltration H) (μ : FiltrationDualSeq ℱ)
    (i : ℕ+) (A : ℱ.subspace i) :
    hierarchyPairing ℱ μ (FiltrationDirectSum.single ℱ i A) = μ i A := by
  simp [hierarchyPairing_def, DirectSum.toModule_lof]
theorem hierarchyPairing_eq_sum_support (ℱ : LieFiltration H) (μ : FiltrationDualSeq ℱ)
    (X : FiltrationDirectSum ℱ) :
    hierarchyPairing ℱ μ X = ∑ i ∈ X.support, μ i (X.component i) := by
  conv_lhs => rw [← X.sum_support_single]; rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hierarchyPairing_single ℱ μ i (X.component i)
theorem hierarchyPairing_separatingLeft {μ : FiltrationDualSeq ℱ}
    (h : ∀ X : FiltrationDirectSum ℱ, hierarchyPairing ℱ μ X = 0) : μ = 0 :=
  funext fun i ↦ LinearMap.ext fun A ↦ by
    simpa only [hierarchyPairing_single, Pi.zero_apply, LinearMap.zero_apply] using
      h (FiltrationDirectSum.single ℱ i A)
private theorem hierarchyPairing_pi_single (i : ℕ+) (φ : Module.Dual ℝ (ℱ.subspace i))
    (X : FiltrationDirectSum ℱ) :
    by classical exact hierarchyPairing ℱ (Pi.single i φ) X = φ (X.component i) := by
  classical
  induction X using FiltrationDirectSum.induction_on with
  | zero => simp | add u v hu hv => simp [map_add, hu, hv]
  | single j A =>
      rw [hierarchyPairing_single]; by_cases hij : j = i; · subst hij; simp
      · have hc : (FiltrationDirectSum.single ℱ j A).component i = 0 :=
          Subtype.ext (by simp [FiltrationDirectSum.coe_component_single, hij])
        rw [Pi.single_eq_of_ne hij, LinearMap.zero_apply, hc, map_zero]
theorem hierarchyPairing_separatingRight_hierarchyPhaseSpace {X : FiltrationDirectSum ℱ}
    (h : ∀ μ ∈ hierarchyPhaseSpace ℱ, hierarchyPairing ℱ μ X = 0) : X = 0 := by
  classical
  refine FiltrationDirectSum.ext_coe_component fun i ↦ ?_
  rw [FiltrationDirectSum.component_zero, ZeroMemClass.coe_zero]
  refine tracePairing_separatingRight_phaseSpaceCone fun ρ hρ ↦ ?_
  have hμ : (Pi.single i (levelDualMap ℱ i ρ) : FiltrationDualSeq ℱ) ∈ hierarchyPhaseSpace ℱ :=
    fun j ↦ if hij : j = i then hij ▸ by simpa only [Pi.single_eq_same] using ⟨ρ, hρ, rfl⟩
      else by simpa only [Pi.single_eq_of_ne hij] using zero_mem_restrictedPhaseSpace ℱ j
  simpa only [hierarchyPairing_pi_single, levelDualMap_apply] using h _ hμ
theorem hierarchyPairing_separatingRight {X : FiltrationDirectSum ℱ}
    (h : ∀ μ : FiltrationDualSeq ℱ, hierarchyPairing ℱ μ X = 0) : X = 0 :=
  hierarchyPairing_separatingRight_hierarchyPhaseSpace fun μ _ ↦ h μ
/-- Linear hierarchy observable `μ ↦ ⟨μ, X⟩` associated with `X : FiltrationDirectSum ℱ`. -/
def hierarchyLinearObservable (ℱ : LieFiltration H) (X : FiltrationDirectSum ℱ) :
    FiltrationDualSeq ℱ → ℝ := fun μ ↦ hierarchyPairing ℱ μ X
@[simp, grind =] theorem hierarchyLinearObservable_apply (ℱ : LieFiltration H)
    (X : FiltrationDirectSum ℱ) (μ : FiltrationDualSeq ℱ) :
    hierarchyLinearObservable ℱ X μ = hierarchyPairing ℱ μ X := (rfl)
/-- Directional covector functional derivative `δF / δ(μ_i) = dF ∈ 𝔊` of `F` at `μ`. -/
def HasHierarchyFunctionalDerivAt (ℱ : LieFiltration H) (F : FiltrationDualSeq ℱ → ℝ)
    (dF : FiltrationDirectSum ℱ) (μ : FiltrationDualSeq ℱ) : Prop :=
  ∀ δμ : FiltrationDualSeq ℱ, HasDerivAt (fun ε : ℝ ↦ F (μ + ε • δμ)) (hierarchyPairing ℱ δμ dF) 0
theorem HasHierarchyFunctionalDerivAt.unique {F : FiltrationDualSeq ℱ → ℝ}
    {dF₁ dF₂ : FiltrationDirectSum ℱ} {μ : FiltrationDualSeq ℱ}
    (h₁ : HasHierarchyFunctionalDerivAt ℱ F dF₁ μ)
    (h₂ : HasHierarchyFunctionalDerivAt ℱ F dF₂ μ) : dF₁ = dF₂ :=
  sub_eq_zero.1 <| hierarchyPairing_separatingRight fun δμ ↦ by
    rw [map_sub, sub_eq_zero]; exact (h₁ δμ).unique (h₂ δμ)
theorem hasHierarchyFunctionalDerivAt_linearObservable (ℱ : LieFiltration H)
    (X : FiltrationDirectSum ℱ) (μ : FiltrationDualSeq ℱ) :
    HasHierarchyFunctionalDerivAt ℱ (hierarchyLinearObservable ℱ X) X μ := fun δμ ↦ by
  rw [show (fun ε : ℝ ↦ hierarchyLinearObservable ℱ X (μ + ε • δμ)) =
    fun ε : ℝ ↦ hierarchyPairing ℱ μ X + ε * hierarchyPairing ℱ δμ X by
      funext ε; simp [map_add, map_smul, smul_eq_mul]]
  simpa only [id_eq, one_mul] using
    ((hasDerivAt_id (0 : ℝ)).mul_const (hierarchyPairing ℱ δμ X)).const_add
      (hierarchyPairing ℱ μ X)
theorem HasHierarchyFunctionalDerivAt.add {F G : FiltrationDualSeq ℱ → ℝ}
    {dF dG : FiltrationDirectSum ℱ} {μ : FiltrationDualSeq ℱ}
    (hF : HasHierarchyFunctionalDerivAt ℱ F dF μ) (hG : HasHierarchyFunctionalDerivAt ℱ G dG μ) :
    HasHierarchyFunctionalDerivAt ℱ (fun ν ↦ F ν + G ν) (dF + dG) μ := fun δμ ↦
  map_add (hierarchyPairing ℱ δμ) dF dG ▸ (hF δμ).add (hG δμ)
theorem HasHierarchyFunctionalDerivAt.const_smul (c : ℝ) {F : FiltrationDualSeq ℱ → ℝ}
    {dF : FiltrationDirectSum ℱ} {μ : FiltrationDualSeq ℱ}
    (hF : HasHierarchyFunctionalDerivAt ℱ F dF μ) :
    HasHierarchyFunctionalDerivAt ℱ (fun ν ↦ c * F ν) (c • dF) μ := fun δμ ↦ by
  rw [map_smul, smul_eq_mul]; exact (hF δμ).const_mul c
theorem HasHierarchyFunctionalDerivAt.mul {F G : FiltrationDualSeq ℱ → ℝ}
    {dF dG : FiltrationDirectSum ℱ} {μ : FiltrationDualSeq ℱ}
    (hF : HasHierarchyFunctionalDerivAt ℱ F dF μ) (hG : HasHierarchyFunctionalDerivAt ℱ G dG μ) :
    HasHierarchyFunctionalDerivAt ℱ (fun ν ↦ F ν * G ν) (F μ • dG + G μ • dF) μ := fun δμ ↦ by
  have hm := (hF δμ).mul (hG δμ); simp only [zero_smul, add_zero] at hm
  refine hm.congr_deriv ?_; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
/-- Functional derivative `δF / δ(μ_i) ∈ FiltrationDirectSum ℱ` of `F` at `μ`. -/
def hierarchyFunctionalDeriv (ℱ : LieFiltration H) (F : FiltrationDualSeq ℱ → ℝ)
    (μ : FiltrationDualSeq ℱ) : FiltrationDirectSum ℱ := by
  classical exact if h : ∃ dF, HasHierarchyFunctionalDerivAt ℱ F dF μ then h.choose else 0
theorem HasHierarchyFunctionalDerivAt.hierarchyFunctionalDeriv_eq {F : FiltrationDualSeq ℱ → ℝ}
    {dF : FiltrationDirectSum ℱ} {μ : FiltrationDualSeq ℱ}
    (h : HasHierarchyFunctionalDerivAt ℱ F dF μ) : hierarchyFunctionalDeriv ℱ F μ = dF := by
  classical
  change (if hex : ∃ Y, HasHierarchyFunctionalDerivAt ℱ F Y μ then hex.choose else 0) = dF
  split_ifs with hex; · exact hex.choose_spec.unique h
  · exact False.elim (hex ⟨dF, h⟩)
@[simp] theorem hierarchyFunctionalDeriv_linearObservable (ℱ : LieFiltration H)
    (X : FiltrationDirectSum ℱ) (μ : FiltrationDualSeq ℱ) :
    hierarchyFunctionalDeriv ℱ (hierarchyLinearObservable ℱ X) μ = X :=
  (hasHierarchyFunctionalDerivAt_linearObservable ℱ X μ).hierarchyFunctionalDeriv_eq
/-- Canonical Lie-Poisson bracket `{F, G}_𝔇(μ) = ⟨μ, ⁅δF/δμ, δG/δμ⁆⟩` on `FiltrationDualSeq ℱ`. -/
def hierarchyPoissonBracket (ℱ : LieFiltration H) (F G : FiltrationDualSeq ℱ → ℝ)
    (μ : FiltrationDualSeq ℱ) : ℝ :=
  hierarchyPairing ℱ μ ⁅hierarchyFunctionalDeriv ℱ F μ, hierarchyFunctionalDeriv ℱ G μ⁆
theorem hierarchyPoissonBracket_def (ℱ : LieFiltration H) (F G : FiltrationDualSeq ℱ → ℝ)
    (μ : FiltrationDualSeq ℱ) : hierarchyPoissonBracket ℱ F G μ =
      hierarchyPairing ℱ μ ⁅hierarchyFunctionalDeriv ℱ F μ, hierarchyFunctionalDeriv ℱ G μ⁆ :=
  (rfl)
theorem hierarchyPoissonBracket_eq_of_hasHierarchyFunctionalDerivAt
    {F G : FiltrationDualSeq ℱ → ℝ} {dF dG : FiltrationDirectSum ℱ} {μ : FiltrationDualSeq ℱ}
    (hF : HasHierarchyFunctionalDerivAt ℱ F dF μ) (hG : HasHierarchyFunctionalDerivAt ℱ G dG μ) :
    hierarchyPoissonBracket ℱ F G μ = hierarchyPairing ℱ μ ⁅dF, dG⁆ := by
  rw [hierarchyPoissonBracket_def, hF.hierarchyFunctionalDeriv_eq, hG.hierarchyFunctionalDeriv_eq]
theorem hierarchyPoissonBracket_skew (ℱ : LieFiltration H) (F G : FiltrationDualSeq ℱ → ℝ)
    (μ : FiltrationDualSeq ℱ) :
    hierarchyPoissonBracket ℱ F G μ = -hierarchyPoissonBracket ℱ G F μ := by
  rw [hierarchyPoissonBracket_def, hierarchyPoissonBracket_def, ← lie_skew, map_neg]
theorem hierarchyPoissonBracket_mul_left {F G K : FiltrationDualSeq ℱ → ℝ}
    {dF dG dK : FiltrationDirectSum ℱ} {μ : FiltrationDualSeq ℱ}
    (hF : HasHierarchyFunctionalDerivAt ℱ F dF μ) (hG : HasHierarchyFunctionalDerivAt ℱ G dG μ)
    (hK : HasHierarchyFunctionalDerivAt ℱ K dK μ) :
    hierarchyPoissonBracket ℱ (fun ν ↦ F ν * G ν) K μ =
      F μ * hierarchyPoissonBracket ℱ G K μ + hierarchyPoissonBracket ℱ F K μ * G μ := by
  rw [hierarchyPoissonBracket_eq_of_hasHierarchyFunctionalDerivAt (hF.mul hG) hK,
    hierarchyPoissonBracket_eq_of_hasHierarchyFunctionalDerivAt hG hK,
    hierarchyPoissonBracket_eq_of_hasHierarchyFunctionalDerivAt hF hK,
    add_lie, smul_lie, smul_lie, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    mul_comm (G μ)]
@[simp] theorem hierarchyPoissonBracket_linearObservable (ℱ : LieFiltration H)
    (X Y : FiltrationDirectSum ℱ) :
    hierarchyPoissonBracket ℱ (hierarchyLinearObservable ℱ X) (hierarchyLinearObservable ℱ Y) =
      hierarchyLinearObservable ℱ ⁅X, Y⁆ := by funext μ; simp [hierarchyPoissonBracket_def]
theorem hierarchyPoissonBracket_jacobi_linearObservable (ℱ : LieFiltration H)
    (X Y Z : FiltrationDirectSum ℱ) (μ : FiltrationDualSeq ℱ) :
    let L := hierarchyLinearObservable ℱ; let pb := hierarchyPoissonBracket ℱ
    pb (L X) (pb (L Y) (L Z)) μ + pb (L Y) (pb (L Z) (L X)) μ +
      pb (L Z) (pb (L X) (L Y)) μ = 0 := by
  simp only [hierarchyPoissonBracket_linearObservable, hierarchyLinearObservable_apply, ← map_add,
    lie_jacobi, map_zero]
/-- Cyclic trace expansion of `⟨(ρ_i|_{𝔤_i}), ⁅dF, dG⁆_𝔊⟩` into commutator and Liouville sums. -/
theorem hierarchyPairing_levelDualMap_lie_eq (ℱ : LieFiltration H)
    (ρ_seq : ℕ+ → HermitianTraceClass H) (dF dG : FiltrationDirectSum ℱ) :
    let lv := liouvilleVectorField
    hierarchyPairing ℱ (fun i ↦ levelDualMap ℱ i (ρ_seq i)) ⁅dF, dG⁆ =
        (∑ n ∈ dF.support, ∑ m ∈ dG.support,
          tracePairing (ρ_seq (shiftIndex n m)) ⁅(dF.component n).1, (dG.component m).1⁆) ∧
      (∑ n ∈ dF.support, ∑ m ∈ dG.support,
          tracePairing (ρ_seq (shiftIndex n m)) ⁅(dF.component n).1, (dG.component m).1⁆) =
        ∑ n ∈ dF.support, ∑ m ∈ dG.support,
          tracePairing (lv (dG.component m).1 (ρ_seq (shiftIndex n m))) (dF.component n).1 := by
  refine ⟨?_, Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦
    tracePairing_commutator_eq_liouvilleVectorField _ _ _⟩
  conv_lhs => rw [← dF.sum_support_single, ← dG.sum_support_single]
  rw [sum_lie_finset, map_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [lie_sum_finset, map_sum]; exact Finset.sum_congr rfl fun m _ ↦ by simp
/-- Hierarchy Lie-Poisson bracket expansion on `(ρ_i|_{𝔤_i})` in commutator and Liouville form. -/
theorem hierarchyPoissonBracket_levelDualMap_eq (ρ_seq : ℕ+ → HermitianTraceClass H)
    {F G : FiltrationDualSeq ℱ → ℝ} {dF dG : FiltrationDirectSum ℱ}
    (hF : HasHierarchyFunctionalDerivAt ℱ F dF (fun i ↦ levelDualMap ℱ i (ρ_seq i)))
    (hG : HasHierarchyFunctionalDerivAt ℱ G dG (fun i ↦ levelDualMap ℱ i (ρ_seq i))) :
    let μ := fun i ↦ levelDualMap ℱ i (ρ_seq i)
    hierarchyPoissonBracket ℱ F G μ = (∑ n ∈ dF.support, ∑ m ∈ dG.support,
        tracePairing (ρ_seq (shiftIndex n m)) ⁅(dF.component n).1, (dG.component m).1⁆) ∧
      hierarchyPoissonBracket ℱ F G μ = ∑ n ∈ dF.support, ∑ m ∈ dG.support,
        tracePairing (liouvilleVectorField (dG.component m).1 (ρ_seq (shiftIndex n m)))
          (dF.component n).1 := by
  intro μ; rw [hierarchyPoissonBracket_eq_of_hasHierarchyFunctionalDerivAt hF hG]
  obtain ⟨h1, h2⟩ := hierarchyPairing_levelDualMap_lie_eq ℱ ρ_seq dF dG; exact ⟨h1, h1.trans h2⟩
private def filtrationSumLM (ℱ : LieFiltration H) : FiltrationDirectSum ℱ →ₗ[ℝ] HermitianOp H :=
  (DirectSum.coeLinearMap fun i : ℕ+ ↦ ℱ.subspace i).comp
    (FiltrationDirectSum.equivDirectSum ℱ).toLinearMap
private theorem filtrationSumLM_single (i : ℕ+) (A : ℱ.subspace i) :
    filtrationSumLM ℱ (FiltrationDirectSum.single ℱ i A) = A.1 :=
  DirectSum.coeLinearMap_lof (A := fun j : ℕ+ ↦ ℱ.subspace j) i A
/-- Natural summation Lie algebra homomorphism `α : 𝔊 →ₗ⁅ℝ⁆ 𝔤` sending `(A_i) ↦ ∑_i A_i`. -/
def filtrationSumHom (ℱ : LieFiltration H) : FiltrationDirectSum ℱ →ₗ⁅ℝ⁆ HermitianOp H where
  toLinearMap := filtrationSumLM ℱ
  map_lie' {x y} := by
    change filtrationSumLM ℱ ⁅x, y⁆ = ⁅filtrationSumLM ℱ x, filtrationSumLM ℱ y⁆
    induction x using FiltrationDirectSum.induction_on with
    | zero => simp | add u v hu hv => rw [add_lie, map_add, map_add, add_lie, hu, hv]
    | single n A =>
        induction y using FiltrationDirectSum.induction_on with
        | zero => simp | single m B => simp [filtrationSumLM_single]
        | add u v hu hv => rw [lie_add, map_add, map_add, lie_add, hu, hv]
@[simp, grind =] theorem filtrationSumHom_single (ℱ : LieFiltration H) (i : ℕ+)
    (A : ℱ.subspace i) :
    filtrationSumHom ℱ (FiltrationDirectSum.single ℱ i A) = A.1 := filtrationSumLM_single i A
theorem filtrationSumHom_eq_sum_support (ℱ : LieFiltration H) (X : FiltrationDirectSum ℱ) :
    filtrationSumHom ℱ X = ∑ i ∈ X.support, (X.component i : HermitianOp H) := by
  conv_lhs => rw [← X.sum_support_single]; rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ filtrationSumHom_single ℱ i (X.component i)
/-- Collective dual restriction map `α* : HermitianTraceClass H →ₗ[ℝ] FiltrationDualSeq ℱ`. -/
def dualRestriction (ℱ : LieFiltration H) : HermitianTraceClass H →ₗ[ℝ] FiltrationDualSeq ℱ :=
  { toFun := fun ρ i ↦ levelDualMap ℱ i ρ,
    map_add' := fun ρ σ ↦ funext fun i ↦ map_add (levelDualMapLM ℱ i) ρ σ,
    map_smul' := fun r ρ ↦ funext fun i ↦ map_smul (levelDualMapLM ℱ i) r ρ }
@[simp, grind =] theorem dualRestriction_apply (ℱ : LieFiltration H) (ρ : HermitianTraceClass H)
    (i : ℕ+) : dualRestriction ℱ ρ i = levelDualMap ℱ i ρ := (rfl)
theorem dualRestriction_mem_hierarchyPhaseSpace (ℱ : LieFiltration H)
    {ρ : HermitianTraceClass H} (hρ : ρ ∈ phaseSpaceCone H) :
    dualRestriction ℱ ρ ∈ hierarchyPhaseSpace ℱ := fun _ ↦ ⟨ρ, hρ, rfl⟩
@[simp, grind =] theorem hierarchyPairing_dualRestriction (ℱ : LieFiltration H)
    (ρ : HermitianTraceClass H) (X : FiltrationDirectSum ℱ) :
    hierarchyPairing ℱ (dualRestriction ℱ ρ) X = tracePairing ρ (filtrationSumHom ℱ X) :=
  DFunLike.congr_fun (f := hierarchyPairing ℱ (dualRestriction ℱ ρ))
    (g := (tracePairing ρ).comp (filtrationSumHom ℱ).toLinearMap)
    (ext_linearMap_of_single fun i A ↦ by simp) X
@[simp] theorem hierarchyLinearObservable_comp_dualRestriction (ℱ : LieFiltration H)
    (X : FiltrationDirectSum ℱ) : hierarchyLinearObservable ℱ X ∘ dualRestriction ℱ =
      linearObservable (filtrationSumHom ℱ X) := by funext ρ; simp
theorem hasFunctionalDerivAt_linearObservable_pullback (ℱ : LieFiltration H)
    (X : FiltrationDirectSum ℱ) (ρ : HermitianTraceClass H) :
    HasFunctionalDerivAt (hierarchyLinearObservable ℱ X ∘ dualRestriction ℱ)
      (filtrationSumHom ℱ X) ρ :=
  hierarchyLinearObservable_comp_dualRestriction ℱ X ▸
    hasFunctionalDerivAt_linearObservable (filtrationSumHom ℱ X) ρ
/-- Injectivity of `dualRestriction 𝒪.toLieFiltration` for any dense `OperatorFiltration H`. -/
theorem OperatorFiltration.dualRestriction_injective (𝒪 : OperatorFiltration H) :
    Function.Injective (dualRestriction 𝒪.toLieFiltration) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro ρ hρ; rw [LinearMap.mem_ker] at hρ
  refine tracePairing_separatingLeft fun A ↦ ?_
  let f : HermitianOp H →L[ℝ] ℝ := LinearMap.mkContinuous (tracePairing ρ) ‖ρ‖ fun B ↦ by
    simpa only [Real.norm_eq_abs] using abs_tracePairing_le ρ B
  have hsub : (⋃ n : ℕ+, (𝒪.subspace n : Set (HermitianOp H))) ⊆ {B | f B = 0} := by
    rintro B ⟨_, ⟨n, rfl⟩, hBn⟩
    simpa only [Set.mem_ofPred_eq, f, LinearMap.mkContinuous_apply, dualRestriction_apply,
      levelDualMap_apply, Pi.zero_apply, LinearMap.zero_apply] using
      DFunLike.congr_fun (congrFun hρ n) ⟨B, hBn⟩
  have hcl := closure_minimal hsub (isClosed_eq f.continuous continuous_const)
  rw [𝒪.dense_iUnion.closure_eq] at hcl; exact hcl (Set.mem_univ A)
theorem hasFunctionalDerivAt_pullback_eq {F : FiltrationDualSeq ℱ → ℝ}
    {dF : FiltrationDirectSum ℱ} {dF_pull : HermitianOp H} {ρ : HermitianTraceClass H}
    (hF : HasHierarchyFunctionalDerivAt ℱ F dF (dualRestriction ℱ ρ))
    (hF_pull : HasFunctionalDerivAt (F ∘ dualRestriction ℱ) dF_pull ρ) :
    dF_pull = filtrationSumHom ℱ dF ∧
      HasFunctionalDerivAt (F ∘ dualRestriction ℱ) (filtrationSumHom ℱ dF) ρ := by
  have heq : dF_pull = filtrationSumHom ℱ dF := by
    refine eq_of_forall_hasDerivAt_directional_phaseSpaceCone
      (fun δρ _ ↦ hF_pull.hasDerivAt_directional δρ) (fun δρ _ ↦ ?_)
    have hdir := hF (dualRestriction ℱ δρ); rw [hierarchyPairing_dualRestriction] at hdir
    rwa [show (fun ε : ℝ ↦ (F ∘ dualRestriction ℱ) (ρ + ε • δρ)) =
      fun ε : ℝ ↦ F (dualRestriction ℱ ρ + ε • dualRestriction ℱ δρ) by
        funext ε; simp [Function.comp_apply, map_add, map_smul]]
  exact ⟨heq, heq ▸ hF_pull⟩
/-- `dualRestriction ℱ` is a collective Poisson map: `{F ∘ α*, G ∘ α*}(ρ) = {F, G}_𝔇(α* ρ)`. -/
theorem dualRestriction_poissonBracket {F G : FiltrationDualSeq ℱ → ℝ}
    {dF dG : FiltrationDirectSum ℱ} {dF_pull dG_pull : HermitianOp H} {ρ : HermitianTraceClass H}
    (hF : HasHierarchyFunctionalDerivAt ℱ F dF (dualRestriction ℱ ρ))
    (hG : HasHierarchyFunctionalDerivAt ℱ G dG (dualRestriction ℱ ρ))
    (hF_pull : HasFunctionalDerivAt (F ∘ dualRestriction ℱ) dF_pull ρ)
    (hG_pull : HasFunctionalDerivAt (G ∘ dualRestriction ℱ) dG_pull ρ) :
    poissonBracket (F ∘ dualRestriction ℱ) (G ∘ dualRestriction ℱ) ρ =
      hierarchyPoissonBracket ℱ F G (dualRestriction ℱ ρ) := by
  rw [poissonBracket_eq_of_hasFunctionalDerivAt (hasFunctionalDerivAt_pullback_eq hF hF_pull).2
      (hasFunctionalDerivAt_pullback_eq hG hG_pull).2,
    hierarchyPoissonBracket_eq_of_hasHierarchyFunctionalDerivAt hF hG,
    hierarchyPairing_dualRestriction, LieHom.map_lie]
theorem dualRestriction_poissonBracket_linearObservable (ℱ : LieFiltration H)
    (X Y : FiltrationDirectSum ℱ) (ρ : HermitianTraceClass H) :
    poissonBracket (hierarchyLinearObservable ℱ X ∘ dualRestriction ℱ)
        (hierarchyLinearObservable ℱ Y ∘ dualRestriction ℱ) ρ =
      hierarchyPoissonBracket ℱ (hierarchyLinearObservable ℱ X)
        (hierarchyLinearObservable ℱ Y) (dualRestriction ℱ ρ) :=
  dualRestriction_poissonBracket
    (hasHierarchyFunctionalDerivAt_linearObservable ℱ X (dualRestriction ℱ ρ))
    (hasHierarchyFunctionalDerivAt_linearObservable ℱ Y (dualRestriction ℱ ρ))
    (hasFunctionalDerivAt_linearObservable_pullback ℱ X ρ)
    (hasFunctionalDerivAt_linearObservable_pullback ℱ Y ρ)
/-- Collective Hamiltonian flow equation for `α* ρ(t)` when `α(H_seq) = H_op` and `ρ` solves the
von Neumann equation `ρ' = liouvilleVectorField H_op (ρ t)`. -/
theorem collective_hierarchy_flow_eq {H_seq : FiltrationDirectSum ℱ} {H_op : HermitianOp H}
    (hH : filtrationSumHom ℱ H_seq = H_op) {ρ : ℝ → HermitianTraceClass H}
    {ρ' : HermitianTraceClass H} {t : ℝ} (hρ : HasDerivAt ρ ρ' t)
    (heom : ρ' = liouvilleVectorField H_op (ρ t)) {F : FiltrationDualSeq ℱ → ℝ}
    {dF : FiltrationDirectSum ℱ} {dF_pull : HermitianOp H}
    (hF : HasHierarchyFunctionalDerivAt ℱ F dF (dualRestriction ℱ (ρ t)))
    (hF_pull : HasFunctionalDerivAt (F ∘ dualRestriction ℱ) dF_pull (ρ t)) :
    let H_obs := hierarchyLinearObservable ℱ H_seq
    HasDerivAt (fun s ↦ F (dualRestriction ℱ (ρ s)))
        (hierarchyPoissonBracket ℱ F H_obs (dualRestriction ℱ (ρ t))) t ∧
      deriv (fun s ↦ F (dualRestriction ℱ (ρ s))) t =
        hierarchyPairing ℱ (dualRestriction ℱ ρ') dF ∧
      hierarchyPairing ℱ (dualRestriction ℱ ρ') dF =
        hierarchyPoissonBracket ℱ F H_obs (dualRestriction ℱ (ρ t)) := by
  intro H_obs
  have hchain := observable_evolution_chain_of_vonNeumann hρ heom
    (hasFunctionalDerivAt_pullback_eq hF hF_pull).2
  have hpB : poissonBracket (F ∘ dualRestriction ℱ) (linearObservable H_op) (ρ t) =
      hierarchyPoissonBracket ℱ F H_obs (dualRestriction ℱ (ρ t)) := by
    rw [← hH, ← hierarchyLinearObservable_comp_dualRestriction]
    exact dualRestriction_poissonBracket hF
      (hasHierarchyFunctionalDerivAt_linearObservable ℱ H_seq (dualRestriction ℱ (ρ t)))
      hF_pull (hasFunctionalDerivAt_linearObservable_pullback ℱ H_seq (ρ t))
  have hmid := (hierarchyPairing_dualRestriction ℱ ρ' dF).symm
  have hfun : ((F ∘ dualRestriction ℱ) ∘ ρ) = fun s ↦ F (dualRestriction ℱ (ρ s)) := rfl
  exact ⟨hfun ▸ hpB ▸ hchain.1, (hfun ▸ hchain.2.1).trans hmid,
    hmid.symm.trans (hchain.2.2.1.trans hpB)⟩
@[simp] theorem liouvilleVectorField_zero (ρ : HermitianTraceClass H) :
    liouvilleVectorField (0 : HermitianOp H) ρ = 0 := by
  apply HermitianTraceClass.ext; apply OperatorGauge.Carrier.ext; ext x
  simp [toTraceClassEnd_liouvilleVectorField]
/-- Counterexample showing `⟨α* ρ(t), dF⟩ = 1 ≠ 0` along a stationary qubit state with `H = 0`. -/
theorem erratum_collective_flow_middle_term_missing_deriv :
    let 𝒪 := OperatorFiltration.constTop (EuclideanSpace ℂ (Fin 2)); let ℱ := 𝒪.toLieFiltration
    ∃ (ρ : ℝ → HermitianTraceClass (EuclideanSpace ℂ (Fin 2)))
      (H_seq : FiltrationDirectSum ℱ) (H_op : HermitianOp (EuclideanSpace ℂ (Fin 2)))
      (F : FiltrationDualSeq ℱ → ℝ) (dF : FiltrationDirectSum ℱ),
      ρ 0 ∈ phaseSpaceCone (EuclideanSpace ℂ (Fin 2)) ∧ IsDensityState (ρ 0).toTraceClassEnd ∧
      filtrationSumHom ℱ H_seq = H_op ∧ HasDerivAt ρ (liouvilleVectorField H_op (ρ 0)) 0 ∧
      HasHierarchyFunctionalDerivAt ℱ F dF (dualRestriction ℱ (ρ 0)) ∧
      deriv (fun s ↦ F (dualRestriction ℱ (ρ s))) 0 = 0 ∧
      hierarchyPoissonBracket ℱ F (hierarchyLinearObservable ℱ H_seq)
        (dualRestriction ℱ (ρ 0)) = 0 ∧
      hierarchyPairing ℱ (dualRestriction ℱ (ρ 0)) dF = 1 := by
  intro 𝒪 ℱ
  obtain ⟨ρ₀, _, _, hρ₀_cone, hρ₀_dens, _, _, _, _⟩ := exists_qubit_quantumPhaseSpace_witness
  let dF := FiltrationDirectSum.single ℱ 1 ⟨1, Submodule.mem_top⟩
  let F := hierarchyLinearObservable ℱ dF
  have htr1 : HermitianTraceClass.trace ρ₀ = 1 := by
    rw [HermitianTraceClass.trace_apply, (isDensityState_iff.1 hρ₀_dens).2, Complex.one_re]
  refine ⟨fun _ ↦ ρ₀, 0, 0, F, dF, hρ₀_cone, hρ₀_dens, map_zero _,
    liouvilleVectorField_zero ρ₀ ▸ hasDerivAt_const 0 ρ₀,
    hasHierarchyFunctionalDerivAt_linearObservable _ dF _, deriv_const 0 _, by simp [F], ?_⟩
  rw [hierarchyPairing_dualRestriction, filtrationSumHom_single, tracePairing_one, htr1]

/-- Level-`i` annihilator `{ρ : ∀ A ∈ 𝔤_i, ⟨ρ, A⟩ = 0}` inside `HermitianTraceClass H`. -/
def levelAnnihilator (ℱ : LieFiltration H) (i : ℕ+) : Submodule ℝ (HermitianTraceClass H) :=
  LinearMap.ker (levelDualMapLM ℱ i)
@[simp, grind =] theorem mem_levelAnnihilator_iff {i : ℕ+} {ρ : HermitianTraceClass H} :
    ρ ∈ levelAnnihilator ℱ i ↔ ∀ A ∈ ℱ.subspace i, tracePairing ρ A = 0 := by
  rw [levelAnnihilator, LinearMap.mem_ker, LinearMap.ext_iff]
  exact ⟨fun h A hA ↦ h ⟨A, hA⟩, fun h ⟨A, hA⟩ ↦ h A hA⟩
theorem levelAnnihilator_antitone (ℱ : LieFiltration H) {i j : ℕ+} (hij : i ≤ j) :
    levelAnnihilator ℱ j ≤ levelAnnihilator ℱ i := fun _ hρ ↦
  mem_levelAnnihilator_iff.2 fun A hA ↦ mem_levelAnnihilator_iff.1 hρ A (ℱ.mono hij hA)
/-- Quotient state space `HermitianTraceClass H ⧸ levelAnnihilator ℱ i` of classes `[ρ]_i`. -/
abbrev LevelQuotient (ℱ : LieFiltration H) (i : ℕ+) :=
  HermitianTraceClass H ⧸ levelAnnihilator ℱ i
/-- Canonical quotient map `π_i : ρ ↦ [ρ]_i`. -/
def levelQuotientMk (ℱ : LieFiltration H) (i : ℕ+) :
    HermitianTraceClass H →ₗ[ℝ] LevelQuotient ℱ i := (levelAnnihilator ℱ i).mkQ
theorem levelQuotientMk_def (ℱ : LieFiltration H) (i : ℕ+) :
    levelQuotientMk ℱ i = (levelAnnihilator ℱ i).mkQ := (rfl)
theorem levelQuotientMk_eq_iff {i : ℕ+} {ρ_a ρ_b : HermitianTraceClass H} :
    levelQuotientMk ℱ i ρ_a = levelQuotientMk ℱ i ρ_b ↔
      ∀ A ∈ ℱ.subspace i, tracePairing ρ_a A = tracePairing ρ_b A := by
  rw [levelQuotientMk_def, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    mem_levelAnnihilator_iff]; simp_rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
@[simp] theorem levelQuotientMk_eq_zero_iff {i : ℕ+} {ρ : HermitianTraceClass H} :
    levelQuotientMk ℱ i ρ = 0 ↔ ρ ∈ levelAnnihilator ℱ i := by
  rw [levelQuotientMk_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
/-- Coherent tower projection `LevelQuotient ℱ j →ₗ[ℝ] LevelQuotient ℱ i` for `i ≤ j`. -/
def levelQuotientTowerMap (ℱ : LieFiltration H) {i j : ℕ+} (hij : i ≤ j) :
    LevelQuotient ℱ j →ₗ[ℝ] LevelQuotient ℱ i :=
  Submodule.factor (levelAnnihilator_antitone ℱ hij)
@[simp, grind =] theorem levelQuotientTowerMap_mk (ℱ : LieFiltration H) {i j : ℕ+} (hij : i ≤ j)
    (ρ : HermitianTraceClass H) :
    levelQuotientTowerMap ℱ hij (levelQuotientMk ℱ j ρ) = levelQuotientMk ℱ i ρ := (rfl)
theorem levelQuotientTowerMap_comp (ℱ : LieFiltration H) {i j k : ℕ+} (hij : i ≤ j)
    (hjk : j ≤ k) : (levelQuotientTowerMap ℱ hij).comp (levelQuotientTowerMap ℱ hjk) =
      levelQuotientTowerMap ℱ (hij.trans hjk) := by ext ⟨ρ⟩; rfl
/-- Injective linear map `LevelQuotient ℱ i →ₗ[ℝ] (ℱ.subspace i)*` induced by `levelDualMap`. -/
def levelQuotientPairing (ℱ : LieFiltration H) (i : ℕ+) :
    LevelQuotient ℱ i →ₗ[ℝ] Module.Dual ℝ (ℱ.subspace i) :=
  (levelAnnihilator ℱ i).liftQ (levelDualMapLM ℱ i) le_rfl
@[simp, grind =] theorem levelQuotientPairing_mk (ℱ : LieFiltration H) (i : ℕ+)
    (ρ : HermitianTraceClass H) :
    levelQuotientPairing ℱ i (levelQuotientMk ℱ i ρ) = levelDualMap ℱ i ρ := (rfl)
theorem levelQuotientPairing_injective (ℱ : LieFiltration H) (i : ℕ+) :
    Function.Injective (levelQuotientPairing ℱ i) :=
  LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot (levelAnnihilator ℱ i)
    (levelDualMapLM ℱ i) le_rfl le_rfl)
/-- Cross-level Liouville coadjoint map `[ρ]_{i+m-1} ↦ π_i(i [ρ, B])` for `B ∈ ℱ.subspace m`. -/
def crossLevelLiouville (ℱ : LieFiltration H) (i m : ℕ+) (B : ℱ.subspace m) :
    LevelQuotient ℱ (shiftIndex i m) →ₗ[ℝ] LevelQuotient ℱ i :=
  Submodule.mapQ (levelAnnihilator ℱ (shiftIndex i m)) (levelAnnihilator ℱ i)
    (liouvilleVectorField B.1).toLinearMap fun ρ hρ ↦ mem_levelAnnihilator_iff.2 fun A hA ↦ by
      change tracePairing (liouvilleVectorField B.1 ρ) A = 0
      rw [← tracePairing_commutator_eq_liouvilleVectorField]
      exact mem_levelAnnihilator_iff.1 hρ ⁅A, B.1⁆ (ℱ.lie_mem hA B.2)
@[simp, grind =] theorem crossLevelLiouville_mk (ℱ : LieFiltration H) (i m : ℕ+)
    (B : ℱ.subspace m) (ρ : HermitianTraceClass H) :
    crossLevelLiouville ℱ i m B (levelQuotientMk ℱ (shiftIndex i m) ρ) =
      levelQuotientMk ℱ i (liouvilleVectorField B.1 ρ) := (rfl)
/-- Same-level Liouville operator `[ρ]_i ↦ π_i(i [ρ, B])` for `B ∈ ℱ.subspace 1`. -/
def sameLevelLiouville (ℱ : LieFiltration H) (i : ℕ+) (B : ℱ.subspace 1) :
    LevelQuotient ℱ i →ₗ[ℝ] LevelQuotient ℱ i :=
  shiftIndex_one_right i ▸ crossLevelLiouville ℱ i 1 B
@[simp, grind =] theorem sameLevelLiouville_mk (ℱ : LieFiltration H) (i : ℕ+) (B : ℱ.subspace 1)
    (ρ : HermitianTraceClass H) : sameLevelLiouville ℱ i B (levelQuotientMk ℱ i ρ) =
      levelQuotientMk ℱ i (liouvilleVectorField B.1 ρ) := by cases shiftIndex_one_right i; rfl
/-- Counterexample showing `[[\rho]_1, H_2]` is not well-defined for `H_2 ∈ 𝔤_2`: two genuine
qubit density states satisfy `[ρ_a]_1 = [ρ_b]_1` yet `π_k(i [ρ_a, H_2]) ≠ π_k(i [ρ_b, H_2])` for
both `k = 1` and `k = 2`. -/
theorem erratum_same_level_commutator_not_welldefined :
    let Q := EuclideanSpace ℂ (Fin 2)
    ∃ (𝒪 : OperatorFiltration Q) (ρ_a ρ_b : HermitianTraceClass Q) (H_2 : HermitianOp Q),
      ρ_a ∈ phaseSpaceCone Q ∧ IsDensityState ρ_a.toTraceClassEnd ∧
      ρ_b ∈ phaseSpaceCone Q ∧ IsDensityState ρ_b.toTraceClassEnd ∧ H_2 ∈ 𝒪.subspace 2 ∧
      levelQuotientMk 𝒪.toLieFiltration 1 ρ_a = levelQuotientMk 𝒪.toLieFiltration 1 ρ_b ∧
      levelQuotientMk 𝒪.toLieFiltration 1 (liouvilleVectorField H_2 ρ_a) ≠
        levelQuotientMk 𝒪.toLieFiltration 1 (liouvilleVectorField H_2 ρ_b) ∧
      levelQuotientMk 𝒪.toLieFiltration 2 (liouvilleVectorField H_2 ρ_a) ≠
        levelQuotientMk 𝒪.toLieFiltration 2 (liouvilleVectorField H_2 ρ_b) := by
  intro Q; let e₀ : Q := EuclideanSpace.single 0 1; let e₁ : Q := EuclideanSpace.single 1 1
  have hon := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he₀ : ‖e₀‖ = 1 := hon.1 0; have he₁ : ‖e₁‖ = 1 := hon.1 1
  have h01 : ⟪e₀, e₁⟫_ℂ = 0 := hon.2 (by decide : (0 : Fin 2) ≠ 1)
  have h10 : ⟪e₁, e₀⟫_ℂ = 0 := hon.2 (by decide : (1 : Fin 2) ≠ 0)
  have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀]; norm_num
  have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₁]; norm_num
  let σ_x : HermitianOp Q := ⟨rankOne ℂ e₀ e₁ + rankOne ℂ e₁ e₀, by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', map_add, adjoint_rankOne, adjoint_rankOne,
      add_comm]⟩
  let σ_y : HermitianOp Q := ⟨(-Complex.I) • (rankOne ℂ e₀ e₁ - rankOne ℂ e₁ e₀), by
    rw [isSelfAdjoint_iff, star_smul, star_sub, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne, adjoint_rankOne, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg, ← neg_sub, smul_neg, neg_smul]⟩
  have hxe₀ : σ_x.op e₀ = e₁ := by simp [σ_x, rankOne_apply, h10, he₀]
  have hxe₁ : σ_x.op e₁ = e₀ := by simp [σ_x, rankOne_apply, he₁, h01]
  have hye₀ : σ_y.op e₀ = Complex.I • e₁ := by simp [σ_y, rankOne_apply, h10, he₀]
  have hye₁ : σ_y.op e₁ = (-Complex.I) • e₀ := by simp [σ_y, rankOne_apply, he₁, h01]
  have hc₀ : ⁅σ_x, σ_y⁆.op e₀ = (2 : ℂ) • e₀ := by
    rw [HermitianOp.op_lie, smul_apply, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hye₀,
      map_smul, hxe₁, hxe₀, hye₁, ← sub_smul, smul_smul]
    exact congrArg (· • e₀) (by linear_combination -2 * Complex.I_sq)
  have hc₁ : ⁅σ_x, σ_y⁆.op e₁ = (-2 : ℂ) • e₁ := by
    rw [HermitianOp.op_lie, smul_apply, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hye₁,
      map_smul, hxe₀, hxe₁, hye₀, ← sub_smul, smul_smul]
    exact congrArg (· • e₁) (by linear_combination 2 * Complex.I_sq)
  let sub : ℕ+ → Submodule ℝ (HermitianOp Q) :=
    fun n ↦ if n = 1 then Submodule.span ℝ {σ_x} else ⊤
  let 𝒪 : OperatorFiltration Q :=
    { subspace := sub
      mono := fun n m hnm ↦ by
        by_cases hn1 : n = 1; · by_cases hm1 : m = 1 <;> simp [sub, hn1, hm1]
        · simp [sub, hn1, show m ≠ 1 from fun h ↦ hn1 (le_one_iff_eq_one.1 (h ▸ hnm))]
      lie_mem := fun {n m A B} hA hB ↦ by
        by_cases h11 : n = 1 ∧ m = 1
        · rcases h11 with ⟨rfl, rfl⟩
          rcases Submodule.mem_span_singleton.1 hA with ⟨r, rfl⟩
          rcases Submodule.mem_span_singleton.1 hB with ⟨s, rfl⟩
          rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]; exact zero_mem _
        · simp [sub, show shiftIndex n m ≠ 1 by rwa [ne_eq, shiftIndex_eq_one_iff]]
      dense_iUnion := by
        rw [Set.eq_univ_iff_forall.2 fun X ↦ Set.mem_iUnion.2 ⟨2, by simp [sub]⟩]
        exact dense_univ }
  have hne1 : levelQuotientMk 𝒪.toLieFiltration 1 (liouvilleVectorField σ_y
        (HermitianTraceClass.rankOneSelf e₀)) ≠
      levelQuotientMk 𝒪.toLieFiltration 1 (liouvilleVectorField σ_y
        (HermitianTraceClass.rankOneSelf e₁)) := fun heq ↦ by
    have hp := (levelQuotientMk_eq_iff.1 heq) σ_x (Submodule.subset_span (by simp))
    rw [← tracePairing_commutator_eq_liouvilleVectorField,
      ← tracePairing_commutator_eq_liouvilleVectorField] at hp
    simp only [tracePairing_rankOneSelf_left, hc₀, hc₁, inner_smul_right, h00, h11] at hp
    norm_num at hp
  refine ⟨𝒪, HermitianTraceClass.rankOneSelf e₀, HermitianTraceClass.rankOneSelf e₁, σ_y,
    rankOneSelf_mem_phaseSpaceCone e₀,
    HermitianTraceClass.toTraceClassEnd_rankOneSelf e₀ ▸ isDensityState_traceClassRankOne he₀,
    rankOneSelf_mem_phaseSpaceCone e₁,
    HermitianTraceClass.toTraceClassEnd_rankOneSelf e₁ ▸ isDensityState_traceClassRankOne he₁,
    by simp [𝒪, sub], levelQuotientMk_eq_iff.2 fun C hC ↦ ?_, hne1, fun heq2 ↦ hne1 ?_⟩
  · rcases Submodule.mem_span_singleton.1 hC with ⟨r, rfl⟩
    simp [tracePairing_rankOneSelf_left, hxe₀, hxe₁, h01, h10]
  · have h := congrArg (levelQuotientTowerMap 𝒪.toLieFiltration (by decide : (1 : ℕ+) ≤ 2)) heq2
    rwa [levelQuotientTowerMap_mk, levelQuotientTowerMap_mk] at h
private theorem singleton_poisson_eq_sum_liouville (ρ : HermitianTraceClass H)
    (H_seq : FiltrationDirectSum ℱ) (i : ℕ+) (A : ℱ.subspace i) :
    hierarchyPoissonBracket ℱ (hierarchyLinearObservable ℱ (FiltrationDirectSum.single ℱ i A))
        (hierarchyLinearObservable ℱ H_seq) (dualRestriction ℱ ρ) =
      ∑ m ∈ H_seq.support, tracePairing (liouvilleVectorField (H_seq.component m).1 ρ) A.1 := by
  rw [hierarchyPoissonBracket_linearObservable, hierarchyLinearObservable_apply]
  conv_lhs => rw [← H_seq.sum_support_single]
  rw [lie_sum_finset, map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [FiltrationDirectSum.single_lie_single, hierarchyPairing_dualRestriction,
    filtrationSumHom_single, tracePairing_commutator_eq_liouvilleVectorField]
/-- **BBGKY-like hierarchy equivalence on linear observables**: the collective Lie-Poisson flow
equation holds on all linear hierarchy observables if and only if for every level `i : ℕ+`,
`[ρ']_i = ∑_m crossLevelLiouville ℱ i m (H_seq)_m [ρ(t)]_{i+m-1}`. -/
theorem hierarchy_evolution_iff {ρ : ℝ → HermitianTraceClass H} {ρ' : HermitianTraceClass H}
    {H_seq : FiltrationDirectSum ℱ} {t : ℝ} (hρ : HasDerivAt ρ ρ' t) :
    (∀ X : FiltrationDirectSum ℱ,
      deriv (hierarchyLinearObservable ℱ X ∘ dualRestriction ℱ ∘ ρ) t =
        hierarchyPoissonBracket ℱ (hierarchyLinearObservable ℱ X)
          (hierarchyLinearObservable ℱ H_seq) (dualRestriction ℱ (ρ t))) ↔
      ∀ i : ℕ+, levelQuotientMk ℱ i ρ' = ∑ m ∈ H_seq.support,
        crossLevelLiouville ℱ i m (H_seq.component m)
          (levelQuotientMk ℱ (shiftIndex i m) (ρ t)) := by
  have hd_lin : ∀ Y : FiltrationDirectSum ℱ,
      deriv (hierarchyLinearObservable ℱ Y ∘ dualRestriction ℱ ∘ ρ) t =
        tracePairing ρ' (filtrationSumHom ℱ Y) := fun Y ↦ by
    rw [show (hierarchyLinearObservable ℱ Y ∘ dualRestriction ℱ ∘ ρ) =
      linearObservable (filtrationSumHom ℱ Y) ∘ ρ by funext s; simp]
    exact (hasDerivAt_observable_comp hρ
      (hasFunctionalDerivAt_linearObservable (filtrationSumHom ℱ Y) (ρ t))).deriv
  refine ⟨fun hall i ↦ ?_, fun hquot X ↦ ?_⟩
  · simp_rw [crossLevelLiouville_mk, ← map_sum]; rw [levelQuotientMk_eq_iff]; intro A hA
    have hX := hall (FiltrationDirectSum.single ℱ i ⟨A, hA⟩)
    rw [hd_lin, filtrationSumHom_single, singleton_poisson_eq_sum_liouville] at hX
    rw [hX, map_sum, LinearMap.sum_apply]
  · induction X using FiltrationDirectSum.induction_on with
    | zero => rw [hd_lin, map_zero, map_zero]; simp
    | single i A =>
        have hqi := hquot i; simp_rw [crossLevelLiouville_mk, ← map_sum] at hqi
        have hpair := (levelQuotientMk_eq_iff.1 hqi) A.1 A.2
        rw [map_sum, LinearMap.sum_apply] at hpair
        rw [hd_lin, filtrationSumHom_single, hpair, singleton_poisson_eq_sum_liouville]
    | add u v hu hv =>
        rw [hd_lin, map_add, map_add, ← hd_lin u, ← hd_lin v, hu, hv]
        simp [hierarchyPoissonBracket_linearObservable, add_lie, map_add]
/-- **BBGKY-like hierarchy equivalence on all differentiable pullback observables**. -/
theorem hierarchy_evolution_iff_forall_observable {ρ : ℝ → HermitianTraceClass H}
    {ρ' : HermitianTraceClass H} {H_seq : FiltrationDirectSum ℱ} {t : ℝ}
    (hρ : HasDerivAt ρ ρ' t) :
    (∀ (F : FiltrationDualSeq ℱ → ℝ) (dF : FiltrationDirectSum ℱ) (dF_pull : HermitianOp H),
      HasHierarchyFunctionalDerivAt ℱ F dF (dualRestriction ℱ (ρ t)) →
      HasFunctionalDerivAt (F ∘ dualRestriction ℱ) dF_pull (ρ t) →
        deriv (F ∘ dualRestriction ℱ ∘ ρ) t =
          hierarchyPoissonBracket ℱ F (hierarchyLinearObservable ℱ H_seq)
            (dualRestriction ℱ (ρ t))) ↔
      ∀ i : ℕ+, levelQuotientMk ℱ i ρ' = ∑ m ∈ H_seq.support,
        crossLevelLiouville ℱ i m (H_seq.component m)
          (levelQuotientMk ℱ (shiftIndex i m) (ρ t)) := by
  rw [← hierarchy_evolution_iff hρ]
  refine ⟨fun hall X ↦ hall (hierarchyLinearObservable ℱ X) X (filtrationSumHom ℱ X)
    (hasHierarchyFunctionalDerivAt_linearObservable ℱ X _)
    (hasFunctionalDerivAt_linearObservable_pullback ℱ X (ρ t)), fun hlin F dF dF_pull hF hFp ↦ ?_⟩
  have hlin_dF := hlin dF
  rw [show (hierarchyLinearObservable ℱ dF ∘ dualRestriction ℱ ∘ ρ) =
        linearObservable (filtrationSumHom ℱ dF) ∘ ρ by funext s; simp,
    (hasDerivAt_observable_comp hρ
      (hasFunctionalDerivAt_linearObservable (filtrationSumHom ℱ dF) (ρ t))).deriv,
    hierarchyPoissonBracket_linearObservable, hierarchyLinearObservable_apply] at hlin_dF
  exact (hasDerivAt_observable_comp hρ (hasFunctionalDerivAt_pullback_eq hF hFp).2).deriv.trans
    (hlin_dF.trans (hierarchyPoissonBracket_eq_of_hasHierarchyFunctionalDerivAt hF
      (hasHierarchyFunctionalDerivAt_linearObservable ℱ H_seq _)).symm)
/-- Finite-order hierarchical coupling when `H_seq` vanishes above level `N`. -/
theorem hierarchy_rhs_eq_sum_Icc_of_support_le (ℱ : LieFiltration H)
    (H_seq : FiltrationDirectSum ℱ) (N i : ℕ+) (hsupp : ∀ m ∈ H_seq.support, m ≤ N)
    (ρ : HermitianTraceClass H) : (∑ m ∈ H_seq.support,
        crossLevelLiouville ℱ i m (H_seq.component m) (levelQuotientMk ℱ (shiftIndex i m) ρ)) =
      ∑ m ∈ Finset.Icc 1 N,
        crossLevelLiouville ℱ i m (H_seq.component m) (levelQuotientMk ℱ (shiftIndex i m) ρ) := by
  refine Finset.sum_subset (fun m hm ↦ Finset.mem_Icc.2 ⟨one_le, hsupp m hm⟩) fun m _ hm_not ↦ ?_
  rw [FiltrationDirectSum.component_eq_zero_of_notMem_support hm_not, crossLevelLiouville_mk,
    ZeroMemClass.coe_zero, liouvilleVectorField_zero, map_zero]
/-- Well-defined expectation functional `[ρ]_N ↦ ⟨ρ, O⟩` on `LevelQuotient ℱ N` for `O ∈ 𝔤_N`. -/
def levelObservableEval (ℱ : LieFiltration H) (N : ℕ+) (O : ℱ.subspace N) :
    LevelQuotient ℱ N →ₗ[ℝ] ℝ := (levelQuotientPairing ℱ N).flip O
@[simp, grind =] theorem levelObservableEval_mk (ℱ : LieFiltration H) (N : ℕ+) (O : ℱ.subspace N)
    (ρ : HermitianTraceClass H) :
    levelObservableEval ℱ N O (levelQuotientMk ℱ N ρ) = tracePairing ρ O.1 := (rfl)
/-- Exact characterization of operators whose expectation value depends only on `[ρ]_N`. -/
theorem exists_factor_through_levelQuotientMk_iff (ℱ : LieFiltration H) (N : ℕ+)
    (O : HermitianOp H) :
    (∃ L : LevelQuotient ℱ N → ℝ, ∀ ρ : HermitianTraceClass H,
      tracePairing ρ O = L (levelQuotientMk ℱ N ρ)) ↔
      ∀ ρ ∈ levelAnnihilator ℱ N, tracePairing ρ O = 0 := by
  refine ⟨fun ⟨L, hL⟩ ρ hρ ↦ ?_, fun hann ↦ ?_⟩
  · have hq : levelQuotientMk ℱ N ρ = levelQuotientMk ℱ N 0 := by
      rw [map_zero]; exact levelQuotientMk_eq_zero_iff.2 hρ
    rw [hL ρ, hq, ← hL 0, map_zero, LinearMap.zero_apply]
  · refine ⟨(levelAnnihilator ℱ N).liftQ (linearObservable O).toLinearMap fun ρ hρ ↦ ?_,
      fun ρ ↦ by simp [levelQuotientMk_def]⟩
    simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, linearObservable_apply] using
      hann ρ hρ
end WithFiltration
end FiltrationTheory
end Papers.arxiv_2310_10940
