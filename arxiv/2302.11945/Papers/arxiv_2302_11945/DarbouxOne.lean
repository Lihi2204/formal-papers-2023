module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Marquette, Junze Zhang, Yao-Zhong
   Zhang, "Infinite dimensional representations of cubic and quintic algebras and special
   functions", arXiv:2302.11945 (v2), https://arxiv.org/abs/2302.11945, DOI:
   https://doi.org/10.1140/epjp/s13360-023-04155-2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Papers.arxiv_2302_11945.Commutator

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Cubic Symmetry Algebra $\mathfrak{Q}(3)$ of the 2D Darboux Space $D_{\mathrm{I}}$

Formalizes the abstract cubic algebra $\mathfrak{Q}(3)$ of Section 3.1 (2D Darboux space
$D_{\mathrm{I}}$, lines 252–261 and 318–399) of Marquette–Zhang–Zhang (`arXiv:2302.11945v2`):

* `IsDarbouxOneTriple`, `DarbouxOneAlgebra`, `DarbouxOneAlgebra.casimir`, and
  `DarbouxOneAlgebra.casimir_mem_center`: universal cubic algebra over `[CommRing k]` with
  central Casimir $K_1 = F^2 - 2 A X_2 - d X_1^2 - X_1^4$.
* `comm_X₁_pow_F`, `comm_X₁_pow_X₂`: repaired power commutators via `Commutator.lean`.
* `psiSeq`, `psiSeq_F`, `psiSeq_X₁`, `psiSeq_X₁_sq`, `psiSeq_X₁_pow_four`, `psiSeq_twoA_mul_X₂`,
  `submodule_monomials_eq_cyclic`, `psiSeq_X₁_zero`, `psiSeq_twoA_mul_X₂_zero`: Proposition 3.1,
  Corollary 3.2, and Remark 3.3.
* `darbouxOneRep`, `darbouxOneRep_psiSeq_eq_single`, `darbouxOneRep_casimir`: non-vacuous
  representation on `ℕ →₀ k` when `2 * A ≠ 0`.
* `erratum_eqC1_not_central`, `erratum_line326_comm_X₁_pow_X₂`, `erratum_cor36_F_factor`,
  `erratum_cor36_X₁_shift`, `erratum_cor36_K₁_val`: Section 3.1 counterexamples (misprinted signs
  in `\eqref{eq:c1}` and line 326; spurious `E`, shifted `m - 1`, and wrong `K₁` in Cor. 3.2).
-/

public section

namespace Papers.arxiv_2302_11945.DarbouxOne

open Finset

/-- Generator evaluation map `Fin 3 → A_alg` sending `0 ↦ x₁`, `1 ↦ x₂`, `2 ↦ f`. -/
@[expose] def tripleFn {A_alg : Type*} (x₁ x₂ f : A_alg) : Fin 3 → A_alg
  | 0 => x₁
  | 1 => x₂
  | 2 => f

@[simp] theorem tripleFn_zero {A_alg : Type*} (x₁ x₂ f : A_alg) : tripleFn x₁ x₂ f 0 = x₁ := rfl
@[simp] theorem tripleFn_one {A_alg : Type*} (x₁ x₂ f : A_alg) : tripleFn x₁ x₂ f 1 = x₂ := rfl
@[simp] theorem tripleFn_two {A_alg : Type*} (x₁ x₂ f : A_alg) : tripleFn x₁ x₂ f 2 = f := rfl

section UniversalAlgebra

/-- Specialization parameter $A = (\alpha / 2) E$ for the $D_{\mathrm{I}}$ cubic algebra. -/
@[expose] def darbouxOneParamA {k : Type*} [Field k] (α E : k) : k := (α / 2) * E
theorem darbouxOneParamA_def {k : Type*} [Field k] (α E : k) :
    darbouxOneParamA α E = (α / 2) * E := rfl

/-- Specialization parameter $d = c_1 - \beta E$ for the $D_{\mathrm{I}}$ cubic algebra. -/
@[expose] def darbouxOneParamD {k : Type*} [CommRing k] (c₁ β E : k) : k := c₁ - β * E
theorem darbouxOneParamD_def {k : Type*} [CommRing k] (c₁ β E : k) :
    darbouxOneParamD c₁ β E = c₁ - β * E := rfl

/-- A triple `(x₁, x₂, f)` in an associative `k`-algebra `A_alg` satisfies the $D_{\mathrm{I}}$
cubic algebra relations if `[x₁, x₂] = f`, `[x₁, f] = A • 1`, and
`[x₂, f] = (-2 : k) • x₁ ^ 3 - d • x₁`. -/
@[expose] def IsDarbouxOneTriple {k A_alg : Type*} [CommRing k] [Ring A_alg] [Algebra k A_alg]
    (A d : k) (x₁ x₂ f : A_alg) : Prop :=
  x₁ * x₂ - x₂ * x₁ = f ∧
    x₁ * f - f * x₁ = A • (1 : A_alg) ∧
    x₂ * f - f * x₂ = (-2 : k) • x₁ ^ 3 - d • x₁

theorem isDarbouxOneTriple_def {k A_alg : Type*} [CommRing k] [Ring A_alg] [Algebra k A_alg]
    (A d : k) (x₁ x₂ f : A_alg) :
    IsDarbouxOneTriple A d x₁ x₂ f =
      (x₁ * x₂ - x₂ * x₁ = f ∧
        x₁ * f - f * x₁ = A • (1 : A_alg) ∧
        x₂ * f - f * x₂ = (-2 : k) • x₁ ^ 3 - d • x₁) := rfl

@[grind =]
theorem isDarbouxOneTriple_iff {k A_alg : Type*} [CommRing k] [Ring A_alg] [Algebra k A_alg]
    {A d : k} {x₁ x₂ f : A_alg} :
    IsDarbouxOneTriple A d x₁ x₂ f ↔
      x₁ * x₂ - x₂ * x₁ = f ∧
        x₁ * f - f * x₁ = A • (1 : A_alg) ∧
        x₂ * f - f * x₂ = (-2 : k) • x₁ ^ 3 - d • x₁ := Iff.rfl

/-- Any `k`-algebra homomorphism `φ : A_alg →ₐ[k] B_alg` preserves `IsDarbouxOneTriple`. -/
theorem IsDarbouxOneTriple.map {k A_alg B_alg : Type*} [CommRing k] [Ring A_alg]
    [Algebra k A_alg] [Ring B_alg] [Algebra k B_alg] (φ : A_alg →ₐ[k] B_alg)
    {A d : k} {x₁ x₂ f : A_alg} (h : IsDarbouxOneTriple A d x₁ x₂ f) :
    IsDarbouxOneTriple A d (φ x₁) (φ x₂) (φ f) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [map_sub, map_mul] using congrArg φ h.1
  · simpa only [map_sub, map_mul, map_smul, map_one] using congrArg φ h.2.1
  · simpa only [map_sub, map_mul, map_smul, map_pow] using congrArg φ h.2.2

section PowerCommutators

variable {k A_alg : Type*} [CommRing k] [Ring A_alg] [Algebra k A_alg]

private lemma comm_pow_central_left {x f : A_alg} {A : k}
    (h1f : x * f - f * x = A • (1 : A_alg)) (n : ℕ) :
    comm (x ^ n) f = ((n : k) * A) • x ^ (n - 1) := by
  rw [comm_pow_left_eq_sum_telescoping]
  have hc : comm x f = A • (1 : A_alg) := comm_def x f ▸ h1f
  have hterm : ∀ j ∈ Finset.range n, x ^ j * comm x f * x ^ (n - 1 - j) = A • x ^ (n - 1) :=
    fun j hj ↦ by
      have hjlt : j < n := Finset.mem_range.mp hj
      rw [hc, mul_smul_comm, smul_mul_assoc, mul_one, ← pow_add]; congr 2; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul k, smul_smul]

private lemma comm_pow_central_right {x f : A_alg} {A : k}
    (h1f : x * f - f * x = A • (1 : A_alg)) (n : ℕ) :
    comm x (f ^ n) = ((n : k) * A) • f ^ (n - 1) := by
  rw [comm_pow_right_eq_sum_telescoping]
  have hc : comm x f = A • (1 : A_alg) := comm_def x f ▸ h1f
  have hterm : ∀ j ∈ Finset.range n, f ^ j * comm x f * f ^ (n - 1 - j) = A • f ^ (n - 1) :=
    fun j hj ↦ by
      have hjlt : j < n := Finset.mem_range.mp hj
      rw [hc, mul_smul_comm, smul_mul_assoc, mul_one, ← pow_add]; congr 2; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul k, smul_smul]

/-- Repaired commutator `[x₁ ^ n, f] = n • A • x₁ ^ (n - 1)` for any `IsDarbouxOneTriple`. -/
theorem comm_X₁_pow_F {A d : k} {x₁ x₂ f : A_alg}
    (h : IsDarbouxOneTriple A d x₁ x₂ f) (n : ℕ) :
    comm (x₁ ^ n) f = (n : k) • A • x₁ ^ (n - 1) := by
  rw [comm_pow_central_left h.2.1 n, smul_smul]

/-- Repaired commutator `[x₁, f ^ n] = (n * A) • f ^ (n - 1)` for any `IsDarbouxOneTriple`. -/
theorem comm_X₁_F_pow {A d : k} {x₁ x₂ f : A_alg}
    (h : IsDarbouxOneTriple A d x₁ x₂ f) (n : ℕ) :
    comm x₁ (f ^ n) = ((n : k) * A) • f ^ (n - 1) :=
  comm_pow_central_right h.2.1 n

/-- Repaired commutator `[x₁ ^ n, x₂] = n • (f * x₁ ^ (n - 1)) + C(n, 2) • A • x₁ ^ (n - 2)`
for any `IsDarbouxOneTriple` (with `+`, repairing the `-` sign on line 326 of
`arXiv:2302.11945v2`). -/
theorem comm_X₁_pow_X₂ {A d : k} {x₁ x₂ f : A_alg}
    (h : IsDarbouxOneTriple A d x₁ x₂ f) (n : ℕ) :
    comm (x₁ ^ n) x₂ =
      (n : k) • (f * x₁ ^ (n - 1)) + (n.choose 2 : k) • A • x₁ ^ (n - 2) := by
  rw [comm_pow_left_eq_sum_adIter_right]
  have had1 : adIter x₁ 1 x₂ = f := by rw [adIter_one, comm_def]; exact h.1
  have had2 : adIter x₁ 2 x₂ = A • (1 : A_alg) := by rw [adIter_succ, had1, comm_def]; exact h.2.1
  have had_ge3 : ∀ m : ℕ, adIter x₁ (m + 3) x₂ = 0 := fun m ↦ by
    induction m with
    | zero => rw [zero_add, adIter_succ, had2, comm_def, mul_smul_comm, smul_mul_assoc,
        mul_one, one_mul, sub_self]
    | succ m ih => rw [show m + 1 + 3 = (m + 3) + 1 by omega, adIter_succ, ih, comm_zero_right]
  rcases n with _ | _ | m
  · simp
  · simp [comm_def, h.1]
  · have hIcc : Finset.Icc 1 (m + 2) = insert 1 (insert 2 (Finset.Icc 3 (m + 2))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum_zero : ∑ j ∈ Finset.Icc 3 (m + 2),
        (m + 2).choose j • (adIter x₁ j x₂ * x₁ ^ (m + 2 - j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      obtain ⟨t, rfl⟩ : ∃ t, j = t + 3 := ⟨j - 3, by have := (Finset.mem_Icc.mp hj).1; omega⟩
      rw [had_ge3 t, zero_mul, smul_zero]
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hsum_zero, add_zero,
      had1, had2, Nat.choose_one_right, smul_mul_assoc, one_mul]
    simp only [Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul k]

end PowerCommutators

namespace DarbouxOneAlgebra

/-- Generating relations on `FreeAlgebra k (Fin 3)` defining `DarbouxOneAlgebra k A d`. -/
inductive Rel (k : Type*) [CommRing k] (A d : k) :
    FreeAlgebra k (Fin 3) → FreeAlgebra k (Fin 3) → Prop
  /-- First commutator relation `[X₁, X₂] = F`. -/
  | x₁_x₂ : Rel k A d
      (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1 - FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0)
      (FreeAlgebra.ι k 2)
  /-- Second commutator relation `[X₁, F] = A • 1`. -/
  | x₁_f : Rel k A d
      (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 2 - FreeAlgebra.ι k 2 * FreeAlgebra.ι k 0)
      (A • (1 : FreeAlgebra k (Fin 3)))
  /-- Third commutator relation `[X₂, F] = -2 X₁³ - d X₁`. -/
  | x₂_f : Rel k A d
      (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 2 - FreeAlgebra.ι k 2 * FreeAlgebra.ι k 1)
      ((-2 : k) • FreeAlgebra.ι k 0 ^ 3 - d • FreeAlgebra.ι k 0)

end DarbouxOneAlgebra

/-- The universal cubic symmetry algebra $\mathfrak{Q}(3)$ of the 2D Darboux space
$D_{\mathrm{I}}$ over `[CommRing k]` with parameters `A, d : k`. -/
abbrev DarbouxOneAlgebra (k : Type*) [CommRing k] (A d : k) : Type _ :=
  RingQuot (DarbouxOneAlgebra.Rel k A d)

namespace DarbouxOneAlgebra

section Presentation

variable {k : Type*} [CommRing k] {A d : k}

/-- First canonical generator $X_1$ in `DarbouxOneAlgebra k A d`. -/
@[expose] def X₁ : DarbouxOneAlgebra k A d := RingQuot.mkAlgHom k (Rel k A d) (FreeAlgebra.ι k 0)
theorem X₁_def :
    (X₁ : DarbouxOneAlgebra k A d) = RingQuot.mkAlgHom k (Rel k A d) (FreeAlgebra.ι k 0) := rfl

/-- Second canonical generator $X_2$ in `DarbouxOneAlgebra k A d`. -/
@[expose] def X₂ : DarbouxOneAlgebra k A d := RingQuot.mkAlgHom k (Rel k A d) (FreeAlgebra.ι k 1)
theorem X₂_def :
    (X₂ : DarbouxOneAlgebra k A d) = RingQuot.mkAlgHom k (Rel k A d) (FreeAlgebra.ι k 1) := rfl

/-- Third canonical generator $F = [X_1, X_2]$ in `DarbouxOneAlgebra k A d`. -/
@[expose] def F : DarbouxOneAlgebra k A d := RingQuot.mkAlgHom k (Rel k A d) (FreeAlgebra.ι k 2)
theorem F_def :
    (F : DarbouxOneAlgebra k A d) = RingQuot.mkAlgHom k (Rel k A d) (FreeAlgebra.ι k 2) := rfl

/-- The canonical generators `(X₁, X₂, F)` satisfy `IsDarbouxOneTriple A d X₁ X₂ F`. -/
theorem isDarbouxOneTriple_generators :
    IsDarbouxOneTriple A d (X₁ : DarbouxOneAlgebra k A d) X₂ F := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [X₁_def, X₂_def, F_def, map_sub, map_mul] using
      RingQuot.mkAlgHom_rel k (Rel.x₁_x₂ (k := k) (A := A) (d := d))
  · simpa [X₁_def, F_def, map_sub, map_mul, map_smul, map_one] using
      RingQuot.mkAlgHom_rel k (Rel.x₁_f (k := k) (A := A) (d := d))
  · simpa [X₁_def, X₂_def, F_def, map_sub, map_mul, map_smul, map_pow] using
      RingQuot.mkAlgHom_rel k (Rel.x₂_f (k := k) (A := A) (d := d))

theorem X₁_mul_X₂_sub : (X₁ : DarbouxOneAlgebra k A d) * X₂ - X₂ * X₁ = F :=
  isDarbouxOneTriple_generators.1

theorem X₁_mul_F_sub : (X₁ : DarbouxOneAlgebra k A d) * F - F * X₁ = A • 1 :=
  isDarbouxOneTriple_generators.2.1

theorem X₂_mul_F_sub :
    (X₂ : DarbouxOneAlgebra k A d) * F - F * X₂ = (-2 : k) • X₁ ^ 3 - d • X₁ :=
  isDarbouxOneTriple_generators.2.2

lemma lift_freeAlgebra_rel {A_alg : Type*} [Ring A_alg] [Algebra k A_alg]
    {x₁ x₂ f : A_alg} (h : IsDarbouxOneTriple A d x₁ x₂ f) {u v : FreeAlgebra k (Fin 3)}
    (hrel : Rel k A d u v) :
    FreeAlgebra.lift k (tripleFn x₁ x₂ f) u = FreeAlgebra.lift k (tripleFn x₁ x₂ f) v := by
  cases hrel with
  | x₁_x₂ => simp [h.1]
  | x₁_f => simp [h.2.1]
  | x₂_f => simp [h.2.2]

private lemma lift_mk_iota {A_alg : Type*} [Ring A_alg] [Algebra k A_alg]
    {x₁ x₂ f : A_alg} (h : IsDarbouxOneTriple A d x₁ x₂ f) (i : Fin 3) :
    RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (tripleFn x₁ x₂ f),
        fun _ _ r ↦ lift_freeAlgebra_rel h r⟩
      (RingQuot.mkAlgHom k (Rel k A d) (FreeAlgebra.ι k i)) = tripleFn x₁ x₂ f i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k A d)
    (FreeAlgebra.lift k (tripleFn x₁ x₂ f))
    (fun _ _ r ↦ lift_freeAlgebra_rel h r) (FreeAlgebra.ι k i)).trans (by simp)

/-- Universal property of `DarbouxOneAlgebra k A d`: `k`-algebra homomorphisms correspond
bijectively to triples satisfying `IsDarbouxOneTriple`. -/
@[expose] def lift {A_alg : Type*} [Ring A_alg] [Algebra k A_alg] :
    {p : A_alg × A_alg × A_alg // IsDarbouxOneTriple A d p.1 p.2.1 p.2.2} ≃
      (DarbouxOneAlgebra k A d →ₐ[k] A_alg) where
  toFun p := RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (tripleFn p.1.1 p.1.2.1 p.1.2.2),
    fun _ _ hrel ↦ lift_freeAlgebra_rel p.2 hrel⟩
  invFun φ := ⟨(φ X₁, φ X₂, φ F), isDarbouxOneTriple_generators.map φ⟩
  left_inv p := by ext <;> exact lift_mk_iota p.2 _
  right_inv φ := by
    let φ' : RingQuot (Rel k A d) →ₐ[k] A_alg := φ
    change RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (tripleFn (φ X₁) (φ X₂) (φ F)),
      fun _ _ hrel ↦ lift_freeAlgebra_rel (isDarbouxOneTriple_generators.map φ) hrel⟩ = φ'
    apply RingQuot.ringQuot_ext' k; apply FreeAlgebra.hom_ext; ext i
    fin_cases i <;> exact (lift_mk_iota (isDarbouxOneTriple_generators.map φ) _).trans rfl

@[simp, grind =] theorem lift_X₁ {A_alg : Type*} [Ring A_alg] [Algebra k A_alg]
    (p : {p : A_alg × A_alg × A_alg // IsDarbouxOneTriple A d p.1 p.2.1 p.2.2}) :
    lift p X₁ = p.1.1 := lift_mk_iota p.2 0

@[simp, grind =] theorem lift_X₂ {A_alg : Type*} [Ring A_alg] [Algebra k A_alg]
    (p : {p : A_alg × A_alg × A_alg // IsDarbouxOneTriple A d p.1 p.2.1 p.2.2}) :
    lift p X₂ = p.1.2.1 := lift_mk_iota p.2 1

@[simp, grind =] theorem lift_F {A_alg : Type*} [Ring A_alg] [Algebra k A_alg]
    (p : {p : A_alg × A_alg × A_alg // IsDarbouxOneTriple A d p.1 p.2.1 p.2.2}) :
    lift p F = p.1.2.2 := lift_mk_iota p.2 2

@[simp, grind =] theorem lift_symm_apply {A_alg : Type*} [Ring A_alg] [Algebra k A_alg]
    (φ : DarbouxOneAlgebra k A d →ₐ[k] A_alg) :
    (lift.symm φ : A_alg × A_alg × A_alg) = (φ X₁, φ X₂, φ F) := rfl

/-- Two `k`-algebra homomorphisms out of `DarbouxOneAlgebra k A d` agree iff they agree on
`X₁`, `X₂`, and `F`. -/
@[ext (iff := false)]
theorem algHom_ext {A_alg : Type*} [Ring A_alg] [Algebra k A_alg]
    {φ ψ : DarbouxOneAlgebra k A d →ₐ[k] A_alg}
    (h₁ : φ X₁ = ψ X₁) (h₂ : φ X₂ = ψ X₂) (hF : φ F = ψ F) : φ = ψ :=
  lift.symm.injective (by ext <;> assumption)

/-- Structural induction principle for `DarbouxOneAlgebra k A d`. -/
theorem induction_on {motive : DarbouxOneAlgebra k A d → Prop} (w : DarbouxOneAlgebra k A d)
    (halg : ∀ r : k, motive (algebraMap k (DarbouxOneAlgebra k A d) r))
    (hX₁ : motive X₁) (hX₂ : motive X₂) (hF : motive F)
    (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (hmul : ∀ a b, motive a → motive b → motive (a * b)) : motive w := by
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel k A d) w
  induction u with
  | grade0 r => rw [AlgHom.commutes]; exact halg r
  | grade1 i => fin_cases i <;> assumption
  | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb

/-- Any element commuting with `X₁`, `X₂`, and `F` lies in the center of
`DarbouxOneAlgebra k A d`. -/
theorem mem_center_of_commute_generators {z : DarbouxOneAlgebra k A d}
    (h₁ : X₁ * z = z * X₁) (h₂ : X₂ * z = z * X₂) (hF : F * z = z * F) :
    z ∈ Subalgebra.center k (DarbouxOneAlgebra k A d) := by
  rw [Subalgebra.mem_center_iff]; intro w
  induction w using induction_on with
  | halg r => exact Algebra.commutes r z
  | hX₁ => exact h₁
  | hX₂ => exact h₂
  | hF => exact hF
  | hadd a b ha hb => rw [add_mul, mul_add, ha, hb]
  | hmul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

end Presentation

section Casimir

variable {k : Type*} [CommRing k] {A d : k}

/-- The true central Casimir element $K_1 = F^2 - 2 A X_2 - d X_1^2 - X_1^4$. -/
@[expose] def casimir : DarbouxOneAlgebra k A d :=
  F ^ 2 - ((2 : k) * A) • X₂ - d • X₁ ^ 2 - X₁ ^ 4

theorem casimir_def :
    (casimir : DarbouxOneAlgebra k A d) =
      F ^ 2 - ((2 : k) * A) • X₂ - d • X₁ ^ 2 - X₁ ^ 4 := rfl

/-- The literal left-hand side of eq. `\eqref{eq:c1}` (line 258 of `arXiv:2302.11945v2`),
$F^2 - 2 A X_2 + d X_1^2 + X_1^4$, which is not central when `A ≠ 0`. -/
@[expose] def paperEqC1LHS : DarbouxOneAlgebra k A d :=
  F ^ 2 - ((2 : k) * A) • X₂ + d • X₁ ^ 2 + X₁ ^ 4

theorem paperEqC1LHS_def :
    (paperEqC1LHS : DarbouxOneAlgebra k A d) =
      F ^ 2 - ((2 : k) * A) • X₂ + d • X₁ ^ 2 + X₁ ^ 4 := rfl

private lemma X₁_mul_casimir : (X₁ : DarbouxOneAlgebra k A d) * casimir = casimir * X₁ := by
  rw [← sub_eq_zero, ← comm_def, casimir_def]
  simp only [comm_sub_right, comm_smul_right]
  have hf2 : comm (X₁ : DarbouxOneAlgebra k A d) (F ^ 2) = ((2 : k) * A) • F := by
    simpa using comm_X₁_F_pow (isDarbouxOneTriple_generators (k := k) (A := A) (d := d)) 2
  have h12 : comm (X₁ : DarbouxOneAlgebra k A d) (X₁ ^ 2) = 0 :=
    (comm_eq_zero_iff_commute _ _).mpr (Commute.self_pow _ 2)
  have h14 : comm (X₁ : DarbouxOneAlgebra k A d) (X₁ ^ 4) = 0 :=
    (comm_eq_zero_iff_commute _ _).mpr (Commute.self_pow _ 4)
  have hx12 : comm (X₁ : DarbouxOneAlgebra k A d) X₂ = F := by rw [comm_def]; exact X₁_mul_X₂_sub
  rw [hf2, hx12, h12, h14, smul_zero, sub_self, sub_zero, sub_zero]

private lemma X₂_mul_casimir : (X₂ : DarbouxOneAlgebra k A d) * casimir = casimir * X₂ := by
  have hf2 : comm (X₂ : DarbouxOneAlgebra k A d) (F ^ 2) =
      (-2 : k) • (X₁ ^ 3 * F + F * X₁ ^ 3) - d • (X₁ * F + F * X₁) := by
    have hid : comm (X₂ : DarbouxOneAlgebra k A d) (F ^ 2) =
        (X₂ * F - F * X₂) * F + F * (X₂ * F - F * X₂) := by
      rw [comm_def, sq]; noncomm_ring
    rw [hid, X₂_mul_F_sub]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    module
  have hx12 : comm (X₂ : DarbouxOneAlgebra k A d) (X₁ ^ 2) = -(F * X₁ + X₁ * F) := by
    have hid : comm (X₂ : DarbouxOneAlgebra k A d) (X₁ ^ 2) =
        -((X₁ * X₂ - X₂ * X₁) * X₁ + X₁ * (X₁ * X₂ - X₂ * X₁)) := by
      rw [comm_def, sq]; noncomm_ring
    rw [hid, X₁_mul_X₂_sub]
  have hx14 : comm (X₂ : DarbouxOneAlgebra k A d) (X₁ ^ 4) =
      -(F * X₁ ^ 3 + X₁ * F * X₁ ^ 2 + X₁ ^ 2 * F * X₁ + X₁ ^ 3 * F) := by
    have hid : comm (X₂ : DarbouxOneAlgebra k A d) (X₁ ^ 4) =
        -((X₁ * X₂ - X₂ * X₁) * X₁ ^ 3 + X₁ * (X₁ * X₂ - X₂ * X₁) * X₁ ^ 2 +
          X₁ ^ 2 * (X₁ * X₂ - X₂ * X₁) * X₁ + X₁ ^ 3 * (X₁ * X₂ - X₂ * X₁)) := by
      rw [comm_def]; noncomm_ring
    rw [hid, X₁_mul_X₂_sub]
  have hx_cancel : (-2 : k) • (X₁ ^ 3 * F + F * X₁ ^ 3) +
      (F * X₁ ^ 3 + X₁ * F * X₁ ^ 2 + X₁ ^ 2 * F * X₁ + X₁ ^ 3 * F :
        DarbouxOneAlgebra k A d) = 0 := by
    have hmid : (X₁ * F - F * X₁) * X₁ ^ 2 - X₁ ^ 2 * (X₁ * F - F * X₁ :
        DarbouxOneAlgebra k A d) = (-2 : k) • (X₁ ^ 3 * F + F * X₁ ^ 3) +
          (F * X₁ ^ 3 + X₁ * F * X₁ ^ 2 + X₁ ^ 2 * F * X₁ + X₁ ^ 3 * F) := by
      simp only [Algebra.smul_def, map_neg, map_ofNat]; noncomm_ring
    rw [← hmid, X₁_mul_F_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self]
  rw [← sub_eq_zero, ← comm_def, casimir_def]
  simp only [comm_sub_right, comm_smul_right, comm_self, smul_zero, sub_zero]
  rw [hf2, hx12, hx14, show d • (X₁ * F + F * X₁) = d • (F * X₁ + X₁ * F) by rw [add_comm]]
  simp only [smul_neg, sub_neg_eq_add]; rw [← hx_cancel]; abel

private lemma F_mul_casimir : (F : DarbouxOneAlgebra k A d) * casimir = casimir * F := by
  rw [← sub_eq_zero, ← comm_def, casimir_def]
  simp only [comm_sub_right, comm_smul_right]
  have hf2 : comm (F : DarbouxOneAlgebra k A d) (F ^ 2) = 0 :=
    (comm_eq_zero_iff_commute _ _).mpr (Commute.self_pow _ 2)
  have hx2 : comm (F : DarbouxOneAlgebra k A d) (X₁ ^ 2) = -(((2 : k) * A) • X₁) := by
    rw [comm_antisymm, comm_X₁_pow_F isDarbouxOneTriple_generators 2]; simp [smul_smul]
  have hx4 : comm (F : DarbouxOneAlgebra k A d) (X₁ ^ 4) = -(((4 : k) * A) • X₁ ^ 3) := by
    rw [comm_antisymm, comm_X₁_pow_F isDarbouxOneTriple_generators 4]; simp [smul_smul]
  have hx12 : comm (F : DarbouxOneAlgebra k A d) X₂ = -((-2 : k) • X₁ ^ 3 - d • X₁) := by
    rw [comm_antisymm, comm_def, X₂_mul_F_sub]
  rw [hf2, hx2, hx4, hx12]; module

/-- Over any commutative ring `k`, `DarbouxOneAlgebra.casimir` lies in the center of
`DarbouxOneAlgebra k A d`. -/
theorem casimir_mem_center :
    (casimir : DarbouxOneAlgebra k A d) ∈ Subalgebra.center k (DarbouxOneAlgebra k A d) :=
  mem_center_of_commute_generators X₁_mul_casimir X₂_mul_casimir F_mul_casimir

end Casimir

end DarbouxOneAlgebra

end UniversalAlgebra

section Representations

open DarbouxOneAlgebra

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {A d : k}
  (ρ : DarbouxOneAlgebra k A d →ₐ[k] Module.End k V) {Ψ : V} {sr k₁ : k}

/-- Cyclic sequence `psiSeq ρ Ψ m = (ρ F ^ m) Ψ` (corresponding to `ψ_{m+1}` in the paper). -/
@[expose] def psiSeq (Ψ : V) (m : ℕ) : V := (ρ F ^ m) Ψ

/-- Definitional equality for `psiSeq`. -/
theorem psiSeq_def (Ψ : V) (m : ℕ) : psiSeq ρ Ψ m = (ρ F ^ m) Ψ := rfl

@[simp] theorem psiSeq_zero (Ψ : V) : psiSeq ρ Ψ 0 = Ψ := by simp [psiSeq_def]

/-- Action of `ρ F` on `psiSeq ρ Ψ m`: `ρ F (psiSeq ρ Ψ m) = psiSeq ρ Ψ (m + 1)`. -/
theorem psiSeq_F (m : ℕ) : ρ F (psiSeq ρ Ψ m) = psiSeq ρ Ψ (m + 1) := by
  simp [psiSeq_def, pow_succ', mul_apply_eq_comp]

private lemma end_comm_X₁_F_pow (m : ℕ) :
    ρ X₁ * ρ F ^ m = ρ F ^ m * ρ X₁ + ((m : k) * A) • ρ F ^ (m - 1) := by
  have hcomm := comm_X₁_F_pow (isDarbouxOneTriple_generators.map ρ) m
  rw [comm_def] at hcomm; rw [← hcomm]; abel

/-- Repaired action of `ρ X₁` on `psiSeq ρ Ψ m` when `ρ X₁ Ψ = sr • Ψ`:
`ρ X₁ (psiSeq ρ Ψ m) = sr • psiSeq ρ Ψ m + (m * A) • psiSeq ρ Ψ (m - 1)`. -/
theorem psiSeq_X₁ (hr : ρ X₁ Ψ = sr • Ψ) (m : ℕ) :
    ρ X₁ (psiSeq ρ Ψ m) = sr • psiSeq ρ Ψ m + ((m : k) * A) • psiSeq ρ Ψ (m - 1) := by
  have h := congrArg (fun T : Module.End k V ↦ T Ψ) (end_comm_X₁_F_pow ρ m)
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply] at h
  change ρ X₁ (psiSeq ρ Ψ m) = (ρ F ^ m) (ρ X₁ Ψ) + ((m : k) * A) • psiSeq ρ Ψ (m - 1) at h
  rw [hr, map_smul] at h; exact h

/-- Action of `ρ X₁ ^ 2` on `psiSeq ρ Ψ m` when `ρ X₁ Ψ = sr • Ψ`. -/
theorem psiSeq_X₁_sq (hr : ρ X₁ Ψ = sr • Ψ) (m : ℕ) :
    (ρ X₁ ^ 2) (psiSeq ρ Ψ m) =
      ((m : k) * ((m : k) - 1) * A ^ 2) • psiSeq ρ Ψ (m - 2) +
        ((2 : k) * (m : k) * sr * A) • psiSeq ρ Ψ (m - 1) + sr ^ 2 • psiSeq ρ Ψ m := by
  rw [sq, mul_apply_eq_comp, psiSeq_X₁ ρ hr, map_add, map_smul, map_smul,
    psiSeq_X₁ ρ hr, psiSeq_X₁ ρ hr]
  rcases lt_or_ge m 2 with hm | hm
  · rcases m with _ | _ | m
    · simp [sq, smul_smul]
    · simp only [show (1 : ℕ) - 2 = 0 by rfl]; module
    · omega
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp only [show n + 2 - 2 = n by omega, show n + 2 - 1 = n + 1 by omega,
      show n + 1 - 1 = n by omega, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    module

/-- Action of `ρ X₁ ^ 4` on `psiSeq ρ Ψ m` when `ρ X₁ Ψ = sr • Ψ`. -/
theorem psiSeq_X₁_pow_four (hr : ρ X₁ Ψ = sr • Ψ) (m : ℕ) :
    (ρ X₁ ^ 4) (psiSeq ρ Ψ m) =
      ((m : k) * ((m : k) - 1) * ((m : k) - 2) * ((m : k) - 3) * A ^ 4) • psiSeq ρ Ψ (m - 4) +
        ((4 : k) * sr * (m : k) * ((m : k) - 1) * ((m : k) - 2) * A ^ 3) • psiSeq ρ Ψ (m - 3) +
        ((6 : k) * sr ^ 2 * (m : k) * ((m : k) - 1) * A ^ 2) • psiSeq ρ Ψ (m - 2) +
        ((4 : k) * sr ^ 3 * (m : k) * A) • psiSeq ρ Ψ (m - 1) + sr ^ 4 • psiSeq ρ Ψ m := by
  have hsplit : (ρ X₁ ^ 4 : Module.End k V) = ρ X₁ ^ 2 * ρ X₁ ^ 2 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
  rw [hsplit, mul_apply_eq_comp, psiSeq_X₁_sq ρ hr, map_add, map_add, map_smul, map_smul,
    map_smul, psiSeq_X₁_sq ρ hr, psiSeq_X₁_sq ρ hr, psiSeq_X₁_sq ρ hr]
  rcases lt_or_ge m 4 with hm | hm
  · rcases m with _ | _ | _ | _ | m
    · simp only [Nat.cast_zero]; module
    · simp only [show (1 : ℕ) - 2 = 0 by rfl, Nat.cast_zero]; module
    · simp only [show (2 : ℕ) - 2 = 0 by rfl, show (2 : ℕ) - 1 = 1 by rfl,
        Nat.cast_zero, Nat.cast_one]; module
    · simp only [show (3 : ℕ) - 2 = 1 by rfl, show (3 : ℕ) - 1 = 2 by rfl,
        show (3 : ℕ) - 3 = 0 by rfl, Nat.cast_one, Nat.cast_ofNat]; module
    · omega
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp only [show n + 4 - 2 = n + 2 by omega, show n + 4 - 1 = n + 3 by omega,
      show n + 2 - 2 = n by omega, show n + 2 - 1 = n + 1 by omega, show n + 3 - 2 = n + 1 by omega,
      show n + 3 - 1 = n + 2 by omega, show n + 4 - 4 = n by omega, show n + 4 - 3 = n + 1 by omega,
      Nat.cast_add, Nat.cast_ofNat]
    module

/-- Relation between `(2 * A) • ρ X₂ (psiSeq ρ Ψ m)` and `psiSeq ρ Ψ (m + 2)`, `ρ X₁ ^ 2`,
`ρ X₁ ^ 4`, and `k₁ • psiSeq ρ Ψ m` when `ρ casimir Ψ = k₁ • Ψ`. -/
theorem psiSeq_twoA_mul_X₂_eq (hk : ρ casimir Ψ = k₁ • Ψ) (m : ℕ) :
    ((2 : k) * A) • (ρ X₂ (psiSeq ρ Ψ m)) =
      psiSeq ρ Ψ (m + 2) - d • ((ρ X₁ ^ 2) (psiSeq ρ Ψ m)) -
        (ρ X₁ ^ 4) (psiSeq ρ Ψ m) - k₁ • psiSeq ρ Ψ m := by
  have hcomm : (casimir : DarbouxOneAlgebra k A d) * F ^ m = F ^ m * casimir :=
    (Subalgebra.mem_center_iff.mp casimir_mem_center (F ^ m)).symm
  have hcas : ρ casimir (psiSeq ρ Ψ m) = k₁ • psiSeq ρ Ψ m := by
    calc ρ casimir (psiSeq ρ Ψ m)
        = (ρ (casimir * F ^ m)) Ψ := by simp [psiSeq_def, map_mul, map_pow, mul_apply_eq_comp]
      _ = (ρ (F ^ m * casimir)) Ψ := by rw [hcomm]
      _ = (ρ F ^ m) (ρ casimir Ψ) := by simp [map_mul, map_pow, mul_apply_eq_comp]
      _ = k₁ • psiSeq ρ Ψ m := by rw [hk, map_smul, psiSeq_def]
  rw [casimir_def] at hcas
  simp only [map_sub, map_smul, map_pow, LinearMap.sub_apply, LinearMap.smul_apply] at hcas
  have hf2 : (ρ F ^ 2) (psiSeq ρ Ψ m) = psiSeq ρ Ψ (m + 2) := by
    rw [sq, mul_apply_eq_comp, psiSeq_F, psiSeq_F]
  rw [hf2] at hcas; rw [← hcas]; abel

/-- Repaired explicit action of `(2 * A) • ρ X₂` on `psiSeq ρ Ψ m` as a linear combination of
`psiSeq ρ Ψ j` (`j ∈ {m + 2, m, m - 1, m - 2, m - 3, m - 4}`). -/
theorem psiSeq_twoA_mul_X₂ (hr : ρ X₁ Ψ = sr • Ψ) (hk : ρ casimir Ψ = k₁ • Ψ) (m : ℕ) :
    ((2 : k) * A) • (ρ X₂ (psiSeq ρ Ψ m)) =
      psiSeq ρ Ψ (m + 2) - (d * sr ^ 2 + sr ^ 4 + k₁) • psiSeq ρ Ψ m -
        ((2 * d * sr + 4 * sr ^ 3) * (m : k) * A) • psiSeq ρ Ψ (m - 1) -
        ((d + 6 * sr ^ 2) * (m : k) * ((m : k) - 1) * A ^ 2) • psiSeq ρ Ψ (m - 2) -
        (4 * sr * (m : k) * ((m : k) - 1) * ((m : k) - 2) * A ^ 3) • psiSeq ρ Ψ (m - 3) -
        ((m : k) * ((m : k) - 1) * ((m : k) - 2) * ((m : k) - 3) * A ^ 4) •
          psiSeq ρ Ψ (m - 4) := by
  rw [psiSeq_twoA_mul_X₂_eq ρ hk m, psiSeq_X₁_sq ρ hr m, psiSeq_X₁_pow_four ρ hr m]; module

/-- Specialization of `psiSeq_X₁` at `sr = 0` (Remark 3.3(ii)). -/
theorem psiSeq_X₁_zero (hr : ρ X₁ Ψ = 0) (m : ℕ) :
    ρ X₁ (psiSeq ρ Ψ m) = ((m : k) * A) • psiSeq ρ Ψ (m - 1) := by
  simpa using psiSeq_X₁ ρ (sr := 0) (by simpa using hr) m

/-- Specialization of `psiSeq_twoA_mul_X₂` at `sr = 0` (Remark 3.3(ii)). -/
theorem psiSeq_twoA_mul_X₂_zero (hr : ρ X₁ Ψ = 0) (hk : ρ casimir Ψ = k₁ • Ψ) (m : ℕ) :
    ((2 : k) * A) • (ρ X₂ (psiSeq ρ Ψ m)) =
      psiSeq ρ Ψ (m + 2) - k₁ • psiSeq ρ Ψ m -
        (d * (m : k) * ((m : k) - 1) * A ^ 2) • psiSeq ρ Ψ (m - 2) -
        ((m : k) * ((m : k) - 1) * ((m : k) - 2) * ((m : k) - 3) * A ^ 4) •
          psiSeq ρ Ψ (m - 4) := by
  simpa using psiSeq_twoA_mul_X₂ ρ (sr := 0) (by simpa using hr) hk m

/-- **Proposition 3.1**: when `IsUnit (2 * A)`, `ρ X₁ Ψ = sr • Ψ`, and
`ρ casimir Ψ = k₁ • Ψ`, the monomial submodule spanned by `{(ρ X₂ ^ n * ρ F ^ m) Ψ}` coincides
with the cyclic `F`-submodule spanned by `{(ρ F ^ j) Ψ}`. -/
theorem submodule_monomials_eq_cyclic (hA : IsUnit ((2 : k) * A))
    (hr : ρ X₁ Ψ = sr • Ψ) (hk : ρ casimir Ψ = k₁ • Ψ) :
    Submodule.span k {w | ∃ n m : ℕ, w = (ρ X₂ ^ n * ρ F ^ m) Ψ} =
      Submodule.span k {w | ∃ j : ℕ, w = (ρ F ^ j) Ψ} := by
  let W : Submodule k V := Submodule.span k {w | ∃ j : ℕ, w = (ρ F ^ j) Ψ}
  apply le_antisymm
  · obtain ⟨u, hu⟩ := hA
    have hW : ∀ t : ℕ, psiSeq ρ Ψ t ∈ W := fun t ↦ Submodule.subset_span ⟨t, rfl⟩
    have hX₂_mem : ∀ j : ℕ, ρ X₂ (psiSeq ρ Ψ j) ∈ W := fun j ↦ by
      have hsc : ((2 : k) * A) • ρ X₂ (psiSeq ρ Ψ j) ∈ W := by
        rw [psiSeq_twoA_mul_X₂ ρ hr hk j]
        exact W.sub_mem (W.sub_mem (W.sub_mem (W.sub_mem (W.sub_mem (hW (j + 2))
          (W.smul_mem _ (hW j))) (W.smul_mem _ (hW (j - 1))))
          (W.smul_mem _ (hW (j - 2)))) (W.smul_mem _ (hW (j - 3))))
          (W.smul_mem _ (hW (j - 4)))
      have hunit : ((u⁻¹ : kˣ) : k) • ((u : k) • ρ X₂ (psiSeq ρ Ψ j)) = ρ X₂ (psiSeq ρ Ψ j) := by
        rw [smul_smul, Units.inv_mul, one_smul]
      rw [← hunit, hu]; exact W.smul_mem _ hsc
    have hX₂_closed : ∀ v ∈ W, ρ X₂ v ∈ W := fun v hv ↦ by
      induction hv using Submodule.span_induction with
      | mem _ h => rcases h with ⟨j, rfl⟩; exact hX₂_mem j
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add]; exact W.add_mem ha hb
      | smul c _ _ ha => rw [map_smul]; exact W.smul_mem c ha
    refine Submodule.span_le.mpr ?_; rintro _ ⟨n, m, rfl⟩
    induction n with
    | zero => simp only [pow_zero, one_mul]; exact Submodule.subset_span ⟨m, rfl⟩
    | succ n ih => rw [pow_succ', mul_assoc, mul_apply_eq_comp]; exact hX₂_closed _ ih
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨0, j, by simp⟩

end Representations

section ConcreteRep

open DarbouxOneAlgebra

private noncomputable def endF (k : Type*) [Field k] : Module.End k (ℕ →₀ k) :=
  Finsupp.linearCombination k fun m : ℕ ↦ Finsupp.single (m + 1) 1

private noncomputable def endX₁ {k : Type*} [Field k] (A sr : k) : Module.End k (ℕ →₀ k) :=
  Finsupp.linearCombination k fun m : ℕ ↦
    sr • Finsupp.single m 1 + ((m : k) * A) • Finsupp.single (m - 1) 1

private noncomputable def endX₂ {k : Type*} [Field k] (A d sr k₁ : k) : Module.End k (ℕ →₀ k) :=
  ((2 : k) * A)⁻¹ •
    (endF k ^ 2 - endX₁ A sr ^ 4 - d • endX₁ A sr ^ 2 - k₁ • (1 : Module.End k (ℕ →₀ k)))

private lemma endX₁_mul_endF {k : Type*} [Field k] (A sr : k) :
    endX₁ A sr * endF k - endF k * endX₁ A sr = A • (1 : Module.End k (ℕ →₀ k)) := by
  refine Finsupp.lhom_ext' fun m ↦ LinearMap.ext_ring ?_
  have hF : ∀ t, endF k (Finsupp.single t 1) = Finsupp.single (t + 1) 1 := fun t ↦ by simp [endF]
  have hX : ∀ t, endX₁ A sr (Finsupp.single t 1) =
      sr • Finsupp.single t 1 + ((t : k) * A) • Finsupp.single (t - 1) 1 := fun t ↦ by simp [endX₁]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Finsupp.lsingle_apply, mul_apply_eq_comp, one_apply_eq_self]
  rw [hF, hX, hX, map_add, map_smul, map_smul, hF, hF]
  cases m with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; module

private lemma isDarbouxOneTriple_end {k : Type*} [Field k] (A d sr k₁ : k)
    (hA : (2 : k) * A ≠ 0) :
    IsDarbouxOneTriple A d (endX₁ A sr) (endX₂ A d sr k₁) (endF k) := by
  have h1f := endX₁_mul_endF (k := k) A sr
  refine ⟨?_, h1f, ?_⟩
  · have hf2 : comm (endX₁ A sr) (endF k ^ 2) = ((2 : k) * A) • endF k := by
      simpa using comm_pow_central_right h1f 2
    have hx4 : comm (endX₁ A sr) (endX₁ A sr ^ 4) = 0 :=
      (comm_eq_zero_iff_commute _ _).mpr (Commute.self_pow _ 4)
    have hx2 : comm (endX₁ A sr) (endX₁ A sr ^ 2) = 0 :=
      (comm_eq_zero_iff_commute _ _).mpr (Commute.self_pow _ 2)
    rw [← comm_def, endX₂, comm_smul_right]
    simp only [comm_sub_right, comm_smul_right, comm_one_right, hf2, hx4, hx2, smul_zero, sub_zero]
    rw [smul_smul, inv_mul_cancel₀ hA, one_smul]
  · have hf2 : comm (endF k ^ 2) (endF k) = 0 :=
      (comm_eq_zero_iff_commute _ _).mpr (Commute.pow_self _ 2)
    have h4 : comm (endX₁ A sr ^ 4) (endF k) = ((2 : k) * A) • ((2 : k) • endX₁ A sr ^ 3) := by
      rw [comm_pow_central_left h1f 4, smul_smul]; congr 1; push_cast; ring
    have h2 : comm (endX₁ A sr ^ 2) (endF k) = ((2 : k) * A) • endX₁ A sr := by
      simpa using comm_pow_central_left h1f 2
    rw [← comm_def, endX₂, comm_smul_left]
    simp only [comm_sub_left, comm_smul_left, comm_one_left, hf2, h4, h2, smul_zero, sub_zero,
      zero_sub]
    have hpull : -(((2 : k) * A) • ((2 : k) • endX₁ A sr ^ 3)) - d • (((2 : k) * A) • endX₁ A sr) =
        ((2 : k) * A) • ((-2 : k) • endX₁ A sr ^ 3 - d • endX₁ A sr) := by module
    rw [hpull, smul_smul, inv_mul_cancel₀ hA, one_smul]

/-- Concrete infinite-dimensional representation of `DarbouxOneAlgebra k A d` on `ℕ →₀ k`
whenever `(2 : k) * A ≠ 0`, parameterized by `X₁`-base eigenvalue `sr` and Casimir value `k₁`. -/
noncomputable def darbouxOneRep {k : Type*} [Field k] (A d sr k₁ : k) (hA : (2 : k) * A ≠ 0) :
    DarbouxOneAlgebra k A d →ₐ[k] Module.End k (ℕ →₀ k) :=
  DarbouxOneAlgebra.lift ⟨(endX₁ A sr, endX₂ A d sr k₁, endF k),
    isDarbouxOneTriple_end A d sr k₁ hA⟩

@[simp]
theorem darbouxOneRep_F_single {k : Type*} [Field k] (A d sr k₁ : k) (hA : (2 : k) * A ≠ 0)
    (m : ℕ) : darbouxOneRep A d sr k₁ hA F (Finsupp.single m 1) = Finsupp.single (m + 1) 1 := by
  simp [darbouxOneRep, endF]

@[simp]
theorem darbouxOneRep_X₁_single {k : Type*} [Field k] (A d sr k₁ : k) (hA : (2 : k) * A ≠ 0)
    (m : ℕ) : darbouxOneRep A d sr k₁ hA X₁ (Finsupp.single m 1) =
      sr • Finsupp.single m 1 + ((m : k) * A) • Finsupp.single (m - 1) 1 := by
  simp [darbouxOneRep, endX₁]

/-- Non-vacuity: `Finsupp.single 0 1` is an `X₁`-eigenvector of eigenvalue `sr` in
`darbouxOneRep A d sr k₁ hA`. -/
theorem darbouxOneRep_X₁_base {k : Type*} [Field k] (A d sr k₁ : k) (hA : (2 : k) * A ≠ 0) :
    darbouxOneRep A d sr k₁ hA X₁ (Finsupp.single 0 1) = sr • Finsupp.single 0 1 := by simp

/-- Non-vacuity:
`psiSeq (darbouxOneRep A d sr k₁ hA) (Finsupp.single 0 1) m = Finsupp.single m 1`. -/
theorem darbouxOneRep_psiSeq_eq_single {k : Type*} [Field k] (A d sr k₁ : k)
    (hA : (2 : k) * A ≠ 0) (m : ℕ) :
    psiSeq (darbouxOneRep A d sr k₁ hA) (Finsupp.single 0 1) m = Finsupp.single m 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [← psiSeq_F, ih, darbouxOneRep_F_single]

/-- Non-vacuity: `casimir` acts as the scalar `k₁` on `ℕ →₀ k` in `darbouxOneRep A d sr k₁ hA`. -/
theorem darbouxOneRep_casimir {k : Type*} [Field k] (A d sr k₁ : k) (hA : (2 : k) * A ≠ 0)
    (v : ℕ →₀ k) : darbouxOneRep A d sr k₁ hA casimir v = k₁ • v := by
  have hcas : darbouxOneRep A d sr k₁ hA casimir = k₁ • (1 : Module.End k (ℕ →₀ k)) := by
    rw [casimir_def, map_sub, map_sub, map_sub, map_smul, map_smul, map_pow, map_pow, map_pow]
    simp only [darbouxOneRep, lift_F, lift_X₂, lift_X₁, endX₂, smul_smul,
      mul_inv_cancel₀ hA, one_smul]
    abel
  simp [hcas]

end ConcreteRep

section Errata

open DarbouxOneAlgebra

private lemma two_mul_one_ne_zero : (2 : ℂ) * 1 ≠ 0 := by norm_num

/-- Counterexample showing `paperEqC1LHS` fails to commute with `X₂` in `darbouxOneRep 1 0 1 0`. -/
theorem erratum_eqC1_not_central :
    darbouxOneRep (1 : ℂ) 0 1 0 (by norm_num) X₂ *
        darbouxOneRep (1 : ℂ) 0 1 0 (by norm_num) paperEqC1LHS ≠
      darbouxOneRep (1 : ℂ) 0 1 0 (by norm_num) paperEqC1LHS *
        darbouxOneRep (1 : ℂ) 0 1 0 (by norm_num) X₂ ∧
      (paperEqC1LHS : DarbouxOneAlgebra ℂ 1 0) ∉ Subalgebra.center ℂ (DarbouxOneAlgebra ℂ 1 0) := by
  let ρ := darbouxOneRep (1 : ℂ) 0 1 0 two_mul_one_ne_zero
  have hbase : ρ X₁ (Finsupp.single 0 1) = (1 : ℂ) • Finsupp.single 0 1 :=
    darbouxOneRep_X₁_base (1 : ℂ) 0 1 0 two_mul_one_ne_zero
  have hsub : (paperEqC1LHS : DarbouxOneAlgebra ℂ 1 0) = casimir + (2 : ℂ) • X₁ ^ 4 := by
    rw [paperEqC1LHS_def, casimir_def, zero_smul, sub_zero, add_zero,
      show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
  have hx4_0 : (ρ X₁ ^ 4) (Finsupp.single 0 1) = Finsupp.single 0 1 := by
    simpa [ρ] using psiSeq_X₁_pow_four ρ hbase 0
  have hx4_2 : (ρ X₁ ^ 4) (Finsupp.single 2 1) =
      (12 : ℂ) • Finsupp.single 0 1 + (8 : ℂ) • Finsupp.single 1 1 + Finsupp.single 2 1 := by
    have hp := psiSeq_X₁_pow_four ρ hbase 2
    simp only [darbouxOneRep_psiSeq_eq_single, ρ] at hp; rw [hp]; module
  have hC1_0 : ρ paperEqC1LHS (Finsupp.single 0 1) = (2 : ℂ) • Finsupp.single 0 1 := by
    rw [hsub, map_add, map_smul, map_pow, LinearMap.add_apply, LinearMap.smul_apply,
      darbouxOneRep_casimir, zero_smul, zero_add, hx4_0]
  have hX2_0 : ρ X₂ (Finsupp.single 0 1) =
      (1 / 2 : ℂ) • (Finsupp.single 2 1 - Finsupp.single 0 1) := by
    have h2 := psiSeq_twoA_mul_X₂_eq ρ (Ψ := Finsupp.single 0 1) (k₁ := (0 : ℂ))
      (by rw [darbouxOneRep_casimir, zero_smul]) 0
    rw [zero_smul, sub_zero, zero_smul, sub_zero, psiSeq_zero, darbouxOneRep_psiSeq_eq_single,
      hx4_0] at h2
    calc ρ X₂ (Finsupp.single 0 1)
        = (1 / 2 : ℂ) • (((2 : ℂ) * 1) • ρ X₂ (Finsupp.single 0 1)) := by rw [smul_smul]; norm_num
      _ = (1 / 2 : ℂ) • (Finsupp.single 2 1 - Finsupp.single 0 1) := by rw [h2]
  have hne : ρ X₂ * ρ paperEqC1LHS ≠ ρ paperEqC1LHS * ρ X₂ := fun heq ↦ by
    have h1 := congrArg (fun T : Module.End ℂ (ℕ →₀ ℂ) ↦ T (Finsupp.single 0 1) 1) heq
    have h10 : (1 : ℕ) ≠ 0 := by decide
    have h12 : (1 : ℕ) ≠ 2 := by decide
    have hL : (ρ X₂ * ρ paperEqC1LHS) (Finsupp.single 0 1) 1 = 0 := by
      rw [mul_apply_eq_comp, hC1_0, map_smul, hX2_0, smul_smul]
      simp [Finsupp.single_eq_of_ne h12, Finsupp.single_eq_of_ne h10]
    have hR : (ρ paperEqC1LHS * ρ X₂) (Finsupp.single 0 1) 1 = 8 := by
      rw [mul_apply_eq_comp, hX2_0, map_smul, hsub, map_add, map_smul, map_pow,
        LinearMap.add_apply, LinearMap.smul_apply, darbouxOneRep_casimir, zero_smul, zero_add,
        map_sub, hx4_2, hx4_0]
      simp [Finsupp.single_eq_of_ne h10, Finsupp.single_eq_of_ne h12]
    rw [hL, hR] at h1; norm_num at h1
  refine ⟨hne, fun hmem ↦ hne ?_⟩
  have hc := congrArg ρ (Subalgebra.mem_center_iff.mp hmem X₂)
  simpa [map_mul] using hc

/-- Counterexample at `n = 2` showing line 326 of `arXiv:2302.11945v2` fails for `[X₁², X₂]`. -/
theorem erratum_line326_comm_X₁_pow_X₂ :
    comm (darbouxOneRep (1 : ℂ) 0 1 0 (by norm_num) X₁ ^ 2)
        (darbouxOneRep (1 : ℂ) 0 1 0 (by norm_num) X₂) ≠
      (2 : ℂ) • (darbouxOneRep (1 : ℂ) 0 1 0 (by norm_num) F *
          darbouxOneRep (1 : ℂ) 0 1 0 (by norm_num) X₁ ^ (2 - 1)) -
        ((2).choose 2 : ℂ) • (1 : ℂ) •
          darbouxOneRep (1 : ℂ) 0 1 0 (by norm_num) X₁ ^ (2 - 2) := by
  let ρ := darbouxOneRep (1 : ℂ) 0 1 0 two_mul_one_ne_zero
  intro heq
  change comm (ρ X₁ ^ 2) (ρ X₂) =
    (2 : ℂ) • (ρ F * ρ X₁ ^ (2 - 1)) - ((2).choose 2 : ℂ) • (1 : ℂ) • ρ X₁ ^ (2 - 2) at heq
  rw [comm_X₁_pow_X₂ (isDarbouxOneTriple_generators.map ρ) 2] at heq
  have h0 := congrArg (fun T : Module.End ℂ (ℕ →₀ ℂ) ↦ T (Finsupp.single 0 1) 0) heq
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_smul,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    one_apply_eq_self, Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same] at h0
  have heq1 : (1 : ℂ) = -1 := by
    simpa using congrArg (fun z : ℂ ↦ z - 2 * (ρ F ((ρ X₁) (Finsupp.single 0 1))) 0) h0
  norm_num at heq1

/-- Counterexample showing Corollary 3.2 (line 378) has a spurious factor `E` on `F ψ_{m+1}`. -/
theorem erratum_cor36_F_factor :
    darbouxOneRep (1 : ℂ) 0 1 0 (by norm_num) F (Finsupp.single 0 1) ≠
      (2 : ℂ) • Finsupp.single 1 1 := fun h ↦ by
  have h1 := congrArg (fun f : ℕ →₀ ℂ ↦ f 1) h
  simp only [darbouxOneRep_F_single, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_eq_same] at h1
  norm_num at h1

/-- Counterexample showing Corollary 3.2 (line 379) misprints `(m - 1)` in `X₁ ψ_{m+1}`. -/
theorem erratum_cor36_X₁_shift :
    darbouxOneRep (1 : ℂ) 0 1 0 (by norm_num) X₁ (Finsupp.single 1 1) ≠
      (((1 - 1 : ℕ) : ℂ) * 1) • Finsupp.single 0 1 + (1 : ℂ) • Finsupp.single 1 1 := fun h ↦ by
  have h0 := congrArg (fun f : ℕ →₀ ℂ ↦ f 0) h
  simp only [darbouxOneRep_X₁_single, Nat.cast_one, mul_one, Nat.sub_self, one_smul, zero_add,
    Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show (0 : ℕ) ≠ 1 by decide)] at h0
  norm_num at h0

/-- Counterexample showing Corollary 3.2 (line 382) misprints the Casimir eigenvalue. -/
theorem erratum_cor36_K₁_val :
    darbouxOneRep (1 : ℂ) 0 1 0 (by norm_num) casimir (Finsupp.single 0 1) ≠
      (-2 * ((1 : ℂ) ^ 2 + (0 : ℂ) * 1)) • Finsupp.single 0 1 := fun h ↦ by
  have h0 := congrArg (fun f : ℕ →₀ ℂ ↦ f 0) h
  simp only [darbouxOneRep_casimir, zero_smul, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same] at h0
  norm_num at h0

end Errata

end Papers.arxiv_2302_11945.DarbouxOne
