module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Marquette, Junze Zhang, Yao-Zhong
   Zhang, "Infinite dimensional representations of cubic and quintic algebras and special
   functions", arXiv:2302.11945 (v1), https://arxiv.org/abs/2302.11945, DOI:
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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Cubic Symmetry Algebra of the 2D Darboux Space $D_{\mathrm{III}}$ (`arXiv:2302.11945`)

Formalizes the abstract cubic symmetry algebra of Section 3.3 (2D Darboux space
$D_{\mathrm{III}}$, lines 576–676) of Marquette–Zhang–Zhang (`arXiv:2302.11945v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `IsDarbouxThreeTriple`, `DarbouxThreeAlgebra`, `DarbouxThreeAlgebra.casimir`, and
  `DarbouxThreeAlgebra.casimir_mem_center`: universal algebra over `[CommRing k]` with central
  parameter `B : k` (`B = β * E`), Casimir $K_3 = F^2 + X_2^2 - B X_1^2$, and `casimirParamVal`
  (noting line 592 misprints $c_3^2/16$ for $c_3^2/4$).
* `adIter_x₂_even`, `adIter_x₂_odd`, `adIter_f_x₁_even`, `adIter_f_x₁_odd`, `adIter_f_x₂_even`,
  `adIter_f_x₂_odd`, `comm_x₁_x₂_pow`, `comm_x₁_f_pow`, `comm_x₂_f_pow`, and `x₁_mul_x₂_pow`.
* `hVec`, `hVec_F`, `hVec_X₁`, `hVec_X₂`, `hVec_casimir`, and `submodule_hVec_invariant`:
  repaired Proposition 3.5 for any module representation `ρ` and `X₁`-eigenvector `Ψ`.
* `darbouxThreeRep`, `darbouxThreeRep_X₁_base`, `darbouxThreeRep_casimir`,
  `darbouxThreeRep_single_nat_mem_hVec`, `darbouxThreeRep_hVec_span_eq_top`: concrete
  infinite-dimensional representation on `ℤ →₀ ℂ`.
* Section `Errata`: counterexamples in `darbouxThreeRep` and `casimirParamVal` for lines 592, 612,
  619–624, 633–638, 639, and 653–664 (`\eqref{eq:ea}`–`\eqref{eq:ec}`).
-/

public section

namespace Papers.arxiv_2302_11945.DarbouxThree

open Finset

/-- Generator evaluation map `Fin 3 → A_alg` sending `0 ↦ x₁`, `1 ↦ x₂`, `2 ↦ f`. -/
@[expose] def tripleFn {A_alg : Type*} (x₁ x₂ f : A_alg) : Fin 3 → A_alg
  | 0 => x₁
  | 1 => x₂
  | 2 => f

@[simp] theorem tripleFn_zero {A_alg : Type*} (x₁ x₂ f : A_alg) :
    tripleFn x₁ x₂ f 0 = x₁ := rfl

@[simp] theorem tripleFn_one {A_alg : Type*} (x₁ x₂ f : A_alg) :
    tripleFn x₁ x₂ f 1 = x₂ := rfl

@[simp] theorem tripleFn_two {A_alg : Type*} (x₁ x₂ f : A_alg) :
    tripleFn x₁ x₂ f 2 = f := rfl

section UniversalAlgebra

/-- Repaired physical Casimir value
$K_3 = \alpha^2 E^2 + (c_3 \alpha - \beta / 4) E + c_3^2 / 4$ (line 592 of `arXiv:2302.11945v1`
misprints $c_3^2 / 16$ instead of $c_3^2 / 4$). -/
@[expose] def casimirParamVal {k : Type*} [Field k] (α β c₃ E : k) : k :=
  α ^ 2 * E ^ 2 + (c₃ * α - β / 4) * E + c₃ ^ 2 / 4

/-- Definitional equality for `casimirParamVal`. -/
theorem casimirParamVal_def {k : Type*} [Field k] (α β c₃ E : k) :
    casimirParamVal α β c₃ E = α ^ 2 * E ^ 2 + (c₃ * α - β / 4) * E + c₃ ^ 2 / 4 := rfl

/-- A triple `(x₁, x₂, f)` in an associative `k`-algebra satisfies the $D_{\mathrm{III}}$
relations `\eqref{eq:c}` with parameter `B : k` if `[x₁, x₂] = f`, `[x₁, f] = -x₂`, and
`[x₂, f] = -(B • x₁)`. -/
@[expose] def IsDarbouxThreeTriple {k A_alg : Type*} [CommRing k] [Ring A_alg] [Algebra k A_alg]
    (B : k) (x₁ x₂ f : A_alg) : Prop :=
  x₁ * x₂ - x₂ * x₁ = f ∧ x₁ * f - f * x₁ = -x₂ ∧ x₂ * f - f * x₂ = -(B • x₁)

/-- Definitional equality for `IsDarbouxThreeTriple`. -/
theorem isDarbouxThreeTriple_def {k A_alg : Type*} [CommRing k] [Ring A_alg] [Algebra k A_alg]
    (B : k) (x₁ x₂ f : A_alg) :
    IsDarbouxThreeTriple B x₁ x₂ f =
      (x₁ * x₂ - x₂ * x₁ = f ∧ x₁ * f - f * x₁ = -x₂ ∧ x₂ * f - f * x₂ = -(B • x₁)) := rfl

/-- Characterization of `IsDarbouxThreeTriple` by its three commutator identities. -/
@[simp, grind =]
theorem isDarbouxThreeTriple_iff {k A_alg : Type*} [CommRing k] [Ring A_alg] [Algebra k A_alg]
    {B : k} {x₁ x₂ f : A_alg} :
    IsDarbouxThreeTriple B x₁ x₂ f ↔
      x₁ * x₂ - x₂ * x₁ = f ∧ x₁ * f - f * x₁ = -x₂ ∧ x₂ * f - f * x₂ = -(B • x₁) := Iff.rfl

/-- Any `k`-algebra homomorphism preserves `IsDarbouxThreeTriple`. -/
theorem IsDarbouxThreeTriple.map {k A_alg B_alg : Type*} [CommRing k] [Ring A_alg]
    [Algebra k A_alg] [Ring B_alg] [Algebra k B_alg] (φ : A_alg →ₐ[k] B_alg)
    {B : k} {x₁ x₂ f : A_alg} (h : IsDarbouxThreeTriple B x₁ x₂ f) :
    IsDarbouxThreeTriple B (φ x₁) (φ x₂) (φ f) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [map_sub, map_mul] using congrArg φ h.1
  · simpa only [map_sub, map_mul, map_neg] using congrArg φ h.2.1
  · simpa only [map_sub, map_mul, map_neg, map_smul] using congrArg φ h.2.2

namespace DarbouxThreeAlgebra

/-- Generating relations on `FreeAlgebra k (Fin 3)` defining `DarbouxThreeAlgebra k B`. -/
inductive Rel (k : Type*) [CommRing k] (B : k) :
    FreeAlgebra k (Fin 3) → FreeAlgebra k (Fin 3) → Prop
  /-- First commutator relation `[X₁, X₂] = F`. -/
  | x₁_x₂ : Rel k B
      (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1 - FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0)
      (FreeAlgebra.ι k 2)
  /-- Second commutator relation `[X₁, F] = -X₂`. -/
  | x₁_f : Rel k B
      (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 2 - FreeAlgebra.ι k 2 * FreeAlgebra.ι k 0)
      (-FreeAlgebra.ι k 1)
  /-- Third commutator relation `[X₂, F] = -(B • X₁)`. -/
  | x₂_f : Rel k B
      (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 2 - FreeAlgebra.ι k 2 * FreeAlgebra.ι k 1)
      (-(B • FreeAlgebra.ι k 0))

end DarbouxThreeAlgebra

/-- The universal symmetry algebra of the 2D Darboux space $D_{\mathrm{III}}$ (`\eqref{eq:c}`)
over `[CommRing k]` with parameter `B : k` (`B = β * E`). -/
abbrev DarbouxThreeAlgebra (k : Type*) [CommRing k] (B : k) : Type _ :=
  RingQuot (DarbouxThreeAlgebra.Rel k B)

namespace DarbouxThreeAlgebra

section Presentation

variable {k : Type*} [CommRing k] {B : k}

/-- First canonical generator $X_1$ in `DarbouxThreeAlgebra k B`. -/
@[expose] def X₁ : DarbouxThreeAlgebra k B :=
  RingQuot.mkAlgHom k (Rel k B) (FreeAlgebra.ι k 0)

theorem X₁_def :
    (X₁ : DarbouxThreeAlgebra k B) = RingQuot.mkAlgHom k (Rel k B) (FreeAlgebra.ι k 0) := rfl

/-- Second canonical generator $X_2$ in `DarbouxThreeAlgebra k B`. -/
@[expose] def X₂ : DarbouxThreeAlgebra k B :=
  RingQuot.mkAlgHom k (Rel k B) (FreeAlgebra.ι k 1)

theorem X₂_def :
    (X₂ : DarbouxThreeAlgebra k B) = RingQuot.mkAlgHom k (Rel k B) (FreeAlgebra.ι k 1) := rfl

/-- Third canonical generator $F = [X_1, X_2]$ in `DarbouxThreeAlgebra k B`. -/
@[expose] def F : DarbouxThreeAlgebra k B :=
  RingQuot.mkAlgHom k (Rel k B) (FreeAlgebra.ι k 2)

theorem F_def :
    (F : DarbouxThreeAlgebra k B) = RingQuot.mkAlgHom k (Rel k B) (FreeAlgebra.ι k 2) := rfl

/-- The canonical generators `(X₁, X₂, F)` satisfy `IsDarbouxThreeTriple B X₁ X₂ F`. -/
theorem isDarbouxThreeTriple_generators :
    IsDarbouxThreeTriple B (X₁ : DarbouxThreeAlgebra k B) X₂ F := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [X₁_def, X₂_def, F_def, map_sub, map_mul] using
      RingQuot.mkAlgHom_rel k (Rel.x₁_x₂ (k := k) (B := B))
  · simpa [X₁_def, X₂_def, F_def, map_sub, map_mul, map_neg] using
      RingQuot.mkAlgHom_rel k (Rel.x₁_f (k := k) (B := B))
  · simpa [X₁_def, X₂_def, F_def, map_sub, map_mul, map_neg, map_smul] using
      RingQuot.mkAlgHom_rel k (Rel.x₂_f (k := k) (B := B))

theorem X₁_mul_X₂_sub : (X₁ : DarbouxThreeAlgebra k B) * X₂ - X₂ * X₁ = F :=
  isDarbouxThreeTriple_generators.1

theorem X₁_mul_F_sub : (X₁ : DarbouxThreeAlgebra k B) * F - F * X₁ = -X₂ :=
  isDarbouxThreeTriple_generators.2.1

theorem X₂_mul_F_sub : (X₂ : DarbouxThreeAlgebra k B) * F - F * X₂ = -(B • X₁) :=
  isDarbouxThreeTriple_generators.2.2

lemma lift_freeAlgebra_rel {A_alg : Type*} [Ring A_alg] [Algebra k A_alg]
    {x₁ x₂ f : A_alg} (h : IsDarbouxThreeTriple B x₁ x₂ f) {u v : FreeAlgebra k (Fin 3)}
    (hrel : Rel k B u v) :
    FreeAlgebra.lift k (tripleFn x₁ x₂ f) u = FreeAlgebra.lift k (tripleFn x₁ x₂ f) v := by
  cases hrel with
  | x₁_x₂ => simp [h.1]
  | x₁_f => simp [h.2.1]
  | x₂_f => simp [h.2.2]

private lemma lift_mk_iota {A_alg : Type*} [Ring A_alg] [Algebra k A_alg]
    {x₁ x₂ f : A_alg} (h : IsDarbouxThreeTriple B x₁ x₂ f) (i : Fin 3) :
    RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (tripleFn x₁ x₂ f),
        fun _ _ r ↦ lift_freeAlgebra_rel h r⟩
      (RingQuot.mkAlgHom k (Rel k B) (FreeAlgebra.ι k i)) = tripleFn x₁ x₂ f i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k B)
    (FreeAlgebra.lift k (tripleFn x₁ x₂ f))
    (fun _ _ r ↦ lift_freeAlgebra_rel h r) (FreeAlgebra.ι k i)).trans (by simp)

/-- Universal property of `DarbouxThreeAlgebra k B`. -/
@[expose] def lift {A_alg : Type*} [Ring A_alg] [Algebra k A_alg] :
    {p : A_alg × A_alg × A_alg // IsDarbouxThreeTriple B p.1 p.2.1 p.2.2} ≃
      (DarbouxThreeAlgebra k B →ₐ[k] A_alg) where
  toFun p := RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (tripleFn p.1.1 p.1.2.1 p.1.2.2),
    fun _ _ hrel ↦ lift_freeAlgebra_rel p.2 hrel⟩
  invFun φ := ⟨(φ X₁, φ X₂, φ F), isDarbouxThreeTriple_generators.map φ⟩
  left_inv p := by ext <;> exact lift_mk_iota p.2 _
  right_inv φ := by
    let φ' : RingQuot (Rel k B) →ₐ[k] A_alg := φ
    change RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (tripleFn (φ X₁) (φ X₂) (φ F)),
      fun _ _ hrel ↦ lift_freeAlgebra_rel (isDarbouxThreeTriple_generators.map φ) hrel⟩ = φ'
    apply RingQuot.ringQuot_ext' k; apply FreeAlgebra.hom_ext; ext i
    fin_cases i <;> exact (lift_mk_iota (isDarbouxThreeTriple_generators.map φ) _).trans rfl

@[simp, grind =] theorem lift_X₁ {A_alg : Type*} [Ring A_alg] [Algebra k A_alg]
    (p : {p : A_alg × A_alg × A_alg // IsDarbouxThreeTriple B p.1 p.2.1 p.2.2}) :
    lift p X₁ = p.1.1 := lift_mk_iota p.2 0

@[simp, grind =] theorem lift_X₂ {A_alg : Type*} [Ring A_alg] [Algebra k A_alg]
    (p : {p : A_alg × A_alg × A_alg // IsDarbouxThreeTriple B p.1 p.2.1 p.2.2}) :
    lift p X₂ = p.1.2.1 := lift_mk_iota p.2 1

@[simp, grind =] theorem lift_F {A_alg : Type*} [Ring A_alg] [Algebra k A_alg]
    (p : {p : A_alg × A_alg × A_alg // IsDarbouxThreeTriple B p.1 p.2.1 p.2.2}) :
    lift p F = p.1.2.2 := lift_mk_iota p.2 2

@[simp, grind =] theorem lift_symm_apply {A_alg : Type*} [Ring A_alg] [Algebra k A_alg]
    (φ : DarbouxThreeAlgebra k B →ₐ[k] A_alg) :
    (lift.symm φ : A_alg × A_alg × A_alg) = (φ X₁, φ X₂, φ F) := rfl

/-- Two `k`-algebra homomorphisms out of `DarbouxThreeAlgebra k B` agree iff they agree on
`X₁`, `X₂`, and `F`. -/
@[ext (iff := false)]
theorem algHom_ext {A_alg : Type*} [Ring A_alg] [Algebra k A_alg]
    {φ ψ : DarbouxThreeAlgebra k B →ₐ[k] A_alg}
    (h₁ : φ X₁ = ψ X₁) (h₂ : φ X₂ = ψ X₂) (hF : φ F = ψ F) : φ = ψ :=
  lift.symm.injective (by ext <;> assumption)

/-- Structural induction principle for `DarbouxThreeAlgebra k B`. -/
theorem induction_on {motive : DarbouxThreeAlgebra k B → Prop} (w : DarbouxThreeAlgebra k B)
    (halg : ∀ r : k, motive (algebraMap k (DarbouxThreeAlgebra k B) r))
    (hX₁ : motive X₁) (hX₂ : motive X₂) (hF : motive F)
    (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (hmul : ∀ a b, motive a → motive b → motive (a * b)) : motive w := by
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel k B) w
  induction u with
  | grade0 r => rw [AlgHom.commutes]; exact halg r
  | grade1 i => fin_cases i <;> assumption
  | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb

/-- Any element commuting with `X₁`, `X₂`, and `F` lies in the center. -/
theorem mem_center_of_commute_generators {z : DarbouxThreeAlgebra k B}
    (h₁ : X₁ * z = z * X₁) (h₂ : X₂ * z = z * X₂) (hF : F * z = z * F) :
    z ∈ Subalgebra.center k (DarbouxThreeAlgebra k B) := by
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

variable {k : Type*} [CommRing k] {B : k}

/-- Central Casimir element $K_3 = F^2 + X_2^2 - B X_1^2$ of `DarbouxThreeAlgebra k B`. -/
@[expose] def casimir : DarbouxThreeAlgebra k B := F ^ 2 + X₂ ^ 2 - B • X₁ ^ 2

theorem casimir_def :
    (casimir : DarbouxThreeAlgebra k B) = F ^ 2 + X₂ ^ 2 - B • X₁ ^ 2 := rfl

private lemma comm_sq (a b : DarbouxThreeAlgebra k B) :
    comm a (b ^ 2) = comm a b * b + b * comm a b := by
  rw [comm_def, comm_def, sq]; noncomm_ring

private lemma X₁_mul_casimir : (X₁ : DarbouxThreeAlgebra k B) * casimir = casimir * X₁ := by
  have hF : comm (X₁ : DarbouxThreeAlgebra k B) F = -X₂ := by rw [comm_def, X₁_mul_F_sub]
  have hX₂ : comm (X₁ : DarbouxThreeAlgebra k B) X₂ = F := by rw [comm_def, X₁_mul_X₂_sub]
  have hX₁ : comm (X₁ : DarbouxThreeAlgebra k B) X₁ = 0 := by rw [comm_def, sub_self]
  rw [← sub_eq_zero, ← comm_def, casimir_def]
  simp only [comm_sub_right, comm_add_right, comm_smul_right, comm_sq, hF, hX₂, hX₁,
    zero_mul, mul_zero, add_zero, smul_zero, sub_zero]
  noncomm_ring

private lemma X₂_mul_casimir : (X₂ : DarbouxThreeAlgebra k B) * casimir = casimir * X₂ := by
  have hF : comm (X₂ : DarbouxThreeAlgebra k B) F = -(B • X₁) := by rw [comm_def, X₂_mul_F_sub]
  have hX₁ : comm (X₂ : DarbouxThreeAlgebra k B) X₁ = -F := by
    rw [comm_antisymm, comm_def, X₁_mul_X₂_sub]
  have hX₂ : comm (X₂ : DarbouxThreeAlgebra k B) X₂ = 0 := by rw [comm_def, sub_self]
  rw [← sub_eq_zero, ← comm_def, casimir_def]
  simp only [comm_sub_right, comm_add_right, comm_smul_right, comm_sq, hF, hX₁, hX₂,
    zero_mul, mul_zero, add_zero, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_neg,
    smul_add]
  abel

private lemma F_mul_casimir : (F : DarbouxThreeAlgebra k B) * casimir = casimir * F := by
  have hF : comm (F : DarbouxThreeAlgebra k B) F = 0 := by rw [comm_def, sub_self]
  have hX₂ : comm (F : DarbouxThreeAlgebra k B) X₂ = B • X₁ := by
    rw [comm_antisymm, comm_def, X₂_mul_F_sub, neg_neg]
  have hX₁ : comm (F : DarbouxThreeAlgebra k B) X₁ = X₂ := by
    rw [comm_antisymm, comm_def, X₁_mul_F_sub, neg_neg]
  rw [← sub_eq_zero, ← comm_def, casimir_def]
  simp only [comm_sub_right, comm_add_right, comm_smul_right, comm_sq, hF, hX₂, hX₁,
    zero_mul, mul_zero, zero_add, smul_mul_assoc, mul_smul_comm, smul_add]
  abel

/-- Over any commutative ring `k`, `DarbouxThreeAlgebra.casimir` lies in the center of
`DarbouxThreeAlgebra k B`. -/
theorem casimir_mem_center :
    (casimir : DarbouxThreeAlgebra k B) ∈ Subalgebra.center k (DarbouxThreeAlgebra k B) :=
  mem_center_of_commute_generators X₁_mul_casimir X₂_mul_casimir F_mul_casimir

end Casimir

end DarbouxThreeAlgebra

end UniversalAlgebra

section PowerCommutators

/-- Integer coefficients `a_m` appearing in the normal-ordered expansion of `X₁ * X₂^n`
(exponential generating function `sech(t) + tanh(t)`): `a_0 = a_1 = 1`, and for `m ≥ 2`,
`a_m = - ∑_{k < m, k odd} C(m - 1, k) a_k a_{m - 1 - k}`. -/
@[expose] def tanhSechSeq : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | m + 2 => -∑ k : Fin (m + 2),
      if (k : ℕ) % 2 = 1 then
        ((m + 1).choose k : ℤ) * tanhSechSeq k * tanhSechSeq (m + 1 - k)
      else 0

@[simp] theorem tanhSechSeq_zero : tanhSechSeq 0 = 1 := by simp [tanhSechSeq]
@[simp] theorem tanhSechSeq_one : tanhSechSeq 1 = 1 := by simp [tanhSechSeq]

theorem tanhSechSeq_add_two (m : ℕ) :
    tanhSechSeq (m + 2) =
      -∑ k ∈ Finset.range (m + 2),
        if k % 2 = 1 then ((m + 1).choose k : ℤ) * tanhSechSeq k * tanhSechSeq (m + 1 - k)
        else 0 := by
  rw [tanhSechSeq, Finset.sum_range]

variable {k A_alg : Type*} [CommRing k] [Ring A_alg] [Algebra k A_alg]

private lemma adIter_cycle {a b₁ b₂ : A_alg} {c₁ c₂ : k}
    (h₁ : comm a b₁ = c₁ • b₂) (h₂ : comm a b₂ = c₂ • b₁) (p : ℕ) :
    adIter a (2 * p) b₁ = (c₁ * c₂) ^ p • b₁ ∧
      adIter a (2 * p + 1) b₁ = ((c₁ * c₂) ^ p * c₁) • b₂ := by
  have hev : ∀ q, adIter a (2 * q) b₁ = (c₁ * c₂) ^ q • b₁ := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, adIter_succ, adIter_succ, ih,
        comm_smul_right, h₁, comm_smul_right, comm_smul_right, h₂, smul_smul, smul_smul,
        pow_succ, mul_assoc]
  exact ⟨hev p, by rw [adIter_succ, hev p, comm_smul_right, h₁, smul_smul]⟩

/-- Even iterated adjoint bracket `ad_{x₂}^{2p}(x₁) = B^p • x₁` (repairing `\eqref{eq:ea}`). -/
theorem adIter_x₂_even {B : k} {x₁ x₂ f : A_alg} (h : IsDarbouxThreeTriple B x₁ x₂ f) (p : ℕ) :
    adIter x₂ (2 * p) x₁ = B ^ p • x₁ := by
  have h₁ : comm x₂ x₁ = (1 : k) • (-f) := by rw [one_smul, comm_antisymm, comm_def, h.1]
  have h₂ : comm x₂ (-f) = B • x₁ := by rw [comm_neg_right, comm_def, h.2.2, neg_neg]
  simpa using (adIter_cycle h₁ h₂ p).1

/-- Odd iterated adjoint bracket `ad_{x₂}^{2p+1}(x₁) = -(B^p • f)` (repairing `\eqref{eq:ea}`). -/
theorem adIter_x₂_odd {B : k} {x₁ x₂ f : A_alg} (h : IsDarbouxThreeTriple B x₁ x₂ f) (p : ℕ) :
    adIter x₂ (2 * p + 1) x₁ = -(B ^ p • f) := by
  have h₁ : comm x₂ x₁ = (1 : k) • (-f) := by rw [one_smul, comm_antisymm, comm_def, h.1]
  have h₂ : comm x₂ (-f) = B • x₁ := by rw [comm_neg_right, comm_def, h.2.2, neg_neg]
  simpa [smul_neg] using (adIter_cycle h₁ h₂ p).2

/-- Even iterated adjoint bracket `ad_f^{2p}(x₁) = B^p • x₁` (repairing `\eqref{eq:eb}`). -/
theorem adIter_f_x₁_even {B : k} {x₁ x₂ f : A_alg} (h : IsDarbouxThreeTriple B x₁ x₂ f) (p : ℕ) :
    adIter f (2 * p) x₁ = B ^ p • x₁ := by
  have h₁ : comm f x₁ = (1 : k) • x₂ := by rw [one_smul, comm_antisymm, comm_def, h.2.1, neg_neg]
  have h₂ : comm f x₂ = B • x₁ := by rw [comm_antisymm, comm_def, h.2.2, neg_neg]
  simpa using (adIter_cycle h₁ h₂ p).1

/-- Odd iterated adjoint bracket `ad_f^{2p+1}(x₁) = B^p • x₂` (repairing `\eqref{eq:eb}`). -/
theorem adIter_f_x₁_odd {B : k} {x₁ x₂ f : A_alg} (h : IsDarbouxThreeTriple B x₁ x₂ f) (p : ℕ) :
    adIter f (2 * p + 1) x₁ = B ^ p • x₂ := by
  have h₁ : comm f x₁ = (1 : k) • x₂ := by rw [one_smul, comm_antisymm, comm_def, h.2.1, neg_neg]
  have h₂ : comm f x₂ = B • x₁ := by rw [comm_antisymm, comm_def, h.2.2, neg_neg]
  simpa using (adIter_cycle h₁ h₂ p).2

/-- Even iterated adjoint bracket `ad_f^{2p}(x₂) = B^p • x₂` (repairing `\eqref{eq:ec}`). -/
theorem adIter_f_x₂_even {B : k} {x₁ x₂ f : A_alg} (h : IsDarbouxThreeTriple B x₁ x₂ f) (p : ℕ) :
    adIter f (2 * p) x₂ = B ^ p • x₂ := by
  have h₁ : comm f x₂ = B • x₁ := by rw [comm_antisymm, comm_def, h.2.2, neg_neg]
  have h₂ : comm f x₁ = (1 : k) • x₂ := by rw [one_smul, comm_antisymm, comm_def, h.2.1, neg_neg]
  simpa using (adIter_cycle h₁ h₂ p).1

/-- Odd iterated adjoint bracket `ad_f^{2p+1}(x₂) = B^{p+1} • x₁` (repairing `\eqref{eq:ec}`). -/
theorem adIter_f_x₂_odd {B : k} {x₁ x₂ f : A_alg} (h : IsDarbouxThreeTriple B x₁ x₂ f) (p : ℕ) :
    adIter f (2 * p + 1) x₂ = B ^ (p + 1) • x₁ := by
  have h₁ : comm f x₂ = B • x₁ := by rw [comm_antisymm, comm_def, h.2.2, neg_neg]
  have h₂ : comm f x₁ = (1 : k) • x₂ := by rw [one_smul, comm_antisymm, comm_def, h.2.1, neg_neg]
  simpa [pow_succ] using (adIter_cycle h₁ h₂ p).2

private lemma comm_right_pow_eq_sum (a b : A_alg) (n : ℕ) :
    comm b (a ^ n) =
      ∑ l ∈ Finset.range n,
        ((-1 : ℤ) ^ (n - l) * (n.choose l : ℤ)) • (a ^ l * adIter a (n - l) b) := by
  rw [comm_antisymm, comm_pow_left_eq_sum_range_left, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' (Finset.mem_range.mp hl)
  rw [← neg_zsmul, ← neg_mul, show n - l = t + 1 by omega, Nat.add_sub_cancel, pow_succ]
  congr 1; ring

private lemma comm_pow_of_ad_period {a b e₀ e₁ : A_alg} {B : k}
    (he : ∀ p, adIter a (2 * p) b = B ^ p • e₀)
    (ho : ∀ p, adIter a (2 * p + 1) b = B ^ p • e₁) (n : ℕ) :
    comm b (a ^ n) =
      ∑ l ∈ Finset.range n,
        if (n - l) % 2 = 0 then ((n.choose l : k) * B ^ ((n - l) / 2)) • (a ^ l * e₀)
        else -(((n.choose l : k) * B ^ ((n - l) / 2)) • (a ^ l * e₁)) := by
  rw [comm_right_pow_eq_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs with hmod
  · rw [show n - l = 2 * ((n - l) / 2) by omega, he, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num,
      one_pow, one_mul, natCast_zsmul, ← Nat.cast_smul_eq_nsmul k, mul_smul_comm, smul_smul,
      show 2 * ((n - l) / 2) / 2 = (n - l) / 2 by omega]
  · rw [show n - l = 2 * ((n - l) / 2) + 1 by omega, ho, pow_succ, pow_mul,
      show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, one_mul, neg_one_mul, neg_zsmul, natCast_zsmul,
      ← Nat.cast_smul_eq_nsmul k, mul_smul_comm, smul_smul,
      show (2 * ((n - l) / 2) + 1) / 2 = (n - l) / 2 by omega]

/-- Repaired binomial power commutator `[x₁, x₂ ^ n]` via `comm_pow_left_eq_sum_range_left`. -/
theorem comm_x₁_x₂_pow {B : k} {x₁ x₂ f : A_alg} (h : IsDarbouxThreeTriple B x₁ x₂ f) (n : ℕ) :
    comm x₁ (x₂ ^ n) =
      ∑ l ∈ Finset.range n,
        ((n.choose l : k) * B ^ ((n - l) / 2)) •
          (if (n - l) % 2 = 0 then x₂ ^ l * x₁ else x₂ ^ l * f) := by
  rw [comm_pow_of_ad_period (adIter_x₂_even h) (fun p ↦ by rw [adIter_x₂_odd h, smul_neg]) n]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs <;> simp [mul_neg, smul_neg]

/-- Repaired binomial power commutator `[x₁, f ^ n]` via `comm_pow_left_eq_sum_range_left`. -/
theorem comm_x₁_f_pow {B : k} {x₁ x₂ f : A_alg} (h : IsDarbouxThreeTriple B x₁ x₂ f) (n : ℕ) :
    comm x₁ (f ^ n) =
      ∑ l ∈ Finset.range n,
        if (n - l) % 2 = 0 then
          ((n.choose l : k) * B ^ ((n - l) / 2)) • (f ^ l * x₁)
        else
          -(((n.choose l : k) * B ^ ((n - l) / 2)) • (f ^ l * x₂)) :=
  comm_pow_of_ad_period (adIter_f_x₁_even h) (adIter_f_x₁_odd h) n

/-- Repaired binomial power commutator `[x₂, f ^ n]` via `comm_pow_left_eq_sum_range_left`. -/
theorem comm_x₂_f_pow {B : k} {x₁ x₂ f : A_alg} (h : IsDarbouxThreeTriple B x₁ x₂ f) (n : ℕ) :
    comm x₂ (f ^ n) =
      ∑ l ∈ Finset.range n,
        if (n - l) % 2 = 0 then
          ((n.choose l : k) * B ^ ((n - l) / 2)) • (f ^ l * x₂)
        else
          -(((n.choose l : k) * B ^ ((n - l) / 2 + 1)) • (f ^ l * x₁)) := by
  rw [comm_pow_of_ad_period (e₁ := B • x₁) (adIter_f_x₂_even h)
    (fun p ↦ by rw [adIter_f_x₂_odd h, pow_succ, smul_smul]) n]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs with hmod
  · rfl
  · simp only [mul_smul_comm, smul_smul, mul_assoc, ← pow_succ]

private lemma sum_odd_double_reidx (B : k) (g : ℕ → A_alg) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (if j % 2 = 1 then
      ∑ r ∈ Finset.range (n - j + 1), ((n.choose j * (n - j).choose r : k) *
        (tanhSechSeq j * tanhSechSeq r : k) * B ^ (j / 2 + 1 + r / 2)) • g (j + 1 + r)
      else 0) =
      ∑ m ∈ Finset.range (n + 2),
        ((n.choose (m - 1) : k) *
          ((∑ j ∈ Finset.range m, if j % 2 = 1 then
            ((m - 1).choose j : ℤ) * tanhSechSeq j * tanhSechSeq (m - 1 - j)
            else 0 : ℤ) : k) * B ^ (m / 2)) • g m := by
  let F : ℕ → ℕ → A_alg := fun j r ↦
    if j % 2 = 1 then ((n.choose j * (n - j).choose r : k) *
      (tanhSechSeq j * tanhSechSeq r : k) * B ^ (j / 2 + 1 + r / 2)) • g (j + 1 + r) else 0
  have h1 : ∀ j, (if j % 2 = 1 then ∑ r ∈ Finset.range (n - j + 1), ((n.choose j *
      (n - j).choose r : k) * (tanhSechSeq j * tanhSechSeq r : k) *
      B ^ (j / 2 + 1 + r / 2)) • g (j + 1 + r) else 0) =
      ∑ r ∈ Finset.range (n - j + 1), F j r := fun j ↦ by dsimp [F]; split_ifs <;> simp
  simp_rw [h1]
  have hsig : (∑ j ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - j + 1), F j r) =
      ∑ x ∈ (Finset.range (n + 1)).sigma (fun j ↦ Finset.range (n - j + 1)), F x.1 x.2 :=
    Finset.sum_sigma' _ _ _
  have hbij : (∑ x ∈ (Finset.range (n + 1)).sigma (fun j ↦ Finset.range (n - j + 1)), F x.1 x.2) =
      ∑ y ∈ (Finset.range (n + 2)).sigma (fun m ↦ Finset.range m), F y.2 (y.1 - 1 - y.2) := by
    refine Finset.sum_nbij' (fun x ↦ ⟨x.1 + 1 + x.2, x.1⟩) (fun y ↦ ⟨y.2, y.1 - 1 - y.2⟩)
      ?_ ?_ ?_ ?_ (fun x _ ↦ ?_)
    · rintro ⟨j, r⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega
    · rintro ⟨m, j⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega
    · rintro ⟨j, r⟩ _; dsimp only; rw [show j + 1 + r - 1 - j = r by omega]
    · rintro ⟨m, j⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h
      dsimp only; rw [show j + 1 + (m - 1 - j) = m by omega]
    · dsimp only; rw [show x.1 + 1 + x.2 - 1 - x.1 = x.2 by omega]
  rw [hsig, hbij, ← Finset.sum_sigma' (Finset.range (n + 2)) (fun m ↦ Finset.range m)
    (fun m j ↦ F j (m - 1 - j))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hterm : ∑ j ∈ Finset.range m, F j (m - 1 - j) =
      ∑ j ∈ Finset.range m, ((if j % 2 = 1 then ((m - 1).choose j : ℤ) * tanhSechSeq j *
        tanhSechSeq (m - 1 - j) else 0 : ℤ) : k) •
          (((n.choose (m - 1) : k) * B ^ (m / 2)) • g m) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    dsimp [F]; split_ifs with hj1
    · have hch : n.choose j * (n - j).choose (m - 1 - j) =
          n.choose (m - 1) * (m - 1).choose j :=
        (Nat.choose_mul (n := n) (k := m - 1) (s := j) (by omega)).symm
      rw [show j + 1 + (m - 1 - j) = m by omega,
        show j / 2 + 1 + (m - 1 - j) / 2 = m / 2 by omega, smul_smul]
      congr 1; rw [← Nat.cast_mul, hch]; push_cast; ring
    · rw [Int.cast_zero, zero_smul]
  rw [hterm, ← Finset.sum_smul, smul_smul]; congr 1; push_cast; ring

/-- Normal-ordered expansion of `x₁ * x₂ ^ n` placing all `f` factors on the left and all `x₁`
factors on the right. -/
theorem x₁_mul_x₂_pow {B : k} {x₁ x₂ f : A_alg} (h : IsDarbouxThreeTriple B x₁ x₂ f) (n : ℕ) :
    x₁ * x₂ ^ n =
      ∑ j ∈ Finset.range (n + 1),
        ((n.choose j : k) * (tanhSechSeq j : k) * B ^ (j / 2)) •
          (if j % 2 = 0 then x₂ ^ (n - j) * x₁ else f * x₂ ^ (n - j)) := by
  let mainTerm : ℕ → ℕ → A_alg := fun N m ↦
    if m % 2 = 0 then x₂ ^ (N - m) * x₁ else f * x₂ ^ (N - m)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp
    · have hx1x2 : x₁ * x₂ ^ (n + 1) = x₂ * (x₁ * x₂ ^ n) + f * x₂ ^ n := by
        rw [pow_succ', ← mul_assoc, eq_add_of_sub_eq' h.1, add_mul, mul_assoc]
      have hx2f : x₂ * f = f * x₂ - B • x₁ := by
        calc x₂ * f = (x₂ * f - f * x₂) + f * x₂ := by abel
          _ = f * x₂ - B • x₁ := by rw [h.2.2]; abel
      have hsub_term : ∀ j ∈ Finset.range (n + 1),
          x₂ * (((n.choose j : k) * (tanhSechSeq j : k) * B ^ (j / 2)) • mainTerm n j) =
            ((n.choose j : k) * (tanhSechSeq j : k) * B ^ (j / 2)) • mainTerm (n + 1) j -
              (if j % 2 = 1 then ∑ r ∈ Finset.range (n - j + 1),
                  ((n.choose j * (n - j).choose r : k) *
                    (tanhSechSeq j * tanhSechSeq r : k) * B ^ (j / 2 + 1 + r / 2)) •
                      mainTerm (n + 1) (j + 1 + r)
              else 0) := by
        intro j hj
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hmod : j % 2 = 0
        · have hj1 : ¬ j % 2 = 1 := by omega
          simp only [hj1, ↓reduceIte, sub_zero, mul_smul_comm]
          congr 1; dsimp only [mainTerm]
          simp only [hmod, ↓reduceIte, ← mul_assoc, ← pow_succ', Nat.sub_add_comm hjn]
        · have hj1 : j % 2 = 1 := by omega
          simp only [hj1, ↓reduceIte]
          have hpow : x₂ * mainTerm n j = f * x₂ ^ (n + 1 - j) - B • (x₁ * x₂ ^ (n - j)) := by
            dsimp only [mainTerm]; simp only [hmod, ↓reduceIte]
            rw [← mul_assoc, hx2f, sub_mul, mul_assoc, ← pow_succ', Nat.sub_add_comm hjn,
              smul_mul_assoc]
          have hih : x₁ * x₂ ^ (n - j) = ∑ r ∈ Finset.range (n - j + 1),
              (((n - j).choose r : k) * (tanhSechSeq r : k) * B ^ (r / 2)) •
                mainTerm (n - j) r := ih (n - j) (by omega)
          rw [mul_smul_comm, hpow, smul_sub, hih, smul_sum, smul_sum]
          congr 1
          · dsimp only [mainTerm]; simp only [hmod, ↓reduceIte]
          · refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [smul_smul, smul_smul]
            have hmain : mainTerm (n - j) r = mainTerm (n + 1) (j + 1 + r) := by
              dsimp only [mainTerm]
              simp only [show (r % 2 = 0 ↔ (j + 1 + r) % 2 = 0) by omega,
                show n - j - r = n + 1 - (j + 1 + r) by omega]
            rw [hmain]; congr 1; rw [pow_add, pow_add, pow_one]; ring
      have hfirst :
          ∑ j ∈ Finset.range (n + 1),
              ((n.choose j : k) * (tanhSechSeq j : k) * B ^ (j / 2)) • mainTerm (n + 1) j =
            ∑ j ∈ Finset.range (n + 2),
              ((n.choose j : k) * (tanhSechSeq j : k) * B ^ (j / 2)) • mainTerm (n + 1) j := by
        rw [Finset.sum_range_succ _ (n + 1), Nat.choose_succ_self, Nat.cast_zero, zero_mul,
          zero_mul, zero_smul, add_zero]
      have hf_term : f * x₂ ^ n =
          ∑ m ∈ Finset.range (n + 2),
            if m = 1 then ((1 : k) * (tanhSechSeq 1 : k) * B ^ (1 / 2)) • mainTerm (n + 1) m
            else 0 := by
        rw [Finset.sum_ite_eq' (Finset.range (n + 2)) 1
          (fun m ↦ ((1 : k) * (tanhSechSeq 1 : k) * B ^ (1 / 2)) • mainTerm (n + 1) m)]
        simp [mainTerm]
      rw [hx1x2, ih n (Nat.lt_succ_self n), Finset.mul_sum, Finset.sum_congr rfl hsub_term,
        Finset.sum_sub_distrib, sum_odd_double_reidx B (mainTerm (n + 1)) n, hfirst,
        sub_eq_add_neg, ← Finset.sum_neg_distrib, hf_term, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rcases m with _ | _ | m'
      · simp [mainTerm]
      · simp [mainTerm, Nat.choose_succ_succ, add_smul]; abel
      · have hseq : (tanhSechSeq (m' + 2) : k) =
            -((∑ j ∈ Finset.range (m' + 2), if j % 2 = 1 then
              ((m' + 1).choose j : ℤ) * tanhSechSeq j * tanhSechSeq (m' + 1 - j)
              else 0 : ℤ) : k) := by
          rw [tanhSechSeq_add_two, Int.cast_neg]
        have hm1 : ¬ m' + 2 = 1 := by omega
        simp only [hm1, ↓reduceIte, add_zero, ← neg_smul, ← add_smul]
        congr 1; rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_cancel, hseq]; ring

end PowerCommutators

section Representations

open DarbouxThreeAlgebra

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {B : k}
  (ρ : DarbouxThreeAlgebra k B →ₐ[k] Module.End k V) {Ψ : V} {s k₃ : k}

/-- Monomial sequence `hVec ρ Ψ n m = (ρ F ^ m * ρ X₂ ^ n) Ψ` (corresponding to `h_{n+1,m+1}`). -/
@[expose] def hVec (Ψ : V) (n m : ℕ) : V := (ρ F ^ m * ρ X₂ ^ n) Ψ

theorem hVec_def (Ψ : V) (n m : ℕ) : hVec ρ Ψ n m = (ρ F ^ m * ρ X₂ ^ n) Ψ := rfl

@[simp] theorem hVec_zero_zero (Ψ : V) : hVec ρ Ψ 0 0 = Ψ := by simp [hVec_def]

/-- Action of `ρ F` on `hVec ρ Ψ n m`: `ρ F (hVec ρ Ψ n m) = hVec ρ Ψ n (m + 1)`. -/
theorem hVec_F (n m : ℕ) : ρ F (hVec ρ Ψ n m) = hVec ρ Ψ n (m + 1) := by
  simp [hVec_def, pow_succ', mul_assoc, mul_apply_eq_comp]

private lemma hVec_F_pow_X₁_X₂_pow (hΨ : ρ X₁ Ψ = s • Ψ) (n l : ℕ) :
    (ρ F ^ l * ρ X₁ * ρ X₂ ^ n) Ψ =
      ∑ r ∈ Finset.range (n + 1),
        if r % 2 = 0 then
          ((n.choose r : k) * (tanhSechSeq r : k) * B ^ (r / 2) * s) • hVec ρ Ψ (n - r) l
        else
          ((n.choose r : k) * (tanhSechSeq r : k) * B ^ (r / 2)) • hVec ρ Ψ (n - r) (l + 1) := by
  have hx := x₁_mul_x₂_pow (isDarbouxThreeTriple_generators.map ρ) n
  have hmul : (ρ F ^ l * ρ X₁ * ρ X₂ ^ n) Ψ = (ρ F ^ l) ((ρ X₁ * ρ X₂ ^ n) Ψ) := by
    simp [mul_assoc, mul_apply_eq_comp]
  rw [hmul, hx, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [LinearMap.smul_apply, map_smul]
  split_ifs
  · rw [mul_apply_eq_comp, hΨ, map_smul, map_smul, smul_smul, mul_comm _ s]
    simp [hVec_def, mul_apply_eq_comp]
  · rw [mul_apply_eq_comp]
    simp [hVec_def, pow_succ, mul_assoc, mul_apply_eq_comp]

/-- Repaired explicit action of `ρ X₁` on `hVec ρ Ψ n m` when `ρ X₁ Ψ = s • Ψ`. -/
theorem hVec_X₁ (hΨ : ρ X₁ Ψ = s • Ψ) (n m : ℕ) :
    ρ X₁ (hVec ρ Ψ n m) =
      ∑ l ∈ Finset.range (m + 1),
        if (m - l) % 2 = 0 then
          ((m.choose l : k) * B ^ ((m - l) / 2)) •
            ∑ r ∈ Finset.range (n + 1),
              if r % 2 = 0 then
                ((n.choose r : k) * (tanhSechSeq r : k) * B ^ (r / 2) * s) •
                  hVec ρ Ψ (n - r) l
              else
                ((n.choose r : k) * (tanhSechSeq r : k) * B ^ (r / 2)) •
                  hVec ρ Ψ (n - r) (l + 1)
        else
          -(((m.choose l : k) * B ^ ((m - l) / 2)) • hVec ρ Ψ (n + 1) l) := by
  have hcomm := comm_x₁_f_pow (isDarbouxThreeTriple_generators.map ρ) m
  have hsplit : ρ X₁ * ρ F ^ m =
      ∑ l ∈ Finset.range (m + 1),
        if (m - l) % 2 = 0 then ((m.choose l : k) * B ^ ((m - l) / 2)) • (ρ F ^ l * ρ X₁)
        else -(((m.choose l : k) * B ^ ((m - l) / 2)) • (ρ F ^ l * ρ X₂)) := by
    rw [mul_eq_add_comm, hcomm, Finset.sum_range_succ _ m]; simp [add_comm]
  have happ : ρ X₁ (hVec ρ Ψ n m) = ((ρ X₁ * ρ F ^ m) * ρ X₂ ^ n) Ψ := by
    simp [hVec_def, mul_assoc, mul_apply_eq_comp]
  rw [happ, hsplit, Finset.sum_mul, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs
  · rw [smul_mul_assoc, LinearMap.smul_apply, hVec_F_pow_X₁_X₂_pow ρ hΨ n l]
  · rw [neg_mul, smul_mul_assoc, LinearMap.neg_apply, LinearMap.smul_apply, mul_assoc, ← pow_succ']
    rfl

/-- Repaired explicit action of `ρ X₂` on `hVec ρ Ψ n m` when `ρ X₁ Ψ = s • Ψ`. -/
theorem hVec_X₂ (hΨ : ρ X₁ Ψ = s • Ψ) (n m : ℕ) :
    ρ X₂ (hVec ρ Ψ n m) =
      ∑ l ∈ Finset.range (m + 1),
        if (m - l) % 2 = 0 then
          ((m.choose l : k) * B ^ ((m - l) / 2)) • hVec ρ Ψ (n + 1) l
        else
          -(((m.choose l : k) * B ^ ((m - l) / 2 + 1)) •
            ∑ r ∈ Finset.range (n + 1),
              if r % 2 = 0 then
                ((n.choose r : k) * (tanhSechSeq r : k) * B ^ (r / 2) * s) •
                  hVec ρ Ψ (n - r) l
              else
                ((n.choose r : k) * (tanhSechSeq r : k) * B ^ (r / 2)) •
                  hVec ρ Ψ (n - r) (l + 1)) := by
  have hcomm := comm_x₂_f_pow (isDarbouxThreeTriple_generators.map ρ) m
  have hsplit : ρ X₂ * ρ F ^ m =
      ∑ l ∈ Finset.range (m + 1),
        if (m - l) % 2 = 0 then ((m.choose l : k) * B ^ ((m - l) / 2)) • (ρ F ^ l * ρ X₂)
        else -(((m.choose l : k) * B ^ ((m - l) / 2 + 1)) • (ρ F ^ l * ρ X₁)) := by
    rw [mul_eq_add_comm, hcomm, Finset.sum_range_succ _ m]; simp [add_comm]
  have happ : ρ X₂ (hVec ρ Ψ n m) = ((ρ X₂ * ρ F ^ m) * ρ X₂ ^ n) Ψ := by
    simp [hVec_def, mul_assoc, mul_apply_eq_comp]
  rw [happ, hsplit, Finset.sum_mul, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs
  · rw [smul_mul_assoc, LinearMap.smul_apply, mul_assoc, ← pow_succ']; rfl
  · rw [neg_mul, smul_mul_assoc, LinearMap.neg_apply, LinearMap.smul_apply,
      hVec_F_pow_X₁_X₂_pow ρ hΨ n l]

/-- Action of the central Casimir `casimir` on `hVec ρ Ψ n m` when `ρ casimir Ψ = k₃ • Ψ`. -/
theorem hVec_casimir (hK : ρ casimir Ψ = k₃ • Ψ) (n m : ℕ) :
    ρ casimir (hVec ρ Ψ n m) = k₃ • hVec ρ Ψ n m := by
  have hcomm : (casimir : DarbouxThreeAlgebra k B) * (F ^ m * X₂ ^ n) =
      (F ^ m * X₂ ^ n) * casimir :=
    (Subalgebra.mem_center_iff.mp casimir_mem_center (F ^ m * X₂ ^ n)).symm
  calc ρ casimir (hVec ρ Ψ n m)
      = (ρ (casimir * (F ^ m * X₂ ^ n))) Ψ := by
        simp [hVec_def, map_mul, map_pow, mul_apply_eq_comp]
    _ = (ρ ((F ^ m * X₂ ^ n) * casimir)) Ψ := by rw [hcomm]
    _ = (ρ F ^ m * ρ X₂ ^ n) (ρ casimir Ψ) := by simp [map_mul, map_pow, mul_apply_eq_comp]
    _ = k₃ • hVec ρ Ψ n m := by rw [hK, map_smul, hVec_def]

/-- Repaired Proposition 3.5: the submodule spanned by `hVec ρ Ψ n m` is invariant under
`ρ X₁`, `ρ X₂`, `ρ F`, and hence under every `a : DarbouxThreeAlgebra k B`. -/
theorem submodule_hVec_invariant (hΨ : ρ X₁ Ψ = s • Ψ) :
    let W := Submodule.span k {w | ∃ n m : ℕ, w = hVec ρ Ψ n m}
    (∀ v ∈ W, ρ X₁ v ∈ W) ∧ (∀ v ∈ W, ρ X₂ v ∈ W) ∧ (∀ v ∈ W, ρ F v ∈ W) ∧
      (∀ a : DarbouxThreeAlgebra k B, ∀ v ∈ W, ρ a v ∈ W) := by
  intro W
  have hW : ∀ a b : ℕ, hVec ρ Ψ a b ∈ W := fun a b ↦ Submodule.subset_span ⟨a, b, rfl⟩
  have hX₁_gen : ∀ n m : ℕ, ρ X₁ (hVec ρ Ψ n m) ∈ W := fun n m ↦ by
    rw [hVec_X₁ ρ hΨ n m]; refine W.sum_mem fun l _ ↦ ?_
    split_ifs
    · refine W.smul_mem _ (W.sum_mem fun r _ ↦ ?_); split_ifs <;> exact W.smul_mem _ (hW _ _)
    · exact W.neg_mem (W.smul_mem _ (hW _ _))
  have hX₂_gen : ∀ n m : ℕ, ρ X₂ (hVec ρ Ψ n m) ∈ W := fun n m ↦ by
    rw [hVec_X₂ ρ hΨ n m]; refine W.sum_mem fun l _ ↦ ?_
    split_ifs
    · exact W.smul_mem _ (hW _ _)
    · refine W.neg_mem (W.smul_mem _ (W.sum_mem fun r _ ↦ ?_))
      split_ifs <;> exact W.smul_mem _ (hW _ _)
  have hclosed : ∀ (T : Module.End k V), (∀ n m, T (hVec ρ Ψ n m) ∈ W) → ∀ v ∈ W, T v ∈ W :=
    fun T hT v hv ↦ by
      induction hv using Submodule.span_induction with
      | mem _ h => rcases h with ⟨n, m, rfl⟩; exact hT n m
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add]; exact W.add_mem ha hb
      | smul c _ _ ha => rw [map_smul]; exact W.smul_mem c ha
  have hX₁ := hclosed (ρ X₁) hX₁_gen
  have hX₂ := hclosed (ρ X₂) hX₂_gen
  have hF := hclosed (ρ F) fun n m ↦ by rw [hVec_F]; exact hW _ _
  refine ⟨hX₁, hX₂, hF, fun a v hv ↦ ?_⟩
  induction a using induction_on generalizing v with
  | halg r => rw [AlgHom.commutes]; exact W.smul_mem r hv
  | hX₁ => exact hX₁ v hv
  | hX₂ => exact hX₂ v hv
  | hF => exact hF v hv
  | hadd a b ha hb => rw [map_add, LinearMap.add_apply]; exact W.add_mem (ha v hv) (hb v hv)
  | hmul a b ha hb => rw [map_mul, mul_apply_eq_comp]; exact ha _ (hb v hv)

end Representations

section ConcreteRep

open DarbouxThreeAlgebra

private noncomputable def jPlusEnd : Module.End ℂ (ℤ →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun n : ℤ ↦ Finsupp.single (n + 1) 1

private noncomputable def jMinusEnd (B s k₃ : ℂ) : Module.End ℂ (ℤ →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun n : ℤ ↦
    (k₃ + B * (s - Complex.I * ((n : ℂ) - 1)) * (s - Complex.I * (n : ℂ))) •
      Finsupp.single (n - 1) 1

private noncomputable def x₁End (s : ℂ) : Module.End ℂ (ℤ →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun n : ℤ ↦ (s - Complex.I * (n : ℂ)) • Finsupp.single n 1

private noncomputable def x₂End (B s k₃ : ℂ) : Module.End ℂ (ℤ →₀ ℂ) :=
  (1 / 2 : ℂ) • (jPlusEnd + jMinusEnd B s k₃)

private noncomputable def fEnd (B s k₃ : ℂ) : Module.End ℂ (ℤ →₀ ℂ) :=
  (-(Complex.I / 2)) • (jPlusEnd - jMinusEnd B s k₃)

private lemma jPlusEnd_single (n : ℤ) :
    jPlusEnd (Finsupp.single n 1) = Finsupp.single (n + 1) 1 := by simp [jPlusEnd]

private lemma jMinusEnd_single (B s k₃ : ℂ) (n : ℤ) :
    jMinusEnd B s k₃ (Finsupp.single n 1) =
      (k₃ + B * (s - Complex.I * ((n : ℂ) - 1)) * (s - Complex.I * (n : ℂ))) •
        Finsupp.single (n - 1) 1 := by simp [jMinusEnd]

private lemma x₁End_single (s : ℂ) (n : ℤ) :
    x₁End s (Finsupp.single n 1) = (s - Complex.I * (n : ℂ)) • Finsupp.single n 1 := by
  simp [x₁End]

private lemma comm_x₁End_jPlusEnd (s : ℂ) :
    x₁End s * jPlusEnd - jPlusEnd * x₁End s = -Complex.I • jPlusEnd := by
  refine Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Finsupp.lsingle_apply, mul_apply_eq_comp]
  rw [jPlusEnd_single, x₁End_single, x₁End_single, map_smul, jPlusEnd_single, ← sub_smul]
  congr 1; push_cast; ring

private lemma comm_x₁End_jMinusEnd (B s k₃ : ℂ) :
    x₁End s * jMinusEnd B s k₃ - jMinusEnd B s k₃ * x₁End s =
      Complex.I • jMinusEnd B s k₃ := by
  refine Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Finsupp.lsingle_apply, mul_apply_eq_comp]
  rw [jMinusEnd_single, map_smul, x₁End_single, x₁End_single, map_smul, jMinusEnd_single,
    smul_smul, smul_smul, ← sub_smul, smul_smul]
  congr 1; push_cast; ring

private lemma comm_jPlusEnd_jMinusEnd (B s k₃ : ℂ) :
    jPlusEnd * jMinusEnd B s k₃ - jMinusEnd B s k₃ * jPlusEnd =
      (2 * Complex.I * B) • x₁End s := by
  refine Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Finsupp.lsingle_apply, mul_apply_eq_comp]
  rw [jMinusEnd_single, map_smul, jPlusEnd_single, jPlusEnd_single, jMinusEnd_single,
    sub_add_cancel, add_sub_cancel_right, ← sub_smul, x₁End_single, smul_smul]
  congr 1; push_cast; ring

private lemma isDarbouxThreeTriple_end (B s k₃ : ℂ) :
    IsDarbouxThreeTriple B (x₁End s) (x₂End B s k₃) (fEnd B s k₃) := by
  have h1p := comm_x₁End_jPlusEnd s
  have h1m := comm_x₁End_jMinusEnd B s k₃
  have hpm := comm_jPlusEnd_jMinusEnd B s k₃
  have hi2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  refine ⟨?_, ?_, ?_⟩
  · calc x₁End s * x₂End B s k₃ - x₂End B s k₃ * x₁End s
        = (1 / 2 : ℂ) • ((x₁End s * jPlusEnd - jPlusEnd * x₁End s) +
            (x₁End s * jMinusEnd B s k₃ - jMinusEnd B s k₃ * x₁End s)) := by
          simp only [x₂End, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, ← smul_sub]
          congr 1; abel
      _ = fEnd B s k₃ := by
          rw [h1p, h1m]
          simp only [fEnd, neg_smul, smul_add, smul_neg, smul_sub, smul_smul]
          rw [show (1 / 2 * Complex.I : ℂ) = Complex.I / 2 by ring]; abel
  · calc x₁End s * fEnd B s k₃ - fEnd B s k₃ * x₁End s
        = (-(Complex.I / 2)) • ((x₁End s * jPlusEnd - jPlusEnd * x₁End s) -
            (x₁End s * jMinusEnd B s k₃ - jMinusEnd B s k₃ * x₁End s)) := by
          simp only [fEnd, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, ← smul_sub]
          congr 1; abel
      _ = -x₂End B s k₃ := by
          rw [h1p, h1m]
          simp only [x₂End, smul_sub, smul_neg, neg_smul, smul_smul]
          rw [show -(Complex.I / 2) * Complex.I = -(Complex.I * Complex.I) / 2 by ring, hi2]
          module
  · calc x₂End B s k₃ * fEnd B s k₃ - fEnd B s k₃ * x₂End B s k₃
        = ((1 / 2 : ℂ) * (-(Complex.I / 2))) •
            ((jPlusEnd + jMinusEnd B s k₃) * (jPlusEnd - jMinusEnd B s k₃) -
              (jPlusEnd - jMinusEnd B s k₃) * (jPlusEnd + jMinusEnd B s k₃)) := by
          simp only [x₂End, fEnd, mul_smul_comm, smul_mul_assoc, smul_smul]
          rw [mul_comm (-(Complex.I / 2)) (1 / 2 : ℂ), ← smul_sub]
      _ = (Complex.I / 2 : ℂ) • (jPlusEnd * jMinusEnd B s k₃ - jMinusEnd B s k₃ * jPlusEnd) := by
          have hid : (jPlusEnd + jMinusEnd B s k₃) * (jPlusEnd - jMinusEnd B s k₃) -
              (jPlusEnd - jMinusEnd B s k₃) * (jPlusEnd + jMinusEnd B s k₃) =
              (-2 : ℂ) • (jPlusEnd * jMinusEnd B s k₃ - jMinusEnd B s k₃ * jPlusEnd) := by
            rw [show (-2 : ℂ) = -(1 + 1) by norm_num, neg_smul, add_smul, one_smul]; noncomm_ring
          rw [hid, smul_smul]; congr 1; ring
      _ = -(B • x₁End s) := by
          rw [hpm, smul_smul, show Complex.I / 2 * (2 * Complex.I * B) =
            Complex.I * Complex.I * B by ring, hi2, neg_one_mul, neg_smul]

/-- Concrete infinite-dimensional representation of `DarbouxThreeAlgebra ℂ B` on `ℤ →₀ ℂ`,
parameterized by `B : ℂ`, `X₁`-base eigenvalue `s : ℂ`, and Casimir eigenvalue `k₃ : ℂ`. -/
noncomputable def darbouxThreeRep (B s k₃ : ℂ) :
    DarbouxThreeAlgebra ℂ B →ₐ[ℂ] Module.End ℂ (ℤ →₀ ℂ) :=
  DarbouxThreeAlgebra.lift ⟨(x₁End s, x₂End B s k₃, fEnd B s k₃),
    isDarbouxThreeTriple_end B s k₃⟩

private lemma i_mul_neg_i_div_two : Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) := by
  rw [show Complex.I * -(Complex.I / 2) = -(Complex.I * Complex.I) / 2 by ring, Complex.I_mul_I]
  norm_num

@[simp] theorem darbouxThreeRep_X₁_single (B s k₃ : ℂ) (n : ℤ) :
    darbouxThreeRep B s k₃ X₁ (Finsupp.single n 1) =
      (s - Complex.I * (n : ℂ)) • Finsupp.single n 1 := by simp [darbouxThreeRep, x₁End_single]

theorem darbouxThreeRep_jPlus_single (B s k₃ : ℂ) (n : ℤ) :
    darbouxThreeRep B s k₃ (X₂ + Complex.I • F) (Finsupp.single n 1) =
      Finsupp.single (n + 1) 1 := by
  have hcomb : x₂End B s k₃ + Complex.I • fEnd B s k₃ = jPlusEnd := by
    simp only [x₂End, fEnd, smul_add, smul_sub, smul_smul, i_mul_neg_i_div_two]; module
  simp [darbouxThreeRep, hcomb, jPlusEnd_single]

theorem darbouxThreeRep_jMinus_single (B s k₃ : ℂ) (n : ℤ) :
    darbouxThreeRep B s k₃ (X₂ - Complex.I • F) (Finsupp.single n 1) =
      (k₃ + B * (s - Complex.I * ((n : ℂ) - 1)) * (s - Complex.I * (n : ℂ))) •
        Finsupp.single (n - 1) 1 := by
  have hcomb : x₂End B s k₃ - Complex.I • fEnd B s k₃ = jMinusEnd B s k₃ := by
    simp only [x₂End, fEnd, smul_add, smul_sub, smul_smul, i_mul_neg_i_div_two]; module
  simp [darbouxThreeRep, hcomb, jMinusEnd_single]

theorem darbouxThreeRep_X₂_single (B s k₃ : ℂ) (n : ℤ) :
    darbouxThreeRep B s k₃ X₂ (Finsupp.single n 1) =
      (1 / 2 : ℂ) • (Finsupp.single (n + 1) 1 +
        (k₃ + B * (s - Complex.I * ((n : ℂ) - 1)) * (s - Complex.I * (n : ℂ))) •
          Finsupp.single (n - 1) 1) := by
  simp [darbouxThreeRep, x₂End, jPlusEnd_single, jMinusEnd_single]

theorem darbouxThreeRep_F_single (B s k₃ : ℂ) (n : ℤ) :
    darbouxThreeRep B s k₃ F (Finsupp.single n 1) =
      (-(Complex.I / 2)) • (Finsupp.single (n + 1) 1 -
        (k₃ + B * (s - Complex.I * ((n : ℂ) - 1)) * (s - Complex.I * (n : ℂ))) •
          Finsupp.single (n - 1) 1) := by
  simp [darbouxThreeRep, fEnd, jPlusEnd_single, jMinusEnd_single]

/-- Non-vacuity: `Finsupp.single 0 1` is an `X₁`-eigenvector of eigenvalue `s`. -/
theorem darbouxThreeRep_X₁_base (B s k₃ : ℂ) :
    darbouxThreeRep B s k₃ X₁ (Finsupp.single 0 1) = s • Finsupp.single 0 1 := by simp

private lemma end_casimir_eq (B s k₃ : ℂ) :
    fEnd B s k₃ ^ 2 + x₂End B s k₃ ^ 2 - B • x₁End s ^ 2 = k₃ • (1 : Module.End ℂ (ℤ →₀ ℂ)) := by
  refine Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring ?_
  have hsum : fEnd B s k₃ ^ 2 + x₂End B s k₃ ^ 2 =
      (1 / 2 : ℂ) • (jPlusEnd * jMinusEnd B s k₃ + jMinusEnd B s k₃ * jPlusEnd) := by
    have hc : (-(Complex.I / 2)) * (-(Complex.I / 2)) = -(1 / 4 : ℂ) := by
      rw [show -(Complex.I / 2) * -(Complex.I / 2) = Complex.I * Complex.I / 4 by ring,
        Complex.I_mul_I]; norm_num
    have hid : (jPlusEnd + jMinusEnd B s k₃) * (jPlusEnd + jMinusEnd B s k₃) -
        (jPlusEnd - jMinusEnd B s k₃) * (jPlusEnd - jMinusEnd B s k₃) =
        (2 : ℂ) • (jPlusEnd * jMinusEnd B s k₃ + jMinusEnd B s k₃ * jPlusEnd) := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; noncomm_ring
    simp only [fEnd, x₂End, sq, smul_mul_assoc, mul_smul_comm, smul_smul, hc]
    rw [show (1 / 2 : ℂ) * (1 / 2) = 1 / 4 by norm_num, neg_smul, ← smul_neg, ← smul_add,
      add_comm, ← sub_eq_add_neg, hid, smul_smul]; congr 1; norm_num
  rw [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply, hsum]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, sq, mul_apply_eq_comp,
    jMinusEnd_single, jPlusEnd_single, map_smul, x₁End_single, sub_add_cancel,
    add_sub_cancel_right, smul_smul, ← add_smul, ← sub_smul]
  congr 1; push_cast; ring

/-- Non-vacuity: `casimir` acts as the scalar `k₃` on all of `ℤ →₀ ℂ`. -/
theorem darbouxThreeRep_casimir (B s k₃ : ℂ) (v : ℤ →₀ ℂ) :
    darbouxThreeRep B s k₃ casimir v = k₃ • v := by
  have hcas : darbouxThreeRep B s k₃ casimir = k₃ • (1 : Module.End ℂ (ℤ →₀ ℂ)) := by
    rw [casimir_def, map_sub, map_add, map_smul, map_pow, map_pow, map_pow]
    simp only [darbouxThreeRep, lift_F, lift_X₂, lift_X₁]
    exact end_casimir_eq B s k₃
  simp [hcas]

/-- Non-vacuity: `((X₂ + i F)^n) |0⟩ = |n⟩` for every `n : ℕ` in `darbouxThreeRep B s k₃`. -/
theorem darbouxThreeRep_jPlus_pow_zero (B s k₃ : ℂ) (n : ℕ) :
    (darbouxThreeRep B s k₃ (X₂ + Complex.I • F) ^ n) (Finsupp.single 0 1) =
      Finsupp.single (n : ℤ) 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, darbouxThreeRep_jPlus_single]; push_cast; rfl

/-- Non-triviality: every `Finsupp.single (n : ℤ) 1` (`n : ℕ`) belongs to the invariant
`hVec`-submodule generated by `Finsupp.single 0 1`. -/
theorem darbouxThreeRep_single_nat_mem_hVec (B s k₃ : ℂ) (n : ℕ) :
    Finsupp.single (n : ℤ) 1 ∈
      Submodule.span ℂ {w | ∃ a b : ℕ,
        w = hVec (darbouxThreeRep B s k₃) (Finsupp.single 0 1) a b} := by
  have hinv := (submodule_hVec_invariant (darbouxThreeRep B s k₃)
    (darbouxThreeRep_X₁_base B s k₃)).2.2.2
  rw [← darbouxThreeRep_jPlus_pow_zero B s k₃ n, ← map_pow]
  exact hinv _ _ (Submodule.subset_span ⟨0, 0, by simp⟩)

/-- Cyclicity: whenever `k₃ + B (s - i(z - 1))(s - i z) ≠ 0` for all `z : ℤ` (e.g. `B = 1, s = 1,
k₃ = 0`), the invariant `hVec`-submodule generated by `Finsupp.single 0 1` is all of `ℤ →₀ ℂ`. -/
theorem darbouxThreeRep_hVec_span_eq_top (B s k₃ : ℂ)
    (hc : ∀ z : ℤ, k₃ + B * (s - Complex.I * ((z : ℂ) - 1)) * (s - Complex.I * (z : ℂ)) ≠ 0) :
    Submodule.span ℂ {w | ∃ a b : ℕ,
        w = hVec (darbouxThreeRep B s k₃) (Finsupp.single 0 1) a b} = ⊤ := by
  let W := Submodule.span ℂ {w | ∃ a b : ℕ,
    w = hVec (darbouxThreeRep B s k₃) (Finsupp.single 0 1) a b}
  have hinv := (submodule_hVec_invariant (darbouxThreeRep B s k₃)
    (darbouxThreeRep_X₁_base B s k₃)).2.2.2
  have hneg : ∀ n : ℕ, Finsupp.single (-(n : ℤ)) 1 ∈ W := fun n ↦ by
    induction n with
    | zero => simpa using darbouxThreeRep_single_nat_mem_hVec B s k₃ 0
    | succ n ih =>
      have hmem := hinv (X₂ - Complex.I • F) _ ih
      rw [darbouxThreeRep_jMinus_single] at hmem
      have hsmul := W.smul_mem (k₃ + B * (s - Complex.I * (((-(n : ℤ) : ℤ) : ℂ) - 1)) *
        (s - Complex.I * ((-(n : ℤ) : ℤ) : ℂ)))⁻¹ hmem
      rw [smul_smul, inv_mul_cancel₀ (hc (-(n : ℤ))), one_smul] at hsmul
      simpa only [Nat.cast_add, Nat.cast_one, neg_add, sub_eq_add_neg] using hsmul
  rw [eq_top_iff]; intro v _
  rw [← Finsupp.sum_single v, Finsupp.sum]
  refine W.sum_mem fun z _ ↦ ?_
  rw [← Finsupp.smul_single_one]
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · exact W.smul_mem _ (darbouxThreeRep_single_nat_mem_hVec B s k₃ n)
  · exact W.smul_mem _ (hneg n)

end ConcreteRep

section Errata

open DarbouxThreeAlgebra

private lemma end_ne_at (i : ℤ) {T S : Module.End ℂ (ℤ →₀ ℂ)}
    (h : T (Finsupp.single 0 1) i ≠ S (Finsupp.single 0 1) i) : T ≠ S :=
  fun he ↦ h (congrArg (fun M : Module.End ℂ (ℤ →₀ ℂ) ↦ M (Finsupp.single 0 1) i) he)

/-- Counterexample showing line 592 of `arXiv:2302.11945v1` misprints `c₃^2 / 16` for `c₃^2 / 4`. -/
theorem erratum_line592_casimir_const :
    casimirParamVal (0 : ℂ) 0 2 0 ≠
      (0 : ℂ) ^ 2 * 0 ^ 2 + (2 * 0 - 0 / 4) * 0 + (2 : ℂ) ^ 2 / 16 := by
  rw [casimirParamVal_def]; norm_num

/-- Counterexample showing Proposition 3.5 (line 612) has a spurious factor `κ E` on `F h`. -/
theorem erratum_prop35_F_factor :
    darbouxThreeRep (1 : ℂ) 1 0 F
        (hVec (darbouxThreeRep (1 : ℂ) 1 0) (Finsupp.single 0 1) 0 0) ≠
      (2 : ℂ) • hVec (darbouxThreeRep (1 : ℂ) 1 0) (Finsupp.single 0 1) 0 1 := fun h ↦ by
  let ρ := darbouxThreeRep (1 : ℂ) 1 0
  change ρ F (hVec ρ (Finsupp.single 0 1) 0 0) = (2 : ℂ) • hVec ρ (Finsupp.single 0 1) 0 1 at h
  have h1 := congrArg (fun f : ℤ →₀ ℂ ↦ f 1) h
  have hv1 : hVec ρ (Finsupp.single 0 1) 0 1 1 = -(Complex.I / 2) := by
    rw [hVec_def, pow_zero, pow_one, mul_one, darbouxThreeRep_F_single]
    simp [Finsupp.single_eq_of_ne (show (1 : ℤ) ≠ -1 by decide)]
  rw [hVec_F ρ 0 0] at h1
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hv1] at h1
  have him := congrArg Complex.im h1; norm_num at him

/-- Counterexample showing Proposition 3.5 (line 639) misprints the Casimir eigenvalue. -/
theorem erratum_prop35_K3_val :
    darbouxThreeRep (1 : ℂ) 1 (casimirParamVal 1 1 2 1) casimir
        (hVec (darbouxThreeRep (1 : ℂ) 1 (casimirParamVal 1 1 2 1)) (Finsupp.single 0 1) 0 0) ≠
      ((2 : ℂ) ^ 2 / 16 - (2 * 1 - 1 / 4)) •
        hVec (darbouxThreeRep (1 : ℂ) 1 (casimirParamVal 1 1 2 1))
          (Finsupp.single 0 1) 0 0 := by
  intro h
  have h0 := congrArg (fun f : ℤ →₀ ℂ ↦ f 0) h
  simp only [hVec_zero_zero, darbouxThreeRep_casimir, casimirParamVal_def, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same] at h0
  norm_num at h0

/-- Counterexample showing `\eqref{eq:ea}` (lines 653–655) fails for `ad_{X₂}^k(X₁)`. -/
theorem erratum_ad_X₂_X₁ :
    let ρ := darbouxThreeRep (1 : ℂ) 1 0
    (adIter (ρ X₂) 1 (ρ X₁) ≠ -((1 : ℂ) ^ 0 • ρ X₁) ∧
      adIter (ρ X₂) 2 (ρ X₁) ≠ (1 : ℂ) ^ 0 • ρ F) ∧
    (adIter (ρ X₂) 1 (ρ X₁) ≠ (1 : ℂ) ^ 0 • ρ F ∧
      adIter (ρ X₂) 2 (ρ X₁) ≠ -((1 : ℂ) ^ 1 • ρ X₁)) := by
  intro ρ
  have h1 : adIter (ρ X₂) 1 (ρ X₁) = -ρ F := by
    simpa using adIter_x₂_odd (isDarbouxThreeTriple_generators.map ρ) 0
  have h2 : adIter (ρ X₂) 2 (ρ X₁) = ρ X₁ := by
    simpa using adIter_x₂_even (isDarbouxThreeTriple_generators.map ρ) 1
  have hF1 : ρ F (Finsupp.single 0 1) 1 = -(Complex.I / 2) := by
    simp [ρ, darbouxThreeRep_F_single, Finsupp.single_eq_of_ne (show (1 : ℤ) ≠ -1 by decide)]
  have hX1 : ρ X₁ (Finsupp.single 0 1) 1 = 0 := by
    simp [ρ, Finsupp.single_eq_of_ne (show (1 : ℤ) ≠ 0 by decide)]
  refine ⟨⟨end_ne_at 1 (by rw [h1]; simp [hF1, hX1]),
    end_ne_at 1 (by rw [h2]; simp [hF1, hX1])⟩,
    ⟨end_ne_at 1 (by rw [h1]; simp [hF1, Complex.ext_iff]; norm_num),
    end_ne_at 0 (by rw [h2]; simp [ρ]; norm_num)⟩⟩

/-- Counterexample showing `\eqref{eq:eb}` (lines 657–659) fails for `ad_F^k(X₁)`. -/
theorem erratum_ad_F_X₁ :
    let ρ := darbouxThreeRep (1 : ℂ) 1 0
    adIter (ρ F) 1 (ρ X₁) ≠ (1 : ℂ) ^ 0 • ρ X₁ ∧
      adIter (ρ F) 2 (ρ X₁) ≠ (1 : ℂ) ^ 0 • ρ X₂ := by
  intro ρ
  have h1 : adIter (ρ F) 1 (ρ X₁) = ρ X₂ := by
    simpa using adIter_f_x₁_odd (isDarbouxThreeTriple_generators.map ρ) 0
  have h2 : adIter (ρ F) 2 (ρ X₁) = ρ X₁ := by
    simpa using adIter_f_x₁_even (isDarbouxThreeTriple_generators.map ρ) 1
  have hX21 : ρ X₂ (Finsupp.single 0 1) 1 = 1 / 2 := by
    simp [ρ, darbouxThreeRep_X₂_single, Finsupp.single_eq_of_ne (show (1 : ℤ) ≠ -1 by decide)]
  have hX11 : ρ X₁ (Finsupp.single 0 1) 1 = 0 := by
    simp [ρ, Finsupp.single_eq_of_ne (show (1 : ℤ) ≠ 0 by decide)]
  exact ⟨end_ne_at 1 (by rw [h1]; simp [hX21, hX11]),
    end_ne_at 1 (by rw [h2]; simp [hX21, hX11])⟩

/-- Counterexample showing `\eqref{eq:ec}` (lines 661–664) fails for `ad_F^k(X₂)`. -/
theorem erratum_ad_F_X₂ :
    let ρ := darbouxThreeRep (2 : ℂ) 1 0
    (adIter (ρ F) 1 (ρ X₂) ≠ (2 : ℂ) ^ 0 • ρ X₁ ∧
      adIter (ρ F) 2 (ρ X₂) ≠ (2 : ℂ) ^ 0 • ρ F) ∧
    (adIter (ρ F) 1 (ρ X₂) ≠ (2 : ℂ) ^ 0 • ρ F ∧
      adIter (ρ F) 2 (ρ X₂) ≠ (2 : ℂ) ^ 1 • ρ X₁) := by
  intro ρ
  have h1 : adIter (ρ F) 1 (ρ X₂) = (2 : ℂ) • ρ X₁ := by
    simpa using adIter_f_x₂_odd (isDarbouxThreeTriple_generators.map ρ) 0
  have h2 : adIter (ρ F) 2 (ρ X₂) = (2 : ℂ) • ρ X₂ := by
    simpa using adIter_f_x₂_even (isDarbouxThreeTriple_generators.map ρ) 1
  have hX10 : ρ X₁ (Finsupp.single 0 1) 0 = 1 := by simp [ρ]
  have hX11 : ρ X₁ (Finsupp.single 0 1) 1 = 0 := by
    simp [ρ, Finsupp.single_eq_of_ne (show (1 : ℤ) ≠ 0 by decide)]
  have hX21 : ρ X₂ (Finsupp.single 0 1) 1 = 1 / 2 := by
    simp [ρ, darbouxThreeRep_X₂_single, Finsupp.single_eq_of_ne (show (1 : ℤ) ≠ -1 by decide)]
  have hF0 : ρ F (Finsupp.single 0 1) 0 = 0 := by
    simp [ρ, darbouxThreeRep_F_single, Finsupp.single_eq_of_ne (show (0 : ℤ) ≠ 1 by decide),
      Finsupp.single_eq_of_ne (show (0 : ℤ) ≠ -1 by decide)]
  have hF1 : ρ F (Finsupp.single 0 1) 1 = -(Complex.I / 2) := by
    simp [ρ, darbouxThreeRep_F_single, Finsupp.single_eq_of_ne (show (1 : ℤ) ≠ -1 by decide)]
  refine ⟨⟨end_ne_at 0 (by rw [h1]; simp [hX10]),
    end_ne_at 1 (by rw [h2]; simp [hX21, hF1, Complex.ext_iff])⟩,
    ⟨end_ne_at 0 (by rw [h1]; simp [hX10, hF0]),
    end_ne_at 1 (by rw [h2]; simp [hX21, hX11])⟩⟩

/-- Counterexample at `n = 0, m = 1` showing Proposition 3.5 (lines 619–624) gives `+ h_{2,1} +
√h h_{1,2}` (`+ X₂ Ψ + s • F Ψ`) instead of `s • F Ψ - X₂ Ψ` for `X₁ h_{1,2}`. -/
theorem erratum_prop35_X₁_formula :
    let ρ := darbouxThreeRep (1 : ℂ) 1 0
    let Ψ : ℤ →₀ ℂ := Finsupp.single 0 1
    ρ X₁ (hVec ρ Ψ 0 1) ≠ hVec ρ Ψ 1 0 + (1 : ℂ) • hVec ρ Ψ 0 1 := by
  intro ρ Ψ h
  have htrue : ρ X₁ (hVec ρ Ψ 0 1) = (1 : ℂ) • hVec ρ Ψ 0 1 - hVec ρ Ψ 1 0 := by
    have hx : (X₁ : DarbouxThreeAlgebra ℂ 1) * F = F * X₁ - X₂ := by
      rw [eq_add_of_sub_eq' (X₁_mul_F_sub (k := ℂ) (B := 1)), sub_eq_add_neg, add_comm]
    calc ρ X₁ (hVec ρ Ψ 0 1) = ρ (X₁ * F) Ψ := by simp [hVec_def, mul_apply_eq_comp]
      _ = ρ F (ρ X₁ Ψ) - ρ X₂ Ψ := by rw [hx]; simp [mul_apply_eq_comp]
      _ = (1 : ℂ) • hVec ρ Ψ 0 1 - hVec ρ Ψ 1 0 := by
          rw [show ρ X₁ Ψ = (1 : ℂ) • Ψ from darbouxThreeRep_X₁_base 1 1 0, map_smul]
          simp [hVec_def]
  rw [htrue] at h
  have h1 := congrArg (fun f : ℤ →₀ ℂ ↦ f 1) h
  have hv10 : hVec ρ Ψ 1 0 1 = 1 / 2 := by
    rw [hVec_def, pow_zero, pow_one, one_mul, darbouxThreeRep_X₂_single]
    simp [Finsupp.single_eq_of_ne (show (1 : ℤ) ≠ -1 by decide)]
  simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, hv10] at h1
  have h2 := congrArg (fun z : ℂ ↦ z - hVec ρ Ψ 0 1 1) h1
  ring_nf at h2; norm_num at h2

/-- Counterexample at `n = 0, m = 1` showing Proposition 3.5 (lines 633–638) gives `+ B s Ψ +
F X₂ Ψ` instead of `F X₂ Ψ - B s Ψ` for `X₂ h_{1,2}`. -/
theorem erratum_prop35_X₂_formula :
    let ρ := darbouxThreeRep (1 : ℂ) 1 0
    let Ψ : ℤ →₀ ℂ := Finsupp.single 0 1
    ρ X₂ (hVec ρ Ψ 0 1) ≠ ((1 : ℂ) * 1) • hVec ρ Ψ 0 0 + hVec ρ Ψ 1 1 := by
  intro ρ Ψ h
  have htrue : ρ X₂ (hVec ρ Ψ 0 1) = hVec ρ Ψ 1 1 - ((1 : ℂ) * 1) • hVec ρ Ψ 0 0 := by
    have hx : (X₂ : DarbouxThreeAlgebra ℂ 1) * F = F * X₂ - (1 : ℂ) • X₁ := by
      rw [eq_add_of_sub_eq' (X₂_mul_F_sub (k := ℂ) (B := 1)), sub_eq_add_neg, add_comm]
    calc ρ X₂ (hVec ρ Ψ 0 1) = ρ (X₂ * F) Ψ := by simp [hVec_def, mul_apply_eq_comp]
      _ = ρ F (ρ X₂ Ψ) - (1 : ℂ) • ρ X₁ Ψ := by rw [hx]; simp [mul_apply_eq_comp]
      _ = hVec ρ Ψ 1 1 - ((1 : ℂ) * 1) • hVec ρ Ψ 0 0 := by
          rw [show ρ X₁ Ψ = (1 : ℂ) • Ψ from darbouxThreeRep_X₁_base 1 1 0]
          simp [hVec_def, mul_apply_eq_comp]
  rw [htrue] at h
  have h0 := congrArg (fun f : ℤ →₀ ℂ ↦ f 0) h
  simp only [hVec_zero_zero, Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
  have hre := congrArg (fun z : ℂ ↦ z - hVec ρ Ψ 1 1 0) h0
  simp only [Ψ, Finsupp.single_eq_same, mul_one] at hre
  ring_nf at hre; norm_num at hre

end Errata

end Papers.arxiv_2302_11945.DarbouxThree
