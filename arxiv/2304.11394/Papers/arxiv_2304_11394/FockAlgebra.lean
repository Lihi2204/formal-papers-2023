module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Feng, "Spin Statistics and Field
   Equations for any Spin", arXiv:2304.11394 (v1), https://arxiv.org/abs/2304.11394v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Graded Commutators and Bosonic/Fermionic Fock Algebra

This module provides the graded (anti)commutator `gradedBracket` together with the concrete
bosonic and fermionic Fock-space representations over an arbitrary `ℂ`-vector space `H`, realized
uniformly via `SymmetricAlgebra ℂ H` (`isBoson = true`) and `ExteriorAlgebra ℂ H`
(`isBoson = false`) in `FockAlg H isBoson := Module.End ℂ (FockSpace H isBoson)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `gradedBracket`, `gradedBracket_def`, `gradedBracket_boson`, `gradedBracket_fermion`,
  `gradedBracket_conj`: the graded (anti)commutator `[x, y]_∓ = x * y - σ • (y * x)` (`σ = 1`
  bosonic, `σ = -1` fermionic) and its linearity and conjugation identities.
* `FockSpace`, `FockAlg`, `fockSign`, `isBosonOf`, `fockSign_isBosonOf_eq`: the unified Fock-space
  module (`SymmetricAlgebra ℂ H` vs. `ExteriorAlgebra ℂ H`), its endomorphism algebra, and sign
  conversion.
* `fockCreate`, `fockAnnihilate`: linear creation and annihilation operator maps on
  `FockAlg H isBoson`, constructed via a derivation-pair lift on `SymmetricAlgebra ℂ H` and a
  graded derivation-pair lift on `ExteriorAlgebra ℂ H`.
* `gradedBracket_fockCreate_fockCreate`, `gradedBracket_fockAnnihilate_fockAnnihilate`,
  `gradedBracket_fockAnnihilate_fockCreate`, `gradedBracket_fockCreate_fockAnnihilate`: exact
  bosonic CCR and fermionic CAR commutation identities in `FockAlg H isBoson`.
* `fockEquivUnit`, `fockEquivUnit_conj_fockCreate`, `fockEquivUnit_conj_fockAnnihilate`:
  second-quantized group homomorphism `(H ≃ₗ[ℂ] H) →* (FockAlg H isBoson)ˣ` and its exact
  conjugation laws on creation and annihilation operators.
* `nontrivial_fockAlg`: non-triviality of `FockAlg H isBoson` for every `ℂ`-vector space `H`.

## Source correspondence

* `main.tex` (`arXiv:2304.11394v1`):
  * Section 1 (`L148–L230`): graded commutator/anticommutator `[·, ·]_∓` (`σ = ±1`) and Fock
    operator algebra setting for Axiom 1 and Axiom 2.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_11394

/-! ### 1. Graded Commutator -/

/-- The graded commutator `[x, y]_∓ = x * y - σ • (y * x)` in a `ℂ`-algebra `A`.
Setting `σ = 1` gives the bosonic commutator `x * y - y * x`, and `σ = -1` gives the fermionic
anticommutator `x * y + y * x`. -/
def gradedBracket {A : Type*} [Ring A] [Algebra ℂ A] (σ : ℂ) (x y : A) : A :=
  x * y - σ • (y * x)

/-- Definitional unfolding of `gradedBracket`. -/
theorem gradedBracket_def {A : Type*} [Ring A] [Algebra ℂ A] (σ : ℂ) (x y : A) :
    gradedBracket σ x y = x * y - σ • (y * x) := by
  rfl

/-- Bosonic (`σ = 1`) graded bracket equals the commutator `x * y - y * x`. -/
@[simp]
theorem gradedBracket_boson {A : Type*} [Ring A] [Algebra ℂ A] (x y : A) :
    gradedBracket (1 : ℂ) x y = x * y - y * x := by
  rw [gradedBracket_def, one_smul]

/-- Fermionic (`σ = -1`) graded bracket equals the anticommutator `x * y + y * x`. -/
@[simp]
theorem gradedBracket_fermion {A : Type*} [Ring A] [Algebra ℂ A] (x y : A) :
    gradedBracket (-1 : ℂ) x y = x * y + y * x := by
  rw [gradedBracket_def, neg_one_smul, sub_neg_eq_add]

@[simp]
theorem gradedBracket_zero_left {A : Type*} [Ring A] [Algebra ℂ A] (σ : ℂ) (y : A) :
    gradedBracket σ 0 y = 0 := by
  simp [gradedBracket_def]

@[simp]
theorem gradedBracket_zero_right {A : Type*} [Ring A] [Algebra ℂ A] (σ : ℂ) (x : A) :
    gradedBracket σ x 0 = 0 := by
  simp [gradedBracket_def]

/-- Left additivity of `gradedBracket`. -/
theorem gradedBracket_add_left {A : Type*} [Ring A] [Algebra ℂ A] (σ : ℂ) (x₁ x₂ y : A) :
    gradedBracket σ (x₁ + x₂) y = gradedBracket σ x₁ y + gradedBracket σ x₂ y := by
  simp only [gradedBracket_def, add_mul, mul_add, smul_add]
  abel

/-- Right additivity of `gradedBracket`. -/
theorem gradedBracket_add_right {A : Type*} [Ring A] [Algebra ℂ A] (σ : ℂ) (x y₁ y₂ : A) :
    gradedBracket σ x (y₁ + y₂) = gradedBracket σ x y₁ + gradedBracket σ x y₂ := by
  simp only [gradedBracket_def, mul_add, add_mul, smul_add]
  abel

/-- Left `ℂ`-linearity of `gradedBracket`. -/
theorem gradedBracket_smul_left {A : Type*} [Ring A] [Algebra ℂ A] (σ c : ℂ) (x y : A) :
    gradedBracket σ (c • x) y = c • gradedBracket σ x y := by
  simp only [gradedBracket_def, smul_mul_assoc, mul_smul_comm, smul_sub, smul_comm c σ]

/-- Right `ℂ`-linearity of `gradedBracket`. -/
theorem gradedBracket_smul_right {A : Type*} [Ring A] [Algebra ℂ A] (σ c : ℂ) (x y : A) :
    gradedBracket σ x (c • y) = c • gradedBracket σ x y := by
  simp only [gradedBracket_def, mul_smul_comm, smul_mul_assoc, smul_sub, smul_comm c σ]

/-- Finite-sum linearity of `gradedBracket` in the first argument. -/
theorem gradedBracket_sum_left {A ι : Type*} [Ring A] [Algebra ℂ A] (σ : ℂ) (s : Finset ι)
    (f : ι → A) (y : A) :
    gradedBracket σ (∑ i ∈ s, f i) y = ∑ i ∈ s, gradedBracket σ (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, gradedBracket_add_left, ih, Finset.sum_insert ha]

/-- Finite-sum linearity of `gradedBracket` in the second argument. -/
theorem gradedBracket_sum_right {A ι : Type*} [Ring A] [Algebra ℂ A] (σ : ℂ) (x : A)
    (s : Finset ι) (g : ι → A) :
    gradedBracket σ x (∑ i ∈ s, g i) = ∑ i ∈ s, gradedBracket σ x (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, gradedBracket_add_right, ih, Finset.sum_insert ha]

/-- Conjugation equivariance of `gradedBracket` under any unit `u : Aˣ`. -/
theorem gradedBracket_conj {A : Type*} [Ring A] [Algebra ℂ A] (σ : ℂ) (u : Aˣ) (x y : A) :
    (↑u⁻¹ : A) * gradedBracket σ x y * (u : A) =
      gradedBracket σ ((↑u⁻¹ : A) * x * (u : A)) ((↑u⁻¹ : A) * y * (u : A)) := by
  simp only [gradedBracket_def, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  have h1 : (↑u⁻¹ : A) * (x * y) * (u : A) =
      ((↑u⁻¹ : A) * x * (u : A)) * ((↑u⁻¹ : A) * y * (u : A)) := by
    calc (↑u⁻¹ : A) * (x * y) * (u : A)
        = (↑u⁻¹ : A) * x * ((u : A) * (↑u⁻¹ : A)) * y * (u : A) := by
          simp only [Units.mul_inv, mul_one, mul_assoc]
      _ = ((↑u⁻¹ : A) * x * (u : A)) * ((↑u⁻¹ : A) * y * (u : A)) := by
          simp only [mul_assoc]
  have h2 : (↑u⁻¹ : A) * (y * x) * (u : A) =
      ((↑u⁻¹ : A) * y * (u : A)) * ((↑u⁻¹ : A) * x * (u : A)) := by
    calc (↑u⁻¹ : A) * (y * x) * (u : A)
        = (↑u⁻¹ : A) * y * ((u : A) * (↑u⁻¹ : A)) * x * (u : A) := by
          simp only [Units.mul_inv, mul_one, mul_assoc]
      _ = ((↑u⁻¹ : A) * y * (u : A)) * ((↑u⁻¹ : A) * x * (u : A)) := by
          simp only [mul_assoc]
  rw [h1, h2]

/-! ### 2. Concrete Fock Space and Statistics Signs -/

/-- The bosonic (`true ↦ SymmetricAlgebra ℂ H`) or fermionic (`false ↦ ExteriorAlgebra ℂ H`)
Fock space associated to a `ℂ`-vector space `H`. -/
abbrev FockSpace (H : Type*) [AddCommGroup H] [Module ℂ H] (isBoson : Bool) : Type _ :=
  Bool.rec (ExteriorAlgebra ℂ H) (SymmetricAlgebra ℂ H) isBoson

instance instAddCommGroupFockSpace (H : Type*) [AddCommGroup H] [Module ℂ H]
    (isBoson : Bool) : AddCommGroup (FockSpace H isBoson) :=
  Bool.rec
    (motive := fun b ↦ AddCommGroup (FockSpace H b))
    (inferInstance : AddCommGroup (ExteriorAlgebra ℂ H))
    (inferInstance : AddCommGroup (SymmetricAlgebra ℂ H))
    isBoson

instance instModuleFockSpace (H : Type*) [AddCommGroup H] [Module ℂ H]
    (isBoson : Bool) : Module ℂ (FockSpace H isBoson) :=
  Bool.rec
    (motive := fun b ↦
      @Module ℂ (FockSpace H b) _ (instAddCommGroupFockSpace H b).toAddCommMonoid)
    (inferInstance : Module ℂ (ExteriorAlgebra ℂ H))
    (inferInstance : Module ℂ (SymmetricAlgebra ℂ H))
    isBoson

/-- The Fock operator algebra `Module.End ℂ (FockSpace H isBoson)`. -/
abbrev FockAlg (H : Type*) [AddCommGroup H] [Module ℂ H] (isBoson : Bool) :=
  Module.End ℂ (FockSpace H isBoson)

/-- Statistics sign associated to `isBoson : Bool`: `1` for bosons (`true`), `-1` for
fermions (`false`). -/
@[expose]
def fockSign (isBoson : Bool) : ℂ :=
  if isBoson then 1 else -1

/-- Definitional unfolding of `fockSign`. -/
theorem fockSign_def (isBoson : Bool) : fockSign isBoson = if isBoson then 1 else -1 := by
  rfl

@[simp]
theorem fockSign_true : fockSign true = 1 := by
  simp [fockSign_def]

@[simp]
theorem fockSign_false : fockSign false = -1 := by
  simp [fockSign_def]

theorem fockSign_sq (isBoson : Bool) : fockSign isBoson * fockSign isBoson = 1 := by
  cases isBoson <;> simp

theorem fockSign_eq_one_or_neg_one (isBoson : Bool) :
    fockSign isBoson = 1 ∨ fockSign isBoson = -1 := by
  cases isBoson <;> simp

/-- Convert a statistics sign `σ : ℂ` into `isBoson : Bool` (`true` iff `σ = 1`). -/
@[expose]
def isBosonOf (σ : ℂ) : Bool :=
  decide (σ = 1)

/-- Definitional unfolding of `isBosonOf`. -/
theorem isBosonOf_def (σ : ℂ) : isBosonOf σ = decide (σ = 1) := by
  rfl

@[simp]
theorem isBosonOf_one : isBosonOf 1 = true := by
  rw [isBosonOf_def]
  simp

@[simp]
theorem isBosonOf_neg_one : isBosonOf (-1) = false := by
  rw [isBosonOf_def, decide_eq_false_iff_not]
  norm_num

@[simp]
theorem isBosonOf_fockSign (isBoson : Bool) : isBosonOf (fockSign isBoson) = isBoson := by
  cases isBoson <;> simp

/-- For `σ ∈ {1, -1}`, `fockSign (isBosonOf σ) = σ`. -/
theorem fockSign_isBosonOf_eq {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) :
    fockSign (isBosonOf σ) = σ := by
  rcases hσ with rfl | rfl <;> simp

/-! ### 3. Bosonic Creation, Annihilation, and Equivalence Lift -/

private structure BosonDerivPair (S : Type*) where
  fst : S
  snd : S

@[ext]
private theorem bosonDerivPair_ext {S : Type*} {x y : BosonDerivPair S}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; simp_all

private instance instZeroBosonDerivPair {S : Type*} [Zero S] : Zero (BosonDerivPair S) :=
  ⟨⟨0, 0⟩⟩

private instance instOneBosonDerivPair {S : Type*} [Zero S] [One S] : One (BosonDerivPair S) :=
  ⟨⟨1, 0⟩⟩

private instance instAddBosonDerivPair {S : Type*} [Add S] : Add (BosonDerivPair S) :=
  ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

private instance instNegBosonDerivPair {S : Type*} [Neg S] : Neg (BosonDerivPair S) :=
  ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

private instance instSubBosonDerivPair {S : Type*} [Sub S] : Sub (BosonDerivPair S) :=
  ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

private instance instMulBosonDerivPair {S : Type*} [Mul S] [Add S] : Mul (BosonDerivPair S) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst, x.fst * y.snd + x.snd * y.fst⟩⟩

private instance instSMulBosonDerivPair {R S : Type*} [SMul R S] :
    SMul R (BosonDerivPair S) :=
  ⟨fun r x ↦ ⟨r • x.fst, r • x.snd⟩⟩

private instance instCommRingBosonDerivPair {S : Type*} [CommRing S] :
    CommRing (BosonDerivPair S) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul n a := ⟨n • a.fst, n • a.snd⟩
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  zsmul z a := ⟨z • a.fst, z • a.snd⟩
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by
    ext
    · change ((n + 1 : ℕ) : ℤ) • a.fst = (n : ℤ) • a.fst + a.fst
      rw [Nat.cast_succ, add_zsmul, one_zsmul]
    · change ((n + 1 : ℕ) : ℤ) • a.snd = (n : ℤ) • a.snd + a.snd
      rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n a := by
    ext
    · change Int.negSucc n • a.fst = -(((n + 1 : ℕ) : ℤ) • a.fst)
      rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ]
    · change Int.negSucc n • a.snd = -(((n + 1 : ℕ) : ℤ) • a.snd)
      rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ]
  add_comm a b := by ext <;> exact add_comm _ _
  left_distrib a b c := by
    ext
    · exact mul_add _ _ _
    · change a.fst * (b.snd + c.snd) + a.snd * (b.fst + c.fst) =
        (a.fst * b.snd + a.snd * b.fst) + (a.fst * c.snd + a.snd * c.fst)
      ring
  right_distrib a b c := by
    ext
    · exact add_mul _ _ _
    · change (a.fst + b.fst) * c.snd + (a.snd + b.snd) * c.fst =
        (a.fst * c.snd + a.snd * c.fst) + (b.fst * c.snd + b.snd * c.fst)
      ring
  zero_mul a := by
    ext
    · exact zero_mul _
    · change (0 : S) * a.snd + 0 * a.fst = 0
      simp
  mul_zero a := by
    ext
    · exact mul_zero _
    · change a.fst * (0 : S) + a.snd * 0 = 0
      simp
  mul_assoc a b c := by
    ext
    · exact mul_assoc _ _ _
    · change (a.fst * b.fst) * c.snd + (a.fst * b.snd + a.snd * b.fst) * c.fst =
        a.fst * (b.fst * c.snd + b.snd * c.fst) + a.snd * (b.fst * c.fst)
      ring
  one_mul a := by
    ext
    · exact one_mul _
    · change (1 : S) * a.snd + 0 * a.fst = a.snd
      simp
  mul_one a := by
    ext
    · exact mul_one _
    · change a.fst * (0 : S) + a.snd * 1 = a.snd
      simp
  natCast n := ⟨n, 0⟩
  natCast_zero := by
    ext
    · exact Nat.cast_zero
    · change (0 : S) = 0; rfl
  natCast_succ n := by
    ext
    · exact Nat.cast_succ n
    · change (0 : S) = 0 + 0; simp
  intCast z := ⟨z, 0⟩
  intCast_ofNat n := by
    ext
    · exact Int.cast_natCast n
    · rfl
  intCast_negSucc n := by
    ext
    · exact Int.cast_negSucc n
    · change (0 : S) = -0; simp
  mul_comm a b := by
    ext
    · exact mul_comm _ _
    · change a.fst * b.snd + a.snd * b.fst = b.fst * a.snd + b.snd * a.fst
      ring

private instance instAlgebraBosonDerivPair {S : Type*} [CommRing S] [Algebra ℂ S] :
    Algebra ℂ (BosonDerivPair S) where
  algebraMap :=
    { toFun := fun c ↦ ⟨algebraMap ℂ S c, 0⟩
      map_one' := by
        ext
        · exact map_one _
        · change (0 : S) = 0; rfl
      map_mul' := fun x y ↦ by
        ext
        · exact map_mul _ _ _
        · change (0 : S) = algebraMap ℂ S x * 0 + 0 * algebraMap ℂ S y
          simp
      map_zero' := by
        ext
        · exact map_zero _
        · change (0 : S) = 0; rfl
      map_add' := fun x y ↦ by
        ext
        · exact map_add _ _ _
        · change (0 : S) = 0 + 0; simp }
  commutes' c x := by
    ext
    · exact Algebra.commutes c x.fst
    · change algebraMap ℂ S c * x.snd + 0 * x.fst = x.fst * 0 + x.snd * algebraMap ℂ S c
      simp [Algebra.commutes c x.snd]
  smul_def' c x := by
    ext
    · exact Algebra.smul_def c x.fst
    · change c • x.snd = algebraMap ℂ S c * x.snd + 0 * x.fst
      simp [Algebra.smul_def c x.snd]

private def bosonDerivFstHom {S : Type*} [CommRing S] [Algebra ℂ S] :
    BosonDerivPair S →ₐ[ℂ] S where
  toFun x := x.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def bosonLiftMap {H : Type*} [AddCommGroup H] [Module ℂ H] (ℓ : H →ₗ[ℂ] ℂ) :
    H →ₗ[ℂ] BosonDerivPair (SymmetricAlgebra ℂ H) where
  toFun h := ⟨SymmetricAlgebra.ι ℂ H h, ℓ h • (1 : SymmetricAlgebra ℂ H)⟩
  map_add' h₁ h₂ := by
    ext
    · exact (SymmetricAlgebra.ι ℂ H).map_add h₁ h₂
    · simp only [map_add, add_smul]
      rfl
  map_smul' c h := by
    ext
    · exact (SymmetricAlgebra.ι ℂ H).map_smul c h
    · simp only [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply]
      rfl

private def bosonLift {H : Type*} [AddCommGroup H] [Module ℂ H] (ℓ : H →ₗ[ℂ] ℂ) :
    SymmetricAlgebra ℂ H →ₐ[ℂ] BosonDerivPair (SymmetricAlgebra ℂ H) :=
  SymmetricAlgebra.lift (bosonLiftMap ℓ)

private theorem bosonLift_fst {H : Type*} [AddCommGroup H] [Module ℂ H] (ℓ : H →ₗ[ℂ] ℂ)
    (p : SymmetricAlgebra ℂ H) : (bosonLift ℓ p).fst = p := by
  have hcomp : bosonDerivFstHom.comp (bosonLift ℓ) = AlgHom.id ℂ (SymmetricAlgebra ℂ H) := by
    apply SymmetricAlgebra.algHom_ext
    ext h
    simp [bosonLift, bosonDerivFstHom, bosonLiftMap]
  exact congrArg (fun F ↦ F p) hcomp

private def bosonAnnihilateOp {H : Type*} [AddCommGroup H] [Module ℂ H] (ℓ : H →ₗ[ℂ] ℂ) :
    Module.End ℂ (SymmetricAlgebra ℂ H) where
  toFun p := (bosonLift ℓ p).snd
  map_add' p q := by rw [map_add]; rfl
  map_smul' c p := by rw [map_smul]; rfl

private theorem bosonAnnihilateOp_algebraMap {H : Type*} [AddCommGroup H] [Module ℂ H]
    (ℓ : H →ₗ[ℂ] ℂ) (c : ℂ) :
    bosonAnnihilateOp ℓ (algebraMap ℂ (SymmetricAlgebra ℂ H) c) = 0 := by
  change (bosonLift ℓ (algebraMap ℂ _ c)).snd = 0
  rw [AlgHom.commutes]
  rfl

private theorem bosonAnnihilateOp_one {H : Type*} [AddCommGroup H] [Module ℂ H]
    (ℓ : H →ₗ[ℂ] ℂ) : bosonAnnihilateOp ℓ 1 = 0 := by
  simpa using bosonAnnihilateOp_algebraMap ℓ 1

private theorem bosonAnnihilateOp_ι {H : Type*} [AddCommGroup H] [Module ℂ H]
    (ℓ : H →ₗ[ℂ] ℂ) (h : H) :
    bosonAnnihilateOp ℓ (SymmetricAlgebra.ι ℂ H h) = ℓ h • (1 : SymmetricAlgebra ℂ H) := by
  change (SymmetricAlgebra.lift (bosonLiftMap ℓ) (SymmetricAlgebra.ι ℂ H h)).snd = _
  rw [SymmetricAlgebra.lift_ι_apply]
  rfl

private theorem bosonAnnihilateOp_mul {H : Type*} [AddCommGroup H] [Module ℂ H]
    (ℓ : H →ₗ[ℂ] ℂ) (p q : SymmetricAlgebra ℂ H) :
    bosonAnnihilateOp ℓ (p * q) =
      p * bosonAnnihilateOp ℓ q + bosonAnnihilateOp ℓ p * q := by
  change (bosonLift ℓ (p * q)).snd = _
  rw [map_mul]
  change (bosonLift ℓ p).fst * (bosonLift ℓ q).snd +
    (bosonLift ℓ p).snd * (bosonLift ℓ q).fst = _
  rw [bosonLift_fst, bosonLift_fst]
  rfl

private theorem bosonAnnihilateOp_ι_mul {H : Type*} [AddCommGroup H] [Module ℂ H]
    (ℓ : H →ₗ[ℂ] ℂ) (h : H) (p : SymmetricAlgebra ℂ H) :
    bosonAnnihilateOp ℓ (SymmetricAlgebra.ι ℂ H h * p) =
      ℓ h • p + SymmetricAlgebra.ι ℂ H h * bosonAnnihilateOp ℓ p := by
  rw [bosonAnnihilateOp_mul, bosonAnnihilateOp_ι, smul_mul_assoc, one_mul, add_comm]

private def bosonAnnihilate {H : Type*} [AddCommGroup H] [Module ℂ H] :
    (H →ₗ[ℂ] ℂ) →ₗ[ℂ] Module.End ℂ (SymmetricAlgebra ℂ H) where
  toFun := bosonAnnihilateOp
  map_add' ℓ₁ ℓ₂ := by
    ext p
    induction p using SymmetricAlgebra.induction with
    | algebraMap c => simp [bosonAnnihilateOp_algebraMap]
    | ι h => simp [bosonAnnihilateOp_ι, add_smul]
    | mul a b ha hb =>
      simp only [LinearMap.add_apply, bosonAnnihilateOp_mul] at ha hb ⊢
      rw [ha, hb, mul_add, add_mul]
      abel
    | add a b ha hb =>
      simp only [LinearMap.add_apply, map_add] at ha hb ⊢
      rw [ha, hb]
  map_smul' c ℓ := by
    ext p
    induction p using SymmetricAlgebra.induction with
    | algebraMap r => simp [bosonAnnihilateOp_algebraMap]
    | ι h => simp [bosonAnnihilateOp_ι, mul_smul]
    | mul a b ha hb =>
      simp only [LinearMap.smul_apply, RingHom.id_apply, bosonAnnihilateOp_mul] at ha hb ⊢
      rw [ha, hb, mul_smul_comm, smul_mul_assoc, smul_add]
    | add a b ha hb =>
      simp only [LinearMap.smul_apply, RingHom.id_apply, map_add] at ha hb ⊢
      rw [ha, hb]

private def bosonCreate {H : Type*} [AddCommGroup H] [Module ℂ H] :
    H →ₗ[ℂ] Module.End ℂ (SymmetricAlgebra ℂ H) where
  toFun h := LinearMap.mulLeft ℂ (SymmetricAlgebra.ι ℂ H h)
  map_add' h₁ h₂ := by
    ext p
    simp [map_add, add_mul]
  map_smul' c h := by
    ext p
    simp [map_smul]

private def symAlgHom {H : Type*} [AddCommGroup H] [Module ℂ H] (f : H →ₗ[ℂ] H) :
    SymmetricAlgebra ℂ H →ₐ[ℂ] SymmetricAlgebra ℂ H :=
  SymmetricAlgebra.lift (SymmetricAlgebra.ι ℂ H ∘ₗ f)

private theorem symAlgHom_id {H : Type*} [AddCommGroup H] [Module ℂ H] :
    symAlgHom (LinearMap.id : H →ₗ[ℂ] H) = AlgHom.id ℂ (SymmetricAlgebra ℂ H) := by
  apply SymmetricAlgebra.algHom_ext
  ext h
  simp [symAlgHom]

private theorem symAlgHom_comp {H : Type*} [AddCommGroup H] [Module ℂ H] (g f : H →ₗ[ℂ] H) :
    (symAlgHom g).comp (symAlgHom f) = symAlgHom (g ∘ₗ f) := by
  apply SymmetricAlgebra.algHom_ext
  ext h
  simp [symAlgHom]

private def symEquivUnit {H : Type*} [AddCommGroup H] [Module ℂ H] :
    (H ≃ₗ[ℂ] H) →* (Module.End ℂ (SymmetricAlgebra ℂ H))ˣ where
  toFun U :=
    { val := (symAlgHom U.toLinearMap).toLinearMap
      inv := (symAlgHom U.symm.toLinearMap).toLinearMap
      val_inv := by
        ext p
        change symAlgHom U.toLinearMap (symAlgHom U.symm.toLinearMap p) = p
        have h : (symAlgHom U.toLinearMap).comp (symAlgHom U.symm.toLinearMap) =
            AlgHom.id ℂ _ := by
          rw [symAlgHom_comp, U.comp_symm, symAlgHom_id]
        exact congrArg (fun F ↦ F p) h
      inv_val := by
        ext p
        change symAlgHom U.symm.toLinearMap (symAlgHom U.toLinearMap p) = p
        have h : (symAlgHom U.symm.toLinearMap).comp (symAlgHom U.toLinearMap) =
            AlgHom.id ℂ _ := by
          rw [symAlgHom_comp, U.symm_comp, symAlgHom_id]
        exact congrArg (fun F ↦ F p) h }
  map_one' := by
    ext p
    change symAlgHom (LinearMap.id : H →ₗ[ℂ] H) p = p
    rw [symAlgHom_id]
    rfl
  map_mul' U V := by
    ext p
    change symAlgHom (U.toLinearMap.comp V.toLinearMap) p =
      symAlgHom U.toLinearMap (symAlgHom V.toLinearMap p)
    rw [← symAlgHom_comp]
    rfl

/-! ### 4. Fermionic Creation, Annihilation, and Equivalence Lift -/

private def extInvolution {H : Type*} [AddCommGroup H] [Module ℂ H] :
    ExteriorAlgebra ℂ H →ₐ[ℂ] ExteriorAlgebra ℂ H :=
  ExteriorAlgebra.lift ℂ
    ⟨-ExteriorAlgebra.ι ℂ, fun h ↦ by simp⟩

@[simp]
private theorem extInvolution_ι {H : Type*} [AddCommGroup H] [Module ℂ H] (h : H) :
    extInvolution (ExteriorAlgebra.ι ℂ h) = -ExteriorAlgebra.ι ℂ h := by
  simp [extInvolution]

private theorem extInvolution_involutive {H : Type*} [AddCommGroup H] [Module ℂ H]
    (p : ExteriorAlgebra ℂ H) : extInvolution (extInvolution p) = p := by
  have hcomp : extInvolution.comp (extInvolution (H := H)) =
      AlgHom.id ℂ (ExteriorAlgebra ℂ H) := by
    apply ExteriorAlgebra.hom_ext
    ext h
    simp
  exact congrArg (fun F ↦ F p) hcomp

private structure FermionDerivPair (H : Type*) [AddCommGroup H] [Module ℂ H] where
  fst : ExteriorAlgebra ℂ H
  snd : ExteriorAlgebra ℂ H

@[ext]
private theorem fermionDerivPair_ext {H : Type*} [AddCommGroup H] [Module ℂ H]
    {x y : FermionDerivPair H} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; simp_all

private instance instZeroFermionDerivPair {H : Type*} [AddCommGroup H] [Module ℂ H] :
    Zero (FermionDerivPair H) :=
  ⟨⟨0, 0⟩⟩

private instance instOneFermionDerivPair {H : Type*} [AddCommGroup H] [Module ℂ H] :
    One (FermionDerivPair H) :=
  ⟨⟨1, 0⟩⟩

private instance instAddFermionDerivPair {H : Type*} [AddCommGroup H] [Module ℂ H] :
    Add (FermionDerivPair H) :=
  ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

private instance instNegFermionDerivPair {H : Type*} [AddCommGroup H] [Module ℂ H] :
    Neg (FermionDerivPair H) :=
  ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

private instance instSubFermionDerivPair {H : Type*} [AddCommGroup H] [Module ℂ H] :
    Sub (FermionDerivPair H) :=
  ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

private instance instMulFermionDerivPair {H : Type*} [AddCommGroup H] [Module ℂ H] :
    Mul (FermionDerivPair H) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst, extInvolution x.fst * y.snd + x.snd * y.fst⟩⟩

private instance instSMulFermionDerivPair {H : Type*} [AddCommGroup H] [Module ℂ H] :
    SMul ℂ (FermionDerivPair H) :=
  ⟨fun c x ↦ ⟨c • x.fst, c • x.snd⟩⟩

private instance instRingFermionDerivPair {H : Type*} [AddCommGroup H] [Module ℂ H] :
    Ring (FermionDerivPair H) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul n a := ⟨n • a.fst, n • a.snd⟩
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  zsmul z a := ⟨z • a.fst, z • a.snd⟩
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by
    ext
    · change ((n + 1 : ℕ) : ℤ) • a.fst = (n : ℤ) • a.fst + a.fst
      rw [Nat.cast_succ, add_zsmul, one_zsmul]
    · change ((n + 1 : ℕ) : ℤ) • a.snd = (n : ℤ) • a.snd + a.snd
      rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n a := by
    ext
    · change Int.negSucc n • a.fst = -(((n + 1 : ℕ) : ℤ) • a.fst)
      rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ]
    · change Int.negSucc n • a.snd = -(((n + 1 : ℕ) : ℤ) • a.snd)
      rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ]
  add_comm a b := by ext <;> exact add_comm _ _
  left_distrib a b c := by
    ext
    · exact mul_add _ _ _
    · change extInvolution a.fst * (b.snd + c.snd) + a.snd * (b.fst + c.fst) =
        (extInvolution a.fst * b.snd + a.snd * b.fst) +
          (extInvolution a.fst * c.snd + a.snd * c.fst)
      rw [mul_add, mul_add]
      abel
  right_distrib a b c := by
    ext
    · exact add_mul _ _ _
    · change extInvolution (a.fst + b.fst) * c.snd + (a.snd + b.snd) * c.fst =
        (extInvolution a.fst * c.snd + a.snd * c.fst) +
          (extInvolution b.fst * c.snd + b.snd * c.fst)
      rw [map_add, add_mul, add_mul]
      abel
  zero_mul a := by
    ext
    · exact zero_mul _
    · change extInvolution (0 : ExteriorAlgebra ℂ H) * a.snd + 0 * a.fst = 0
      simp
  mul_zero a := by
    ext
    · exact mul_zero _
    · change extInvolution a.fst * (0 : ExteriorAlgebra ℂ H) + a.snd * 0 = 0
      simp
  mul_assoc a b c := by
    ext
    · exact mul_assoc _ _ _
    · change extInvolution (a.fst * b.fst) * c.snd +
          (extInvolution a.fst * b.snd + a.snd * b.fst) * c.fst =
        extInvolution a.fst * (extInvolution b.fst * c.snd + b.snd * c.fst) +
          a.snd * (b.fst * c.fst)
      rw [map_mul, add_mul, mul_add, mul_assoc, mul_assoc, mul_assoc, add_assoc]
  one_mul a := by
    ext
    · exact one_mul _
    · change extInvolution (1 : ExteriorAlgebra ℂ H) * a.snd + 0 * a.fst = a.snd
      simp
  mul_one a := by
    ext
    · exact mul_one _
    · change extInvolution a.fst * (0 : ExteriorAlgebra ℂ H) + a.snd * 1 = a.snd
      simp
  natCast n := ⟨n, 0⟩
  natCast_zero := by
    ext
    · exact Nat.cast_zero
    · change (0 : ExteriorAlgebra ℂ H) = 0; rfl
  natCast_succ n := by
    ext
    · exact Nat.cast_succ n
    · change (0 : ExteriorAlgebra ℂ H) = 0 + 0; simp
  intCast z := ⟨z, 0⟩
  intCast_ofNat n := by
    ext
    · exact Int.cast_natCast n
    · rfl
  intCast_negSucc n := by
    ext
    · exact Int.cast_negSucc n
    · change (0 : ExteriorAlgebra ℂ H) = -0; simp

private instance instAlgebraFermionDerivPair {H : Type*} [AddCommGroup H] [Module ℂ H] :
    Algebra ℂ (FermionDerivPair H) where
  algebraMap :=
    { toFun := fun c ↦ ⟨algebraMap ℂ (ExteriorAlgebra ℂ H) c, 0⟩
      map_one' := by
        ext
        · exact map_one _
        · change (0 : ExteriorAlgebra ℂ H) = 0; rfl
      map_mul' := fun x y ↦ by
        ext
        · exact map_mul _ _ _
        · change (0 : ExteriorAlgebra ℂ H) =
            extInvolution (algebraMap ℂ (ExteriorAlgebra ℂ H) x) * 0 +
              0 * algebraMap ℂ (ExteriorAlgebra ℂ H) y
          simp
      map_zero' := by
        ext
        · exact map_zero _
        · change (0 : ExteriorAlgebra ℂ H) = 0; rfl
      map_add' := fun x y ↦ by
        ext
        · exact map_add _ _ _
        · change (0 : ExteriorAlgebra ℂ H) = 0 + 0; simp }
  commutes' c x := by
    ext
    · exact Algebra.commutes c x.fst
    · change extInvolution (algebraMap ℂ (ExteriorAlgebra ℂ H) c) * x.snd + 0 * x.fst =
        extInvolution x.fst * 0 + x.snd * algebraMap ℂ (ExteriorAlgebra ℂ H) c
      rw [AlgHom.commutes, mul_zero, zero_mul, add_zero, zero_add, Algebra.commutes c x.snd]
  smul_def' c x := by
    ext
    · exact Algebra.smul_def c x.fst
    · change c • x.snd =
        extInvolution (algebraMap ℂ (ExteriorAlgebra ℂ H) c) * x.snd + 0 * x.fst
      rw [AlgHom.commutes, zero_mul, add_zero, Algebra.smul_def c x.snd]

private def fermionDerivFstHom {H : Type*} [AddCommGroup H] [Module ℂ H] :
    FermionDerivPair H →ₐ[ℂ] ExteriorAlgebra ℂ H where
  toFun x := x.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def fermionLiftMap {H : Type*} [AddCommGroup H] [Module ℂ H] (ℓ : H →ₗ[ℂ] ℂ) :
    H →ₗ[ℂ] FermionDerivPair H where
  toFun h := ⟨ExteriorAlgebra.ι ℂ h, ℓ h • (1 : ExteriorAlgebra ℂ H)⟩
  map_add' h₁ h₂ := by
    ext
    · exact (ExteriorAlgebra.ι ℂ).map_add h₁ h₂
    · simp only [map_add, add_smul]
      rfl
  map_smul' c h := by
    ext
    · exact (ExteriorAlgebra.ι ℂ).map_smul c h
    · simp only [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply]
      rfl

private theorem fermionLiftMap_sq_zero {H : Type*} [AddCommGroup H] [Module ℂ H]
    (ℓ : H →ₗ[ℂ] ℂ) (h : H) : fermionLiftMap ℓ h * fermionLiftMap ℓ h = 0 := by
  ext
  · change ExteriorAlgebra.ι ℂ h * ExteriorAlgebra.ι ℂ h = 0
    exact ExteriorAlgebra.ι_sq_zero h
  · change extInvolution (ExteriorAlgebra.ι ℂ h) * (ℓ h • (1 : ExteriorAlgebra ℂ H)) +
      (ℓ h • (1 : ExteriorAlgebra ℂ H)) * ExteriorAlgebra.ι ℂ h = 0
    rw [extInvolution_ι, neg_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, neg_add_cancel]

private def fermionLift {H : Type*} [AddCommGroup H] [Module ℂ H] (ℓ : H →ₗ[ℂ] ℂ) :
    ExteriorAlgebra ℂ H →ₐ[ℂ] FermionDerivPair H :=
  ExteriorAlgebra.lift ℂ ⟨fermionLiftMap ℓ, fermionLiftMap_sq_zero ℓ⟩

private theorem fermionLift_fst {H : Type*} [AddCommGroup H] [Module ℂ H] (ℓ : H →ₗ[ℂ] ℂ)
    (p : ExteriorAlgebra ℂ H) : (fermionLift ℓ p).fst = p := by
  have hcomp : fermionDerivFstHom.comp (fermionLift ℓ) = AlgHom.id ℂ (ExteriorAlgebra ℂ H) := by
    apply ExteriorAlgebra.hom_ext
    ext h
    simp [fermionLift, fermionDerivFstHom, fermionLiftMap]
  exact congrArg (fun F ↦ F p) hcomp

private def fermionAnnihilateOp {H : Type*} [AddCommGroup H] [Module ℂ H] (ℓ : H →ₗ[ℂ] ℂ) :
    Module.End ℂ (ExteriorAlgebra ℂ H) where
  toFun p := (fermionLift ℓ p).snd
  map_add' p q := by rw [map_add]; rfl
  map_smul' c p := by rw [map_smul]; rfl

private theorem fermionAnnihilateOp_algebraMap {H : Type*} [AddCommGroup H] [Module ℂ H]
    (ℓ : H →ₗ[ℂ] ℂ) (c : ℂ) :
    fermionAnnihilateOp ℓ (algebraMap ℂ (ExteriorAlgebra ℂ H) c) = 0 := by
  change (fermionLift ℓ (algebraMap ℂ _ c)).snd = 0
  rw [AlgHom.commutes]
  rfl

private theorem fermionAnnihilateOp_one {H : Type*} [AddCommGroup H] [Module ℂ H]
    (ℓ : H →ₗ[ℂ] ℂ) : fermionAnnihilateOp ℓ 1 = 0 := by
  simpa using fermionAnnihilateOp_algebraMap ℓ 1

private theorem fermionAnnihilateOp_ι {H : Type*} [AddCommGroup H] [Module ℂ H]
    (ℓ : H →ₗ[ℂ] ℂ) (h : H) :
    fermionAnnihilateOp ℓ (ExteriorAlgebra.ι ℂ h) = ℓ h • (1 : ExteriorAlgebra ℂ H) := by
  change (ExteriorAlgebra.lift ℂ ⟨fermionLiftMap ℓ, fermionLiftMap_sq_zero ℓ⟩
    (ExteriorAlgebra.ι ℂ h)).snd = _
  rw [ExteriorAlgebra.lift_ι_apply]
  rfl

private theorem fermionAnnihilateOp_mul {H : Type*} [AddCommGroup H] [Module ℂ H]
    (ℓ : H →ₗ[ℂ] ℂ) (p q : ExteriorAlgebra ℂ H) :
    fermionAnnihilateOp ℓ (p * q) =
      extInvolution p * fermionAnnihilateOp ℓ q + fermionAnnihilateOp ℓ p * q := by
  change (fermionLift ℓ (p * q)).snd = _
  rw [map_mul]
  change extInvolution (fermionLift ℓ p).fst * (fermionLift ℓ q).snd +
    (fermionLift ℓ p).snd * (fermionLift ℓ q).fst = _
  rw [fermionLift_fst, fermionLift_fst]
  rfl

private theorem fermionAnnihilateOp_ι_mul {H : Type*} [AddCommGroup H] [Module ℂ H]
    (ℓ : H →ₗ[ℂ] ℂ) (h : H) (p : ExteriorAlgebra ℂ H) :
    fermionAnnihilateOp ℓ (ExteriorAlgebra.ι ℂ h * p) =
      ℓ h • p - ExteriorAlgebra.ι ℂ h * fermionAnnihilateOp ℓ p := by
  rw [fermionAnnihilateOp_mul, extInvolution_ι, fermionAnnihilateOp_ι, neg_mul, smul_mul_assoc,
    one_mul, add_comm, ← sub_eq_add_neg]

private theorem fermionAnnihilateOp_extInvolution {H : Type*} [AddCommGroup H] [Module ℂ H]
    (ℓ : H →ₗ[ℂ] ℂ) (p : ExteriorAlgebra ℂ H) :
    fermionAnnihilateOp ℓ (extInvolution p) = -extInvolution (fermionAnnihilateOp ℓ p) := by
  induction p using ExteriorAlgebra.induction with
  | algebraMap c =>
    rw [AlgHom.commutes, fermionAnnihilateOp_algebraMap, map_zero, neg_zero]
  | ι h =>
    rw [extInvolution_ι, map_neg, fermionAnnihilateOp_ι, map_smul, map_one]
  | mul a b ha hb =>
    rw [map_mul, fermionAnnihilateOp_mul, extInvolution_involutive, ha, hb,
      fermionAnnihilateOp_mul, map_add, map_mul, map_mul, extInvolution_involutive]
    simp only [mul_neg, neg_mul, neg_add]
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, map_add, map_add, neg_add]

private def fermionAnnihilate {H : Type*} [AddCommGroup H] [Module ℂ H] :
    (H →ₗ[ℂ] ℂ) →ₗ[ℂ] Module.End ℂ (ExteriorAlgebra ℂ H) where
  toFun := fermionAnnihilateOp
  map_add' ℓ₁ ℓ₂ := by
    ext p
    induction p using ExteriorAlgebra.induction with
    | algebraMap c => simp [fermionAnnihilateOp_algebraMap]
    | ι h => simp [fermionAnnihilateOp_ι, add_smul]
    | mul a b ha hb =>
      simp only [LinearMap.add_apply, fermionAnnihilateOp_mul] at ha hb ⊢
      rw [ha, hb, mul_add, add_mul]
      abel
    | add a b ha hb =>
      simp only [LinearMap.add_apply, map_add] at ha hb ⊢
      rw [ha, hb]
  map_smul' c ℓ := by
    ext p
    induction p using ExteriorAlgebra.induction with
    | algebraMap r => simp [fermionAnnihilateOp_algebraMap]
    | ι h => simp [fermionAnnihilateOp_ι, mul_smul]
    | mul a b ha hb =>
      simp only [LinearMap.smul_apply, RingHom.id_apply, fermionAnnihilateOp_mul] at ha hb ⊢
      rw [ha, hb, mul_smul_comm, smul_mul_assoc, smul_add]
    | add a b ha hb =>
      simp only [LinearMap.smul_apply, RingHom.id_apply, map_add] at ha hb ⊢
      rw [ha, hb]

private def fermionCreate {H : Type*} [AddCommGroup H] [Module ℂ H] :
    H →ₗ[ℂ] Module.End ℂ (ExteriorAlgebra ℂ H) where
  toFun h := LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ h)
  map_add' h₁ h₂ := by
    ext p
    simp [map_add, add_mul]
  map_smul' c h := by
    ext p
    simp [map_smul]

private def extAlgHom {H : Type*} [AddCommGroup H] [Module ℂ H] (f : H →ₗ[ℂ] H) :
    ExteriorAlgebra ℂ H →ₐ[ℂ] ExteriorAlgebra ℂ H :=
  ExteriorAlgebra.lift ℂ
    ⟨ExteriorAlgebra.ι ℂ ∘ₗ f, fun h ↦ ExteriorAlgebra.ι_sq_zero (f h)⟩

private theorem extAlgHom_id {H : Type*} [AddCommGroup H] [Module ℂ H] :
    extAlgHom (LinearMap.id : H →ₗ[ℂ] H) = AlgHom.id ℂ (ExteriorAlgebra ℂ H) := by
  apply ExteriorAlgebra.hom_ext
  ext h
  simp [extAlgHom]

private theorem extAlgHom_comp {H : Type*} [AddCommGroup H] [Module ℂ H] (g f : H →ₗ[ℂ] H) :
    (extAlgHom g).comp (extAlgHom f) = extAlgHom (g ∘ₗ f) := by
  apply ExteriorAlgebra.hom_ext
  ext h
  simp [extAlgHom]

private theorem extAlgHom_comm_extInvolution {H : Type*} [AddCommGroup H] [Module ℂ H]
    (f : H →ₗ[ℂ] H) (p : ExteriorAlgebra ℂ H) :
    extAlgHom f (extInvolution p) = extInvolution (extAlgHom f p) := by
  have hcomp : (extAlgHom f).comp extInvolution = extInvolution.comp (extAlgHom f) := by
    apply ExteriorAlgebra.hom_ext
    ext h
    simp [extAlgHom]
  exact congrArg (fun F ↦ F p) hcomp

private def extEquivUnit {H : Type*} [AddCommGroup H] [Module ℂ H] :
    (H ≃ₗ[ℂ] H) →* (Module.End ℂ (ExteriorAlgebra ℂ H))ˣ where
  toFun U :=
    { val := (extAlgHom U.toLinearMap).toLinearMap
      inv := (extAlgHom U.symm.toLinearMap).toLinearMap
      val_inv := by
        ext p
        change extAlgHom U.toLinearMap (extAlgHom U.symm.toLinearMap p) = p
        have h : (extAlgHom U.toLinearMap).comp (extAlgHom U.symm.toLinearMap) =
            AlgHom.id ℂ _ := by
          rw [extAlgHom_comp, U.comp_symm, extAlgHom_id]
        exact congrArg (fun F ↦ F p) h
      inv_val := by
        ext p
        change extAlgHom U.symm.toLinearMap (extAlgHom U.toLinearMap p) = p
        have h : (extAlgHom U.symm.toLinearMap).comp (extAlgHom U.toLinearMap) =
            AlgHom.id ℂ _ := by
          rw [extAlgHom_comp, U.symm_comp, extAlgHom_id]
        exact congrArg (fun F ↦ F p) h }
  map_one' := by
    ext p
    change extAlgHom (LinearMap.id : H →ₗ[ℂ] H) p = p
    rw [extAlgHom_id]
    rfl
  map_mul' U V := by
    ext p
    change extAlgHom (U.toLinearMap.comp V.toLinearMap) p =
      extAlgHom U.toLinearMap (extAlgHom V.toLinearMap p)
    rw [← extAlgHom_comp]
    rfl

/-! ### 5. Creation, Annihilation, CCR/CAR, and Equivalence Conjugation -/

/-- Creation operator map `h ↦ a†(h)` on `FockSpace H isBoson`. -/
def fockCreate {H : Type*} [AddCommGroup H] [Module ℂ H] (isBoson : Bool) :
    H →ₗ[ℂ] FockAlg H isBoson :=
  Bool.rec (motive := fun b ↦ H →ₗ[ℂ] FockAlg H b) fermionCreate bosonCreate isBoson

theorem fockCreate_true_eq {H : Type*} [AddCommGroup H] [Module ℂ H] (h : H) :
    fockCreate true h = LinearMap.mulLeft ℂ (SymmetricAlgebra.ι ℂ H h) := by
  rfl

theorem fockCreate_false_eq {H : Type*} [AddCommGroup H] [Module ℂ H] (h : H) :
    fockCreate false h = LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ h) := by
  rfl

theorem fockCreate_true_apply {H : Type*} [AddCommGroup H] [Module ℂ H] (h : H)
    (p : SymmetricAlgebra ℂ H) :
    fockCreate true h p = SymmetricAlgebra.ι ℂ H h * p := by
  rfl

theorem fockCreate_false_apply {H : Type*} [AddCommGroup H] [Module ℂ H] (h : H)
    (p : ExteriorAlgebra ℂ H) :
    fockCreate false h p = ExteriorAlgebra.ι ℂ h * p := by
  rfl

/-- Annihilation operator map `ℓ ↦ a(ℓ)` on `FockSpace H isBoson` for linear functionals
`ℓ : H →ₗ[ℂ] ℂ`. -/
def fockAnnihilate {H : Type*} [AddCommGroup H] [Module ℂ H] (isBoson : Bool) :
    (H →ₗ[ℂ] ℂ) →ₗ[ℂ] FockAlg H isBoson :=
  Bool.rec (motive := fun b ↦ (H →ₗ[ℂ] ℂ) →ₗ[ℂ] FockAlg H b)
    fermionAnnihilate bosonAnnihilate isBoson

theorem fockAnnihilate_true_one {H : Type*} [AddCommGroup H] [Module ℂ H] (ℓ : H →ₗ[ℂ] ℂ) :
    fockAnnihilate true ℓ (1 : SymmetricAlgebra ℂ H) = 0 :=
  bosonAnnihilateOp_one ℓ

theorem fockAnnihilate_false_one {H : Type*} [AddCommGroup H] [Module ℂ H] (ℓ : H →ₗ[ℂ] ℂ) :
    fockAnnihilate false ℓ (1 : ExteriorAlgebra ℂ H) = 0 :=
  fermionAnnihilateOp_one ℓ

theorem fockAnnihilate_true_ι {H : Type*} [AddCommGroup H] [Module ℂ H] (ℓ : H →ₗ[ℂ] ℂ)
    (h : H) :
    fockAnnihilate true ℓ (SymmetricAlgebra.ι ℂ H h) = ℓ h • (1 : SymmetricAlgebra ℂ H) :=
  bosonAnnihilateOp_ι ℓ h

theorem fockAnnihilate_false_ι {H : Type*} [AddCommGroup H] [Module ℂ H] (ℓ : H →ₗ[ℂ] ℂ)
    (h : H) :
    fockAnnihilate false ℓ (ExteriorAlgebra.ι ℂ h) = ℓ h • (1 : ExteriorAlgebra ℂ H) :=
  fermionAnnihilateOp_ι ℓ h

theorem fockAnnihilate_true_mul {H : Type*} [AddCommGroup H] [Module ℂ H] (ℓ : H →ₗ[ℂ] ℂ)
    (p q : SymmetricAlgebra ℂ H) :
    fockAnnihilate true ℓ (p * q) =
      p * fockAnnihilate true ℓ q + fockAnnihilate true ℓ p * q :=
  bosonAnnihilateOp_mul ℓ p q

theorem fockAnnihilate_true_ι_mul {H : Type*} [AddCommGroup H] [Module ℂ H] (ℓ : H →ₗ[ℂ] ℂ)
    (h : H) (p : SymmetricAlgebra ℂ H) :
    fockAnnihilate true ℓ (SymmetricAlgebra.ι ℂ H h * p) =
      ℓ h • p + SymmetricAlgebra.ι ℂ H h * fockAnnihilate true ℓ p :=
  bosonAnnihilateOp_ι_mul ℓ h p

theorem fockAnnihilate_false_ι_mul {H : Type*} [AddCommGroup H] [Module ℂ H] (ℓ : H →ₗ[ℂ] ℂ)
    (h : H) (p : ExteriorAlgebra ℂ H) :
    fockAnnihilate false ℓ (ExteriorAlgebra.ι ℂ h * p) =
      ℓ h • p - ExteriorAlgebra.ι ℂ h * fockAnnihilate false ℓ p :=
  fermionAnnihilateOp_ι_mul ℓ h p

/-- Creation operators graded-commute: `[a†(h₁), a†(h₂)]_∓ = 0`. -/
theorem gradedBracket_fockCreate_fockCreate {H : Type*} [AddCommGroup H] [Module ℂ H]
    (isBoson : Bool) (h₁ h₂ : H) :
    gradedBracket (fockSign isBoson) (fockCreate isBoson h₁) (fockCreate isBoson h₂) = 0 := by
  cases isBoson
  · rw [fockSign_false, gradedBracket_fermion]
    ext p
    simp only [LinearMap.add_apply, LinearMap.zero_apply, mul_apply_eq_comp]
    change ExteriorAlgebra.ι ℂ h₁ * (ExteriorAlgebra.ι ℂ h₂ * p) +
        ExteriorAlgebra.ι ℂ h₂ * (ExteriorAlgebra.ι ℂ h₁ * p) = (0 : ExteriorAlgebra ℂ H)
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ExteriorAlgebra.ι_add_mul_swap, zero_mul]
  · rw [fockSign_true, gradedBracket_boson]
    ext p
    simp only [LinearMap.sub_apply, LinearMap.zero_apply, mul_apply_eq_comp]
    change SymmetricAlgebra.ι ℂ H h₁ * (SymmetricAlgebra.ι ℂ H h₂ * p) -
        SymmetricAlgebra.ι ℂ H h₂ * (SymmetricAlgebra.ι ℂ H h₁ * p) = (0 : SymmetricAlgebra ℂ H)
    rw [← mul_assoc, ← mul_assoc, mul_comm (SymmetricAlgebra.ι ℂ H h₁), sub_self]

/-- Annihilation operators graded-commute: `[a(ℓ₁), a(ℓ₂)]_∓ = 0`. -/
theorem gradedBracket_fockAnnihilate_fockAnnihilate {H : Type*} [AddCommGroup H] [Module ℂ H]
    (isBoson : Bool) (ℓ₁ ℓ₂ : H →ₗ[ℂ] ℂ) :
    gradedBracket (fockSign isBoson) (fockAnnihilate isBoson ℓ₁)
      (fockAnnihilate isBoson ℓ₂) = 0 := by
  cases isBoson
  · rw [fockSign_false, gradedBracket_fermion]
    ext p
    simp only [LinearMap.add_apply, LinearMap.zero_apply, mul_apply_eq_comp]
    change fermionAnnihilateOp ℓ₁ (fermionAnnihilateOp ℓ₂ p) +
      fermionAnnihilateOp ℓ₂ (fermionAnnihilateOp ℓ₁ p) = 0
    induction p using ExteriorAlgebra.induction with
    | algebraMap c =>
      rw [fermionAnnihilateOp_algebraMap, fermionAnnihilateOp_algebraMap, map_zero, map_zero,
        add_zero]
    | ι h =>
      rw [fermionAnnihilateOp_ι, fermionAnnihilateOp_ι, map_smul, map_smul,
        fermionAnnihilateOp_one, fermionAnnihilateOp_one]; simp
    | mul a b ha hb =>
      rw [fermionAnnihilateOp_mul, fermionAnnihilateOp_mul, map_add, map_add,
        fermionAnnihilateOp_mul, fermionAnnihilateOp_mul, fermionAnnihilateOp_mul,
        fermionAnnihilateOp_mul, extInvolution_involutive,
        fermionAnnihilateOp_extInvolution, fermionAnnihilateOp_extInvolution]
      have hmid :
          (a * fermionAnnihilateOp ℓ₁ (fermionAnnihilateOp ℓ₂ b) +
            (-extInvolution (fermionAnnihilateOp ℓ₁ a)) * fermionAnnihilateOp ℓ₂ b +
            (extInvolution (fermionAnnihilateOp ℓ₂ a) * fermionAnnihilateOp ℓ₁ b +
              fermionAnnihilateOp ℓ₁ (fermionAnnihilateOp ℓ₂ a) * b)) +
          (a * fermionAnnihilateOp ℓ₂ (fermionAnnihilateOp ℓ₁ b) +
            (-extInvolution (fermionAnnihilateOp ℓ₂ a)) * fermionAnnihilateOp ℓ₁ b +
            (extInvolution (fermionAnnihilateOp ℓ₁ a) * fermionAnnihilateOp ℓ₂ b +
              fermionAnnihilateOp ℓ₂ (fermionAnnihilateOp ℓ₁ a) * b)) = 0 := by
        calc _ = a *
                (fermionAnnihilateOp ℓ₁ (fermionAnnihilateOp ℓ₂ b) +
                  fermionAnnihilateOp ℓ₂ (fermionAnnihilateOp ℓ₁ b)) +
              (fermionAnnihilateOp ℓ₁ (fermionAnnihilateOp ℓ₂ a) +
                fermionAnnihilateOp ℓ₂ (fermionAnnihilateOp ℓ₁ a)) * b := by
                simp only [mul_add, add_mul, neg_mul]
                abel
          _ = 0 := by rw [ha, hb, mul_zero, zero_mul, add_zero]
      exact hmid
    | add a b ha hb =>
      simp only [map_add] at ha hb ⊢
      calc _ = (fermionAnnihilateOp ℓ₁ (fermionAnnihilateOp ℓ₂ a) +
              fermionAnnihilateOp ℓ₂ (fermionAnnihilateOp ℓ₁ a)) +
            (fermionAnnihilateOp ℓ₁ (fermionAnnihilateOp ℓ₂ b) +
              fermionAnnihilateOp ℓ₂ (fermionAnnihilateOp ℓ₁ b)) := by abel
        _ = 0 := by rw [ha, hb, add_zero]
  · rw [fockSign_true, gradedBracket_boson]
    ext p
    simp only [LinearMap.sub_apply, LinearMap.zero_apply, mul_apply_eq_comp]
    change bosonAnnihilateOp ℓ₁ (bosonAnnihilateOp ℓ₂ p) -
      bosonAnnihilateOp ℓ₂ (bosonAnnihilateOp ℓ₁ p) = 0
    rw [sub_eq_zero]
    induction p using SymmetricAlgebra.induction with
    | algebraMap c =>
      rw [bosonAnnihilateOp_algebraMap, bosonAnnihilateOp_algebraMap, map_zero, map_zero]
    | ι h =>
      rw [bosonAnnihilateOp_ι, bosonAnnihilateOp_ι, map_smul, map_smul,
        bosonAnnihilateOp_one, bosonAnnihilateOp_one]; simp
    | mul a b ha hb =>
      rw [bosonAnnihilateOp_mul, bosonAnnihilateOp_mul, map_add, map_add,
        bosonAnnihilateOp_mul, bosonAnnihilateOp_mul, bosonAnnihilateOp_mul,
        bosonAnnihilateOp_mul, ha, hb]
      abel
    | add a b ha hb =>
      simp only [map_add, ha, hb]

/-- Canonical (anti)commutation relation `[a(ℓ), a†(h)]_∓ = ℓ(h) • 1`. -/
theorem gradedBracket_fockAnnihilate_fockCreate {H : Type*} [AddCommGroup H] [Module ℂ H]
    (isBoson : Bool) (ℓ : H →ₗ[ℂ] ℂ) (h : H) :
    gradedBracket (fockSign isBoson) (fockAnnihilate isBoson ℓ) (fockCreate isBoson h) =
      (ℓ h) • (1 : FockAlg H isBoson) := by
  cases isBoson
  · rw [fockSign_false, gradedBracket_fermion]
    ext p
    simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, one_apply_eq_self]
    change fermionAnnihilateOp ℓ (ExteriorAlgebra.ι ℂ h * p) +
        ExteriorAlgebra.ι ℂ h * fermionAnnihilateOp ℓ p = ℓ h • (p : ExteriorAlgebra ℂ H)
    rw [fermionAnnihilateOp_ι_mul]
    abel
  · rw [fockSign_true, gradedBracket_boson]
    ext p
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp, one_apply_eq_self]
    change bosonAnnihilateOp ℓ (SymmetricAlgebra.ι ℂ H h * p) -
        SymmetricAlgebra.ι ℂ H h * bosonAnnihilateOp ℓ p = ℓ h • (p : SymmetricAlgebra ℂ H)
    rw [bosonAnnihilateOp_ι_mul]
    abel

/-- Canonical (anti)commutation relation `[a†(h), a(ℓ)]_∓ = -(σ * ℓ(h)) • 1`. -/
theorem gradedBracket_fockCreate_fockAnnihilate {H : Type*} [AddCommGroup H] [Module ℂ H]
    (isBoson : Bool) (h : H) (ℓ : H →ₗ[ℂ] ℂ) :
    gradedBracket (fockSign isBoson) (fockCreate isBoson h) (fockAnnihilate isBoson ℓ) =
      (-(fockSign isBoson * ℓ h)) • (1 : FockAlg H isBoson) := by
  cases isBoson
  · rw [fockSign_false, gradedBracket_fermion]
    ext p
    simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, one_apply_eq_self,
      neg_one_mul, neg_neg]
    change ExteriorAlgebra.ι ℂ h * fermionAnnihilateOp ℓ p +
        fermionAnnihilateOp ℓ (ExteriorAlgebra.ι ℂ h * p) = ℓ h • (p : ExteriorAlgebra ℂ H)
    rw [fermionAnnihilateOp_ι_mul]
    abel
  · rw [fockSign_true, gradedBracket_boson]
    ext p
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, one_mul, neg_smul, LinearMap.neg_apply,
      LinearMap.smul_apply, one_apply_eq_self]
    change SymmetricAlgebra.ι ℂ H h * bosonAnnihilateOp ℓ p -
        bosonAnnihilateOp ℓ (SymmetricAlgebra.ι ℂ H h * p) = -(ℓ h • (p : SymmetricAlgebra ℂ H))
    rw [bosonAnnihilateOp_ι_mul]
    abel

/-- Group homomorphism lifting linear automorphisms `H ≃ₗ[ℂ] H` to units of `FockAlg H isBoson`.
-/
def fockEquivUnit {H : Type*} [AddCommGroup H] [Module ℂ H] (isBoson : Bool) :
    (H ≃ₗ[ℂ] H) →* (FockAlg H isBoson)ˣ :=
  Bool.rec (motive := fun b ↦ (H ≃ₗ[ℂ] H) →* (FockAlg H b)ˣ)
    extEquivUnit symEquivUnit isBoson

/-- Conjugation of a creation operator by `fockEquivUnit`:
`Γ(U) * a†(h) * Γ(U)⁻¹ = a†(U h)`. -/
theorem fockEquivUnit_conj_fockCreate {H : Type*} [AddCommGroup H] [Module ℂ H]
    (isBoson : Bool) (U : H ≃ₗ[ℂ] H) (h : H) :
    (↑(fockEquivUnit isBoson U) : FockAlg H isBoson) * fockCreate isBoson h *
        (↑(fockEquivUnit isBoson U)⁻¹ : FockAlg H isBoson) =
      fockCreate isBoson (U h) := by
  cases isBoson
  · ext p
    simp only [mul_apply_eq_comp]
    change extAlgHom U.toLinearMap
        (ExteriorAlgebra.ι ℂ h * extAlgHom U.symm.toLinearMap p) =
      ExteriorAlgebra.ι ℂ (U h) * p
    rw [map_mul]
    have h1 : extAlgHom U.toLinearMap (ExteriorAlgebra.ι ℂ h) =
        ExteriorAlgebra.ι ℂ (U h) := by
      simp [extAlgHom]
    have h2 : extAlgHom U.toLinearMap (extAlgHom U.symm.toLinearMap p) = p := by
      have hcomp : (extAlgHom U.toLinearMap).comp (extAlgHom U.symm.toLinearMap) =
          AlgHom.id ℂ _ := by
        rw [extAlgHom_comp, U.comp_symm, extAlgHom_id]
      exact congrArg (fun F ↦ F p) hcomp
    rw [h1, h2]
  · ext p
    simp only [mul_apply_eq_comp]
    change symAlgHom U.toLinearMap
        (SymmetricAlgebra.ι ℂ H h * symAlgHom U.symm.toLinearMap p) =
      SymmetricAlgebra.ι ℂ H (U h) * p
    rw [map_mul]
    have h1 : symAlgHom U.toLinearMap (SymmetricAlgebra.ι ℂ H h) =
        SymmetricAlgebra.ι ℂ H (U h) := by
      simp [symAlgHom]
    have h2 : symAlgHom U.toLinearMap (symAlgHom U.symm.toLinearMap p) = p := by
      have hcomp : (symAlgHom U.toLinearMap).comp (symAlgHom U.symm.toLinearMap) =
          AlgHom.id ℂ _ := by
        rw [symAlgHom_comp, U.comp_symm, symAlgHom_id]
      exact congrArg (fun F ↦ F p) hcomp
    rw [h1, h2]

/-- Inverse-conjugation of a creation operator by `fockEquivUnit`:
`Γ(U)⁻¹ * a†(h) * Γ(U) = a†(U⁻¹ h)`. -/
theorem fockEquivUnit_inv_conj_fockCreate {H : Type*} [AddCommGroup H] [Module ℂ H]
    (isBoson : Bool) (U : H ≃ₗ[ℂ] H) (h : H) :
    (↑(fockEquivUnit isBoson U)⁻¹ : FockAlg H isBoson) * fockCreate isBoson h *
        (↑(fockEquivUnit isBoson U) : FockAlg H isBoson) =
      fockCreate isBoson (U.symm h) := by
  simpa [map_inv] using fockEquivUnit_conj_fockCreate isBoson U⁻¹ h

/-- Conjugation of an annihilation operator by `fockEquivUnit`:
`Γ(U)⁻¹ * a(ℓ) * Γ(U) = a(ℓ ∘ U)`. -/
theorem fockEquivUnit_conj_fockAnnihilate {H : Type*} [AddCommGroup H] [Module ℂ H]
    (isBoson : Bool) (U : H ≃ₗ[ℂ] H) (ℓ : H →ₗ[ℂ] ℂ) :
    (↑(fockEquivUnit isBoson U)⁻¹ : FockAlg H isBoson) * fockAnnihilate isBoson ℓ *
        (↑(fockEquivUnit isBoson U) : FockAlg H isBoson) =
      fockAnnihilate isBoson (ℓ ∘ₗ U.toLinearMap) := by
  cases isBoson
  · ext p
    simp only [mul_apply_eq_comp]
    change extAlgHom U.symm.toLinearMap
        (fermionAnnihilateOp ℓ (extAlgHom U.toLinearMap p)) =
      fermionAnnihilateOp (ℓ ∘ₗ U.toLinearMap) p
    induction p using ExteriorAlgebra.induction with
    | algebraMap c =>
      rw [AlgHom.commutes, fermionAnnihilateOp_algebraMap, map_zero,
        fermionAnnihilateOp_algebraMap]
    | ι h =>
      have h1 : extAlgHom U.toLinearMap (ExteriorAlgebra.ι ℂ h) =
          ExteriorAlgebra.ι ℂ (U h) := by
        simp [extAlgHom]
      rw [h1, fermionAnnihilateOp_ι, map_smul, map_one, fermionAnnihilateOp_ι]
      rfl
    | mul a b ha hb =>
      rw [map_mul, fermionAnnihilateOp_mul, map_add, map_mul, map_mul, ha, hb,
        fermionAnnihilateOp_mul]
      have hinv_a : extAlgHom U.symm.toLinearMap
          (extInvolution (extAlgHom U.toLinearMap a)) = extInvolution a := by
        rw [← extAlgHom_comm_extInvolution]
        have hcomp : (extAlgHom U.symm.toLinearMap).comp (extAlgHom U.toLinearMap) =
            AlgHom.id ℂ _ := by
          rw [extAlgHom_comp, U.symm_comp, extAlgHom_id]
        exact congrArg (fun F ↦ F (extInvolution a)) hcomp
      have hinv_b : extAlgHom U.symm.toLinearMap (extAlgHom U.toLinearMap b) = b := by
        have hcomp : (extAlgHom U.symm.toLinearMap).comp (extAlgHom U.toLinearMap) =
            AlgHom.id ℂ _ := by
          rw [extAlgHom_comp, U.symm_comp, extAlgHom_id]
        exact congrArg (fun F ↦ F b) hcomp
      rw [hinv_a, hinv_b]
    | add a b ha hb =>
      simp only [map_add, ha, hb]
  · ext p
    simp only [mul_apply_eq_comp]
    change symAlgHom U.symm.toLinearMap
        (bosonAnnihilateOp ℓ (symAlgHom U.toLinearMap p)) =
      bosonAnnihilateOp (ℓ ∘ₗ U.toLinearMap) p
    induction p using SymmetricAlgebra.induction with
    | algebraMap c =>
      rw [AlgHom.commutes, bosonAnnihilateOp_algebraMap, map_zero, bosonAnnihilateOp_algebraMap]
    | ι h =>
      have h1 : symAlgHom U.toLinearMap (SymmetricAlgebra.ι ℂ H h) =
          SymmetricAlgebra.ι ℂ H (U h) := by
        simp [symAlgHom]
      rw [h1, bosonAnnihilateOp_ι, map_smul, map_one, bosonAnnihilateOp_ι]
      rfl
    | mul a b ha hb =>
      rw [map_mul, bosonAnnihilateOp_mul, map_add, map_mul, map_mul, ha, hb,
        bosonAnnihilateOp_mul]
      have hinv_a : symAlgHom U.symm.toLinearMap (symAlgHom U.toLinearMap a) = a := by
        have hcomp : (symAlgHom U.symm.toLinearMap).comp (symAlgHom U.toLinearMap) =
            AlgHom.id ℂ _ := by
          rw [symAlgHom_comp, U.symm_comp, symAlgHom_id]
        exact congrArg (fun F ↦ F a) hcomp
      have hinv_b : symAlgHom U.symm.toLinearMap (symAlgHom U.toLinearMap b) = b := by
        have hcomp : (symAlgHom U.symm.toLinearMap).comp (symAlgHom U.toLinearMap) =
            AlgHom.id ℂ _ := by
          rw [symAlgHom_comp, U.symm_comp, symAlgHom_id]
        exact congrArg (fun F ↦ F b) hcomp
      rw [hinv_a, hinv_b]
    | add a b ha hb =>
      simp only [map_add, ha, hb]

/-- Forward conjugation of an annihilation operator by `fockEquivUnit`:
`Γ(U) * a(ℓ) * Γ(U)⁻¹ = a(ℓ ∘ U⁻¹)`. -/
theorem fockEquivUnit_conj_inv_fockAnnihilate {H : Type*} [AddCommGroup H] [Module ℂ H]
    (isBoson : Bool) (U : H ≃ₗ[ℂ] H) (ℓ : H →ₗ[ℂ] ℂ) :
    (↑(fockEquivUnit isBoson U) : FockAlg H isBoson) * fockAnnihilate isBoson ℓ *
        (↑(fockEquivUnit isBoson U)⁻¹ : FockAlg H isBoson) =
      fockAnnihilate isBoson (ℓ ∘ₗ U.symm.toLinearMap) := by
  have h := fockEquivUnit_conj_fockAnnihilate isBoson U⁻¹ ℓ
  have hU : (U⁻¹ : H ≃ₗ[ℂ] H).toLinearMap = U.symm.toLinearMap := rfl
  rw [map_inv, inv_inv, hU] at h
  exact h

/-- The Fock operator algebra `FockAlg H isBoson` is nontrivial for every `ℂ`-vector space `H`.
-/
theorem nontrivial_fockAlg (H : Type*) [AddCommGroup H] [Module ℂ H] (isBoson : Bool) :
    Nontrivial (FockAlg H isBoson) := by
  cases isBoson
  · refine nontrivial_of_ne (1 : FockAlg H false) 0 fun h ↦ ?_
    have h1 := congrArg (fun f : FockAlg H false ↦ f (1 : ExteriorAlgebra ℂ H)) h
    simp only [one_apply_eq_self, LinearMap.zero_apply] at h1
    have h0 : (1 : ℂ) = 0 := by
      rw [← ExteriorAlgebra.algebraMap_inj (M := H) 1 0, map_one, map_zero]
      exact h1
    exact one_ne_zero h0
  · refine nontrivial_of_ne (1 : FockAlg H true) 0 fun h ↦ ?_
    have h1 := congrArg (fun f : FockAlg H true ↦ f (1 : SymmetricAlgebra ℂ H)) h
    simp only [one_apply_eq_self, LinearMap.zero_apply] at h1
    have h0 : (1 : ℂ) = 0 := by
      rw [← SymmetricAlgebra.algebraMap_inj (M := H) 1 0, map_one, map_zero]
      exact h1
    exact one_ne_zero h0

end Papers.arxiv_2304_11394
