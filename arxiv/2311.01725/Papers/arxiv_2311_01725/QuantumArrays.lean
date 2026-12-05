module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingsheng Ying, Zhicheng Zhang, "Quantum
   Recursive Programming with Quantum Case Statements", arXiv:2311.01725,
   https://arxiv.org/abs/2311.01725. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Types, Quantum Arrays, and Register Hilbert Spaces

This module formalizes Section 2 ("Quantum Arrays") of Mingsheng Ying and Zhicheng Zhang,
*Quantum Recursive Programming with Quantum Case Statements* (`arXiv:2311.01725`), together with
the finite-dimensional composite Hilbert-space infrastructure used by the operational and
denotational semantics in Sections 3–6.

## Main definitions

* `Papers.arxiv_2311_01725.QubitSpace`, `TensorPower`, `tensorProductState`: basic qubit
  Hilbert space `ℋ₂`, tensor powers `ℋ^{⊗ (T₁ × … × Tₙ)}` (Equations (3)–(4)), and separable
  product states.
* `Papers.arxiv_2311_01725.ghzState`, `IsProductAcross`: the multi-qubit entangled GHZ state
  on an integer array section `q[k:l]` (Example 2.1).
* `Papers.arxiv_2311_01725.QVarAddr`, `QVarExpr`, `evalQVar`: simple and array quantum
  variables and subscripted quantum variables `q[s₁, …, sₙ]` (Definition 2.1).
* `Papers.arxiv_2311_01725.QConfig`, `QState`, `splitConfig`, `embedProd`, `sliceState`:
  composite state spaces `ℋ_X = ⊗_{q ∈ X} ℋ_q` and orthonormal-basis register decomposition.
* `Papers.arxiv_2311_01725.outerProj`, `liftUnitary`, `liftSubUnitary`, `multiplexorUnitary`:
  lifted register unitaries `U ⊗ I_{X \ q̄}` and quantum multiplexors
  `∑_i |ψ_i⟩⟨ψ_i| ⊗ U_i` (Equation (6)).

## Main results

* `Papers.arxiv_2311_01725.norm_ghzState`, `ghzState_not_product`: the GHZ state on `q[k:l]`
  is a unit vector and is genuinely entangled across every nontrivial bipartition when `k < l`.
* `Papers.arxiv_2311_01725.sum_embedProd_sliceState`, `sliceState_sum_embedProd`: existence
  and uniqueness of orthonormal-basis register decompositions.
* `Papers.arxiv_2311_01725.unitaryEquiv_liftUnitary_embedProd`,
  `unitaryEquiv_multiplexorUnitary_embedProd`, `multiplexorRawMatrix_blockDiag`: action and
  block-diagonal matrix representation of lifted gates and quantum multiplexors.
-/

public section

namespace Papers.arxiv_2311_01725

open scoped BigOperators Kronecker Matrix ComplexOrder
open Cslib.Quantum

private lemma submatrix_one_equiv {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    (1 : Matrix β β ℂ).submatrix e e = 1 := by
  ext i j
  simp [Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]

private lemma submatrix_mul_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (A B : Matrix β β ℂ) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e fun k ↦ A (e i) k * B k (e j)).symm

private lemma kronecker_conjTranspose {l m n p : Type*} (A : Matrix l m ℂ) (B : Matrix n p ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i, j⟩ ⟨k, r⟩
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

private lemma submatrix_equiv_mem_unitary {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {A : Matrix β β ℂ}
    (hA : A ∈ Matrix.unitaryGroup β ℂ) :
    A.submatrix e e ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix, ← submatrix_mul_equiv,
    ← Matrix.star_eq_conjTranspose, hA, submatrix_one_equiv]

/-! ### Section 2.1: Quantum Types and Tensor Powers -/

/-- Basic qubit Hilbert space `ℋ₂ = ℂ²` indexed by computational basis states `Bool`. -/
public abbrev QubitSpace : Type :=
  EuclideanSpace ℂ Bool

/-- Higher quantum type `T₁ × … × Tₙ → ℋ` denoting the Hilbert tensor power
`ℋ^{⊗ Idx} = ⨂_{t ∈ Idx} ℋ_t` (Section 2.1, Equations (3)–(4)). -/
public abbrev TensorPower (Idx B : Type*) : Type _ :=
  EuclideanSpace ℂ (Idx → B)

/-- Separable tensor-product state `⨂_{i ∈ Idx} |φ_i⟩` in `TensorPower Idx B`. -/
noncomputable def tensorProductState {Idx B : Type*} [Fintype Idx]
    (φ : Idx → EuclideanSpace ℂ B) : TensorPower Idx B :=
  WithLp.toLp 2 (fun f : Idx → B ↦ ∏ i : Idx, (φ i).ofLp (f i))

/-- Coordinate formula for a separable tensor-product state. -/
theorem tensorProductState_apply {Idx B : Type*} [Fintype Idx]
    (φ : Idx → EuclideanSpace ℂ B) (f : Idx → B) :
    (tensorProductState φ).ofLp f = ∏ i : Idx, (φ i).ofLp (f i) := by
  rfl

/-- Tensor product of computational basis kets equals the product basis ket. -/
theorem tensorProductState_ket {Idx B : Type*} [Fintype Idx] [DecidableEq B]
    [DecidableEq (Idx → B)] (x : Idx → B) :
    tensorProductState (fun i ↦ ket (x i)) = ket x := by
  ext f
  rw [tensorProductState_apply, ket_apply]
  by_cases h : f = x
  · subst h
    simp [ket_apply]
  · simp only [h, ↓reduceIte]
    have hex : ∃ i, f i ≠ x i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ket_apply, hi])

/-- Inner product of two separable product states factors as the product of local inner
products. -/
theorem inner_tensorProductState {Idx B : Type*} [Fintype Idx] [DecidableEq Idx] [Fintype B]
    (φ ψ : Idx → EuclideanSpace ℂ B) :
    inner ℂ (tensorProductState φ) (tensorProductState ψ) =
      ∏ i : Idx, inner ℂ (φ i) (ψ i) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, tensorProductState_apply,
    Pi.star_apply]
  have hterm :
      (∑ f : Idx → B, ∏ i : Idx, (ψ i).ofLp (f i) * star ((φ i).ofLp (f i))) =
        ∏ i : Idx, ∑ b : B, (ψ i).ofLp b * star ((φ i).ofLp b) := by
    simpa using (Fintype.prod_sum (fun i b ↦ (ψ i).ofLp b * star ((φ i).ofLp b))).symm
  rw [← hterm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [star_prod, ← Finset.prod_mul_distrib]

/-- Norm of a separable product state equals the product of the factor norms. -/
theorem norm_tensorProductState {Idx B : Type*} [Fintype Idx] [DecidableEq Idx] [Fintype B]
    (φ : Idx → EuclideanSpace ℂ B) :
    ‖tensorProductState φ‖ = ∏ i : Idx, ‖φ i‖ := by
  have hsq : ‖tensorProductState φ‖ ^ 2 = (∏ i : Idx, ‖φ i‖) ^ 2 := by
    have hre : (inner ℂ (tensorProductState φ) (tensorProductState φ)).re =
        ∏ i : Idx, (inner ℂ (φ i) (φ i)).re := by
      rw [inner_tensorProductState]
      have hreal : ∀ i : Idx, inner ℂ (φ i) (φ i) = ((‖φ i‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
        rw [inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      simp_rw [hreal, ← Complex.ofReal_prod, Complex.ofReal_re]
    have h1 : (inner ℂ (tensorProductState φ) (tensorProductState φ)).re =
        ‖tensorProductState φ‖ ^ 2 := by
      simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (tensorProductState φ)
    have h2 : ∀ i : Idx, (inner ℂ (φ i) (φ i)).re = ‖φ i‖ ^ 2 := fun i ↦ by
      simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (φ i)
    rw [← h1, hre, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ h2 i
  have h1 : 0 ≤ ‖tensorProductState φ‖ := norm_nonneg _
  have h2 : 0 ≤ ∏ i : Idx, ‖φ i‖ := Finset.prod_nonneg fun i _ ↦ norm_nonneg _
  nlinarith

/-! ### Example 2.1: Multi-Qubit Array Section and Entangled GHZ State -/

/-- State space of the integer section `q[k:l]` of a qubit array `q : ℤ → ℋ₂` (Example 2.1). -/
public abbrev QubitSection (k l : ℤ) : Type :=
  TensorPower (Finset.Icc k l) Bool

/-- The GHZ entangled state `(⨂_{i=k}^l |0⟩_i + ⨂_{i=k}^l |1⟩_i) / √2` on the qubit array
section `q[k:l]` (Example 2.1). -/
noncomputable def ghzState (k l : ℤ) : QubitSection k l :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (tensorProductState (fun _ : Finset.Icc k l ↦ ket false) +
      tensorProductState (fun _ : Finset.Icc k l ↦ ket true))

/-- Coordinate formula for the GHZ state on `q[k:l]`. -/
theorem ghzState_apply (k l : ℤ) (f : Finset.Icc k l → Bool) :
    (ghzState k l).ofLp f =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((if f = fun _ ↦ false then 1 else 0) + (if f = fun _ ↦ true then 1 else 0)) := by
  simp only [ghzState, tensorProductState_ket, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    ket_apply]

/-- For `k ≤ l`, the GHZ state on `q[k:l]` has unit norm. -/
theorem norm_ghzState {k l : ℤ} (hkl : k ≤ l) : ‖ghzState k l‖ = 1 := by
  have hne : (fun _ : Finset.Icc k l ↦ false) ≠ (fun _ : Finset.Icc k l ↦ true) := by
    intro h
    have hk : k ∈ Finset.Icc k l := Finset.mem_Icc.mpr ⟨le_rfl, hkl⟩
    have := congr_fun h ⟨k, hk⟩
    simp at this
  have hinner :
      inner ℂ (ket (fun _ : Finset.Icc k l ↦ false)) (ket (fun _ : Finset.Icc k l ↦ true)) = 0 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, ket_apply]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    by_cases hf : f = fun _ ↦ false
    · subst hf; simp [hne]
    · simp [hf]
  have hnorm_add :
      ‖ket (fun _ : Finset.Icc k l ↦ false) + ket (fun _ : Finset.Icc k l ↦ true)‖ ^ 2 = 2 := by
    rw [norm_add_sq (𝕜 := ℂ), hinner, map_zero, norm_ket, norm_ket]
    norm_num
  have hnorm_add_eq :
      ‖ket (fun _ : Finset.Icc k l ↦ false) + ket (fun _ : Finset.Icc k l ↦ true)‖ =
        Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_add]
  rw [ghzState, tensorProductState_ket, tensorProductState_ket, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), hnorm_add_eq]
  have hsq : Real.sqrt 2 ≠ 0 := by positivity
  exact inv_mul_cancel₀ hsq

/-- A state `ψ` in `TensorPower Idx B` is a product (separable pure) state across the cut
`(S, Sᶜ)` if its amplitudes factor as `φ₁(f|_S) · φ₂(f|_{Sᶜ})`. -/
def IsProductAcross {Idx B : Type*} (S : Set Idx) (ψ : TensorPower Idx B) : Prop :=
  ∃ (φ₁ : EuclideanSpace ℂ (S → B)) (φ₂ : EuclideanSpace ℂ ((Sᶜ : Set Idx) → B)),
    ∀ f : Idx → B, ψ.ofLp f = φ₁.ofLp (fun i ↦ f i.1) * φ₂.ofLp (fun i ↦ f i.1)

/-- For `k < l`, the GHZ state on `q[k:l]` is entangled across every nontrivial bipartition
`(S, Sᶜ)` of `[k:l]` (Example 2.1). -/
theorem ghzState_not_product {k l : ℤ} (_hkl : k < l) (S : Set (Finset.Icc k l))
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    ¬ IsProductAcross S (ghzState k l) := by
  classical
  rintro ⟨φ₁, φ₂, hfact⟩
  rcases hS with ⟨a, ha⟩
  rcases hSc with ⟨b, hb⟩
  have hb' : b ∉ S := hb
  have h01 : (fun _ : Finset.Icc k l ↦ false) ≠ (fun _ : Finset.Icc k l ↦ true) := by
    intro h; exact Bool.false_ne_true (congr_fun h a)
  let g : Finset.Icc k l → Bool := fun x ↦ if x ∈ S then false else true
  have hg0 : g ≠ fun _ ↦ false := by
    intro h
    have := congr_fun h b
    simp [g, hb'] at this
  have hg1 : g ≠ fun _ ↦ true := by
    intro h
    have := congr_fun h a
    simp [g, ha] at this
  have h_zero : (ghzState k l).ofLp g = 0 := by
    rw [ghzState_apply]
    simp [hg0, hg1]
  have h_all0 : (ghzState k l).ofLp (fun _ ↦ false) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [ghzState_apply]; simp [h01]
  have h_all1 : (ghzState k l).ofLp (fun _ ↦ true) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [ghzState_apply]; simp [h01.symm]
  have hgS : (fun i : S ↦ g i.1) = (fun _ : S ↦ false) := by
    ext i; simp [g, i.2]
  have hgSc : (fun i : (Sᶜ : Set (Finset.Icc k l)) ↦ g i.1) = (fun _ ↦ true) := by
    ext i
    have hi : i.1 ∉ S := i.2
    simp [g, hi]
  have hprod0 : φ₁.ofLp (fun _ ↦ false) * φ₂.ofLp (fun _ ↦ true) = 0 := by
    rw [← hgS, ← hgSc, ← hfact g, h_zero]
  have hneq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
  rcases mul_eq_zero.mp hprod0 with h1 | h2
  · have := hfact (fun _ ↦ false)
    rw [h_all0, h1, zero_mul] at this
    exact hneq this
  · have := hfact (fun _ ↦ true)
    rw [h_all1, h2, mul_zero] at this
    exact hneq this

/-! ### Section 2.2: Simple, Array, and Subscripted Quantum Variables (Definition 2.1) -/

/-- A concrete quantum variable address: either a simple quantum variable or an indexed cell of
an array quantum variable (Section 2.2). -/
inductive QVarAddr (SQVar AQVar : Type*) (ArrIdx : AQVar → Type*) : Type _ where
  | simple (q : SQVar)
  | array (a : AQVar) (idx : ArrIdx a)

/-- A quantum variable expression in a classical state space `CState`: either a simple quantum
variable or a subscripted quantum variable `q[s₁, …, sₙ]` (Definition 2.1). -/
inductive QVarExpr (CState SQVar AQVar : Type*) (ArrIdx : AQVar → Type*) : Type _ where
  | simple (q : SQVar)
  | subscript (a : AQVar) (idx : CState → ArrIdx a)

/-- Evaluate a quantum variable expression in a classical state `σ` (Section 2.2). -/
@[expose] public def evalQVar {CState SQVar AQVar : Type*} {ArrIdx : AQVar → Type*}
    (σ : CState) : QVarExpr CState SQVar AQVar ArrIdx → QVarAddr SQVar AQVar ArrIdx
  | .simple q => .simple q
  | .subscript a idx => .array a (idx σ)

/-- Basic quantum type of a concrete quantum variable address. -/
@[expose] public def QVarAddr.ty {SQVar AQVar QTy : Type*} {ArrIdx : AQVar → Type*}
    (simpleTy : SQVar → QTy) (arrayTy : AQVar → QTy) : QVarAddr SQVar AQVar ArrIdx → QTy
  | .simple q => simpleTy q
  | .array a _ => arrayTy a

/-- Basic quantum type of a quantum variable expression (Definition 2.1). -/
@[expose] public def QVarExpr.ty {CState SQVar AQVar QTy : Type*} {ArrIdx : AQVar → Type*}
    (simpleTy : SQVar → QTy) (arrayTy : AQVar → QTy) :
    QVarExpr CState SQVar AQVar ArrIdx → QTy
  | .simple q => simpleTy q
  | .subscript a _ => arrayTy a

/-- Evaluating a subscripted quantum variable in any classical state preserves its basic
quantum type (Definition 2.1). -/
theorem evalQVar_ty {CState SQVar AQVar QTy : Type*} {ArrIdx : AQVar → Type*}
    (simpleTy : SQVar → QTy) (arrayTy : AQVar → QTy)
    (σ : CState) (e : QVarExpr CState SQVar AQVar ArrIdx) :
    (evalQVar σ e).ty simpleTy arrayTy = e.ty simpleTy arrayTy := by
  cases e <;> rfl

/-- Section 2.2 illustration (`main.tex:128`): evaluating the 2D subscripted qubit variable
`q[2x + y, 7 - 3y]` at `x = 5, y = -1` yields the concrete qubit `q[9, 10]`. -/
theorem section2_subscript_example :
    evalQVar (CState := ℤ × ℤ) (SQVar := Empty) (AQVar := Unit)
      (ArrIdx := fun _ ↦ ℤ × ℤ) (5, -1)
      (.subscript () (fun s ↦ (2 * s.1 + s.2, 7 - 3 * s.2))) =
      .array () (9, 10) := by
  norm_num [evalQVar]

/-! ### Composite Register State Spaces, Splitting, Lifted Unitaries, and Multiplexors -/

section RegisterDefs

variable {QVar QTy : Type} [DecidableEq QVar]
variable (tyOf : QVar → QTy) (B : QTy → Type)

/-- Computational basis configurations for a finite set `X` of quantum variables. -/
public abbrev QConfig (X : Finset QVar) : Type :=
  (q : X) → B (tyOf q.1)

/-- Composite Hilbert space `ℋ_X = ⨂_{q ∈ X} ℋ_q` over a finite set `X` of quantum variables. -/
public abbrev QState (X : Finset QVar) : Type :=
  EuclideanSpace ℂ (QConfig tyOf B X)

/-- Computational basis configurations for a typed quantum register of length `k`. -/
public abbrev RegBasis {k : ℕ} (τs : Fin k → QTy) : Type :=
  (i : Fin k) → B (τs i)

/-- Register Hilbert space `ℋ_{q̄} = ℋ_{q₁} ⊗ … ⊗ ℋ_{q_k}`. -/
public abbrev RegHilbert {k : ℕ} (τs : Fin k → QTy) : Type :=
  EuclideanSpace ℂ (RegBasis B τs)

/-- The finite set of quantum variables occurring in an injective register `r : Fin k ↪ QVar`. -/
@[expose] public def regFinset {k : ℕ} (r : Fin k ↪ QVar) : Finset QVar :=
  Finset.univ.image r

@[simp] theorem mem_regFinset {k : ℕ} (r : Fin k ↪ QVar) (q : QVar) :
    q ∈ regFinset r ↔ ∃ i : Fin k, r i = q := by
  simp [regFinset]

theorem regFinset_subset_iff {k : ℕ} (r : Fin k ↪ QVar) (X : Finset QVar) :
    regFinset r ⊆ X ↔ ∀ i : Fin k, r i ∈ X := by
  simp [regFinset, Finset.image_subset_iff]

/-- Canonical splitting equivalence `QConfig X ≃ RegBasis τs × QConfig (X \ regFinset r)`
expressing the Hilbert-space factorization `ℋ_X ≅ ℋ_{q̄} ⊗ ℋ_{X \ q̄}`. -/
noncomputable def splitConfig {k : ℕ} {τs : Fin k → QTy} (X : Finset QVar) (r : Fin k ↪ QVar)
    (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X) :
    QConfig tyOf B X ≃ RegBasis B τs × QConfig tyOf B (X \ regFinset r) where
  toFun x :=
    (fun i ↦ Equiv.cast (congrArg B (hr i)) (x ⟨r i, hsub ((mem_regFinset r (r i)).mpr ⟨i, rfl⟩)⟩),
     fun q ↦ x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩)
  invFun p q :=
    if h : q.1 ∈ regFinset r then
      let i : Fin k := ((mem_regFinset r q.1).mp h).choose
      have hi : r i = q.1 := ((mem_regFinset r q.1).mp h).choose_spec
      Equiv.cast (congrArg B (hi ▸ hr i).symm) (p.1 i)
    else
      p.2 ⟨q.1, Finset.mem_sdiff.mpr ⟨q.2, h⟩⟩
  left_inv x := by
    funext ⟨val, hval⟩
    by_cases h : val ∈ regFinset r
    · simp only [h, ↓reduceDIte]
      generalize_proofs hp
      have hi : r hp.choose = val := hp.choose_spec
      have hcast : ∀ {a b : QVar} (hab : a = b) (ha : a ∈ X) (hb : b ∈ X)
          (ht : tyOf a = τs hp.choose),
          Equiv.cast (congrArg B (hab ▸ ht).symm)
            (Equiv.cast (congrArg B ht) (x ⟨a, ha⟩)) = x ⟨b, hb⟩ := by
        rintro a _ rfl ha hb ht
        simp
      exact hcast hi _ hval (hr hp.choose)
    · simp only [h, ↓reduceDIte]
  right_inv p := by
    rcases p with ⟨a, rest⟩
    apply Prod.ext
    · funext i
      have hmem : r i ∈ regFinset r := (mem_regFinset r (r i)).mpr ⟨i, rfl⟩
      simp only [hmem, ↓reduceDIte]
      have hji : ((mem_regFinset r (r i)).mp hmem).choose = i :=
        r.injective ((mem_regFinset r (r i)).mp hmem).choose_spec
      have hcast : ∀ {j : Fin k} (hj : j = i) (hEq : r j = r i),
          Equiv.cast (congrArg B (hr i))
            (Equiv.cast (congrArg B (hEq ▸ hr j).symm) (a j)) = a i := by
        rintro j rfl _
        simp
      exact hcast hji ((mem_regFinset r (r i)).mp hmem).choose_spec
    · funext q
      have hnot : q.1 ∉ regFinset r := (Finset.mem_sdiff.mp q.2).2
      simp [hnot]

theorem splitConfig_apply_fst {k : ℕ} {τs : Fin k → QTy} (X : Finset QVar)
    (r : Fin k ↪ QVar) (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X)
    (x : QConfig tyOf B X) (i : Fin k) :
    (splitConfig tyOf B X r hr hsub x).1 i =
      Equiv.cast (congrArg B (hr i)) (x ⟨r i, hsub ((mem_regFinset r (r i)).mpr ⟨i, rfl⟩)⟩) := by
  rfl

theorem splitConfig_apply_snd {k : ℕ} {τs : Fin k → QTy} (X : Finset QVar)
    (r : Fin k ↪ QVar) (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X)
    (x : QConfig tyOf B X) (q : ↑(X \ regFinset r)) :
    (splitConfig tyOf B X r hr hsub x).2 q = x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩ := by
  rfl

theorem splitConfig_symm_reg {k : ℕ} {τs : Fin k → QTy} (X : Finset QVar) (r : Fin k ↪ QVar)
    (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X)
    (a : RegBasis B τs) (rest : QConfig tyOf B (X \ regFinset r)) (i : Fin k) :
    (splitConfig tyOf B X r hr hsub).symm (a, rest)
        ⟨r i, hsub ((mem_regFinset r (r i)).mpr ⟨i, rfl⟩)⟩ =
      Equiv.cast (congrArg B (hr i)).symm (a i) := by
  have h := congr_fun (congr_arg Prod.fst
    ((splitConfig tyOf B X r hr hsub).apply_symm_apply (a, rest))) i
  rw [splitConfig_apply_fst] at h
  exact (Equiv.cast (congrArg B (hr i))).injective (by simpa using h)

theorem splitConfig_symm_rest {k : ℕ} {τs : Fin k → QTy} (X : Finset QVar) (r : Fin k ↪ QVar)
    (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X)
    (a : RegBasis B τs) (rest : QConfig tyOf B (X \ regFinset r)) (q : ↑(X \ regFinset r)) :
    (splitConfig tyOf B X r hr hsub).symm (a, rest) ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩ =
      rest q := by
  have h := congr_fun (congr_arg Prod.snd
    ((splitConfig tyOf B X r hr hsub).apply_symm_apply (a, rest))) q
  rw [splitConfig_apply_snd] at h
  exact h

/-- Canonical splitting equivalence `QConfig X ≃ QConfig Y × QConfig (X \ Y)` for any
subset `Y ⊆ X` of quantum variables. -/
noncomputable def splitSubsetConfig (X Y : Finset QVar) (hsub : Y ⊆ X) :
    QConfig tyOf B X ≃ QConfig tyOf B Y × QConfig tyOf B (X \ Y) where
  toFun x := (fun q ↦ x ⟨q.1, hsub q.2⟩, fun q ↦ x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩)
  invFun p q :=
    if h : q.1 ∈ Y then p.1 ⟨q.1, h⟩ else p.2 ⟨q.1, Finset.mem_sdiff.mpr ⟨q.2, h⟩⟩
  left_inv x := by
    funext q
    by_cases h : q.1 ∈ Y <;> simp [h]
  right_inv p := by
    rcases p with ⟨a, b⟩
    apply Prod.ext
    · funext q; simp [q.2]
    · funext q; simp [(Finset.mem_sdiff.mp q.2).2]

theorem splitSubsetConfig_apply_fst (X Y : Finset QVar) (hsub : Y ⊆ X)
    (x : QConfig tyOf B X) (q : Y) :
    (splitSubsetConfig tyOf B X Y hsub x).1 q = x ⟨q.1, hsub q.2⟩ := by
  rfl

theorem splitSubsetConfig_apply_snd (X Y : Finset QVar) (hsub : Y ⊆ X)
    (x : QConfig tyOf B X) (q : ↑(X \ Y)) :
    (splitSubsetConfig tyOf B X Y hsub x).2 q = x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩ := by
  rfl

/-- Tensor-product embedding `|φ⟩_{q̄} ⊗ |θ⟩_{X \ q̄} ∈ ℋ_X`. -/
noncomputable def embedProd {k : ℕ} {τs : Fin k → QTy} (X : Finset QVar) (r : Fin k ↪ QVar)
    (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X)
    (φ : RegHilbert B τs) (θ : QState tyOf B (X \ regFinset r)) : QState tyOf B X :=
  WithLp.toLp 2 fun x ↦
    let p := splitConfig tyOf B X r hr hsub x
    φ.ofLp p.1 * θ.ofLp p.2

theorem embedProd_apply {k : ℕ} {τs : Fin k → QTy} (X : Finset QVar) (r : Fin k ↪ QVar)
    (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X)
    (φ : RegHilbert B τs) (θ : QState tyOf B (X \ regFinset r)) (x : QConfig tyOf B X) :
    (embedProd tyOf B X r hr hsub φ θ).ofLp x =
      φ.ofLp (splitConfig tyOf B X r hr hsub x).1 *
        θ.ofLp (splitConfig tyOf B X r hr hsub x).2 := by
  rfl

theorem embedProd_smul_left {k : ℕ} {τs : Fin k → QTy} (X : Finset QVar) (r : Fin k ↪ QVar)
    (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X)
    (c : ℂ) (φ : RegHilbert B τs) (θ : QState tyOf B (X \ regFinset r)) :
    embedProd tyOf B X r hr hsub (c • φ) θ = c • embedProd tyOf B X r hr hsub φ θ := by
  ext x; simp [embedProd_apply, mul_assoc]

theorem embedProd_smul_right {k : ℕ} {τs : Fin k → QTy} (X : Finset QVar) (r : Fin k ↪ QVar)
    (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X)
    (c : ℂ) (φ : RegHilbert B τs) (θ : QState tyOf B (X \ regFinset r)) :
    embedProd tyOf B X r hr hsub φ (c • θ) = c • embedProd tyOf B X r hr hsub φ θ := by
  ext x; simp [embedProd_apply, mul_left_comm]

theorem embedProd_add_left {k : ℕ} {τs : Fin k → QTy} (X : Finset QVar) (r : Fin k ↪ QVar)
    (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X)
    (φ₁ φ₂ : RegHilbert B τs) (θ : QState tyOf B (X \ regFinset r)) :
    embedProd tyOf B X r hr hsub (φ₁ + φ₂) θ =
      embedProd tyOf B X r hr hsub φ₁ θ + embedProd tyOf B X r hr hsub φ₂ θ := by
  ext x; simp [embedProd_apply, add_mul]

theorem embedProd_add_right {k : ℕ} {τs : Fin k → QTy} (X : Finset QVar) (r : Fin k ↪ QVar)
    (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X)
    (φ : RegHilbert B τs) (θ₁ θ₂ : QState tyOf B (X \ regFinset r)) :
    embedProd tyOf B X r hr hsub φ (θ₁ + θ₂) =
      embedProd tyOf B X r hr hsub φ θ₁ + embedProd tyOf B X r hr hsub φ θ₂ := by
  ext x; simp [embedProd_apply, mul_add]

theorem embedProd_ket [∀ τ, DecidableEq (B τ)] {k : ℕ} {τs : Fin k → QTy} (X : Finset QVar)
    (r : Fin k ↪ QVar) (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X)
    (a : RegBasis B τs) (rest : QConfig tyOf B (X \ regFinset r)) :
    embedProd tyOf B X r hr hsub (ket a) (ket rest) =
      ket ((splitConfig tyOf B X r hr hsub).symm (a, rest)) := by
  ext x
  rw [embedProd_apply, ket_apply, ket_apply, ket_apply]
  have heq : x = (splitConfig tyOf B X r hr hsub).symm (a, rest) ↔
      (splitConfig tyOf B X r hr hsub x).1 = a ∧ (splitConfig tyOf B X r hr hsub x).2 = rest := by
    rw [Equiv.eq_symm_apply, Prod.ext_iff]
  by_cases h1 : (splitConfig tyOf B X r hr hsub x).1 = a <;>
    by_cases h2 : (splitConfig tyOf B X r hr hsub x).2 = rest <;>
    simp [heq, h1, h2]

/-- Rank-one outer-product projector `|ψ⟩⟨ψ|` as a complex matrix in the computational basis. -/
noncomputable def outerProj {ι : Type*} (ψ : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.of fun a a' ↦ ψ.ofLp a * star (ψ.ofLp a')

theorem outerProj_apply {ι : Type*} (ψ : EuclideanSpace ℂ ι) (a a' : ι) :
    outerProj ψ a a' = ψ.ofLp a * star (ψ.ofLp a') := by
  rfl

theorem outerProj_conjTranspose {ι : Type*} (ψ : EuclideanSpace ℂ ι) :
    (outerProj ψ)ᴴ = outerProj ψ := by
  ext a a'
  simp [outerProj_apply, Matrix.conjTranspose_apply, mul_comm]

end RegisterDefs

section RegisterFinite

variable {QVar QTy : Type} [DecidableEq QVar]
variable (tyOf : QVar → QTy) (B : QTy → Type)
variable [∀ τ, Fintype (B τ)]

/-- Slice of a composite state `ψ ∈ ℋ_X` along the `i`-th basis vector `b i` of register `r`:
`(⟨b i| ⊗ I_{X \ q̄}) |ψ⟩ ∈ ℋ_{X \ q̄}`. -/
noncomputable def sliceState {k d : ℕ} {τs : Fin k → QTy} (X : Finset QVar) (r : Fin k ↪ QVar)
    (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X)
    (b : OrthonormalBasis (Fin d) ℂ (RegHilbert B τs))
    (ψ : QState tyOf B X) (i : Fin d) : QState tyOf B (X \ regFinset r) :=
  WithLp.toLp 2 fun rest ↦
    ∑ a : RegBasis B τs,
      star ((b i).ofLp a) * ψ.ofLp ((splitConfig tyOf B X r hr hsub).symm (a, rest))

theorem sliceState_apply {k d : ℕ} {τs : Fin k → QTy} (X : Finset QVar) (r : Fin k ↪ QVar)
    (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X)
    (b : OrthonormalBasis (Fin d) ℂ (RegHilbert B τs))
    (ψ : QState tyOf B X) (i : Fin d) (rest : QConfig tyOf B (X \ regFinset r)) :
    (sliceState tyOf B X r hr hsub b ψ i).ofLp rest =
      ∑ a : RegBasis B τs,
        star ((b i).ofLp a) * ψ.ofLp ((splitConfig tyOf B X r hr hsub).symm (a, rest)) := by
  rfl

/-- Completeness of an orthonormal basis in coordinate form:
`∑_i (b i)_a · conj((b i)_{a'}) = δ_{a, a'}`. -/
theorem orthonormalBasis_sum_mul_star {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ ι)) (a a' : ι) :
    ∑ i : Fin d, (b i).ofLp a * star ((b i).ofLp a') = if a = a' then 1 else 0 := by
  have hrep := b.sum_repr' (ket a')
  have hval := congr_arg (fun v : EuclideanSpace ℂ ι ↦ v.ofLp a) hrep
  have hsum_ofLp : ∀ (s : Finset (Fin d)) (f : Fin d → EuclideanSpace ℂ ι) (x : ι),
      (∑ i ∈ s, f i).ofLp x = ∑ i ∈ s, (f i).ofLp x := by
    intro s f x
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => simp [Finset.sum_insert hj, ih]
  have hval' := hsum_ofLp Finset.univ (fun i ↦ inner ℂ (b i) (ket a') • b i) a
  rw [hval', ket_apply] at hval
  have hinner : ∀ i : Fin d, (inner ℂ (b i) (ket a') • b i).ofLp a =
      (b i).ofLp a * star ((b i).ofLp a') := fun i ↦ by
    rw [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp [ket_apply, mul_comm]
  simp_rw [hinner] at hval
  exact hval

/-- Every state `ψ ∈ ℋ_X` decomposes along any orthonormal basis `b` of register `r` via its
slices: `ψ = ∑_i |b_i⟩_{q̄} ⊗ sliceState b ψ i` (Section 3.2). -/
theorem sum_embedProd_sliceState {k d : ℕ} {τs : Fin k → QTy} (X : Finset QVar) (r : Fin k ↪ QVar)
    (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X)
    (b : OrthonormalBasis (Fin d) ℂ (RegHilbert B τs)) (ψ : QState tyOf B X) :
    ∑ i : Fin d, embedProd tyOf B X r hr hsub (b i) (sliceState tyOf B X r hr hsub b ψ i) =
      ψ := by
  classical
  have hsum_ofLp : ∀ (s : Finset (Fin d)) (f : Fin d → QState tyOf B X) (x : QConfig tyOf B X),
      (∑ i ∈ s, f i).ofLp x = ∑ i ∈ s, (f i).ofLp x := by
    intro s f x
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => simp [Finset.sum_insert hj, ih]
  ext x
  rw [hsum_ofLp]
  simp only [embedProd_apply, sliceState_apply]
  set p := splitConfig tyOf B X r hr hsub x
  calc
    ∑ i : Fin d,
        (b i).ofLp p.1 *
          ∑ a : RegBasis B τs,
            star ((b i).ofLp a) * ψ.ofLp ((splitConfig tyOf B X r hr hsub).symm (a, p.2))
      = ∑ a : RegBasis B τs,
          (∑ i : Fin d, (b i).ofLp p.1 * star ((b i).ofLp a)) *
            ψ.ofLp ((splitConfig tyOf B X r hr hsub).symm (a, p.2)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = ∑ a : RegBasis B τs,
          (if p.1 = a then 1 else 0) *
            ψ.ofLp ((splitConfig tyOf B X r hr hsub).symm (a, p.2)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [orthonormalBasis_sum_mul_star b p.1 a]
    _ = ψ.ofLp ((splitConfig tyOf B X r hr hsub).symm (p.1, p.2)) := by
          simp
    _ = ψ.ofLp x := by
          simp [p]

/-- Uniqueness of orthonormal-basis register decomposition: if
`ψ = ∑_i α_i · (|b_i⟩_{q̄} ⊗ |θ_i⟩)`, then `sliceState b ψ i = α_i • |θ_i⟩` for every `i`. -/
theorem sliceState_sum_embedProd {k d : ℕ} {τs : Fin k → QTy} (X : Finset QVar) (r : Fin k ↪ QVar)
    (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X)
    (b : OrthonormalBasis (Fin d) ℂ (RegHilbert B τs))
    (α : Fin d → ℂ) (θ : Fin d → QState tyOf B (X \ regFinset r)) (i : Fin d) :
    sliceState tyOf B X r hr hsub b
        (∑ j : Fin d, α j • embedProd tyOf B X r hr hsub (b j) (θ j)) i =
      α i • θ i := by
  classical
  have hsum_ofLp : ∀ (s : Finset (Fin d)) (f : Fin d → QState tyOf B X) (x : QConfig tyOf B X),
      (∑ j ∈ s, f j).ofLp x = ∑ j ∈ s, (f j).ofLp x := by
    intro s f x
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => simp [Finset.sum_insert hj, ih]
  ext rest
  rw [sliceState_apply, PiLp.smul_apply, smul_eq_mul]
  have hterm : ∀ a : RegBasis B τs,
      (∑ j : Fin d, α j • embedProd tyOf B X r hr hsub (b j) (θ j)).ofLp
          ((splitConfig tyOf B X r hr hsub).symm (a, rest)) =
        ∑ j : Fin d, α j * ((b j).ofLp a * (θ j).ofLp rest) := fun a ↦ by
    rw [hsum_ofLp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, embedProd_apply, Equiv.apply_symm_apply]
  simp_rw [hterm]
  have hinner : ∀ j : Fin d,
      ∑ a : RegBasis B τs, star ((b i).ofLp a) * (b j).ofLp a = if i = j then 1 else 0 := by
    intro j
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
    convert h using 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [mul_comm]
  calc
    ∑ a : RegBasis B τs,
        star ((b i).ofLp a) * ∑ j : Fin d, α j * ((b j).ofLp a * (θ j).ofLp rest)
      = ∑ j : Fin d,
          (∑ a : RegBasis B τs, star ((b i).ofLp a) * (b j).ofLp a) *
            (α j * (θ j).ofLp rest) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          ring
    _ = ∑ j : Fin d, (if i = j then 1 else 0) * (α j * (θ j).ofLp rest) := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [hinner j]
    _ = α i * (θ i).ofLp rest := by
          simp

theorem outerProj_mul_outerProj_orthonormal {ι : Type*} [Fintype ι] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ ι)) (i j : Fin d) :
    outerProj (b i) * outerProj (b j) = if i = j then outerProj (b i) else 0 := by
  ext a a'
  have h := orthonormal_iff_ite.mp b.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
  simp only [Matrix.mul_apply, outerProj_apply]
  have hsum :
      (∑ x : ι, (b i).ofLp a * star ((b i).ofLp x) * ((b j).ofLp x * star ((b j).ofLp a'))) =
        ((b i).ofLp a * star ((b j).ofLp a')) *
          ∑ x : ι, (b j).ofLp x * star ((b i).ofLp x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  have h' : ∑ x : ι, (b j).ofLp x * star ((b i).ofLp x) = if i = j then 1 else 0 := h
  rw [hsum, h']
  by_cases hij : i = j
  · subst hij; simp [outerProj_apply]
  · simp [hij]

theorem sum_outerProj_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ ι)) :
    ∑ i : Fin d, outerProj (b i) = 1 := by
  ext a a'
  simp only [Matrix.sum_apply, outerProj_apply, Matrix.one_apply]
  exact orthonormalBasis_sum_mul_star b a a'

/-- Matrix of the lifted unitary `U ⊗ I_{X \ q̄}` on `QConfig X` (Table 1 rule `(GA)`). -/
noncomputable def liftUnitaryMatrix [∀ τ, DecidableEq (B τ)] {k : ℕ} {τs : Fin k → QTy}
    (X : Finset QVar) (r : Fin k ↪ QVar) (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X)
    (U : Matrix (RegBasis B τs) (RegBasis B τs) ℂ) :
    Matrix (QConfig tyOf B X) (QConfig tyOf B X) ℂ :=
  (U ⊗ₖ (1 : Matrix (QConfig tyOf B (X \ regFinset r)) _ ℂ)).submatrix
    (splitConfig tyOf B X r hr hsub) (splitConfig tyOf B X r hr hsub)

/-- Lifted register unitary `U ⊗ I_{X \ q̄} ∈ unitaryGroup (QConfig X) ℂ`. -/
noncomputable def liftUnitary [∀ τ, DecidableEq (B τ)] {k : ℕ} {τs : Fin k → QTy}
    (X : Finset QVar) (r : Fin k ↪ QVar) (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X)
    (U : Matrix.unitaryGroup (RegBasis B τs) ℂ) :
    Matrix.unitaryGroup (QConfig tyOf B X) ℂ :=
  ⟨liftUnitaryMatrix tyOf B X r hr hsub (U : Matrix _ _ ℂ), by
    refine submatrix_equiv_mem_unitary (splitConfig tyOf B X r hr hsub) ?_
    rw [Matrix.mem_unitaryGroup_iff]
    rw [Matrix.star_eq_conjTranspose, kronecker_conjTranspose,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hU : U.val * U.valᴴ = 1 := by
      have hmem := Matrix.mem_unitaryGroup_iff.mp U.2
      rwa [Matrix.star_eq_conjTranspose] at hmem
    rw [hU, Matrix.one_kronecker_one]⟩

theorem liftUnitary_apply [∀ τ, DecidableEq (B τ)] {k : ℕ} {τs : Fin k → QTy} (X : Finset QVar)
    (r : Fin k ↪ QVar) (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X)
    (U : Matrix.unitaryGroup (RegBasis B τs) ℂ) (y x : QConfig tyOf B X) :
    (liftUnitary tyOf B X r hr hsub U : Matrix _ _ ℂ) y x =
      if (splitConfig tyOf B X r hr hsub y).2 = (splitConfig tyOf B X r hr hsub x).2 then
        (U : Matrix _ _ ℂ) (splitConfig tyOf B X r hr hsub y).1
          (splitConfig tyOf B X r hr hsub x).1
      else 0 := by
  change ((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix _ _ ℂ))
      (splitConfig tyOf B X r hr hsub y) (splitConfig tyOf B X r hr hsub x) = _
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem liftUnitary_one [∀ τ, DecidableEq (B τ)] {k : ℕ} {τs : Fin k → QTy} (X : Finset QVar)
    (r : Fin k ↪ QVar) (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X) :
    liftUnitary tyOf B X r hr hsub 1 = 1 := by
  apply Subtype.ext
  change ((1 : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix _ _ ℂ)).submatrix _ _ = 1
  rw [Matrix.one_kronecker_one, submatrix_one_equiv]

theorem liftUnitary_mul [∀ τ, DecidableEq (B τ)] {k : ℕ} {τs : Fin k → QTy} (X : Finset QVar)
    (r : Fin k ↪ QVar) (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X)
    (U V : Matrix.unitaryGroup (RegBasis B τs) ℂ) :
    liftUnitary tyOf B X r hr hsub (U * V) =
      liftUnitary tyOf B X r hr hsub U * liftUnitary tyOf B X r hr hsub V := by
  apply Subtype.ext
  simp only [liftUnitary, liftUnitaryMatrix, Submonoid.coe_mul]
  rw [← submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- Action of a lifted unitary `U ⊗ I_{X \ q̄}` on a product state `|φ⟩_{q̄} ⊗ |θ⟩_{X \ q̄}`. -/
theorem unitaryEquiv_liftUnitary_embedProd [∀ τ, DecidableEq (B τ)] {k : ℕ} {τs : Fin k → QTy}
    (X : Finset QVar) (r : Fin k ↪ QVar) (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X)
    (U : Matrix.unitaryGroup (RegBasis B τs) ℂ)
    (φ : RegHilbert B τs) (θ : QState tyOf B (X \ regFinset r)) :
    unitaryEquiv (liftUnitary tyOf B X r hr hsub U) (embedProd tyOf B X r hr hsub φ θ) =
      embedProd tyOf B X r hr hsub (unitaryEquiv U φ) θ := by
  ext y
  rw [unitaryEquiv_apply, embedProd_apply, unitaryEquiv_apply]
  simp only [Matrix.mulVec, dotProduct, embedProd_apply, liftUnitary_apply]
  set e := splitConfig tyOf B X r hr hsub
  rw [← Equiv.sum_comp e.symm]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  calc
    ∑ a : RegBasis B τs,
        ∑ rest : QConfig tyOf B (X \ regFinset r),
          (if (e y).2 = rest then (U : Matrix _ _ ℂ) (e y).1 a else 0) *
            (φ.ofLp a * θ.ofLp rest)
      = ∑ a : RegBasis B τs,
          (U : Matrix _ _ ℂ) (e y).1 a * (φ.ofLp a * θ.ofLp (e y).2) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single (e y).2]
          · simp
          · intro b _ hne
            have hne' : (e y).2 ≠ b := hne.symm
            simp [hne']
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    _ = (∑ a : RegBasis B τs, (U : Matrix _ _ ℂ) (e y).1 a * φ.ofLp a) * θ.ofLp (e y).2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          ring

/-- Lift a unitary on a variable subset `Y ⊆ X` to `U ⊗ I_{X \ Y}` on `X`. -/
noncomputable def liftSubUnitary [∀ τ, DecidableEq (B τ)] (X Y : Finset QVar) (hsub : Y ⊆ X)
    (U : Matrix.unitaryGroup (QConfig tyOf B Y) ℂ) :
    Matrix.unitaryGroup (QConfig tyOf B X) ℂ :=
  ⟨((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix (QConfig tyOf B (X \ Y)) _ ℂ)).submatrix
      (splitSubsetConfig tyOf B X Y hsub) (splitSubsetConfig tyOf B X Y hsub), by
    refine submatrix_equiv_mem_unitary (splitSubsetConfig tyOf B X Y hsub) ?_
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      kronecker_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
    have hU : U.val * U.valᴴ = 1 := by
      have hmem := Matrix.mem_unitaryGroup_iff.mp U.2
      rwa [Matrix.star_eq_conjTranspose] at hmem
    rw [hU, Matrix.one_kronecker_one]⟩

theorem liftSubUnitary_apply [∀ τ, DecidableEq (B τ)] (X Y : Finset QVar) (hsub : Y ⊆ X)
    (U : Matrix.unitaryGroup (QConfig tyOf B Y) ℂ) (y x : QConfig tyOf B X) :
    (liftSubUnitary tyOf B X Y hsub U : Matrix _ _ ℂ) y x =
      if (splitSubsetConfig tyOf B X Y hsub y).2 = (splitSubsetConfig tyOf B X Y hsub x).2 then
        (U : Matrix _ _ ℂ) (splitSubsetConfig tyOf B X Y hsub y).1
          (splitSubsetConfig tyOf B X Y hsub x).1
      else 0 := by
  change ((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix _ _ ℂ))
      (splitSubsetConfig tyOf B X Y hsub y) (splitSubsetConfig tyOf B X Y hsub x) = _
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem liftSubUnitary_one [∀ τ, DecidableEq (B τ)] (X Y : Finset QVar) (hsub : Y ⊆ X) :
    liftSubUnitary tyOf B X Y hsub 1 = 1 := by
  apply Subtype.ext
  change ((1 : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix _ _ ℂ)).submatrix _ _ = 1
  rw [Matrix.one_kronecker_one, submatrix_one_equiv]

theorem liftSubUnitary_mul [∀ τ, DecidableEq (B τ)] (X Y : Finset QVar) (hsub : Y ⊆ X)
    (U V : Matrix.unitaryGroup (QConfig tyOf B Y) ℂ) :
    liftSubUnitary tyOf B X Y hsub (U * V) =
      liftSubUnitary tyOf B X Y hsub U * liftSubUnitary tyOf B X Y hsub V := by
  apply Subtype.ext
  simp only [liftSubUnitary, Submonoid.coe_mul]
  rw [← submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- Lifted unitaries acting on disjoint variable subsets `Y₁, Y₂ ⊆ X` commute and their product
equals the entrywise tensor product `U₁ ⊗ U₂ ⊗ I_{X \ (Y₁ ∪ Y₂)}`. -/
theorem liftSubUnitary_mul_of_disjoint [∀ τ, DecidableEq (B τ)] (X Y₁ Y₂ : Finset QVar)
    (h₁ : Y₁ ⊆ X) (h₂ : Y₂ ⊆ X) (hdisj : Disjoint Y₁ Y₂)
    (U₁ : Matrix.unitaryGroup (QConfig tyOf B Y₁) ℂ)
    (U₂ : Matrix.unitaryGroup (QConfig tyOf B Y₂) ℂ)
    (y x : QConfig tyOf B X) :
    ((liftSubUnitary tyOf B X Y₂ h₂ U₂ * liftSubUnitary tyOf B X Y₁ h₁ U₁ :
        Matrix.unitaryGroup (QConfig tyOf B X) ℂ) : Matrix _ _ ℂ) y x =
      if ∀ q : X, q.1 ∉ Y₁ → q.1 ∉ Y₂ → y q = x q then
        (U₁ : Matrix _ _ ℂ) (fun q : Y₁ ↦ y ⟨q.1, h₁ q.2⟩) (fun q : Y₁ ↦ x ⟨q.1, h₁ q.2⟩) *
          (U₂ : Matrix _ _ ℂ) (fun q : Y₂ ↦ y ⟨q.1, h₂ q.2⟩) (fun q : Y₂ ↦ x ⟨q.1, h₂ q.2⟩)
      else 0 := by
  change (∑ z : QConfig tyOf B X,
      (liftSubUnitary tyOf B X Y₂ h₂ U₂ : Matrix _ _ ℂ) y z *
        (liftSubUnitary tyOf B X Y₁ h₁ U₁ : Matrix _ _ ℂ) z x) = _
  let z₀ : QConfig tyOf B X := fun q ↦ if q.1 ∈ Y₁ then y q else x q
  have hterm : ∀ z : QConfig tyOf B X,
      (liftSubUnitary tyOf B X Y₂ h₂ U₂ : Matrix _ _ ℂ) y z *
        (liftSubUnitary tyOf B X Y₁ h₁ U₁ : Matrix _ _ ℂ) z x =
      if z = z₀ ∧ (∀ q : X, q.1 ∉ Y₁ → q.1 ∉ Y₂ → y q = x q) then
        (U₁ : Matrix _ _ ℂ) (fun q : Y₁ ↦ y ⟨q.1, h₁ q.2⟩) (fun q : Y₁ ↦ x ⟨q.1, h₁ q.2⟩) *
          (U₂ : Matrix _ _ ℂ) (fun q : Y₂ ↦ y ⟨q.1, h₂ q.2⟩) (fun q : Y₂ ↦ x ⟨q.1, h₂ q.2⟩)
      else 0 := by
    intro z
    rw [liftSubUnitary_apply, liftSubUnitary_apply]
    by_cases hcond :
        (splitSubsetConfig tyOf B X Y₂ h₂ y).2 = (splitSubsetConfig tyOf B X Y₂ h₂ z).2 ∧
        (splitSubsetConfig tyOf B X Y₁ h₁ z).2 = (splitSubsetConfig tyOf B X Y₁ h₁ x).2
    · rcases hcond with ⟨hc₂, hc₁⟩
      have hzy : ∀ q : X, q.1 ∉ Y₂ → y q = z q := fun q hq ↦
        congr_fun hc₂ ⟨q.1, Finset.mem_sdiff.mpr ⟨q.2, hq⟩⟩
      have hzx : ∀ q : X, q.1 ∉ Y₁ → z q = x q := fun q hq ↦
        congr_fun hc₁ ⟨q.1, Finset.mem_sdiff.mpr ⟨q.2, hq⟩⟩
      have hz_eq : z = z₀ := by
        funext q
        by_cases hq1 : q.1 ∈ Y₁
        · have hq2 : q.1 ∉ Y₂ := Finset.disjoint_left.mp hdisj hq1
          simp [z₀, hq1, (hzy q hq2).symm]
        · simp [z₀, hq1, hzx q hq1]
      have hout : ∀ q : X, q.1 ∉ Y₁ → q.1 ∉ Y₂ → y q = x q := fun q hq1 hq2 ↦
        (hzy q hq2).trans (hzx q hq1)
      have hzY₁ : (fun q : Y₁ ↦ z ⟨q.1, h₁ q.2⟩) = (fun q : Y₁ ↦ y ⟨q.1, h₁ q.2⟩) := by
        funext q; rw [hz_eq]; simp [z₀, q.2]
      have hzY₂ : (fun q : Y₂ ↦ z ⟨q.1, h₂ q.2⟩) = (fun q : Y₂ ↦ x ⟨q.1, h₂ q.2⟩) := by
        funext q; rw [hz_eq]
        have hnot1 : q.1 ∉ Y₁ := Finset.disjoint_right.mp hdisj q.2
        simp [z₀, hnot1]
      simp only [hc₂, hc₁, ↓reduceIte]
      have hpair : z = z₀ ∧ ∀ q : X, q.1 ∉ Y₁ → q.1 ∉ Y₂ → y q = x q := ⟨hz_eq, hout⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hpair).elim)]
      change (U₂ : Matrix _ _ ℂ) (fun q : Y₂ ↦ y ⟨q.1, h₂ q.2⟩) (fun q : Y₂ ↦ z ⟨q.1, h₂ q.2⟩) *
        (U₁ : Matrix _ _ ℂ) (fun q : Y₁ ↦ z ⟨q.1, h₁ q.2⟩) (fun q : Y₁ ↦ x ⟨q.1, h₁ q.2⟩) = _
      rw [hzY₁, hzY₂, mul_comm]
    · have hnot : ¬(z = z₀ ∧ ∀ q : X, q.1 ∉ Y₁ → q.1 ∉ Y₂ → y q = x q) := by
        rintro ⟨rfl, hout⟩
        apply hcond
        refine ⟨?_, ?_⟩
        · funext q
          have hq2 : q.1 ∉ Y₂ := (Finset.mem_sdiff.mp q.2).2
          by_cases hq1 : q.1 ∈ Y₁
          · simp [splitSubsetConfig, z₀, hq1]
          · simp [splitSubsetConfig, z₀, hq1, hout ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩ hq1 hq2]
        · funext q
          have hq1 : q.1 ∉ Y₁ := (Finset.mem_sdiff.mp q.2).2
          simp [splitSubsetConfig, z₀, hq1]
      simp only [hnot, ↓reduceIte]
      by_cases h₂eq :
          (splitSubsetConfig tyOf B X Y₂ h₂ y).2 = (splitSubsetConfig tyOf B X Y₂ h₂ z).2
      · have h₁ne :
            (splitSubsetConfig tyOf B X Y₁ h₁ z).2 ≠ (splitSubsetConfig tyOf B X Y₁ h₁ x).2 :=
          fun h₁eq ↦ hcond ⟨h₂eq, h₁eq⟩
        simp [h₂eq, h₁ne]
      · simp [h₂eq]
  simp_rw [hterm]
  by_cases hout : ∀ q : X, q.1 ∉ Y₁ → q.1 ∉ Y₂ → y q = x q
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hout).elim)]
    have hsum : ∀ z : QConfig tyOf B X,
        (if z = z₀ ∧ ∀ q : X, q.1 ∉ Y₁ → q.1 ∉ Y₂ → y q = x q then
          (U₁ : Matrix _ _ ℂ) (fun q : Y₁ ↦ y ⟨q.1, h₁ q.2⟩) (fun q : Y₁ ↦ x ⟨q.1, h₁ q.2⟩) *
            (U₂ : Matrix _ _ ℂ) (fun q : Y₂ ↦ y ⟨q.1, h₂ q.2⟩) (fun q : Y₂ ↦ x ⟨q.1, h₂ q.2⟩)
        else 0) =
        if z = z₀ then
          (U₁ : Matrix _ _ ℂ) (fun q : Y₁ ↦ y ⟨q.1, h₁ q.2⟩) (fun q : Y₁ ↦ x ⟨q.1, h₁ q.2⟩) *
            (U₂ : Matrix _ _ ℂ) (fun q : Y₂ ↦ y ⟨q.1, h₂ q.2⟩) (fun q : Y₂ ↦ x ⟨q.1, h₂ q.2⟩)
        else 0 := fun z ↦ by
      by_cases hz : z = z₀
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨hz, hout⟩).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h hz).elim)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hz h.1).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hz h).elim)]
    simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hout h).elim)]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ (hout h.2).elim

/-- Lifted unitaries on disjoint subsets commute: `(U₂ ⊗ I) (U₁ ⊗ I) = (U₁ ⊗ I) (U₂ ⊗ I)`. -/
theorem liftSubUnitary_comm_of_disjoint [∀ τ, DecidableEq (B τ)] (X Y₁ Y₂ : Finset QVar)
    (h₁ : Y₁ ⊆ X) (h₂ : Y₂ ⊆ X) (hdisj : Disjoint Y₁ Y₂)
    (U₁ : Matrix.unitaryGroup (QConfig tyOf B Y₁) ℂ)
    (U₂ : Matrix.unitaryGroup (QConfig tyOf B Y₂) ℂ) :
    liftSubUnitary tyOf B X Y₂ h₂ U₂ * liftSubUnitary tyOf B X Y₁ h₁ U₁ =
      liftSubUnitary tyOf B X Y₁ h₁ U₁ * liftSubUnitary tyOf B X Y₂ h₂ U₂ := by
  apply Subtype.ext
  ext y x
  rw [liftSubUnitary_mul_of_disjoint tyOf B X Y₁ Y₂ h₁ h₂ hdisj U₁ U₂ y x,
    liftSubUnitary_mul_of_disjoint tyOf B X Y₂ Y₁ h₂ h₁ hdisj.symm U₂ U₁ y x]
  have hiff : (∀ q : X, q.1 ∉ Y₁ → q.1 ∉ Y₂ → y q = x q) ↔
      (∀ q : X, q.1 ∉ Y₂ → q.1 ∉ Y₁ → y q = x q) :=
    ⟨fun h q h2 h1 ↦ h q h1 h2, fun h q h1 h2 ↦ h q h2 h1⟩
  simp only [hiff]
  split_ifs
  · ring
  · rfl

/-- Raw matrix of the quantum multiplexor `∑_i |b_i⟩⟨b_i| ⊗ U_i` on `RegBasis × Rest`
(Equation (6)). -/
noncomputable def multiplexorRawMatrix {k d : ℕ} {τs : Fin k → QTy} (X : Finset QVar)
    (r : Fin k ↪ QVar) (b : OrthonormalBasis (Fin d) ℂ (RegHilbert B τs))
    (Us : Fin d → Matrix (QConfig tyOf B (X \ regFinset r))
        (QConfig tyOf B (X \ regFinset r)) ℂ) :
    Matrix (RegBasis B τs × QConfig tyOf B (X \ regFinset r))
      (RegBasis B τs × QConfig tyOf B (X \ regFinset r)) ℂ :=
  ∑ i : Fin d, outerProj (b i) ⊗ₖ Us i

theorem multiplexorRawMatrix_apply {k d : ℕ} {τs : Fin k → QTy} (X : Finset QVar)
    (r : Fin k ↪ QVar) (b : OrthonormalBasis (Fin d) ℂ (RegHilbert B τs))
    (Us : Fin d → Matrix (QConfig tyOf B (X \ regFinset r))
        (QConfig tyOf B (X \ regFinset r)) ℂ)
    (p q : RegBasis B τs × QConfig tyOf B (X \ regFinset r)) :
    multiplexorRawMatrix tyOf B X r b Us p q =
      ∑ i : Fin d, (b i).ofLp p.1 * star ((b i).ofLp q.1) * Us i p.2 q.2 := by
  simp [multiplexorRawMatrix, Matrix.sum_apply, Matrix.kroneckerMap_apply, outerProj_apply]

private lemma sum_outerProj_kronecker_mem_unitary {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ ι))
    (Us : Fin d → Matrix.unitaryGroup κ ℂ) :
    (∑ i : Fin d, outerProj (b i) ⊗ₖ (Us i : Matrix κ κ ℂ)) ∈
      Matrix.unitaryGroup (ι × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sum,
    Matrix.sum_mul]
  have h1 : ∀ i : Fin d,
      (outerProj (b i) ⊗ₖ (Us i : Matrix κ κ ℂ)) *
        (∑ j : Fin d, (outerProj (b j) ⊗ₖ (Us j : Matrix κ κ ℂ))ᴴ) =
      outerProj (b i) ⊗ₖ (1 : Matrix κ κ ℂ) := by
    intro i
    rw [Matrix.mul_sum, Finset.sum_eq_single i]
    · rw [kronecker_conjTranspose, outerProj_conjTranspose, ← Matrix.mul_kronecker_mul,
        outerProj_mul_outerProj_orthonormal b i i]
      simp only [↓reduceIte]
      have hU : (Us i : Matrix κ κ ℂ) * (Us i : Matrix κ κ ℂ)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp (Us i).2)
      rw [hU]
    · intro j _ hji
      rw [kronecker_conjTranspose, outerProj_conjTranspose, ← Matrix.mul_kronecker_mul,
        outerProj_mul_outerProj_orthonormal b i j]
      simp [hji.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp_rw [h1]
  have h2 : (∑ i : Fin d, outerProj (b i) ⊗ₖ (1 : Matrix κ κ ℂ)) =
      (∑ i : Fin d, outerProj (b i)) ⊗ₖ (1 : Matrix κ κ ℂ) := by
    ext ⟨a, u⟩ ⟨a', u'⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [h2, sum_outerProj_orthonormal b, Matrix.one_kronecker_one]

/-- Quantum multiplexor unitary `∑_{i=1}^d |ψ_i⟩⟨ψ_i| ⊗ U_i ∈ unitaryGroup (QConfig X) ℂ`
(Section 3.2, Equation (6)). -/
noncomputable def multiplexorUnitary [∀ τ, DecidableEq (B τ)] {k d : ℕ} {τs : Fin k → QTy}
    (X : Finset QVar) (r : Fin k ↪ QVar) (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X)
    (b : OrthonormalBasis (Fin d) ℂ (RegHilbert B τs))
    (Us : Fin d → Matrix.unitaryGroup (QConfig tyOf B (X \ regFinset r)) ℂ) :
    Matrix.unitaryGroup (QConfig tyOf B X) ℂ :=
  ⟨(multiplexorRawMatrix tyOf B X r b (fun i ↦ (Us i : Matrix _ _ ℂ))).submatrix
      (splitConfig tyOf B X r hr hsub) (splitConfig tyOf B X r hr hsub), by
    dsimp only [multiplexorRawMatrix]
    exact submatrix_equiv_mem_unitary (splitConfig tyOf B X r hr hsub)
      (sum_outerProj_kronecker_mem_unitary b Us)⟩

theorem multiplexorUnitary_apply [∀ τ, DecidableEq (B τ)] {k d : ℕ} {τs : Fin k → QTy}
    (X : Finset QVar) (r : Fin k ↪ QVar) (hr : ∀ i, tyOf (r i) = τs i) (hsub : regFinset r ⊆ X)
    (b : OrthonormalBasis (Fin d) ℂ (RegHilbert B τs))
    (Us : Fin d → Matrix.unitaryGroup (QConfig tyOf B (X \ regFinset r)) ℂ)
    (y x : QConfig tyOf B X) :
    (multiplexorUnitary tyOf B X r hr hsub b Us : Matrix _ _ ℂ) y x =
      multiplexorRawMatrix tyOf B X r b (fun j ↦ (Us j : Matrix _ _ ℂ))
        (splitConfig tyOf B X r hr hsub y) (splitConfig tyOf B X r hr hsub x) := by
  rfl

/-- Action of a quantum multiplexor on a basis-product state `|b_i⟩_{q̄} ⊗ |θ⟩_{X \ q̄}`. -/
theorem unitaryEquiv_multiplexorUnitary_embedProd [∀ τ, DecidableEq (B τ)] {k d : ℕ}
    {τs : Fin k → QTy} (X : Finset QVar) (r : Fin k ↪ QVar) (hr : ∀ i, tyOf (r i) = τs i)
    (hsub : regFinset r ⊆ X) (b : OrthonormalBasis (Fin d) ℂ (RegHilbert B τs))
    (Us : Fin d → Matrix.unitaryGroup (QConfig tyOf B (X \ regFinset r)) ℂ)
    (i : Fin d) (θ : QState tyOf B (X \ regFinset r)) :
    unitaryEquiv (multiplexorUnitary tyOf B X r hr hsub b Us)
        (embedProd tyOf B X r hr hsub (b i) θ) =
      embedProd tyOf B X r hr hsub (b i) (unitaryEquiv (Us i) θ) := by
  ext y
  rw [unitaryEquiv_apply, embedProd_apply, unitaryEquiv_apply]
  simp only [Matrix.mulVec, dotProduct, embedProd_apply]
  set e := splitConfig tyOf B X r hr hsub
  rw [← Equiv.sum_comp e.symm]
  simp only [Equiv.apply_symm_apply]
  have hrew : ∀ p : RegBasis B τs × QConfig tyOf B (X \ regFinset r),
      (multiplexorUnitary tyOf B X r hr hsub b Us : Matrix _ _ ℂ) y (e.symm p) =
        multiplexorRawMatrix tyOf B X r b (fun j ↦ (Us j : Matrix _ _ ℂ)) (e y) p := fun p ↦ by
    rw [multiplexorUnitary_apply, Equiv.apply_symm_apply]
  simp_rw [hrew]
  simp only [multiplexorRawMatrix, Matrix.sum_apply, Matrix.kroneckerMap_apply, outerProj_apply]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ j : Fin d,
      ∑ a : RegBasis B τs, star ((b j).ofLp a) * (b i).ofLp a = if j = i then 1 else 0 := by
    intro j
    have h := orthonormal_iff_ite.mp b.orthonormal j i
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
    convert h using 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [mul_comm]
  calc
    ∑ a : RegBasis B τs, ∑ u : QConfig tyOf B (X \ regFinset r),
        (∑ j : Fin d, (b j).ofLp (e y).1 * star ((b j).ofLp a) * (Us j : Matrix _ _ ℂ) (e y).2 u) *
          ((b i).ofLp a * θ.ofLp u)
      = ∑ j : Fin d,
          (b j).ofLp (e y).1 *
            (∑ a : RegBasis B τs, star ((b j).ofLp a) * (b i).ofLp a) *
            (∑ u : QConfig tyOf B (X \ regFinset r),
              (Us j : Matrix _ _ ℂ) (e y).2 u * θ.ofLp u) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          trans ∑ u : QConfig tyOf B (X \ regFinset r), ∑ j : Fin d, ∑ a : RegBasis B τs,
              (b j).ofLp (e y).1 * star ((b j).ofLp a) * (Us j : Matrix _ _ ℂ) (e y).2 u *
                ((b i).ofLp a * θ.ofLp u)
          · refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            ring
    _ = ∑ j : Fin d,
          (b j).ofLp (e y).1 * (if j = i then 1 else 0) *
            (∑ u : QConfig tyOf B (X \ regFinset r),
              (Us j : Matrix _ _ ℂ) (e y).2 u * θ.ofLp u) := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [hinner j]
    _ = (b i).ofLp (e y).1 *
          ∑ u : QConfig tyOf B (X \ regFinset r), (Us i : Matrix _ _ ℂ) (e y).2 u * θ.ofLp u := by
          simp

/-- Action of a quantum multiplexor on an arbitrary composite state `ψ ∈ ℋ_X`. -/
theorem unitaryEquiv_multiplexorUnitary_apply [∀ τ, DecidableEq (B τ)] {k d : ℕ}
    {τs : Fin k → QTy} (X : Finset QVar) (r : Fin k ↪ QVar) (hr : ∀ i, tyOf (r i) = τs i)
    (hsub : regFinset r ⊆ X) (b : OrthonormalBasis (Fin d) ℂ (RegHilbert B τs))
    (Us : Fin d → Matrix.unitaryGroup (QConfig tyOf B (X \ regFinset r)) ℂ)
    (ψ : QState tyOf B X) :
    unitaryEquiv (multiplexorUnitary tyOf B X r hr hsub b Us) ψ =
      ∑ i : Fin d,
        embedProd tyOf B X r hr hsub (b i)
          (unitaryEquiv (Us i) (sliceState tyOf B X r hr hsub b ψ i)) := by
  conv_lhs => rw [← sum_embedProd_sliceState tyOf B X r hr hsub b ψ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact unitaryEquiv_multiplexorUnitary_embedProd tyOf B X r hr hsub b Us i _

/-- Basis-change matrix `V_b` whose `i`-th column is the basis vector `|b_i⟩`. -/
noncomputable def basisChangeMatrix {ι : Type*} [Fintype ι] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ ι)) : Matrix ι (Fin d) ℂ :=
  Matrix.of fun a i ↦ (b i).ofLp a

/-- Block-diagonal matrix `diag(U₁, …, U_d)` indexed by `Fin d × Rest` (Section 3.2). -/
noncomputable def blockDiagMatrix {d : ℕ} {Rest : Type*}
    (Us : Fin d → Matrix Rest Rest ℂ) : Matrix (Fin d × Rest) (Fin d × Rest) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then Us p.1 p.2 q.2 else 0

/-- Block-diagonal matrix representation of the quantum multiplexor in the orthonormal basis
`{|ψ_i⟩}_{i=1}^d`: `(V_bᴴ ⊗ I) (∑_i |ψ_i⟩⟨ψ_i| ⊗ U_i) (V_b ⊗ I) = diag(U₁, …, U_d)`
(Section 3.2, line 186). -/
theorem multiplexorRawMatrix_blockDiag [∀ τ, DecidableEq (B τ)] {k d : ℕ} {τs : Fin k → QTy}
    (X : Finset QVar) (r : Fin k ↪ QVar) (b : OrthonormalBasis (Fin d) ℂ (RegHilbert B τs))
    (Us : Fin d → Matrix (QConfig tyOf B (X \ regFinset r))
        (QConfig tyOf B (X \ regFinset r)) ℂ) :
    ((basisChangeMatrix b)ᴴ ⊗ₖ
        (1 : Matrix (QConfig tyOf B (X \ regFinset r)) (QConfig tyOf B (X \ regFinset r)) ℂ)) *
      multiplexorRawMatrix tyOf B X r b Us *
      (basisChangeMatrix b ⊗ₖ
        (1 : Matrix (QConfig tyOf B (X \ regFinset r)) (QConfig tyOf B (X \ regFinset r)) ℂ)) =
      blockDiagMatrix Us := by
  have hV : ∀ i : Fin d,
      (basisChangeMatrix b)ᴴ * outerProj (b i) * basisChangeMatrix b =
        Matrix.single i i (1 : ℂ) := by
    intro i
    ext j l
    have hji : ∑ a : RegBasis B τs, star ((b j).ofLp a) * (b i).ofLp a =
        if j = i then 1 else 0 := by
      have h := orthonormal_iff_ite.mp b.orthonormal j i
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
      convert h using 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [mul_comm]
    have hil : ∑ a : RegBasis B τs, star ((b i).ofLp a) * (b l).ofLp a =
        if i = l then 1 else 0 := by
      have h := orthonormal_iff_ite.mp b.orthonormal i l
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
      convert h using 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [mul_comm]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, basisChangeMatrix, outerProj_apply,
      Matrix.of_apply, Matrix.single_apply]
    calc
      ∑ a' : RegBasis B τs,
          (∑ a : RegBasis B τs, star ((b j).ofLp a) * ((b i).ofLp a * star ((b i).ofLp a'))) *
            (b l).ofLp a'
        = (∑ a : RegBasis B τs, star ((b j).ofLp a) * (b i).ofLp a) *
            (∑ a' : RegBasis B τs, star ((b i).ofLp a') * (b l).ofLp a') := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a' _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            ring
      _ = (if j = i then 1 else 0) * (if i = l then 1 else 0) := by
            rw [hji, hil]
      _ = if i = j ∧ i = l then 1 else 0 := by
            by_cases h1 : i = j <;> by_cases h2 : i = l <;> simp [h1, h2, eq_comm]
  simp only [multiplexorRawMatrix, Matrix.mul_sum, Matrix.sum_mul]
  have hterm : ∀ i : Fin d,
      ((basisChangeMatrix b)ᴴ ⊗ₖ
          (1 : Matrix (QConfig tyOf B (X \ regFinset r)) (QConfig tyOf B (X \ regFinset r)) ℂ)) *
        (outerProj (b i) ⊗ₖ Us i) *
        (basisChangeMatrix b ⊗ₖ
          (1 : Matrix (QConfig tyOf B (X \ regFinset r)) (QConfig tyOf B (X \ regFinset r)) ℂ)) =
        Matrix.single i i (1 : ℂ) ⊗ₖ Us i := fun i ↦ by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      hV i]
  simp_rw [hterm]
  ext ⟨j, u⟩ ⟨l, v⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, blockDiagMatrix,
    Matrix.of_apply]
  by_cases hjl : j = l
  · subst hjl
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · simp only [hjl, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have : ¬(i = j ∧ i = l) := fun ⟨h1, h2⟩ ↦ hjl (h1.symm.trans h2)
    simp [this]

end RegisterFinite

end Papers.arxiv_2311_01725
