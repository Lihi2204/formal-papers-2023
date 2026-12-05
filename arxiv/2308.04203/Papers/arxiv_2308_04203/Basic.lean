module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Anitheou, Sylvain Attan, Kinvi
   Kangni, "Deformations of relative Rota-Baxter operators on Hom-Jacobi-Jordan algebras",
   arXiv:2308.04203, https://arxiv.org/abs/2308.04203. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.HomAlgebra.Basic
public import PaperLib.Algebra.HomAlgebra.Bimodule
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Hom-Jacobi-Jordan Algebras and Their Representations

Formalization of Section 2 of Jules Anithéou, Sylvain Attan, and Kinvi Kangni,
*Deformations of relative Rota-Baxter operators on Hom-Jacobi-Jordan algebras* (`arXiv:2308.04203`):
Hom-Jacobi-Jordan algebras, regularity, tensor and current Hom-Jacobi-Jordan algebras,
Hom-ideals, the Hom-annihilator `homAnn`, representations, direct-sum representations, and
one-dimensional / operator-space representation extensions.

## Main declarations

- `Papers.arxiv_2308_04203.homJacobian`: the Hom-Jacobian
  $J_\alpha(x, y, z) = (x \ast y) \ast \alpha(z) + (y \ast z) \ast \alpha(x) +
  (z \ast x) \ast \alpha(y)$.
- `Papers.arxiv_2308_04203.IsHomJacobiJordan`: predicate asserting that a multiplicative
  Hom-algebra `(A, *, α)` over a field `K` is commutative and satisfies `J_α(x, y, z) = 0`.
- `Papers.arxiv_2308_04203.IsRegular`: bijectivity of the twisting map `α`, providing integer
  powers `twistZPow`.
- `Papers.arxiv_2308_04203.tensorHomAlgebra`,
  `Papers.arxiv_2308_04203.isHomJacobiJordan_tensorHomAlgebra`,
  `Papers.arxiv_2308_04203.isHomJacobiJordan_currentHomAlgebra`: tensor product of a
  Hom-Jacobi-Jordan algebra with a commutative Hom-associative (or associative) algebra.
- `Papers.arxiv_2308_04203.IsHomIdeal`, `Papers.arxiv_2308_04203.homAnn`,
  `Papers.arxiv_2308_04203.isHomIdeal_homAnn`: Hom-ideals and the Hom-annihilator.
- `Papers.arxiv_2308_04203.IsHomJacobiJordanRep`, `Papers.arxiv_2308_04203.adjointRep`,
  `Papers.arxiv_2308_04203.trivialRep`, `Papers.arxiv_2308_04203.prodRep`,
  `Papers.arxiv_2308_04203.homExtRep`: representations of Hom-Jacobi-Jordan algebras and their
  constructions.
- `Papers.arxiv_2308_04203.exampleA1_not_homJacobiJordan`,
  `Papers.arxiv_2308_04203.validExample3D_isHomJacobiJordan`: refutation of Example 2.5 over
  fields of characteristic `≠ 2` together with a genuine non-abelian 3-dimensional
  Hom-Jacobi-Jordan algebra witness.

## Source correspondence

- Section 2 (`arXiv:2308.04203v1`):
  - Definitions 2.1–2.3 — `homJacobian`, `IsHomJacobiJordan`, `IsRegular`
  - Remark 2.4 — `isHomJacobiJordan_of_twist_eq_id`
  - Example 2.5 — `exampleA1Mul`, `exampleA1Twist`, `exampleA1_not_homJacobiJordan`,
    `validExample3D_isHomJacobiJordan`
  - Proposition 2.6 — `tensorHomAlgebra`, `isHomJacobiJordan_tensorHomAlgebra`
  - Proposition 2.7 — `currentHomAlgebra`, `isHomJacobiJordan_currentHomAlgebra`
  - Definition 2.8, Proposition 2.9 — `IsHomIdeal`, `homAnn`, `isHomIdeal_homAnn`
  - Definition 2.10, Remark 2.11, Example 2.12 — `IsHomJacobiJordanRep`,
    `isHomJacobiJordanRep_of_twist_eq_id`, `trivialRep`, `adjointRep`, `homIdealHomModule`,
    `homIdealRep`
  - Proposition 2.13 — `prodRep`, `instIsHomJacobiJordanRepProd`
  - Proposition 2.14 — `homExtRep`, `instIsHomJacobiJordanRepHomExt`, `linExtRep`,
    `isHomJacobiJordanRep_linExtRep`

## Implementation notes

- For Example 2.5, `exampleA1_not_homJacobiJordan` verifies that the candidate 3-dimensional
  structure constants fail multiplicativity whenever `char(K) ≠ 2`, while `validExample3D` supplies
  a non-abelian 3-dimensional Hom-Jacobi-Jordan algebra witness. See `README.md` for details on
  both Example 2.5 and the carrier formulations for Proposition 2.14.
-/

@[expose] public section

namespace Papers.arxiv_2308_04203

open TensorProduct

section HomJacobiJordan

variable {K : Type*} [Field K]
variable {A : Type*} [AddCommGroup A] [Module K A]
variable {B : Type*} [AddCommGroup B] [Module K B]

/-- The **Hom-Jacobian** of a multiplicative Hom-algebra `H = (A, *, α)`:
`J_α(x, y, z) = (x * y) * α(z) + (y * z) * α(x) + (z * x) * α(y)`. -/
def homJacobian (H : HomAlgebra K A) (x y z : A) : A :=
  H.mul (H.mul x y) (H.twist z) + H.mul (H.mul y z) (H.twist x) +
    H.mul (H.mul z x) (H.twist y)

/-- Definitional unfolding of `homJacobian`. -/
theorem homJacobian_def (H : HomAlgebra K A) (x y z : A) :
    homJacobian H x y z =
      H.mul (H.mul x y) (H.twist z) + H.mul (H.mul y z) (H.twist x) +
        H.mul (H.mul z x) (H.twist y) := rfl

/-- A multiplicative Hom-algebra `H = (A, *, α)` over a field `K` is a **Hom-Jacobi-Jordan
algebra** if its product is commutative and its Hom-Jacobian vanishes identically. -/
class IsHomJacobiJordan (H : HomAlgebra K A) : Prop extends H.IsCommutative where
  /-- Vanishing of the Hom-Jacobian: `(x * y) * α(z) + (y * z) * α(x) + (z * x) * α(y) = 0`. -/
  hom_jacobi : ∀ x y z : A, homJacobian H x y z = 0

/-- Characterization of `IsHomJacobiJordan`. -/
theorem isHomJacobiJordan_iff (H : HomAlgebra K A) :
    IsHomJacobiJordan H ↔ H.IsCommutative ∧ ∀ x y z : A, homJacobian H x y z = 0 :=
  ⟨fun h ↦ ⟨h.toIsCommutative, h.hom_jacobi⟩, fun ⟨hc, hj⟩ ↦ { hc with hom_jacobi := hj }⟩

/-- The Hom-Jacobi-Jordan identity `(x * y) * α(z) + (y * z) * α(x) + (z * x) * α(y) = 0`. -/
theorem IsHomJacobiJordan.homJacobian_eq_zero {H : HomAlgebra K A} [IsHomJacobiJordan H]
    (x y z : A) : homJacobian H x y z = 0 :=
  IsHomJacobiJordan.hom_jacobi x y z

/-- An untwisted multiplicative Hom-algebra (`twist = id`) is Hom-Jacobi-Jordan iff it is an
ordinary Jacobi-Jordan algebra. -/
theorem isHomJacobiJordan_of_twist_eq_id {H : HomAlgebra K A} (hα : H.twist = LinearMap.id) :
    IsHomJacobiJordan H ↔
      (∀ x y : A, H.mul x y = H.mul y x) ∧
      (∀ x y z : A, H.mul (H.mul x y) z + H.mul (H.mul y z) x + H.mul (H.mul z x) y = 0) := by
  simp [isHomJacobiJordan_iff, HomAlgebra.isCommutative_iff, homJacobian_def, hα]

/-- A multiplicative Hom-algebra `H` is **regular** if its twisting map `H.twist` is bijective. -/
class IsRegular (H : HomAlgebra K A) : Prop where
  /-- Bijectivity of `H.twist`. -/
  bijective_twist : Function.Bijective H.twist

/-- The twisting linear equivalence `A ≃ₗ[K] A` of a regular Hom-algebra. -/
noncomputable def IsRegular.twistEquiv (H : HomAlgebra K A) [h : IsRegular H] : A ≃ₗ[K] A :=
  LinearEquiv.ofBijective H.twist h.bijective_twist

/-- Evaluation of `IsRegular.twistEquiv`. -/
@[simp, grind =]
theorem IsRegular.twistEquiv_apply (H : HomAlgebra K A) [IsRegular H] (x : A) :
    IsRegular.twistEquiv H x = H.twist x := rfl

/-- Integer powers `α^s` (`s : ℤ`) of the twisting map of a regular Hom-algebra. -/
noncomputable def IsRegular.twistZPow (H : HomAlgebra K A) [IsRegular H] (s : ℤ) : A →ₗ[K] A :=
  ((IsRegular.twistEquiv H) ^ s : A ≃ₗ[K] A).toLinearMap

/-- `twistZPow` at `0` is the identity. -/
@[simp, grind =]
theorem IsRegular.twistZPow_zero (H : HomAlgebra K A) [IsRegular H] (x : A) :
    IsRegular.twistZPow H 0 x = x := by
  simp [IsRegular.twistZPow]

/-- `twistZPow` at `1` is `H.twist`. -/
@[simp, grind =]
theorem IsRegular.twistZPow_one (H : HomAlgebra K A) [IsRegular H] (x : A) :
    IsRegular.twistZPow H 1 x = H.twist x := by
  simp [IsRegular.twistZPow]

/-- `twistZPow` for nonnegative integers agrees with `H.twistPow`. -/
@[simp, grind =]
theorem IsRegular.twistZPow_natCast (H : HomAlgebra K A) [IsRegular H] (n : ℕ) (x : A) :
    IsRegular.twistZPow H n x = H.twistPow n x := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hpow : (IsRegular.twistEquiv H) ^ ((k + 1 : ℕ) : ℤ) =
        (IsRegular.twistEquiv H) * ((IsRegular.twistEquiv H) ^ (k : ℤ)) := by
      rw [Nat.cast_add, Nat.cast_one, add_comm, zpow_one_add]
    simp only [IsRegular.twistZPow, hpow, LinearEquiv.coe_toLinearMap, mul_apply_eq_comp,
      IsRegular.twistEquiv_apply, HomModule.twistPow_succ_apply] at ih ⊢
    rw [ih]

/-- Additivity of integer exponents for `IsRegular.twistZPow`. -/
theorem IsRegular.twistZPow_add (H : HomAlgebra K A) [IsRegular H] (r s : ℤ) (x : A) :
    IsRegular.twistZPow H (r + s) x = IsRegular.twistZPow H r (IsRegular.twistZPow H s x) := by
  simp [IsRegular.twistZPow, zpow_add]

/-- Every integer power `α^s` of a regular Hom-algebra preserves multiplication. -/
@[simp, grind =]
theorem IsRegular.twistZPow_mul (H : HomAlgebra K A) [IsRegular H] (s : ℤ) (x y : A) :
    IsRegular.twistZPow H s (H.mul x y) =
      H.mul (IsRegular.twistZPow H s x) (IsRegular.twistZPow H s y) := by
  cases s with
  | ofNat n =>
    simp
  | negSucc n =>
    have hinv : (IsRegular.twistEquiv H) ^ (Int.negSucc n) =
        ((IsRegular.twistEquiv H) ^ (n + 1))⁻¹ := zpow_negSucc _ _
    apply (IsRegular.twistEquiv H ^ (n + 1)).injective
    have h1 : ((IsRegular.twistEquiv H) ^ (n + 1)) (IsRegular.twistZPow H (Int.negSucc n)
        (H.mul x y)) = H.mul x y := by
      simp [IsRegular.twistZPow, hinv]
    rw [h1]
    have h2 : ∀ z : A, ((IsRegular.twistEquiv H) ^ (n + 1)) z = H.twistPow (n + 1) z := by
      intro z
      rw [← IsRegular.twistZPow_natCast, IsRegular.twistZPow]
      norm_cast
    rw [h2, H.map_twistPow_mul, ← h2, ← h2]
    simp [IsRegular.twistZPow, hinv]

/-- Any Hom-algebra morphism `f : H₁ → H₂` between Hom-Jacobi-Jordan algebras preserves the
Hom-Jacobian. -/
theorem map_homJacobian {H₁ : HomAlgebra K A} {H₂ : HomAlgebra K B}
    (f : HomAlgebraHom H₁ H₂) (x y z : A) :
    f (homJacobian H₁ x y z) = homJacobian H₂ (f x) (f y) (f z) := by
  simp [homJacobian_def]

end HomJacobiJordan

/-! ### Example 2.5 Disproof and Non-Degenerate 3D Witness -/

section ExamplesSec2

variable (K : Type*) [Field K]

/-- The candidate multiplication on `Fin 3 → K` from Example 2.5:
$e_2 \ast e_2 = e_3$, $e_2 \ast e_3 = e_3 \ast e_2 = 2e_1$, $e_3 \ast e_3 = 2e_3$. -/
def exampleA1Mul : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) where
  toFun x :=
    { toFun := fun y ↦ ![2 * (x 1 * y 2 + x 2 * y 1), 0, x 1 * y 1 + 2 * (x 2 * y 2)]
      map_add' := fun y₁ y₂ ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r y ↦ by
        ext i; fin_cases i <;> simp <;> ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := LinearMap.ext fun y ↦ by
    ext i; fin_cases i <;> simp <;> ring

/-- The twisting endomorphism $\alpha(e_1) = e_1, \alpha(e_2) = 2e_2, \alpha(e_3) = 2e_3$ of
Example 2.5. -/
def exampleA1Twist : (Fin 3 → K) →ₗ[K] (Fin 3 → K) where
  toFun x := ![x 0, 2 * x 1, 2 * x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

/-- Over any field `K` with `char K ≠ 2`, the candidate structure `(Fin 3 → K, *, α)` from
Example 2.5 fails multiplicativity (`α(e₂ * e₂) ≠ α(e₂) * α(e₂)`), so no `HomAlgebra` /
`IsHomJacobiJordan` structure exists on those data. -/
theorem exampleA1_not_homJacobiJordan [NeZero (2 : K)] :
    ¬ ∃ H : HomAlgebra K (Fin 3 → K),
      H.mul = exampleA1Mul K ∧ H.twist = exampleA1Twist K ∧ IsHomJacobiJordan H := by
  rintro ⟨H, hmul, htwist, _⟩
  let e₂ : Fin 3 → K := ![0, 1, 0]
  have h1 := H.map_mul e₂ e₂
  rw [hmul, htwist] at h1
  have h2 : (2 : K) = 2 * 2 := by
    simpa [exampleA1Mul, exampleA1Twist, e₂] using congrFun h1 2
  have htwo : (2 : K) ≠ 0 := NeZero.ne 2
  apply htwo
  calc (2 : K) = 2 * 2 - 2 := by ring
    _ = 2 - 2 := by rw [← h2]
    _ = 0 := sub_self 2

/-- A genuine non-abelian 3-dimensional regular Hom-Jacobi-Jordan algebra over `K`:
`e₁ * e₁ = e₂`, `α(e₁) = e₁`, `α(e₂) = e₂`, `α(e₃) = 2 e₃` (all other basis products zero). -/
def validExample3D : HomAlgebra K (Fin 3 → K) where
  twist :=
    { toFun := fun x ↦ ![x 0, x 1, 2 * x 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp; ring }
  mul :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ![0, x 0 * y 0, 0]
          map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp; ring
          map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp; ring }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        ext i; fin_cases i <;> simp; ring
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        ext i; fin_cases i <;> simp; ring }
  map_mul' x y := by
    ext i; fin_cases i <;> simp

/-- `validExample3D K` is a non-trivial Hom-Jacobi-Jordan algebra. -/
theorem validExample3D_isHomJacobiJordan : IsHomJacobiJordan (validExample3D K) where
  mul_comm x y := by
    ext i; fin_cases i <;> simp [validExample3D, mul_comm]
  hom_jacobi x y z := by
    ext i; fin_cases i <;> simp [homJacobian_def, validExample3D]

end ExamplesSec2

/-! ### Proposition 2.6 & 2.7: Tensor Product and Current Hom-Jacobi-Jordan Algebras -/

section TensorProduct

variable {K : Type*} [Field K]
variable {L : Type*} [AddCommGroup L] [Module K L]
variable {B : Type*} [AddCommGroup B] [Module K B]

/-- Multiplication on `L ⊗[K] B` defined by `(x ⊗ a) ∘ (y ⊗ b) = (x * y) ⊗ (a * b)`. -/
noncomputable def tensorMul (H₁ : HomAlgebra K L) (H₂ : HomAlgebra K B) :
    (L ⊗[K] B) →ₗ[K] (L ⊗[K] B) →ₗ[K] (L ⊗[K] B) :=
  TensorProduct.lift
    { toFun := fun x ↦
        { toFun := fun a ↦
            TensorProduct.lift
              { toFun := fun y ↦
                  { toFun := fun b ↦ (H₁.mul x y) ⊗ₜ[K] (H₂.mul a b)
                    map_add' := fun b₁ b₂ ↦ by simp [TensorProduct.tmul_add]
                    map_smul' := fun r b ↦ by simp [TensorProduct.tmul_smul] }
                map_add' := fun y₁ y₂ ↦ LinearMap.ext fun b ↦ by simp [TensorProduct.add_tmul]
                map_smul' := fun r y ↦ LinearMap.ext fun b ↦ by simp [TensorProduct.smul_tmul] }
          map_add' := fun a₁ a₂ ↦ LinearMap.ext fun v ↦ by
            induction v using TensorProduct.inductionOn with
            | tmul y b => simp [TensorProduct.tmul_add]
            | add v₁ v₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂, map_add]
          map_smul' := fun r a ↦ LinearMap.ext fun v ↦ by
            induction v using TensorProduct.inductionOn with
            | tmul y b => simp [TensorProduct.tmul_smul]
            | add v₁ v₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun a ↦ LinearMap.ext fun v ↦ by
        induction v using TensorProduct.inductionOn with
        | tmul y b => simp [TensorProduct.add_tmul]
        | add v₁ v₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂, map_add]
      map_smul' := fun r x ↦ LinearMap.ext fun a ↦ LinearMap.ext fun v ↦ by
        induction v using TensorProduct.inductionOn with
        | tmul y b => simp [TensorProduct.smul_tmul]
        | add v₁ v₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂] }

/-- Evaluation of `tensorMul` on pure tensors. -/
@[simp, grind =]
theorem tensorMul_tmul (H₁ : HomAlgebra K L) (H₂ : HomAlgebra K B)
    (x y : L) (a b : B) :
    tensorMul H₁ H₂ (x ⊗ₜ[K] a) (y ⊗ₜ[K] b) = (H₁.mul x y) ⊗ₜ[K] (H₂.mul a b) := rfl

/-- The **tensor product multiplicative Hom-algebra** `(L ⊗[K] B, ∘, α ⊗ β)` of two
multiplicative Hom-algebras. -/
noncomputable def tensorHomAlgebra (H₁ : HomAlgebra K L) (H₂ : HomAlgebra K B) :
    HomAlgebra K (L ⊗[K] B) where
  twist := TensorProduct.map H₁.twist H₂.twist
  mul := tensorMul H₁ H₂
  map_mul' u v := by
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
    | tmul x a =>
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | tmul y b => simp [TensorProduct.map_tmul]

/-- Evaluation of the twist map of `tensorHomAlgebra` on pure tensors. -/
@[simp, grind =]
theorem tensorHomAlgebra_twist_tmul (H₁ : HomAlgebra K L) (H₂ : HomAlgebra K B)
    (x : L) (a : B) :
    (tensorHomAlgebra H₁ H₂).twist (x ⊗ₜ[K] a) = (H₁.twist x) ⊗ₜ[K] (H₂.twist a) := rfl

/-- Evaluation of the multiplication of `tensorHomAlgebra` on pure tensors. -/
@[simp, grind =]
theorem tensorHomAlgebra_mul_tmul (H₁ : HomAlgebra K L) (H₂ : HomAlgebra K B)
    (x y : L) (a b : B) :
    (tensorHomAlgebra H₁ H₂).mul (x ⊗ₜ[K] a) (y ⊗ₜ[K] b) =
      (H₁.mul x y) ⊗ₜ[K] (H₂.mul a b) := rfl

/-- **Proposition 2.6**: The tensor product `(L ⊗[K] B, ∘, α ⊗ β)` of a Hom-Jacobi-Jordan
algebra `L` and a commutative Hom-associative algebra `B` is a Hom-Jacobi-Jordan algebra. -/
theorem isHomJacobiJordan_tensorHomAlgebra (H₁ : HomAlgebra K L) [IsHomJacobiJordan H₁]
    (H₂ : HomAlgebra K B) [H₂.IsCommutative] [H₂.IsHomAssociative] :
    IsHomJacobiJordan (tensorHomAlgebra H₁ H₂) where
  mul_comm u v := by
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
    | tmul x a =>
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
      | tmul y b =>
        simp only [tensorHomAlgebra_mul_tmul]
        rw [HomAlgebra.IsCommutative.mul_comm x y, HomAlgebra.IsCommutative.mul_comm a b]
  hom_jacobi u v w := by
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ ih₁ ih₂ =>
      have hlin : ∀ a b : L ⊗[K] B,
          homJacobian (tensorHomAlgebra H₁ H₂) (a + b) v w =
            homJacobian (tensorHomAlgebra H₁ H₂) a v w +
              homJacobian (tensorHomAlgebra H₁ H₂) b v w := by
        intro a b
        simp only [homJacobian_def, map_add, LinearMap.add_apply]
        abel
      rw [hlin u₁ u₂, ih₁, ih₂, add_zero]
    | tmul x a =>
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ ih₁ ih₂ =>
        have hlin : ∀ p q : L ⊗[K] B,
            homJacobian (tensorHomAlgebra H₁ H₂) (x ⊗ₜ[K] a) (p + q) w =
              homJacobian (tensorHomAlgebra H₁ H₂) (x ⊗ₜ[K] a) p w +
                homJacobian (tensorHomAlgebra H₁ H₂) (x ⊗ₜ[K] a) q w := by
          intro p q
          simp only [homJacobian_def, map_add, LinearMap.add_apply]
          abel
        rw [hlin v₁ v₂, ih₁, ih₂, add_zero]
      | tmul y b =>
        induction w using TensorProduct.inductionOn with
        | add w₁ w₂ ih₁ ih₂ =>
          have hlin : ∀ p q : L ⊗[K] B,
              homJacobian (tensorHomAlgebra H₁ H₂) (x ⊗ₜ[K] a) (y ⊗ₜ[K] b) (p + q) =
                homJacobian (tensorHomAlgebra H₁ H₂) (x ⊗ₜ[K] a) (y ⊗ₜ[K] b) p +
                  homJacobian (tensorHomAlgebra H₁ H₂) (x ⊗ₜ[K] a) (y ⊗ₜ[K] b) q := by
            intro p q
            simp only [homJacobian_def, map_add, LinearMap.add_apply]
            abel
          rw [hlin w₁ w₂, ih₁, ih₂, add_zero]
        | tmul z c =>
          simp only [homJacobian_def, tensorHomAlgebra_mul_tmul, tensorHomAlgebra_twist_tmul]
          have h1 : H₂.mul (H₂.mul b c) (H₂.twist a) = H₂.mul (H₂.mul a b) (H₂.twist c) := by
            calc H₂.mul (H₂.mul b c) (H₂.twist a)
                = H₂.mul (H₂.twist b) (H₂.mul c a) :=
                  HomAlgebra.IsHomAssociative.mul_mul_twist b c a
              _ = H₂.mul (H₂.mul c a) (H₂.twist b) :=
                  HomAlgebra.IsCommutative.mul_comm _ _
              _ = H₂.mul (H₂.twist c) (H₂.mul a b) :=
                  HomAlgebra.IsHomAssociative.mul_mul_twist c a b
              _ = H₂.mul (H₂.mul a b) (H₂.twist c) :=
                  HomAlgebra.IsCommutative.mul_comm _ _
          have h2 : H₂.mul (H₂.mul c a) (H₂.twist b) = H₂.mul (H₂.mul a b) (H₂.twist c) := by
            calc H₂.mul (H₂.mul c a) (H₂.twist b)
                = H₂.mul (H₂.twist c) (H₂.mul a b) :=
                  HomAlgebra.IsHomAssociative.mul_mul_twist c a b
              _ = H₂.mul (H₂.mul a b) (H₂.twist c) :=
                  HomAlgebra.IsCommutative.mul_comm _ _
          rw [h1, h2, ← TensorProduct.add_tmul, ← TensorProduct.add_tmul, ← homJacobian_def,
            IsHomJacobiJordan.homJacobian_eq_zero, TensorProduct.zero_tmul]

/-- The **current Hom-algebra** `(L ⊗[K] A, ∘, α ⊗ id_A)` for an ordinary non-unital commutative
associative `K`-algebra `A`. -/
noncomputable def currentHomAlgebra (H₁ : HomAlgebra K L) (A : Type*)
    [NonUnitalCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] :
    HomAlgebra K (L ⊗[K] A) :=
  tensorHomAlgebra H₁ (HomAlgebra.ofNonUnitalAlg K A)

/-- **Proposition 2.7**: The current Hom-algebra `(L ⊗[K] A, ∘, α ⊗ id_A)` of a Hom-Jacobi-Jordan
algebra `L` and a commutative associative algebra `A` is a Hom-Jacobi-Jordan algebra. -/
theorem isHomJacobiJordan_currentHomAlgebra (H₁ : HomAlgebra K L) [IsHomJacobiJordan H₁]
    (A : Type*) [NonUnitalCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] :
    IsHomJacobiJordan (currentHomAlgebra H₁ A) :=
  isHomJacobiJordan_tensorHomAlgebra H₁ (HomAlgebra.ofNonUnitalAlg K A)

end TensorProduct

/-! ### Definition 2.8 & Proposition 2.9: Hom-Ideals and Hom-Annihilator -/

section HomIdeals

variable {K : Type*} [Field K]
variable {A : Type*} [AddCommGroup A] [Module K A]

/-- A vector subspace `B ≤ A` is a **Hom-ideal** of a Hom-Jacobi-Jordan algebra `H = (A, *, α)`
if `B` is invariant under `α` and closed under multiplication by elements of `A`. -/
structure IsHomIdeal (H : HomAlgebra K A) (B : Submodule K A) : Prop where
  /-- Invariance under the twisting map: `α(b) ∈ B` for `b ∈ B`. -/
  twist_mem : ∀ {b : A}, b ∈ B → H.twist b ∈ B
  /-- Ideal absorption: `a * b ∈ B` for `a ∈ A, b ∈ B`. -/
  mul_mem_right : ∀ (a : A) {b : A}, b ∈ B → H.mul a b ∈ B

/-- The **Hom-annihilator** `HAnn(A) = {b ∈ A | α(b) = b ∧ ∀ a ∈ A, a * b = 0}` of a
Hom-Jacobi-Jordan algebra `H = (A, *, α)`. -/
def homAnn (H : HomAlgebra K A) : Submodule K A where
  carrier := {b : A | H.twist b = b ∧ ∀ a : A, H.mul a b = 0}
  add_mem' {b₁ b₂} hb₁ hb₂ :=
    ⟨by simp [hb₁.1, hb₂.1], fun a ↦ by simp [hb₁.2 a, hb₂.2 a]⟩
  zero_mem' := ⟨by simp, fun a ↦ by simp⟩
  smul_mem' r {b} hb :=
    ⟨by simp [hb.1], fun a ↦ by simp [hb.2 a]⟩

/-- Membership characterization for `homAnn H`. -/
@[simp, grind =]
theorem mem_homAnn_iff (H : HomAlgebra K A) (b : A) :
    b ∈ homAnn H ↔ H.twist b = b ∧ ∀ a : A, H.mul a b = 0 := Iff.rfl

/-- **Proposition 2.9**: `homAnn H` is a Hom-ideal of `H`. -/
theorem isHomIdeal_homAnn (H : HomAlgebra K A) : IsHomIdeal H (homAnn H) where
  twist_mem {b} hb := by
    rw [mem_homAnn_iff] at hb ⊢
    exact ⟨by rw [hb.1, hb.1], fun a ↦ by rw [hb.1]; exact hb.2 a⟩
  mul_mem_right a {b} hb := by
    rw [mem_homAnn_iff] at hb ⊢
    rw [hb.2 a]
    exact ⟨by simp, fun x ↦ by simp⟩

end HomIdeals

/-! ### Definition 2.10 – Proposition 2.14: Representations of Hom-Jacobi-Jordan Algebras -/

section Representations

variable {K : Type*} [Field K]
variable {A : Type*} [AddCommGroup A] [Module K A]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {V₁ : Type*} [AddCommGroup V₁] [Module K V₁]
variable {V₂ : Type*} [AddCommGroup V₂] [Module K V₂]

/-- A left structure map `ρ : HomAlgebra.LeftAction H M` on a Hom-module `M = (V, φ)` is a
**representation** of a Hom-Jacobi-Jordan algebra `H = (A, *, α)` if
`ρ(x * y)(φ(v)) = -ρ(α(x))(ρ(y)(v)) - ρ(α(y))(ρ(x)(v))` for all `x, y ∈ A` and `v ∈ V`
(compatibility `φ(ρ(x)(v)) = ρ(α(x))(φ(v))` is built into `HomAlgebra.LeftAction`). -/
class IsHomJacobiJordanRep (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) : Prop where
  /-- Representation identity `ρ(x * y)(φ(v)) = -ρ(α(x))(ρ(y)(v)) - ρ(α(y))(ρ(x)(v))`. -/
  mul_twist_apply : ∀ (x y : A) (v : V),
    ρ.act (H.mul x y) (M.twist v) =
      -ρ.act (H.twist x) (ρ.act y v) - ρ.act (H.twist y) (ρ.act x v)

/-- Characterization of `IsHomJacobiJordanRep`. -/
@[simp, grind =]
theorem isHomJacobiJordanRep_iff (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) :
    IsHomJacobiJordanRep H M ρ ↔
      ∀ (x y : A) (v : V),
        ρ.act (H.mul x y) (M.twist v) =
          -ρ.act (H.twist x) (ρ.act y v) - ρ.act (H.twist y) (ρ.act x v) :=
  ⟨fun h ↦ h.mul_twist_apply, fun h ↦ ⟨h⟩⟩

/-- **Remark 2.11**: When `α = id_A` and `φ = id_V`, a representation of `(A, *, id)` reduces to an
ordinary representation of the Jacobi-Jordan algebra `(A, *)`. -/
theorem isHomJacobiJordanRep_of_twist_eq_id {H : HomAlgebra K A} {M : HomModule K V}
    (ρ : HomAlgebra.LeftAction H M) (hα : H.twist = LinearMap.id)
    (hφ : M.twist = LinearMap.id) :
    IsHomJacobiJordanRep H M ρ ↔
      ∀ (x y : A) (v : V), ρ.act (H.mul x y) v = -ρ.act x (ρ.act y v) - ρ.act y (ρ.act x v) := by
  simp [isHomJacobiJordanRep_iff, hα, hφ]

/-- **Remark 2.11 / Example 2.12 (Adjoint representation)**: every Hom-Jacobi-Jordan algebra `H`
acts on itself via `ad(x)(y) = x * y`. -/
def adjointRep (H : HomAlgebra K A) : HomAlgebra.LeftAction H H.toHomModule where
  act := H.mul
  map_twist' x y := H.map_mul x y

/-- Evaluation of `adjointRep`. -/
@[simp, grind =]
theorem adjointRep_apply (H : HomAlgebra K A) (x y : A) :
    (adjointRep H).act x y = H.mul x y := rfl

/-- The adjoint action `adjointRep H` is a representation of a Hom-Jacobi-Jordan algebra `H`. -/
instance instIsHomJacobiJordanRepAdjoint (H : HomAlgebra K A) [IsHomJacobiJordan H] :
    IsHomJacobiJordanRep H H.toHomModule (adjointRep H) where
  mul_twist_apply x y z := by
    have hj := IsHomJacobiJordan.homJacobian_eq_zero (H := H) x y z
    rw [homJacobian_def, add_assoc] at hj
    have h1 : H.mul (H.mul x y) (H.twist z) =
        -(H.mul (H.mul y z) (H.twist x) + H.mul (H.mul z x) (H.twist y)) :=
      eq_neg_of_add_eq_zero_left hj
    rw [adjointRep_apply, adjointRep_apply, adjointRep_apply, adjointRep_apply, adjointRep_apply,
      h1, HomAlgebra.IsCommutative.mul_comm (H.mul y z) (H.twist x),
      HomAlgebra.IsCommutative.mul_comm y z,
      HomAlgebra.IsCommutative.mul_comm (H.mul z x) (H.twist y),
      HomAlgebra.IsCommutative.mul_comm z x]
    abel

/-- The Hom-module structure `(B, α|_B)` induced on a Hom-ideal `B ≤ A`. -/
def homIdealHomModule {H : HomAlgebra K A} {B : Submodule K A} (hB : IsHomIdeal H B) :
    HomModule K B where
  twist :=
    { toFun := fun b ↦ ⟨H.twist b.1, hB.twist_mem b.2⟩
      map_add' := fun b₁ b₂ ↦ by ext; simp
      map_smul' := fun r b ↦ by ext; simp }

/-- Evaluation of `homIdealHomModule`. -/
@[simp, grind =]
theorem homIdealHomModule_twist_coe {H : HomAlgebra K A} {B : Submodule K A}
    (hB : IsHomIdeal H B) (b : B) :
    ((homIdealHomModule hB).twist b : A) = H.twist b.1 := rfl

/-- **Example 2.12**: every Hom-ideal `(B, α)` of `H` carries a canonical representation
`ρ(a)(b) = a * b`. -/
def homIdealRep {H : HomAlgebra K A} {B : Submodule K A} (hB : IsHomIdeal H B) :
    HomAlgebra.LeftAction H (homIdealHomModule hB) where
  act :=
    { toFun := fun a ↦
        { toFun := fun b ↦ ⟨H.mul a b.1, hB.mul_mem_right a b.2⟩
          map_add' := fun b₁ b₂ ↦ by ext; simp
          map_smul' := fun r b ↦ by ext; simp }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ by ext; simp
      map_smul' := fun r a ↦ LinearMap.ext fun b ↦ by ext; simp }
  map_twist' a b := by
    ext
    simp [H.map_mul]

/-- Evaluation of `homIdealRep`. -/
@[simp, grind =]
theorem homIdealRep_apply_coe {H : HomAlgebra K A} {B : Submodule K A}
    (hB : IsHomIdeal H B) (a : A) (b : B) :
    ((homIdealRep hB).act a b : A) = H.mul a b.1 := rfl

/-- **Example 2.12**: `homIdealRep hB` is a representation of a Hom-Jacobi-Jordan algebra `H`. -/
instance instIsHomJacobiJordanRepHomIdeal {H : HomAlgebra K A} [IsHomJacobiJordan H]
    {B : Submodule K A} (hB : IsHomIdeal H B) :
    IsHomJacobiJordanRep H (homIdealHomModule hB) (homIdealRep hB) where
  mul_twist_apply x y b := by
    ext
    simpa [homIdealRep_apply_coe, homIdealHomModule_twist_coe, adjointRep_apply] using
      (instIsHomJacobiJordanRepAdjoint H).mul_twist_apply x y b.1

/-- The **trivial representation** on a Hom-module `M = (V, φ)` with zero action `ρ = 0`. -/
def trivialRep (H : HomAlgebra K A) (M : HomModule K V) : HomAlgebra.LeftAction H M where
  act := 0
  map_twist' _ _ := by simp

/-- Evaluation of `trivialRep`. -/
@[simp, grind =]
theorem trivialRep_apply (H : HomAlgebra K A) (M : HomModule K V) (x : A) (v : V) :
    (trivialRep H M).act x v = 0 := rfl

/-- `trivialRep H M` is always a representation of `H`. -/
instance instIsHomJacobiJordanRepTrivial (H : HomAlgebra K A) (M : HomModule K V) :
    IsHomJacobiJordanRep H M (trivialRep H M) where
  mul_twist_apply _ _ _ := by simp

/-- **Proposition 2.13 (Direct sum of representations)**: given representations `(V₁, ρ₁, φ₁)` and
`(V₂, ρ₂, φ₂)` of `H`, `(V₁ × V₂, ρ₁ ⊕ ρ₂, φ₁ × φ₂)` is a representation of `H`. -/
def prodRep {H : HomAlgebra K A} {M₁ : HomModule K V₁} {M₂ : HomModule K V₂}
    (ρ₁ : HomAlgebra.LeftAction H M₁) (ρ₂ : HomAlgebra.LeftAction H M₂) :
    HomAlgebra.LeftAction H (M₁.prod M₂) where
  act :=
    { toFun := fun x ↦
        { toFun := fun v ↦ (ρ₁.act x v.1, ρ₂.act x v.2)
          map_add' := fun u v ↦ by ext <;> simp
          map_smul' := fun r v ↦ by ext <;> simp }
      map_add' := fun x y ↦ LinearMap.ext fun v ↦ by ext <;> simp
      map_smul' := fun r x ↦ LinearMap.ext fun v ↦ by ext <;> simp }
  map_twist' x v := by
    ext <;> simp

/-- Evaluation of `prodRep`. -/
@[simp, grind =]
theorem prodRep_apply {H : HomAlgebra K A} {M₁ : HomModule K V₁} {M₂ : HomModule K V₂}
    (ρ₁ : HomAlgebra.LeftAction H M₁) (ρ₂ : HomAlgebra.LeftAction H M₂)
    (x : A) (v : V₁ × V₂) :
    (prodRep ρ₁ ρ₂).act x v = (ρ₁.act x v.1, ρ₂.act x v.2) := rfl

/-- **Proposition 2.13**: `prodRep ρ₁ ρ₂` is a representation of `H`. -/
instance instIsHomJacobiJordanRepProd {H : HomAlgebra K A}
    {M₁ : HomModule K V₁} {M₂ : HomModule K V₂}
    (ρ₁ : HomAlgebra.LeftAction H M₁) (ρ₂ : HomAlgebra.LeftAction H M₂)
    [IsHomJacobiJordanRep H M₁ ρ₁] [IsHomJacobiJordanRep H M₂ ρ₂] :
    IsHomJacobiJordanRep H (M₁.prod M₂) (prodRep ρ₁ ρ₂) where
  mul_twist_apply x y v := by
    ext <;> simp [IsHomJacobiJordanRep.mul_twist_apply]

variable (A) in
/-- **Proposition 2.14 (Operator-space extension)**: given a representation `(V, ρ, φ)`, the
space `V × (A →ₗ[K] V)` becomes a Hom-module with twist `(u, f) ↦ (φ u, φ ∘ₗ f)` and carries
a representation `homExtRep` acting by `x • (u, f) = (ρ(x) u, ρ(x) ∘ₗ f)`. -/
def homExtHomModule (M : HomModule K V) : HomModule K (V × (A →ₗ[K] V)) where
  twist :=
    { toFun := fun p ↦ (M.twist p.1, M.twist.comp p.2)
      map_add' := fun p q ↦ by ext <;> simp [LinearMap.comp_add]
      map_smul' := fun r p ↦ by ext <;> simp [LinearMap.comp_smul] }

/-- Evaluation of `homExtHomModule`. -/
@[simp, grind =]
theorem homExtHomModule_twist (M : HomModule K V) (p : V × (A →ₗ[K] V)) :
    (homExtHomModule A M).twist p = (M.twist p.1, M.twist.comp p.2) := rfl

/-- The action of `H` on `V × (A →ₗ[K] V)` in Proposition 2.14. -/
def homExtRep {H : HomAlgebra K A} {M : HomModule K V}
    (ρ : HomAlgebra.LeftAction H M) :
    HomAlgebra.LeftAction H (homExtHomModule A M) where
  act :=
    { toFun := fun x ↦
        { toFun := fun p ↦ (ρ.act x p.1, (ρ.act x).comp p.2)
          map_add' := fun p q ↦ by ext <;> simp [LinearMap.comp_add]
          map_smul' := fun r p ↦ by ext <;> simp [LinearMap.comp_smul] }
      map_add' := fun x y ↦ LinearMap.ext fun p ↦ by ext <;> simp [LinearMap.add_comp]
      map_smul' := fun r x ↦ LinearMap.ext fun p ↦ by ext <;> simp [LinearMap.smul_comp] }
  map_twist' x p := by
    refine Prod.ext ?_ ?_
    · simp
    · ext a
      simp

/-- Evaluation of `homExtRep`. -/
@[simp, grind =]
theorem homExtRep_apply {H : HomAlgebra K A} {M : HomModule K V}
    (ρ : HomAlgebra.LeftAction H M) (x : A) (p : V × (A →ₗ[K] V)) :
    (homExtRep ρ).act x p = (ρ.act x p.1, (ρ.act x).comp p.2) := rfl

/-- **Proposition 2.14**: `homExtRep ρ` is a representation of `H` on `V × (A →ₗ[K] V)`. -/
instance instIsHomJacobiJordanRepHomExt {H : HomAlgebra K A} {M : HomModule K V}
    (ρ : HomAlgebra.LeftAction H M) [IsHomJacobiJordanRep H M ρ] :
    IsHomJacobiJordanRep H (homExtHomModule A M) (homExtRep ρ) where
  mul_twist_apply x y p := by
    refine Prod.ext ?_ ?_
    · simp [IsHomJacobiJordanRep.mul_twist_apply]
    · ext a
      simp [IsHomJacobiJordanRep.mul_twist_apply]

/-- One-dimensional extension `V × K` (`V + K • D`) of a representation `(V, ρ, φ)` along a map
`D : A →ₗ[K] V` whose images under `φ ∘ₗ -` and `ρ(x) ∘ₗ -` lie in `K • D` (Proposition 2.14). -/
def linExtHomModule (M : HomModule K V) (cφ : K) : HomModule K (V × K) where
  twist :=
    { toFun := fun p ↦ (M.twist p.1, cφ * p.2)
      map_add' := fun p q ↦ by ext <;> simp [mul_add]
      map_smul' := fun r p ↦ by ext <;> simp [mul_left_comm] }

/-- Action of `H` on `V × K` when `ρ(x) ∘ₗ D = cρ(x) • D` with `cρ : A →ₗ[K] K`. -/
def linExtRep {H : HomAlgebra K A} {M : HomModule K V}
    (ρ : HomAlgebra.LeftAction H M) (cφ : K) (cρ : A →ₗ[K] K)
    (hcomm : ∀ x : A, cφ * cρ x = cρ (H.twist x) * cφ) :
    HomAlgebra.LeftAction H (linExtHomModule M cφ) where
  act :=
    { toFun := fun x ↦
        { toFun := fun p ↦ (ρ.act x p.1, cρ x * p.2)
          map_add' := fun p q ↦ by ext <;> simp [mul_add]
          map_smul' := fun r p ↦ by ext <;> simp [mul_left_comm] }
      map_add' := fun x y ↦ LinearMap.ext fun p ↦ by ext <;> simp [add_mul]
      map_smul' := fun r x ↦ LinearMap.ext fun p ↦ by ext <;> simp [mul_assoc] }
  map_twist' x p := by
    ext
    · simp [linExtHomModule]
    · simp only [linExtHomModule, LinearMap.coe_mk, AddHom.coe_mk]
      calc cφ * (cρ x * p.2) = (cφ * cρ x) * p.2 := by ring
        _ = (cρ (H.twist x) * cφ) * p.2 := by rw [hcomm x]
        _ = cρ (H.twist x) * (cφ * p.2) := by ring

/-- **Proposition 2.14 (1D invariant subspace form)**: `linExtRep` is a representation of `H`
whenever `cρ(x * y) * cφ = -cρ(α(x)) * cρ(y) - cρ(α(y)) * cρ(x)`. -/
theorem isHomJacobiJordanRep_linExtRep {H : HomAlgebra K A} {M : HomModule K V}
    (ρ : HomAlgebra.LeftAction H M) [IsHomJacobiJordanRep H M ρ]
    (cφ : K) (cρ : A →ₗ[K] K)
    (hcomm : ∀ x : A, cφ * cρ x = cρ (H.twist x) * cφ)
    (hmul : ∀ x y : A, cρ (H.mul x y) * cφ = -cρ (H.twist x) * cρ y - cρ (H.twist y) * cρ x) :
    IsHomJacobiJordanRep H (linExtHomModule M cφ) (linExtRep ρ cφ cρ hcomm) where
  mul_twist_apply x y p := by
    ext
    · simp [linExtHomModule, linExtRep, IsHomJacobiJordanRep.mul_twist_apply]
    · simp only [linExtHomModule, linExtRep, LinearMap.coe_mk, AddHom.coe_mk]
      calc cρ (H.mul x y) * (cφ * p.2) = (cρ (H.mul x y) * cφ) * p.2 := by ring
        _ = (-cρ (H.twist x) * cρ y - cρ (H.twist y) * cρ x) * p.2 := by rw [hmul x y]
        _ = -(cρ (H.twist x) * (cρ y * p.2)) - cρ (H.twist y) * (cρ x * p.2) := by ring

end Representations

end Papers.arxiv_2308_04203
