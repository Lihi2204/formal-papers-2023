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

public import Papers.arxiv_2308_04203.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Lie.Basic

/-!
# Derivations and Anti-Derivations of Hom-Jacobi-Jordan Algebras

Formalization of Section 3 of Jules Anithéou, Sylvain Attan, and Kinvi Kangni,
*Deformations of relative Rota-Baxter operators on Hom-Jacobi-Jordan algebras* (`arXiv:2308.04203`):
`α^k`-derivations and `α^k`-antiderivations (for nonnegative and, in the regular case, integer
exponents), inner `α^(k+1)`-antiderivations, graded commutator brackets and the graded Lie
algebra of derivations, one-dimensional derivation extensions, anticommutator criteria (with
correction of the missing factor of `2` in Proposition 3.5), and representation-valued
`α^k`-(anti)derivations.

## Main declarations

- `Papers.arxiv_2308_04203.IsAlphaPowDerivation`,
  `Papers.arxiv_2308_04203.IsAlphaZPowDerivation`,
  `Papers.arxiv_2308_04203.derSubmodule`: `α^k`-derivations and their `K`-submodules.
- `Papers.arxiv_2308_04203.IsAlphaPowAntiDerivation`,
  `Papers.arxiv_2308_04203.IsAlphaZPowAntiDerivation`,
  `Papers.arxiv_2308_04203.antiDerSubmodule`: `α^k`-antiderivations and their `K`-submodules.
- `Papers.arxiv_2308_04203.innerAntiDerivation`,
  `Papers.arxiv_2308_04203.isAlphaPowAntiDerivation_innerAntiDerivation`,
  `Papers.arxiv_2308_04203.innerAntiDerSubmodule`: inner `α^(k+1)`-antiderivations associated to
  `α`-fixed elements.
- `Papers.arxiv_2308_04203.bracketMap`, `Papers.arxiv_2308_04203.GradedDerivation`: graded
  commutator relations and the graded Lie algebra `⊕_{k ≥ 0} Der_{α^k}(A)`.
- `Papers.arxiv_2308_04203.derExtHomAlgebra`,
  `Papers.arxiv_2308_04203.isHomJacobiJordan_derExtHomAlgebra_iff`: one-dimensional extension
  `(A × K, ⋄, α̃)` along a twisting-commuting linear map.
- `Papers.arxiv_2308_04203.antiBracketMap`, `Papers.arxiv_2308_04203.prop35Counterexample`,
  `Papers.arxiv_2308_04203.isAlphaPowAntiDerivation_antiBracket_iff`,
  `Papers.arxiv_2308_04203.isAlphaPowDerivation_antiBracket_iff`: anticommutator criteria and
  counterexample to the unscaled right-hand side of Proposition 3.5.
- `Papers.arxiv_2308_04203.IsRepAlphaPowDerivation`,
  `Papers.arxiv_2308_04203.IsRepAlphaPowAntiDerivation`,
  `Papers.arxiv_2308_04203.innerRepAntiDerivation`,
  `Papers.arxiv_2308_04203.GradedRepDerivation`: representation-valued `α^k`-(anti)derivations.
-/

@[expose] public section

namespace Papers.arxiv_2308_04203

section Derivations

variable {K : Type*} [Field K]
variable {A : Type*} [AddCommGroup A] [Module K A]

/-! ### `α^k`-Derivations and `α^k`-Anti-Derivations -/

/-- A `K`-linear endomorphism `D : A →ₗ[K] A` of a multiplicative Hom-algebra `H = (A, *, α)` is
an **`α^k`-derivation** (`k : ℕ`) if `D ∘ α = α ∘ D` and
`D(u * v) = D(u) * α^k(v) + α^k(u) * D(v)` for all `u, v ∈ A`. -/
structure IsAlphaPowDerivation (H : HomAlgebra K A) (k : ℕ) (D : A →ₗ[K] A) : Prop where
  /-- Commutation with the twisting map: `D ∘ α = α ∘ D`. -/
  comp_twist : D.comp H.twist = H.twist.comp D
  /-- Twisted Leibniz rule: `D(u * v) = D(u) * α^k(v) + α^k(u) * D(v)`. -/
  map_mul : ∀ u v : A,
    D (H.mul u v) = H.mul (D u) (H.twistPow k v) + H.mul (H.twistPow k u) (D v)

/-- Characterization of `IsAlphaPowDerivation`. -/
theorem isAlphaPowDerivation_iff (H : HomAlgebra K A) (k : ℕ) (D : A →ₗ[K] A) :
    IsAlphaPowDerivation H k D ↔
      D.comp H.twist = H.twist.comp D ∧
      ∀ u v : A,
        D (H.mul u v) = H.mul (D u) (H.twistPow k v) + H.mul (H.twistPow k u) (D v) :=
  ⟨fun h ↦ ⟨h.comp_twist, h.map_mul⟩, fun ⟨hc, hm⟩ ↦ ⟨hc, hm⟩⟩

/-- Pointwise commutation of an `α^k`-derivation with `H.twist`. -/
theorem IsAlphaPowDerivation.map_twist {H : HomAlgebra K A} {k : ℕ} {D : A →ₗ[K] A}
    (hD : IsAlphaPowDerivation H k D) (u : A) :
    D (H.twist u) = H.twist (D u) :=
  DFunLike.congr_fun hD.comp_twist u

/-- Pointwise commutation of an `α^k`-derivation with iterates `H.twistPow n`. -/
theorem IsAlphaPowDerivation.map_twistPow {H : HomAlgebra K A} {k : ℕ} {D : A →ₗ[K] A}
    (hD : IsAlphaPowDerivation H k D) (n : ℕ) (u : A) :
    D (H.twistPow n u) = H.twistPow n (D u) := by
  induction n with
  | zero => simp
  | succ m ih => simp [ih, hD.map_twist]

/-- An **`α^k`-derivation** for an integer exponent `k : ℤ` on a regular Hom-algebra `H`. -/
structure IsAlphaZPowDerivation (H : HomAlgebra K A) [IsRegular H] (k : ℤ)
    (D : A →ₗ[K] A) : Prop where
  /-- Commutation with the twisting map: `D ∘ α = α ∘ D`. -/
  comp_twist : D.comp H.twist = H.twist.comp D
  /-- Twisted Leibniz rule with integer power `α^k`:
  `D(u * v) = D(u) * α^k(v) + α^k(u) * D(v)`. -/
  map_mul : ∀ u v : A,
    D (H.mul u v) =
      H.mul (D u) (IsRegular.twistZPow H k v) + H.mul (IsRegular.twistZPow H k u) (D v)

/-- Characterization of `IsAlphaZPowDerivation`. -/
theorem isAlphaZPowDerivation_iff (H : HomAlgebra K A) [IsRegular H] (k : ℤ)
    (D : A →ₗ[K] A) :
    IsAlphaZPowDerivation H k D ↔
      D.comp H.twist = H.twist.comp D ∧
      ∀ u v : A,
        D (H.mul u v) =
          H.mul (D u) (IsRegular.twistZPow H k v) + H.mul (IsRegular.twistZPow H k u) (D v) :=
  ⟨fun h ↦ ⟨h.comp_twist, h.map_mul⟩, fun ⟨hc, hm⟩ ↦ ⟨hc, hm⟩⟩

/-- For a nonnegative integer `k : ℕ` on a regular Hom-algebra, `IsAlphaZPowDerivation H k D`
coincides with `IsAlphaPowDerivation H k D`. -/
theorem isAlphaZPowDerivation_natCast_iff (H : HomAlgebra K A) [IsRegular H] (k : ℕ)
    (D : A →ₗ[K] A) :
    IsAlphaZPowDerivation H (k : ℤ) D ↔ IsAlphaPowDerivation H k D := by
  simp [isAlphaZPowDerivation_iff, isAlphaPowDerivation_iff]

/-- The `K`-submodule `Der_{α^k}(A)` of `α^k`-derivations of `H`. -/
def derSubmodule (H : HomAlgebra K A) (k : ℕ) : Submodule K (A →ₗ[K] A) where
  carrier := {D : A →ₗ[K] A | IsAlphaPowDerivation H k D}
  zero_mem' := ⟨by ext; simp, fun u v ↦ by simp⟩
  add_mem' {D₁ D₂} h₁ h₂ :=
    { comp_twist := by
        ext u
        simp [h₁.map_twist, h₂.map_twist]
      map_mul := fun u v ↦ by
        simp only [LinearMap.add_apply, h₁.map_mul, h₂.map_mul, map_add]
        abel }
  smul_mem' r {D} h :=
    { comp_twist := by
        ext u
        simp [h.map_twist]
      map_mul := fun u v ↦ by
        simp only [LinearMap.smul_apply, h.map_mul, map_smul, smul_add] }

/-- Membership characterization for `derSubmodule H k`. -/
@[simp, grind =]
theorem mem_derSubmodule_iff (H : HomAlgebra K A) (k : ℕ) (D : A →ₗ[K] A) :
    D ∈ derSubmodule H k ↔ IsAlphaPowDerivation H k D := Iff.rfl

/-- A `K`-linear endomorphism `D : A →ₗ[K] A` of a multiplicative Hom-algebra `H = (A, *, α)` is
an **`α^k`-antiderivation** (`k : ℕ`) if `D ∘ α = α ∘ D` and
`D(u * v) = -D(u) * α^k(v) - α^k(u) * D(v)` for all `u, v ∈ A`. -/
structure IsAlphaPowAntiDerivation (H : HomAlgebra K A) (k : ℕ) (D : A →ₗ[K] A) : Prop where
  /-- Commutation with the twisting map: `D ∘ α = α ∘ D`. -/
  comp_twist : D.comp H.twist = H.twist.comp D
  /-- Twisted anti-Leibniz rule: `D(u * v) = -D(u) * α^k(v) - α^k(u) * D(v)`. -/
  map_mul : ∀ u v : A,
    D (H.mul u v) = -H.mul (D u) (H.twistPow k v) - H.mul (H.twistPow k u) (D v)

/-- Characterization of `IsAlphaPowAntiDerivation`. -/
theorem isAlphaPowAntiDerivation_iff (H : HomAlgebra K A) (k : ℕ) (D : A →ₗ[K] A) :
    IsAlphaPowAntiDerivation H k D ↔
      D.comp H.twist = H.twist.comp D ∧
      ∀ u v : A,
        D (H.mul u v) = -H.mul (D u) (H.twistPow k v) - H.mul (H.twistPow k u) (D v) :=
  ⟨fun h ↦ ⟨h.comp_twist, h.map_mul⟩, fun ⟨hc, hm⟩ ↦ ⟨hc, hm⟩⟩

/-- Pointwise commutation of an `α^k`-antiderivation with `H.twist`. -/
theorem IsAlphaPowAntiDerivation.map_twist {H : HomAlgebra K A} {k : ℕ} {D : A →ₗ[K] A}
    (hD : IsAlphaPowAntiDerivation H k D) (u : A) :
    D (H.twist u) = H.twist (D u) :=
  DFunLike.congr_fun hD.comp_twist u

/-- Pointwise commutation of an `α^k`-antiderivation with iterates `H.twistPow n`. -/
theorem IsAlphaPowAntiDerivation.map_twistPow {H : HomAlgebra K A} {k : ℕ} {D : A →ₗ[K] A}
    (hD : IsAlphaPowAntiDerivation H k D) (n : ℕ) (u : A) :
    D (H.twistPow n u) = H.twistPow n (D u) := by
  induction n with
  | zero => simp
  | succ m ih => simp [ih, hD.map_twist]

/-- An **`α^k`-antiderivation** for an integer exponent `k : ℤ` on a regular Hom-algebra `H`. -/
structure IsAlphaZPowAntiDerivation (H : HomAlgebra K A) [IsRegular H] (k : ℤ)
    (D : A →ₗ[K] A) : Prop where
  /-- Commutation with the twisting map: `D ∘ α = α ∘ D`. -/
  comp_twist : D.comp H.twist = H.twist.comp D
  /-- Twisted anti-Leibniz rule with integer power `α^k`:
  `D(u * v) = -D(u) * α^k(v) - α^k(u) * D(v)`. -/
  map_mul : ∀ u v : A,
    D (H.mul u v) =
      -H.mul (D u) (IsRegular.twistZPow H k v) - H.mul (IsRegular.twistZPow H k u) (D v)

/-- Characterization of `IsAlphaZPowAntiDerivation`. -/
theorem isAlphaZPowAntiDerivation_iff (H : HomAlgebra K A) [IsRegular H] (k : ℤ)
    (D : A →ₗ[K] A) :
    IsAlphaZPowAntiDerivation H k D ↔
      D.comp H.twist = H.twist.comp D ∧
      ∀ u v : A,
        D (H.mul u v) =
          -H.mul (D u) (IsRegular.twistZPow H k v) - H.mul (IsRegular.twistZPow H k u) (D v) :=
  ⟨fun h ↦ ⟨h.comp_twist, h.map_mul⟩, fun ⟨hc, hm⟩ ↦ ⟨hc, hm⟩⟩

/-- For a nonnegative integer `k : ℕ` on a regular Hom-algebra, `IsAlphaZPowAntiDerivation H k D`
coincides with `IsAlphaPowAntiDerivation H k D`. -/
theorem isAlphaZPowAntiDerivation_natCast_iff (H : HomAlgebra K A) [IsRegular H] (k : ℕ)
    (D : A →ₗ[K] A) :
    IsAlphaZPowAntiDerivation H (k : ℤ) D ↔ IsAlphaPowAntiDerivation H k D := by
  simp [isAlphaZPowAntiDerivation_iff, isAlphaPowAntiDerivation_iff]

/-- The `K`-submodule `ADer_{α^k}(A)` of `α^k`-antiderivations of `H`. -/
def antiDerSubmodule (H : HomAlgebra K A) (k : ℕ) : Submodule K (A →ₗ[K] A) where
  carrier := {D : A →ₗ[K] A | IsAlphaPowAntiDerivation H k D}
  zero_mem' := ⟨by ext; simp, fun u v ↦ by simp⟩
  add_mem' {D₁ D₂} h₁ h₂ :=
    { comp_twist := by
        ext u
        simp [h₁.map_twist, h₂.map_twist]
      map_mul := fun u v ↦ by
        simp only [LinearMap.add_apply, h₁.map_mul, h₂.map_mul, map_add]
        abel }
  smul_mem' r {D} h :=
    { comp_twist := by
        ext u
        simp [h.map_twist]
      map_mul := fun u v ↦ by
        simp only [LinearMap.smul_apply, h.map_mul, map_smul]
        module }

/-- Membership characterization for `antiDerSubmodule H k`. -/
@[simp, grind =]
theorem mem_antiDerSubmodule_iff (H : HomAlgebra K A) (k : ℕ) (D : A →ₗ[K] A) :
    D ∈ antiDerSubmodule H k ↔ IsAlphaPowAntiDerivation H k D := Iff.rfl

/-! ### Inner `α^(k+1)`-Anti-Derivations -/

/-- The inner `α^(k+1)`-antiderivation candidate `v ↦ u * α^k(v)` associated to `u ∈ A`. -/
def innerAntiDerivation (H : HomAlgebra K A) (k : ℕ) (u : A) : A →ₗ[K] A where
  toFun v := H.mul u (H.twistPow k v)
  map_add' v₁ v₂ := by simp
  map_smul' r v := by simp

/-- Evaluation of `innerAntiDerivation`. -/
@[simp, grind =]
theorem innerAntiDerivation_apply (H : HomAlgebra K A) (k : ℕ) (u v : A) :
    innerAntiDerivation H k u v = H.mul u (H.twistPow k v) := rfl

/-- When `H` is Hom-Jacobi-Jordan and `α(u) = u`, `innerAntiDerivation H k u` is an
`α^(k+1)`-antiderivation of `H`. -/
theorem isAlphaPowAntiDerivation_innerAntiDerivation {H : HomAlgebra K A} [IsHomJacobiJordan H]
    (k : ℕ) {u : A} (hu : H.twist u = u) :
    IsAlphaPowAntiDerivation H (k + 1) (innerAntiDerivation H k u) where
  comp_twist := by
    ext v
    simp only [LinearMap.comp_apply, innerAntiDerivation_apply, H.map_mul, hu]
    rw [← H.twistPow_succ_apply', H.twistPow_succ_apply]
  map_mul v w := by
    have hj := IsHomJacobiJordan.homJacobian_eq_zero (H := H)
      (H.twistPow k v) (H.twistPow k w) u
    rw [homJacobian_def, add_assoc] at hj
    have h1 : H.mul (H.mul (H.twistPow k v) (H.twistPow k w)) (H.twist u) =
        -(H.mul (H.mul (H.twistPow k w) u) (H.twist (H.twistPow k v)) +
          H.mul (H.mul u (H.twistPow k v)) (H.twist (H.twistPow k w))) :=
      eq_neg_of_add_eq_zero_left hj
    simp only [innerAntiDerivation_apply, H.map_twistPow_mul, H.twistPow_succ_apply]
    conv_lhs => rw [← hu]
    rw [HomAlgebra.IsCommutative.mul_comm (H.twist u), h1,
      HomAlgebra.IsCommutative.mul_comm (H.twistPow k w) u,
      HomAlgebra.IsCommutative.mul_comm (H.mul u (H.twistPow k w)) (H.twist (H.twistPow k v))]
    abel_nf

/-- `K`-linear map sending an `α`-fixed element `u` to `innerAntiDerivation H k u`. -/
def innerAntiDerivationHom (H : HomAlgebra K A) (k : ℕ) :
    LinearMap.eqLocus H.twist LinearMap.id →ₗ[K] (A →ₗ[K] A) where
  toFun u := innerAntiDerivation H k u.1
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by simp
  map_smul' r u := LinearMap.ext fun v ↦ by simp

/-- The `K`-submodule of inner `α^(k+1)`-antiderivations `{v ↦ u * α^k(v) | α(u) = u}`. -/
def innerAntiDerSubmodule (H : HomAlgebra K A) (k : ℕ) : Submodule K (A →ₗ[K] A) :=
  LinearMap.range (innerAntiDerivationHom H k)

/-- Membership characterization for `innerAntiDerSubmodule H k`. -/
theorem mem_innerAntiDerSubmodule_iff (H : HomAlgebra K A) (k : ℕ) (D : A →ₗ[K] A) :
    D ∈ innerAntiDerSubmodule H k ↔ ∃ u : A, H.twist u = u ∧ innerAntiDerivation H k u = D := by
  simp only [innerAntiDerSubmodule, LinearMap.mem_range, innerAntiDerivationHom,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mem_eqLocus, LinearMap.id_coe, id_eq,
    Subtype.exists, exists_prop]

/-- Every inner `α^(k+1)`-antiderivation of a Hom-Jacobi-Jordan algebra lies in
`ADer_{α^(k+1)}(A)`. -/
theorem innerAntiDerSubmodule_le_antiDerSubmodule {H : HomAlgebra K A} [IsHomJacobiJordan H]
    (k : ℕ) :
    innerAntiDerSubmodule H k ≤ antiDerSubmodule H (k + 1) := by
  rintro D hD
  rcases (mem_innerAntiDerSubmodule_iff H k D).mp hD with ⟨u, hu, rfl⟩
  exact isAlphaPowAntiDerivation_innerAntiDerivation k hu

/-! ### Commutator Brackets and Graded Lie Algebra of Derivations -/

/-- The commutator `[D₁, D₂] = D₁ ∘ D₂ - D₂ ∘ D₁` of two `K`-linear endomorphisms. -/
def bracketMap (D₁ D₂ : A →ₗ[K] A) : A →ₗ[K] A :=
  D₁.comp D₂ - D₂.comp D₁

/-- Evaluation of `bracketMap`. -/
@[simp, grind =]
theorem bracketMap_apply (D₁ D₂ : A →ₗ[K] A) (x : A) :
    bracketMap D₁ D₂ x = D₁ (D₂ x) - D₂ (D₁ x) := rfl

/-- The commutator of an `α^k`-derivation and an `α^s`-derivation is an `α^(k+s)`-derivation. -/
theorem isAlphaPowDerivation_bracket_der_der {H : HomAlgebra K A} {k s : ℕ}
    {D₁ D₂ : A →ₗ[K] A} (hD₁ : IsAlphaPowDerivation H k D₁)
    (hD₂ : IsAlphaPowDerivation H s D₂) :
    IsAlphaPowDerivation H (k + s) (bracketMap D₁ D₂) where
  comp_twist := by
    ext x
    simp [hD₁.map_twist, hD₂.map_twist]
  map_mul u v := by
    simp only [bracketMap_apply, hD₂.map_mul, hD₁.map_mul, map_add, map_sub,
      LinearMap.sub_apply, hD₁.map_twistPow, hD₂.map_twistPow, ← H.twistPow_add_apply]
    have hks : s + k = k + s := Nat.add_comm s k
    rw [hks]
    abel_nf

/-- The commutator of an `α^k`-antiderivation and an `α^s`-antiderivation is an
`α^(k+s)`-derivation. -/
theorem isAlphaPowDerivation_bracket_antiDer_antiDer {H : HomAlgebra K A} {k s : ℕ}
    {D₁ D₂ : A →ₗ[K] A} (hD₁ : IsAlphaPowAntiDerivation H k D₁)
    (hD₂ : IsAlphaPowAntiDerivation H s D₂) :
    IsAlphaPowDerivation H (k + s) (bracketMap D₁ D₂) where
  comp_twist := by
    ext x
    simp [hD₁.map_twist, hD₂.map_twist]
  map_mul u v := by
    simp only [bracketMap_apply, hD₂.map_mul, hD₁.map_mul, map_sub, map_neg,
      LinearMap.sub_apply, hD₁.map_twistPow, hD₂.map_twistPow, ← H.twistPow_add_apply]
    have hks : s + k = k + s := Nat.add_comm s k
    rw [hks]
    abel_nf

/-- The commutator of an `α^k`-antiderivation and an `α^s`-derivation is an
`α^(k+s)`-antiderivation. -/
theorem isAlphaPowAntiDerivation_bracket_antiDer_der {H : HomAlgebra K A} {k s : ℕ}
    {D₁ D₂ : A →ₗ[K] A} (hD₁ : IsAlphaPowAntiDerivation H k D₁)
    (hD₂ : IsAlphaPowDerivation H s D₂) :
    IsAlphaPowAntiDerivation H (k + s) (bracketMap D₁ D₂) where
  comp_twist := by
    ext x
    simp [hD₁.map_twist, hD₂.map_twist]
  map_mul u v := by
    simp only [bracketMap_apply, hD₂.map_mul, hD₁.map_mul, map_add, map_sub, map_neg,
      LinearMap.sub_apply, hD₁.map_twistPow, hD₂.map_twistPow, ← H.twistPow_add_apply]
    have hks : s + k = k + s := Nat.add_comm s k
    rw [hks]
    abel_nf

/-- The graded derivation space `Der(A) = ⊕_{k ≥ 0} Der_{α^k}(A)`. -/
abbrev GradedDerivation (H : HomAlgebra K A) : Type _ :=
  DirectSum ℕ (fun k ↦ derSubmodule H k)

/-- Homogeneous commutator map `Der_{α^k}(A) →ₗ[K] Der_{α^s}(A) →ₗ[K] Der_{α^(k+s)}(A)`. -/
def homogeneousBracket (H : HomAlgebra K A) (k s : ℕ) :
    derSubmodule H k →ₗ[K] derSubmodule H s →ₗ[K] derSubmodule H (k + s) where
  toFun D₁ :=
    { toFun := fun D₂ ↦ ⟨bracketMap D₁.1 D₂.1, isAlphaPowDerivation_bracket_der_der D₁.2 D₂.2⟩
      map_add' := fun D₂ D₂' ↦ Subtype.ext <| LinearMap.ext fun x ↦ by
        simp [bracketMap_apply]
        abel
      map_smul' := fun r D₂ ↦ Subtype.ext <| LinearMap.ext fun x ↦ by
        simp [bracketMap_apply]
        module }
  map_add' D₁ D₁' := LinearMap.ext fun D₂ ↦ Subtype.ext <| LinearMap.ext fun x ↦ by
    simp [bracketMap_apply]
    abel
  map_smul' r D₁ := LinearMap.ext fun D₂ ↦ Subtype.ext <| LinearMap.ext fun x ↦ by
    simp [bracketMap_apply]
    module

/-- `K`-bilinear graded Lie bracket on `GradedDerivation H`. -/
noncomputable def gradedDerivationBracketBilin (H : HomAlgebra K A) :
    GradedDerivation H →ₗ[K] GradedDerivation H →ₗ[K] GradedDerivation H :=
  DirectSum.toModule K ℕ (GradedDerivation H →ₗ[K] GradedDerivation H) fun k ↦
    { toFun := fun D₁ ↦
        DirectSum.toModule K ℕ (GradedDerivation H) fun s ↦
          (DirectSum.lof K ℕ (fun n ↦ derSubmodule H n) (k + s)).comp (homogeneousBracket H k s D₁)
      map_add' := fun D₁ D₁' ↦ by
        ext s D₂
        simp
      map_smul' := fun r D₁ ↦ by
        ext s D₂
        simp }

/-- Bracket instance on `GradedDerivation H`. -/
noncomputable instance instBracketGradedDerivation (H : HomAlgebra K A) :
    Bracket (GradedDerivation H) (GradedDerivation H) where
  bracket x y := gradedDerivationBracketBilin H x y

/-- Definitional unfolding of the bracket on `GradedDerivation H`. -/
theorem gradedDerivation_bracket_def (H : HomAlgebra K A) (x y : GradedDerivation H) :
    ⁅x, y⁆ = gradedDerivationBracketBilin H x y := rfl

/-- Left zero property of the graded derivation bracket. -/
theorem gradedDerivation_zero_bracket (H : HomAlgebra K A) (y : GradedDerivation H) :
    ⁅(0 : GradedDerivation H), y⁆ = 0 := by
  simp [gradedDerivation_bracket_def]

/-- Right zero property of the graded derivation bracket. -/
theorem gradedDerivation_bracket_zero (H : HomAlgebra K A) (x : GradedDerivation H) :
    ⁅x, (0 : GradedDerivation H)⁆ = 0 := by
  simp [gradedDerivation_bracket_def]

/-- Left additivity of the graded derivation bracket. -/
theorem gradedDerivation_add_bracket (H : HomAlgebra K A)
    (x₁ x₂ y : GradedDerivation H) :
    ⁅x₁ + x₂, y⁆ = ⁅x₁, y⁆ + ⁅x₂, y⁆ := by
  simp [gradedDerivation_bracket_def]

/-- Right additivity of the graded derivation bracket. -/
theorem gradedDerivation_bracket_add (H : HomAlgebra K A)
    (x y₁ y₂ : GradedDerivation H) :
    ⁅x, y₁ + y₂⁆ = ⁅x, y₁⁆ + ⁅x, y₂⁆ := by
  simp [gradedDerivation_bracket_def]

private theorem directSum_of_eq_of_coe_eq {H : HomAlgebra K A} {k s : ℕ} (h : k = s)
    {z : derSubmodule H k} {w : derSubmodule H s} (hzw : (z : A →ₗ[K] A) = (w : A →ₗ[K] A)) :
    (DirectSum.of (fun n ↦ derSubmodule H n) k z : GradedDerivation H) =
      DirectSum.of (fun n ↦ derSubmodule H n) s w := by
  subst h
  congr 1
  exact Subtype.ext hzw

/-- Evaluation of the graded bracket on homogeneous components. -/
theorem gradedDerivation_bracket_of (H : HomAlgebra K A) (k s : ℕ)
    (D₁ : derSubmodule H k) (D₂ : derSubmodule H s) :
    ⁅(DirectSum.of (fun n ↦ derSubmodule H n) k D₁ : GradedDerivation H),
      DirectSum.of (fun n ↦ derSubmodule H n) s D₂⁆ =
      DirectSum.of (fun n ↦ derSubmodule H n) (k + s) (homogeneousBracket H k s D₁ D₂) := by
  change gradedDerivationBracketBilin H (DirectSum.lof K ℕ _ k D₁) (DirectSum.lof K ℕ _ s D₂) =
    DirectSum.lof K ℕ _ (k + s) (homogeneousBracket H k s D₁ D₂)
  simp [gradedDerivationBracketBilin]

private theorem gradedDerivation_bracket_skew (H : HomAlgebra K A)
    (x y : GradedDerivation H) :
    ⁅x, y⁆ = -⁅y, x⁆ := by
  induction x using DirectSum.induction_on with
  | zero => simp [gradedDerivation_zero_bracket, gradedDerivation_bracket_zero]
  | of k D₁ =>
    induction y using DirectSum.induction_on with
    | zero => simp [gradedDerivation_zero_bracket, gradedDerivation_bracket_zero]
    | of s D₂ =>
      rw [gradedDerivation_bracket_of, gradedDerivation_bracket_of, ← map_neg]
      refine directSum_of_eq_of_coe_eq (Nat.add_comm k s) ?_
      ext u
      simp only [Submodule.coe_neg, LinearMap.neg_apply, homogeneousBracket,
        LinearMap.coe_mk, AddHom.coe_mk, bracketMap_apply]
      abel
    | add y₁ y₂ ih₁ ih₂ =>
      rw [gradedDerivation_bracket_add, gradedDerivation_add_bracket, ih₁, ih₂]
      abel
  | add x₁ x₂ ih₁ ih₂ =>
    rw [gradedDerivation_add_bracket, gradedDerivation_bracket_add, ih₁, ih₂]
    abel

/-- `GradedDerivation H` is a Lie ring under the graded commutator. -/
noncomputable instance instLieRingGradedDerivation (H : HomAlgebra K A) :
    LieRing (GradedDerivation H) where
  add_lie := gradedDerivation_add_bracket H
  lie_add := gradedDerivation_bracket_add H
  lie_self x := by
    induction x using DirectSum.induction_on with
    | zero => exact gradedDerivation_zero_bracket H 0
    | of k D =>
      rw [gradedDerivation_bracket_of]
      have h0 : homogeneousBracket H k k D D = 0 := by
        ext u
        simp [homogeneousBracket]
      rw [h0, map_zero]
    | add x₁ x₂ ih₁ ih₂ =>
      rw [gradedDerivation_add_bracket, gradedDerivation_bracket_add,
        gradedDerivation_bracket_add, ih₁, ih₂, gradedDerivation_bracket_skew H x₂ x₁]
      abel
  leibniz_lie x y z := by
    induction x using DirectSum.induction_on with
    | zero =>
      simp [gradedDerivation_zero_bracket, gradedDerivation_bracket_zero]
    | of k D₁ =>
      induction y using DirectSum.induction_on with
      | zero =>
        simp [gradedDerivation_zero_bracket, gradedDerivation_bracket_zero]
      | of s D₂ =>
        induction z using DirectSum.induction_on with
        | zero =>
          simp [gradedDerivation_bracket_zero]
        | of r D₃ =>
          rw [gradedDerivation_bracket_of, gradedDerivation_bracket_of, gradedDerivation_bracket_of,
            gradedDerivation_bracket_of, gradedDerivation_bracket_of, gradedDerivation_bracket_of]
          have hsr : k + (s + r) = (k + s) + r := (Nat.add_assoc k s r).symm
          have hkr : k + (s + r) = s + (k + r) := Nat.add_left_comm k s r
          let term1 : derSubmodule H (k + (s + r)) :=
            ⟨bracketMap D₁.1 (bracketMap D₂.1 D₃.1),
              isAlphaPowDerivation_bracket_der_der D₁.2
                (isAlphaPowDerivation_bracket_der_der D₂.2 D₃.2)⟩
          let term2 : derSubmodule H (k + (s + r)) :=
            ⟨bracketMap (bracketMap D₁.1 D₂.1) D₃.1,
              hsr ▸ isAlphaPowDerivation_bracket_der_der
                (isAlphaPowDerivation_bracket_der_der D₁.2 D₂.2) D₃.2⟩
          let term3 : derSubmodule H (k + (s + r)) :=
            ⟨bracketMap D₂.1 (bracketMap D₁.1 D₃.1),
              hkr ▸ isAlphaPowDerivation_bracket_der_der D₂.2
                (isAlphaPowDerivation_bracket_der_der D₁.2 D₃.2)⟩
          have hjac : term1 = term2 + term3 := by
            ext u
            simp only [term1, term2, term3, Submodule.coe_add, LinearMap.add_apply,
              bracketMap_apply, map_sub]
            abel
          have heq2 : DirectSum.of (fun n ↦ derSubmodule H n) ((k + s) + r)
              (homogeneousBracket H (k + s) r (homogeneousBracket H k s D₁ D₂) D₃) =
              DirectSum.of (fun n ↦ derSubmodule H n) (k + (s + r)) term2 :=
            directSum_of_eq_of_coe_eq hsr.symm rfl
          have heq3 : DirectSum.of (fun n ↦ derSubmodule H n) (s + (k + r))
              (homogeneousBracket H s (k + r) D₂ (homogeneousBracket H k r D₁ D₃)) =
              DirectSum.of (fun n ↦ derSubmodule H n) (k + (s + r)) term3 :=
            directSum_of_eq_of_coe_eq hkr.symm rfl
          rw [heq2, heq3, ← map_add, ← hjac]
          rfl
        | add z₁ z₂ ih₁ ih₂ =>
          simp only [gradedDerivation_bracket_add, ih₁, ih₂]
          abel
      | add y₁ y₂ ih₁ ih₂ =>
        simp only [gradedDerivation_add_bracket, gradedDerivation_bracket_add, ih₁, ih₂]
        abel
    | add x₁ x₂ ih₁ ih₂ =>
      simp only [gradedDerivation_add_bracket, gradedDerivation_bracket_add, ih₁, ih₂]
      abel

/-- `GradedDerivation H` is a `K`-Lie algebra. -/
noncomputable instance instLieAlgebraGradedDerivation (H : HomAlgebra K A) :
    LieAlgebra K (GradedDerivation H) where
  lie_smul r x y := by
    simp [gradedDerivation_bracket_def]

/-! ### One-Dimensional Derivation Extensions -/

/-- The one-dimensional extension `(A × K, ⋄, α̃)` along a twisting-commuting linear map
`D : A →ₗ[K] A`, with `α̃(u, n) = (α(u), n)` and
`(u, m) ⋄ (v, n) = (u * v + m • D(v) + n • D(u), 0)`. -/
def derExtHomAlgebra (H : HomAlgebra K A) (D : A →ₗ[K] A)
    (hD : D.comp H.twist = H.twist.comp D) : HomAlgebra K (A × K) where
  twist :=
    { toFun := fun x ↦ (H.twist x.1, x.2)
      map_add' := fun x y ↦ by ext <;> simp
      map_smul' := fun r x ↦ by ext <;> simp }
  mul :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (H.mul x.1 y.1 + x.2 • D y.1 + y.2 • D x.1, 0)
          map_add' := fun y₁ y₂ ↦ by
            ext
            · simp [add_smul, smul_add]
              abel
            · simp
          map_smul' := fun r y ↦ by
            ext
            · simp [smul_smul, mul_comm]
            · simp }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        ext
        · simp [add_smul, smul_add]
          abel
        · simp
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        ext
        · simp [smul_smul, mul_comm]
        · simp }
  map_mul' x y := by
    have hDu : ∀ u : A, H.twist (D u) = D (H.twist u) :=
      fun u ↦ (DFunLike.congr_fun hD u).symm
    ext <;> simp [hDu]

/-- Over a field of characteristic `≠ 2`, the one-dimensional extension `derExtHomAlgebra H D hD`
of a Hom-Jacobi-Jordan algebra `H` is Hom-Jacobi-Jordan iff `D` is an `α`-antiderivation with
`D ∘ D = 0`. -/
theorem isHomJacobiJordan_derExtHomAlgebra_iff {H : HomAlgebra K A} [IsHomJacobiJordan H]
    [NeZero (2 : K)] {D : A →ₗ[K] A} (hD : D.comp H.twist = H.twist.comp D) :
    IsHomJacobiJordan (derExtHomAlgebra H D hD) ↔
      IsAlphaPowAntiDerivation H 1 D ∧ D.comp D = 0 := by
  constructor
  · intro hJJ
    refine ⟨⟨hD, fun u v ↦ ?_⟩, ?_⟩
    · have hj := hJJ.hom_jacobi (u, 0) (v, 0) (0, 1)
      have hj1 := congrArg Prod.fst hj
      simp only [homJacobian_def, derExtHomAlgebra, LinearMap.coe_mk, AddHom.coe_mk,
        map_zero, zero_smul, one_smul, add_zero, zero_add, Prod.fst_add, Prod.fst_zero,
        LinearMap.zero_apply] at hj1
      rw [HomAlgebra.IsCommutative.mul_comm (D v) (H.twist u)] at hj1
      rw [H.twistPow_one]
      calc D (H.mul u v)
          = (D (H.mul u v) + H.mul (H.twist u) (D v) + H.mul (D u) (H.twist v)) -
              H.mul (D u) (H.twist v) - H.mul (H.twist u) (D v) := by abel
        _ = 0 - H.mul (D u) (H.twist v) - H.mul (H.twist u) (D v) := by rw [hj1]
        _ = -H.mul (D u) (H.twist v) - H.mul (H.twist u) (D v) := by abel
    · ext w
      have hj := hJJ.hom_jacobi (0, 1) (0, 1) (w, 0)
      have hj1 := congrArg Prod.fst hj
      simp only [homJacobian_def, derExtHomAlgebra, LinearMap.coe_mk, AddHom.coe_mk,
        map_zero, zero_smul, one_smul, add_zero, zero_add, Prod.fst_add, Prod.fst_zero,
        LinearMap.zero_apply] at hj1
      have htwo : (2 : K) • D (D w) = 0 := by
        rw [two_smul]
        exact hj1
      exact (smul_eq_zero.mp htwo).resolve_left (NeZero.ne 2)
  · rintro ⟨hanti, hDD⟩
    refine
      { mul_comm := fun x y ↦ by
          ext
          · simp only [derExtHomAlgebra, LinearMap.coe_mk, AddHom.coe_mk]
            rw [HomAlgebra.IsCommutative.mul_comm x.1 y.1]
            abel
          · rfl
        hom_jacobi := fun x y z ↦ by
          have hDDw : ∀ w : A, D (D w) = 0 := DFunLike.congr_fun hDD
          ext
          · simp only [homJacobian_def, derExtHomAlgebra, LinearMap.coe_mk, AddHom.coe_mk,
              map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hDDw, smul_zero,
              add_zero, zero_smul, Prod.fst_add, Prod.fst_zero]
            have hu : D (H.mul y.1 z.1) =
                -H.mul (D y.1) (H.twist z.1) - H.mul (D z.1) (H.twist y.1) := by
              simpa [HomAlgebra.IsCommutative.mul_comm] using hanti.map_mul y.1 z.1
            have hv : D (H.mul z.1 x.1) =
                -H.mul (D z.1) (H.twist x.1) - H.mul (D x.1) (H.twist z.1) := by
              simpa [HomAlgebra.IsCommutative.mul_comm] using hanti.map_mul z.1 x.1
            have hw : D (H.mul x.1 y.1) =
                -H.mul (D x.1) (H.twist y.1) - H.mul (D y.1) (H.twist x.1) := by
              simpa [HomAlgebra.IsCommutative.mul_comm] using hanti.map_mul x.1 y.1
            have hjH : H.mul (H.mul x.1 y.1) (H.twist z.1) +
                (H.mul (H.mul y.1 z.1) (H.twist x.1) +
                H.mul (H.mul z.1 x.1) (H.twist y.1)) = 0 := by
              rw [← add_assoc]
              exact IsHomJacobiJordan.homJacobian_eq_zero x.1 y.1 z.1
            rw [hu, hv, hw]
            simp only [smul_sub, smul_neg]
            abel_nf
            exact hjH
          · simp [homJacobian_def, derExtHomAlgebra] }

/-! ### Anti-Commutator Criteria and Counterexample -/

/-- The anticommutator `{D₁, D₂} = D₁ ∘ D₂ + D₂ ∘ D₁` of two `K`-linear endomorphisms. -/
def antiBracketMap (D₁ D₂ : A →ₗ[K] A) : A →ₗ[K] A :=
  D₁.comp D₂ + D₂.comp D₁

/-- Evaluation of `antiBracketMap`. -/
@[simp, grind =]
theorem antiBracketMap_apply (D₁ D₂ : A →ₗ[K] A) (x : A) :
    antiBracketMap D₁ D₂ x = D₁ (D₂ x) + D₂ (D₁ x) := rfl

private theorem antiBracketMap_antiDer_antiDer_mul {H : HomAlgebra K A} {k s : ℕ}
    {D₁ D₂ : A →ₗ[K] A} (hD₁ : IsAlphaPowAntiDerivation H k D₁)
    (hD₂ : IsAlphaPowAntiDerivation H s D₂) (u v : A) :
    antiBracketMap D₁ D₂ (H.mul u v) =
      H.mul (antiBracketMap D₁ D₂ u) (H.twistPow (k + s) v) +
      H.mul (H.twistPow (k + s) u) (antiBracketMap D₁ D₂ v) +
      (2 : K) • (H.mul (H.twistPow s (D₁ u)) (H.twistPow k (D₂ v)) +
        H.mul (H.twistPow k (D₂ u)) (H.twistPow s (D₁ v))) := by
  simp only [antiBracketMap_apply, hD₂.map_mul, hD₁.map_mul, map_add, map_sub, map_neg,
    LinearMap.add_apply, hD₁.map_twistPow, hD₂.map_twistPow, ← H.twistPow_add_apply, two_smul]
  have hks : s + k = k + s := Nat.add_comm s k
  rw [hks]
  abel_nf

private theorem antiBracketMap_der_der_mul {H : HomAlgebra K A} {k s : ℕ}
    {D₁ D₂ : A →ₗ[K] A} (hD₁ : IsAlphaPowDerivation H k D₁)
    (hD₂ : IsAlphaPowDerivation H s D₂) (u v : A) :
    antiBracketMap D₁ D₂ (H.mul u v) =
      H.mul (antiBracketMap D₁ D₂ u) (H.twistPow (k + s) v) +
      H.mul (H.twistPow (k + s) u) (antiBracketMap D₁ D₂ v) +
      (2 : K) • (H.mul (H.twistPow s (D₁ u)) (H.twistPow k (D₂ v)) +
        H.mul (H.twistPow k (D₂ u)) (H.twistPow s (D₁ v))) := by
  simp only [antiBracketMap_apply, hD₂.map_mul, hD₁.map_mul, map_add, LinearMap.add_apply,
    hD₁.map_twistPow, hD₂.map_twistPow, ← H.twistPow_add_apply, two_smul]
  have hks : s + k = k + s := Nat.add_comm s k
  rw [hks]
  abel_nf

private theorem antiBracketMap_antiDer_der_mul {H : HomAlgebra K A} {k s : ℕ}
    {D₁ D₂ : A →ₗ[K] A} (hD₁ : IsAlphaPowAntiDerivation H k D₁)
    (hD₂ : IsAlphaPowDerivation H s D₂) (u v : A) :
    antiBracketMap D₁ D₂ (H.mul u v) =
      -H.mul (antiBracketMap D₁ D₂ u) (H.twistPow (k + s) v) -
      H.mul (H.twistPow (k + s) u) (antiBracketMap D₁ D₂ v) -
      (2 : K) • (H.mul (H.twistPow s (D₁ u)) (H.twistPow k (D₂ v)) +
        H.mul (H.twistPow k (D₂ u)) (H.twistPow s (D₁ v))) := by
  simp only [antiBracketMap_apply, hD₂.map_mul, hD₁.map_mul, map_add, map_sub, map_neg,
    LinearMap.add_apply, hD₁.map_twistPow, hD₂.map_twistPow, ← H.twistPow_add_apply, two_smul]
  have hks : s + k = k + s := Nat.add_comm s k
  rw [hks]
  abel_nf

private def prop35CounterexampleH : HomAlgebra K (Fin 3 → K) where
  twist := LinearMap.id
  mul :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ![0, 0, x 0 * y 1 + x 1 * y 0]
          map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp; ring
          map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp; ring }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp; ring }
  map_mul' _ _ := rfl

private def prop35CounterexampleD1 :
    (Fin 3 → K) →ₗ[K] (Fin 3 → K) where
  toFun x := ![x 0, -2 * x 1, x 2]
  map_add' _ _ := by ext i; fin_cases i <;> simp; ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp; ring

private def prop35CounterexampleD2 :
    (Fin 3 → K) →ₗ[K] (Fin 3 → K) where
  toFun x := ![x 0, 0, -x 2]
  map_add' _ _ := by ext i; fin_cases i <;> simp; ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp

@[simp]
private theorem prop35CounterexampleH_twist (x : Fin 3 → K) :
    (prop35CounterexampleH (K := K)).twist x = x := rfl

@[simp]
private theorem prop35CounterexampleH_mul (x y : Fin 3 → K) :
    (prop35CounterexampleH (K := K)).mul x y = ![0, 0, x 0 * y 1 + x 1 * y 0] := rfl

@[simp]
private theorem prop35CounterexampleD1_apply (x : Fin 3 → K) :
    prop35CounterexampleD1 (K := K) x = ![x 0, -2 * x 1, x 2] := rfl

@[simp]
private theorem prop35CounterexampleD2_apply (x : Fin 3 → K) :
    prop35CounterexampleD2 (K := K) x = ![x 0, 0, -x 2] := rfl

/-- **Erratum counterexample for the anticommutator of antiderivations**: over any field `K`
with `char K ≠ 2`, there exists a 3-dimensional untwisted Jacobi-Jordan algebra `(Fin 3 → K)` and
two `α^0`-antiderivations `D₁, D₂` whose anticommutator `{D₁, D₂}` is again an
`α^0`-antiderivation, yet the unscaled relation
`2 • {D₁, D₂}(u * v) = D₁(u) * D₂(v) + D₂(u) * D₁(v)` fails. -/
theorem prop35Counterexample [NeZero (2 : K)] :
    ∃ (H : HomAlgebra K (Fin 3 → K)) (D₁ D₂ : (Fin 3 → K) →ₗ[K] (Fin 3 → K)),
      IsHomJacobiJordan H ∧
      IsAlphaPowAntiDerivation H 0 D₁ ∧
      IsAlphaPowAntiDerivation H 0 D₂ ∧
      IsAlphaPowAntiDerivation H 0 (antiBracketMap D₁ D₂) ∧
      ∃ u v : Fin 3 → K,
        (2 : K) • antiBracketMap D₁ D₂ (H.mul u v) ≠
          H.mul (H.twistPow 0 (D₁ u)) (H.twistPow 0 (D₂ v)) +
            H.mul (H.twistPow 0 (D₂ u)) (H.twistPow 0 (D₁ v)) := by
  refine ⟨prop35CounterexampleH, prop35CounterexampleD1, prop35CounterexampleD2,
    ?_, ?_, ?_, ?_, ![1, 0, 0], ![0, 1, 0], ?_⟩
  · exact
      { mul_comm := fun x y ↦ by ext i; fin_cases i <;> simp; ring
        hom_jacobi := fun x y z ↦ by ext i; fin_cases i <;> simp [homJacobian_def] }
  · exact
      { comp_twist := rfl
        map_mul := fun u v ↦ by ext i; fin_cases i <;> simp; ring }
  · exact
      { comp_twist := rfl
        map_mul := fun u v ↦ by ext i; fin_cases i <;> simp; ring }
  · exact
      { comp_twist := rfl
        map_mul := fun u v ↦ by ext i; fin_cases i <;> simp; ring }
  · intro heq
    have h2 := congrFun heq 2
    simp [antiBracketMap_apply] at h2
    ring_nf at h2
    have htwo : (2 : K) = 0 := by
      have hsub := congrArg (fun t : K ↦ t + (4 : K)) h2
      norm_num at hsub
      exact hsub.symm
    exact NeZero.ne (2 : K) htwo

/-- **Sharp characterization for antiderivations**: for `D₁ ∈ ADer_{α^k}(A)` and
`D₂ ∈ ADer_{α^s}(A)`, `{D₁, D₂} ∈ ADer_{α^(k+s)}(A)` iff
`2 • {D₁, D₂}(u * v) = 2 • ((α^s ∘ D₁)(u) * (α^k ∘ D₂)(v) + (α^k ∘ D₂)(u) * (α^s ∘ D₁)(v))`
for all `u, v ∈ A`. -/
theorem isAlphaPowAntiDerivation_antiBracket_iff {H : HomAlgebra K A} {k s : ℕ}
    {D₁ D₂ : A →ₗ[K] A} (hD₁ : IsAlphaPowAntiDerivation H k D₁)
    (hD₂ : IsAlphaPowAntiDerivation H s D₂) :
    IsAlphaPowAntiDerivation H (k + s) (antiBracketMap D₁ D₂) ↔
      ∀ u v : A,
        (2 : K) • antiBracketMap D₁ D₂ (H.mul u v) =
          (2 : K) • (H.mul (H.twistPow s (D₁ u)) (H.twistPow k (D₂ v)) +
            H.mul (H.twistPow k (D₂ u)) (H.twistPow s (D₁ v))) := by
  have hcomp : (antiBracketMap D₁ D₂).comp H.twist = H.twist.comp (antiBracketMap D₁ D₂) := by
    ext x
    simp [hD₁.map_twist, hD₂.map_twist]
  rw [isAlphaPowAntiDerivation_iff]
  refine ⟨fun ⟨_, hm⟩ u v ↦ ?_, fun h ↦ ⟨hcomp, fun u v ↦ ?_⟩⟩
  · have hid := antiBracketMap_antiDer_antiDer_mul hD₁ hD₂ u v
    rw [two_smul]
    conv_lhs =>
      arg 1
      rw [hid]
    conv_lhs =>
      arg 2
      rw [hm u v]
    abel_nf
  · have hid := antiBracketMap_antiDer_antiDer_mul hD₁ hD₂ u v
    have h2 : antiBracketMap D₁ D₂ (H.mul u v) + antiBracketMap D₁ D₂ (H.mul u v) =
        (2 : K) • (H.mul (H.twistPow s (D₁ u)) (H.twistPow k (D₂ v)) +
          H.mul (H.twistPow k (D₂ u)) (H.twistPow s (D₁ v))) := by
      rw [← two_smul K, h u v]
    calc antiBracketMap D₁ D₂ (H.mul u v)
        = (antiBracketMap D₁ D₂ (H.mul u v) + antiBracketMap D₁ D₂ (H.mul u v)) -
            antiBracketMap D₁ D₂ (H.mul u v) := by abel
      _ = (2 : K) • (H.mul (H.twistPow s (D₁ u)) (H.twistPow k (D₂ v)) +
            H.mul (H.twistPow k (D₂ u)) (H.twistPow s (D₁ v))) -
            (H.mul (antiBracketMap D₁ D₂ u) (H.twistPow (k + s) v) +
              H.mul (H.twistPow (k + s) u) (antiBracketMap D₁ D₂ v) +
              (2 : K) • (H.mul (H.twistPow s (D₁ u)) (H.twistPow k (D₂ v)) +
                H.mul (H.twistPow k (D₂ u)) (H.twistPow s (D₁ v)))) := by rw [h2, hid]
      _ = -H.mul (antiBracketMap D₁ D₂ u) (H.twistPow (k + s) v) -
            H.mul (H.twistPow (k + s) u) (antiBracketMap D₁ D₂ v) := by abel_nf

/-- Over a field of characteristic `≠ 2`, for `D₁ ∈ Der_{α^k}(A)` and `D₂ ∈ Der_{α^s}(A)`,
`{D₁, D₂} ∈ Der_{α^(k+s)}(A)` iff
`(α^s ∘ D₁)(u) * (α^k ∘ D₂)(v) + (α^k ∘ D₂)(u) * (α^s ∘ D₁)(v) = 0` for all `u, v ∈ A`. -/
theorem isAlphaPowDerivation_antiBracket_iff {H : HomAlgebra K A} [NeZero (2 : K)] {k s : ℕ}
    {D₁ D₂ : A →ₗ[K] A} (hD₁ : IsAlphaPowDerivation H k D₁)
    (hD₂ : IsAlphaPowDerivation H s D₂) :
    IsAlphaPowDerivation H (k + s) (antiBracketMap D₁ D₂) ↔
      ∀ u v : A,
        H.mul (H.twistPow s (D₁ u)) (H.twistPow k (D₂ v)) +
          H.mul (H.twistPow k (D₂ u)) (H.twistPow s (D₁ v)) = 0 := by
  have hcomp : (antiBracketMap D₁ D₂).comp H.twist = H.twist.comp (antiBracketMap D₁ D₂) := by
    ext x
    simp [hD₁.map_twist, hD₂.map_twist]
  rw [isAlphaPowDerivation_iff]
  refine ⟨fun ⟨_, hm⟩ u v ↦ ?_, fun h ↦ ⟨hcomp, fun u v ↦ ?_⟩⟩
  · have hid := antiBracketMap_der_der_mul hD₁ hD₂ u v
    rw [hm u v, left_eq_add] at hid
    exact (smul_eq_zero.mp hid).resolve_left (NeZero.ne 2)
  · rw [antiBracketMap_der_der_mul hD₁ hD₂ u v, h u v, smul_zero, add_zero]

/-- Sharp characterization for the anticommutator of two derivations to be an antiderivation. -/
theorem isAlphaPowAntiDerivation_antiBracket_der_iff {H : HomAlgebra K A} {k s : ℕ}
    {D₁ D₂ : A →ₗ[K] A} (hD₁ : IsAlphaPowDerivation H k D₁)
    (hD₂ : IsAlphaPowDerivation H s D₂) :
    IsAlphaPowAntiDerivation H (k + s) (antiBracketMap D₁ D₂) ↔
      ∀ u v : A,
        (2 : K) • antiBracketMap D₁ D₂ (H.mul u v) =
          (2 : K) • (H.mul (H.twistPow s (D₁ u)) (H.twistPow k (D₂ v)) +
            H.mul (H.twistPow k (D₂ u)) (H.twistPow s (D₁ v))) := by
  have hcomp : (antiBracketMap D₁ D₂).comp H.twist = H.twist.comp (antiBracketMap D₁ D₂) := by
    ext x
    simp [hD₁.map_twist, hD₂.map_twist]
  rw [isAlphaPowAntiDerivation_iff]
  refine ⟨fun ⟨_, hm⟩ u v ↦ ?_, fun h ↦ ⟨hcomp, fun u v ↦ ?_⟩⟩
  · have hid := antiBracketMap_der_der_mul hD₁ hD₂ u v
    rw [two_smul]
    conv_lhs =>
      arg 1
      rw [hid]
    conv_lhs =>
      arg 2
      rw [hm u v]
    abel_nf
  · have hid := antiBracketMap_der_der_mul hD₁ hD₂ u v
    have h2 : antiBracketMap D₁ D₂ (H.mul u v) + antiBracketMap D₁ D₂ (H.mul u v) =
        (2 : K) • (H.mul (H.twistPow s (D₁ u)) (H.twistPow k (D₂ v)) +
          H.mul (H.twistPow k (D₂ u)) (H.twistPow s (D₁ v))) := by
      rw [← two_smul K, h u v]
    calc antiBracketMap D₁ D₂ (H.mul u v)
        = (antiBracketMap D₁ D₂ (H.mul u v) + antiBracketMap D₁ D₂ (H.mul u v)) -
            antiBracketMap D₁ D₂ (H.mul u v) := by abel
      _ = (2 : K) • (H.mul (H.twistPow s (D₁ u)) (H.twistPow k (D₂ v)) +
            H.mul (H.twistPow k (D₂ u)) (H.twistPow s (D₁ v))) -
            (H.mul (antiBracketMap D₁ D₂ u) (H.twistPow (k + s) v) +
              H.mul (H.twistPow (k + s) u) (antiBracketMap D₁ D₂ v) +
              (2 : K) • (H.mul (H.twistPow s (D₁ u)) (H.twistPow k (D₂ v)) +
                H.mul (H.twistPow k (D₂ u)) (H.twistPow s (D₁ v)))) := by rw [h2, hid]
      _ = -H.mul (antiBracketMap D₁ D₂ u) (H.twistPow (k + s) v) -
            H.mul (H.twistPow (k + s) u) (antiBracketMap D₁ D₂ v) := by abel_nf

/-- Over a field of characteristic `≠ 2`, for `D₁ ∈ ADer_{α^k}(A)` and `D₂ ∈ ADer_{α^s}(A)`,
`{D₁, D₂} ∈ Der_{α^(k+s)}(A)` iff
`(α^s ∘ D₁)(u) * (α^k ∘ D₂)(v) + (α^k ∘ D₂)(u) * (α^s ∘ D₁)(v) = 0` for all `u, v ∈ A`. -/
theorem isAlphaPowDerivation_antiBracket_antiDer_iff {H : HomAlgebra K A} [NeZero (2 : K)]
    {k s : ℕ} {D₁ D₂ : A →ₗ[K] A} (hD₁ : IsAlphaPowAntiDerivation H k D₁)
    (hD₂ : IsAlphaPowAntiDerivation H s D₂) :
    IsAlphaPowDerivation H (k + s) (antiBracketMap D₁ D₂) ↔
      ∀ u v : A,
        H.mul (H.twistPow s (D₁ u)) (H.twistPow k (D₂ v)) +
          H.mul (H.twistPow k (D₂ u)) (H.twistPow s (D₁ v)) = 0 := by
  have hcomp : (antiBracketMap D₁ D₂).comp H.twist = H.twist.comp (antiBracketMap D₁ D₂) := by
    ext x
    simp [hD₁.map_twist, hD₂.map_twist]
  rw [isAlphaPowDerivation_iff]
  refine ⟨fun ⟨_, hm⟩ u v ↦ ?_, fun h ↦ ⟨hcomp, fun u v ↦ ?_⟩⟩
  · have hid := antiBracketMap_antiDer_antiDer_mul hD₁ hD₂ u v
    rw [hm u v, left_eq_add] at hid
    exact (smul_eq_zero.mp hid).resolve_left (NeZero.ne 2)
  · rw [antiBracketMap_antiDer_antiDer_mul hD₁ hD₂ u v, h u v, smul_zero, add_zero]

/-- Over a field of characteristic `≠ 2`, for `D₁ ∈ ADer_{α^k}(A)` and `D₂ ∈ Der_{α^s}(A)`,
`{D₁, D₂} ∈ ADer_{α^(k+s)}(A)` iff
`(α^s ∘ D₁)(u) * (α^k ∘ D₂)(v) + (α^k ∘ D₂)(u) * (α^s ∘ D₁)(v) = 0` for all `u, v ∈ A`. -/
theorem isAlphaPowAntiDerivation_antiBracket_antiDer_der_iff {H : HomAlgebra K A} [NeZero (2 : K)]
    {k s : ℕ} {D₁ D₂ : A →ₗ[K] A} (hD₁ : IsAlphaPowAntiDerivation H k D₁)
    (hD₂ : IsAlphaPowDerivation H s D₂) :
    IsAlphaPowAntiDerivation H (k + s) (antiBracketMap D₁ D₂) ↔
      ∀ u v : A,
        H.mul (H.twistPow s (D₁ u)) (H.twistPow k (D₂ v)) +
          H.mul (H.twistPow k (D₂ u)) (H.twistPow s (D₁ v)) = 0 := by
  have hcomp : (antiBracketMap D₁ D₂).comp H.twist = H.twist.comp (antiBracketMap D₁ D₂) := by
    ext x
    simp [hD₁.map_twist, hD₂.map_twist]
  rw [isAlphaPowAntiDerivation_iff]
  refine ⟨fun ⟨_, hm⟩ u v ↦ ?_, fun h ↦ ⟨hcomp, fun u v ↦ ?_⟩⟩
  · have hid := antiBracketMap_antiDer_der_mul hD₁ hD₂ u v
    rw [hm u v] at hid
    have htwo : (2 : K) • (H.mul (H.twistPow s (D₁ u)) (H.twistPow k (D₂ v)) +
        H.mul (H.twistPow k (D₂ u)) (H.twistPow s (D₁ v))) = 0 := by
      calc (2 : K) • (H.mul (H.twistPow s (D₁ u)) (H.twistPow k (D₂ v)) +
              H.mul (H.twistPow k (D₂ u)) (H.twistPow s (D₁ v)))
          = (-H.mul (antiBracketMap D₁ D₂ u) (H.twistPow (k + s) v) -
              H.mul (H.twistPow (k + s) u) (antiBracketMap D₁ D₂ v)) -
              (-H.mul (antiBracketMap D₁ D₂ u) (H.twistPow (k + s) v) -
                H.mul (H.twistPow (k + s) u) (antiBracketMap D₁ D₂ v) -
                (2 : K) • (H.mul (H.twistPow s (D₁ u)) (H.twistPow k (D₂ v)) +
                  H.mul (H.twistPow k (D₂ u)) (H.twistPow s (D₁ v)))) := by abel
        _ = 0 := by rw [← hid, sub_self]
    exact (smul_eq_zero.mp htwo).resolve_left (NeZero.ne 2)
  · rw [antiBracketMap_antiDer_der_mul hD₁ hD₂ u v, h u v, smul_zero, sub_zero]

end Derivations

/-! ### Representation-Valued `α^k`-(Anti-)Derivations -/

section RepDerivations

variable {K : Type*} [Field K]
variable {A : Type*} [AddCommGroup A] [Module K A]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- A `K`-linear map `D : A →ₗ[K] V` is an **`α^k`-derivation** of `H = (A, *, α)` with values in
a representation `(V, ρ, φ)` if `D ∘ α = φ ∘ D` and
`D(u * v) = ρ(α^k(u))(D(v)) + ρ(α^k(v))(D(u))` for all `u, v ∈ A`. -/
structure IsRepAlphaPowDerivation (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (k : ℕ) (D : A →ₗ[K] V) : Prop where
  /-- Commutation with twisting maps: `D ∘ α = φ ∘ D`. -/
  comp_twist : D.comp H.twist = M.twist.comp D
  /-- Module Leibniz rule: `D(u * v) = ρ(α^k(u))(D(v)) + ρ(α^k(v))(D(u))`. -/
  map_mul : ∀ u v : A,
    D (H.mul u v) = ρ.act (H.twistPow k u) (D v) + ρ.act (H.twistPow k v) (D u)

/-- Characterization of `IsRepAlphaPowDerivation`. -/
theorem isRepAlphaPowDerivation_iff (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (k : ℕ) (D : A →ₗ[K] V) :
    IsRepAlphaPowDerivation H M ρ k D ↔
      D.comp H.twist = M.twist.comp D ∧
      ∀ u v : A,
        D (H.mul u v) = ρ.act (H.twistPow k u) (D v) + ρ.act (H.twistPow k v) (D u) :=
  ⟨fun h ↦ ⟨h.comp_twist, h.map_mul⟩, fun ⟨hc, hm⟩ ↦ ⟨hc, hm⟩⟩

/-- A `K`-linear map `D : A →ₗ[K] V` is an **`α^k`-antiderivation** of `H = (A, *, α)` with values
in a representation `(V, ρ, φ)` if `D ∘ α = φ ∘ D` and
`D(u * v) = -ρ(α^k(u))(D(v)) - ρ(α^k(v))(D(u))` for all `u, v ∈ A`. -/
structure IsRepAlphaPowAntiDerivation (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (k : ℕ) (D : A →ₗ[K] V) : Prop where
  /-- Commutation with twisting maps: `D ∘ α = φ ∘ D`. -/
  comp_twist : D.comp H.twist = M.twist.comp D
  /-- Module anti-Leibniz rule: `D(u * v) = -ρ(α^k(u))(D(v)) - ρ(α^k(v))(D(u))`. -/
  map_mul : ∀ u v : A,
    D (H.mul u v) = -ρ.act (H.twistPow k u) (D v) - ρ.act (H.twistPow k v) (D u)

/-- Characterization of `IsRepAlphaPowAntiDerivation`. -/
theorem isRepAlphaPowAntiDerivation_iff (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (k : ℕ) (D : A →ₗ[K] V) :
    IsRepAlphaPowAntiDerivation H M ρ k D ↔
      D.comp H.twist = M.twist.comp D ∧
      ∀ u v : A,
        D (H.mul u v) = -ρ.act (H.twistPow k u) (D v) - ρ.act (H.twistPow k v) (D u) :=
  ⟨fun h ↦ ⟨h.comp_twist, h.map_mul⟩, fun ⟨hc, hm⟩ ↦ ⟨hc, hm⟩⟩

/-- The `K`-submodule `Der_{α^k}(A, V)` of `α^k`-derivations with values in `(V, ρ, φ)`. -/
def repDerSubmodule (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (k : ℕ) : Submodule K (A →ₗ[K] V) where
  carrier := {D : A →ₗ[K] V | IsRepAlphaPowDerivation H M ρ k D}
  zero_mem' := ⟨by ext; simp, fun u v ↦ by simp⟩
  add_mem' {D₁ D₂} h₁ h₂ :=
    { comp_twist := by
        ext u
        have hc₁ : D₁ (H.twist u) = M.twist (D₁ u) := DFunLike.congr_fun h₁.comp_twist u
        have hc₂ : D₂ (H.twist u) = M.twist (D₂ u) := DFunLike.congr_fun h₂.comp_twist u
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, hc₁, hc₂]
      map_mul := fun u v ↦ by
        simp only [LinearMap.add_apply, h₁.map_mul, h₂.map_mul, map_add]
        abel }
  smul_mem' r {D} h :=
    { comp_twist := by
        ext u
        have hc : D (H.twist u) = M.twist (D u) := DFunLike.congr_fun h.comp_twist u
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, hc]
      map_mul := fun u v ↦ by
        simp only [LinearMap.smul_apply, h.map_mul, map_smul, smul_add] }

/-- Membership characterization for `repDerSubmodule`. -/
@[simp, grind =]
theorem mem_repDerSubmodule_iff (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (k : ℕ) (D : A →ₗ[K] V) :
    D ∈ repDerSubmodule H M ρ k ↔ IsRepAlphaPowDerivation H M ρ k D := Iff.rfl

/-- The `K`-submodule `ADer_{α^k}(A, V)` of `α^k`-antiderivations with values in `(V, ρ, φ)`. -/
def repAntiDerSubmodule (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (k : ℕ) : Submodule K (A →ₗ[K] V) where
  carrier := {D : A →ₗ[K] V | IsRepAlphaPowAntiDerivation H M ρ k D}
  zero_mem' := ⟨by ext; simp, fun u v ↦ by simp⟩
  add_mem' {D₁ D₂} h₁ h₂ :=
    { comp_twist := by
        ext u
        have hc₁ : D₁ (H.twist u) = M.twist (D₁ u) := DFunLike.congr_fun h₁.comp_twist u
        have hc₂ : D₂ (H.twist u) = M.twist (D₂ u) := DFunLike.congr_fun h₂.comp_twist u
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, hc₁, hc₂]
      map_mul := fun u v ↦ by
        simp only [LinearMap.add_apply, h₁.map_mul, h₂.map_mul, map_add]
        abel }
  smul_mem' r {D} h :=
    { comp_twist := by
        ext u
        have hc : D (H.twist u) = M.twist (D u) := DFunLike.congr_fun h.comp_twist u
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, hc]
      map_mul := fun u v ↦ by
        simp only [LinearMap.smul_apply, h.map_mul, map_smul]
        module }

/-- Membership characterization for `repAntiDerSubmodule`. -/
@[simp, grind =]
theorem mem_repAntiDerSubmodule_iff (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (k : ℕ) (D : A →ₗ[K] V) :
    D ∈ repAntiDerSubmodule H M ρ k ↔ IsRepAlphaPowAntiDerivation H M ρ k D := Iff.rfl

/-- For a commutative multiplicative Hom-algebra `H`, `α^k`-derivations with values in the
adjoint representation `adjointRep H` coincide with `α^k`-derivations of `H`. -/
theorem isRepAlphaPowDerivation_adjointRep_iff (H : HomAlgebra K A) [H.IsCommutative]
    (k : ℕ) (D : A →ₗ[K] A) :
    IsRepAlphaPowDerivation H H.toHomModule (adjointRep H) k D ↔ IsAlphaPowDerivation H k D := by
  simp only [isRepAlphaPowDerivation_iff, isAlphaPowDerivation_iff, adjointRep_apply]
  refine and_congr_right fun _ ↦ forall₂_congr fun u v ↦ ?_
  rw [HomAlgebra.IsCommutative.mul_comm (H.twistPow k v) (D u), add_comm]

/-- For a commutative multiplicative Hom-algebra `H`, `α^k`-antiderivations with values in the
adjoint representation `adjointRep H` coincide with `α^k`-antiderivations of `H`. -/
theorem isRepAlphaPowAntiDerivation_adjointRep_iff (H : HomAlgebra K A) [H.IsCommutative]
    (k : ℕ) (D : A →ₗ[K] A) :
    IsRepAlphaPowAntiDerivation H H.toHomModule (adjointRep H) k D ↔
      IsAlphaPowAntiDerivation H k D := by
  simp only [isRepAlphaPowAntiDerivation_iff, isAlphaPowAntiDerivation_iff, adjointRep_apply]
  refine and_congr_right fun _ ↦ forall₂_congr fun u v ↦ ?_
  rw [HomAlgebra.IsCommutative.mul_comm (H.twistPow k v) (D u)]
  abel_nf

/-- The inner `α^(k+1)`-antiderivation candidate `v ↦ ρ(α^k(v))(u)` with values in `M` associated
to `u ∈ V`. -/
def innerRepAntiDerivation (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (k : ℕ) (u : V) : A →ₗ[K] V where
  toFun v := ρ.act (H.twistPow k v) u
  map_add' v₁ v₂ := by simp
  map_smul' r v := by simp

/-- Evaluation of `innerRepAntiDerivation`. -/
@[simp, grind =]
theorem innerRepAntiDerivation_apply (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (k : ℕ) (u : V) (v : A) :
    innerRepAntiDerivation H M ρ k u v = ρ.act (H.twistPow k v) u := rfl

/-- When `(V, ρ, φ)` is a representation of a Hom-Jacobi-Jordan algebra `H` and `φ(u) = u`,
`innerRepAntiDerivation H M ρ k u` is an `α^(k+1)`-antiderivation with values in `M`. -/
theorem isRepAlphaPowAntiDerivation_innerRepAntiDerivation {H : HomAlgebra K A}
    {M : HomModule K V} {ρ : HomAlgebra.LeftAction H M} [IsHomJacobiJordanRep H M ρ]
    (k : ℕ) {u : V} (hu : M.twist u = u) :
    IsRepAlphaPowAntiDerivation H M ρ (k + 1) (innerRepAntiDerivation H M ρ k u) where
  comp_twist := by
    ext v
    simp only [LinearMap.comp_apply, innerRepAntiDerivation_apply, ρ.map_twist, hu]
    rw [← H.twistPow_succ_apply, H.twistPow_succ_apply']
  map_mul v w := by
    simp only [innerRepAntiDerivation_apply, H.map_twistPow_mul, H.twistPow_succ_apply]
    conv_lhs => rw [← hu]
    rw [IsHomJacobiJordanRep.mul_twist_apply]

/-- `K`-linear map sending a `φ`-fixed element `u` to `innerRepAntiDerivation H M ρ k u`. -/
def innerRepAntiDerivationHom (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (k : ℕ) :
    LinearMap.eqLocus M.twist LinearMap.id →ₗ[K] (A →ₗ[K] V) where
  toFun u := innerRepAntiDerivation H M ρ k u.1
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by simp
  map_smul' r u := LinearMap.ext fun v ↦ by simp

/-- The `K`-submodule `IADer_{α^(k+1)}(A, V) = {v ↦ ρ(α^k(v))(u) | φ(u) = u}`. -/
def innerRepAntiDerSubmodule (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (k : ℕ) : Submodule K (A →ₗ[K] V) :=
  LinearMap.range (innerRepAntiDerivationHom H M ρ k)

/-- Membership characterization for `innerRepAntiDerSubmodule`. -/
theorem mem_innerRepAntiDerSubmodule_iff (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (k : ℕ) (D : A →ₗ[K] V) :
    D ∈ innerRepAntiDerSubmodule H M ρ k ↔
      ∃ u : V, M.twist u = u ∧ innerRepAntiDerivation H M ρ k u = D := by
  simp only [innerRepAntiDerSubmodule, LinearMap.mem_range, innerRepAntiDerivationHom,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mem_eqLocus, LinearMap.id_coe, id_eq,
    Subtype.exists, exists_prop]

/-- Every inner `α^(k+1)`-antiderivation with values in a representation `M` lies in
`ADer_{α^(k+1)}(A, V)`. -/
theorem innerRepAntiDerSubmodule_le_repAntiDerSubmodule {H : HomAlgebra K A}
    {M : HomModule K V} {ρ : HomAlgebra.LeftAction H M} [IsHomJacobiJordanRep H M ρ]
    (k : ℕ) :
    innerRepAntiDerSubmodule H M ρ k ≤ repAntiDerSubmodule H M ρ (k + 1) := by
  rintro D hD
  rcases (mem_innerRepAntiDerSubmodule_iff H M ρ k D).mp hD with ⟨u, hu, rfl⟩
  exact isRepAlphaPowAntiDerivation_innerRepAntiDerivation k hu

/-- The graded `K`-vector space `Der(A, V) = ⊕_{k ≥ 0} Der_{α^k}(A, V)` of derivations with
values in a representation `(V, ρ, φ)`. -/
abbrev GradedRepDerivation (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) : Type _ :=
  DirectSum ℕ (fun k ↦ repDerSubmodule H M ρ k)

end RepDerivations

end Papers.arxiv_2308_04203
