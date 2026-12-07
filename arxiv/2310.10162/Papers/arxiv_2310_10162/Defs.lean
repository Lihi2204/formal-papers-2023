module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Polujan, Enes Pasalic, Sadmir
   Kudin, Fengrong Zhang, "Bent functions satisfying the dual bent condition and permutations
   with the $(\mathcal{A}_m)$ property", arXiv:2310.10162, https://arxiv.org/abs/2310.10162.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.TraceBridge

/-!
# Core Definitions: Bent 4-Concatenation, Dual Bent Condition, $(\mathcal{A}_m)$, and $(P_1)$

This module defines the paper-specific objects of Polujan, Pasalic, Kudin, and Zhang,
*Bent functions satisfying the dual bent condition and permutations with the $(\mathcal{A}_m)$
property* (`arXiv:2310.10162v1`), inside `namespace Papers.«arxiv-2310.10162»` on canonical
`ZMod 2`, `Fin n → ZMod 2`, and finite-field carriers from `Mathlib` and `PaperLib`:

1. **Vectorial second-derivative property $(P_1)$ and component linear-structure conditions**:
   `HasPropertyP1`, `HasStrongPropertyP1`, `hasPropertyP1_iff_hasPropP1Star`,
   `HasNoComponentLinearStructure`, and `HasNoComponentLinearStructureField`.
2. **Canonical 4-concatenation and the dual bent condition**:
   `splitLastTwo`, `concat4` (Eq. (1.1)), `walshHadamardInt_concat4`, and
   `isBentZMod2_concat4_iff` ([HPZ2019, Theorem III.1]).
3. **The $(\mathcal{A}_m)$ property on additive groups and finite fields**:
   `HasAmProperty`, `HasAmProperty.pi4`, `HasAmProperty.congr`, and `HasAmProperty.toVecPerm`.
4. **Homogeneous algebraic degree and linear Boolean functions**:
   `IsHomogeneousOfDegree`, `IsWeaklyHomogeneousOfDegree`, `IsLinearZMod`, `coeff_anfPoly`, and
   `isLinearZMod_iff_isWeaklyHomogeneous_one`.

Shared Boolean derivative, Walsh–Hadamard, bent duality, extended-affine equivalence,
Maiorana–McFarland, finite-field trace, and Dillon $\mathcal{M}$-subspace definitions are imported
from `PaperLib.Combinatorics.BooleanFunction.DirectionalDerivative`,
`PaperLib.Combinatorics.BooleanFunction.MaioranaMcFarland`, and
`PaperLib.Combinatorics.BooleanFunction.TraceBridge`.

## Main declarations

- `Papers.«arxiv-2310.10162».HasPropertyP1`, `Papers.«arxiv-2310.10162».HasStrongPropertyP1`,
  `Papers.«arxiv-2310.10162».hasPropertyP1_iff_hasPropP1Star`,
  `Papers.«arxiv-2310.10162».HasNoComponentLinearStructure`,
  `Papers.«arxiv-2310.10162».HasNoComponentLinearStructureField`: Definition 2 and component
  linear-structure conditions.
- `Papers.«arxiv-2310.10162».splitLastTwo`, `Papers.«arxiv-2310.10162».concat4`,
  `Papers.«arxiv-2310.10162».walshHadamardInt_concat4`,
  `Papers.«arxiv-2310.10162».isBentZMod2_concat4_iff`: 4-concatenation (Eq. (1.1)) and
  the dual bent condition.
- `Papers.«arxiv-2310.10162».HasAmProperty`, `Papers.«arxiv-2310.10162».HasAmProperty.pi4`,
  `Papers.«arxiv-2310.10162».HasAmProperty.congr`,
  `Papers.«arxiv-2310.10162».HasAmProperty.toVecPerm`: Definition 1 ($(\mathcal{A}_m)$ property).
- `Papers.«arxiv-2310.10162».IsHomogeneousOfDegree`,
  `Papers.«arxiv-2310.10162».IsWeaklyHomogeneousOfDegree`,
  `Papers.«arxiv-2310.10162».IsLinearZMod`,
  `Papers.«arxiv-2310.10162».isLinearZMod_iff_isWeaklyHomogeneous_one`: homogeneous ANF degree and
  linearity characterization.

## Source correspondence

`final_v3_dual-bent_CCDS-BFA_submission.tex` (`arXiv:2310.10162v1`):

- Section 1.1: homogeneous algebraic degree (`IsHomogeneousOfDegree`,
  `IsWeaklyHomogeneousOfDegree`, `IsLinearZMod`).
- Section 1.2: 4-concatenation (Eq. (1.1)), dual bent condition
  ([HPZ2019, Theorem III.1]), and Definition 1 (`HasAmProperty`).
- Section 3: Definition 2 (`HasPropertyP1`, `HasStrongPropertyP1`) and component linear-structure
  conditions (`HasNoComponentLinearStructure`, `HasNoComponentLinearStructureField`).
-/

public section

namespace Papers.arxiv_2310_10162

open BooleanFunction Finset

/-! ### 1. Characteristic-Two Helpers, Property $(P_1)$, and Component Linear Structures -/

section PropertyP1

/-- In any `ZMod 2`-module, adding any element to itself yields `0`. -/
lemma zmod2_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) :
    v + v = 0 := by
  rw [← two_smul (ZMod 2) v]
  change (0 : ZMod 2) • v = 0
  exact zero_smul (ZMod 2) v

/-- In any `ZMod 2`-module, `x + y = 0` holds if and only if `x = y`. -/
lemma zmod2_add_eq_zero_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {x y : V} :
    x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (· + y) h
    rw [add_assoc, zmod2_add_self, add_zero, zero_add] at h1
    exact h1
  · rintro rfl
    exact zmod2_add_self x

/-- **Property $(P_1)$** (functional form of Definition 2): a mapping $\pi : V \to W$ satisfies
$(P_1)$ if for all distinct nonzero $v, w \in V$ (equivalently, linearly independent pairs over
$\mathbb{F}_2$ by `BooleanFunction.linearIndependent_pair_zmod2_iff`), the second derivative
$D_v D_w \pi$ is not identically zero. -/
@[expose]
def HasPropertyP1 {V W : Type*} [AddCommGroup V] [AddCommGroup W] (π : V → W) : Prop :=
  ∀ v w : V, v ≠ 0 → w ≠ 0 → v ≠ w → ∃ y : V, secondDeriv v w π y ≠ 0

/-- Definitional unfolding of `HasPropertyP1`. -/
lemma hasPropertyP1_def {V W : Type*} [AddCommGroup V] [AddCommGroup W] (π : V → W) :
    HasPropertyP1 π =
      (∀ v w : V, v ≠ 0 → w ≠ 0 → v ≠ w → ∃ y : V, secondDeriv v w π y ≠ 0) := by rfl

@[simp, grind =]
lemma hasPropertyP1_iff {V W : Type*} [AddCommGroup V] [AddCommGroup W] {π : V → W} :
    HasPropertyP1 π ↔
      ∀ v w : V, v ≠ 0 → w ≠ 0 → v ≠ w → ∃ y : V, secondDeriv v w π y ≠ 0 := by rfl

/-- Over an $\mathbb{F}_2$-vector space, `HasPropertyP1` is equivalent to the canonical
`BooleanFunction.HasPropP1Star` predicate. -/
lemma hasPropertyP1_iff_hasPropP1Star {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] {π : V → W} :
    HasPropertyP1 π ↔ HasPropP1Star π := by
  rw [hasPropP1Star_iff_forall_ne, hasPropertyP1_iff]
  refine forall₅_congr fun v w _ _ _ ↦ ?_
  constructor
  · rintro ⟨y, hy⟩ h0
    exact hy (congrFun h0 y)
  · intro hne
    by_contra! h0
    exact hne (funext h0)

/-- **Strong (pointwise) property $(P_1)$** (Definition 2): for all distinct nonzero
$v, w \in V$, $D_v D_w \pi(y) \ne 0$ for every $y \in V$. -/
@[expose]
def HasStrongPropertyP1 {V W : Type*} [AddCommGroup V] [AddCommGroup W] (π : V → W) : Prop :=
  ∀ v w : V, v ≠ 0 → w ≠ 0 → v ≠ w → ∀ y : V, secondDeriv v w π y ≠ 0

/-- Definitional unfolding of `HasStrongPropertyP1`. -/
lemma hasStrongPropertyP1_def {V W : Type*} [AddCommGroup V] [AddCommGroup W] (π : V → W) :
    HasStrongPropertyP1 π =
      (∀ v w : V, v ≠ 0 → w ≠ 0 → v ≠ w → ∀ y : V, secondDeriv v w π y ≠ 0) := by rfl

@[simp, grind =]
lemma hasStrongPropertyP1_iff {V W : Type*} [AddCommGroup V] [AddCommGroup W] {π : V → W} :
    HasStrongPropertyP1 π ↔
      ∀ v w : V, v ≠ 0 → w ≠ 0 → v ≠ w → ∀ y : V, secondDeriv v w π y ≠ 0 := by rfl

/-- Strong $(P_1)$ implies $(P_1)$. -/
lemma HasStrongPropertyP1.hasPropertyP1 {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    {π : V → W} (h : HasStrongPropertyP1 π) : HasPropertyP1 π := by
  exact fun v w hv hw hvw ↦ ⟨0, h v w hv hw hvw 0⟩

/-- Every nonzero component `y ↦ c · F(y)` of `F : (Fin m → ZMod 2) → (Fin m → ZMod 2)` admits
no nonzero linear structures. -/
@[expose]
def HasNoComponentLinearStructure {m : ℕ} (F : (Fin m → ZMod 2) → (Fin m → ZMod 2)) : Prop :=
  ∀ c : Fin m → ZMod 2, c ≠ 0 → HasNoNonzeroLinearStructures (fun y ↦ dotProduct c (F y))

/-- Definitional unfolding of `HasNoComponentLinearStructure`. -/
lemma hasNoComponentLinearStructure_def {m : ℕ} (F : (Fin m → ZMod 2) → (Fin m → ZMod 2)) :
    HasNoComponentLinearStructure F =
      (∀ c : Fin m → ZMod 2, c ≠ 0 → HasNoNonzeroLinearStructures (fun y ↦ dotProduct c (F y))) :=
  rfl

@[simp, grind =]
lemma hasNoComponentLinearStructure_iff {m : ℕ} {F : (Fin m → ZMod 2) → (Fin m → ZMod 2)} :
    HasNoComponentLinearStructure F ↔
      ∀ c : Fin m → ZMod 2, c ≠ 0 → HasNoNonzeroLinearStructures (fun y ↦ dotProduct c (F y)) :=
  Iff.rfl

/-- Finite-field version: every nonzero component `y ↦ Tr(c * G(y))` of `G : F → F` admits no
nonzero linear structures. -/
@[expose]
def HasNoComponentLinearStructureField {F : Type*} [Field F] [Algebra (ZMod 2) F] (G : F → F) :
    Prop :=
  ∀ c : F, c ≠ 0 → HasNoNonzeroLinearStructures (fun y ↦ Algebra.trace (ZMod 2) F (c * G y))

/-- Definitional unfolding of `HasNoComponentLinearStructureField`. -/
lemma hasNoComponentLinearStructureField_def {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (G : F → F) :
    HasNoComponentLinearStructureField G =
      (∀ c : F, c ≠ 0 →
        HasNoNonzeroLinearStructures (fun y ↦ Algebra.trace (ZMod 2) F (c * G y))) :=
  rfl

@[simp, grind =]
lemma hasNoComponentLinearStructureField_iff {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {G : F → F} :
    HasNoComponentLinearStructureField G ↔
      ∀ c : F, c ≠ 0 →
        HasNoNonzeroLinearStructures (fun y ↦ Algebra.trace (ZMod 2) F (c * G y)) :=
  Iff.rfl

end PropertyP1

/-! ### 2. Canonical 4-Concatenation and the Dual Bent Condition -/

section Concat4AndDualBent

/-- Split a vector $z \in \mathbb{F}_2^{n+2}$ into its first $n$ coordinates and last two bits
$(z_{n+1}, z_{n+2})$ as a linear equivalence. -/
@[expose]
def splitLastTwo (n : ℕ) :
    (Fin (n + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) × ZMod 2 × ZMod 2 where
  toFun z := (fun i ↦ z (Fin.castAdd 2 i), z (Fin.natAdd n 0), z (Fin.natAdd n 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := Fin.addCases p.1 ![p.2.1, p.2.2]
  left_inv z := by
    ext i
    refine Fin.addCases (fun j ↦ by simp) (fun j ↦ ?_) i
    fin_cases j <;> simp
  right_inv p := by
    rcases p with ⟨x, y₁, y₂⟩
    refine Prod.ext (funext fun i ↦ by simp) (Prod.ext ?_ ?_) <;> simp

@[simp, grind =]
lemma splitLastTwo_apply (n : ℕ) (z : Fin (n + 2) → ZMod 2) :
    splitLastTwo n z = (fun i ↦ z (Fin.castAdd 2 i), z (Fin.natAdd n 0), z (Fin.natAdd n 1)) :=
  rfl

/-- Unfolding of `(splitLastTwo n).symm` into `Fin.addCases`. Kept untagged so `simp` normalizes
`concat4 ... ((splitLastTwo n).symm ...)` via `concat4_symm_*` without `simpNF` overlap. -/
lemma splitLastTwo_symm_apply (n : ℕ) (x : Fin n → ZMod 2) (y₁ y₂ : ZMod 2) :
    (splitLastTwo n).symm (x, y₁, y₂) = Fin.addCases x ![y₁, y₂] := rfl

/-- Dot product decomposition across `splitLastTwo`. -/
lemma dotProduct_splitLastTwo_symm {n : ℕ} (a x : Fin n → ZMod 2) (a₁ a₂ y₁ y₂ : ZMod 2) :
    dotProduct ((splitLastTwo n).symm (a, a₁, a₂)) ((splitLastTwo n).symm (x, y₁, y₂)) =
      dotProduct a x + a₁ * y₁ + a₂ * y₂ := by
  simp only [splitLastTwo_symm_apply, dotProduct, Fin.sum_univ_add, Fin.sum_univ_two,
    Fin.addCases_left, Fin.addCases_right, Matrix.cons_val_zero, Matrix.cons_val_one, add_assoc]

/-- Canonical 4-concatenation $f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4 \in
\mathcal{B}_{n+2}$ of four Boolean functions $f_1, f_2, f_3, f_4 \in \mathcal{B}_n$, matching
Equation (1.1) (`final_v3_dual-bent_CCDS-BFA_submission.tex:197`). -/
@[expose]
def concat4 {n : ℕ} (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (z : Fin (n + 2) → ZMod 2) : ZMod 2 :=
  let p := splitLastTwo n z
  f₁ p.1 + p.2.1 * (f₁ p.1 + f₃ p.1) + p.2.2 * (f₁ p.1 + f₂ p.1) +
    p.2.1 * p.2.2 * (f₁ p.1 + f₂ p.1 + f₃ p.1 + f₄ p.1)

/-- Definitional unfolding of `concat4`. -/
lemma concat4_def {n : ℕ} (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (z : Fin (n + 2) → ZMod 2) :
    concat4 f₁ f₂ f₃ f₄ z =
      let p := splitLastTwo n z
      f₁ p.1 + p.2.1 * (f₁ p.1 + f₃ p.1) + p.2.2 * (f₁ p.1 + f₂ p.1) +
        p.2.1 * p.2.2 * (f₁ p.1 + f₂ p.1 + f₃ p.1 + f₄ p.1) := rfl

@[simp, grind =]
lemma concat4_symm_zero_zero {n : ℕ} (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) :
    concat4 f₁ f₂ f₃ f₄ ((splitLastTwo n).symm (x, 0, 0)) = f₁ x := by
  simp [concat4]

@[simp, grind =]
lemma concat4_symm_zero_one {n : ℕ} (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) :
    concat4 f₁ f₂ f₃ f₄ ((splitLastTwo n).symm (x, 0, 1)) = f₂ x := by
  simp only [concat4, LinearEquiv.apply_symm_apply, zero_mul, add_zero, one_mul]
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

@[simp, grind =]
lemma concat4_symm_one_zero {n : ℕ} (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) :
    concat4 f₁ f₂ f₃ f₄ ((splitLastTwo n).symm (x, 1, 0)) = f₃ x := by
  simp only [concat4, LinearEquiv.apply_symm_apply, one_mul, zero_mul, mul_zero, add_zero]
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

@[simp, grind =]
lemma concat4_symm_one_one {n : ℕ} (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) :
    concat4 f₁ f₂ f₃ f₄ ((splitLastTwo n).symm (x, 1, 1)) = f₄ x := by
  simp only [concat4, LinearEquiv.apply_symm_apply, one_mul]
  have h :
      f₁ x + (f₁ x + f₃ x) + (f₁ x + f₂ x) + (f₁ x + f₂ x + f₃ x + f₄ x) =
        ((f₁ x + f₁ x) + (f₁ x + f₁ x)) + (f₂ x + f₂ x) + (f₃ x + f₃ x) + f₄ x := by
    ring
  rw [h]
  simp [CharTwo.add_self_eq_zero]

/-- Exact Walsh–Hadamard transform of a 4-concatenation:
$W_{f_1 \| f_2 \| f_3 \| f_4}(a, a_1, a_2) = W_{f_1}(a) + (-1)^{a_2} W_{f_2}(a) +
(-1)^{a_1} W_{f_3}(a) + (-1)^{a_1 + a_2} W_{f_4}(a)$. -/
theorem walshHadamardInt_concat4 {n : ℕ} (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (a : Fin n → ZMod 2) (a₁ a₂ : ZMod 2) :
    walshHadamardInt (concat4 f₁ f₂ f₃ f₄) ((splitLastTwo n).symm (a, a₁, a₂)) =
      walshHadamardInt f₁ a +
        zmod2SignInt a₂ * walshHadamardInt f₂ a +
        zmod2SignInt a₁ * walshHadamardInt f₃ a +
        zmod2SignInt (a₁ + a₂) * walshHadamardInt f₄ a := by
  rw [walshHadamardInt_def, ← Equiv.sum_comp (splitLastTwo n).symm.toEquiv,
    Fintype.sum_prod_type]
  have hinner : ∀ x : Fin n → ZMod 2,
      (∑ p : ZMod 2 × ZMod 2,
          zmod2SignInt (concat4 f₁ f₂ f₃ f₄ ((splitLastTwo n).symm.toEquiv (x, p)) +
            dotProduct ((splitLastTwo n).symm (a, a₁, a₂))
              ((splitLastTwo n).symm.toEquiv (x, p)))) =
        zmod2SignInt (f₁ x + dotProduct a x) +
          zmod2SignInt a₂ * zmod2SignInt (f₂ x + dotProduct a x) +
          zmod2SignInt a₁ * zmod2SignInt (f₃ x + dotProduct a x) +
          zmod2SignInt (a₁ + a₂) * zmod2SignInt (f₄ x + dotProduct a x) := by
    intro x
    rw [Fintype.sum_prod_type]
    have hz2 : ∀ g : ZMod 2 → ℤ, (∑ y : ZMod 2, g y) = g 0 + g 1 := fun g ↦ by
      have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [h, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp only [LinearEquiv.coe_toEquiv]
    rw [hz2, hz2, hz2]
    simp only [concat4_symm_zero_zero, concat4_symm_zero_one, concat4_symm_one_zero,
      concat4_symm_one_one, dotProduct_splitLastTwo_symm, mul_zero, mul_one, add_zero]
    have h1 : zmod2SignInt (f₂ x + (dotProduct a x + a₂)) =
        zmod2SignInt a₂ * zmod2SignInt (f₂ x + dotProduct a x) := by
      rw [← zmod2SignInt_add]; congr 1; ring
    have h2 : zmod2SignInt (f₃ x + (dotProduct a x + a₁)) =
        zmod2SignInt a₁ * zmod2SignInt (f₃ x + dotProduct a x) := by
      rw [← zmod2SignInt_add]; congr 1; ring
    have h3 : zmod2SignInt (f₄ x + (dotProduct a x + a₁ + a₂)) =
        zmod2SignInt (a₁ + a₂) * zmod2SignInt (f₄ x + dotProduct a x) := by
      rw [← zmod2SignInt_add]; congr 1; ring
    rw [h1, h2, h3]
    ring
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, walshHadamardInt_def]

private lemma zmod2_four_signs_abs_eq_two_iff (d₁ d₂ d₃ d₄ : ZMod 2) :
    (∀ a₁ a₂ : ZMod 2,
      |zmod2SignInt d₁ + zmod2SignInt a₂ * zmod2SignInt d₂ +
        zmod2SignInt a₁ * zmod2SignInt d₃ +
        zmod2SignInt (a₁ + a₂) * zmod2SignInt d₄| = 2) ↔
      d₁ + d₂ + d₃ + d₄ = 1 := by
  fin_cases d₁ <;> fin_cases d₂ <;> fin_cases d₃ <;> fin_cases d₄ <;> decide

/-- **Dual bent condition** ([HPZ2019, Theorem III.1]): for four bent functions
$f_1, f_2, f_3, f_4$ on $\mathbb{F}_2^{2m}$, their 4-concatenation
$f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4$ on $\mathbb{F}_2^{2(m+1)}$ is bent if and
only if $f_1^* + f_2^* + f_3^* + f_4^* = 1$ identically. -/
theorem isBentZMod2_concat4_iff {m : ℕ}
    {f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (h₁ : IsBentZMod2 f₁) (h₂ : IsBentZMod2 f₂) (h₃ : IsBentZMod2 f₃) (h₄ : IsBentZMod2 f₄) :
    IsBentZMod2 (n := 2 * (m + 1)) (concat4 f₁ f₂ f₃ f₄) ↔
      ∀ a : Fin (2 * m) → ZMod 2,
        bentDualZMod2 f₁ a + bentDualZMod2 f₂ a + bentDualZMod2 f₃ a + bentDualZMod2 f₄ a = 1 := by
  rw [isBentZMod2_even_iff_abs_eq (m := m + 1)]
  have hpos : (0 : ℤ) < 2 ^ m := by positivity
  have hpow : (2 : ℤ) ^ (m + 1) = (2 : ℤ) ^ m * 2 := by rw [pow_succ]
  have hiff_all :
      (∀ z : Fin (2 * m + 2) → ZMod 2,
          |walshHadamardInt (concat4 f₁ f₂ f₃ f₄) z| = 2 ^ (m + 1)) ↔
        ∀ (a : Fin (2 * m) → ZMod 2) (a₁ a₂ : ZMod 2),
          |walshHadamardInt (concat4 f₁ f₂ f₃ f₄) ((splitLastTwo (2 * m)).symm (a, a₁, a₂))| =
            2 ^ (m + 1) := by
    constructor
    · intro h a a₁ a₂; exact h _
    · intro h z
      rw [← (splitLastTwo (2 * m)).symm_apply_apply z]
      exact h _ _ _
  change (∀ z : Fin (2 * m + 2) → ZMod 2,
      |walshHadamardInt (concat4 f₁ f₂ f₃ f₄) z| = 2 ^ (m + 1)) ↔ _
  rw [hiff_all]
  refine forall_congr' fun a ↦ ?_
  rw [← zmod2_four_signs_abs_eq_two_iff]
  refine forall_congr' fun a₁ ↦ forall_congr' fun a₂ ↦ ?_
  rw [walshHadamardInt_concat4,
    walshHadamardInt_eq_two_pow_mul_zmod2SignInt_bentDualZMod2 h₁ a,
    walshHadamardInt_eq_two_pow_mul_zmod2SignInt_bentDualZMod2 h₂ a,
    walshHadamardInt_eq_two_pow_mul_zmod2SignInt_bentDualZMod2 h₃ a,
    walshHadamardInt_eq_two_pow_mul_zmod2SignInt_bentDualZMod2 h₄ a]
  have hfac :
      (2 : ℤ) ^ m * zmod2SignInt (bentDualZMod2 f₁ a) +
          zmod2SignInt a₂ * ((2 : ℤ) ^ m * zmod2SignInt (bentDualZMod2 f₂ a)) +
          zmod2SignInt a₁ * ((2 : ℤ) ^ m * zmod2SignInt (bentDualZMod2 f₃ a)) +
          zmod2SignInt (a₁ + a₂) * ((2 : ℤ) ^ m * zmod2SignInt (bentDualZMod2 f₄ a)) =
        (2 : ℤ) ^ m * (zmod2SignInt (bentDualZMod2 f₁ a) +
          zmod2SignInt a₂ * zmod2SignInt (bentDualZMod2 f₂ a) +
          zmod2SignInt a₁ * zmod2SignInt (bentDualZMod2 f₃ a) +
          zmod2SignInt (a₁ + a₂) * zmod2SignInt (bentDualZMod2 f₄ a)) := by
    ring
  rw [hfac, abs_mul, abs_of_pos hpos, hpow]
  exact mul_right_inj' hpos.ne'

end Concat4AndDualBent

/-! ### 3. The $(\mathcal{A}_m)$ Property on Additive Groups and Finite Fields -/

section AmProperty

/-- **The $(\mathcal{A}_m)$ property** (Definition 1, [Mesnager 2014]): three permutations
$\pi_1, \pi_2, \pi_3$ of an additive group $V$ satisfy $(\mathcal{A}_m)$ if their pointwise sum
$\pi_4 = \pi_1 + \pi_2 + \pi_3$ is a permutation of $V$ whose inverse equals
$\pi_1^{-1} + \pi_2^{-1} + \pi_3^{-1}$. -/
@[expose]
def HasAmProperty {V : Type*} [AddCommGroup V] (π₁ π₂ π₃ : Equiv.Perm V) : Prop :=
  ∃ π₄ : Equiv.Perm V,
    (∀ y : V, π₄ y = π₁ y + π₂ y + π₃ y) ∧
    (∀ x : V, π₄.symm x = π₁.symm x + π₂.symm x + π₃.symm x)

/-- Definitional unfolding of `HasAmProperty`. -/
lemma hasAmProperty_def {V : Type*} [AddCommGroup V] (π₁ π₂ π₃ : Equiv.Perm V) :
    HasAmProperty π₁ π₂ π₃ =
      ∃ π₄ : Equiv.Perm V,
        (∀ y : V, π₄ y = π₁ y + π₂ y + π₃ y) ∧
        (∀ x : V, π₄.symm x = π₁.symm x + π₂.symm x + π₃.symm x) := by rfl

@[simp, grind =]
lemma hasAmProperty_iff {V : Type*} [AddCommGroup V] {π₁ π₂ π₃ : Equiv.Perm V} :
    HasAmProperty π₁ π₂ π₃ ↔
      ∃ π₄ : Equiv.Perm V,
        (∀ y : V, π₄ y = π₁ y + π₂ y + π₃ y) ∧
        (∀ x : V, π₄.symm x = π₁.symm x + π₂.symm x + π₃.symm x) := by rfl

/-- Extract the fourth permutation $\pi_4 = \pi_1 + \pi_2 + \pi_3$ from `HasAmProperty`. -/
noncomputable def HasAmProperty.pi4 {V : Type*} [AddCommGroup V]
    {π₁ π₂ π₃ : Equiv.Perm V} (h : HasAmProperty π₁ π₂ π₃) : Equiv.Perm V :=
  h.choose

@[simp, grind =]
lemma HasAmProperty.pi4_apply {V : Type*} [AddCommGroup V]
    {π₁ π₂ π₃ : Equiv.Perm V} (h : HasAmProperty π₁ π₂ π₃) (y : V) :
    h.pi4 y = π₁ y + π₂ y + π₃ y := by
  exact h.choose_spec.1 y

@[simp, grind =]
lemma HasAmProperty.pi4_symm_apply {V : Type*} [AddCommGroup V]
    {π₁ π₂ π₃ : Equiv.Perm V} (h : HasAmProperty π₁ π₂ π₃) (x : V) :
    h.pi4.symm x = π₁.symm x + π₂.symm x + π₃.symm x := by
  exact h.choose_spec.2 x

/-- Transport `HasAmProperty` across an additive equivalence $e : V \simeq+ W$. -/
lemma HasAmProperty.congr {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (e : V ≃+ W) {π₁ π₂ π₃ : Equiv.Perm V} (h : HasAmProperty π₁ π₂ π₃) :
    HasAmProperty (e.toEquiv.permCongr π₁) (e.toEquiv.permCongr π₂) (e.toEquiv.permCongr π₃) := by
  refine ⟨e.toEquiv.permCongr h.pi4, fun y ↦ ?_, fun x ↦ ?_⟩
  · change e (h.pi4 (e.symm y)) = e (π₁ (e.symm y)) + e (π₂ (e.symm y)) + e (π₃ (e.symm y))
    rw [h.pi4_apply, map_add, map_add]
  · change e (h.pi4.symm (e.symm x)) =
      e (π₁.symm (e.symm x)) + e (π₂.symm (e.symm x)) + e (π₃.symm (e.symm x))
    rw [h.pi4_symm_apply, map_add, map_add]

/-- `BooleanFunction.fieldPermToVecPerm` preserves `HasAmProperty`. -/
lemma HasAmProperty.toVecPerm {m : ℕ} {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (B : Module.Basis (Fin m) (ZMod 2) F)
    {π₁ π₂ π₃ : Equiv.Perm F} (h : HasAmProperty π₁ π₂ π₃) :
    HasAmProperty (fieldPermToVecPerm B π₁) (fieldPermToVecPerm B π₂)
      (fieldPermToVecPerm B π₃) := by
  refine ⟨fieldPermToVecPerm B h.pi4, fun y ↦ ?_, fun x ↦ ?_⟩
  · simp only [fieldPermToVecPerm_apply, h.pi4_apply, map_add]
  · simp only [fieldPermToVecPerm_symm_apply, h.pi4_symm_apply, map_add]

end AmProperty

/-! ### 4. Homogeneous Algebraic Degree and Linear Boolean Functions -/

section HomogeneousANF

/-- A Boolean function $f : (\mathrm{Fin}\,n \to \mathrm{ZMod}\,2) \to \mathrm{ZMod}\,2$ is
*homogeneous of algebraic degree $d$* if every nonzero monomial in its ANF has degree $d$ and at
least one such monomial is present. -/
@[expose]
def IsHomogeneousOfDegree {n : ℕ} (d : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  (∃ S : Finset (Fin n), S.card = d ∧ anfCoeff f S ≠ 0) ∧
    ∀ S : Finset (Fin n), anfCoeff f S ≠ 0 → S.card = d

/-- Definitional unfolding of `IsHomogeneousOfDegree`. -/
lemma isHomogeneousOfDegree_def {n : ℕ} (d : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) :
    IsHomogeneousOfDegree d f =
      ((∃ S : Finset (Fin n), S.card = d ∧ anfCoeff f S ≠ 0) ∧
        ∀ S : Finset (Fin n), anfCoeff f S ≠ 0 → S.card = d) := by rfl

@[simp, grind =]
lemma isHomogeneousOfDegree_iff {n : ℕ} {d : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} :
    IsHomogeneousOfDegree d f ↔
      (∃ S : Finset (Fin n), S.card = d ∧ anfCoeff f S ≠ 0) ∧
        ∀ S : Finset (Fin n), anfCoeff f S ≠ 0 → S.card = d := by rfl

/-- A Boolean function is *weakly homogeneous of degree $d$* (either zero or homogeneous of
degree $d$) if every nonzero ANF coefficient occurs at a monomial of cardinality $d$. -/
@[expose]
def IsWeaklyHomogeneousOfDegree {n : ℕ} (d : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ S : Finset (Fin n), anfCoeff f S ≠ 0 → S.card = d

/-- Definitional unfolding of `IsWeaklyHomogeneousOfDegree`. -/
lemma isWeaklyHomogeneousOfDegree_def {n : ℕ} (d : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) :
    IsWeaklyHomogeneousOfDegree d f = ∀ S : Finset (Fin n), anfCoeff f S ≠ 0 → S.card = d := by
  rfl

@[simp, grind =]
lemma isWeaklyHomogeneousOfDegree_iff {n : ℕ} {d : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} :
    IsWeaklyHomogeneousOfDegree d f ↔ ∀ S : Finset (Fin n), anfCoeff f S ≠ 0 → S.card = d := by
  rfl

/-- Homogeneous of degree $d$ implies weakly homogeneous of degree $d$. -/
lemma IsHomogeneousOfDegree.weakly {n d : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsHomogeneousOfDegree d f) : IsWeaklyHomogeneousOfDegree d f := by
  exact hf.2

/-- A Boolean function $s : (\mathrm{Fin}\,n \to \mathrm{ZMod}\,2) \to \mathrm{ZMod}\,2$ is
*linear* if $s(z) = a \cdot z$ for some $a \in \mathbb{F}_2^n$. -/
@[expose]
def IsLinearZMod {n : ℕ} (s : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∃ a : Fin n → ZMod 2, ∀ z : Fin n → ZMod 2, s z = dotProduct a z

/-- Definitional unfolding of `IsLinearZMod`. -/
lemma isLinearZMod_def {n : ℕ} (s : (Fin n → ZMod 2) → ZMod 2) :
    IsLinearZMod s = ∃ a : Fin n → ZMod 2, ∀ z : Fin n → ZMod 2, s z = dotProduct a z := by rfl

@[simp, grind =]
lemma isLinearZMod_iff {n : ℕ} {s : (Fin n → ZMod 2) → ZMod 2} :
    IsLinearZMod s ↔ ∃ a : Fin n → ZMod 2, ∀ z : Fin n → ZMod 2, s z = dotProduct a z := by rfl

private lemma finset_sum_single_apply_nat {n : ℕ} (U : Finset (Fin n)) (j : Fin n) :
    (∑ k ∈ U, Finsupp.single k (1 : ℕ)) j = if j ∈ U then 1 else 0 := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert k U hk ih =>
    rw [Finset.sum_insert hk, Finsupp.add_apply, ih]
    by_cases hjk : j = k
    · subst hjk; simp [hk]
    · simp [hjk]

private lemma prod_mvX_eq_monomial {n : ℕ} (S : Finset (Fin n)) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))) =
      MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i 1) 1 := by
  induction S using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert j T hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

/-- The monomial coefficient of `BooleanFunction.anfPoly f` at `∑ i ∈ S, Finsupp.single i 1` is
`BooleanFunction.anfCoeff f S`. -/
lemma coeff_anfPoly {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (S : Finset (Fin n)) :
    (anfPoly f).coeff (∑ i ∈ S, Finsupp.single i 1) = anfCoeff f S := by
  rw [anfPoly_def, MvPolynomial.coeff_sum]
  refine (Finset.sum_eq_single S (fun T _ hTS ↦ ?_) (fun h ↦ absurd (Finset.mem_univ S) h)).trans ?_
  · rw [prod_mvX_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    have hne : ∑ i ∈ T, Finsupp.single i (1 : ℕ) ≠ ∑ i ∈ S, Finsupp.single i (1 : ℕ) := by
      intro heq; apply hTS; ext j
      have hj := DFunLike.congr_fun heq j
      rw [finset_sum_single_apply_nat, finset_sum_single_apply_nat] at hj
      split_ifs at hj with h1 h2 h2 <;> simp_all
    simp [hne]
  · rw [prod_mvX_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    simp

/-- Characterization of linear Boolean functions via ANF coefficients: $s$ is linear if and only if
every nonzero ANF monomial of $s$ has cardinality $1$. -/
theorem isLinearZMod_iff_isWeaklyHomogeneous_one {n : ℕ}
    (s : (Fin n → ZMod 2) → ZMod 2) :
    IsLinearZMod s ↔ IsWeaklyHomogeneousOfDegree 1 s := by
  constructor
  · rintro ⟨a, ha⟩ S hS
    have hpoly : anfPoly s = ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i := by
      have hml1 : IsMultilinearPoly (∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i) := by
        intro m hm j
        rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨i, _, hmi⟩
        have hsub : (MvPolynomial.C (a i) * MvPolynomial.X i :
            MvPolynomial (Fin n) (ZMod 2)).support ⊆ {Finsupp.single i 1} := by
          rw [MvPolynomial.C_mul_X_eq_monomial]
          exact MvPolynomial.support_monomial_subset
        have hmeq := Finset.mem_singleton.mp (hsub hmi)
        subst hmeq
        by_cases hji : j = i
        · subst hji; simp
        · simp [Finsupp.single_eq_of_ne hji]
      refine eq_of_isMultilinearPoly_of_eval_eq (isMultilinearPoly_anfPoly s) hml1 fun x ↦ ?_
      rw [eval_anfPoly, ha x, map_sum, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ by simp
    rw [← coeff_anfPoly, hpoly, MvPolynomial.coeff_sum] at hS
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial] at hi
    split_ifs at hi with hmeq
    · have hS_eq : S = {i} := by
        ext j
        have hj := DFunLike.congr_fun hmeq j
        rw [finset_sum_single_apply_nat] at hj
        by_cases hji : j = i
        · subst j
          simp only [Finsupp.single_eq_same, Finset.mem_singleton, iff_true] at hj ⊢
          by_cases hmem : i ∈ S
          · exact hmem
          · simp [hmem] at hj
        · simp only [Finsupp.single_eq_of_ne hji, Finset.mem_singleton, hji, iff_false] at hj ⊢
          by_cases hmem : j ∈ S
          · simp [hmem] at hj
          · exact hmem
      rw [hS_eq, Finset.card_singleton]
    · exact absurd rfl hi
  · intro hdeg
    refine ⟨fun i ↦ anfCoeff s {i}, fun z ↦ ?_⟩
    rw [← eval_anfPoly s z, anfPoly_def, map_sum, dotProduct]
    have hfilt :
        (∑ S : Finset (Fin n),
            MvPolynomial.eval z (MvPolynomial.C (anfCoeff s S) * ∏ i ∈ S, MvPolynomial.X i)) =
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S ↦ S.card = 1),
            MvPolynomial.eval z (MvPolynomial.C (anfCoeff s S) * ∏ i ∈ S, MvPolynomial.X i) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hSnot ↦ ?_
      have hcard_ne : S.card ≠ 1 :=
        fun h1 ↦ hSnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, h1⟩)
      have hzero : anfCoeff s S = 0 := by by_contra hne; exact hcard_ne (hdeg S hne)
      simp [hzero]
    rw [hfilt]
    refine (Finset.sum_bij (fun (i : Fin n) _ ↦ ({i} : Finset (Fin n)))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_singleton i⟩)
      (fun _ _ _ _ h ↦ Finset.singleton_injective h)
      (fun S hS ↦ by
        rcases Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2 with ⟨i, rfl⟩
        exact ⟨i, Finset.mem_univ i, rfl⟩)
      (fun i _ ↦ by simp)).symm

end HomogeneousANF

end Papers.arxiv_2310_10162
