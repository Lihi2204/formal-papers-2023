module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Yuji
Kobayashi and Sin-Ei Takahasi, "Multipliers and weak multipliers of algebras", arXiv:2301.03735
(v1), https://arxiv.org/abs/2301.03735v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2301_03735/README.md. -/

public import Papers.arxiv_2301_03735.Defs
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Annihilators, Automatic Linearity, and Maps into the Bi-Annihilator

This module formalizes Section 2 (Propositions 2.3, 2.5, 2.6, and Corollary 2.4) of Yuji Kobayashi
and Sin-Ei Takahasi, *Multipliers and weak multipliers of algebras* (`arXiv:2301.03735v1`),
together with explicit counterexamples for Proposition 2.1 on nonlinear maps:

1. **Annihilators**: `leftAnnihilator` ($\mathrm{Ann}_l(A)$), `rightAnnihilator`
   ($\mathrm{Ann}_r(A)$), and `biAnnihilator` ($A_0 = \mathrm{Ann}_l(A) \cap \mathrm{Ann}_r(A)$).
2. **Automatic linearity (Proposition 2.3 and Corollary 2.4)**: if
   $\langle T(A) \rangle \cap A_0 = \{0\}$ then any weak multiplier $T$ is $K$-linear
   (`isLinearMap_of_disjoint_biAnnihilator`); in particular, when $A_0 = \{0\}$, $M'(A) = LM'(A)$
   and $M(A) = LM(A)$ (`weakMultiplierEquivLinearOfBiAnnihilatorEqBot`,
   `multiplierEquivLinearOfBiAnnihilatorEqBot`).
3. **Invariance of annihilators (Proposition 2.5)**: weak multipliers map $\mathrm{Ann}_l(A)$,
   $\mathrm{Ann}_r(A)$, and $A_0$ into themselves.
4. **Maps into $A_0$ and zero algebras (Proposition 2.6)**: any $T : A \to A$ with
   $T(A) \subseteq A_0$ is a weak multiplier, and is a multiplier iff $T(A^2) = \{0\}$; on a zero
   algebra ($xy = 0$), every map is a weak multiplier and is a multiplier iff $T(0) = 0$.
5. **Counterexamples for Proposition 2.1 on nonlinear maps**: `ZeroAlg`, `ZeroPairAlg`, and
   the four disproofs `erratum1_multiplier_not_left_distrib`, `erratum1_multiplier_not_mul_smul`,
   `erratum1_weakMultiplier_not_jordan_left_distrib`, `erratum1_weakMultiplier_not_jordan_identity`.

## Main declarations

- `Papers.arxiv_2301_03735.leftAnnihilator`, `Papers.arxiv_2301_03735.rightAnnihilator`,
  `Papers.arxiv_2301_03735.biAnnihilator`, `Papers.arxiv_2301_03735.mulSquareSet`
- `Papers.arxiv_2301_03735.isLinearMap_of_disjoint_biAnnihilator`,
  `Papers.arxiv_2301_03735.isLinearMap_of_biAnnihilator_eq_bot`,
  `Papers.arxiv_2301_03735.weakMultiplierEquivLinearOfBiAnnihilatorEqBot`,
  `Papers.arxiv_2301_03735.multiplierEquivLinearOfBiAnnihilatorEqBot`
- `Papers.arxiv_2301_03735.mapsTo_leftAnnihilator_of_isWeakMultiplier`,
  `Papers.arxiv_2301_03735.mapsTo_rightAnnihilator_of_isWeakMultiplier`,
  `Papers.arxiv_2301_03735.mapsTo_biAnnihilator_of_isWeakMultiplier`
- `Papers.arxiv_2301_03735.isWeakMultiplier_of_range_le_biAnnihilator`,
  `Papers.arxiv_2301_03735.isMultiplier_iff_of_range_le_biAnnihilator`,
  `Papers.arxiv_2301_03735.isWeakMultiplier_of_mul_eq_zero`,
  `Papers.arxiv_2301_03735.isMultiplier_iff_map_zero_of_mul_eq_zero`
- `Papers.arxiv_2301_03735.ZeroAlg`, `Papers.arxiv_2301_03735.ZeroPairAlg`,
  `Papers.arxiv_2301_03735.erratum1_multiplier_not_left_distrib`,
  `Papers.arxiv_2301_03735.erratum1_multiplier_not_mul_smul`,
  `Papers.arxiv_2301_03735.erratum1_weakMultiplier_not_jordan_left_distrib`,
  `Papers.arxiv_2301_03735.erratum1_weakMultiplier_not_jordan_identity`

## Source correspondence

- `main.tex` (`arXiv:2301.03735v1`):
  - Section 2, Proposition 2.3: `isLinearMap_of_disjoint_biAnnihilator`
  - Section 2, Corollary 2.4: `isLinearMap_of_biAnnihilator_eq_bot`,
    `weakMultiplierEquivLinearOfBiAnnihilatorEqBot`, `multiplierEquivLinearOfBiAnnihilatorEqBot`
  - Section 2, Proposition 2.5: `mapsTo_leftAnnihilator_of_isWeakMultiplier`,
    `mapsTo_rightAnnihilator_of_isWeakMultiplier`, `mapsTo_biAnnihilator_of_isWeakMultiplier`
  - Section 2, Proposition 2.6: `isWeakMultiplier_of_range_le_biAnnihilator`,
    `isMultiplier_iff_of_range_le_biAnnihilator`, `isWeakMultiplier_of_mul_eq_zero`,
    `isMultiplier_iff_map_zero_of_mul_eq_zero`

## Formalization Notes

Proposition 2.1 states that $A^A$ is an associative algebra over $K$ with pointwise addition and
composition and that $M(A)$ and $M'(A)$ are a unital subalgebra and a Jordan subalgebra of $A^A$;
on nonlinear maps composition is only right-distributive over pointwise addition and $M'(A)$ does
not satisfy the Jordan identity in general (`erratum1_*` below). See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2301_03735

/-! ### 1. Annihilators, linearity criteria, and maps into $A_0$ (Propositions 2.3–2.6) -/

section Annihilators

section LeftAnn

variable (K A : Type*) [CommSemiring K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A]

/-- The left annihilator $\mathrm{Ann}_l(A) = \{a \in A \mid \forall x \in A,\, ax = 0\}$. -/
def leftAnnihilator : Submodule K A where
  carrier := {a | ∀ x : A, a * x = 0}
  add_mem' ha hb x := by rw [add_mul, ha x, hb x, add_zero]
  zero_mem' x := zero_mul x
  smul_mem' c a ha x := by rw [smul_mul_assoc, ha x, smul_zero]

/-- Definitional carrier characterization of `leftAnnihilator`. -/
theorem leftAnnihilator_def :
    (leftAnnihilator K A : Set A) = {a | ∀ x : A, a * x = 0} := rfl

variable {K A}

@[simp, grind =]
theorem mem_leftAnnihilator {a : A} :
    a ∈ leftAnnihilator K A ↔ ∀ x : A, a * x = 0 := Iff.rfl

/-- Proposition 2.5 (left): Any weak multiplier maps $\mathrm{Ann}_l(A)$ into
$\mathrm{Ann}_l(A)$. -/
theorem mapsTo_leftAnnihilator_of_isWeakMultiplier {T : A → A} (hT : IsWeakMultiplier T) :
    Set.MapsTo T (leftAnnihilator K A) (leftAnnihilator K A) := by
  intro a ha y
  have ha' : ∀ x : A, a * x = 0 := ha
  rw [← hT a y, ha' (T y)]

end LeftAnn

section RightAnn

variable (K A : Type*) [CommSemiring K] [NonUnitalNonAssocRing A] [Module K A]
  [SMulCommClass K A A]

/-- The right annihilator $\mathrm{Ann}_r(A) = \{a \in A \mid \forall x \in A,\, xa = 0\}$. -/
def rightAnnihilator : Submodule K A where
  carrier := {a | ∀ x : A, x * a = 0}
  add_mem' ha hb x := by rw [mul_add, ha x, hb x, add_zero]
  zero_mem' x := mul_zero x
  smul_mem' c a ha x := by rw [mul_smul_comm, ha x, smul_zero]

/-- Definitional carrier characterization of `rightAnnihilator`. -/
theorem rightAnnihilator_def :
    (rightAnnihilator K A : Set A) = {a | ∀ x : A, x * a = 0} := rfl

variable {K A}

@[simp, grind =]
theorem mem_rightAnnihilator {a : A} :
    a ∈ rightAnnihilator K A ↔ ∀ x : A, x * a = 0 := Iff.rfl

/-- Proposition 2.5 (right): Any weak multiplier maps $\mathrm{Ann}_r(A)$ into
$\mathrm{Ann}_r(A)$. -/
theorem mapsTo_rightAnnihilator_of_isWeakMultiplier {T : A → A} (hT : IsWeakMultiplier T) :
    Set.MapsTo T (rightAnnihilator K A) (rightAnnihilator K A) := by
  intro a ha y
  have ha' : ∀ x : A, x * a = 0 := ha
  rw [hT y a, ha' (T y)]

end RightAnn

variable (K A : Type*) [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- The two-sided annihilator $A_0 = \mathrm{Ann}_l(A) \cap \mathrm{Ann}_r(A)$. -/
def biAnnihilator : Submodule K A :=
  leftAnnihilator K A ⊓ rightAnnihilator K A

/-- Definitional unfolding of `biAnnihilator`. -/
theorem biAnnihilator_def :
    biAnnihilator K A = leftAnnihilator K A ⊓ rightAnnihilator K A := rfl

variable {K A}

@[simp, grind =]
theorem mem_biAnnihilator {a : A} :
    a ∈ biAnnihilator K A ↔ (∀ x : A, a * x = 0) ∧ (∀ x : A, x * a = 0) := Iff.rfl

/-- The set of products $A^2 = \{xy \mid x, y \in A\}$ as defined in Section 2 (not its span). -/
def mulSquareSet (A : Type*) [Mul A] : Set A :=
  {z | ∃ x y : A, x * y = z}

/-- Definitional unfolding of `mulSquareSet`. -/
theorem mulSquareSet_def (A : Type*) [Mul A] :
    mulSquareSet A = {z | ∃ x y : A, x * y = z} := rfl

@[simp, grind =]
theorem mem_mulSquareSet {z : A} : z ∈ mulSquareSet A ↔ ∃ x y : A, x * y = z := Iff.rfl

/-- For any weak multiplier $T$, the additive linearity defect $T(x+y) - T(x) - T(y)$ lies in
$A_0$. -/
theorem weakMultiplier_add_defect_mem_biAnnihilator {T : A → A} (hT : IsWeakMultiplier T)
    (x y : A) : T (x + y) - T x - T y ∈ biAnnihilator K A := by
  rw [mem_biAnnihilator]
  constructor
  · intro z
    rw [sub_mul, sub_mul, ← hT (x + y) z, ← hT x z, ← hT y z, add_mul, add_sub_cancel_left,
      sub_self]
  · intro z
    rw [mul_sub, mul_sub, hT z (x + y), hT z x, hT z y, mul_add, add_sub_cancel_left, sub_self]

/-- For any weak multiplier $T$, the homogeneity defect $T(c \cdot x) - c \cdot T(x)$ lies in
$A_0$. -/
theorem weakMultiplier_smul_defect_mem_biAnnihilator {T : A → A} (hT : IsWeakMultiplier T)
    (c : K) (x : A) : T (c • x) - c • T x ∈ biAnnihilator K A := by
  rw [mem_biAnnihilator]
  constructor
  · intro z
    rw [sub_mul, ← hT (c • x) z, smul_mul_assoc, hT x z, smul_mul_assoc, sub_self]
  · intro z
    rw [mul_sub, hT z (c • x), mul_smul_comm, ← hT z x, mul_smul_comm, sub_self]

/-- Proposition 2.3: A weak multiplier $T$ of $A$ with $\langle T(A)\rangle \cap A_0 = \{0\}$ is
$K$-linear. -/
theorem isLinearMap_of_disjoint_biAnnihilator {T : A → A} (hT : IsWeakMultiplier T)
    (hdisj : Submodule.span K (Set.range T) ⊓ biAnnihilator K A = ⊥) :
    IsLinearMap K T := by
  have hmem : ∀ w, w ∈ Submodule.span K (Set.range T) → w ∈ biAnnihilator K A → w = 0 := by
    intro w h1 h2
    have hbot : w ∈ (⊥ : Submodule K A) := hdisj ▸ ⟨h1, h2⟩
    simpa using hbot
  refine ⟨fun x y ↦ ?_, fun c x ↦ ?_⟩
  · have hsp : T (x + y) - T x - T y ∈ Submodule.span K (Set.range T) :=
      Submodule.sub_mem (Submodule.span K (Set.range T))
        (Submodule.sub_mem (Submodule.span K (Set.range T))
          (Submodule.subset_span (Set.mem_range_self (x + y)))
          (Submodule.subset_span (Set.mem_range_self x)))
        (Submodule.subset_span (Set.mem_range_self y))
    have h0 := hmem _ hsp (weakMultiplier_add_defect_mem_biAnnihilator hT x y)
    rw [sub_sub, sub_eq_zero] at h0
    exact h0
  · have hsp : T (c • x) - c • T x ∈ Submodule.span K (Set.range T) :=
      Submodule.sub_mem (Submodule.span K (Set.range T))
        (Submodule.subset_span (Set.mem_range_self (c • x)))
        (Submodule.smul_mem (Submodule.span K (Set.range T)) c
          (Submodule.subset_span (Set.mem_range_self x)))
    have h0 := hmem _ hsp (weakMultiplier_smul_defect_mem_biAnnihilator hT c x)
    exact sub_eq_zero.mp h0

/-- Corollary 2.4: If $A_0 = \{0\}$, then every weak multiplier of $A$ is $K$-linear. -/
theorem isLinearMap_of_biAnnihilator_eq_bot {T : A → A} (hT : IsWeakMultiplier T)
    (h0 : biAnnihilator K A = ⊥) : IsLinearMap K T :=
  isLinearMap_of_disjoint_biAnnihilator hT (by rw [h0, inf_bot_eq])

/-- Corollary 2.4 ($M'(A) = LM'(A)$): When $A_0 = \{0\}$, `weakMultiplierSubmodule K A` is
linearly isomorphic to `linearWeakMultiplierSubmodule K A` via `FunMap.ofLinearMap`. -/
def weakMultiplierEquivLinearOfBiAnnihilatorEqBot (h0 : biAnnihilator K A = ⊥) :
    weakMultiplierSubmodule K A ≃ₗ[K] linearWeakMultiplierSubmodule K A where
  toFun T := ⟨(isLinearMap_of_biAnnihilator_eq_bot T.2 h0).mk' T.1, T.2⟩
  invFun T := ⟨FunMap.ofLinearMap T.1, T.2⟩
  left_inv T := by apply Subtype.ext; apply FunMap.ext; intro x; rfl
  right_inv T := by apply Subtype.ext; apply LinearMap.ext; intro x; rfl
  map_add' T U := by apply Subtype.ext; apply LinearMap.ext; intro x; rfl
  map_smul' c T := by apply Subtype.ext; apply LinearMap.ext; intro x; rfl

@[simp, grind =]
theorem weakMultiplierEquivLinearOfBiAnnihilatorEqBot_apply (h0 : biAnnihilator K A = ⊥)
    (T : weakMultiplierSubmodule K A) (x : A) :
    (weakMultiplierEquivLinearOfBiAnnihilatorEqBot h0 T : Module.End K A) x = T.1 x := rfl

@[simp, grind =]
theorem weakMultiplierEquivLinearOfBiAnnihilatorEqBot_symm_apply (h0 : biAnnihilator K A = ⊥)
    (T : linearWeakMultiplierSubmodule K A) (x : A) :
    ((weakMultiplierEquivLinearOfBiAnnihilatorEqBot h0).symm T : FunMap A) x = T.1 x := rfl

/-- Corollary 2.4 ($M(A) = LM(A)$): When $A_0 = \{0\}$, `multiplierSubmodule K A` is linearly
isomorphic to `linearMultiplierSubalgebra K A` via `FunMap.ofLinearMap`. -/
def multiplierEquivLinearOfBiAnnihilatorEqBot (h0 : biAnnihilator K A = ⊥) :
    multiplierSubmodule K A ≃ₗ[K] linearMultiplierSubalgebra K A where
  toFun T := ⟨(isLinearMap_of_biAnnihilator_eq_bot T.2.isWeakMultiplier h0).mk' T.1, T.2⟩
  invFun T := ⟨FunMap.ofLinearMap T.1, T.2⟩
  left_inv T := by apply Subtype.ext; apply FunMap.ext; intro x; rfl
  right_inv T := by apply Subtype.ext; apply LinearMap.ext; intro x; rfl
  map_add' T U := by apply Subtype.ext; apply LinearMap.ext; intro x; rfl
  map_smul' c T := by apply Subtype.ext; apply LinearMap.ext; intro x; rfl

@[simp, grind =]
theorem multiplierEquivLinearOfBiAnnihilatorEqBot_apply (h0 : biAnnihilator K A = ⊥)
    (T : multiplierSubmodule K A) (x : A) :
    (multiplierEquivLinearOfBiAnnihilatorEqBot h0 T : Module.End K A) x = T.1 x := rfl

@[simp, grind =]
theorem multiplierEquivLinearOfBiAnnihilatorEqBot_symm_apply (h0 : biAnnihilator K A = ⊥)
    (T : linearMultiplierSubalgebra K A) (x : A) :
    ((multiplierEquivLinearOfBiAnnihilatorEqBot h0).symm T : FunMap A) x = T.1 x := rfl

/-- Proposition 2.5 (two-sided): Any weak multiplier maps $A_0$ into $A_0$. -/
theorem mapsTo_biAnnihilator_of_isWeakMultiplier {T : A → A} (hT : IsWeakMultiplier T) :
    Set.MapsTo T (biAnnihilator K A) (biAnnihilator K A) := fun _ ha ↦
  ⟨mapsTo_leftAnnihilator_of_isWeakMultiplier hT ha.1,
    mapsTo_rightAnnihilator_of_isWeakMultiplier hT ha.2⟩

/-- Proposition 2.6 (weak): Any map $T : A \to A$ with $T(A) \subseteq A_0$ is a weak multiplier. -/
theorem isWeakMultiplier_of_range_le_biAnnihilator {T : A → A}
    (hT : ∀ x, T x ∈ biAnnihilator K A) : IsWeakMultiplier T := fun x y ↦ by
  rw [(hT y).2 x, (hT x).1 y]

/-- Proposition 2.6 (multiplier): A map $T : A \to A$ with $T(A) \subseteq A_0$ is a multiplier iff
$T(A^2) = \{0\}$. -/
theorem isMultiplier_iff_of_range_le_biAnnihilator {T : A → A}
    (hT : ∀ x, T x ∈ biAnnihilator K A) :
    IsMultiplier T ↔ ∀ z ∈ mulSquareSet A, T z = 0 := by
  constructor
  · rintro hM _ ⟨x, y, rfl⟩
    rw [← (hM x y).1, (hT y).2 x]
  · intro h0 x y
    have hxy : T (x * y) = 0 := h0 _ ⟨x, y, rfl⟩
    rw [hxy, (hT y).2 x, (hT x).1 y]
    exact ⟨rfl, rfl⟩

/-- Proposition 2.6 (zero algebra, weak): If $A$ is a zero algebra ($xy = 0$ for all $x, y$), every
mapping $T : A \to A$ is a weak multiplier. -/
theorem isWeakMultiplier_of_mul_eq_zero (hmul : ∀ x y : A, x * y = 0) (T : A → A) :
    IsWeakMultiplier T := fun x y ↦ by
  rw [hmul, hmul]

/-- Proposition 2.6 (zero algebra, multiplier): If $A$ is a zero algebra, a mapping $T : A \to A$ is
a multiplier iff $T(0) = 0$. -/
theorem isMultiplier_iff_map_zero_of_mul_eq_zero (hmul : ∀ x y : A, x * y = 0) (T : A → A) :
    IsMultiplier T ↔ T 0 = 0 := by
  constructor
  · intro hM
    have h := (hM 0 0).1
    simpa [hmul 0 0] using h.symm
  · intro h0 x y
    rw [hmul, hmul, hmul, h0]
    exact ⟨rfl, rfl⟩

end Annihilators

/-! ### 2. Zero algebras and Proposition 2.1 counterexamples (Erratum 1) -/

section PropTwoOneErratum

/-- The 1-dimensional zero algebra $K_0$ over $K$ with multiplication $x \cdot y = 0$. -/
@[ext]
structure ZeroAlg (K : Type*) where
  /-- The underlying scalar coordinate. -/
  val : K

namespace ZeroAlg

variable {K : Type*}

instance [Zero K] : Zero (ZeroAlg K) := ⟨⟨0⟩⟩
instance [Add K] : Add (ZeroAlg K) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance [Neg K] : Neg (ZeroAlg K) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance [Sub K] : Sub (ZeroAlg K) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance [SMul K K] : SMul K (ZeroAlg K) := ⟨fun c x ↦ ⟨c • x.val⟩⟩
instance [Zero K] : Mul (ZeroAlg K) := ⟨fun _ _ ↦ ⟨0⟩⟩

@[simp, grind =] theorem val_zero [Zero K] : (0 : ZeroAlg K).val = 0 := rfl
@[simp, grind =] theorem val_add [Add K] (x y : ZeroAlg K) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem val_neg [Neg K] (x : ZeroAlg K) : (-x).val = -x.val := rfl
@[simp, grind =] theorem val_sub [Sub K] (x y : ZeroAlg K) : (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem val_smul [SMul K K] (c : K) (x : ZeroAlg K) :
    (c • x).val = c • x.val := rfl
@[simp, grind =] theorem mul_eq_zero [Zero K] (x y : ZeroAlg K) : x * y = 0 := rfl

instance [AddCommGroup K] : NonUnitalRing (ZeroAlg K) where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm _ _ := by ext; simp [add_comm]
  neg_add_cancel _ := by ext; simp
  sub_eq_add_neg _ _ := by ext; simp [sub_eq_add_neg]
  mul_assoc _ _ _ := rfl
  left_distrib _ _ _ := by ext; simp
  right_distrib _ _ _ := by ext; simp
  zero_mul _ := rfl
  mul_zero _ := rfl

instance [CommRing K] : Module K (ZeroAlg K) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [mul_add]
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp

instance [CommRing K] : IsScalarTower K (ZeroAlg K) (ZeroAlg K) where
  smul_assoc _ _ _ := by ext; simp

instance [CommRing K] : SMulCommClass K (ZeroAlg K) (ZeroAlg K) where
  smul_comm _ _ _ := by ext; simp

end ZeroAlg

/-- The 2-dimensional zero algebra over $K$ with multiplication $x \cdot y = 0$. -/
@[ext]
structure ZeroPairAlg (K : Type*) where
  /-- First coordinate. -/
  fst : K
  /-- Second coordinate. -/
  snd : K

namespace ZeroPairAlg

variable {K : Type*}

instance [Zero K] : Zero (ZeroPairAlg K) := ⟨⟨0, 0⟩⟩
instance [Add K] : Add (ZeroPairAlg K) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance [Neg K] : Neg (ZeroPairAlg K) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance [Sub K] : Sub (ZeroPairAlg K) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance [SMul K K] : SMul K (ZeroPairAlg K) := ⟨fun c x ↦ ⟨c • x.fst, c • x.snd⟩⟩
instance [Zero K] : Mul (ZeroPairAlg K) := ⟨fun _ _ ↦ 0⟩

@[simp, grind =] theorem fst_zero [Zero K] : (0 : ZeroPairAlg K).fst = 0 := rfl
@[simp, grind =] theorem snd_zero [Zero K] : (0 : ZeroPairAlg K).snd = 0 := rfl
@[simp, grind =] theorem fst_add [Add K] (x y : ZeroPairAlg K) :
    (x + y).fst = x.fst + y.fst := rfl
@[simp, grind =] theorem snd_add [Add K] (x y : ZeroPairAlg K) :
    (x + y).snd = x.snd + y.snd := rfl
@[simp, grind =] theorem fst_neg [Neg K] (x : ZeroPairAlg K) : (-x).fst = -x.fst := rfl
@[simp, grind =] theorem snd_neg [Neg K] (x : ZeroPairAlg K) : (-x).snd = -x.snd := rfl
@[simp, grind =] theorem fst_sub [Sub K] (x y : ZeroPairAlg K) :
    (x - y).fst = x.fst - y.fst := rfl
@[simp, grind =] theorem snd_sub [Sub K] (x y : ZeroPairAlg K) :
    (x - y).snd = x.snd - y.snd := rfl
@[simp, grind =] theorem fst_smul [SMul K K] (c : K) (x : ZeroPairAlg K) :
    (c • x).fst = c • x.fst := rfl
@[simp, grind =] theorem snd_smul [SMul K K] (c : K) (x : ZeroPairAlg K) :
    (c • x).snd = c • x.snd := rfl
@[simp, grind =] theorem mul_eq_zero [Zero K] (x y : ZeroPairAlg K) : x * y = 0 := rfl

instance [AddCommGroup K] : NonUnitalRing (ZeroPairAlg K) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  mul_assoc _ _ _ := rfl
  left_distrib _ _ _ := by ext <;> simp
  right_distrib _ _ _ := by ext <;> simp
  zero_mul _ := rfl
  mul_zero _ := rfl

instance [CommRing K] : Module K (ZeroPairAlg K) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

instance [CommRing K] : IsScalarTower K (ZeroPairAlg K) (ZeroPairAlg K) where
  smul_assoc _ _ _ := by ext <;> simp

instance [CommRing K] : SMulCommClass K (ZeroPairAlg K) (ZeroPairAlg K) where
  smul_comm _ _ _ := by ext <;> simp

end ZeroPairAlg

/-- Erratum 1 (Proposition 2.1): Over every field $K$, composition on $M(A)$ fails left
distributivity over pointwise addition (demonstrated on the 2-dimensional associative zero algebra
`ZeroPairAlg K`). -/
theorem erratum1_multiplier_not_left_distrib (K : Type*) [Field K] :
    ∃ T U V : multiplierSubmodule K (ZeroPairAlg K),
      (T : FunMap (ZeroPairAlg K)) * ((U : FunMap (ZeroPairAlg K)) + V) ≠
        (T : FunMap (ZeroPairAlg K)) * U + (T : FunMap (ZeroPairAlg K)) * V := by
  let Tf : FunMap (ZeroPairAlg K) := ⟨fun x ↦ ⟨x.fst * x.snd, 0⟩⟩
  let Uf : FunMap (ZeroPairAlg K) := ⟨fun x ↦ ⟨x.fst, 0⟩⟩
  let Vf : FunMap (ZeroPairAlg K) := ⟨fun x ↦ ⟨0, x.fst⟩⟩
  have hT : IsMultiplier Tf :=
    (isMultiplier_iff_map_zero_of_mul_eq_zero (fun _ _ ↦ rfl) Tf).mpr (by ext <;> simp [Tf])
  have hU : IsMultiplier Uf :=
    (isMultiplier_iff_map_zero_of_mul_eq_zero (fun _ _ ↦ rfl) Uf).mpr (by ext <;> simp [Uf])
  have hV : IsMultiplier Vf :=
    (isMultiplier_iff_map_zero_of_mul_eq_zero (fun _ _ ↦ rfl) Vf).mpr (by ext <;> simp [Vf])
  refine ⟨⟨Tf, hT⟩, ⟨Uf, hU⟩, ⟨Vf, hV⟩, fun heq ↦ ?_⟩
  have h1 := congrArg (fun f : FunMap (ZeroPairAlg K) ↦ (f ⟨1, 0⟩).fst) heq
  simp [Tf, Uf, Vf] at h1

/-- Erratum 1 (Proposition 2.1): Over any field $K$ with `2 ≠ 0`, composition on $M(A)$ fails left
scalar compatibility $T \cdot (c \cdot U) = c \cdot (T \cdot U)$ in general. -/
theorem erratum1_multiplier_not_mul_smul (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    ∃ T U : multiplierSubmodule K (ZeroAlg K),
      (T : FunMap (ZeroAlg K)) * ((2 : K) • (U : FunMap (ZeroAlg K))) ≠
        (2 : K) • ((T : FunMap (ZeroAlg K)) * U) := by
  classical
  let Tf : FunMap (ZeroAlg K) := ⟨fun x ↦ if x.val = 2 then ⟨1⟩ else 0⟩
  let Uf : FunMap (ZeroAlg K) := ⟨fun x ↦ x⟩
  have hT : IsMultiplier Tf :=
    (isMultiplier_iff_map_zero_of_mul_eq_zero (fun _ _ ↦ rfl) Tf).mpr (by
      change (if (0 : K) = 2 then (⟨1⟩ : ZeroAlg K) else 0) = 0
      rw [ite_eq_right_iff]
      intro h
      exact False.elim (h2 h.symm))
  have hU : IsMultiplier Uf := isMultiplier_id
  refine ⟨⟨Tf, hT⟩, ⟨Uf, hU⟩, fun heq ↦ ?_⟩
  have h1 := congrArg (fun f : FunMap (ZeroAlg K) ↦ (f ⟨1⟩).val) heq
  have h21 : (1 : K) ≠ 2 := by
    intro h
    have h01 : (1 : K) = 0 := by linear_combination -h
    exact one_ne_zero h01
  simp only [Tf, Uf, FunMap.mul_apply, FunMap.smul_apply, FunMap.mk_apply, ZeroAlg.val_smul,
    smul_eq_mul, mul_one, ↓reduceIte, h21, ZeroAlg.val_zero, mul_zero] at h1
  exact one_ne_zero h1

/-- Erratum 1 (Proposition 2.1): Over every field $K$, the anticommutator product
`FunMap.jordanMul` on $M'(A)$ fails distributivity over pointwise addition. -/
theorem erratum1_weakMultiplier_not_jordan_left_distrib (K : Type*) [Field K] :
    ∃ T U V : weakMultiplierSubmodule K (ZeroPairAlg K),
      FunMap.jordanMul (T : FunMap (ZeroPairAlg K)) ((U : FunMap (ZeroPairAlg K)) + V) ≠
        FunMap.jordanMul (T : FunMap (ZeroPairAlg K)) U +
          FunMap.jordanMul (T : FunMap (ZeroPairAlg K)) V := by
  let Tf : FunMap (ZeroPairAlg K) := ⟨fun x ↦ ⟨x.fst * x.snd, 0⟩⟩
  let Uf : FunMap (ZeroPairAlg K) := ⟨fun x ↦ ⟨x.fst, 0⟩⟩
  let Vf : FunMap (ZeroPairAlg K) := ⟨fun x ↦ ⟨0, x.fst⟩⟩
  have hT : IsWeakMultiplier Tf := isWeakMultiplier_of_mul_eq_zero (fun _ _ ↦ rfl) Tf
  have hU : IsWeakMultiplier Uf := isWeakMultiplier_of_mul_eq_zero (fun _ _ ↦ rfl) Uf
  have hV : IsWeakMultiplier Vf := isWeakMultiplier_of_mul_eq_zero (fun _ _ ↦ rfl) Vf
  refine ⟨⟨Tf, hT⟩, ⟨Uf, hU⟩, ⟨Vf, hV⟩, fun heq ↦ ?_⟩
  have h1 := congrArg (fun f : FunMap (ZeroPairAlg K) ↦ (f ⟨1, 0⟩).fst) heq
  simp [Tf, Uf, Vf] at h1

/-- Erratum 1 (Proposition 2.1): Over any field $K$ with `2 ≠ 0`, $M'(A)$ fails the Jordan
identity $((T \circ T) \circ U) \circ T = (T \circ T) \circ (U \circ T)$ under `FunMap.jordanMul`
in general. -/
theorem erratum1_weakMultiplier_not_jordan_identity (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    ∃ T U : weakMultiplierSubmodule K (ZeroAlg K),
      FunMap.jordanMul
          (FunMap.jordanMul (FunMap.jordanMul (T : FunMap (ZeroAlg K)) T) U) T ≠
        FunMap.jordanMul (FunMap.jordanMul (T : FunMap (ZeroAlg K)) T)
          (FunMap.jordanMul U T) := by
  classical
  let Tf : FunMap (ZeroAlg K) := ⟨fun x ↦ if x.val = 1 then ⟨1⟩ else 0⟩
  let Uf : FunMap (ZeroAlg K) := ⟨fun _ ↦ ⟨1⟩⟩
  have hT : IsWeakMultiplier Tf := isWeakMultiplier_of_mul_eq_zero (fun _ _ ↦ rfl) Tf
  have hU : IsWeakMultiplier Uf := isWeakMultiplier_of_mul_eq_zero (fun _ _ ↦ rfl) Uf
  refine ⟨⟨Tf, hT⟩, ⟨Uf, hU⟩, fun heq ↦ ?_⟩
  have h0 := congrArg (fun f : FunMap (ZeroAlg K) ↦ (f 0).val) heq
  have h12 : (2 : K) ≠ 1 := by
    intro h
    have h01 : (1 : K) = 0 := by linear_combination h
    exact one_ne_zero h01
  have h13 : (3 : K) ≠ 1 := by
    intro h
    have h02 : (2 : K) = 0 := by linear_combination h
    exact h2 h02
  have h23 : (3 : K) ≠ 2 := by
    intro h
    have h01 : (1 : K) = 0 := by linear_combination h
    exact one_ne_zero h01
  have hTf0 : Tf 0 = 0 := by ext; simp [Tf]
  have hTf1 : Tf ⟨1⟩ = ⟨1⟩ := by ext; simp [Tf]
  have hTf2 : Tf ⟨2⟩ = 0 := by ext; simp [Tf, h12]
  have hTf3 : Tf ⟨3⟩ = 0 := by ext; simp [Tf, h13]
  have hTT_one : FunMap.jordanMul Tf Tf ⟨1⟩ = ⟨2⟩ := by
    ext
    simp only [FunMap.jordanMul_apply, hTf1, ZeroAlg.val_add]
    ring
  have hTT_two : FunMap.jordanMul Tf Tf ⟨2⟩ = 0 := by
    ext
    simp only [FunMap.jordanMul_apply, hTf2, hTf0, ZeroAlg.val_zero, add_zero]
  have hUT_any : ∀ z : ZeroAlg K, FunMap.jordanMul Uf Tf z = ⟨2⟩ := fun z ↦ by
    ext
    simp only [FunMap.jordanMul_apply, Uf, FunMap.mk_apply, hTf1, ZeroAlg.val_add]
    ring
  have hTTU_any : ∀ z : ZeroAlg K,
      FunMap.jordanMul (FunMap.jordanMul Tf Tf) Uf z = ⟨3⟩ := fun z ↦ by
    change FunMap.jordanMul Tf Tf (Uf z) + Uf (FunMap.jordanMul Tf Tf z) = ⟨3⟩
    have hUf1 : Uf z = ⟨1⟩ := rfl
    have hUf2 : Uf (FunMap.jordanMul Tf Tf z) = ⟨1⟩ := rfl
    rw [hUf1, hTT_one, hUf2]
    ext
    simp only [ZeroAlg.val_add]
    ring
  have hL : (FunMap.jordanMul (FunMap.jordanMul Tf Tf) Uf (Tf 0)).val +
      (Tf (FunMap.jordanMul (FunMap.jordanMul Tf Tf) Uf 0)).val = 3 := by
    rw [hTTU_any (Tf 0), hTTU_any 0, hTf3]
    simp
  have hR : (FunMap.jordanMul Tf Tf (FunMap.jordanMul Uf Tf 0)).val +
      (FunMap.jordanMul Uf Tf (FunMap.jordanMul Tf Tf 0)).val = 2 := by
    rw [hUT_any 0, hUT_any (FunMap.jordanMul Tf Tf 0), hTT_two]
    simp
  change (FunMap.jordanMul (FunMap.jordanMul Tf Tf) Uf (Tf 0)).val +
      (Tf (FunMap.jordanMul (FunMap.jordanMul Tf Tf) Uf 0)).val =
    (FunMap.jordanMul Tf Tf (FunMap.jordanMul Uf Tf 0)).val +
      (FunMap.jordanMul Uf Tf (FunMap.jordanMul Tf Tf 0)).val at h0
  rw [hL, hR] at h0
  exact h23 h0

end PropTwoOneErratum

end Papers.arxiv_2301_03735
