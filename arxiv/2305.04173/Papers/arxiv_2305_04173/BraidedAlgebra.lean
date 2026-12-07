module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahico Saito, Emanuele Zappala,
   "Yang-Baxter Hochschild Cohomology", arXiv:2305.04173v5, https://arxiv.org/abs/2305.04173v5.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Bilinear

import Mathlib.Algebra.Algebra.Prod

/-!
# Braided Algebras and Tensor-Leg Calculus

This module formalizes the foundational algebraic structures of Masahico Saito and Emanuele
Zappala, *Yang-Baxter Hochschild Cohomology* (`arXiv:2305.04173v5`), under standard Lean axioms:

1. **Tensor-leg operators** on $V^{\otimes 2}$, $V^{\otimes 3}$, and $V^{\otimes 4}$ over a
   commutative ring $k$: `T2`, `T3`, `T4`, `leg12`, `leg23`, `mul12`, `mul23`, `leg12_4`,
   `leg23_4`, `leg34_4`, `mul12_4`, `mul23_4`, `mul34_4`, `map12_4`, `map23_4`, `assoc31`,
   pure-tensor evaluation lemmas, extensionality (`ext2`, `ext3`, `ext4`), and leg-commutation
   identities.
2. **$\mathrm{YI}$, $\mathrm{IY}$, and braided algebras**: `IsAssociativeMul`, `IsYangBaxter`,
   `IsYICond`, `IsIYCond`, `YIAlgebra`, `IYAlgebra`, `BraidedAlgebra`, forgetful projections
   `BraidedAlgebra.toYIAlgebra` and `BraidedAlgebra.toIYAlgebra`, and algebra constructors
   `BraidedAlgebra.ofNonUnitalAlgebra` and `BraidedAlgebra.ofAlgebra`.
3. **Homomorphisms and isomorphisms**: `BraidedAlgHom`, `BraidedAlgEquiv`, and
   `BraidedAlgEquiv.ofBijective`.
4. **Braided multiplication**: `BraidedAlgebra.braidedMul` ($V_R = (V, \mu \circ R, R)$) and
   `BraidedAlgebra.iteratedBraidedMul` ($V_{R^n} = (V, \mu \circ R^n, R)$), verifying
   associativity and both $\mathrm{YI}$ and $\mathrm{IY}$ compatibility laws.
5. **Canonical constructors**: `flipBraidedAlgebra` on any commutative $k$-algebra with tensor-flip
   braiding, and `zeroMulBraidedAlgebra` for any Yang–Baxter operator with zero multiplication.

## Source correspondence

- `YBHoch_arXiv_v3.tex`, Section 2:
  - Yang–Baxter equation and Definition 2.1:
    `IsAssociativeMul`, `IsYangBaxter`, `IsYICond`, `IsIYCond`, `YIAlgebra`, `IYAlgebra`,
    `BraidedAlgebra`, `BraidedAlgebra.toYIAlgebra`, `BraidedAlgebra.toIYAlgebra`,
    `BraidedAlgebra.ofNonUnitalAlgebra`, `BraidedAlgebra.ofAlgebra`
  - Definition 2.2: `BraidedAlgHom`, `BraidedAlgEquiv`,
    `BraidedAlgEquiv.ofBijective`
- `YBHoch_arXiv_v3.tex`, Section 4:
  - Braided multiplication $V_R$ and iterated braided multiplication $V_{R^n}$:
    `BraidedAlgebra.braidedMul`, `BraidedAlgebra.iteratedBraidedMul`

## Formalization Notes

None.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2305_04173

section TensorLegs

/-- Two-fold tensor power $V \otimes_k V$. -/
abbrev T2 (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] := V ⊗[k] V

/-- Left-associated three-fold tensor power $(V \otimes_k V) \otimes_k V$. -/
abbrev T3 (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] := (V ⊗[k] V) ⊗[k] V

/-- Left-associated four-fold tensor power $((V \otimes_k V) \otimes_k V) \otimes_k V$. -/
abbrev T4 (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] :=
  ((V ⊗[k] V) ⊗[k] V) ⊗[k] V

/-- Reassociation equivalence between `T4 k V = ((V ⊗[k] V) ⊗[k] V) ⊗[k] V` and
`V ⊗[k] T3 k V = V ⊗[k] ((V ⊗[k] V) ⊗[k] V)`. -/
def assoc31 (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] :
    T4 k V ≃ₗ[k] V ⊗[k] T3 k V :=
  (TensorProduct.assoc k (V ⊗[k] V) V V).trans
    ((TensorProduct.assoc k V V (V ⊗[k] V)).trans
      ((TensorProduct.assoc k V V V).symm.lTensor V))

@[simp]
theorem assoc31_tmul (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (x y z w : V) :
    assoc31 k V (((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w) = x ⊗ₜ[k] ((y ⊗ₜ[k] z) ⊗ₜ[k] w) :=
  rfl

@[simp]
theorem assoc31_symm_tmul (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    (x y z w : V) :
    (assoc31 k V).symm (x ⊗ₜ[k] ((y ⊗ₜ[k] z) ⊗ₜ[k] w)) = ((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w :=
  rfl

variable {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Extensionality for $k$-linear maps out of `T2 k V` on pure tensors $x \otimes_k y$. -/
theorem ext2 {f g : T2 k V →ₗ[k] W}
    (h : ∀ x y : V, f (x ⊗ₜ[k] y) = g (x ⊗ₜ[k] y)) : f = g :=
  TensorProduct.ext' h

/-- Extensionality for $k$-linear maps out of `T3 k V` on pure tensors
$(x \otimes_k y) \otimes_k z$. -/
theorem ext3 {f g : T3 k V →ₗ[k] W}
    (h : ∀ x y z : V, f ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = g ((x ⊗ₜ[k] y) ⊗ₜ[k] z)) : f = g := by
  apply TensorProduct.ext'
  intro xy z
  induction xy using TensorProduct.inductionOn with
  | tmul x y => exact h x y z
  | add a b ha hb => simp [TensorProduct.add_tmul, ha, hb]

/-- Extensionality for $k$-linear maps out of `T4 k V` on pure tensors
$((x \otimes_k y) \otimes_k z) \otimes_k w$. -/
theorem ext4 {f g : T4 k V →ₗ[k] W}
    (h : ∀ x y z w : V,
      f (((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w) = g (((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w)) : f = g := by
  apply TensorProduct.ext'
  intro xyz w
  induction xyz using TensorProduct.inductionOn with
  | tmul xy z =>
    induction xy using TensorProduct.inductionOn with
    | tmul x y => exact h x y z w
    | add a b ha hb => simp [TensorProduct.add_tmul, ha, hb]
  | add a b ha hb => simp [TensorProduct.add_tmul, ha, hb]

/-- Application of $R : V^{\otimes 2} \to_k V^{\otimes 2}$ to the first two tensor legs
$(R \otimes \mathbb{1}) : V^{\otimes 3} \to_k V^{\otimes 3}$. -/
def leg12 (R : T2 k V →ₗ[k] T2 k V) : T3 k V →ₗ[k] T3 k V :=
  R.rTensor V

/-- Application of $R : V^{\otimes 2} \to_k V^{\otimes 2}$ to the last two tensor legs
$(\mathbb{1} \otimes R) : V^{\otimes 3} \to_k V^{\otimes 3}$. -/
def leg23 (R : T2 k V →ₗ[k] T2 k V) : T3 k V →ₗ[k] T3 k V :=
  (TensorProduct.assoc k V V V).symm.toLinearMap ∘ₗ
    R.lTensor V ∘ₗ (TensorProduct.assoc k V V V).toLinearMap

/-- Multiplication on the first two tensor legs
$(\mu \otimes \mathbb{1}) : V^{\otimes 3} \to_k V^{\otimes 2}$. -/
def mul12 (μ : T2 k V →ₗ[k] V) : T3 k V →ₗ[k] T2 k V :=
  μ.rTensor V

/-- Multiplication on the last two tensor legs
$(\mathbb{1} \otimes \mu) : V^{\otimes 3} \to_k V^{\otimes 2}$. -/
def mul23 (μ : T2 k V →ₗ[k] V) : T3 k V →ₗ[k] T2 k V :=
  μ.lTensor V ∘ₗ (TensorProduct.assoc k V V V).toLinearMap

/-- Application of $R$ to legs $(1, 2)$ of `T4 k V`:
$(R \otimes \mathbb{1}^{\otimes 2}) : V^{\otimes 4} \to_k V^{\otimes 4}$. -/
def leg12_4 (R : T2 k V →ₗ[k] T2 k V) : T4 k V →ₗ[k] T4 k V :=
  (leg12 R).rTensor V

/-- Application of $R$ to legs $(2, 3)$ of `T4 k V`:
$(\mathbb{1} \otimes R \otimes \mathbb{1}) : V^{\otimes 4} \to_k V^{\otimes 4}$. -/
def leg23_4 (R : T2 k V →ₗ[k] T2 k V) : T4 k V →ₗ[k] T4 k V :=
  (leg23 R).rTensor V

/-- Application of $R$ to legs $(3, 4)$ of `T4 k V`:
$(\mathbb{1}^{\otimes 2} \otimes R) : V^{\otimes 4} \to_k V^{\otimes 4}$. -/
def leg34_4 (R : T2 k V →ₗ[k] T2 k V) : T4 k V →ₗ[k] T4 k V :=
  (TensorProduct.assoc k (V ⊗[k] V) V V).symm.toLinearMap ∘ₗ
    R.lTensor (V ⊗[k] V) ∘ₗ (TensorProduct.assoc k (V ⊗[k] V) V V).toLinearMap

/-- Multiplication on legs $(1, 2)$ of `T4 k V`:
$(\mu \otimes \mathbb{1}^{\otimes 2}) : V^{\otimes 4} \to_k V^{\otimes 3}$. -/
def mul12_4 (μ : T2 k V →ₗ[k] V) : T4 k V →ₗ[k] T3 k V :=
  (mul12 μ).rTensor V

/-- Multiplication on legs $(2, 3)$ of `T4 k V`:
$(\mathbb{1} \otimes \mu \otimes \mathbb{1}) : V^{\otimes 4} \to_k V^{\otimes 3}$. -/
def mul23_4 (μ : T2 k V →ₗ[k] V) : T4 k V →ₗ[k] T3 k V :=
  (mul23 μ).rTensor V

/-- Multiplication on legs $(3, 4)$ of `T4 k V`:
$(\mathbb{1}^{\otimes 2} \otimes \mu) : V^{\otimes 4} \to_k V^{\otimes 3}$. -/
def mul34_4 (μ : T2 k V →ₗ[k] V) : T4 k V →ₗ[k] T3 k V :=
  μ.lTensor (V ⊗[k] V) ∘ₗ (TensorProduct.assoc k (V ⊗[k] V) V V).toLinearMap

/-- Embedding of a $3$-to-$2$ linear map $\alpha : V^{\otimes 3} \to_k V^{\otimes 2}$ into
legs $(1, 2, 3)$ of `T4 k V`: $(\alpha \otimes \mathbb{1}) : V^{\otimes 4} \to_k V^{\otimes 3}$. -/
def map12_4 (α : T3 k V →ₗ[k] T2 k V) : T4 k V →ₗ[k] T3 k V :=
  α.rTensor V

/-- Embedding of a $3$-to-$2$ linear map $\alpha : V^{\otimes 3} \to_k V^{\otimes 2}$ into
legs $(2, 3, 4)$ of `T4 k V`: $(\mathbb{1} \otimes \alpha) : V^{\otimes 4} \to_k V^{\otimes 3}$. -/
def map23_4 (α : T3 k V →ₗ[k] T2 k V) : T4 k V →ₗ[k] T3 k V :=
  (TensorProduct.assoc k V V V).symm.toLinearMap ∘ₗ
    α.lTensor V ∘ₗ (assoc31 k V).toLinearMap

/-- Embedding of a $3$-to-$3$ linear map $\beta : V^{\otimes 3} \to_k V^{\otimes 3}$ into
legs $(1, 2, 3)$ of `T4 k V`: $(\beta \otimes \mathbb{1}) : V^{\otimes 4} \to_k V^{\otimes 4}$. -/
def end123_4 (β : T3 k V →ₗ[k] T3 k V) : T4 k V →ₗ[k] T4 k V :=
  β.rTensor V

/-- Embedding of a $3$-to-$3$ linear map $\beta : V^{\otimes 3} \to_k V^{\otimes 3}$ into
legs $(2, 3, 4)$ of `T4 k V`: $(\mathbb{1} \otimes \beta) : V^{\otimes 4} \to_k V^{\otimes 4}$. -/
def end234_4 (β : T3 k V →ₗ[k] T3 k V) : T4 k V →ₗ[k] T4 k V :=
  (assoc31 k V).symm.toLinearMap ∘ₗ β.lTensor V ∘ₗ (assoc31 k V).toLinearMap

/-- Embedding of a $3$-to-$1$ linear map $\gamma : V^{\otimes 3} \to_k V$ into
legs $(1, 2, 3)$ of `T4 k V`: $(\gamma \otimes \mathbb{1}) : V^{\otimes 4} \to_k V^{\otimes 2}$. -/
def eval123_4 (γ : T3 k V →ₗ[k] V) : T4 k V →ₗ[k] T2 k V :=
  γ.rTensor V

/-- Embedding of a $3$-to-$1$ linear map $\gamma : V^{\otimes 3} \to_k V$ into
legs $(2, 3, 4)$ of `T4 k V`: $(\mathbb{1} \otimes \gamma) : V^{\otimes 4} \to_k V^{\otimes 2}$. -/
def eval234_4 (γ : T3 k V →ₗ[k] V) : T4 k V →ₗ[k] T2 k V :=
  γ.lTensor V ∘ₗ (assoc31 k V).toLinearMap

@[simp]
theorem leg12_tmul (R : T2 k V →ₗ[k] T2 k V) (x y z : V) :
    leg12 R ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = R (x ⊗ₜ[k] y) ⊗ₜ[k] z :=
  rfl

@[simp]
theorem leg23_tmul (R : T2 k V →ₗ[k] T2 k V) (x y z : V) :
    leg23 R ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = (TensorProduct.assoc k V V V).symm (x ⊗ₜ[k] R (y ⊗ₜ[k] z)) :=
  rfl

@[simp]
theorem mul12_tmul (μ : T2 k V →ₗ[k] V) (x y z : V) :
    mul12 μ ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = μ (x ⊗ₜ[k] y) ⊗ₜ[k] z :=
  rfl

@[simp]
theorem mul23_tmul (μ : T2 k V →ₗ[k] V) (x y z : V) :
    mul23 μ ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = x ⊗ₜ[k] μ (y ⊗ₜ[k] z) :=
  rfl

@[simp]
theorem leg12_4_tmul (R : T2 k V →ₗ[k] T2 k V) (x y z w : V) :
    leg12_4 R (((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w) = (R (x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w :=
  rfl

@[simp]
theorem leg23_4_tmul (R : T2 k V →ₗ[k] T2 k V) (x y z w : V) :
    leg23_4 R (((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w) =
      (TensorProduct.assoc k V V V).symm (x ⊗ₜ[k] R (y ⊗ₜ[k] z)) ⊗ₜ[k] w :=
  rfl

@[simp]
theorem leg34_4_tmul (R : T2 k V →ₗ[k] T2 k V) (x y z w : V) :
    leg34_4 R (((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w) =
      (TensorProduct.assoc k (V ⊗[k] V) V V).symm ((x ⊗ₜ[k] y) ⊗ₜ[k] R (z ⊗ₜ[k] w)) :=
  rfl

@[simp]
theorem mul12_4_tmul (μ : T2 k V →ₗ[k] V) (x y z w : V) :
    mul12_4 μ (((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w) = (μ (x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w :=
  rfl

@[simp]
theorem mul23_4_tmul (μ : T2 k V →ₗ[k] V) (x y z w : V) :
    mul23_4 μ (((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w) = (x ⊗ₜ[k] μ (y ⊗ₜ[k] z)) ⊗ₜ[k] w :=
  rfl

@[simp]
theorem mul34_4_tmul (μ : T2 k V →ₗ[k] V) (x y z w : V) :
    mul34_4 μ (((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w) = (x ⊗ₜ[k] y) ⊗ₜ[k] μ (z ⊗ₜ[k] w) :=
  rfl

@[simp]
theorem map12_4_tmul (α : T3 k V →ₗ[k] T2 k V) (x y z w : V) :
    map12_4 α (((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w) = α ((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w :=
  rfl

@[simp]
theorem map23_4_tmul (α : T3 k V →ₗ[k] T2 k V) (x y z w : V) :
    map23_4 α (((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w) =
      (TensorProduct.assoc k V V V).symm (x ⊗ₜ[k] α ((y ⊗ₜ[k] z) ⊗ₜ[k] w)) :=
  rfl

@[simp]
theorem end123_4_tmul (β : T3 k V →ₗ[k] T3 k V) (x y z w : V) :
    end123_4 β (((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w) = β ((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w :=
  rfl

@[simp]
theorem end234_4_tmul (β : T3 k V →ₗ[k] T3 k V) (x y z w : V) :
    end234_4 β (((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w) =
      (assoc31 k V).symm (x ⊗ₜ[k] β ((y ⊗ₜ[k] z) ⊗ₜ[k] w)) :=
  rfl

@[simp]
theorem eval123_4_tmul (γ : T3 k V →ₗ[k] V) (x y z w : V) :
    eval123_4 γ (((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w) = γ ((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w :=
  rfl

@[simp]
theorem eval234_4_tmul (γ : T3 k V →ₗ[k] V) (x y z w : V) :
    eval234_4 γ (((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w) = x ⊗ₜ[k] γ ((y ⊗ₜ[k] z) ⊗ₜ[k] w) :=
  rfl

@[simp]
theorem leg12_id : leg12 (LinearMap.id : T2 k V →ₗ[k] T2 k V) = LinearMap.id := by
  apply ext3
  intro x y z
  simp

@[simp]
theorem leg23_id : leg23 (LinearMap.id : T2 k V →ₗ[k] T2 k V) = LinearMap.id := by
  apply ext3
  intro x y z
  simp

@[simp]
theorem leg12_comp (R S : T2 k V →ₗ[k] T2 k V) :
    leg12 (R ∘ₗ S) = leg12 R ∘ₗ leg12 S := by
  rw [leg12, leg12, leg12, LinearMap.rTensor_comp]

@[simp]
theorem leg23_comp (R S : T2 k V →ₗ[k] T2 k V) :
    leg23 (R ∘ₗ S) = leg23 R ∘ₗ leg23 S := by
  simp only [leg23, LinearMap.lTensor_comp, LinearMap.comp_assoc]
  congr 2
  rw [← LinearMap.comp_assoc, (TensorProduct.assoc k V V V).comp_symm, LinearMap.id_comp]

@[simp]
theorem leg12_zero : leg12 (0 : T2 k V →ₗ[k] T2 k V) = 0 := by
  apply ext3; intro x y z; simp

@[simp]
theorem leg12_add (R S : T2 k V →ₗ[k] T2 k V) : leg12 (R + S) = leg12 R + leg12 S := by
  apply ext3; intro x y z; simp [TensorProduct.add_tmul]

@[simp]
theorem leg12_smul (c : k) (R : T2 k V →ₗ[k] T2 k V) : leg12 (c • R) = c • leg12 R := by
  apply ext3; intro x y z; simp [TensorProduct.smul_tmul]

@[simp]
theorem leg23_zero : leg23 (0 : T2 k V →ₗ[k] T2 k V) = 0 := by
  apply ext3; intro x y z; simp

@[simp]
theorem leg23_add (R S : T2 k V →ₗ[k] T2 k V) : leg23 (R + S) = leg23 R + leg23 S := by
  apply ext3; intro x y z; simp [TensorProduct.tmul_add]

@[simp]
theorem leg23_smul (c : k) (R : T2 k V →ₗ[k] T2 k V) : leg23 (c • R) = c • leg23 R := by
  apply ext3; intro x y z; simp [TensorProduct.tmul_smul]

@[simp]
theorem mul12_zero : mul12 (0 : T2 k V →ₗ[k] V) = 0 := by
  apply ext3; intro x y z; simp

@[simp]
theorem mul12_add (μ ν : T2 k V →ₗ[k] V) : mul12 (μ + ν) = mul12 μ + mul12 ν := by
  apply ext3; intro x y z; simp [TensorProduct.add_tmul]

@[simp]
theorem mul12_smul (c : k) (μ : T2 k V →ₗ[k] V) : mul12 (c • μ) = c • mul12 μ := by
  apply ext3; intro x y z; simp [TensorProduct.smul_tmul]

@[simp]
theorem mul23_zero : mul23 (0 : T2 k V →ₗ[k] V) = 0 := by
  apply ext3; intro x y z; simp

@[simp]
theorem mul23_add (μ ν : T2 k V →ₗ[k] V) : mul23 (μ + ν) = mul23 μ + mul23 ν := by
  apply ext3; intro x y z; simp [TensorProduct.tmul_add]

@[simp]
theorem mul23_smul (c : k) (μ : T2 k V →ₗ[k] V) : mul23 (c • μ) = c • mul23 μ := by
  apply ext3; intro x y z; simp [TensorProduct.tmul_smul]

@[simp]
theorem leg12_4_id : leg12_4 (LinearMap.id : T2 k V →ₗ[k] T2 k V) = LinearMap.id := by
  apply ext4; intro x y z w; simp

@[simp]
theorem leg23_4_id : leg23_4 (LinearMap.id : T2 k V →ₗ[k] T2 k V) = LinearMap.id := by
  apply ext4; intro x y z w; simp

@[simp]
theorem leg34_4_id : leg34_4 (LinearMap.id : T2 k V →ₗ[k] T2 k V) = LinearMap.id := by
  apply ext4; intro x y z w; simp

@[simp]
theorem leg12_4_comp (R S : T2 k V →ₗ[k] T2 k V) :
    leg12_4 (R ∘ₗ S) = leg12_4 R ∘ₗ leg12_4 S := by
  rw [leg12_4, leg12_4, leg12_4, leg12_comp, LinearMap.rTensor_comp]

@[simp]
theorem leg23_4_comp (R S : T2 k V →ₗ[k] T2 k V) :
    leg23_4 (R ∘ₗ S) = leg23_4 R ∘ₗ leg23_4 S := by
  rw [leg23_4, leg23_4, leg23_4, leg23_comp, LinearMap.rTensor_comp]

@[simp]
theorem leg34_4_comp (R S : T2 k V →ₗ[k] T2 k V) :
    leg34_4 (R ∘ₗ S) = leg34_4 R ∘ₗ leg34_4 S := by
  simp only [leg34_4, LinearMap.lTensor_comp, LinearMap.comp_assoc]
  congr 2
  rw [← LinearMap.comp_assoc, (TensorProduct.assoc k (V ⊗[k] V) V V).comp_symm,
    LinearMap.id_comp]

@[simp]
theorem leg12_4_zero : leg12_4 (0 : T2 k V →ₗ[k] T2 k V) = 0 := by
  apply ext4; intro x y z w; simp

@[simp]
theorem leg12_4_add (R S : T2 k V →ₗ[k] T2 k V) :
    leg12_4 (R + S) = leg12_4 R + leg12_4 S := by
  apply ext4; intro x y z w; simp [TensorProduct.add_tmul]

@[simp]
theorem leg12_4_smul (c : k) (R : T2 k V →ₗ[k] T2 k V) :
    leg12_4 (c • R) = c • leg12_4 R := by
  apply ext4; intro x y z w; simp [TensorProduct.smul_tmul]

@[simp]
theorem leg23_4_zero : leg23_4 (0 : T2 k V →ₗ[k] T2 k V) = 0 := by
  apply ext4; intro x y z w; simp

@[simp]
theorem leg23_4_add (R S : T2 k V →ₗ[k] T2 k V) :
    leg23_4 (R + S) = leg23_4 R + leg23_4 S := by
  apply ext4; intro x y z w; simp [TensorProduct.tmul_add, TensorProduct.add_tmul]

@[simp]
theorem leg23_4_smul (c : k) (R : T2 k V →ₗ[k] T2 k V) :
    leg23_4 (c • R) = c • leg23_4 R := by
  apply ext4; intro x y z w; simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul]

@[simp]
theorem leg34_4_zero : leg34_4 (0 : T2 k V →ₗ[k] T2 k V) = 0 := by
  apply ext4; intro x y z w; simp

@[simp]
theorem leg34_4_add (R S : T2 k V →ₗ[k] T2 k V) :
    leg34_4 (R + S) = leg34_4 R + leg34_4 S := by
  apply ext4; intro x y z w; simp [TensorProduct.tmul_add]

@[simp]
theorem leg34_4_smul (c : k) (R : T2 k V →ₗ[k] T2 k V) :
    leg34_4 (c • R) = c • leg34_4 R := by
  apply ext4; intro x y z w; simp [TensorProduct.tmul_smul]

@[simp]
theorem mul12_4_zero : mul12_4 (0 : T2 k V →ₗ[k] V) = 0 := by
  apply ext4; intro x y z w; simp

@[simp]
theorem mul12_4_add (μ ν : T2 k V →ₗ[k] V) : mul12_4 (μ + ν) = mul12_4 μ + mul12_4 ν := by
  apply ext4; intro x y z w; simp [TensorProduct.add_tmul]

@[simp]
theorem mul12_4_smul (c : k) (μ : T2 k V →ₗ[k] V) : mul12_4 (c • μ) = c • mul12_4 μ := by
  apply ext4; intro x y z w; simp [TensorProduct.smul_tmul]

@[simp]
theorem mul23_4_zero : mul23_4 (0 : T2 k V →ₗ[k] V) = 0 := by
  apply ext4; intro x y z w; simp

@[simp]
theorem mul23_4_add (μ ν : T2 k V →ₗ[k] V) : mul23_4 (μ + ν) = mul23_4 μ + mul23_4 ν := by
  apply ext4; intro x y z w; simp [TensorProduct.tmul_add, TensorProduct.add_tmul]

@[simp]
theorem mul23_4_smul (c : k) (μ : T2 k V →ₗ[k] V) : mul23_4 (c • μ) = c • mul23_4 μ := by
  apply ext4; intro x y z w; simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul]

@[simp]
theorem mul34_4_zero : mul34_4 (0 : T2 k V →ₗ[k] V) = 0 := by
  apply ext4; intro x y z w; simp

@[simp]
theorem mul34_4_add (μ ν : T2 k V →ₗ[k] V) : mul34_4 (μ + ν) = mul34_4 μ + mul34_4 ν := by
  apply ext4; intro x y z w; simp [TensorProduct.tmul_add]

@[simp]
theorem mul34_4_smul (c : k) (μ : T2 k V →ₗ[k] V) : mul34_4 (c • μ) = c • mul34_4 μ := by
  apply ext4; intro x y z w; simp [TensorProduct.tmul_smul]

@[simp]
theorem map12_4_zero : map12_4 (0 : T3 k V →ₗ[k] T2 k V) = 0 := by
  apply ext4; intro x y z w; simp

@[simp]
theorem map12_4_add (α β : T3 k V →ₗ[k] T2 k V) :
    map12_4 (α + β) = map12_4 α + map12_4 β := by
  apply ext4; intro x y z w; simp [TensorProduct.add_tmul]

@[simp]
theorem map12_4_smul (c : k) (α : T3 k V →ₗ[k] T2 k V) :
    map12_4 (c • α) = c • map12_4 α := by
  apply ext4; intro x y z w; simp [TensorProduct.smul_tmul]

@[simp]
theorem map23_4_zero : map23_4 (0 : T3 k V →ₗ[k] T2 k V) = 0 := by
  apply ext4; intro x y z w; simp

@[simp]
theorem map23_4_add (α β : T3 k V →ₗ[k] T2 k V) :
    map23_4 (α + β) = map23_4 α + map23_4 β := by
  apply ext4; intro x y z w; simp [TensorProduct.tmul_add]

@[simp]
theorem map23_4_smul (c : k) (α : T3 k V →ₗ[k] T2 k V) :
    map23_4 (c • α) = c • map23_4 α := by
  apply ext4; intro x y z w; simp [TensorProduct.tmul_smul]

@[simp]
theorem map12_4_mul12 (μ : T2 k V →ₗ[k] V) : map12_4 (mul12 μ) = mul12_4 μ :=
  rfl

@[simp]
theorem map12_4_mul23 (μ : T2 k V →ₗ[k] V) : map12_4 (mul23 μ) = mul23_4 μ :=
  rfl

@[simp]
theorem map23_4_mul12 (μ : T2 k V →ₗ[k] V) : map23_4 (mul12 μ) = mul23_4 μ := by
  apply ext4; intro x y z w; simp

@[simp]
theorem map23_4_mul23 (μ : T2 k V →ₗ[k] V) : map23_4 (mul23 μ) = mul34_4 μ := by
  apply ext4; intro x y z w; simp

@[simp]
theorem end123_4_leg12 (R : T2 k V →ₗ[k] T2 k V) : end123_4 (leg12 R) = leg12_4 R :=
  rfl

@[simp]
theorem end123_4_leg23 (R : T2 k V →ₗ[k] T2 k V) : end123_4 (leg23 R) = leg23_4 R :=
  rfl

@[simp]
theorem end234_4_leg12 (R : T2 k V →ₗ[k] T2 k V) : end234_4 (leg12 R) = leg23_4 R := by
  apply ext4
  intro x y z w
  change (assoc31 k V).symm (x ⊗ₜ[k] leg12 R ((y ⊗ₜ[k] z) ⊗ₜ[k] w)) =
    leg23_4 R (((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w)
  rw [leg12_tmul, leg23_4_tmul]
  induction R (y ⊗ₜ[k] z) using TensorProduct.inductionOn with
  | tmul u v => simp
  | add a b ha hb => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, ha, hb]

@[simp]
theorem end234_4_leg23 (R : T2 k V →ₗ[k] T2 k V) : end234_4 (leg23 R) = leg34_4 R := by
  apply ext4
  intro x y z w
  change (assoc31 k V).symm (x ⊗ₜ[k] leg23 R ((y ⊗ₜ[k] z) ⊗ₜ[k] w)) =
    leg34_4 R (((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w)
  rw [leg23_tmul, leg34_4_tmul]
  induction R (z ⊗ₜ[k] w) using TensorProduct.inductionOn with
  | tmul u v => simp
  | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]

/-- Naturality of `mul12` with respect to `leg12`:
$(\mu \otimes \mathbb{1}) \circ (R \otimes \mathbb{1}) = (\mu \circ R) \otimes \mathbb{1}$. -/
@[simp]
theorem mul12_comp_leg12 (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    mul12 μ ∘ₗ leg12 R = mul12 (μ ∘ₗ R) := by
  rw [mul12, leg12, mul12, ← LinearMap.rTensor_comp]

/-- Naturality of `mul23` with respect to `leg23`:
$(\mathbb{1} \otimes \mu) \circ (\mathbb{1} \otimes R) = \mathbb{1} \otimes (\mu \circ R)$. -/
@[simp]
theorem mul23_comp_leg23 (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    mul23 μ ∘ₗ leg23 R = mul23 (μ ∘ₗ R) := by
  simp only [mul23, leg23, LinearMap.lTensor_comp, LinearMap.comp_assoc]
  congr 1
  rw [← LinearMap.comp_assoc, (TensorProduct.assoc k V V V).comp_symm, LinearMap.id_comp]

/-- Naturality of `mul12_4` with respect to `leg12_4`. -/
@[simp]
theorem mul12_4_comp_leg12_4 (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    mul12_4 μ ∘ₗ leg12_4 R = mul12_4 (μ ∘ₗ R) := by
  rw [mul12_4, leg12_4, mul12_4, ← LinearMap.rTensor_comp, mul12_comp_leg12]

/-- Naturality of `mul23_4` with respect to `leg23_4`. -/
@[simp]
theorem mul23_4_comp_leg23_4 (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    mul23_4 μ ∘ₗ leg23_4 R = mul23_4 (μ ∘ₗ R) := by
  rw [mul23_4, leg23_4, mul23_4, ← LinearMap.rTensor_comp, mul23_comp_leg23]

/-- Naturality of `mul34_4` with respect to `leg34_4`. -/
@[simp]
theorem mul34_4_comp_leg34_4 (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    mul34_4 μ ∘ₗ leg34_4 R = mul34_4 (μ ∘ₗ R) := by
  simp only [mul34_4, leg34_4, LinearMap.lTensor_comp, LinearMap.comp_assoc]
  congr 1
  rw [← LinearMap.comp_assoc, (TensorProduct.assoc k (V ⊗[k] V) V V).comp_symm,
    LinearMap.id_comp]

/-- Disjoint-leg commutation on `T4 k V`:
$(R \otimes \mathbb{1}^{\otimes 2}) \circ (\mathbb{1}^{\otimes 2} \otimes S) =
(\mathbb{1}^{\otimes 2} \otimes S) \circ (R \otimes \mathbb{1}^{\otimes 2})$. -/
theorem leg12_4_comp_leg34_4 (R S : T2 k V →ₗ[k] T2 k V) :
    leg12_4 R ∘ₗ leg34_4 S = leg34_4 S ∘ₗ leg12_4 R := by
  have h1 : ∀ s t : T2 k V,
      leg12_4 R ((TensorProduct.assoc k (V ⊗[k] V) V V).symm (s ⊗ₜ[k] t)) =
        (TensorProduct.assoc k (V ⊗[k] V) V V).symm (R s ⊗ₜ[k] t) := by
    intro s t
    induction s using TensorProduct.inductionOn with
    | tmul x y =>
      induction t using TensorProduct.inductionOn with
      | tmul z w => simp
      | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  have h2 : ∀ (s : T2 k V) (z w : V),
      leg34_4 S ((s ⊗ₜ[k] z) ⊗ₜ[k] w) =
        (TensorProduct.assoc k (V ⊗[k] V) V V).symm (s ⊗ₜ[k] S (z ⊗ₜ[k] w)) := by
    intro s z w
    induction s using TensorProduct.inductionOn with
    | tmul x y => simp
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  apply ext4
  intro x y z w
  change leg12_4 R (leg34_4 S (((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w)) =
    leg34_4 S (leg12_4 R (((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w))
  rw [leg34_4_tmul, leg12_4_tmul, h1, h2]

/-- Disjoint-leg commutation between `leg23` and `mul12_4`:
$(\mathbb{1} \otimes R) \circ (\mu \otimes \mathbb{1}^{\otimes 2}) =
(\mu \otimes \mathbb{1}^{\otimes 2}) \circ (\mathbb{1}^{\otimes 2} \otimes R)$. -/
theorem leg23_3_comp_mul12_4 (R : T2 k V →ₗ[k] T2 k V) (μ : T2 k V →ₗ[k] V) :
    leg23 R ∘ₗ mul12_4 μ = mul12_4 μ ∘ₗ leg34_4 R := by
  apply ext4
  intro x y z w
  simp only [LinearMap.coe_comp, Function.comp_apply, mul12_4_tmul, leg23_tmul, leg34_4_tmul]
  induction R (z ⊗ₜ[k] w) using TensorProduct.inductionOn with
  | tmul z' w' => simp
  | add a b ha hb => simp [TensorProduct.tmul_add, ha, hb]

/-- Disjoint-leg commutation between `leg12` and `mul34_4`:
$(R \otimes \mathbb{1}) \circ (\mathbb{1}^{\otimes 2} \otimes \mu) =
(\mathbb{1}^{\otimes 2} \otimes \mu) \circ (R \otimes \mathbb{1}^{\otimes 2})$. -/
theorem leg12_3_comp_mul34_4 (R : T2 k V →ₗ[k] T2 k V) (μ : T2 k V →ₗ[k] V) :
    leg12 R ∘ₗ mul34_4 μ = mul34_4 μ ∘ₗ leg12_4 R := by
  apply ext4
  intro x y z w
  simp only [LinearMap.coe_comp, Function.comp_apply, mul34_4_tmul, leg12_tmul, leg12_4_tmul]
  induction R (x ⊗ₜ[k] y) using TensorProduct.inductionOn with
  | tmul x' y' => simp
  | add a b ha hb => simp [TensorProduct.add_tmul, ha, hb]

/-- Disjoint-leg commutation between `mul12` and `mul34_4`:
$(\mu \otimes \mathbb{1}) \circ (\mathbb{1}^{\otimes 2} \otimes \nu) =
(\mathbb{1} \otimes \nu) \circ (\mu \otimes \mathbb{1}^{\otimes 2})$. -/
theorem mul12_3_comp_mul34_4 (μ ν : T2 k V →ₗ[k] V) :
    mul12 μ ∘ₗ mul34_4 ν = mul23 ν ∘ₗ mul12_4 μ := by
  apply ext4
  intro x y z w
  rfl

end TensorLegs

section BraidedAlgebraDefs

/-- A $\mathrm{YI}$-algebra $(V, \mu, R)$ over a commutative ring $k$: an associative
multiplication $\mu$ and a Yang–Baxter operator $R$ satisfying the $\mathrm{YI}$ condition. -/
@[ext]
structure YIAlgebra (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] where
  /-- The binary multiplication map $V \otimes_k V \to_k V$. -/
  mul : T2 k V →ₗ[k] V
  /-- The Yang–Baxter operator $V \otimes_k V \to_k V \otimes_k V$. -/
  yb : T2 k V →ₗ[k] T2 k V
  /-- The inverse Yang–Baxter operator $V \otimes_k V \to_k V \otimes_k V$. -/
  ybInv : T2 k V →ₗ[k] T2 k V
  /-- Right-inverse identity $R \circ R^{-1} = \mathbb{1}$. -/
  yb_comp_ybInv : yb ∘ₗ ybInv = LinearMap.id
  /-- Left-inverse identity $R^{-1} \circ R = \mathbb{1}$. -/
  ybInv_comp_yb : ybInv ∘ₗ yb = LinearMap.id
  /-- Associativity of `mul`. -/
  mul_assoc : mul ∘ₗ mul12 mul = mul ∘ₗ mul23 mul
  /-- The Yang–Baxter equation for `yb`. -/
  yb_eq : leg12 yb ∘ₗ leg23 yb ∘ₗ leg12 yb = leg23 yb ∘ₗ leg12 yb ∘ₗ leg23 yb
  /-- The $\mathrm{YI}$ compatibility condition between `mul` and `yb`. -/
  yi_cond : mul12 mul ∘ₗ leg23 yb ∘ₗ leg12 yb = yb ∘ₗ mul23 mul

/-- An $\mathrm{IY}$-algebra $(V, \mu, R)$ over a commutative ring $k$: an associative
multiplication $\mu$ and an invertible Yang–Baxter operator $R$ satisfying the $\mathrm{IY}$
condition. -/
@[ext]
structure IYAlgebra (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] where
  /-- The binary multiplication map $V \otimes_k V \to_k V$. -/
  mul : T2 k V →ₗ[k] V
  /-- The Yang–Baxter operator $V \otimes_k V \to_k V \otimes_k V$. -/
  yb : T2 k V →ₗ[k] T2 k V
  /-- The inverse Yang–Baxter operator $V \otimes_k V \to_k V \otimes_k V$. -/
  ybInv : T2 k V →ₗ[k] T2 k V
  /-- Right-inverse identity $R \circ R^{-1} = \mathbb{1}$. -/
  yb_comp_ybInv : yb ∘ₗ ybInv = LinearMap.id
  /-- Left-inverse identity $R^{-1} \circ R = \mathbb{1}$. -/
  ybInv_comp_yb : ybInv ∘ₗ yb = LinearMap.id
  /-- Associativity of `mul`. -/
  mul_assoc : mul ∘ₗ mul12 mul = mul ∘ₗ mul23 mul
  /-- The Yang–Baxter equation for `yb`. -/
  yb_eq : leg12 yb ∘ₗ leg23 yb ∘ₗ leg12 yb = leg23 yb ∘ₗ leg12 yb ∘ₗ leg23 yb
  /-- The $\mathrm{IY}$ compatibility condition between `mul` and `yb`. -/
  iy_cond : mul23 mul ∘ₗ leg12 yb ∘ₗ leg23 yb = yb ∘ₗ mul12 mul

/-- A braided algebra $(V, \mu, R)$ over a commutative ring $k$: an associative multiplication
$\mu$ and an invertible Yang–Baxter operator $R$ satisfying both the $\mathrm{YI}$ and $\mathrm{IY}$
compatibility conditions. -/
@[ext]
structure BraidedAlgebra (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] where
  /-- The binary multiplication map $V \otimes_k V \to_k V$. -/
  mul : T2 k V →ₗ[k] V
  /-- The Yang–Baxter operator $V \otimes_k V \to_k V \otimes_k V$. -/
  yb : T2 k V →ₗ[k] T2 k V
  /-- The inverse Yang–Baxter operator $V \otimes_k V \to_k V \otimes_k V$. -/
  ybInv : T2 k V →ₗ[k] T2 k V
  /-- Right-inverse identity $R \circ R^{-1} = \mathbb{1}$. -/
  yb_comp_ybInv : yb ∘ₗ ybInv = LinearMap.id
  /-- Left-inverse identity $R^{-1} \circ R = \mathbb{1}$. -/
  ybInv_comp_yb : ybInv ∘ₗ yb = LinearMap.id
  /-- Associativity of `mul`. -/
  mul_assoc : mul ∘ₗ mul12 mul = mul ∘ₗ mul23 mul
  /-- The Yang–Baxter equation for `yb`. -/
  yb_eq : leg12 yb ∘ₗ leg23 yb ∘ₗ leg12 yb = leg23 yb ∘ₗ leg12 yb ∘ₗ leg23 yb
  /-- The $\mathrm{YI}$ compatibility condition between `mul` and `yb`. -/
  yi_cond : mul12 mul ∘ₗ leg23 yb ∘ₗ leg12 yb = yb ∘ₗ mul23 mul
  /-- The $\mathrm{IY}$ compatibility condition between `mul` and `yb`. -/
  iy_cond : mul23 mul ∘ₗ leg12 yb ∘ₗ leg23 yb = yb ∘ₗ mul12 mul

section Predicates

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- Associativity of a binary multiplication $\mu : V \otimes_k V \to_k V$:
$\mu \circ (\mu \otimes \mathbb{1}) = \mu \circ (\mathbb{1} \otimes \mu)$. -/
def IsAssociativeMul (μ : T2 k V →ₗ[k] V) : Prop :=
  μ ∘ₗ mul12 μ = μ ∘ₗ mul23 μ

@[grind =]
theorem isAssociativeMul_iff (μ : T2 k V →ₗ[k] V) :
    IsAssociativeMul μ ↔ μ ∘ₗ mul12 μ = μ ∘ₗ mul23 μ :=
  Iff.rfl

theorem isAssociativeMul_iff_tmul (μ : T2 k V →ₗ[k] V) :
    IsAssociativeMul μ ↔
      ∀ x y z : V, μ (μ (x ⊗ₜ[k] y) ⊗ₜ[k] z) = μ (x ⊗ₜ[k] μ (y ⊗ₜ[k] z)) := by
  rw [isAssociativeMul_iff]
  constructor
  · intro h x y z
    exact LinearMap.congr_fun h ((x ⊗ₜ[k] y) ⊗ₜ[k] z)
  · intro h
    apply ext3
    exact h

theorem IsAssociativeMul.mul12_comp_mul12_4 {μ : T2 k V →ₗ[k] V} (h : IsAssociativeMul μ) :
    mul12 μ ∘ₗ mul12_4 μ = mul12 μ ∘ₗ mul23_4 μ := by
  rw [mul12, mul12_4, mul23_4, ← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, h]

theorem IsAssociativeMul.mul23_comp_mul23_4 {μ : T2 k V →ₗ[k] V} (h : IsAssociativeMul μ) :
    mul23 μ ∘ₗ mul23_4 μ = mul23 μ ∘ₗ mul34_4 μ := by
  apply ext4
  intro x y z w
  simp only [LinearMap.coe_comp, Function.comp_apply, mul23_4_tmul, mul23_tmul, mul34_4_tmul]
  congr 1
  exact LinearMap.congr_fun h ((y ⊗ₜ[k] z) ⊗ₜ[k] w)

/-- The Yang–Baxter equation for a linear operator $R : V^{\otimes 2} \to_k V^{\otimes 2}$:
$(R \otimes \mathbb{1})(\mathbb{1} \otimes R)(R \otimes \mathbb{1}) =
(\mathbb{1} \otimes R)(R \otimes \mathbb{1})(\mathbb{1} \otimes R)$. -/
def IsYangBaxter (R : T2 k V →ₗ[k] T2 k V) : Prop :=
  leg12 R ∘ₗ leg23 R ∘ₗ leg12 R = leg23 R ∘ₗ leg12 R ∘ₗ leg23 R

@[grind =]
theorem isYangBaxter_iff (R : T2 k V →ₗ[k] T2 k V) :
    IsYangBaxter R ↔ leg12 R ∘ₗ leg23 R ∘ₗ leg12 R = leg23 R ∘ₗ leg12 R ∘ₗ leg23 R :=
  Iff.rfl

/-- The $\mathrm{YI}$ compatibility condition between $\mu$ and $R$:
$(\mu \otimes \mathbb{1})(\mathbb{1} \otimes R)(R \otimes \mathbb{1}) =
R \circ (\mathbb{1} \otimes \mu)$. -/
def IsYICond (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) : Prop :=
  mul12 μ ∘ₗ leg23 R ∘ₗ leg12 R = R ∘ₗ mul23 μ

@[grind =]
theorem isYICond_iff (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    IsYICond μ R ↔ mul12 μ ∘ₗ leg23 R ∘ₗ leg12 R = R ∘ₗ mul23 μ :=
  Iff.rfl

/-- The $\mathrm{IY}$ compatibility condition between $\mu$ and $R$:
$(\mathbb{1} \otimes \mu)(R \otimes \mathbb{1})(\mathbb{1} \otimes R) =
R \circ (\mu \otimes \mathbb{1})$. -/
def IsIYCond (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) : Prop :=
  mul23 μ ∘ₗ leg12 R ∘ₗ leg23 R = R ∘ₗ mul12 μ

@[grind =]
theorem isIYCond_iff (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    IsIYCond μ R ↔ mul23 μ ∘ₗ leg12 R ∘ₗ leg23 R = R ∘ₗ mul12 μ :=
  Iff.rfl

end Predicates

namespace BraidedAlgebra

/-- The Yang–Baxter operator `V_alg.yb` packaged as a $k$-linear equivalence. -/
def ybEquiv {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (V_alg : BraidedAlgebra k V) : T2 k V ≃ₗ[k] T2 k V :=
  LinearEquiv.ofLinearMap V_alg.yb V_alg.ybInv V_alg.yb_comp_ybInv V_alg.ybInv_comp_yb

@[simp]
theorem coe_ybEquiv {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (V_alg : BraidedAlgebra k V) : (V_alg.ybEquiv : T2 k V →ₗ[k] T2 k V) = V_alg.yb :=
  rfl

@[simp]
theorem coe_ybEquiv_symm {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (V_alg : BraidedAlgebra k V) : (V_alg.ybEquiv.symm : T2 k V →ₗ[k] T2 k V) = V_alg.ybInv :=
  rfl

/-- Right-cancellation of the invertible Yang–Baxter operator `V_alg.yb`. -/
theorem cancel_yb_right {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (V_alg : BraidedAlgebra k V) {f g : T2 k V →ₗ[k] W}
    (h : f ∘ₗ V_alg.yb = g ∘ₗ V_alg.yb) : f = g := by
  have h1 := congr_arg (· ∘ₗ V_alg.ybInv) h
  simpa only [LinearMap.comp_assoc, V_alg.yb_comp_ybInv, LinearMap.comp_id] using h1

/-- Left-cancellation of the invertible Yang–Baxter operator `V_alg.yb`. -/
theorem cancel_yb_left {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (V_alg : BraidedAlgebra k V) {f g : W →ₗ[k] T2 k V}
    (h : V_alg.yb ∘ₗ f = V_alg.yb ∘ₗ g) : f = g := by
  have h1 := congr_arg (V_alg.ybInv ∘ₗ ·) h
  simpa only [← LinearMap.comp_assoc, V_alg.ybInv_comp_yb, LinearMap.id_comp] using h1

/-- Forgetful projection from a braided algebra to its underlying $\mathrm{YI}$-algebra. -/
def toYIAlgebra {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (V_alg : BraidedAlgebra k V) : YIAlgebra k V where
  mul := V_alg.mul
  yb := V_alg.yb
  ybInv := V_alg.ybInv
  yb_comp_ybInv := V_alg.yb_comp_ybInv
  ybInv_comp_yb := V_alg.ybInv_comp_yb
  mul_assoc := V_alg.mul_assoc
  yb_eq := V_alg.yb_eq
  yi_cond := V_alg.yi_cond

/-- Forgetful projection from a braided algebra to its underlying $\mathrm{IY}$-algebra. -/
def toIYAlgebra {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (V_alg : BraidedAlgebra k V) : IYAlgebra k V where
  mul := V_alg.mul
  yb := V_alg.yb
  ybInv := V_alg.ybInv
  yb_comp_ybInv := V_alg.yb_comp_ybInv
  ybInv_comp_yb := V_alg.ybInv_comp_yb
  mul_assoc := V_alg.mul_assoc
  yb_eq := V_alg.yb_eq
  iy_cond := V_alg.iy_cond

@[simp]
theorem toYIAlgebra_mul {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (V_alg : BraidedAlgebra k V) : V_alg.toYIAlgebra.mul = V_alg.mul :=
  rfl

@[simp]
theorem toYIAlgebra_yb {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (V_alg : BraidedAlgebra k V) : V_alg.toYIAlgebra.yb = V_alg.yb :=
  rfl

@[simp]
theorem toIYAlgebra_mul {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (V_alg : BraidedAlgebra k V) : V_alg.toIYAlgebra.mul = V_alg.mul :=
  rfl

@[simp]
theorem toIYAlgebra_yb {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (V_alg : BraidedAlgebra k V) : V_alg.toIYAlgebra.yb = V_alg.yb :=
  rfl

/-- Construct a braided algebra from a non-unital associative $k$-algebra and a compatible
Yang–Baxter linear equivalence. -/
def ofNonUnitalAlgebra (k A : Type*) [CommRing k] [NonUnitalRing A] [Module k A]
    [SMulCommClass k A A] [IsScalarTower k A A]
    (R : T2 k A ≃ₗ[k] T2 k A) (hR : IsYangBaxter (R : T2 k A →ₗ[k] T2 k A))
    (hYI : IsYICond (LinearMap.mul' k A) (R : T2 k A →ₗ[k] T2 k A))
    (hIY : IsIYCond (LinearMap.mul' k A) (R : T2 k A →ₗ[k] T2 k A)) :
    BraidedAlgebra k A where
  mul := LinearMap.mul' k A
  yb := R
  ybInv := R.symm
  yb_comp_ybInv := by ext x; simp
  ybInv_comp_yb := by ext x; simp
  mul_assoc := by
    apply ext3
    intro x y z
    simp [_root_.mul_assoc]
  yb_eq := hR
  yi_cond := hYI
  iy_cond := hIY

/-- Construct a braided algebra from a unital associative $k$-algebra and a compatible
Yang–Baxter linear equivalence. -/
def ofAlgebra (k A : Type*) [CommRing k] [Ring A] [Algebra k A]
    (R : T2 k A ≃ₗ[k] T2 k A) (hR : IsYangBaxter (R : T2 k A →ₗ[k] T2 k A))
    (hYI : IsYICond (LinearMap.mul' k A) (R : T2 k A →ₗ[k] T2 k A))
    (hIY : IsIYCond (LinearMap.mul' k A) (R : T2 k A →ₗ[k] T2 k A)) :
    BraidedAlgebra k A :=
  ofNonUnitalAlgebra k A R hR hYI hIY

end BraidedAlgebra

end BraidedAlgebraDefs

section BraidedHomomorphisms

variable {k V₁ V₂ V₃ : Type*} [CommRing k]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
  [AddCommGroup V₃] [Module k V₃]

/-- A homomorphism of braided algebras $f : (V_1, \mu_1, R_1) \to (V_2, \mu_2, R_2)$: a
$k$-linear map preserving multiplication and intertwining the Yang–Baxter operators via
$(f \otimes f) \circ R_1 = R_2 \circ (f \otimes f)$. -/
structure BraidedAlgHom (A₁ : BraidedAlgebra k V₁) (A₂ : BraidedAlgebra k V₂) where
  /-- The underlying $k$-linear map. -/
  toLinearMap : V₁ →ₗ[k] V₂
  /-- Compatibility with the braided algebra multiplications. -/
  map_mul' : toLinearMap ∘ₗ A₁.mul = A₂.mul ∘ₗ TensorProduct.map toLinearMap toLinearMap
  /-- Compatibility with the Yang–Baxter operators. -/
  map_yb' :
    TensorProduct.map toLinearMap toLinearMap ∘ₗ A₁.yb =
      A₂.yb ∘ₗ TensorProduct.map toLinearMap toLinearMap

namespace BraidedAlgHom

variable {A₁ : BraidedAlgebra k V₁} {A₂ : BraidedAlgebra k V₂} {A₃ : BraidedAlgebra k V₃}

instance : FunLike (BraidedAlgHom A₁ A₂) V₁ V₂ where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

instance : LinearMapClass (BraidedAlgHom A₁ A₂) k V₁ V₂ where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

@[ext]
theorem ext {f g : BraidedAlgHom A₁ A₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem coe_toLinearMap (f : BraidedAlgHom A₁ A₂) : ⇑f.toLinearMap = f :=
  rfl

theorem map_mul (f : BraidedAlgHom A₁ A₂) :
    f.toLinearMap ∘ₗ A₁.mul = A₂.mul ∘ₗ TensorProduct.map f.toLinearMap f.toLinearMap :=
  f.map_mul'

@[simp]
theorem map_mul_tmul (f : BraidedAlgHom A₁ A₂) (x y : V₁) :
    f (A₁.mul (x ⊗ₜ[k] y)) = A₂.mul (f x ⊗ₜ[k] f y) :=
  LinearMap.congr_fun f.map_mul' (x ⊗ₜ[k] y)

theorem map_yb (f : BraidedAlgHom A₁ A₂) :
    TensorProduct.map f.toLinearMap f.toLinearMap ∘ₗ A₁.yb =
      A₂.yb ∘ₗ TensorProduct.map f.toLinearMap f.toLinearMap :=
  f.map_yb'

/-- The identity homomorphism of a braided algebra. -/
def id (A : BraidedAlgebra k V₁) : BraidedAlgHom A A where
  toLinearMap := LinearMap.id
  map_mul' := by simp
  map_yb' := by simp

@[simp]
theorem id_apply (A : BraidedAlgebra k V₁) (x : V₁) : id A x = x :=
  rfl

/-- Composition of braided algebra homomorphisms. -/
def comp (g : BraidedAlgHom A₂ A₃) (f : BraidedAlgHom A₁ A₂) : BraidedAlgHom A₁ A₃ where
  toLinearMap := g.toLinearMap ∘ₗ f.toLinearMap
  map_mul' := by
    rw [TensorProduct.map_comp, LinearMap.comp_assoc, f.map_mul', ← LinearMap.comp_assoc,
      g.map_mul', LinearMap.comp_assoc]
  map_yb' := by
    rw [TensorProduct.map_comp, LinearMap.comp_assoc, f.map_yb', ← LinearMap.comp_assoc,
      g.map_yb', LinearMap.comp_assoc]

@[simp]
theorem comp_apply (g : BraidedAlgHom A₂ A₃) (f : BraidedAlgHom A₁ A₂) (x : V₁) :
    g.comp f x = g (f x) :=
  rfl

@[simp]
theorem comp_id (f : BraidedAlgHom A₁ A₂) : f.comp (id A₁) = f := by
  ext x; rfl

@[simp]
theorem id_comp (f : BraidedAlgHom A₁ A₂) : (id A₂).comp f = f := by
  ext x; rfl

theorem comp_assoc {V₄ : Type*} [AddCommGroup V₄] [Module k V₄] {A₄ : BraidedAlgebra k V₄}
    (h : BraidedAlgHom A₃ A₄) (g : BraidedAlgHom A₂ A₃) (f : BraidedAlgHom A₁ A₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext x; rfl

end BraidedAlgHom

/-- An isomorphism of braided algebras $(V_1, \mu_1, R_1) \xrightarrow{\sim} (V_2, \mu_2, R_2)$:
a $k$-linear equivalence preserving multiplication and intertwining the Yang–Baxter operators. -/
structure BraidedAlgEquiv (A₁ : BraidedAlgebra k V₁) (A₂ : BraidedAlgebra k V₂)
    extends V₁ ≃ₗ[k] V₂ where
  /-- Compatibility with the braided algebra multiplications. -/
  map_mul' :
    toLinearEquiv.toLinearMap ∘ₗ A₁.mul =
      A₂.mul ∘ₗ TensorProduct.map toLinearEquiv.toLinearMap toLinearEquiv.toLinearMap
  /-- Compatibility with the Yang–Baxter operators. -/
  map_yb' :
    TensorProduct.map toLinearEquiv.toLinearMap toLinearEquiv.toLinearMap ∘ₗ A₁.yb =
      A₂.yb ∘ₗ TensorProduct.map toLinearEquiv.toLinearMap toLinearEquiv.toLinearMap

namespace BraidedAlgEquiv

variable {A₁ : BraidedAlgebra k V₁} {A₂ : BraidedAlgebra k V₂} {A₃ : BraidedAlgebra k V₃}

instance : EquivLike (BraidedAlgEquiv A₁ A₂) V₁ V₂ where
  coe f := f.toLinearEquiv
  inv f := f.toLinearEquiv.symm
  left_inv f := f.toLinearEquiv.left_inv
  right_inv f := f.toLinearEquiv.right_inv
  coe_injective' f g h₁ _ := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h₁

instance : FunLike (BraidedAlgEquiv A₁ A₂) V₁ V₂ where
  coe := DFunLike.coe
  coe_injective := DFunLike.coe_injective

instance : LinearEquivClass (BraidedAlgEquiv A₁ A₂) k V₁ V₂ where
  map_add f := f.toLinearEquiv.map_add
  map_smulₛₗ f := f.toLinearEquiv.map_smul

@[ext]
theorem ext {e₁ e₂ : BraidedAlgEquiv A₁ A₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Underlying braided algebra homomorphism of a braided algebra isomorphism. -/
def toBraidedAlgHom (e : BraidedAlgEquiv A₁ A₂) : BraidedAlgHom A₁ A₂ where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_mul' := e.map_mul'
  map_yb' := e.map_yb'

@[simp]
theorem coe_toLinearEquiv (e : BraidedAlgEquiv A₁ A₂) : ⇑e.toLinearEquiv = e :=
  rfl

@[simp]
theorem coe_toBraidedAlgHom (e : BraidedAlgEquiv A₁ A₂) : ⇑e.toBraidedAlgHom = e :=
  rfl

theorem map_mul (e : BraidedAlgEquiv A₁ A₂) :
    e.toLinearEquiv.toLinearMap ∘ₗ A₁.mul =
      A₂.mul ∘ₗ TensorProduct.map e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap :=
  e.map_mul'

@[simp]
theorem map_mul_tmul (e : BraidedAlgEquiv A₁ A₂) (x y : V₁) :
    e (A₁.mul (x ⊗ₜ[k] y)) = A₂.mul (e x ⊗ₜ[k] e y) :=
  LinearMap.congr_fun e.map_mul' (x ⊗ₜ[k] y)

theorem map_yb (e : BraidedAlgEquiv A₁ A₂) :
    TensorProduct.map e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap ∘ₗ A₁.yb =
      A₂.yb ∘ₗ TensorProduct.map e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap :=
  e.map_yb'

/-- The identity isomorphism of a braided algebra. -/
def refl (A : BraidedAlgebra k V₁) : BraidedAlgEquiv A A where
  toLinearEquiv := LinearEquiv.refl k V₁
  map_mul' := by simp
  map_yb' := by simp

@[simp]
theorem refl_apply (A : BraidedAlgebra k V₁) (x : V₁) : refl A x = x :=
  rfl

/-- The inverse of a braided algebra isomorphism. -/
def symm (e : BraidedAlgEquiv A₁ A₂) : BraidedAlgEquiv A₂ A₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_mul' := by
    have hfg : e.toLinearEquiv.toLinearMap ∘ₗ e.toLinearEquiv.symm.toLinearMap = LinearMap.id :=
      e.toLinearEquiv.comp_symm
    have hgf : e.toLinearEquiv.symm.toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap = LinearMap.id :=
      e.toLinearEquiv.symm_comp
    calc
      e.toLinearEquiv.symm.toLinearMap ∘ₗ A₂.mul
          = e.toLinearEquiv.symm.toLinearMap ∘ₗ (A₂.mul ∘ₗ LinearMap.id) := by simp
      _ = e.toLinearEquiv.symm.toLinearMap ∘ₗ (A₂.mul ∘ₗ
            (TensorProduct.map e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap ∘ₗ
              TensorProduct.map e.toLinearEquiv.symm.toLinearMap
                e.toLinearEquiv.symm.toLinearMap)) := by
          rw [← TensorProduct.map_comp, hfg, TensorProduct.map_id]
      _ = e.toLinearEquiv.symm.toLinearMap ∘ₗ ((A₂.mul ∘ₗ
            TensorProduct.map e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap) ∘ₗ
              TensorProduct.map e.toLinearEquiv.symm.toLinearMap
                e.toLinearEquiv.symm.toLinearMap) := by
          simp only [LinearMap.comp_assoc]
      _ = (e.toLinearEquiv.symm.toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap) ∘ₗ
            (A₁.mul ∘ₗ TensorProduct.map e.toLinearEquiv.symm.toLinearMap
              e.toLinearEquiv.symm.toLinearMap) := by
          rw [← e.map_mul']
          simp only [LinearMap.comp_assoc]
      _ = A₁.mul ∘ₗ TensorProduct.map e.toLinearEquiv.symm.toLinearMap
            e.toLinearEquiv.symm.toLinearMap := by
          rw [hgf, LinearMap.id_comp]
  map_yb' := by
    have hfg : e.toLinearEquiv.toLinearMap ∘ₗ e.toLinearEquiv.symm.toLinearMap = LinearMap.id :=
      e.toLinearEquiv.comp_symm
    have hgf : e.toLinearEquiv.symm.toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap = LinearMap.id :=
      e.toLinearEquiv.symm_comp
    calc
      TensorProduct.map e.toLinearEquiv.symm.toLinearMap e.toLinearEquiv.symm.toLinearMap ∘ₗ A₂.yb
          = TensorProduct.map e.toLinearEquiv.symm.toLinearMap e.toLinearEquiv.symm.toLinearMap ∘ₗ
              (A₂.yb ∘ₗ LinearMap.id) := by simp
      _ = TensorProduct.map e.toLinearEquiv.symm.toLinearMap e.toLinearEquiv.symm.toLinearMap ∘ₗ
            (A₂.yb ∘ₗ (TensorProduct.map e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap ∘ₗ
              TensorProduct.map e.toLinearEquiv.symm.toLinearMap
                e.toLinearEquiv.symm.toLinearMap)) := by
          rw [← TensorProduct.map_comp, hfg, TensorProduct.map_id]
      _ = (TensorProduct.map e.toLinearEquiv.symm.toLinearMap e.toLinearEquiv.symm.toLinearMap ∘ₗ
            (A₂.yb ∘ₗ TensorProduct.map e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap)) ∘ₗ
              TensorProduct.map e.toLinearEquiv.symm.toLinearMap
                e.toLinearEquiv.symm.toLinearMap := by
          simp only [LinearMap.comp_assoc]
      _ = ((TensorProduct.map e.toLinearEquiv.symm.toLinearMap e.toLinearEquiv.symm.toLinearMap ∘ₗ
            TensorProduct.map e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap) ∘ₗ A₁.yb) ∘ₗ
              TensorProduct.map e.toLinearEquiv.symm.toLinearMap
                e.toLinearEquiv.symm.toLinearMap := by
          rw [← e.map_yb']
          simp only [LinearMap.comp_assoc]
      _ = A₁.yb ∘ₗ TensorProduct.map e.toLinearEquiv.symm.toLinearMap
            e.toLinearEquiv.symm.toLinearMap := by
          rw [← TensorProduct.map_comp, hgf, TensorProduct.map_id, LinearMap.id_comp]

@[simp]
theorem symm_apply_apply (e : BraidedAlgEquiv A₁ A₂) (x : V₁) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

@[simp]
theorem apply_symm_apply (e : BraidedAlgEquiv A₁ A₂) (y : V₂) : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

/-- Composition of braided algebra isomorphisms. -/
def trans (e₁ : BraidedAlgEquiv A₁ A₂) (e₂ : BraidedAlgEquiv A₂ A₃) : BraidedAlgEquiv A₁ A₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_mul' := by
    have h : (e₁.toLinearEquiv.trans e₂.toLinearEquiv : V₁ →ₗ[k] V₃) =
        (e₂.toBraidedAlgHom.comp e₁.toBraidedAlgHom).toLinearMap := by
      ext; rfl
    rw [h]
    exact (e₂.toBraidedAlgHom.comp e₁.toBraidedAlgHom).map_mul'
  map_yb' := by
    have h : (e₁.toLinearEquiv.trans e₂.toLinearEquiv : V₁ →ₗ[k] V₃) =
        (e₂.toBraidedAlgHom.comp e₁.toBraidedAlgHom).toLinearMap := by
      ext; rfl
    rw [h]
    exact (e₂.toBraidedAlgHom.comp e₁.toBraidedAlgHom).map_yb'

@[simp]
theorem trans_apply (e₁ : BraidedAlgEquiv A₁ A₂) (e₂ : BraidedAlgEquiv A₂ A₃) (x : V₁) :
    e₁.trans e₂ x = e₂ (e₁ x) :=
  rfl

/-- Promote a bijective braided algebra homomorphism to a braided algebra isomorphism. -/
noncomputable def ofBijective (f : BraidedAlgHom A₁ A₂) (hf : Function.Bijective f) :
    BraidedAlgEquiv A₁ A₂ where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf
  map_mul' := f.map_mul'
  map_yb' := f.map_yb'

@[simp]
theorem ofBijective_apply (f : BraidedAlgHom A₁ A₂) (hf : Function.Bijective f) (x : V₁) :
    ofBijective f hf x = f x :=
  rfl

@[simp]
theorem toBraidedAlgHom_ofBijective (f : BraidedAlgHom A₁ A₂) (hf : Function.Bijective f) :
    (ofBijective f hf).toBraidedAlgHom = f :=
  rfl

/-- Construct a braided algebra isomorphism from a pair of mutually inverse braided algebra
homomorphisms. -/
def ofHomInv (f : BraidedAlgHom A₁ A₂) (g : BraidedAlgHom A₂ A₁)
    (hfg : g.comp f = BraidedAlgHom.id A₁) (hgf : f.comp g = BraidedAlgHom.id A₂) :
    BraidedAlgEquiv A₁ A₂ where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap f.toLinearMap g.toLinearMap
      (LinearMap.ext fun y => DFunLike.congr_fun hgf y)
      (LinearMap.ext fun x => DFunLike.congr_fun hfg x)
  map_mul' := f.map_mul'
  map_yb' := f.map_yb'

@[simp]
theorem ofHomInv_apply (f : BraidedAlgHom A₁ A₂) (g : BraidedAlgHom A₂ A₁)
    (hfg : g.comp f = BraidedAlgHom.id A₁) (hgf : f.comp g = BraidedAlgHom.id A₂) (x : V₁) :
    ofHomInv f g hfg hgf x = f x :=
  rfl

@[simp]
theorem ofHomInv_symm_apply (f : BraidedAlgHom A₁ A₂) (g : BraidedAlgHom A₂ A₁)
    (hfg : g.comp f = BraidedAlgHom.id A₁) (hgf : f.comp g = BraidedAlgHom.id A₂) (y : V₂) :
    (ofHomInv f g hfg hgf).symm y = g y :=
  rfl

end BraidedAlgEquiv

end BraidedHomomorphisms

section BraidedMultiplication

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- Associativity of the braided multiplication $\mu \circ R$. -/
theorem isAssociativeMul_comp_yb {μ : T2 k V →ₗ[k] V} {R : T2 k V →ₗ[k] T2 k V}
    (hAssoc : IsAssociativeMul μ) (hYB : IsYangBaxter R)
    (hYI : IsYICond μ R) (hIY : IsIYCond μ R) :
    IsAssociativeMul (μ ∘ₗ R) := by
  rw [isAssociativeMul_iff]
  calc
    (μ ∘ₗ R) ∘ₗ mul12 (μ ∘ₗ R)
        = (μ ∘ₗ R) ∘ₗ (mul12 μ ∘ₗ leg12 R) := by
          rw [mul12_comp_leg12]
    _ = μ ∘ₗ (R ∘ₗ mul12 μ) ∘ₗ leg12 R := by
          simp only [LinearMap.comp_assoc]
    _ = μ ∘ₗ (mul23 μ ∘ₗ leg12 R ∘ₗ leg23 R) ∘ₗ leg12 R := by
          rw [← hIY]
    _ = (μ ∘ₗ mul23 μ) ∘ₗ (leg12 R ∘ₗ leg23 R ∘ₗ leg12 R) := by
          simp only [LinearMap.comp_assoc]
    _ = (μ ∘ₗ mul12 μ) ∘ₗ (leg23 R ∘ₗ leg12 R ∘ₗ leg23 R) := by
          rw [← hAssoc, hYB]
    _ = μ ∘ₗ (mul12 μ ∘ₗ leg23 R ∘ₗ leg12 R) ∘ₗ leg23 R := by
          simp only [LinearMap.comp_assoc]
    _ = μ ∘ₗ (R ∘ₗ mul23 μ) ∘ₗ leg23 R := by
          rw [hYI]
    _ = (μ ∘ₗ R) ∘ₗ (mul23 μ ∘ₗ leg23 R) := by
          simp only [LinearMap.comp_assoc]
    _ = (μ ∘ₗ R) ∘ₗ mul23 (μ ∘ₗ R) := by
          rw [mul23_comp_leg23]

/-- The $\mathrm{YI}$ compatibility condition for $(\mu \circ R, R)$. -/
theorem isYICond_comp_yb {μ : T2 k V →ₗ[k] V} {R : T2 k V →ₗ[k] T2 k V}
    (hYB : IsYangBaxter R) (hYI : IsYICond μ R) :
    IsYICond (μ ∘ₗ R) R := by
  rw [isYICond_iff]
  calc
    mul12 (μ ∘ₗ R) ∘ₗ leg23 R ∘ₗ leg12 R
        = (mul12 μ ∘ₗ leg12 R) ∘ₗ leg23 R ∘ₗ leg12 R := by
          rw [mul12_comp_leg12]
    _ = mul12 μ ∘ₗ (leg12 R ∘ₗ leg23 R ∘ₗ leg12 R) := by
          simp only [LinearMap.comp_assoc]
    _ = mul12 μ ∘ₗ (leg23 R ∘ₗ leg12 R ∘ₗ leg23 R) := by
          rw [hYB]
    _ = (mul12 μ ∘ₗ leg23 R ∘ₗ leg12 R) ∘ₗ leg23 R := by
          simp only [LinearMap.comp_assoc]
    _ = R ∘ₗ mul23 μ ∘ₗ leg23 R := by
          rw [hYI, LinearMap.comp_assoc]
    _ = R ∘ₗ mul23 (μ ∘ₗ R) := by
          rw [mul23_comp_leg23]

/-- The $\mathrm{IY}$ compatibility condition for $(\mu \circ R, R)$. -/
theorem isIYCond_comp_yb {μ : T2 k V →ₗ[k] V} {R : T2 k V →ₗ[k] T2 k V}
    (hYB : IsYangBaxter R) (hIY : IsIYCond μ R) :
    IsIYCond (μ ∘ₗ R) R := by
  rw [isIYCond_iff]
  calc
    mul23 (μ ∘ₗ R) ∘ₗ leg12 R ∘ₗ leg23 R
        = (mul23 μ ∘ₗ leg23 R) ∘ₗ leg12 R ∘ₗ leg23 R := by
          rw [mul23_comp_leg23]
    _ = mul23 μ ∘ₗ (leg23 R ∘ₗ leg12 R ∘ₗ leg23 R) := by
          simp only [LinearMap.comp_assoc]
    _ = mul23 μ ∘ₗ (leg12 R ∘ₗ leg23 R ∘ₗ leg12 R) := by
          rw [← hYB]
    _ = (mul23 μ ∘ₗ leg12 R ∘ₗ leg23 R) ∘ₗ leg12 R := by
          simp only [LinearMap.comp_assoc]
    _ = R ∘ₗ mul12 μ ∘ₗ leg12 R := by
          rw [hIY, LinearMap.comp_assoc]
    _ = R ∘ₗ mul12 (μ ∘ₗ R) := by
          rw [mul12_comp_leg12]

namespace BraidedAlgebra

/-- The braided algebra $V_R = (V, \mu \circ R, R)$ obtained from $V = (V, \mu, R)$ by
composing multiplication with the Yang–Baxter operator (Section 4). -/
def braidedMul (V_alg : BraidedAlgebra k V) : BraidedAlgebra k V where
  mul := V_alg.mul ∘ₗ V_alg.yb
  yb := V_alg.yb
  ybInv := V_alg.ybInv
  yb_comp_ybInv := V_alg.yb_comp_ybInv
  ybInv_comp_yb := V_alg.ybInv_comp_yb
  mul_assoc := isAssociativeMul_comp_yb V_alg.mul_assoc V_alg.yb_eq V_alg.yi_cond V_alg.iy_cond
  yb_eq := V_alg.yb_eq
  yi_cond := isYICond_comp_yb V_alg.yb_eq V_alg.yi_cond
  iy_cond := isIYCond_comp_yb V_alg.yb_eq V_alg.iy_cond

@[simp]
theorem braidedMul_mul (V_alg : BraidedAlgebra k V) :
    V_alg.braidedMul.mul = V_alg.mul ∘ₗ V_alg.yb :=
  rfl

@[simp]
theorem braidedMul_yb (V_alg : BraidedAlgebra k V) :
    V_alg.braidedMul.yb = V_alg.yb :=
  rfl

@[simp]
theorem braidedMul_ybInv (V_alg : BraidedAlgebra k V) :
    V_alg.braidedMul.ybInv = V_alg.ybInv :=
  rfl

/-- The iterated braided algebra $V_{R^n} = (V, \mu \circ R^n, R)$ for $n \in \mathbb{N}$
(Section 4). -/
def iteratedBraidedMul (V_alg : BraidedAlgebra k V) : ℕ → BraidedAlgebra k V
  | 0 => V_alg
  | n + 1 => (iteratedBraidedMul V_alg n).braidedMul

@[simp]
theorem iteratedBraidedMul_zero (V_alg : BraidedAlgebra k V) :
    V_alg.iteratedBraidedMul 0 = V_alg :=
  rfl

@[simp]
theorem iteratedBraidedMul_succ (V_alg : BraidedAlgebra k V) (n : ℕ) :
    V_alg.iteratedBraidedMul (n + 1) = (V_alg.iteratedBraidedMul n).braidedMul :=
  rfl

@[simp]
theorem iteratedBraidedMul_yb (V_alg : BraidedAlgebra k V) (n : ℕ) :
    (V_alg.iteratedBraidedMul n).yb = V_alg.yb := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

@[simp]
theorem iteratedBraidedMul_ybInv (V_alg : BraidedAlgebra k V) (n : ℕ) :
    (V_alg.iteratedBraidedMul n).ybInv = V_alg.ybInv := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

theorem iteratedBraidedMul_mul (V_alg : BraidedAlgebra k V) (n : ℕ) :
    (V_alg.iteratedBraidedMul n).mul = V_alg.mul ∘ₗ (V_alg.yb ^ n) := by
  induction n with
  | zero => simp [Module.End.one_eq_id]
  | succ n ih =>
    rw [iteratedBraidedMul_succ, braidedMul_mul, ih, iteratedBraidedMul_yb,
      LinearMap.comp_assoc, pow_succ]
    rfl

theorem braidedMul_iteratedBraidedMul (V_alg : BraidedAlgebra k V) (n : ℕ) :
    V_alg.braidedMul.iteratedBraidedMul n = V_alg.iteratedBraidedMul (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iteratedBraidedMul_succ, ih, ← iteratedBraidedMul_succ]

end BraidedAlgebra

namespace BraidedAlgHom

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
  {A₁ : BraidedAlgebra k V₁} {A₂ : BraidedAlgebra k V₂}

/-- Functoriality of braided multiplication on braided algebra homomorphisms. -/
def braidedMul (f : BraidedAlgHom A₁ A₂) :
    BraidedAlgHom A₁.braidedMul A₂.braidedMul where
  toLinearMap := f.toLinearMap
  map_mul' := by
    simp only [BraidedAlgebra.braidedMul_mul, ← LinearMap.comp_assoc, f.map_mul']
    rw [LinearMap.comp_assoc, f.map_yb', ← LinearMap.comp_assoc]
  map_yb' := f.map_yb'

/-- Functoriality of iterated braided multiplication on braided algebra homomorphisms. -/
def iteratedBraidedMul (f : BraidedAlgHom A₁ A₂) (n : ℕ) :
    BraidedAlgHom (A₁.iteratedBraidedMul n) (A₂.iteratedBraidedMul n) where
  toLinearMap := f.toLinearMap
  map_mul' := by
    induction n with
    | zero => exact f.map_mul'
    | succ n ih =>
      simp only [BraidedAlgebra.iteratedBraidedMul_succ, BraidedAlgebra.braidedMul_mul,
        BraidedAlgebra.iteratedBraidedMul_yb, ← LinearMap.comp_assoc, ih]
      rw [LinearMap.comp_assoc, f.map_yb', ← LinearMap.comp_assoc]
  map_yb' := by
    simpa using f.map_yb'

end BraidedAlgHom

end BraidedMultiplication

section CanonicalExamples

/-- Canonical braided algebra on any commutative $k$-algebra $A$ with multiplication given by
the algebra product and Yang–Baxter operator given by the tensor flip
$a \otimes b \mapsto b \otimes a$. -/
def flipBraidedAlgebra (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] :
    BraidedAlgebra k A :=
  BraidedAlgebra.ofAlgebra k A (TensorProduct.comm k A A)
    (by rw [isYangBaxter_iff]; apply ext3; intro x y z; simp)
    (by rw [isYICond_iff]; apply ext3; intro x y z; simp)
    (by rw [isIYCond_iff]; apply ext3; intro x y z; simp)

@[simp]
theorem flipBraidedAlgebra_mul (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] :
    (flipBraidedAlgebra k A).mul = LinearMap.mul' k A :=
  rfl

@[simp]
theorem flipBraidedAlgebra_yb (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] :
    (flipBraidedAlgebra k A).yb = (TensorProduct.comm k A A).toLinearMap :=
  rfl

theorem flipBraidedAlgebra_braidedMul (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] :
    (flipBraidedAlgebra k A).braidedMul = flipBraidedAlgebra k A := by
  apply BraidedAlgebra.ext
  · apply ext2; intro x y; simp [mul_comm]
  · rfl
  · apply ext2; intro x y; simp

/-- Braided algebra on any $k$-module $V$ with zero multiplication and an arbitrary
invertible Yang–Baxter operator $R : V^{\otimes 2} \simeq_k V^{\otimes 2}$. -/
def zeroMulBraidedAlgebra (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    (R : T2 k V ≃ₗ[k] T2 k V) (hR : IsYangBaxter (R : T2 k V →ₗ[k] T2 k V)) :
    BraidedAlgebra k V where
  mul := 0
  yb := R
  ybInv := R.symm
  yb_comp_ybInv := by ext x; simp
  ybInv_comp_yb := by ext x; simp
  mul_assoc := by apply ext3; intro x y z; simp
  yb_eq := hR
  yi_cond := by apply ext3; intro x y z; simp
  iy_cond := by apply ext3; intro x y z; simp

@[simp]
theorem zeroMulBraidedAlgebra_mul (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    (R : T2 k V ≃ₗ[k] T2 k V) (hR : IsYangBaxter (R : T2 k V →ₗ[k] T2 k V)) :
    (zeroMulBraidedAlgebra k V R hR).mul = 0 :=
  rfl

@[simp]
theorem zeroMulBraidedAlgebra_yb (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    (R : T2 k V ≃ₗ[k] T2 k V) (hR : IsYangBaxter (R : T2 k V →ₗ[k] T2 k V)) :
    (zeroMulBraidedAlgebra k V R hR).yb = R :=
  rfl

/-- Non-degeneracy witness: over any nontrivial commutative ring $k$, `flipBraidedAlgebra k (k × k)`
has non-zero multiplication and non-identity Yang–Baxter operator. -/
theorem exists_nontrivial_flipBraidedAlgebra (k : Type*) [CommRing k] [Nontrivial k] :
    ∃ A_alg : BraidedAlgebra k (k × k), A_alg.mul ≠ 0 ∧ A_alg.yb ≠ LinearMap.id := by
  refine ⟨flipBraidedAlgebra k (k × k), ?_, ?_⟩
  · intro h
    have h1 := LinearMap.congr_fun h (((1 : k), (0 : k)) ⊗ₜ[k] ((1 : k), (0 : k)))
    simp at h1
  · intro h
    have h1 := LinearMap.congr_fun h (((1 : k), (0 : k)) ⊗ₜ[k] ((0 : k), (1 : k)))
    have h2 : ((0 : k), (1 : k)) ⊗ₜ[k] ((1 : k), (0 : k)) =
        ((1 : k), (0 : k)) ⊗ₜ[k] ((0 : k), (1 : k)) := by
      simpa using h1
    let φ : (k × k) →ₗ[k] (k × k) →ₗ[k] k :=
      LinearMap.mk₂ k (fun x y => x.1 * y.2)
        (fun x₁ x₂ y => by simp [add_mul])
        (fun c x y => by simp [mul_assoc])
        (fun x y₁ y₂ => by simp [mul_add])
        (fun c x y => by simp [mul_left_comm])
    have h3 := congr_arg (TensorProduct.lift φ) h2
    simp [φ] at h3

end CanonicalExamples

end Papers.arxiv_2305_04173
