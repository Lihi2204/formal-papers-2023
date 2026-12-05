module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Bahayou, "Bialgebra Structures on
   Flat Lie Algebras and Their Poisson-Lie Groups", arXiv:2310.12966v2,
   https://arxiv.org/abs/2310.12966. Original paper copyright (c) 2023 Amine Bahayou, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Flat Lie Algebra Normal-Form Carrier and Characteristic Matrices

Normal-form carrier `FlatLieAlgebra k₀ l₀ m Λ`, structural brackets, standard Euclidean metric,
and characteristic matrix predicates (`arXiv:2310.12966v2`, Section 2).

## References

* Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups*,
  `arXiv:2310.12966v2`, Section 2.
-/

public section

namespace Papers.arxiv_2310_12966

section FlatLieDefs

/-- Basis index type `Fin k₀ ⊕ Fin l₀ ⊕ (Fin m × Fin 2)` for a flat Lie algebra in normal form
`\mathfrak{g} = \mathrm{span}\{s_1,\dots,s_{k_0}, z_1,\dots,z_{\ell_0}\} \oplus
\mathrm{span}\{d_1,\dots,d_{2m}\}` (`arXiv:2310.12966v2`, Section 2.1–2.2, `thm:milnor` and
`eq:planes`). -/
abbrev FlatLieIndex (k₀ l₀ m : ℕ) : Type :=
  Fin k₀ ⊕ Fin l₀ ⊕ (Fin m × Fin 2)

/-- The flat Lie algebra carrier associated to a characteristic matrix
`Λ : Matrix (Fin m) (Fin k₀) ℝ` with structural brackets
`[s_i, d_{2j-1}] = Λ_{j, i} d_{2j}` and `[s_i, d_{2j}] = -Λ_{j, i} d_{2j-1}`
(`arXiv:2310.12966v2`, Section 2.1–2.2, `thm:milnor` and `eq:weightaction`). -/
@[expose] def FlatLieAlgebra (k₀ l₀ m : ℕ) (_Λ : Matrix (Fin m) (Fin k₀) ℝ) : Type :=
  FlatLieIndex k₀ l₀ m → ℝ

section FlatLieAlgebraInstances

variable (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ)

instance : AddCommGroup (FlatLieAlgebra k₀ l₀ m Λ) :=
  inferInstanceAs (AddCommGroup (FlatLieIndex k₀ l₀ m → ℝ))

instance : Module ℝ (FlatLieAlgebra k₀ l₀ m Λ) :=
  inferInstanceAs (Module ℝ (FlatLieIndex k₀ l₀ m → ℝ))

instance : FiniteDimensional ℝ (FlatLieAlgebra k₀ l₀ m Λ) :=
  inferInstanceAs (FiniteDimensional ℝ (FlatLieIndex k₀ l₀ m → ℝ))

@[ext] theorem FlatLieAlgebra.ext {x y : FlatLieAlgebra k₀ l₀ m Λ}
    (h : ∀ idx : FlatLieIndex k₀ l₀ m, x idx = y idx) : x = y :=
  funext h

@[simp] theorem FlatLieAlgebra.smul_apply (c : ℝ) (x : FlatLieAlgebra k₀ l₀ m Λ)
    (idx : FlatLieIndex k₀ l₀ m) : (c • x) idx = c * x idx := by rfl

@[simp] theorem FlatLieAlgebra.neg_apply (x : FlatLieAlgebra k₀ l₀ m Λ)
    (idx : FlatLieIndex k₀ l₀ m) : (-x) idx = -x idx := by rfl

/-- Explicit Lie bracket on `FlatLieAlgebra k₀ l₀ m Λ` implementing the weight-plane action
(`arXiv:2310.12966v2`, Section 2.2, `eq:weightaction`). -/
def flatLieBracket (x y : FlatLieAlgebra k₀ l₀ m Λ) : FlatLieAlgebra k₀ l₀ m Λ :=
  fun idx ↦
    match idx with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (j, ⟨0, _⟩)) =>
        -∑ i : Fin k₀, Λ j i *
          (x (Sum.inl i) * y (Sum.inr (Sum.inr (j, 1))) -
           y (Sum.inl i) * x (Sum.inr (Sum.inr (j, 1))))
    | Sum.inr (Sum.inr (j, ⟨1, _⟩)) =>
        ∑ i : Fin k₀, Λ j i *
          (x (Sum.inl i) * y (Sum.inr (Sum.inr (j, 0))) -
           y (Sum.inl i) * x (Sum.inr (Sum.inr (j, 0))))

@[simp] theorem flatLieBracket_inl (x y : FlatLieAlgebra k₀ l₀ m Λ) (i : Fin k₀) :
    flatLieBracket k₀ l₀ m Λ x y (Sum.inl i) = 0 := by rfl

@[simp] theorem flatLieBracket_inr_inl (x y : FlatLieAlgebra k₀ l₀ m Λ) (j : Fin l₀) :
    flatLieBracket k₀ l₀ m Λ x y (Sum.inr (Sum.inl j)) = 0 := by rfl

@[simp] theorem flatLieBracket_dOdd (x y : FlatLieAlgebra k₀ l₀ m Λ) (j : Fin m) :
    flatLieBracket k₀ l₀ m Λ x y (Sum.inr (Sum.inr (j, 0))) =
      -∑ i : Fin k₀, Λ j i *
        (x (Sum.inl i) * y (Sum.inr (Sum.inr (j, 1))) -
         y (Sum.inl i) * x (Sum.inr (Sum.inr (j, 1)))) := by rfl

@[simp] theorem flatLieBracket_dEven (x y : FlatLieAlgebra k₀ l₀ m Λ) (j : Fin m) :
    flatLieBracket k₀ l₀ m Λ x y (Sum.inr (Sum.inr (j, 1))) =
      ∑ i : Fin k₀, Λ j i *
        (x (Sum.inl i) * y (Sum.inr (Sum.inr (j, 0))) -
         y (Sum.inl i) * x (Sum.inr (Sum.inr (j, 0)))) := by rfl

/-- Canonical basis of `FlatLieAlgebra k₀ l₀ m Λ` indexed by `FlatLieIndex k₀ l₀ m`. -/
noncomputable def flatLieBasis :
    Module.Basis (FlatLieIndex k₀ l₀ m) ℝ (FlatLieAlgebra k₀ l₀ m Λ) :=
  Pi.basisFun ℝ (FlatLieIndex k₀ l₀ m)

@[simp] theorem flatLieBasis_apply (a b : FlatLieIndex k₀ l₀ m) :
    flatLieBasis k₀ l₀ m Λ a b = if a = b then 1 else 0 := by
  change Pi.basisFun ℝ (FlatLieIndex k₀ l₀ m) a b = if a = b then 1 else 0
  simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]

/-- Basis vector `s_i` (`1 ≤ i ≤ k₀`). -/
@[expose] noncomputable def sVec (i : Fin k₀) : FlatLieAlgebra k₀ l₀ m Λ :=
  flatLieBasis k₀ l₀ m Λ (Sum.inl i)

/-- Basis vector `z_j` (`1 ≤ j ≤ l₀`). -/
@[expose] noncomputable def zVec (j : Fin l₀) : FlatLieAlgebra k₀ l₀ m Λ :=
  flatLieBasis k₀ l₀ m Λ (Sum.inr (Sum.inl j))

/-- Basis vector `d_{2k-1}` (`1 ≤ k ≤ m`). -/
@[expose] noncomputable def dOdd (k : Fin m) : FlatLieAlgebra k₀ l₀ m Λ :=
  flatLieBasis k₀ l₀ m Λ (Sum.inr (Sum.inr (k, 0)))

/-- Basis vector `d_{2k}` (`1 ≤ k ≤ m`). -/
@[expose] noncomputable def dEven (k : Fin m) : FlatLieAlgebra k₀ l₀ m Λ :=
  flatLieBasis k₀ l₀ m Λ (Sum.inr (Sum.inr (k, 1)))

@[simp] theorem sVec_apply (i : Fin k₀) (idx : FlatLieIndex k₀ l₀ m) :
    sVec k₀ l₀ m Λ i idx = if Sum.inl i = idx then 1 else 0 :=
  flatLieBasis_apply k₀ l₀ m Λ (Sum.inl i) idx

@[simp] theorem zVec_apply (j : Fin l₀) (idx : FlatLieIndex k₀ l₀ m) :
    zVec k₀ l₀ m Λ j idx = if Sum.inr (Sum.inl j) = idx then 1 else 0 :=
  flatLieBasis_apply k₀ l₀ m Λ (Sum.inr (Sum.inl j)) idx

@[simp] theorem dOdd_apply (k : Fin m) (idx : FlatLieIndex k₀ l₀ m) :
    dOdd k₀ l₀ m Λ k idx = if Sum.inr (Sum.inr (k, 0)) = idx then 1 else 0 :=
  flatLieBasis_apply k₀ l₀ m Λ (Sum.inr (Sum.inr (k, 0))) idx

@[simp] theorem dEven_apply (k : Fin m) (idx : FlatLieIndex k₀ l₀ m) :
    dEven k₀ l₀ m Λ k idx = if Sum.inr (Sum.inr (k, 1)) = idx then 1 else 0 :=
  flatLieBasis_apply k₀ l₀ m Λ (Sum.inr (Sum.inr (k, 1))) idx

instance instLieRingFlatLieAlgebra : LieRing (FlatLieAlgebra k₀ l₀ m Λ) where
  bracket := flatLieBracket k₀ l₀ m Λ
  add_lie x₁ x₂ y := by
    ext idx
    rcases idx with i | j | ⟨j, p⟩
    · change flatLieBracket k₀ l₀ m Λ (x₁ + x₂) y (Sum.inl i) =
        flatLieBracket k₀ l₀ m Λ x₁ y (Sum.inl i) + flatLieBracket k₀ l₀ m Λ x₂ y (Sum.inl i)
      simp
    · change flatLieBracket k₀ l₀ m Λ (x₁ + x₂) y (Sum.inr (Sum.inl j)) =
        flatLieBracket k₀ l₀ m Λ x₁ y (Sum.inr (Sum.inl j)) +
          flatLieBracket k₀ l₀ m Λ x₂ y (Sum.inr (Sum.inl j))
      simp
    · match p with
      | ⟨0, _⟩ =>
          change flatLieBracket k₀ l₀ m Λ (x₁ + x₂) y (Sum.inr (Sum.inr (j, 0))) =
            flatLieBracket k₀ l₀ m Λ x₁ y (Sum.inr (Sum.inr (j, 0))) +
              flatLieBracket k₀ l₀ m Λ x₂ y (Sum.inr (Sum.inr (j, 0)))
          simp only [flatLieBracket_dOdd, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change -(Λ j i * ((x₁ (Sum.inl i) + x₂ (Sum.inl i)) * y (Sum.inr (Sum.inr (j, 1))) -
              y (Sum.inl i) * (x₁ (Sum.inr (Sum.inr (j, 1))) + x₂ (Sum.inr (Sum.inr (j, 1)))))) =
            -(Λ j i * (x₁ (Sum.inl i) * y (Sum.inr (Sum.inr (j, 1))) -
              y (Sum.inl i) * x₁ (Sum.inr (Sum.inr (j, 1))))) +
            -(Λ j i * (x₂ (Sum.inl i) * y (Sum.inr (Sum.inr (j, 1))) -
              y (Sum.inl i) * x₂ (Sum.inr (Sum.inr (j, 1)))))
          ring
      | ⟨1, _⟩ =>
          change flatLieBracket k₀ l₀ m Λ (x₁ + x₂) y (Sum.inr (Sum.inr (j, 1))) =
            flatLieBracket k₀ l₀ m Λ x₁ y (Sum.inr (Sum.inr (j, 1))) +
              flatLieBracket k₀ l₀ m Λ x₂ y (Sum.inr (Sum.inr (j, 1)))
          simp only [flatLieBracket_dEven, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change Λ j i * ((x₁ (Sum.inl i) + x₂ (Sum.inl i)) * y (Sum.inr (Sum.inr (j, 0))) -
              y (Sum.inl i) * (x₁ (Sum.inr (Sum.inr (j, 0))) + x₂ (Sum.inr (Sum.inr (j, 0))))) =
            Λ j i * (x₁ (Sum.inl i) * y (Sum.inr (Sum.inr (j, 0))) -
              y (Sum.inl i) * x₁ (Sum.inr (Sum.inr (j, 0)))) +
            Λ j i * (x₂ (Sum.inl i) * y (Sum.inr (Sum.inr (j, 0))) -
              y (Sum.inl i) * x₂ (Sum.inr (Sum.inr (j, 0))))
          ring
  lie_add x y₁ y₂ := by
    ext idx
    rcases idx with i | j | ⟨j, p⟩
    · change flatLieBracket k₀ l₀ m Λ x (y₁ + y₂) (Sum.inl i) =
        flatLieBracket k₀ l₀ m Λ x y₁ (Sum.inl i) + flatLieBracket k₀ l₀ m Λ x y₂ (Sum.inl i)
      simp
    · change flatLieBracket k₀ l₀ m Λ x (y₁ + y₂) (Sum.inr (Sum.inl j)) =
        flatLieBracket k₀ l₀ m Λ x y₁ (Sum.inr (Sum.inl j)) +
          flatLieBracket k₀ l₀ m Λ x y₂ (Sum.inr (Sum.inl j))
      simp
    · match p with
      | ⟨0, _⟩ =>
          change flatLieBracket k₀ l₀ m Λ x (y₁ + y₂) (Sum.inr (Sum.inr (j, 0))) =
            flatLieBracket k₀ l₀ m Λ x y₁ (Sum.inr (Sum.inr (j, 0))) +
              flatLieBracket k₀ l₀ m Λ x y₂ (Sum.inr (Sum.inr (j, 0)))
          simp only [flatLieBracket_dOdd, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change -(Λ j i * (x (Sum.inl i) *
                (y₁ (Sum.inr (Sum.inr (j, 1))) + y₂ (Sum.inr (Sum.inr (j, 1)))) -
              (y₁ (Sum.inl i) + y₂ (Sum.inl i)) * x (Sum.inr (Sum.inr (j, 1))))) =
            -(Λ j i * (x (Sum.inl i) * y₁ (Sum.inr (Sum.inr (j, 1))) -
              y₁ (Sum.inl i) * x (Sum.inr (Sum.inr (j, 1))))) +
            -(Λ j i * (x (Sum.inl i) * y₂ (Sum.inr (Sum.inr (j, 1))) -
              y₂ (Sum.inl i) * x (Sum.inr (Sum.inr (j, 1)))))
          ring
      | ⟨1, _⟩ =>
          change flatLieBracket k₀ l₀ m Λ x (y₁ + y₂) (Sum.inr (Sum.inr (j, 1))) =
            flatLieBracket k₀ l₀ m Λ x y₁ (Sum.inr (Sum.inr (j, 1))) +
              flatLieBracket k₀ l₀ m Λ x y₂ (Sum.inr (Sum.inr (j, 1)))
          simp only [flatLieBracket_dEven, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change Λ j i * (x (Sum.inl i) *
                (y₁ (Sum.inr (Sum.inr (j, 0))) + y₂ (Sum.inr (Sum.inr (j, 0)))) -
              (y₁ (Sum.inl i) + y₂ (Sum.inl i)) * x (Sum.inr (Sum.inr (j, 0)))) =
            Λ j i * (x (Sum.inl i) * y₁ (Sum.inr (Sum.inr (j, 0))) -
              y₁ (Sum.inl i) * x (Sum.inr (Sum.inr (j, 0)))) +
            Λ j i * (x (Sum.inl i) * y₂ (Sum.inr (Sum.inr (j, 0))) -
              y₂ (Sum.inl i) * x (Sum.inr (Sum.inr (j, 0))))
          ring
  lie_self x := by
    ext idx
    rcases idx with i | j | ⟨j, p⟩
    · change flatLieBracket k₀ l₀ m Λ x x (Sum.inl i) = 0; rfl
    · change flatLieBracket k₀ l₀ m Λ x x (Sum.inr (Sum.inl j)) = 0; rfl
    · match p with
      | ⟨0, _⟩ =>
          change flatLieBracket k₀ l₀ m Λ x x (Sum.inr (Sum.inr (j, 0))) = 0
          simp
      | ⟨1, _⟩ =>
          change flatLieBracket k₀ l₀ m Λ x x (Sum.inr (Sum.inr (j, 1))) = 0
          simp
  leibniz_lie x y z := by
    ext idx
    rcases idx with i | j | ⟨j, p⟩
    · change flatLieBracket k₀ l₀ m Λ x (flatLieBracket k₀ l₀ m Λ y z) (Sum.inl i) =
        flatLieBracket k₀ l₀ m Λ (flatLieBracket k₀ l₀ m Λ x y) z (Sum.inl i) +
          flatLieBracket k₀ l₀ m Λ y (flatLieBracket k₀ l₀ m Λ x z) (Sum.inl i)
      simp
    · change flatLieBracket k₀ l₀ m Λ x (flatLieBracket k₀ l₀ m Λ y z) (Sum.inr (Sum.inl j)) =
        flatLieBracket k₀ l₀ m Λ (flatLieBracket k₀ l₀ m Λ x y) z (Sum.inr (Sum.inl j)) +
          flatLieBracket k₀ l₀ m Λ y (flatLieBracket k₀ l₀ m Λ x z) (Sum.inr (Sum.inl j))
      simp
    · match p with
      | ⟨0, _⟩ =>
          change flatLieBracket k₀ l₀ m Λ x (flatLieBracket k₀ l₀ m Λ y z)
              (Sum.inr (Sum.inr (j, 0))) =
            flatLieBracket k₀ l₀ m Λ (flatLieBracket k₀ l₀ m Λ x y) z
              (Sum.inr (Sum.inr (j, 0))) +
            flatLieBracket k₀ l₀ m Λ y (flatLieBracket k₀ l₀ m Λ x z)
              (Sum.inr (Sum.inr (j, 0)))
          simp only [flatLieBracket_dOdd, flatLieBracket_inl, flatLieBracket_dEven,
            sub_zero, zero_sub, zero_mul, mul_neg, neg_neg, Finset.mul_sum,
            ← Finset.sum_neg_distrib]
          have hswap1 :
              ∑ i : Fin k₀, ∑ r : Fin k₀,
                -(Λ j i * (x (Sum.inl i) * (Λ j r * (y (Sum.inl r) * z (Sum.inr (Sum.inr (j, 0))) -
                  z (Sum.inl r) * y (Sum.inr (Sum.inr (j, 0))))))) =
              ∑ i : Fin k₀, ∑ r : Fin k₀,
                -(Λ j r * (x (Sum.inl r) * (Λ j i * (y (Sum.inl i) * z (Sum.inr (Sum.inr (j, 0))) -
                  z (Sum.inl i) * y (Sum.inr (Sum.inr (j, 0))))))) := Finset.sum_comm
          rw [hswap1]
          simp only [mul_sub, neg_sub, Finset.sum_sub_distrib]
          have hswap2 :
              ∑ i : Fin k₀, ∑ r : Fin k₀,
                Λ j i * (y (Sum.inl i) * (Λ j r * (z (Sum.inl r) * x (Sum.inr (Sum.inr (j, 0)))))) =
              ∑ i : Fin k₀, ∑ r : Fin k₀,
                Λ j r * (y (Sum.inl r) * (Λ j i *
                  (z (Sum.inl i) * x (Sum.inr (Sum.inr (j, 0)))))) :=
            Finset.sum_comm
          have hsub : ∀ a b c d e f : ℝ, a - b = (c - d) + (e - f) ↔ a + d + f = c + e + b :=
            fun a b c d e f ↦
              ⟨fun h ↦ by have h' := congrArg (· + b + d + f) h; abel_nf at h' ⊢; exact h',
               fun h ↦ by have h' := congrArg (· - b - d - f) h; abel_nf at h' ⊢; exact h'⟩
          rw [hswap2, hsub]
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          ring
      | ⟨1, _⟩ =>
          change flatLieBracket k₀ l₀ m Λ x (flatLieBracket k₀ l₀ m Λ y z)
              (Sum.inr (Sum.inr (j, 1))) =
            flatLieBracket k₀ l₀ m Λ (flatLieBracket k₀ l₀ m Λ x y) z
              (Sum.inr (Sum.inr (j, 1))) +
            flatLieBracket k₀ l₀ m Λ y (flatLieBracket k₀ l₀ m Λ x z)
              (Sum.inr (Sum.inr (j, 1)))
          simp only [flatLieBracket_dOdd, flatLieBracket_inl, flatLieBracket_dEven,
            sub_zero, zero_sub, zero_mul, mul_neg, neg_neg, Finset.mul_sum,
            ← Finset.sum_neg_distrib]
          have hswap1 :
              ∑ i : Fin k₀, ∑ r : Fin k₀,
                -(Λ j i * (x (Sum.inl i) * (Λ j r * (y (Sum.inl r) * z (Sum.inr (Sum.inr (j, 1))) -
                  z (Sum.inl r) * y (Sum.inr (Sum.inr (j, 1))))))) =
              ∑ i : Fin k₀, ∑ r : Fin k₀,
                -(Λ j r * (x (Sum.inl r) * (Λ j i * (y (Sum.inl i) * z (Sum.inr (Sum.inr (j, 1))) -
                  z (Sum.inl i) * y (Sum.inr (Sum.inr (j, 1))))))) := Finset.sum_comm
          rw [hswap1]
          simp only [mul_sub, neg_sub, Finset.sum_sub_distrib]
          have hswap2 :
              ∑ i : Fin k₀, ∑ r : Fin k₀,
                Λ j i * (y (Sum.inl i) * (Λ j r * (z (Sum.inl r) * x (Sum.inr (Sum.inr (j, 1)))))) =
              ∑ i : Fin k₀, ∑ r : Fin k₀,
                Λ j r * (y (Sum.inl r) * (Λ j i *
                  (z (Sum.inl i) * x (Sum.inr (Sum.inr (j, 1)))))) :=
            Finset.sum_comm
          have hsub : ∀ a b c d e f : ℝ, a - b = (c - d) + (e - f) ↔ a + d + f = c + e + b :=
            fun a b c d e f ↦
              ⟨fun h ↦ by have h' := congrArg (· + b + d + f) h; abel_nf at h' ⊢; exact h',
               fun h ↦ by have h' := congrArg (· - b - d - f) h; abel_nf at h' ⊢; exact h'⟩
          rw [hswap2, hsub]
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          ring

instance instLieAlgebraFlatLieAlgebra : LieAlgebra ℝ (FlatLieAlgebra k₀ l₀ m Λ) where
  lie_smul c x y := by
    refine FlatLieAlgebra.ext k₀ l₀ m Λ fun idx ↦ ?_
    rcases idx with i | j | ⟨j, p⟩
    · change flatLieBracket k₀ l₀ m Λ x (c • y) (Sum.inl i) =
        c * flatLieBracket k₀ l₀ m Λ x y (Sum.inl i)
      simp
    · change flatLieBracket k₀ l₀ m Λ x (c • y) (Sum.inr (Sum.inl j)) =
        c * flatLieBracket k₀ l₀ m Λ x y (Sum.inr (Sum.inl j))
      simp
    · match p with
      | ⟨0, _⟩ =>
          change flatLieBracket k₀ l₀ m Λ x (c • y) (Sum.inr (Sum.inr (j, 0))) =
            c * flatLieBracket k₀ l₀ m Λ x y (Sum.inr (Sum.inr (j, 0)))
          simp only [flatLieBracket_dOdd, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change -(Λ j i * (x (Sum.inl i) * (c * y (Sum.inr (Sum.inr (j, 1)))) -
              (c * y (Sum.inl i)) * x (Sum.inr (Sum.inr (j, 1))))) =
            c * -(Λ j i * (x (Sum.inl i) * y (Sum.inr (Sum.inr (j, 1))) -
              y (Sum.inl i) * x (Sum.inr (Sum.inr (j, 1)))))
          ring
      | ⟨1, _⟩ =>
          change flatLieBracket k₀ l₀ m Λ x (c • y) (Sum.inr (Sum.inr (j, 1))) =
            c * flatLieBracket k₀ l₀ m Λ x y (Sum.inr (Sum.inr (j, 1)))
          simp only [flatLieBracket_dEven, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change Λ j i * (x (Sum.inl i) * (c * y (Sum.inr (Sum.inr (j, 0)))) -
              (c * y (Sum.inl i)) * x (Sum.inr (Sum.inr (j, 0)))) =
            c * (Λ j i * (x (Sum.inl i) * y (Sum.inr (Sum.inr (j, 0))) -
              y (Sum.inl i) * x (Sum.inr (Sum.inr (j, 0)))))
          ring

theorem flatLieAlgebra_bracket (x y : FlatLieAlgebra k₀ l₀ m Λ) :
    ⁅x, y⁆ = flatLieBracket k₀ l₀ m Λ x y := by rfl

/-- Canonical Euclidean metric on `FlatLieAlgebra k₀ l₀ m Λ` with respect to which the basis
`{s_i, z_j, d_{2k-1}, d_{2k}}` is orthonormal (`arXiv:2310.12966v2`, Section 2.1–2.2, `thm:milnor`
and `eq:planes`). -/
def flatLieMetric : LinearMap.BilinForm ℝ (FlatLieAlgebra k₀ l₀ m Λ) :=
  LinearMap.mk₂ ℝ (fun x y : FlatLieAlgebra k₀ l₀ m Λ ↦ ∑ idx, x idx * y idx)
    (fun x₁ x₂ y ↦ by
      change ∑ idx, (x₁ idx + x₂ idx) * y idx = (∑ idx, x₁ idx * y idx) + ∑ idx, x₂ idx * y idx
      simp only [add_mul, Finset.sum_add_distrib])
    (fun c x y ↦ by
      change ∑ idx, (c * x idx) * y idx = c * ∑ idx, x idx * y idx
      simp only [mul_assoc, Finset.mul_sum])
    (fun x y₁ y₂ ↦ by
      change ∑ idx, x idx * (y₁ idx + y₂ idx) = (∑ idx, x idx * y₁ idx) + ∑ idx, x idx * y₂ idx
      simp only [mul_add, Finset.sum_add_distrib])
    (fun c x y ↦ by
      change ∑ idx, x idx * (c * y idx) = c * ∑ idx, x idx * y idx
      simp only [mul_left_comm, Finset.mul_sum])

@[simp] theorem flatLieMetric_apply (x y : FlatLieAlgebra k₀ l₀ m Λ) :
    flatLieMetric k₀ l₀ m Λ x y = ∑ idx, x idx * y idx := by rfl

@[simp] theorem bracket_sVec_sVec (i₁ i₂ : Fin k₀) :
    ⁅sVec k₀ l₀ m Λ i₁, sVec k₀ l₀ m Λ i₂⁆ = 0 := by
  refine FlatLieAlgebra.ext k₀ l₀ m Λ fun idx ↦ ?_
  rcases idx with i | j | ⟨j, p⟩
  · rfl
  · rfl
  · match p with
    | ⟨0, _⟩ => change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inr (Sum.inr (j, 0))) = 0; simp
    | ⟨1, _⟩ => change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inr (Sum.inr (j, 1))) = 0; simp

@[simp] theorem bracket_zVec_left (j : Fin l₀) (y : FlatLieAlgebra k₀ l₀ m Λ) :
    ⁅zVec k₀ l₀ m Λ j, y⁆ = 0 := by
  refine FlatLieAlgebra.ext k₀ l₀ m Λ fun idx ↦ ?_
  rcases idx with i | l | ⟨k, p⟩
  · rfl
  · rfl
  · match p with
    | ⟨0, _⟩ => change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inr (Sum.inr (k, 0))) = 0; simp
    | ⟨1, _⟩ => change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inr (Sum.inr (k, 1))) = 0; simp

@[simp] theorem bracket_zVec_right (x : FlatLieAlgebra k₀ l₀ m Λ) (j : Fin l₀) :
    ⁅x, zVec k₀ l₀ m Λ j⁆ = 0 := by
  rw [← lie_skew, bracket_zVec_left, neg_zero]

@[simp] theorem bracket_sVec_dOdd (i : Fin k₀) (j : Fin m) :
    ⁅sVec k₀ l₀ m Λ i, dOdd k₀ l₀ m Λ j⁆ = Λ j i • dEven k₀ l₀ m Λ j := by
  refine FlatLieAlgebra.ext k₀ l₀ m Λ fun idx ↦ ?_
  rcases idx with i' | l | ⟨k, p⟩
  · change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inl i') = (Λ j i • dEven k₀ l₀ m Λ j) (Sum.inl i')
    simp
  · change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inr (Sum.inl l)) =
      (Λ j i • dEven k₀ l₀ m Λ j) (Sum.inr (Sum.inl l))
    simp
  · match p with
    | ⟨0, _⟩ =>
        change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inr (Sum.inr (k, 0))) =
          (Λ j i • dEven k₀ l₀ m Λ j) (Sum.inr (Sum.inr (k, 0)))
        simp
    | ⟨1, _⟩ =>
        change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inr (Sum.inr (k, 1))) =
          (Λ j i • dEven k₀ l₀ m Λ j) (Sum.inr (Sum.inr (k, 1)))
        simp only [flatLieBracket_dEven, sVec_apply, Sum.inl.injEq, dOdd_apply, Sum.inr.injEq,
          Prod.mk.injEq, FlatLieAlgebra.smul_apply, dEven_apply, and_true]
        by_cases hkj : j = k <;> simp [hkj]

@[simp] theorem bracket_sVec_dEven (i : Fin k₀) (j : Fin m) :
    ⁅sVec k₀ l₀ m Λ i, dEven k₀ l₀ m Λ j⁆ = -Λ j i • dOdd k₀ l₀ m Λ j := by
  refine FlatLieAlgebra.ext k₀ l₀ m Λ fun idx ↦ ?_
  rcases idx with i' | l | ⟨k, p⟩
  · change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inl i') = (-Λ j i • dOdd k₀ l₀ m Λ j) (Sum.inl i')
    simp
  · change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inr (Sum.inl l)) =
      (-Λ j i • dOdd k₀ l₀ m Λ j) (Sum.inr (Sum.inl l))
    simp
  · match p with
    | ⟨0, _⟩ =>
        change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inr (Sum.inr (k, 0))) =
          (-Λ j i • dOdd k₀ l₀ m Λ j) (Sum.inr (Sum.inr (k, 0)))
        simp only [flatLieBracket_dOdd, sVec_apply, Sum.inl.injEq, dEven_apply, Sum.inr.injEq,
          Prod.mk.injEq, FlatLieAlgebra.smul_apply, dOdd_apply, and_true]
        by_cases hkj : j = k <;> simp [hkj]
    | ⟨1, _⟩ =>
        change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inr (Sum.inr (k, 1))) =
          (-Λ j i • dOdd k₀ l₀ m Λ j) (Sum.inr (Sum.inr (k, 1)))
        simp

@[simp] theorem bracket_dOdd_dOdd (j₁ j₂ : Fin m) :
    ⁅dOdd k₀ l₀ m Λ j₁, dOdd k₀ l₀ m Λ j₂⁆ = 0 := by
  refine FlatLieAlgebra.ext k₀ l₀ m Λ fun idx ↦ ?_
  rcases idx with i | l | ⟨k, p⟩
  · rfl
  · rfl
  · match p with
    | ⟨0, _⟩ => change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inr (Sum.inr (k, 0))) = 0; simp
    | ⟨1, _⟩ => change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inr (Sum.inr (k, 1))) = 0; simp

@[simp] theorem bracket_dEven_dEven (j₁ j₂ : Fin m) :
    ⁅dEven k₀ l₀ m Λ j₁, dEven k₀ l₀ m Λ j₂⁆ = 0 := by
  refine FlatLieAlgebra.ext k₀ l₀ m Λ fun idx ↦ ?_
  rcases idx with i | l | ⟨k, p⟩
  · rfl
  · rfl
  · match p with
    | ⟨0, _⟩ => change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inr (Sum.inr (k, 0))) = 0; simp
    | ⟨1, _⟩ => change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inr (Sum.inr (k, 1))) = 0; simp

@[simp] theorem bracket_dOdd_dEven (j₁ j₂ : Fin m) :
    ⁅dOdd k₀ l₀ m Λ j₁, dEven k₀ l₀ m Λ j₂⁆ = 0 := by
  refine FlatLieAlgebra.ext k₀ l₀ m Λ fun idx ↦ ?_
  rcases idx with i | l | ⟨k, p⟩
  · rfl
  · rfl
  · match p with
    | ⟨0, _⟩ => change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inr (Sum.inr (k, 0))) = 0; simp
    | ⟨1, _⟩ => change flatLieBracket k₀ l₀ m Λ _ _ (Sum.inr (Sum.inr (k, 1))) = 0; simp

end FlatLieAlgebraInstances

/-- `Λ : Matrix (Fin m) (Fin k₀) ℝ` is a valid *characteristic matrix* of a noncommutative flat
Lie algebra (`arXiv:2310.12966v2`, Section 2.2, `eq:weightaction`): `k₀ ≤ m`, no row of `Λ`
vanishes, `Λ` has linearly independent columns (`ker Λ = 0`), and the first `k₀` rows are linearly
independent. -/
@[expose] def IsCharacteristicMatrix {k₀ m : ℕ} (Λ : Matrix (Fin m) (Fin k₀) ℝ) : Prop :=
  ∃ hkm : k₀ ≤ m,
    (∀ j : Fin m, Λ j ≠ 0) ∧
    LinearIndependent ℝ (fun i : Fin k₀ ↦ Λ.col i) ∧
    LinearIndependent ℝ (fun j : Fin k₀ ↦ Λ (Fin.castLE hkm j))

/-- A characteristic matrix `Λ` has multiplicity-free weights if no row `L_j` equals `± L_i` for
`i ≠ j` (`arXiv:2310.12966v2`, Section 2.3, Definition 2.3 `def:nondeg`). -/
@[expose] def IsNondegenerateCharMatrix {k₀ m : ℕ} (Λ : Matrix (Fin m) (Fin k₀) ℝ) : Prop :=
  ∀ i j : Fin m, i ≠ j → ∀ ε : ℝ, ε = 1 ∨ ε = -1 → Λ j ≠ ε • Λ i

end FlatLieDefs

end Papers.arxiv_2310_12966
