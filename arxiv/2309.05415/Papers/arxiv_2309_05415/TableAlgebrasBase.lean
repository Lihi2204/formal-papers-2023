module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Araghi Rostami, P. Niroomand, "On the
   Schur multipliers of Lie superalgebras of maximal class", arXiv:2309.05415v2,
   https://arxiv.org/abs/2309.05415v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05415/README.md.
-/

public import Papers.arxiv_2309_05415.Defs
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generic Framework for Concrete Table Lie Superalgebras

This module constructs a uniform block-bilinear Lie superalgebra framework on
`(Fin m → K) × (Fin n → K)` with the canonical `ZMod 2`-grading `LieSuperalgebra.abelianGrading`
together with block `2`-cocycle builders and a general dual-basis theorem
`schurBasisEquivAbelian` computing exact graded `LieSuperalgebra.Equiv` isomorphisms
`M(L) ≃ A(p | q)`, superdimensions, `s(L)` / `t(L)` invariants, derived submodules `L²`, and
nilpotency classes.

Concrete realizations of the benchmark and Tables 1–6 algebras are built on top of this framework
in downstream `TableAlgebras*` modules.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence
- `main.tex` (`arXiv:2309.05415v2`): Table definitions
  (L194-287) and exterior-square method of Theorem `t` (L290-330).

## Formalization notes
- None in this generic framework module (table-specific typos are documented in the concrete
  table modules).
-/

public section

namespace Papers.arxiv_2309_05415

open Superalgebra LieSuperalgebra

/-! ### Standard basis vectors and block-bilinear Lie superalgebra builders -/

section BasisAndBracket

/-- Standard even basis vector `eᵢ` in `(Fin m → K) × (Fin n → K)`. -/
def ev (K : Type*) [CommRing K] {m n : ℕ} (i : Fin m) : (Fin m → K) × (Fin n → K) :=
  (Pi.single i 1, 0)

theorem ev_def (K : Type*) [CommRing K] {m n : ℕ} (i : Fin m) :
    ev K (n := n) i = (Pi.single i 1, 0) := by rfl

@[simp]
theorem ev_fst (K : Type*) [CommRing K] {m n : ℕ} (i : Fin m) :
    (ev K (n := n) i).1 = Pi.single i 1 := by rfl

@[simp]
theorem ev_snd (K : Type*) [CommRing K] {m n : ℕ} (i : Fin m) :
    (ev K (n := n) i).2 = 0 := by rfl

/-- Standard odd basis vector `εₐ` in `(Fin m → K) × (Fin n → K)`. -/
def od (K : Type*) [CommRing K] {m n : ℕ} (a : Fin n) : (Fin m → K) × (Fin n → K) :=
  (0, Pi.single a 1)

theorem od_def (K : Type*) [CommRing K] {m n : ℕ} (a : Fin n) :
    od K (m := m) a = (0, Pi.single a 1) := by rfl

@[simp]
theorem od_fst (K : Type*) [CommRing K] {m n : ℕ} (a : Fin n) :
    (od K (m := m) a).1 = 0 := by rfl

@[simp]
theorem od_snd (K : Type*) [CommRing K] {m n : ℕ} (a : Fin n) :
    (od K (m := m) a).2 = Pi.single a 1 := by rfl

theorem mem_abelianSuper_zero_iff (K : Type*) [CommRing K] {m n : ℕ}
    {x : (Fin m → K) × (Fin n → K)} :
    x ∈ abelianGrading K m n 0 ↔ x.2 = 0 :=
  mem_prodGrading_zero_iff K (Fin m → K) (Fin n → K)

theorem mem_abelianSuper_one_iff (K : Type*) [CommRing K] {m n : ℕ}
    {x : (Fin m → K) × (Fin n → K)} :
    x ∈ abelianGrading K m n 1 ↔ x.1 = 0 :=
  mem_prodGrading_one_iff K (Fin m → K) (Fin n → K)

theorem ev_mem_zero (K : Type*) [CommRing K] {m n : ℕ} (i : Fin m) :
    ev K (n := n) i ∈ abelianGrading K m n 0 := by
  rw [mem_abelianSuper_zero_iff, ev_snd]

theorem od_mem_one (K : Type*) [CommRing K] {m n : ℕ} (a : Fin n) :
    od K (m := m) a ∈ abelianGrading K m n 1 := by
  rw [mem_abelianSuper_one_iff, od_fst]

theorem ev_ne_zero (K : Type*) [CommRing K] [Nontrivial K] {m n : ℕ} (i : Fin m) :
    ev K (n := n) i ≠ 0 := by
  intro h
  have := congrArg (fun x : (Fin m → K) × (Fin n → K) ↦ x.1 i) h
  simp at this

theorem od_ne_zero (K : Type*) [CommRing K] [Nontrivial K] {m n : ℕ} (a : Fin n) :
    od K (m := m) a ≠ 0 := by
  intro h
  have := congrArg (fun x : (Fin m → K) × (Fin n → K) ↦ x.2 a) h
  simp at this

/-- Coordinate linear functional on the even part of `(Fin m → K) × (Fin n → K)`. -/
def fstCoord (K : Type*) [CommRing K] {m n : ℕ} (i : Fin m) :
    (Fin m → K) × (Fin n → K) →ₗ[K] K where
  toFun x := x.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem fstCoord_apply (K : Type*) [CommRing K] {m n : ℕ} (i : Fin m)
    (x : (Fin m → K) × (Fin n → K)) : fstCoord K i x = x.1 i := by rfl

/-- Coordinate linear functional on the odd part of `(Fin m → K) × (Fin n → K)`. -/
def sndCoord (K : Type*) [CommRing K] {m n : ℕ} (a : Fin n) :
    (Fin m → K) × (Fin n → K) →ₗ[K] K where
  toFun x := x.2 a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem sndCoord_apply (K : Type*) [CommRing K] {m n : ℕ} (a : Fin n)
    (x : (Fin m → K) × (Fin n → K)) : sndCoord K a x = x.2 a := by rfl

/-- Every element of `(Fin m → K) × (Fin n → K)` expands in the `ev` / `od` basis. -/
theorem eq_sum_ev_add_sum_od {K : Type*} [CommRing K] {m n : ℕ}
    (x : (Fin m → K) × (Fin n → K)) :
    x = ∑ i : Fin m, x.1 i • ev K i + ∑ a : Fin n, x.2 a • od K a := by
  ext k
  · simp [ev_def, od_def, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp [ev_def, od_def, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

/-- Helper for constructing bilinear maps into function spaces `(γ → K)`. -/
def mkPiBilinear {K : Type*} [CommRing K] {α β γ : Type*}
    (f : (α → K) → (β → K) → γ → K)
    (hadd₁ : ∀ x₁ x₂ y c, f (x₁ + x₂) y c = f x₁ y c + f x₂ y c)
    (hsmul₁ : ∀ r x y c, f (r • x) y c = r * f x y c)
    (hadd₂ : ∀ x y₁ y₂ c, f x (y₁ + y₂) c = f x y₁ c + f x y₂ c)
    (hsmul₂ : ∀ r x y c, f x (r • y) c = r * f x y c) :
    (α → K) →ₗ[K] (β → K) →ₗ[K] (γ → K) :=
  LinearMap.mk₂ K f
    (fun x₁ x₂ y ↦ funext (hadd₁ x₁ x₂ y))
    (fun r x y ↦ funext (hsmul₁ r x y))
    (fun x y₁ y₂ ↦ funext (hadd₂ x y₁ y₂))
    (fun r x y ↦ funext (hsmul₂ r x y))

@[simp]
theorem mkPiBilinear_apply {K : Type*} [CommRing K] {α β γ : Type*}
    (f : (α → K) → (β → K) → γ → K)
    (hadd₁ : ∀ x₁ x₂ y c, f (x₁ + x₂) y c = f x₁ y c + f x₂ y c)
    (hsmul₁ : ∀ r x y c, f (r • x) y c = r * f x y c)
    (hadd₂ : ∀ x y₁ y₂ c, f x (y₁ + y₂) c = f x y₁ c + f x y₂ c)
    (hsmul₂ : ∀ r x y c, f x (r • y) c = r * f x y c)
    (x : α → K) (y : β → K) :
    mkPiBilinear f hadd₁ hsmul₁ hadd₂ hsmul₂ x y = f x y := by rfl

/-- Helper for constructing bilinear forms into `K` on function spaces. -/
def mkFormBilinear {K : Type*} [CommRing K] {α β : Type*}
    (f : (α → K) → (β → K) → K)
    (hadd₁ : ∀ x₁ x₂ y, f (x₁ + x₂) y = f x₁ y + f x₂ y)
    (hsmul₁ : ∀ r x y, f (r • x) y = r * f x y)
    (hadd₂ : ∀ x y₁ y₂, f x (y₁ + y₂) = f x y₁ + f x y₂)
    (hsmul₂ : ∀ r x y, f x (r • y) = r * f x y) :
    (α → K) →ₗ[K] (β → K) →ₗ[K] K :=
  LinearMap.mk₂ K f hadd₁ hsmul₁ hadd₂ hsmul₂

@[simp]
theorem mkFormBilinear_apply {K : Type*} [CommRing K] {α β : Type*}
    (f : (α → K) → (β → K) → K)
    (hadd₁ : ∀ x₁ x₂ y, f (x₁ + x₂) y = f x₁ y + f x₂ y)
    (hsmul₁ : ∀ r x y, f (r • x) y = r * f x y)
    (hadd₂ : ∀ x y₁ y₂, f x (y₁ + y₂) = f x y₁ + f x y₂)
    (hsmul₂ : ∀ r x y, f x (r • y) = r * f x y)
    (x : α → K) (y : β → K) :
    mkFormBilinear f hadd₁ hsmul₁ hadd₂ hsmul₂ x y = f x y := by rfl

/-- Parity-preserving `K`-bilinear bracket assembled from block maps `(b00, b01, b11)`. -/
def mkTableBracket {K : Type*} [CommRing K] {m n : ℕ}
    (b00 : (Fin m → K) →ₗ[K] (Fin m → K) →ₗ[K] (Fin m → K))
    (b01 : (Fin m → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (b11 : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin m → K)) :
    ((Fin m → K) × (Fin n → K)) →ₗ[K]
      ((Fin m → K) × (Fin n → K)) →ₗ[K] ((Fin m → K) × (Fin n → K)) :=
  LinearMap.mk₂ K
    (fun x y ↦ (b00 x.1 y.1 + b11 x.2 y.2, b01 x.1 y.2 - b01 y.1 x.2))
    (fun _ _ _ ↦ Prod.ext (by simp; abel) (by simp; abel))
    (fun _ _ _ ↦ Prod.ext (by simp [smul_add]) (by simp [smul_sub]))
    (fun _ _ _ ↦ Prod.ext (by simp; abel) (by simp; abel))
    (fun _ _ _ ↦ Prod.ext (by simp [smul_add]) (by simp [smul_sub]))

@[simp]
theorem mkTableBracket_apply {K : Type*} [CommRing K] {m n : ℕ}
    (b00 : (Fin m → K) →ₗ[K] (Fin m → K) →ₗ[K] (Fin m → K))
    (b01 : (Fin m → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (b11 : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin m → K))
    (x y : (Fin m → K) × (Fin n → K)) :
    mkTableBracket b00 b01 b11 x y =
      (b00 x.1 y.1 + b11 x.2 y.2, b01 x.1 y.2 - b01 y.1 x.2) := by rfl

/-- Construct a `LieSuperalgebra K (abelianGrading K m n)` from block maps `(b00, b01, b11)`
and the four graded Lie identities. -/
@[instance_reducible]
def mkTableLieSuperalgebra {K : Type*} [CommRing K] {m n : ℕ}
    (b00 : (Fin m → K) →ₗ[K] (Fin m → K) →ₗ[K] (Fin m → K))
    (b01 : (Fin m → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (b11 : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin m → K))
    (h00_skew : ∀ x y, b00 x y = -b00 y x)
    (h11_sym : ∀ u v, b11 u v = b11 v u)
    (h00_jac : ∀ x y z, b00 x (b00 y z) = b00 (b00 x y) z + b00 y (b00 x z))
    (h01_rep : ∀ x y u, b01 x (b01 y u) = b01 (b00 x y) u + b01 y (b01 x u))
    (h11_deriv : ∀ x u v, b00 x (b11 u v) = b11 (b01 x u) v + b11 u (b01 x v))
    (h111_cyc : ∀ u v w, b01 (b11 u v) w + b01 (b11 v w) u + b01 (b11 w u) v = 0) :
    LieSuperalgebra K (abelianGrading K m n) where
  bracket := mkTableBracket b00 b01 b11
  bracket_mem_grading {i j x y} hx hy := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [mem_abelianSuper_zero_iff] at hx hy
      rw [add_zero, mem_abelianSuper_zero_iff]; simp [hx, hy]
    · rw [mem_abelianSuper_zero_iff] at hx
      rw [mem_abelianSuper_one_iff] at hy
      rw [zero_add, mem_abelianSuper_one_iff]; simp [hx, hy]
    · rw [mem_abelianSuper_one_iff] at hx
      rw [mem_abelianSuper_zero_iff] at hy
      rw [add_zero, mem_abelianSuper_one_iff]; simp [hx, hy]
    · rw [mem_abelianSuper_one_iff] at hx hy
      rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_abelianSuper_zero_iff]; simp [hx, hy]
  bracket_skew {i j x y} hx hy := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [mem_abelianSuper_zero_iff] at hx hy
      refine Prod.ext ?_ ?_ <;> simp [hx, hy, h00_skew x.1 y.1]
    · rw [mem_abelianSuper_zero_iff] at hx; rw [mem_abelianSuper_one_iff] at hy
      refine Prod.ext ?_ ?_ <;> simp [hx, hy]
    · rw [mem_abelianSuper_one_iff] at hx; rw [mem_abelianSuper_zero_iff] at hy
      refine Prod.ext ?_ ?_ <;> simp [hx, hy]
    · rw [mem_abelianSuper_one_iff] at hx hy
      refine Prod.ext ?_ ?_ <;> simp [hx, hy, h11_sym x.2 y.2]
  bracket_jacobi {i j x y} z hx hy := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [mem_abelianSuper_zero_iff] at hx hy
      refine Prod.ext ?_ ?_
      · simp [hx, hy, h00_jac x.1 y.1 z.1]
      · simp only [mkTableBracket_apply, hx, hy, map_zero, LinearMap.zero_apply, add_zero,
          sub_zero, koszulSign_zero_left, one_smul, Prod.snd_add]
        exact h01_rep x.1 y.1 z.2
    · rw [mem_abelianSuper_zero_iff] at hx; rw [mem_abelianSuper_one_iff] at hy
      refine Prod.ext ?_ ?_
      · simp [hx, hy, h11_deriv x.1 y.2 z.2]
      · have hr := h01_rep z.1 x.1 y.2
        rw [h00_skew z.1 x.1, map_neg, LinearMap.neg_apply] at hr
        simp only [mkTableBracket_apply, hx, hy, map_zero, LinearMap.zero_apply, zero_add,
          add_zero, sub_zero, zero_sub, map_neg, koszulSign_zero_left, one_smul, Prod.snd_add]
        rw [hr]; abel
    · rw [mem_abelianSuper_one_iff] at hx; rw [mem_abelianSuper_zero_iff] at hy
      refine Prod.ext ?_ ?_
      · have hd := h11_deriv y.1 x.2 z.2
        simp only [mkTableBracket_apply, hx, hy, map_zero, LinearMap.zero_apply, zero_add,
          add_zero, sub_zero, zero_sub, map_neg, LinearMap.neg_apply, koszulSign_zero_right,
          one_smul, Prod.fst_add]
        rw [hd]; abel
      · have hr := h01_rep z.1 y.1 x.2
        rw [h00_skew z.1 y.1, map_neg, LinearMap.neg_apply] at hr
        simp only [mkTableBracket_apply, hx, hy, map_zero, LinearMap.zero_apply, zero_add,
          add_zero, sub_zero, zero_sub, map_neg, koszulSign_zero_right, one_smul, Prod.snd_add]
        rw [hr]; abel
    · rw [mem_abelianSuper_one_iff] at hx hy
      refine Prod.ext ?_ ?_
      · have hd := h11_deriv z.1 x.2 y.2
        have hb : b00 (b11 x.2 y.2) z.1 = -b00 z.1 (b11 x.2 y.2) := h00_skew _ _
        simp only [mkTableBracket_apply, hx, hy, map_zero, LinearMap.zero_apply, zero_add,
          add_zero, sub_zero, zero_sub, map_neg, koszulSign_one_one,
          Units.neg_smul, one_smul, Prod.fst_add, Prod.fst_neg]
        rw [hb, hd, h11_sym y.2 (b01 z.1 x.2)]; abel
      · have hc := h111_cyc x.2 y.2 z.2
        rw [h11_sym z.2 x.2] at hc
        simp only [mkTableBracket_apply, hx, hy, map_zero, LinearMap.zero_apply, zero_add,
          add_zero, sub_zero, zero_sub, map_neg, neg_zero, koszulSign_one_one,
          Units.neg_smul, one_smul, Prod.snd_add, Prod.snd_neg, neg_neg]
        have hsum : b01 (b11 x.2 y.2) z.2 + b01 (b11 x.2 z.2) y.2 + b01 (b11 y.2 z.2) x.2 = 0 := by
          rw [add_right_comm]
          exact hc
        rw [eq_neg_of_add_eq_zero_right hsum, neg_neg]

theorem mkTableLieSuperalgebra_bracket {K : Type*} [CommRing K] {m n : ℕ}
    (b00 : (Fin m → K) →ₗ[K] (Fin m → K) →ₗ[K] (Fin m → K))
    (b01 : (Fin m → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (b11 : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin m → K))
    (h00_skew : ∀ x y, b00 x y = -b00 y x)
    (h11_sym : ∀ u v, b11 u v = b11 v u)
    (h00_jac : ∀ x y z, b00 x (b00 y z) = b00 (b00 x y) z + b00 y (b00 x z))
    (h01_rep : ∀ x y u, b01 x (b01 y u) = b01 (b00 x y) u + b01 y (b01 x u))
    (h11_deriv : ∀ x u v, b00 x (b11 u v) = b11 (b01 x u) v + b11 u (b01 x v))
    (h111_cyc : ∀ u v w, b01 (b11 u v) w + b01 (b11 v w) u + b01 (b11 w u) v = 0)
    (x y : (Fin m → K) × (Fin n → K)) :
    (mkTableLieSuperalgebra b00 b01 b11 h00_skew h11_sym h00_jac h01_rep h11_deriv
      h111_cyc).bracket x y = mkTableBracket b00 b01 b11 x y := by rfl

/-- Specialized builder when the even-even bracket `b00` vanishes. -/
@[instance_reducible]
def mkZeroEvenLieSuperalgebra {K : Type*} [CommRing K] {m n : ℕ}
    (b01 : (Fin m → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (b11 : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin m → K))
    (h11_sym : ∀ u v, b11 u v = b11 v u)
    (h01_rep : ∀ x y u, b01 x (b01 y u) = b01 y (b01 x u))
    (h11_deriv : ∀ x u v, b11 (b01 x u) v + b11 u (b01 x v) = 0)
    (h111_cyc : ∀ u v w, b01 (b11 u v) w + b01 (b11 v w) u + b01 (b11 w u) v = 0) :
    LieSuperalgebra K (abelianGrading K m n) :=
  mkTableLieSuperalgebra 0 b01 b11
    (fun _ _ ↦ by simp)
    h11_sym
    (fun _ _ _ ↦ by simp)
    (fun x y u ↦ by simp [h01_rep x y u])
    (fun x u v ↦ by simp [(h11_deriv x u v).symm])
    h111_cyc

theorem mkZeroEvenLieSuperalgebra_bracket {K : Type*} [CommRing K] {m n : ℕ}
    (b01 : (Fin m → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (b11 : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin m → K))
    (h11_sym : ∀ u v, b11 u v = b11 v u)
    (h01_rep : ∀ x y u, b01 x (b01 y u) = b01 y (b01 x u))
    (h11_deriv : ∀ x u v, b11 (b01 x u) v + b11 u (b01 x v) = 0)
    (h111_cyc : ∀ u v w, b01 (b11 u v) w + b01 (b11 v w) u + b01 (b11 w u) v = 0)
    (x y : (Fin m → K) × (Fin n → K)) :
    (mkZeroEvenLieSuperalgebra b01 b11 h11_sym h01_rep h11_deriv h111_cyc).bracket x y =
      mkTableBracket 0 b01 b11 x y := by rfl

end BasisAndBracket

/-! ### Block 2-cocycle builders -/

section CocycleBuilders

/-- Even parity bilinear form on `(Fin m → K) × (Fin n → K)` from `(f00, f11)`. -/
def evenCocycleForm {K : Type*} [CommRing K] {m n : ℕ}
    (f00 : (Fin m → K) →ₗ[K] (Fin m → K) →ₗ[K] K)
    (f11 : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K) :
    ((Fin m → K) × (Fin n → K)) →ₗ[K] ((Fin m → K) × (Fin n → K)) →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y ↦ f00 x.1 y.1 + f11 x.2 y.2)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)

@[simp]
theorem evenCocycleForm_apply {K : Type*} [CommRing K] {m n : ℕ}
    (f00 : (Fin m → K) →ₗ[K] (Fin m → K) →ₗ[K] K)
    (f11 : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K)
    (x y : (Fin m → K) × (Fin n → K)) :
    evenCocycleForm f00 f11 x y = f00 x.1 y.1 + f11 x.2 y.2 := by rfl

/-- Lift an even block 2-cocycle `(f00, f11)` to
`SuperExteriorSquare K (abelianGrading K m n)`. -/
noncomputable def evenCocycleLift {K : Type*} [CommRing K] {m n : ℕ}
    (b00 : (Fin m → K) →ₗ[K] (Fin m → K) →ₗ[K] (Fin m → K))
    (b01 : (Fin m → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (b11 : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin m → K))
    (inst : LieSuperalgebra K (abelianGrading K m n))
    (hbr : ∀ x y, inst.bracket x y = mkTableBracket b00 b01 b11 x y)
    (f00 : (Fin m → K) →ₗ[K] (Fin m → K) →ₗ[K] K)
    (f11 : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K)
    (hf00_skew : ∀ x y, f00 x y = -f00 y x)
    (hf00_self : ∀ x, f00 x x = 0)
    (hf11_sym : ∀ u v, f11 u v = f11 v u)
    (hf00_jac : ∀ x y z, f00 (b00 x y) z = f00 x (b00 y z) - f00 y (b00 x z))
    (hf11_deriv : ∀ x u v, f00 x (b11 u v) = f11 (b01 x u) v + f11 u (b01 x v)) :
    SuperExteriorSquare K (abelianGrading K m n) →ₗ[K] K :=
  SuperExteriorSquare.lift (abelianGrading K m n) (evenCocycleForm f00 f11)
    (fun {i j x y} hx hy ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;>
        rcases eq_zero_or_eq_one j with rfl | rfl
      · rw [mem_abelianSuper_zero_iff] at hx hy; simp [hx, hy, hf00_skew x.1 y.1]
      · rw [mem_abelianSuper_zero_iff] at hx; rw [mem_abelianSuper_one_iff] at hy; simp [hx, hy]
      · rw [mem_abelianSuper_one_iff] at hx; rw [mem_abelianSuper_zero_iff] at hy; simp [hx, hy]
      · rw [mem_abelianSuper_one_iff] at hx hy; simp [hx, hy, hf11_sym x.2 y.2])
    (fun {x} hx ↦ by
      rw [mem_abelianSuper_zero_iff] at hx
      simp [hx, hf00_self x.1])
    (fun {i j x y} w hx hy ↦ by
      change evenCocycleForm f00 f11 (inst.bracket x y) w =
        evenCocycleForm f00 f11 x (inst.bracket y w) -
          koszulSign i j • evenCocycleForm f00 f11 y (inst.bracket x w)
      simp only [hbr, mkTableBracket_apply, evenCocycleForm_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl <;>
        rcases eq_zero_or_eq_one j with rfl | rfl
      · rw [mem_abelianSuper_zero_iff] at hx hy
        simp [hx, hy, hf00_jac x.1 y.1 w.1]
      · rw [mem_abelianSuper_zero_iff] at hx; rw [mem_abelianSuper_one_iff] at hy
        simp [hx, hy, hf11_deriv x.1 y.2 w.2]
      · rw [mem_abelianSuper_one_iff] at hx; rw [mem_abelianSuper_zero_iff] at hy
        simp [hx, hy, hf11_deriv y.1 x.2 w.2]
      · rw [mem_abelianSuper_one_iff] at hx hy
        have hskew : f00 (b11 x.2 y.2) w.1 = -f00 w.1 (b11 x.2 y.2) := hf00_skew _ _
        simp only [hx, hy, map_zero, LinearMap.zero_apply, zero_add, sub_zero, zero_sub,
          map_neg, koszulSign_one_one, Units.neg_smul, one_smul, hskew,
          hf11_deriv w.1 x.2 y.2, hf11_sym y.2 (b01 w.1 x.2)]
        ring)

theorem evenCocycleLift_superWedge {K : Type*} [CommRing K] {m n : ℕ}
    (b00 : (Fin m → K) →ₗ[K] (Fin m → K) →ₗ[K] (Fin m → K))
    (b01 : (Fin m → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (b11 : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin m → K))
    (inst : LieSuperalgebra K (abelianGrading K m n))
    (hbr : ∀ x y, inst.bracket x y = mkTableBracket b00 b01 b11 x y)
    (f00 : (Fin m → K) →ₗ[K] (Fin m → K) →ₗ[K] K)
    (f11 : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K)
    (hf00_skew : ∀ x y, f00 x y = -f00 y x)
    (hf00_self : ∀ x, f00 x x = 0)
    (hf11_sym : ∀ u v, f11 u v = f11 v u)
    (hf00_jac : ∀ x y z, f00 (b00 x y) z = f00 x (b00 y z) - f00 y (b00 x z))
    (hf11_deriv : ∀ x u v, f00 x (b11 u v) = f11 (b01 x u) v + f11 u (b01 x v))
    (x y : (Fin m → K) × (Fin n → K)) :
    evenCocycleLift b00 b01 b11 inst hbr f00 f11 hf00_skew hf00_self hf11_sym hf00_jac
      hf11_deriv (superWedge (abelianGrading K m n) x y) = f00 x.1 y.1 + f11 x.2 y.2 := by
  rw [evenCocycleLift, SuperExteriorSquare.lift_superWedge, evenCocycleForm_apply]

/-- Odd parity bilinear form on `(Fin m → K) × (Fin n → K)` from `f01`. -/
def oddCocycleForm {K : Type*} [CommRing K] {m n : ℕ}
    (f01 : (Fin m → K) →ₗ[K] (Fin n → K) →ₗ[K] K) :
    ((Fin m → K) × (Fin n → K)) →ₗ[K] ((Fin m → K) × (Fin n → K)) →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y ↦ f01 x.1 y.2 - f01 y.1 x.2)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring)

@[simp]
theorem oddCocycleForm_apply {K : Type*} [CommRing K] {m n : ℕ}
    (f01 : (Fin m → K) →ₗ[K] (Fin n → K) →ₗ[K] K)
    (x y : (Fin m → K) × (Fin n → K)) :
    oddCocycleForm f01 x y = f01 x.1 y.2 - f01 y.1 x.2 := by rfl

/-- Lift an odd block 2-cocycle `f01` to
`SuperExteriorSquare K (abelianGrading K m n)`. -/
noncomputable def oddCocycleLift {K : Type*} [CommRing K] {m n : ℕ}
    (b00 : (Fin m → K) →ₗ[K] (Fin m → K) →ₗ[K] (Fin m → K))
    (b01 : (Fin m → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (b11 : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin m → K))
    (inst : LieSuperalgebra K (abelianGrading K m n))
    (hbr : ∀ x y, inst.bracket x y = mkTableBracket b00 b01 b11 x y)
    (h11_sym : ∀ u v, b11 u v = b11 v u)
    (f01 : (Fin m → K) →ₗ[K] (Fin n → K) →ₗ[K] K)
    (hf01_001 : ∀ x y u, f01 (b00 x y) u = f01 x (b01 y u) - f01 y (b01 x u))
    (hf01_111 : ∀ u v w, f01 (b11 u v) w + f01 (b11 v w) u + f01 (b11 w u) v = 0) :
    SuperExteriorSquare K (abelianGrading K m n) →ₗ[K] K :=
  SuperExteriorSquare.lift (abelianGrading K m n) (oddCocycleForm f01)
    (fun {i j x y} hx hy ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;>
        rcases eq_zero_or_eq_one j with rfl | rfl
      · rw [mem_abelianSuper_zero_iff] at hx hy; simp [hx, hy]
      · rw [mem_abelianSuper_zero_iff] at hx; rw [mem_abelianSuper_one_iff] at hy; simp [hx, hy]
      · rw [mem_abelianSuper_one_iff] at hx; rw [mem_abelianSuper_zero_iff] at hy; simp [hx, hy]
      · rw [mem_abelianSuper_one_iff] at hx hy; simp [hx, hy])
    (fun {x} hx ↦ by
      rw [mem_abelianSuper_zero_iff] at hx; simp [hx])
    (fun {i j x y} w hx hy ↦ by
      change oddCocycleForm f01 (inst.bracket x y) w =
        oddCocycleForm f01 x (inst.bracket y w) -
          koszulSign i j • oddCocycleForm f01 y (inst.bracket x w)
      simp only [hbr, mkTableBracket_apply, oddCocycleForm_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl <;>
        rcases eq_zero_or_eq_one j with rfl | rfl
      · rw [mem_abelianSuper_zero_iff] at hx hy
        simp [hx, hy, hf01_001 x.1 y.1 w.2]
      · rw [mem_abelianSuper_zero_iff] at hx; rw [mem_abelianSuper_one_iff] at hy
        simp [hx, hy, hf01_001 x.1 w.1 y.2]; ring
      · rw [mem_abelianSuper_one_iff] at hx; rw [mem_abelianSuper_zero_iff] at hy
        simp [hx, hy, hf01_001 y.1 w.1 x.2]
      · rw [mem_abelianSuper_one_iff] at hx hy
        have hc := hf01_111 x.2 y.2 w.2
        rw [h11_sym y.2 w.2, h11_sym w.2 x.2] at hc
        simp only [hx, hy, map_zero, LinearMap.zero_apply, zero_add, sub_zero,
          zero_sub, map_neg, neg_zero, koszulSign_one_one, Units.neg_smul, one_smul,
          neg_neg]
        rw [h11_sym y.2 w.2]
        rw [add_right_comm] at hc
        exact eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left hc))

theorem oddCocycleLift_superWedge {K : Type*} [CommRing K] {m n : ℕ}
    (b00 : (Fin m → K) →ₗ[K] (Fin m → K) →ₗ[K] (Fin m → K))
    (b01 : (Fin m → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (b11 : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin m → K))
    (inst : LieSuperalgebra K (abelianGrading K m n))
    (hbr : ∀ x y, inst.bracket x y = mkTableBracket b00 b01 b11 x y)
    (h11_sym : ∀ u v, b11 u v = b11 v u)
    (f01 : (Fin m → K) →ₗ[K] (Fin n → K) →ₗ[K] K)
    (hf01_001 : ∀ x y u, f01 (b00 x y) u = f01 x (b01 y u) - f01 y (b01 x u))
    (hf01_111 : ∀ u v w, f01 (b11 u v) w + f01 (b11 v w) u + f01 (b11 w u) v = 0)
    (x y : (Fin m → K) × (Fin n → K)) :
    oddCocycleLift b00 b01 b11 inst hbr h11_sym f01 hf01_001 hf01_111
      (superWedge (abelianGrading K m n) x y) = f01 x.1 y.2 - f01 y.1 x.2 := by
  rw [oddCocycleLift, SuperExteriorSquare.lift_superWedge, oddCocycleForm_apply]

end CocycleBuilders

/-! ### General dual-basis Schur multiplier theorem and exterior-square reductions -/

section SchurBasis

private lemma schurBasis_span_eq_top {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {p q d : ℕ}
    (u : Fin p → SuperExteriorSquare K ℒ)
    (v : Fin q → SuperExteriorSquare K ℒ)
    (s : Fin d → SuperExteriorSquare K ℒ)
    (hspan : ∀ x y : L, superWedge ℒ x y ∈
      Submodule.span K (Set.range u ∪ Set.range v ∪ Set.range s)) :
    Submodule.span K (Set.range u ∪ Set.range v ∪ Set.range s) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro w
  obtain ⟨t, rfl⟩ := (superWedgeRel ℒ).mkQ_surjective w
  induction t using TensorProduct.inductionOn with
  | tmul x y => rw [← superWedge_apply]; exact hspan x y
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

private lemma schurBasis_mem_span_decomp {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {p q d : ℕ}
    (u : Fin p → SuperExteriorSquare K ℒ)
    (v : Fin q → SuperExteriorSquare K ℒ)
    (s : Fin d → SuperExteriorSquare K ℒ)
    {w : SuperExteriorSquare K ℒ}
    (hwS : w ∈ Submodule.span K (Set.range u ∪ Set.range v ∪ Set.range s)) :
    ∃ (a : Fin p → K) (b : Fin q → K) (r : Fin d → K),
      w = ∑ i, a i • u i + ∑ j, b j • v j + ∑ l, r l • s l := by
  induction hwS using Submodule.span_induction with
  | mem z hz =>
    rcases hz with (⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨l, rfl⟩
    · exact ⟨Pi.single i 1, 0, 0, by simp⟩
    · exact ⟨0, Pi.single j 1, 0, by simp⟩
    · exact ⟨0, 0, Pi.single l 1, by simp⟩
  | zero => exact ⟨0, 0, 0, by simp⟩
  | add x y _ _ hx hy =>
    rcases hx with ⟨a₁, b₁, r₁, hx⟩
    rcases hy with ⟨a₂, b₂, r₂, hy⟩
    refine ⟨a₁ + a₂, b₁ + b₂, r₁ + r₂, ?_⟩
    rw [hx, hy]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  | smul c x _ hx =>
    rcases hx with ⟨a, b, r, hx⟩
    refine ⟨c • a, c • b, c • r, ?_⟩
    rw [hx]
    simp only [Pi.smul_apply, smul_eq_mul, smul_add, Finset.smul_sum, smul_smul]

/-- Any elements `u, v, s` with `u ∈ M(L)_0`, `v ∈ M(L)_1`, `L ∧ L = span(u ∪ v ∪ s)`, dual
2-cocycles `(Φ, Ψ)` on `(u, v)`, and dual functionals `α` on `κ(s)` induce a graded
`LieSuperalgebra.Equiv` from `SchurMultiplier K ℒ` to `abelianGrading K p q`. -/
noncomputable def schurBasisEquivAbelian
    {K L : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {p q d : ℕ}
    (u : Fin p → SuperExteriorSquare K ℒ)
    (v : Fin q → SuperExteriorSquare K ℒ)
    (s : Fin d → SuperExteriorSquare K ℒ)
    (Φ : Fin p → SuperExteriorSquare K ℒ →ₗ[K] K)
    (Ψ : Fin q → SuperExteriorSquare K ℒ →ₗ[K] K)
    (α : Fin d → L →ₗ[K] K)
    (hu_grade : ∀ i, u i ∈ superExteriorGrading ℒ 0)
    (hv_grade : ∀ j, v j ∈ superExteriorGrading ℒ 1)
    (hu_ker : ∀ i, exteriorKappa ℒ (u i) = 0)
    (hv_ker : ∀ j, exteriorKappa ℒ (v j) = 0)
    (hspan : ∀ x y : L, superWedge ℒ x y ∈
      Submodule.span K (Set.range u ∪ Set.range v ∪ Set.range s))
    (hΦ_u : ∀ i₁ i₂, Φ i₁ (u i₂) = if i₁ = i₂ then 1 else 0)
    (hΦ_v : ∀ i j, Φ i (v j) = 0)
    (hΨ_u : ∀ j i, Ψ j (u i) = 0)
    (hΨ_v : ∀ j₁ j₂, Ψ j₁ (v j₂) = if j₁ = j₂ then 1 else 0)
    (hα_s : ∀ l₁ l₂, α l₁ (exteriorKappa ℒ (s l₂)) = if l₁ = l₂ then 1 else 0) :
    let _ := decompositionSchurMultiplier ℒ
    let _ := schurMultiplierLieSuperalgebra ℒ
    let _ := abelianModel K p q
    LieSuperalgebra.Equiv K (schurMultiplierGrading K ℒ) (abelianGrading K p q) :=
  let _ := decompositionSuperExteriorGrading ℒ
  let _ := decompositionSchurMultiplier ℒ
  let _ := schurMultiplierLieSuperalgebra ℒ
  let _ := abelianModel K p q
  have hS_top := schurBasis_span_eq_top ℒ u v s hspan
  have hrep : ∀ w : SuperExteriorSquare K ℒ, w ∈ SchurMultiplier K ℒ →
      ∃ (a : Fin p → K) (b : Fin q → K),
        (w = ∑ i : Fin p, a i • u i + ∑ j : Fin q, b j • v j) ∧
        (∀ i, a i = Φ i w) ∧ (∀ j, b j = Ψ j w) := by
    intro w hw
    have hwS : w ∈ Submodule.span K (Set.range u ∪ Set.range v ∪ Set.range s) :=
      hS_top.symm ▸ trivial
    rcases schurBasis_mem_span_decomp ℒ u v s hwS with ⟨a, b, r, hw_eq⟩
    have hr0 : ∀ l : Fin d, r l = 0 := by
      intro l₀
      have hk := congrArg (exteriorKappa ℒ) hw_eq
      rw [(mem_schurMultiplier_iff).mp hw, map_add, map_add, map_sum, map_sum, map_sum] at hk
      simp only [map_smul, hu_ker, hv_ker, smul_zero, Finset.sum_const_zero, zero_add] at hk
      have hα := congrArg (α l₀) hk.symm
      rw [map_zero, map_sum] at hα
      simpa [map_smul, smul_eq_mul, hα_s] using hα
    have hw_uv : w = ∑ i : Fin p, a i • u i + ∑ j : Fin q, b j • v j := by
      rw [hw_eq]; simp [hr0]
    refine ⟨a, b, hw_uv, fun i₀ ↦ ?_, fun j₀ ↦ ?_⟩
    · have hΦ := congrArg (Φ i₀) hw_uv
      simp only [map_add, map_sum, map_smul, smul_eq_mul, hΦ_u, hΦ_v, mul_zero,
        Finset.sum_const_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte] at hΦ
      exact hΦ.symm
    · have hΨ := congrArg (Ψ j₀) hw_uv
      simp only [map_add, map_sum, map_smul, smul_eq_mul, hΨ_u, hΨ_v, mul_zero,
        Finset.sum_const_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte] at hΨ
      exact hΨ.symm
  let toLin : ↥(SchurMultiplier K ℒ) →ₗ[K] (Fin p → K) × (Fin q → K) :=
    { toFun := fun w ↦ (fun i ↦ Φ i w.1, fun j ↦ Ψ j w.1)
      map_add' := fun x y ↦ Prod.ext (funext fun _ ↦ map_add _ _ _) (funext fun _ ↦ map_add _ _ _)
      map_smul' := fun c x ↦ Prod.ext (funext fun _ ↦ map_smul _ _ _)
        (funext fun _ ↦ map_smul _ _ _) }
  let invLin : (Fin p → K) × (Fin q → K) →ₗ[K] ↥(SchurMultiplier K ℒ) :=
    { toFun := fun x ↦ ⟨∑ i, x.1 i • u i + ∑ j, x.2 j • v j, by
        rw [mem_schurMultiplier_iff, map_add, map_sum, map_sum]
        simp [map_smul, hu_ker, hv_ker]⟩
      map_add' := fun x y ↦ Subtype.ext <| by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib,
          Submodule.coe_add]
        abel
      map_smul' := fun c x ↦ Subtype.ext <| by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, smul_add,
          Finset.smul_sum, smul_smul, SetLike.val_smul, RingHom.id_apply] }
  let toHom : LieSuperalgebra.Hom K (schurMultiplierGrading K ℒ) (abelianGrading K p q) :=
    { toLinearMap := toLin
      map_mem' := fun {k} {w} hw ↦ by
        rcases hrep w.1 w.2 with ⟨a, b, hw_eq, ha, hb⟩
        have hu_sum : ∑ i, a i • u i ∈ superExteriorGrading ℒ 0 :=
          Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hu_grade i)
        have hv_sum : ∑ j, b j • v j ∈ superExteriorGrading ℒ 1 :=
          Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hv_grade j)
        rcases eq_zero_or_eq_one k with rfl | rfl
        · rw [mem_abelianSuper_zero_iff]
          have hw0 : w.1 ∈ superExteriorGrading ℒ 0 := by
            simpa [schurMultiplierGrading_def] using hw
          have hv0 : ∑ j, b j • v j ∈ superExteriorGrading ℒ 0 := by
            have hdiff : w.1 - ∑ i, a i • u i ∈ superExteriorGrading ℒ 0 := sub_mem hw0 hu_sum
            simpa [hw_eq] using hdiff
          have hv_zero : ∑ j, b j • v j = 0 := by
            have hmem : ∑ j, b j • v j ∈ superExteriorGrading ℒ 0 ⊓ superExteriorGrading ℒ 1 :=
              ⟨hv0, hv_sum⟩
            rwa [Superalgebra.inf_eq_bot (superExteriorGrading ℒ), Submodule.mem_bot] at hmem
          ext j
          change Ψ j w.1 = 0
          rw [← hb j]
          have hΨ := congrArg (Ψ j) hv_zero
          simp only [map_sum, map_smul, smul_eq_mul, hΨ_v, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, map_zero] at hΨ
          exact hΨ
        · rw [mem_abelianSuper_one_iff]
          have hw1 : w.1 ∈ superExteriorGrading ℒ 1 := by
            simpa [schurMultiplierGrading_def] using hw
          have hu1 : ∑ i, a i • u i ∈ superExteriorGrading ℒ 1 := by
            have hdiff : w.1 - ∑ j, b j • v j ∈ superExteriorGrading ℒ 1 := sub_mem hw1 hv_sum
            simpa [hw_eq] using hdiff
          have hu_zero : ∑ i, a i • u i = 0 := by
            have hmem : ∑ i, a i • u i ∈ superExteriorGrading ℒ 0 ⊓ superExteriorGrading ℒ 1 :=
              ⟨hu_sum, hu1⟩
            rwa [Superalgebra.inf_eq_bot (superExteriorGrading ℒ), Submodule.mem_bot] at hmem
          ext i
          change Φ i w.1 = 0
          rw [← ha i]
          have hΦ := congrArg (Φ i) hu_zero
          simp only [map_sum, map_smul, smul_eq_mul, hΦ_u, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, map_zero] at hΦ
          exact hΦ
      map_bracket' := fun x y ↦ by simp }
  let invHom : LieSuperalgebra.Hom K (abelianGrading K p q) (schurMultiplierGrading K ℒ) :=
    { toLinearMap := invLin
      map_mem' := fun {k} {x} hx ↦ by
        rw [schurMultiplierGrading_def, Superalgebra.mem_subGrading_iff]
        rcases eq_zero_or_eq_one k with rfl | rfl
        · rw [mem_abelianSuper_zero_iff] at hx
          change ∑ i, x.1 i • u i + ∑ j, x.2 j • v j ∈ superExteriorGrading ℒ 0
          rw [hx]; simp [Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hu_grade i)]
        · rw [mem_abelianSuper_one_iff] at hx
          change ∑ i, x.1 i • u i + ∑ j, x.2 j • v j ∈ superExteriorGrading ℒ 1
          rw [hx]; simp [Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hv_grade j)]
      map_bracket' := fun x y ↦ by simp }
  LieSuperalgebra.Equiv.ofHom toHom invHom
    (fun w ↦ Subtype.ext <| by
      rcases hrep w.1 w.2 with ⟨a, b, hw_eq, ha, hb⟩
      change ∑ i, Φ i w.1 • u i + ∑ j, Ψ j w.1 • v j = w.1
      conv_rhs => rw [hw_eq]
      simp [ha, hb])
    (fun x ↦ Prod.ext
      (funext fun i₀ ↦ by
        change Φ i₀ (∑ i, x.1 i • u i + ∑ j, x.2 j • v j) = x.1 i₀
        simp [map_add, map_sum, map_smul, hΦ_u, hΦ_v])
      (funext fun j₀ ↦ by
        change Ψ j₀ (∑ i, x.1 i • u i + ∑ j, x.2 j • v j) = x.2 j₀
        simp [map_add, map_sum, map_smul, hΨ_u, hΨ_v]))

/-- From a `LieSuperalgebra.Equiv` between `schurMultiplierGrading K ℒ` and
`abelianGrading K p q`, compute `schurSuperDim ℒ = (p, q)`. -/
theorem schurSuperDim_eq_of_equiv {K L : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup L]
    [Module K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {p q : ℕ}
    (e : let _ := decompositionSchurMultiplier ℒ
      let _ := schurMultiplierLieSuperalgebra ℒ
      let _ := abelianModel K p q
      LieSuperalgebra.Equiv K (schurMultiplierGrading K ℒ) (abelianGrading K p q)) :
    schurSuperDim ℒ = (p, q) := by
  let _ := decompositionSchurMultiplier ℒ
  let _ := schurMultiplierLieSuperalgebra ℒ
  let _ := abelianModel K p q
  have e0 : ↥(schurMultiplierGrading K ℒ 0) ≃ₗ[K] ↥(abelianGrading K p q 0) :=
    LinearEquiv.ofBijective
      { toFun := fun x ↦ ⟨e x.1, e.map_mem x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (map_smul e r x.1) }
      ⟨fun x y h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)),
       fun y ↦ ⟨⟨e.symm y.1, e.symm.map_mem y.2⟩, Subtype.ext (e.apply_symm_apply y.1)⟩⟩
  have e1 : ↥(schurMultiplierGrading K ℒ 1) ≃ₗ[K] ↥(abelianGrading K p q 1) :=
    LinearEquiv.ofBijective
      { toFun := fun x ↦ ⟨e x.1, e.map_mem x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (map_smul e r x.1) }
      ⟨fun x y h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)),
       fun y ↦ ⟨⟨e.symm y.1, e.symm.map_mem y.2⟩, Subtype.ext (e.apply_symm_apply y.1)⟩⟩
  rw [schurSuperDim_def, e0.finrank_eq, e1.finrank_eq,
    finrank_abelianGrading_zero, finrank_abelianGrading_one]

/-- From a `LieSuperalgebra.Equiv` between `schurMultiplierGrading K ℒ` and
`abelianGrading K p q`, compute `schurDim ℒ = p + q`. -/
theorem schurDim_eq_of_equiv {K L : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup L]
    [Module K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {p q : ℕ}
    (e : let _ := decompositionSchurMultiplier ℒ
      let _ := schurMultiplierLieSuperalgebra ℒ
      let _ := abelianModel K p q
      LieSuperalgebra.Equiv K (schurMultiplierGrading K ℒ) (abelianGrading K p q)) :
    schurDim ℒ = p + q := by
  let _ := decompositionSchurMultiplier ℒ
  let _ := schurMultiplierLieSuperalgebra ℒ
  let _ := abelianModel K p q
  have : FiniteDimensional K ↥(SchurMultiplier K ℒ) :=
    e.toLinearEquiv.symm.finiteDimensional
  have hsd := schurSuperDim_eq_of_equiv ℒ e
  rw [schurSuperDim_def] at hsd
  rw [Prod.mk.injEq] at hsd
  rw [schurDim_eq_even_add_odd ℒ, hsd.1, hsd.2]

/-- Express `SchurMultiplier K ℒ` as the span of the dual basis `(u, v)`. -/
theorem schurMultiplier_eq_span_of_schurBasis
    {K L : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {p q d : ℕ}
    (u : Fin p → SuperExteriorSquare K ℒ)
    (v : Fin q → SuperExteriorSquare K ℒ)
    (s : Fin d → SuperExteriorSquare K ℒ)
    (α : Fin d → L →ₗ[K] K)
    (hu_ker : ∀ i, exteriorKappa ℒ (u i) = 0)
    (hv_ker : ∀ j, exteriorKappa ℒ (v j) = 0)
    (hspan : ∀ x y : L, superWedge ℒ x y ∈
      Submodule.span K (Set.range u ∪ Set.range v ∪ Set.range s))
    (hα_s : ∀ l₁ l₂, α l₁ (exteriorKappa ℒ (s l₂)) = if l₁ = l₂ then 1 else 0) :
    SchurMultiplier K ℒ = Submodule.span K (Set.range u ∪ Set.range v) := by
  have hS_top := schurBasis_span_eq_top ℒ u v s hspan
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro w hw
    have hwS : w ∈ Submodule.span K (Set.range u ∪ Set.range v ∪ Set.range s) :=
      hS_top.symm ▸ trivial
    rcases schurBasis_mem_span_decomp ℒ u v s hwS with ⟨a, b, r, hw_eq⟩
    have hr0 : ∀ l : Fin d, r l = 0 := by
      intro l₀
      have hk := congrArg (exteriorKappa ℒ) hw_eq
      rw [(mem_schurMultiplier_iff).mp hw, map_add, map_add, map_sum, map_sum, map_sum] at hk
      simp only [map_smul, hu_ker, hv_ker, smul_zero, Finset.sum_const_zero, zero_add] at hk
      have hα := congrArg (α l₀) hk.symm
      rw [map_zero, map_sum] at hα
      simpa [map_smul, smul_eq_mul, hα_s] using hα
    rw [hw_eq]
    simp only [hr0, zero_smul, Finset.sum_const_zero, add_zero]
    exact add_mem
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Or.inl ⟨i, rfl⟩)))
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Or.inr ⟨j, rfl⟩)))
  · rintro z (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact (mem_schurMultiplier_iff).mpr (hu_ker i)
    · exact (mem_schurMultiplier_iff).mpr (hv_ker j)

/-- Express `derivedSubmodule ℒ` as the span of `exteriorKappa ℒ (s l)`. -/
theorem derivedSubmodule_eq_span_of_schurBasis
    {K L : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {p q d : ℕ}
    (u : Fin p → SuperExteriorSquare K ℒ)
    (v : Fin q → SuperExteriorSquare K ℒ)
    (s : Fin d → SuperExteriorSquare K ℒ)
    (hu_ker : ∀ i, exteriorKappa ℒ (u i) = 0)
    (hv_ker : ∀ j, exteriorKappa ℒ (v j) = 0)
    (hs_mem : ∀ l, exteriorKappa ℒ (s l) ∈ derivedSubmodule ℒ)
    (hspan : ∀ x y : L, superWedge ℒ x y ∈
      Submodule.span K (Set.range u ∪ Set.range v ∪ Set.range s)) :
    derivedSubmodule ℒ = Submodule.span K (Set.range (fun l ↦ exteriorKappa ℒ (s l))) := by
  have hmem : ∀ z ∈ Submodule.span K (Set.range u ∪ Set.range v ∪ Set.range s),
      exteriorKappa ℒ z ∈ Submodule.span K (Set.range (fun l ↦ exteriorKappa ℒ (s l))) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      rcases hw with (⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨l, rfl⟩
      · rw [hu_ker i]; exact zero_mem _
      · rw [hv_ker j]; exact zero_mem _
      · exact Submodule.subset_span ⟨l, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [derivedSubmodule_le_iff]
    intro x y
    rw [← exteriorKappa_superWedge ℒ x y]
    exact hmem _ (hspan x y)
  · rintro z ⟨l, rfl⟩; exact hs_mem l

/-- Dimension of `derivedSubmodule ℒ` when `(exteriorKappa ℒ (s l))` has a dual family `α`. -/
theorem finrank_derivedSubmodule_eq_of_schurBasis
    {K L : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {p q d : ℕ}
    (u : Fin p → SuperExteriorSquare K ℒ)
    (v : Fin q → SuperExteriorSquare K ℒ)
    (s : Fin d → SuperExteriorSquare K ℒ)
    (α : Fin d → L →ₗ[K] K)
    (hu_ker : ∀ i, exteriorKappa ℒ (u i) = 0)
    (hv_ker : ∀ j, exteriorKappa ℒ (v j) = 0)
    (hs_mem : ∀ l, exteriorKappa ℒ (s l) ∈ derivedSubmodule ℒ)
    (hspan : ∀ x y : L, superWedge ℒ x y ∈
      Submodule.span K (Set.range u ∪ Set.range v ∪ Set.range s))
    (hα_s : ∀ l₁ l₂, α l₁ (exteriorKappa ℒ (s l₂)) = if l₁ = l₂ then 1 else 0) :
    Module.finrank K ↥(derivedSubmodule ℒ) = d := by
  have hlin : LinearIndependent K (fun l ↦ exteriorKappa ℒ (s l)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc l₀
    have hα := congrArg (α l₀) hc
    rw [map_sum, map_zero] at hα
    simpa [map_smul, smul_eq_mul, hα_s] using hα
  rw [derivedSubmodule_eq_span_of_schurBasis ℒ u v s hu_ker hv_ker hs_mem hspan,
    finrank_span_eq_card hlin, Fintype.card_fin]

/-- Reduction of `∀ x y, superWedge _ x y ∈ S` to basis pairs `(ev i, ev j)` (`i < j`),
`(ev i, od b)`, and `(od a, od b)` (`a ≤ b`). -/
theorem span_superWedge_of_ev_od
    {K : Type*} [Field K] {m n : ℕ}
    {_inst : LieSuperalgebra K (abelianGrading K m n)}
    (S : Submodule K (SuperExteriorSquare K (abelianGrading K m n)))
    (hee : ∀ i j : Fin m, i < j →
      superWedge (abelianGrading K m n) (ev K i) (ev K j) ∈ S)
    (heo : ∀ (i : Fin m) (b : Fin n),
      superWedge (abelianGrading K m n) (ev K i) (od K b) ∈ S)
    (hoo : ∀ a b : Fin n, a ≤ b →
      superWedge (abelianGrading K m n) (od K a) (od K b) ∈ S) :
    ∀ x y : (Fin m → K) × (Fin n → K),
      superWedge (abelianGrading K m n) x y ∈ S := by
  let ℒ := abelianGrading K m n
  have hee_all : ∀ i j : Fin m, superWedge ℒ (ev K i) (ev K j) ∈ S := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hee i j hij
    · rw [superWedge_self_even ℒ (ev_mem_zero K i)]; exact zero_mem _
    · rw [superWedge_skew ℒ (ev_mem_zero K i) (ev_mem_zero K j), koszulSign_zero_left,
        one_smul]
      exact neg_mem (hee j i hij)
  have hoe_all : ∀ (a : Fin n) (j : Fin m), superWedge ℒ (od K a) (ev K j) ∈ S := by
    intro a j
    rw [superWedge_skew ℒ (od_mem_one K a) (ev_mem_zero K j), koszulSign_zero_right, one_smul]
    exact neg_mem (heo j a)
  have hoo_all : ∀ a b : Fin n, superWedge ℒ (od K a) (od K b) ∈ S := by
    intro a b
    rcases le_or_gt a b with hab | hab
    · exact hoo a b hab
    · rw [superWedge_skew ℒ (od_mem_one K a) (od_mem_one K b), koszulSign_one_one,
        Units.neg_smul, one_smul, neg_neg]
      exact hoo b a hab.le
  have hx_ev : ∀ (x : (Fin m → K) × (Fin n → K)) (j : Fin m),
      superWedge ℒ x (ev K j) ∈ S := by
    intro x j
    rw [eq_sum_ev_add_sum_od x]
    simp only [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply]
    exact add_mem
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hee_all i j))
      (Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (hoe_all a j))
  have hx_od : ∀ (x : (Fin m → K) × (Fin n → K)) (b : Fin n),
      superWedge ℒ x (od K b) ∈ S := by
    intro x b
    rw [eq_sum_ev_add_sum_od x]
    simp only [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply]
    exact add_mem
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (heo i b))
      (Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (hoo_all a b))
  intro x y
  rw [eq_sum_ev_add_sum_od y]
  simp only [map_add, map_sum, map_smul]
  exact add_mem
    (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hx_ev x j))
    (Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (hx_od x b))

/-! ### Exterior-square wedge identities and nilpotency / invariant helpers -/

theorem superWedge_skew_ee {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {x y : L} (hx : x ∈ ℒ 0) (hy : y ∈ ℒ 0) :
    superWedge ℒ x y = -superWedge ℒ y x := by
  rw [superWedge_skew ℒ hx hy, koszulSign_zero_left, one_smul]

theorem superWedge_skew_eo {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {x y : L} (hx : x ∈ ℒ 0) (hy : y ∈ ℒ 1) :
    superWedge ℒ x y = -superWedge ℒ y x := by
  rw [superWedge_skew ℒ hx hy, koszulSign_zero_left, one_smul]

theorem superWedge_skew_oe {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {x y : L} (hx : x ∈ ℒ 1) (hy : y ∈ ℒ 0) :
    superWedge ℒ x y = -superWedge ℒ y x := by
  rw [superWedge_skew ℒ hx hy, koszulSign_zero_right, one_smul]

theorem superWedge_skew_oo {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {x y : L} (hx : x ∈ ℒ 1) (hy : y ∈ ℒ 1) :
    superWedge ℒ x y = superWedge ℒ y x := by
  rw [superWedge_skew ℒ hx hy, koszulSign_one_one, Units.neg_smul, one_smul, neg_neg]

theorem superWedge_eq_zero_of_eq_neg {K L : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup L] [Module K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] {w : SuperExteriorSquare K ℒ} (h : w = -w) : w = 0 := by
  have h2 : (2 : K) • w = 0 := by
    rw [two_smul]
    conv_rhs => rw [← add_neg_cancel w]
    conv_lhs => rhs; rw [h]
  rw [← one_smul K w, ← invOf_mul_self (2 : K), mul_smul, h2, smul_zero]

theorem superWedge_bracket_self_self_eq_zero {K L : Type*} [Field K] [Invertible (3 : K)]
    [AddCommGroup L] [Module K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] {x : L} (hx : x ∈ ℒ 1) :
    superWedge ℒ (LieSuperalgebra.bracket ℒ x x) x = 0 := by
  have hjac := superWedge_jacobi ℒ x hx hx
  have hmem : LieSuperalgebra.bracket ℒ x x ∈ ℒ 0 := by
    rw [show (0 : ZMod 2) = 1 + 1 by decide]
    exact bracket_mem_grading hx hx
  rw [koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add,
    superWedge_skew_oe ℒ hx hmem] at hjac
  have h3 : (3 : K) • superWedge ℒ (LieSuperalgebra.bracket ℒ x x) x = 0 := by
    rw [show (3 : K) = 1 + 2 by norm_num, add_smul, one_smul, two_smul]
    conv_lhs => lhs; rw [hjac]
    abel
  rw [← one_smul K (superWedge ℒ (LieSuperalgebra.bracket ℒ x x) x), ← invOf_mul_self (3 : K),
    mul_smul, h3, smul_zero]

theorem bracketSubmodule_eq_of_span {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {A B : Submodule R L} {s : Set L} (hA : A = Submodule.span R s)
    (hle : ∀ a ∈ s, ∀ y : L, LieSuperalgebra.bracket ℒ a y ∈ B)
    (hge : B ≤ bracketSubmodule ℒ A ⊤) :
    bracketSubmodule ℒ A ⊤ = B := by
  refine le_antisymm ?_ hge
  rw [bracketSubmodule_le_iff]
  intro a ha y _
  rw [hA] at ha
  induction ha using Submodule.span_induction with
  | mem x hx => exact hle x hx y
  | zero => simp [zero_mem]
  | add x₁ x₂ _ _ hx₁ hx₂ => simp [add_mem hx₁ hx₂]
  | smul r x _ hx => simp [Submodule.smul_mem _ r hx]

theorem bracketSubmodule_eq_bot_of_span {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {A : Submodule R L} {s : Set L} (hA : A = Submodule.span R s)
    (h : ∀ a ∈ s, ∀ y : L, LieSuperalgebra.bracket ℒ a y = 0) :
    bracketSubmodule ℒ A ⊤ = ⊥ :=
  bracketSubmodule_eq_of_span ℒ hA (fun a ha y ↦ (Submodule.mem_bot R).mpr (h a ha y)) bot_le

theorem bracket_mem_bracketSubmodule {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {A B : Submodule R L} {a b : L} (ha : a ∈ A) (hb : b ∈ B) :
    LieSuperalgebra.bracket ℒ a b ∈ bracketSubmodule ℒ A B := by
  rw [bracketSubmodule_def]
  exact Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

theorem bracket_mem_submodule_of_ev_od {K : Type*} [CommRing K] {m n : ℕ}
    {_inst : LieSuperalgebra K (abelianGrading K m n)}
    {B : Submodule K ((Fin m → K) × (Fin n → K))}
    {x : (Fin m → K) × (Fin n → K)}
    (hev : ∀ i : Fin m, LieSuperalgebra.bracket (abelianGrading K m n) x (ev K i) ∈ B)
    (hod : ∀ a : Fin n, LieSuperalgebra.bracket (abelianGrading K m n) x (od K a) ∈ B)
    (y : (Fin m → K) × (Fin n → K)) :
    LieSuperalgebra.bracket (abelianGrading K m n) x y ∈ B := by
  rw [eq_sum_ev_add_sum_od y]
  simp only [map_add, map_sum, map_smul]
  exact add_mem
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hev i))
    (Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (hod a))

theorem bracket_eq_zero_of_ev_od {K : Type*} [CommRing K] {m n : ℕ}
    {_inst : LieSuperalgebra K (abelianGrading K m n)} {x : (Fin m → K) × (Fin n → K)}
    (hev : ∀ i : Fin m, LieSuperalgebra.bracket (abelianGrading K m n) x (ev K i) = 0)
    (hod : ∀ a : Fin n, LieSuperalgebra.bracket (abelianGrading K m n) x (od K a) = 0)
    (y : (Fin m → K) × (Fin n → K)) :
    LieSuperalgebra.bracket (abelianGrading K m n) x y = 0 := by
  rw [eq_sum_ev_add_sum_od y]
  simp [map_add, map_sum, map_smul, hev, hod]

theorem mem_centerSubmodule_of_ev_od {K : Type*} [CommRing K] {m n : ℕ}
    {_inst : LieSuperalgebra K (abelianGrading K m n)} {z : (Fin m → K) × (Fin n → K)}
    (hev : ∀ i : Fin m, LieSuperalgebra.bracket (abelianGrading K m n) z (ev K i) = 0)
    (hod : ∀ a : Fin n, LieSuperalgebra.bracket (abelianGrading K m n) z (od K a) = 0) :
    z ∈ centerSubmodule (abelianGrading K m n) := by
  rw [mem_centerSubmodule_iff]
  exact bracket_eq_zero_of_ev_od hev hod

theorem hasNilpotencyClass_two_of_span {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {s : Set L} (hder : derivedSubmodule ℒ = Submodule.span R s)
    (hzero : ∀ a ∈ s, ∀ y : L, LieSuperalgebra.bracket ℒ a y = 0)
    {v : L} (hv : v ∈ s) (hne : v ≠ 0) :
    HasNilpotencyClass ℒ 2 := by
  rw [hasNilpotencyClass_iff]
  refine ⟨by decide, ?_, ?_⟩
  · rw [lowerCentralSeries_add_one ℒ 2 (by decide), lowerCentralSeries_two]
    exact bracketSubmodule_eq_bot_of_span ℒ hder hzero
  · rw [lowerCentralSeries_two, hder]
    intro hbot
    have hmem : v ∈ (⊥ : Submodule R L) := hbot ▸ Submodule.subset_span hv
    exact hne ((Submodule.mem_bot R).mp hmem)

theorem hasNilpotencyClass_three_of_span {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {s₂ s₃ : Set L} (hder : derivedSubmodule ℒ = Submodule.span R s₂)
    (hle₃ : ∀ a ∈ s₂, ∀ y : L, LieSuperalgebra.bracket ℒ a y ∈ Submodule.span R s₃)
    (hge₃ : ∀ b ∈ s₃, b ∈ bracketSubmodule ℒ (derivedSubmodule ℒ) ⊤)
    (hzero : ∀ b ∈ s₃, ∀ y : L, LieSuperalgebra.bracket ℒ b y = 0)
    {v : L} (hv : v ∈ s₃) (hne : v ≠ 0) :
    HasNilpotencyClass ℒ 3 := by
  have hL3 : lowerCentralSeries ℒ 3 = Submodule.span R s₃ := by
    rw [lowerCentralSeries_add_one ℒ 2 (by decide), lowerCentralSeries_two]
    exact bracketSubmodule_eq_of_span ℒ hder hle₃ (Submodule.span_le.mpr hge₃)
  rw [hasNilpotencyClass_iff]
  refine ⟨by decide, ?_, ?_⟩
  · rw [lowerCentralSeries_add_one ℒ 3 (by decide)]
    exact bracketSubmodule_eq_bot_of_span ℒ hL3 hzero
  · rw [hL3]
    intro hbot
    have hmem : v ∈ (⊥ : Submodule R L) := hbot ▸ Submodule.subset_span hv
    exact hne ((Submodule.mem_bot R).mp hmem)

theorem hasNilpotencyClass_four_of_span {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {s₂ s₃ s₄ : Set L} (hder : derivedSubmodule ℒ = Submodule.span R s₂)
    (hle₃ : ∀ a ∈ s₂, ∀ y : L, LieSuperalgebra.bracket ℒ a y ∈ Submodule.span R s₃)
    (hge₃ : ∀ b ∈ s₃, b ∈ bracketSubmodule ℒ (derivedSubmodule ℒ) ⊤)
    (hle₄ : ∀ b ∈ s₃, ∀ y : L, LieSuperalgebra.bracket ℒ b y ∈ Submodule.span R s₄)
    (hge₄ : ∀ c ∈ s₄, c ∈ bracketSubmodule ℒ (lowerCentralSeries ℒ 3) ⊤)
    (hzero : ∀ c ∈ s₄, ∀ y : L, LieSuperalgebra.bracket ℒ c y = 0)
    {v : L} (hv : v ∈ s₄) (hne : v ≠ 0) :
    HasNilpotencyClass ℒ 4 := by
  have hL3 : lowerCentralSeries ℒ 3 = Submodule.span R s₃ := by
    rw [lowerCentralSeries_add_one ℒ 2 (by decide), lowerCentralSeries_two]
    exact bracketSubmodule_eq_of_span ℒ hder hle₃ (Submodule.span_le.mpr hge₃)
  have hL4 : lowerCentralSeries ℒ 4 = Submodule.span R s₄ := by
    rw [lowerCentralSeries_add_one ℒ 3 (by decide)]
    exact bracketSubmodule_eq_of_span ℒ hL3 hle₄ (Submodule.span_le.mpr hge₄)
  rw [hasNilpotencyClass_iff]
  refine ⟨by decide, ?_, ?_⟩
  · rw [lowerCentralSeries_add_one ℒ 4 (by decide)]
    exact bracketSubmodule_eq_bot_of_span ℒ hL4 hzero
  · rw [hL4]
    intro hbot
    have hmem : v ∈ (⊥ : Submodule R L) := hbot ▸ Submodule.subset_span hv
    exact hne ((Submodule.mem_bot R).mp hmem)

theorem isMaximalClass_of_finrank {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {m n d : ℕ} (h0 : Module.finrank K ↥(ℒ 0) = m) (h1 : Module.finrank K ↥(ℒ 1) = n)
    (hd : Module.finrank K ↥(derivedSubmodule ℒ) = d) (heq : d = m + n - 2) :
    IsMaximalClass ℒ := by
  rw [isMaximalClass_iff, h0, h1, hd, heq]

theorem isStrictMaximalClass_of_class {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {m n c : ℕ} (h0 : Module.finrank K ↥(ℒ 0) = m) (h1 : Module.finrank K ↥(ℒ 1) = n)
    (hc : HasNilpotencyClass ℒ c) (heq : c = m + n - 1) :
    IsStrictMaximalClass ℒ := by
  rw [isStrictMaximalClass_iff, h0, h1, ← heq]; exact hc

theorem sInvariant_eq_of_dim {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] {m n k : ℕ}
    (h0 : Module.finrank K ↥(ℒ 0) = m) (h1 : Module.finrank K ↥(ℒ 1) = n)
    (hs : schurDim ℒ = k) :
    sInvariant ℒ = (((m : ℤ) + n - 2) * (m + n - 1)) / 2 + n + 1 - k := by
  rw [sInvariant_def, h0, h1, hs]

theorem tInvariant_eq_of_dim {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] {m n k : ℕ}
    (h0 : Module.finrank K ↥(ℒ 0) = m) (h1 : Module.finrank K ↥(ℒ 1) = n)
    (hs : schurDim ℒ = k) :
    tInvariant ℒ = (((n : ℤ) + m) ^ 2 + (n - m)) / 2 - k := by
  rw [tInvariant_def, h0, h1, hs]

theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

end SchurBasis

end Papers.arxiv_2309_05415
