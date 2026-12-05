module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhash Mondal, Ripan Saha, "Nijenhuis
   operators on Leibniz algebras", arXiv:2306.06428, https://arxiv.org/abs/2306.06428, DOI:
   https://doi.org/10.1016/j.geomphys.2023.105057. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06428.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The 2-Dimensional Demir Leibniz Algebra, Matrix Nijenhuis Operators, and Rota-Baxter Equivalences

This module formalizes the examples, counterexamples, and operator equivalences from Section 2 of
Bibhash Mondal and Ripan Saha, *Nijenhuis operators on Leibniz algebras* (`arXiv:2306.06428v1`):
- The 2-dimensional non-Lie left Leibniz algebra `DemirLeibniz R` over arbitrary commutative rings
  `R`, together with its non-Lie witnesses over any nontrivial commutative ring.
- The classification of 2x2 matrix operators `DemirLeibniz.matOp a b c d` that are Nijenhuis
  operators on `DemirLeibniz R`, over arbitrary commutative rings, reduced rings, integral domains,
  and `ℝ`.
- Explicit counterexamples on `DemirLeibniz ℝ` refuting the transposed morphism direction in
  `\label{prop basic}` item 3 and separating the standard weighted Rota-Baxter identity from the
  source display with a repeated inner `N`.
- The equivalences between Nijenhuis operators, weighted Rota-Baxter operators, and modified
  Rota-Baxter operators under `N^2 = 0`, `N^2 = N`, and `N^2 = ± id`, together with non-scalar
  witnesses for all four operator regimes (`DemirLeibniz ℝ` and `DemirLeibniz ℂ`).

## Main declarations

- `Papers.arxiv_2306_06428.DemirLeibniz`: the 2-dimensional left Leibniz `R`-algebra with bracket
  `⁅e₂, e₁⁆ = ⁅e₂, e₂⁆ = e₁` and `⁅e₁, ·⁆ = 0`, plus `DemirLeibniz.mk`, `DemirLeibniz.e₁`,
  `DemirLeibniz.e₂`, `DemirLeibniz.eq_smul_e₁_add_smul_e₂`, `DemirLeibniz.lie_e₂_self_ne_zero`,
  `DemirLeibniz.exists_lie_self_ne_zero`, and `DemirLeibniz.leibnizKernel_ne_bot`.
- `Papers.arxiv_2306_06428.DemirLeibniz.matOp`,
  `Papers.arxiv_2306_06428.DemirLeibniz.isNijenhuisOp_matOp_iff`,
  `Papers.arxiv_2306_06428.DemirLeibniz.isNijenhuisOp_matOp_iff_of_isReduced`,
  `Papers.arxiv_2306_06428.DemirLeibniz.isNijenhuisOp_matOp_iff_of_isDomain`,
  `Papers.arxiv_2306_06428.DemirLeibniz.isNijenhuisOp_matOp_real_iff`: 2x2 matrix linear
  endomorphisms and exact Nijenhuis characterizations.
- `Papers.arxiv_2306_06428.DemirLeibniz.two_smul_id_not_map_lie_toDeformed`,
  `Papers.arxiv_2306_06428.DemirLeibniz.two_smul_id_rotaBaxter_vs_literalPaper`: counterexamples
  on `DemirLeibniz ℝ` for the transposed deformed-bracket morphism and the repeated-`N` weighted
  Rota-Baxter display.
- `Papers.arxiv_2306_06428.isNijenhuisOp_iff_isRotaBaxterOp_zero_of_sq_eq_zero`,
  `Papers.arxiv_2306_06428.isNijenhuisOp_iff_rotaBaxter_of_sq_eq_zero`,
  `Papers.arxiv_2306_06428.isNijenhuisOp_iff_isRotaBaxterOp_neg_one_of_idem`,
  `Papers.arxiv_2306_06428.isNijenhuisOp_iff_isModifiedRotaBaxterOp_neg_one_of_sq_eq_id`,
  `Papers.arxiv_2306_06428.isNijenhuisOp_iff_isModifiedRotaBaxterOp_one_of_sq_eq_neg_id`:
  equivalences between Nijenhuis, Rota-Baxter, and modified Rota-Baxter operators, plus non-scalar
  witnesses `matOp_sq_eq_zero_witness`, `matOp_idem_witness`, `matOp_sq_eq_id_witness`, and
  `matOp_sq_eq_neg_id_witness`.

## Source correspondence

- `main.tex`, `\label{exam leib}` (lines 131–133):
  `Papers.arxiv_2306_06428.DemirLeibniz`, `Papers.arxiv_2306_06428.DemirLeibniz.e₁`,
  `Papers.arxiv_2306_06428.DemirLeibniz.e₂`,
  `Papers.arxiv_2306_06428.DemirLeibniz.instLeftLeibnizRing`,
  `Papers.arxiv_2306_06428.DemirLeibniz.instLeftLeibnizAlgebra`,
  `Papers.arxiv_2306_06428.DemirLeibniz.leibnizKernel_ne_bot`.
- `main.tex`, `\label{chap2}` (lines 216–255):
  `Papers.arxiv_2306_06428.DemirLeibniz.matOp`,
  `Papers.arxiv_2306_06428.DemirLeibniz.isNijenhuisOp_matOp_iff`,
  `Papers.arxiv_2306_06428.DemirLeibniz.isNijenhuisOp_matOp_iff_of_isDomain`,
  `Papers.arxiv_2306_06428.DemirLeibniz.isNijenhuisOp_matOp_real_iff`.
- `main.tex`, `\label{prop basic}` (line 163):
  `Papers.arxiv_2306_06428.DemirLeibniz.two_smul_id_not_map_lie_toDeformed`.
- `main.tex`, `\label{chap2}` (lines 257–290):
  `Papers.arxiv_2306_06428.isNijenhuisOp_iff_isRotaBaxterOp_zero_of_sq_eq_zero`,
  `Papers.arxiv_2306_06428.isNijenhuisOp_iff_rotaBaxter_of_sq_eq_zero`,
  `Papers.arxiv_2306_06428.isNijenhuisOp_iff_isRotaBaxterOp_neg_one_of_idem`,
  `Papers.arxiv_2306_06428.isNijenhuisOp_iff_isModifiedRotaBaxterOp_neg_one_of_sq_eq_id`,
  `Papers.arxiv_2306_06428.isNijenhuisOp_iff_isModifiedRotaBaxterOp_one_of_sq_eq_neg_id`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06428

universe u v

/-! ### Two-dimensional Demir left Leibniz algebra -/

/-- The carrier `Fin 2 → R` of the 2-dimensional Demir left Leibniz algebra over `R`, with
standard basis `{e₁, e₂}` and bracket `⁅e₂, e₁⁆ = ⁅e₂, e₂⁆ = e₁`, `⁅e₁, ·⁆ = 0`. -/
def DemirLeibniz (R : Type u) : Type u := Fin 2 → R

namespace DemirLeibniz

section Basic

/-- Additive commutative group structure on `DemirLeibniz R` inherited coordinatewise from
`Fin 2 → R`. -/
instance instAddCommGroup (R : Type u) [AddCommGroup R] : AddCommGroup (DemirLeibniz R) :=
  inferInstanceAs (AddCommGroup (Fin 2 → R))

/-- `R`-module structure on `DemirLeibniz R` inherited coordinatewise from `Fin 2 → R`. -/
instance instModule (R : Type u) [Ring R] : Module R (DemirLeibniz R) :=
  inferInstanceAs (Module R (Fin 2 → R))

/-- `DemirLeibniz R` is inhabited by the zero vector whenever `R` has a `0`. -/
instance instInhabited (R : Type u) [Zero R] : Inhabited (DemirLeibniz R) :=
  ⟨fun _ ↦ 0⟩

@[simp] theorem zero_apply {R : Type u} [AddCommGroup R] (i : Fin 2) :
    (0 : DemirLeibniz R) i = 0 := rfl

@[simp] theorem add_apply {R : Type u} [AddCommGroup R] (x y : DemirLeibniz R) (i : Fin 2) :
    (x + y) i = x i + y i := rfl

@[simp] theorem neg_apply {R : Type u} [AddCommGroup R] (x : DemirLeibniz R) (i : Fin 2) :
    (-x) i = -x i := rfl

@[simp] theorem sub_apply {R : Type u} [AddCommGroup R] (x y : DemirLeibniz R) (i : Fin 2) :
    (x - y) i = x i - y i := rfl

@[simp] theorem smul_apply {R : Type u} [Ring R] (r : R) (x : DemirLeibniz R) (i : Fin 2) :
    (r • x) i = r * x i := rfl

/-- Constructs an element of `DemirLeibniz R` from its two coordinates `x₀, x₁ : R`. -/
def mk {R : Type u} (x₀ x₁ : R) : DemirLeibniz R := ![x₀, x₁]

/-- Definitional expansion of `DemirLeibniz.mk`. -/
theorem mk_def {R : Type u} (x₀ x₁ : R) : mk x₀ x₁ = ![x₀, x₁] := rfl

@[simp] theorem mk_zero {R : Type u} (x₀ x₁ : R) : mk x₀ x₁ 0 = x₀ := rfl

@[simp] theorem mk_one {R : Type u} (x₀ x₁ : R) : mk x₀ x₁ 1 = x₁ := rfl

/-- Two elements of `DemirLeibniz R` are equal if their coordinates at `0` and `1` agree. -/
@[ext] theorem ext {R : Type u} {x y : DemirLeibniz R} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) :
    x = y := by
  funext i
  fin_cases i
  · exact h₀
  · exact h₁

end Basic

section Algebra

/-- First standard basis vector `e₁ = (1, 0)` of `DemirLeibniz R`. -/
def e₁ (R : Type u) [CommRing R] : DemirLeibniz R := mk 1 0

/-- Second standard basis vector `e₂ = (0, 1)` of `DemirLeibniz R`. -/
def e₂ (R : Type u) [CommRing R] : DemirLeibniz R := mk 0 1

/-- Definitional formula for the first standard basis vector `e₁ R`. -/
theorem e₁_def (R : Type u) [CommRing R] : e₁ R = mk 1 0 := rfl

/-- Definitional formula for the second standard basis vector `e₂ R`. -/
theorem e₂_def (R : Type u) [CommRing R] : e₂ R = mk 0 1 := rfl

variable {R : Type u} [CommRing R]

@[simp] theorem e₁_zero : e₁ R 0 = 1 := rfl

@[simp] theorem e₁_one : e₁ R 1 = 0 := rfl

@[simp] theorem e₂_zero : e₂ R 0 = 0 := rfl

@[simp] theorem e₂_one : e₂ R 1 = 1 := rfl

/-- Every element of `DemirLeibniz R` expands in the standard basis `{e₁ R, e₂ R}`. -/
theorem eq_smul_e₁_add_smul_e₂ (x : DemirLeibniz R) : x = x 0 • e₁ R + x 1 • e₂ R := by
  ext <;> simp

/-- Left Leibniz bracket on `DemirLeibniz R`, determined on the standard basis by
`⁅e₂, e₁⁆ = ⁅e₂, e₂⁆ = e₁` and `⁅e₁, ·⁆ = 0`. -/
instance instBracket : Bracket (DemirLeibniz R) (DemirLeibniz R) where
  bracket x y := mk (x 1 * (y 0 + y 1)) 0

/-- Coordinate formula for the bracket on `DemirLeibniz R`. -/
theorem lie_def (x y : DemirLeibniz R) : ⁅x, y⁆ = mk (x 1 * (y 0 + y 1)) 0 := rfl

@[simp] theorem lie_apply_zero (x y : DemirLeibniz R) : ⁅x, y⁆ 0 = x 1 * (y 0 + y 1) := rfl

@[simp] theorem lie_apply_one (x y : DemirLeibniz R) : ⁅x, y⁆ 1 = 0 := rfl

/-- The bracket `⁅e₁ R, e₁ R⁆` vanishes. -/
@[simp] theorem lie_e₁_e₁ : ⁅e₁ R, e₁ R⁆ = 0 := by ext <;> simp

/-- The bracket `⁅e₁ R, e₂ R⁆` vanishes. -/
@[simp] theorem lie_e₁_e₂ : ⁅e₁ R, e₂ R⁆ = 0 := by ext <;> simp

/-- The bracket `⁅e₂ R, e₁ R⁆` equals `e₁ R`. -/
@[simp] theorem lie_e₂_e₁ : ⁅e₂ R, e₁ R⁆ = e₁ R := by ext <;> simp

/-- The bracket `⁅e₂ R, e₂ R⁆` equals `e₁ R`. -/
@[simp] theorem lie_e₂_e₂ : ⁅e₂ R, e₂ R⁆ = e₁ R := by ext <;> simp

/-- `DemirLeibniz R` forms a left Leibniz ring over any commutative ring `R`. -/
instance instLeftLeibnizRing : LeftLeibnizRing (DemirLeibniz R) where
  add_lie x y z := by ext <;> simp; ring
  lie_add x y z := by ext <;> simp; ring
  leibniz_lie x y z := by ext <;> simp; ring

/-- `DemirLeibniz R` forms a left Leibniz `R`-algebra over any commutative ring `R`. -/
instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra R (DemirLeibniz R) where
  smul_lie r x y := by ext <;> simp; ring
  lie_smul r x y := by ext <;> simp; ring

-- Explicit specialization to the real 2-dimensional Demir algebra `DemirLeibniz ℝ`.
example : LeftLeibnizAlgebra ℝ (DemirLeibniz ℝ) := inferInstance

/-- Over any nontrivial commutative ring `R`, `⁅e₂ R, e₂ R⁆ ≠ 0`, witnessing that
`DemirLeibniz R` is not a Lie algebra. -/
theorem lie_e₂_self_ne_zero [Nontrivial R] : ⁅e₂ R, e₂ R⁆ ≠ 0 := by
  intro h
  have h0 : (e₁ R) 0 = (0 : DemirLeibniz R) 0 := by
    simpa [lie_e₂_e₂] using congrArg (fun v : DemirLeibniz R ↦ v 0) h
  simp at h0

/-- Over any nontrivial commutative ring `R`, there exists `x : DemirLeibniz R` with `⁅x, x⁆ ≠ 0`.
-/
theorem exists_lie_self_ne_zero [Nontrivial R] : ∃ x : DemirLeibniz R, ⁅x, x⁆ ≠ 0 :=
  ⟨e₂ R, lie_e₂_self_ne_zero⟩

/-- Over any nontrivial commutative ring `R`, the Leibniz kernel of `DemirLeibniz R` is
nontrivial. -/
theorem leibnizKernel_ne_bot [Nontrivial R] :
    LeftLeibnizAlgebra.leibnizKernel R (DemirLeibniz R) ≠ ⊥ := by
  rw [ne_eq, LeftLeibnizAlgebra.leibnizKernel_eq_bot_iff]
  push Not
  exact exists_lie_self_ne_zero

end Algebra

/-! ### 2x2 matrix operators and Nijenhuis classification -/

section MatOp

variable {R : Type u} [CommRing R]

/-- The `R`-linear endomorphism of `DemirLeibniz R` given by left multiplication by the 2x2
matrix `[[a, b], [c, d]]`. -/
def matOp (a b c d : R) : DemirLeibniz R →ₗ[R] DemirLeibniz R :=
  Matrix.mulVecLin (Matrix.of ![![a, b], ![c, d]])

/-- Definitional formula for `DemirLeibniz.matOp`. -/
theorem matOp_def (a b c d : R) :
    matOp a b c d = Matrix.mulVecLin (Matrix.of ![![a, b], ![c, d]]) := rfl

@[simp] theorem matOp_apply_zero (a b c d : R) (x : DemirLeibniz R) :
    matOp a b c d x 0 = a * x 0 + b * x 1 := by
  change Matrix.mulVec (Matrix.of ![![a, b], ![c, d]]) (x : Fin 2 → R) 0 = a * x 0 + b * x 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp] theorem matOp_apply_one (a b c d : R) (x : DemirLeibniz R) :
    matOp a b c d x 1 = c * x 0 + d * x 1 := by
  change Matrix.mulVec (Matrix.of ![![a, b], ![c, d]]) (x : Fin 2 → R) 1 = c * x 0 + d * x 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Action of `matOp a b c d` on the first basis vector `e₁ R`. -/
theorem matOp_e₁ (a b c d : R) : matOp a b c d (e₁ R) = a • e₁ R + c • e₂ R := by
  ext <;> simp

/-- Action of `matOp a b c d` on the second basis vector `e₂ R`. -/
theorem matOp_e₂ (a b c d : R) : matOp a b c d (e₂ R) = b • e₁ R + d • e₂ R := by
  ext <;> simp

/-- Composition law for two `matOp` endomorphisms via 2x2 matrix multiplication. -/
theorem matOp_comp_matOp (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    matOp a₁ b₁ c₁ d₁ ∘ₗ matOp a₂ b₂ c₂ d₂ =
      matOp (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext x <;> simp <;> ring

/-- Necessary and sufficient algebraic conditions for `matOp a b c d` to be a Nijenhuis operator
on `DemirLeibniz R` over an arbitrary commutative ring `R`. -/
theorem isNijenhuisOp_matOp_iff (a b c d : R) :
    IsNijenhuisOp (matOp a b c d) ↔
      c ^ 2 = 0 ∧ c * (a - d - b) = 0 ∧ (a - d) ^ 2 + b * c = b * (a - d) := by
  rw [isNijenhuisOp_iff]
  constructor
  · intro hN
    have h11 := congrArg (fun v : DemirLeibniz R ↦ v 1) (hN (e₁ R) (e₁ R))
    have h12 := congrArg (fun v : DemirLeibniz R ↦ v 0) (hN (e₁ R) (e₂ R))
    have h22 := congrArg (fun v : DemirLeibniz R ↦ v 0) (hN (e₂ R) (e₂ R))
    simp only [matOp_apply_zero, matOp_apply_one, lie_apply_zero, lie_apply_one,
      e₁_zero, e₁_one, e₂_zero, e₂_one, add_apply, sub_apply] at h11 h12 h22
    refine ⟨?_, ?_, ?_⟩
    · trans (c * ((c * 1 + d * 0) * (1 + 0) + 0 * (a * 1 + b * 0 + (c * 1 + d * 0)) -
          (a * (0 * (1 + 0)) + b * 0)) + d * (0 + 0 - (c * (0 * (1 + 0)) + d * 0)))
      · ring
      · exact h11.symm
    · rw [← sub_eq_zero.mpr h12.symm]
      ring
    · apply sub_eq_zero.mp
      trans ((c * 0 + d * 1) * (a * 0 + b * 1 + (c * 0 + d * 1)) -
          (a * ((c * 0 + d * 1) * (0 + 1) + 1 * (a * 0 + b * 1 + (c * 0 + d * 1)) -
              (a * (1 * (0 + 1)) + b * 0)) +
            b * (0 + 0 - (c * (1 * (0 + 1)) + d * 0))))
      · ring
      · exact sub_eq_zero.mpr h22
  · rintro ⟨hc2, hcab, had⟩ x y
    ext
    · simp only [matOp_apply_zero, matOp_apply_one, lie_apply_zero, lie_apply_one,
        add_apply, sub_apply]
      apply sub_eq_zero.mp
      trans (x 0 * y 0) * c ^ 2 - (x 0 * y 1 + x 1 * y 0) * (c * (a - d - b)) +
          (x 1 * y 1) * ((a - d) ^ 2 + b * c - b * (a - d))
      · ring
      · rw [hc2, hcab, sub_eq_zero.mpr had]; ring
    · simp only [matOp_apply_zero, matOp_apply_one, lie_apply_zero, lie_apply_one,
        add_apply, sub_apply]
      apply sub_eq_zero.mp
      trans -(x 0 * y 0 + x 0 * y 1 + x 1 * y 0) * c ^ 2 + (x 1 * y 1) * (c * (a - d - b))
      · ring
      · rw [hc2, hcab]; ring

/-- Counterexample showing that over a commutative ring with nonzero nilpotent `c` (`c ^ 2 = 0`,
`c ≠ 0`), `c ^ 2 = 0 ∧ (a - d) ^ 2 = b * (a - d)` alone does not suffice for `matOp a b c d` to be
a Nijenhuis operator on `DemirLeibniz R`. -/
theorem not_isNijenhuisOp_matOp_nilpotent_counterexample {c : R} (hc2 : c ^ 2 = 0)
    (hcne : c ≠ 0) :
    c ^ 2 = 0 ∧ ((0 : R) - 0) ^ 2 = 1 * ((0 : R) - 0) ∧
      ¬ IsNijenhuisOp (matOp (0 : R) 1 c 0) := by
  refine ⟨hc2, by ring, ?_⟩
  rw [isNijenhuisOp_matOp_iff]
  rintro ⟨_, hcab, _⟩
  apply hcne
  simpa using hcab

/-- Over a reduced commutative ring `R`, `matOp a b c d` is a Nijenhuis operator if and only if
`c = 0` and `(a - d) ^ 2 = b * (a - d)`. -/
theorem isNijenhuisOp_matOp_iff_of_isReduced [IsReduced R] (a b c d : R) :
    IsNijenhuisOp (matOp a b c d) ↔
      c = 0 ∧ (a - d) ^ 2 = b * (a - d) := by
  rw [isNijenhuisOp_matOp_iff]
  constructor
  · rintro ⟨hc2, _, had⟩
    have hc : c = 0 := sq_eq_zero_iff.mp hc2
    refine ⟨hc, ?_⟩
    simpa [hc] using had
  · rintro ⟨rfl, had⟩
    refine ⟨by ring, by ring, ?_⟩
    simpa using had

/-- Over an integral domain `R`, `matOp a b c d` is a Nijenhuis operator if and only if `c = 0`
and either `a = d` or `a - d = b`. -/
theorem isNijenhuisOp_matOp_iff_of_isDomain [IsDomain R] (a b c d : R) :
    IsNijenhuisOp (matOp a b c d) ↔ c = 0 ∧ (a = d ∨ a - d = b) := by
  rw [isNijenhuisOp_matOp_iff_of_isReduced]
  refine and_congr_right fun _ ↦ ?_
  have hsub : (a - d) ^ 2 - b * (a - d) = (a - d) * (a - d - b) := by ring
  rw [← sub_eq_zero, hsub, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- On the real Demir algebra `DemirLeibniz ℝ`, `matOp a b c d` is a Nijenhuis operator if and only
if `c = 0` and either `a = d` or `a - d = b`. -/
theorem isNijenhuisOp_matOp_real_iff (a b c d : ℝ) :
    IsNijenhuisOp (matOp a b c d) ↔ c = 0 ∧ (a = d ∨ a - d = b) :=
  isNijenhuisOp_matOp_iff_of_isDomain a b c d

end MatOp

/-! ### Counterexamples for Section 2 errata -/

section Counterexamples

/-- On `DemirLeibniz ℝ`, the Nijenhuis operator `N = 2 • LinearMap.id` fails to send `⁅e₂, e₂⁆`
to `⁅N e₂, N e₂⁆_*` in the deformed algebra `DeformedNijenhuisLeibniz hN`, and consequently no
`NijenhuisLeibnizHom` from `DemirLeibniz ℝ` to `DeformedNijenhuisLeibniz hN` can have underlying
map `N`. -/
theorem two_smul_id_not_map_lie_toDeformed :
    let N : DemirLeibniz ℝ →ₗ[ℝ] DemirLeibniz ℝ := (2 : ℝ) • LinearMap.id
    let hN : IsNijenhuisOp N := isNijenhuisOp_smul_id (2 : ℝ)
    DeformedNijenhuisLeibniz.ofVal hN (N ⁅e₂ ℝ, e₂ ℝ⁆) ≠
        ⁅DeformedNijenhuisLeibniz.ofVal hN (N (e₂ ℝ)),
          DeformedNijenhuisLeibniz.ofVal hN (N (e₂ ℝ))⁆ ∧
      ¬ ∃ φ : NijenhuisLeibnizHom ℝ (DemirLeibniz ℝ) (DeformedNijenhuisLeibniz hN) N
          (DeformedNijenhuisLeibniz.deformedOp hN),
        ∀ x, (φ x).val = N x := by
  intro N hN
  have hne :
      DeformedNijenhuisLeibniz.ofVal hN (N ⁅e₂ ℝ, e₂ ℝ⁆) ≠
        ⁅DeformedNijenhuisLeibniz.ofVal hN (N (e₂ ℝ)),
          DeformedNijenhuisLeibniz.ofVal hN (N (e₂ ℝ))⁆ := by
    intro hEq
    have hval := congrArg (fun u : DeformedNijenhuisLeibniz hN ↦ u.val 0) hEq
    simp only [DeformedNijenhuisLeibniz.lie_val, DeformedNijenhuisLeibniz.val_ofVal,
      nijenhuisBracket_apply, N] at hval
    simp [lie_e₂_e₂] at hval
    norm_num at hval
  refine ⟨hne, ?_⟩
  rintro ⟨φ, hφ⟩
  apply hne
  have hphi : ∀ x : DemirLeibniz ℝ, φ x = DeformedNijenhuisLeibniz.ofVal hN (N x) := fun x ↦
    DeformedNijenhuisLeibniz.ext (by simp [hφ x])
  simpa [hphi] using φ.map_lie (e₂ ℝ) (e₂ ℝ)

/-- On `DemirLeibniz ℝ`, `N = 2 • LinearMap.id` satisfies the standard Rota-Baxter identity of
weight `-2` (`IsRotaBaxterOp (-2) N`) and fails `IsRotaBaxterOp (-1) N`, whereas under the
repeated-`N` display `IsLiteralPaperRotaBaxterOp` it fails weight `-2` and satisfies weight `-1`
despite `N ∘ₗ N ≠ N`. -/
theorem two_smul_id_rotaBaxter_vs_literalPaper :
    let N : DemirLeibniz ℝ →ₗ[ℝ] DemirLeibniz ℝ := (2 : ℝ) • LinearMap.id
    IsRotaBaxterOp (-2 : ℝ) N ∧
      ¬ IsLiteralPaperRotaBaxterOp (-2 : ℝ) N ∧
      IsLiteralPaperRotaBaxterOp (-1 : ℝ) N ∧
      ¬ IsRotaBaxterOp (-1 : ℝ) N := by
  intro N
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y; ext <;> simp [N]; ring
  · intro h
    have h0 := congrArg (fun v : DemirLeibniz ℝ ↦ v 0) (h (e₂ ℝ) (e₂ ℝ))
    simp [N, lie_e₂_e₂] at h0
    norm_num at h0
  · intro x y; ext <;> simp [N]; ring
  · intro h
    have h0 := congrArg (fun v : DemirLeibniz ℝ ↦ v 0) (h (e₂ ℝ) (e₂ ℝ))
    simp [N, lie_e₂_e₂] at h0
    norm_num at h0

end Counterexamples

end DemirLeibniz

/-! ### Equivalence with Rota-Baxter and modified Rota-Baxter operators -/

section RotaBaxterEquivalences

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable {N : L →ₗ[R] L}

/-- If `N ∘ₗ N = 0`, then `N` is a Nijenhuis operator if and only if `N` is a Rota-Baxter operator
of weight `0`. -/
theorem isNijenhuisOp_iff_isRotaBaxterOp_zero_of_sq_eq_zero (h : N ∘ₗ N = 0) :
    IsNijenhuisOp N ↔ IsRotaBaxterOp (0 : R) N := by
  have hNN : ∀ x : L, N (N x) = 0 := fun x ↦ congrArg (fun f : L →ₗ[R] L ↦ f x) h
  rw [isNijenhuisOp_iff, isRotaBaxterOp_zero_iff]
  refine forall₂_congr fun x y ↦ ?_
  rw [map_sub, hNN ⁅x, y⁆, sub_zero, add_comm ⁅N x, y⁆ ⁅x, N y⁆]

/-- If `N ∘ₗ N = 0`, then `N` is a Nijenhuis operator if and only if it satisfies the unweighted
Rota-Baxter identity `⁅N x, N y⁆ = N (⁅x, N y⁆ + ⁅N x, y⁆)`. -/
theorem isNijenhuisOp_iff_rotaBaxter_of_sq_eq_zero (h : N ∘ₗ N = 0) :
    IsNijenhuisOp N ↔ ∀ x y : L, ⁅N x, N y⁆ = N (⁅x, N y⁆ + ⁅N x, y⁆) := by
  rw [isNijenhuisOp_iff_isRotaBaxterOp_zero_of_sq_eq_zero h, isRotaBaxterOp_zero_iff]

/-- If `N ∘ₗ N = N` (idempotent), then `N` is a Nijenhuis operator if and only if `N` is a
Rota-Baxter operator of weight `-1`. -/
theorem isNijenhuisOp_iff_isRotaBaxterOp_neg_one_of_idem (h : N ∘ₗ N = N) :
    IsNijenhuisOp N ↔ IsRotaBaxterOp (-1 : R) N := by
  have hNN : ∀ x : L, N (N x) = N x := fun x ↦ congrArg (fun f : L →ₗ[R] L ↦ f x) h
  rw [isNijenhuisOp_iff, isRotaBaxterOp_iff]
  refine forall₂_congr fun x y ↦ ?_
  have hrhs :
      N (⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆) =
        N (⁅x, N y⁆ + ⁅N x, y⁆ + (-1 : R) • ⁅x, y⁆) := by
    simp only [map_add, map_sub, hNN, neg_one_smul, map_neg]
    abel
  rw [hrhs]

/-- When `N ∘ₗ N = N`, `IsLiteralPaperRotaBaxterOp (-1 : R) N` coincides with
`IsRotaBaxterOp (-1 : R) N`. -/
theorem isLiteralPaperRotaBaxterOp_neg_one_iff_of_idem (h : N ∘ₗ N = N) :
    IsLiteralPaperRotaBaxterOp (-1 : R) N ↔ IsRotaBaxterOp (-1 : R) N := by
  have hNN : ∀ x : L, N (N x) = N x := fun x ↦ congrArg (fun f : L →ₗ[R] L ↦ f x) h
  rw [isLiteralPaperRotaBaxterOp_iff, isRotaBaxterOp_iff]
  refine forall₂_congr fun x y ↦ ?_
  simp only [map_add, neg_one_smul, map_neg, hNN]

/-- If `N ∘ₗ N = LinearMap.id`, then `N` is a Nijenhuis operator if and only if `N` is a modified
Rota-Baxter operator of weight `-1`. -/
theorem isNijenhuisOp_iff_isModifiedRotaBaxterOp_neg_one_of_sq_eq_id
    (h : N ∘ₗ N = LinearMap.id) :
    IsNijenhuisOp N ↔ IsModifiedRotaBaxterOp (-1 : R) N := by
  have hNN : ∀ x : L, N (N x) = x := fun x ↦ congrArg (fun f : L →ₗ[R] L ↦ f x) h
  rw [isNijenhuisOp_iff, isModifiedRotaBaxterOp_iff]
  refine forall₂_congr fun x y ↦ ?_
  have hrhs :
      N (⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆) =
        N (⁅x, N y⁆ + ⁅N x, y⁆) + (-1 : R) • ⁅x, y⁆ := by
    rw [map_sub, hNN ⁅x, y⁆, neg_one_smul, add_comm ⁅N x, y⁆ ⁅x, N y⁆, sub_eq_add_neg]
  rw [hrhs]

/-- If `N ∘ₗ N = -LinearMap.id`, then `N` is a Nijenhuis operator if and only if `N` is a modified
Rota-Baxter operator of weight `1`. -/
theorem isNijenhuisOp_iff_isModifiedRotaBaxterOp_one_of_sq_eq_neg_id
    (h : N ∘ₗ N = -LinearMap.id) :
    IsNijenhuisOp N ↔ IsModifiedRotaBaxterOp (1 : R) N := by
  have hNN : ∀ x : L, N (N x) = -x := fun x ↦ congrArg (fun f : L →ₗ[R] L ↦ f x) h
  rw [isNijenhuisOp_iff, isModifiedRotaBaxterOp_iff]
  refine forall₂_congr fun x y ↦ ?_
  have hrhs :
      N (⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆) =
        N (⁅x, N y⁆ + ⁅N x, y⁆) + (1 : R) • ⁅x, y⁆ := by
    rw [map_sub, hNN ⁅x, y⁆, sub_neg_eq_add, one_smul, add_comm ⁅N x, y⁆ ⁅x, N y⁆]
  rw [hrhs]

end RotaBaxterEquivalences

/-! ### Non-scalar witnesses on Demir Leibniz algebras over characteristic-zero fields -/

namespace DemirLeibniz

section Witnesses

/-- Nonzero square-zero witness `matOp 0 1 0 0` on `DemirLeibniz ℝ`: it satisfies `N ∘ₗ N = 0`,
is a Nijenhuis operator, and is a Rota-Baxter operator of weight `0`. -/
theorem matOp_sq_eq_zero_witness :
    matOp (0 : ℝ) 1 0 0 ≠ 0 ∧
      matOp (0 : ℝ) 1 0 0 ∘ₗ matOp (0 : ℝ) 1 0 0 = 0 ∧
      IsNijenhuisOp (matOp (0 : ℝ) 1 0 0) ∧
      IsRotaBaxterOp (0 : ℝ) (matOp (0 : ℝ) 1 0 0) := by
  have hne : matOp (0 : ℝ) 1 0 0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun f : DemirLeibniz ℝ →ₗ[ℝ] DemirLeibniz ℝ ↦ f (e₂ ℝ) 0) h
    simp at h0
  have hsq : matOp (0 : ℝ) 1 0 0 ∘ₗ matOp (0 : ℝ) 1 0 0 = 0 := by
    rw [matOp_comp_matOp]
    ext x <;> simp
  have hNij : IsNijenhuisOp (matOp (0 : ℝ) 1 0 0) := by
    rw [isNijenhuisOp_matOp_real_iff]
    exact ⟨rfl, Or.inl rfl⟩
  have hRB : IsRotaBaxterOp (0 : ℝ) (matOp (0 : ℝ) 1 0 0) :=
    (isNijenhuisOp_iff_isRotaBaxterOp_zero_of_sq_eq_zero hsq).mp hNij
  exact ⟨hne, hsq, hNij, hRB⟩

/-- Non-scalar idempotent witness `matOp 1 1 0 0` on `DemirLeibniz ℝ`: it is neither `0` nor
`LinearMap.id` (nor any scalar multiple of `LinearMap.id`), satisfies `N ∘ₗ N = N`, is a
Nijenhuis operator, and is a Rota-Baxter operator of weight `-1`. -/
theorem matOp_idem_witness :
    (∀ c : ℝ, matOp (1 : ℝ) 1 0 0 ≠ c • LinearMap.id) ∧
      matOp (1 : ℝ) 1 0 0 ≠ 0 ∧
      matOp (1 : ℝ) 1 0 0 ≠ LinearMap.id ∧
      matOp (1 : ℝ) 1 0 0 ∘ₗ matOp (1 : ℝ) 1 0 0 = matOp (1 : ℝ) 1 0 0 ∧
      IsNijenhuisOp (matOp (1 : ℝ) 1 0 0) ∧
      IsRotaBaxterOp (-1 : ℝ) (matOp (1 : ℝ) 1 0 0) := by
  have hnonscalar : ∀ c : ℝ, matOp (1 : ℝ) 1 0 0 ≠ c • LinearMap.id := by
    intro c h
    have h0 := congrArg (fun f : DemirLeibniz ℝ →ₗ[ℝ] DemirLeibniz ℝ ↦ f (e₂ ℝ) 0) h
    simp at h0
  have hne0 : matOp (1 : ℝ) 1 0 0 ≠ 0 := by
    simpa using hnonscalar 0
  have hneId : matOp (1 : ℝ) 1 0 0 ≠ LinearMap.id := by
    simpa using hnonscalar 1
  have hidem : matOp (1 : ℝ) 1 0 0 ∘ₗ matOp (1 : ℝ) 1 0 0 = matOp (1 : ℝ) 1 0 0 := by
    rw [matOp_comp_matOp]
    ext x <;> simp
  have hNij : IsNijenhuisOp (matOp (1 : ℝ) 1 0 0) := by
    rw [isNijenhuisOp_matOp_real_iff]
    exact ⟨rfl, Or.inr (by norm_num)⟩
  have hRB : IsRotaBaxterOp (-1 : ℝ) (matOp (1 : ℝ) 1 0 0) :=
    (isNijenhuisOp_iff_isRotaBaxterOp_neg_one_of_idem hidem).mp hNij
  exact ⟨hnonscalar, hne0, hneId, hidem, hNij, hRB⟩

/-- Non-scalar involution witness `matOp 1 2 0 (-1)` on `DemirLeibniz ℝ`: it is neither
`LinearMap.id` nor `-LinearMap.id` (nor any scalar multiple of `LinearMap.id`), satisfies
`N ∘ₗ N = LinearMap.id`, is a Nijenhuis operator, and is a modified Rota-Baxter operator of
weight `-1`. -/
theorem matOp_sq_eq_id_witness :
    (∀ c : ℝ, matOp (1 : ℝ) 2 0 (-1) ≠ c • LinearMap.id) ∧
      matOp (1 : ℝ) 2 0 (-1) ≠ LinearMap.id ∧
      matOp (1 : ℝ) 2 0 (-1) ≠ -LinearMap.id ∧
      matOp (1 : ℝ) 2 0 (-1) ∘ₗ matOp (1 : ℝ) 2 0 (-1) = LinearMap.id ∧
      IsNijenhuisOp (matOp (1 : ℝ) 2 0 (-1)) ∧
      IsModifiedRotaBaxterOp (-1 : ℝ) (matOp (1 : ℝ) 2 0 (-1)) := by
  have hnonscalar : ∀ c : ℝ, matOp (1 : ℝ) 2 0 (-1) ≠ c • LinearMap.id := by
    intro c h
    have h0 := congrArg (fun f : DemirLeibniz ℝ →ₗ[ℝ] DemirLeibniz ℝ ↦ f (e₂ ℝ) 0) h
    simp at h0
  have hneId : matOp (1 : ℝ) 2 0 (-1) ≠ LinearMap.id := by
    simpa using hnonscalar 1
  have hneNegId : matOp (1 : ℝ) 2 0 (-1) ≠ -LinearMap.id := by
    simpa using hnonscalar (-1)
  have hsq : matOp (1 : ℝ) 2 0 (-1) ∘ₗ matOp (1 : ℝ) 2 0 (-1) = LinearMap.id := by
    rw [matOp_comp_matOp]
    ext x <;> simp
  have hNij : IsNijenhuisOp (matOp (1 : ℝ) 2 0 (-1)) := by
    rw [isNijenhuisOp_matOp_real_iff]
    exact ⟨rfl, Or.inr (by norm_num)⟩
  have hMRB : IsModifiedRotaBaxterOp (-1 : ℝ) (matOp (1 : ℝ) 2 0 (-1)) :=
    (isNijenhuisOp_iff_isModifiedRotaBaxterOp_neg_one_of_sq_eq_id hsq).mp hNij
  exact ⟨hnonscalar, hneId, hneNegId, hsq, hNij, hMRB⟩

/-- Non-scalar anti-involution witness `matOp I (2 * I) 0 (-I)` on the complex non-Lie Demir
algebra `DemirLeibniz ℂ`: it is not a scalar multiple of `LinearMap.id`, satisfies
`N ∘ₗ N = -LinearMap.id`, is a Nijenhuis operator, and is a modified Rota-Baxter operator of
weight `1`. -/
theorem matOp_sq_eq_neg_id_witness :
    (∀ c : ℂ, matOp Complex.I (2 * Complex.I) 0 (-Complex.I) ≠ c • LinearMap.id) ∧
      matOp Complex.I (2 * Complex.I) 0 (-Complex.I) ∘ₗ
          matOp Complex.I (2 * Complex.I) 0 (-Complex.I) = -LinearMap.id ∧
      IsNijenhuisOp (matOp Complex.I (2 * Complex.I) 0 (-Complex.I)) ∧
      IsModifiedRotaBaxterOp (1 : ℂ)
        (matOp Complex.I (2 * Complex.I) 0 (-Complex.I)) := by
  let N := matOp Complex.I (2 * Complex.I) 0 (-Complex.I)
  have hnonscalar : ∀ c : ℂ, N ≠ c • LinearMap.id := by
    intro c h
    have h0 := congrArg (fun f : DemirLeibniz ℂ →ₗ[ℂ] DemirLeibniz ℂ ↦ f (e₂ ℂ) 0) h
    simp [N, Complex.I_ne_zero] at h0
  have hsq : N ∘ₗ N = -LinearMap.id := by
    dsimp [N]
    rw [matOp_comp_matOp]
    ext x
    · simp only [matOp_apply_zero, LinearMap.neg_apply, LinearMap.id_apply, neg_apply]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc (Complex.I * Complex.I + 2 * Complex.I * 0) * x 0 +
              (Complex.I * (2 * Complex.I) + 2 * Complex.I * -Complex.I) * x 1
          = (Complex.I * Complex.I) * x 0 := by ring
        _ = -x 0 := by rw [hI]; ring
    · simp only [matOp_apply_one, LinearMap.neg_apply, LinearMap.id_apply, neg_apply]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc (0 * Complex.I + -Complex.I * 0) * x 0 +
              (0 * (2 * Complex.I) + -Complex.I * -Complex.I) * x 1
          = (Complex.I * Complex.I) * x 1 := by ring
        _ = -x 1 := by rw [hI]; ring
  have hNij : IsNijenhuisOp N := by
    dsimp [N]
    rw [isNijenhuisOp_matOp_iff_of_isDomain]
    exact ⟨rfl, Or.inr (by ring)⟩
  have hMRB : IsModifiedRotaBaxterOp (1 : ℂ) N :=
    (isNijenhuisOp_iff_isModifiedRotaBaxterOp_one_of_sq_eq_neg_id hsq).mp hNij
  exact ⟨hnonscalar, hsq, hNij, hMRB⟩

end Witnesses

end DemirLeibniz

end Papers.arxiv_2306_06428
