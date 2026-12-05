/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rich\'ard Gr\"unwald and Zsolt P\'ales, "On
   the invariance of the arithmetic mean with respect to generalized Bajraktarevi\'c means",
   arXiv:2303.10997 (v1), https://arxiv.org/abs/2303.10997v1 (DOI:
   https://doi.org/10.1007/s10474-022-01230-5). Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MeanInequalities.BajraktarevicMean.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core Definitions for Arithmetic-Mean Invariance of Generalized Bajraktarević Means

Shared definitions and `@[simp]` characterization API for `arXiv:2303.10997v1` built on canonical
`PaperLib` and `Mathlib` carriers (`Real.IsOpenInterval`, `Real.bajraktarevicMean`,
`Real.IsStrictMeanOn`), strictly inside `Papers.arxiv_2303_10997`.

## Main declarations

- **Diagonal, weight sum, and 2-variable Bajraktarević mean view**: `diag`, `diagMap`,
  `weightSum`, `bajraktarevicMean2`.
- **Differentiability order and second-order ODE `F'' = γ * F`**: `DiffOrderOn`, `genSin`,
  `genCos`, `IsSecondOrderConstSolOn`.
- **Separate regularity**: `IsSeparatelyContinuousOn`, `IsSeparatelyDiffOrderOn`,
  `IsSeparatelyContDiffOn`.
- **Arithmetic-mean invariance**: `IsArithmeticInvariantOn`.
-/

namespace Papers.arxiv_2303_10997

open Filter PaperLib Set Topology

public section

/-! ### 1. Diagonal, Weight Sums, and 2-Variable Bajraktarević Mean View -/

/-- The diagonal subset `{(x, x) | x ∈ I}` of `I ×ˢ I`. -/
def diag (I : Set ℝ) : Set (ℝ × ℝ) :=
  { z : ℝ × ℝ | ∃ x ∈ I, z = (x, x) }

/-- Definitional equality for `diag`. -/
theorem diag_def (I : Set ℝ) :
    diag I = { z : ℝ × ℝ | ∃ x ∈ I, z = (x, x) } := by
  rfl

/-- Membership characterization for `diag I`. -/
@[simp, grind =]
theorem mem_diag_iff (z : ℝ × ℝ) (I : Set ℝ) :
    z ∈ diag I ↔ z.1 ∈ I ∧ z.2 = z.1 := by
  rcases z with ⟨x, y⟩
  simp only [diag, mem_ofPred_eq, Prod.mk.injEq]
  exact ⟨fun ⟨t, ht, htx, hty⟩ ↦ ⟨htx ▸ ht, hty.trans htx.symm⟩,
    fun ⟨hx, hyx⟩ ↦ ⟨x, hx, rfl, hyx⟩⟩

/-- The diagonal embedding `x ↦ (x, x)` from `ℝ` to `ℝ × ℝ`. -/
@[expose] def diagMap (x : ℝ) : ℝ × ℝ :=
  (x, x)

/-- Function-level definitional equality for `diagMap`. -/
theorem diagMap_def : diagMap = fun x : ℝ ↦ (x, x) :=
  rfl

/-- Pointwise evaluation of `diagMap`. -/
@[simp, grind =]
theorem diagMap_apply (x : ℝ) : diagMap x = (x, x) :=
  rfl

/-- Every point `x ∈ I` maps under `diagMap` into `diag I`. -/
theorem diagMap_mem_diag {x : ℝ} {I : Set ℝ} (hx : x ∈ I) : diagMap x ∈ diag I :=
  ⟨x, hx, rfl⟩

/-- The diagonal `diag I` is contained in `I ×ˢ I`. -/
theorem diag_subset_prod (I : Set ℝ) : diag I ⊆ I ×ˢ I := by
  intro z hz
  rw [mem_diag_iff] at hz
  exact ⟨hz.1, hz.2.symm ▸ hz.1⟩

/-- Characterization of `diag I ⊆ U` as pointwise diagonal membership. -/
theorem diag_subset_iff (I : Set ℝ) (U : Set (ℝ × ℝ)) :
    diag I ⊆ U ↔ ∀ x ∈ I, (x, x) ∈ U := by
  constructor
  · intro h x hx
    exact h (diagMap_mem_diag hx)
  · intro h ⟨x, y⟩ hz
    rw [mem_diag_iff] at hz
    dsimp only at hz
    rw [hz.2]
    exact h x hz.1

/-- Sum of the two weight functions `p₀ := p 0 + p 1` for `p : Fin 2 → ℝ → ℝ`. -/
@[expose] def weightSum (p : Fin 2 → ℝ → ℝ) (x : ℝ) : ℝ :=
  p 0 x + p 1 x

/-- Function-level definitional equality for `weightSum`. -/
theorem weightSum_def (p : Fin 2 → ℝ → ℝ) :
    weightSum p = fun x ↦ p 0 x + p 1 x :=
  rfl

/-- Pointwise evaluation of `weightSum`. -/
@[simp, grind =]
theorem weightSum_apply (p : Fin 2 → ℝ → ℝ) (x : ℝ) :
    weightSum p x = p 0 x + p 1 x :=
  rfl

/-- Swapping the two weight components leaves `weightSum` unchanged. -/
theorem weightSum_swap (p : Fin 2 → ℝ → ℝ) (x : ℝ) :
    weightSum ![p 1, p 0] x = weightSum p x :=
  add_comm (p 1 x) (p 0 x)

/-- Curried `ℝ × ℝ → ℝ` view of the canonical 2-variable generalized Bajraktarević mean
`Real.bajraktarevicMean I f p` for planar partial differentiation. -/
noncomputable abbrev bajraktarevicMean2 (I : Set ℝ) (f : ℝ → ℝ)
    (p : Fin 2 → ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.bajraktarevicMean I f p ![z.1, z.2]

/-- Definitional equality for `bajraktarevicMean2`. -/
theorem bajraktarevicMean2_def (I : Set ℝ) (f : ℝ → ℝ)
    (p : Fin 2 → ℝ → ℝ) (z : ℝ × ℝ) :
    bajraktarevicMean2 I f p z = Real.bajraktarevicMean I f p ![z.1, z.2] :=
  rfl

/-! ### 2. Differentiability Order and Second-Order ODE `F'' = γ * F` -/

/-- A function `f : ℝ → ℝ` is `n`-times differentiable on `I` if `f` is continuous on `I` and
every iterated derivative `iteratedDeriv k f` for `k < n` is differentiable on `I`. -/
def DiffOrderOn (n : ℕ) (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ContinuousOn f I ∧ ∀ k : ℕ, k < n → DifferentiableOn ℝ (iteratedDeriv k f) I

/-- Definitional equality for `DiffOrderOn`. -/
theorem diffOrderOn_def (n : ℕ) (f : ℝ → ℝ) (I : Set ℝ) :
    DiffOrderOn n f I =
      (ContinuousOn f I ∧ ∀ k : ℕ, k < n → DifferentiableOn ℝ (iteratedDeriv k f) I) := by
  rfl

/-- Characterization of `DiffOrderOn`. -/
@[simp, grind =]
theorem diffOrderOn_iff (n : ℕ) (f : ℝ → ℝ) (I : Set ℝ) :
    DiffOrderOn n f I ↔
      ContinuousOn f I ∧ ∀ k : ℕ, k < n → DifferentiableOn ℝ (iteratedDeriv k f) I := by
  rfl

/-- Generalized sine function solving `F'' = γ * F` with `F(0) = 0`, `F'(0) = 1`. -/
noncomputable def genSin (γ x : ℝ) : ℝ :=
  if γ < 0 then Real.sin (√(-γ) * x) / √(-γ)
  else if γ = 0 then x
  else Real.sinh (√γ * x) / √γ

/-- Generalized cosine function solving `F'' = γ * F` with `F(0) = 1`, `F'(0) = 0`. -/
noncomputable def genCos (γ x : ℝ) : ℝ :=
  if γ < 0 then Real.cos (√(-γ) * x)
  else if γ = 0 then 1
  else Real.cosh (√γ * x)

/-- Explicit formula for `genSin`. -/
theorem genSin_def (γ x : ℝ) :
    genSin γ x =
      if γ < 0 then Real.sin (√(-γ) * x) / √(-γ)
      else if γ = 0 then x
      else Real.sinh (√γ * x) / √γ := by
  rfl

/-- Explicit formula for `genCos`. -/
theorem genCos_def (γ x : ℝ) :
    genCos γ x =
      if γ < 0 then Real.cos (√(-γ) * x)
      else if γ = 0 then 1
      else Real.cosh (√γ * x) := by
  rfl

/-- A function `u : ℝ → ℝ` solves the constant-coefficient second-order linear ODE `u'' = γ * u`
on `I` if `u` has differentiability order `2` on `I` and `iteratedDeriv 2 u x = γ * u x` for all
`x ∈ I`. -/
def IsSecondOrderConstSolOn (I : Set ℝ) (γ : ℝ) (u : ℝ → ℝ) : Prop :=
  DiffOrderOn 2 u I ∧ ∀ x ∈ I, iteratedDeriv 2 u x = γ * u x

/-- Definitional equality for `IsSecondOrderConstSolOn`. -/
theorem isSecondOrderConstSolOn_def (I : Set ℝ) (γ : ℝ) (u : ℝ → ℝ) :
    IsSecondOrderConstSolOn I γ u =
      (DiffOrderOn 2 u I ∧ ∀ x ∈ I, iteratedDeriv 2 u x = γ * u x) := by
  rfl

/-- Characterization of `IsSecondOrderConstSolOn`. -/
@[simp, grind =]
theorem isSecondOrderConstSolOn_iff (I : Set ℝ) (γ : ℝ) (u : ℝ → ℝ) :
    IsSecondOrderConstSolOn I γ u ↔
      DiffOrderOn 2 u I ∧ ∀ x ∈ I, iteratedDeriv 2 u x = γ * u x := by
  rfl

/-! ### 3. Separate Regularity and Arithmetic-Mean Invariance -/

/-- Separate continuity of `M : ℝ × ℝ → ℝ` on `U ⊆ ℝ × ℝ`. -/
def IsSeparatelyContinuousOn (M : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  (∀ y : ℝ, ContinuousOn (fun x ↦ M (x, y)) {x : ℝ | (x, y) ∈ U}) ∧
    (∀ x : ℝ, ContinuousOn (fun y ↦ M (x, y)) {y : ℝ | (x, y) ∈ U})

/-- Definitional equality for `IsSeparatelyContinuousOn`. -/
theorem isSeparatelyContinuousOn_def (M : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsSeparatelyContinuousOn M U =
      ((∀ y : ℝ, ContinuousOn (fun x ↦ M (x, y)) {x : ℝ | (x, y) ∈ U}) ∧
        (∀ x : ℝ, ContinuousOn (fun y ↦ M (x, y)) {y : ℝ | (x, y) ∈ U})) := by
  rfl

/-- Characterization of `IsSeparatelyContinuousOn`. -/
@[simp, grind =]
theorem isSeparatelyContinuousOn_iff (M : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsSeparatelyContinuousOn M U ↔
      (∀ y : ℝ, ContinuousOn (fun x ↦ M (x, y)) {x : ℝ | (x, y) ∈ U}) ∧
        (∀ x : ℝ, ContinuousOn (fun y ↦ M (x, y)) {y : ℝ | (x, y) ∈ U}) := by
  rfl

/-- Separate `k`-times differentiability (`DiffOrderOn k`) of `M : ℝ × ℝ → ℝ` on `U`. -/
def IsSeparatelyDiffOrderOn (k : ℕ) (M : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  (∀ y : ℝ, DiffOrderOn k (fun x ↦ M (x, y)) {x : ℝ | (x, y) ∈ U}) ∧
    (∀ x : ℝ, DiffOrderOn k (fun y ↦ M (x, y)) {y : ℝ | (x, y) ∈ U})

/-- Definitional equality for `IsSeparatelyDiffOrderOn`. -/
theorem isSeparatelyDiffOrderOn_def (k : ℕ) (M : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsSeparatelyDiffOrderOn k M U =
      ((∀ y : ℝ, DiffOrderOn k (fun x ↦ M (x, y)) {x : ℝ | (x, y) ∈ U}) ∧
        (∀ x : ℝ, DiffOrderOn k (fun y ↦ M (x, y)) {y : ℝ | (x, y) ∈ U})) := by
  rfl

/-- Characterization of `IsSeparatelyDiffOrderOn`. -/
@[simp, grind =]
theorem isSeparatelyDiffOrderOn_iff (k : ℕ) (M : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsSeparatelyDiffOrderOn k M U ↔
      (∀ y : ℝ, DiffOrderOn k (fun x ↦ M (x, y)) {x : ℝ | (x, y) ∈ U}) ∧
        (∀ x : ℝ, DiffOrderOn k (fun y ↦ M (x, y)) {y : ℝ | (x, y) ∈ U}) := by
  rfl

/-- Separate `C^k` regularity of `M : ℝ × ℝ → ℝ` on `U`. -/
def IsSeparatelyContDiffOn (k : ℕ) (M : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  (∀ y : ℝ, ContDiffOn ℝ k (fun x ↦ M (x, y)) {x : ℝ | (x, y) ∈ U}) ∧
    (∀ x : ℝ, ContDiffOn ℝ k (fun y ↦ M (x, y)) {y : ℝ | (x, y) ∈ U})

/-- Definitional equality for `IsSeparatelyContDiffOn`. -/
theorem isSeparatelyContDiffOn_def (k : ℕ) (M : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsSeparatelyContDiffOn k M U =
      ((∀ y : ℝ, ContDiffOn ℝ k (fun x ↦ M (x, y)) {x : ℝ | (x, y) ∈ U}) ∧
        (∀ x : ℝ, ContDiffOn ℝ k (fun y ↦ M (x, y)) {y : ℝ | (x, y) ∈ U})) := by
  rfl

/-- Characterization of `IsSeparatelyContDiffOn`. -/
@[simp, grind =]
theorem isSeparatelyContDiffOn_iff (k : ℕ) (M : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsSeparatelyContDiffOn k M U ↔
      (∀ y : ℝ, ContDiffOn ℝ k (fun x ↦ M (x, y)) {x : ℝ | (x, y) ∈ U}) ∧
        (∀ x : ℝ, ContDiffOn ℝ k (fun y ↦ M (x, y)) {y : ℝ | (x, y) ∈ U}) := by
  rfl

/-- Two generalized Bajraktarević means `A_{f,p}` and `A_{g,q}` on `I` satisfy the
arithmetic-mean invariance equation on `U ⊆ ℝ × ℝ` when
`Real.bajraktarevicMean I f p ![x, y] + Real.bajraktarevicMean I g q ![x, y] = x + y` for all
`(x, y) ∈ U`. -/
def IsArithmeticInvariantOn (f g : ℝ → ℝ) (p q : Fin 2 → ℝ → ℝ)
    (I : Set ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ x y : ℝ, (x, y) ∈ U →
    Real.bajraktarevicMean I f p ![x, y] + Real.bajraktarevicMean I g q ![x, y] = x + y

/-- Definitional equality for `IsArithmeticInvariantOn`. -/
theorem isArithmeticInvariantOn_def (f g : ℝ → ℝ) (p q : Fin 2 → ℝ → ℝ)
    (I : Set ℝ) (U : Set (ℝ × ℝ)) :
    IsArithmeticInvariantOn f g p q I U =
      (∀ x y : ℝ, (x, y) ∈ U →
        Real.bajraktarevicMean I f p ![x, y] + Real.bajraktarevicMean I g q ![x, y] = x + y) := by
  rfl

/-- Characterization of `IsArithmeticInvariantOn`. -/
@[simp, grind =]
theorem isArithmeticInvariantOn_iff (f g : ℝ → ℝ) (p q : Fin 2 → ℝ → ℝ)
    (I : Set ℝ) (U : Set (ℝ × ℝ)) :
    IsArithmeticInvariantOn f g p q I U ↔
      ∀ x y : ℝ, (x, y) ∈ U →
        Real.bajraktarevicMean I f p ![x, y] + Real.bajraktarevicMean I g q ![x, y] = x + y := by
  rfl

namespace IsArithmeticInvariantOn

variable {f g : ℝ → ℝ} {p q : Fin 2 → ℝ → ℝ} {I : Set ℝ} {U V : Set (ℝ × ℝ)}

/-- Restrict arithmetic-mean invariance to a subset `V ⊆ U`. -/
theorem mono (h : IsArithmeticInvariantOn f g p q I U) (hVU : V ⊆ U) :
    IsArithmeticInvariantOn f g p q I V :=
  fun x y hxy ↦ h x y (hVU hxy)

/-- Evaluate the arithmetic-mean invariance equation at a point `(x, y) ∈ U`. -/
theorem apply (h : IsArithmeticInvariantOn f g p q I U) {x y : ℝ} (hxy : (x, y) ∈ U) :
    Real.bajraktarevicMean I f p ![x, y] + Real.bajraktarevicMean I g q ![x, y] = x + y :=
  h x y hxy

/-- Symmetry of arithmetic-mean invariance in `(f, p)` and `(g, q)`. -/
theorem symm (h : IsArithmeticInvariantOn f g p q I U) :
    IsArithmeticInvariantOn g f q p I U := fun x y hxy ↦ by
  rw [add_comm]
  exact h x y hxy

end IsArithmeticInvariantOn

end

end Papers.arxiv_2303_10997
